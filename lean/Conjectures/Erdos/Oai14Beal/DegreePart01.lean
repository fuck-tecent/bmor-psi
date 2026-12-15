import Mathlib

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics and check certificates.
-/

/- OAI/NumberTheory/Beal/Degree/SingularValues.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Degree

open Real
open Matrix hiding mul_inv_rev

variable {K n : Type} [Field K]

theorem av_sum_le {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)
    {s : Finset n} {f : n → K} {r : ℝ} (hr : 0 ≤ r) (h : ∀ i ∈ s, v (f i) ≤ r) :
    v (∑ i ∈ s, f i) ≤ r := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa
  · exact (hv.apply_sum_le_sup hs).trans (Finset.sup'_le _ _ h)

variable (v : AbsoluteValue K ℝ)

section log

def sp (x : Kˣ) : ℝ := log (v x)

theorem exp_sp (x : Kˣ) : exp (sp v x) = v x := exp_log (v.pos x.ne_zero)

@[simp] theorem sp_one : sp v 1 = 0 := by simp [sp]

theorem sp_mul (x y : Kˣ) : sp v (x*y) = sp v x + sp v y := by
  apply exp_injective
  rw [exp_add, exp_sp, exp_sp, exp_sp, Units.val_mul, map_mul]

theorem sp_inv (x : Kˣ) : sp v x⁻¹ = -sp v x :=
  eq_neg_of_add_eq_zero_left (by rw [← sp_mul, inv_mul_cancel, sp_one])

theorem sp_prod (s : Finset n) (d : n → Kˣ) : sp v (∏ i ∈ s, d i) = ∑ i ∈ s, sp v (d i) := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, sp_one]
  | @insert i s h ih => rw [Finset.prod_insert h, Finset.sum_insert h, sp_mul, ih]

theorem sp_surjective (h : ∀ x : ℝ, 0 < x → ∃ a, v a = x) :
    Function.Surjective (sp v) := by
  intro x
  obtain ⟨a, ha⟩ := h _ (exp_pos x)
  exact ⟨Units.mk0 a (v.pos_iff.mp <| ha.symm ▸ exp_pos x), exp_injective ((exp_sp ..).trans ha)⟩

end log

variable [DecidableEq n] [Fintype n]

def lcd (A : GL n K) : ℝ := sp v (GeneralLinearGroup.det A)

theorem exp_lcd (A : GL n K) : exp (lcd v A) = v A.val.det := exp_sp ..

@[simp] theorem lcd_one : lcd v (1 : GL n K) = 0 := by simp [lcd]

theorem lcd_mul (A B : GL n K) : lcd v (A*B) = lcd v A + lcd v B := by
  unfold lcd
  rw [map_mul, sp_mul]

theorem lcd_inv (A : GL n K) : lcd v A⁻¹ = -lcd v A := by
  unfold lcd
  rw [map_inv, sp_inv]

def dia : (n → Kˣ) →* GL n K where
  toFun d := {
    val := diagonal (fun i => (d i : K))
    inv := diagonal (fun i => ((d i)⁻¹ : Kˣ))
    val_inv := by rw [diagonal_mul_diagonal]; simp
    inv_val := by rw [diagonal_mul_diagonal]; simp }
  map_one' := Units.ext diagonal_one
  map_mul' _ _ := Units.ext (diagonal_mul_diagonal _ _).symm

theorem dia_val (d : n → Kˣ) : (dia d).val = diagonal (fun i => (d i : K)) := rfl

theorem dia_mul (d : n → Kˣ) (A : GL n K) (i j : n) :
    (dia d * A) i j = d i * A i j :=
  diagonal_mul ..

theorem mul_dia (A : GL n K) (d : n → Kˣ) (i j : n) :
    (A * dia d) i j = A i j * d j :=
  mul_diagonal ..

theorem lcd_dia (d : n → Kˣ) : lcd v (dia d) = ∑ i, sp v (d i) := by
  apply exp_injective
  rw [exp_lcd, dia_val, det_diagonal, map_prod, exp_sum]
  exact Finset.prod_congr rfl fun i _ => (exp_sp ..).symm

def Size (A : GL n K) (b : ℝ) : Prop := ∀ i j, v (A i j) ≤ b

theorem av_det_le (hv : IsNonarchimedean v) (A : Matrix n n K)
    (b : n → ℝ) (h : ∀ i j, v (A i j) ≤ b j) :
    v A.det ≤ ∏ j, b j := by
  rw [det_apply']
  apply av_sum_le hv (Finset.prod_nonneg fun i _ => (v.nonneg _).trans (h i i))
  intro σ _
  have : v (σ.sign : ℤ) = 1 := by
    rcases Int.units_eq_one_or (σ.sign) with h | h <;> rw [h] <;> simp [v.map_neg]
  rw [map_mul, this, one_mul, map_prod]
  exact Finset.prod_le_prod₀ (fun i _ => v.nonneg _) fun i _ => h _ _

variable {v} {A B : GL n K} {a b : ℝ}

theorem Size.det_le (hA : Size v A a) (hv : IsNonarchimedean v) :
    exp (lcd v A) ≤ a ^ Fintype.card n := by
  rw [exp_lcd]
  simpa only [Finset.prod_const, Finset.card_univ] using av_det_le v hv _ (fun _ => a) hA

theorem Size.mono (hA : Size v A a) (hab : a ≤ b) : Size v A b :=
  fun i j => (hA i j).trans hab

theorem Size.mul (hA : Size v A a) (hv : IsNonarchimedean v) (hB : Size v B b) :
    Size v (A * B) (a * b) := by
  intro i j
  rw [Units.val_mul, Matrix.mul_apply]
  have ha : 0 ≤ a := (v.nonneg _).trans (hA i j)
  have hb : 0 ≤ b := (v.nonneg _).trans (hB i j)
  apply av_sum_le hv (mul_nonneg ha hb)
  intro k _
  rw [map_mul]
  exact mul_le_mul (hA i k) (hB k j) (v.nonneg _) ha

theorem size_one : Size v (1 : GL n K) 1 := by
  intro i j
  rw [Units.val_one, Matrix.one_apply]
  split <;> simp

theorem size_dia (d : n → Kˣ) (h : ∀ i, sp v (d i) ≤ b) :
    Size v (dia d) (exp b) := by
  intro i j
  rw [dia_val, diagonal_apply]
  split
  · rw [← exp_sp, exp_le_exp]
    exact h i
  · rw [map_zero]; exact (exp_pos _).le

def Iso (v : AbsoluteValue K ℝ) (A : GL n K) : Prop :=
  Size v A 1 ∧ Size v A⁻¹ 1

theorem iso_one : Iso v (1 : GL n K) := ⟨size_one, inv_one (G := GL n K) ▸ size_one⟩

theorem Iso.inv (hA : Iso v A) : Iso v A⁻¹ := ⟨hA.2, inv_inv A ▸ hA.1⟩

theorem Iso.mul (hA : Iso v A) (hv : IsNonarchimedean v) (hB : Iso v B) : Iso v (A * B) := by
  constructor
  · simpa only [one_mul] using hA.1.mul hv hB.1
  · rw [mul_inv_rev]
    simpa only [one_mul] using hB.2.mul hv hA.2

theorem Iso.lcd_zero (hA : Iso v A) (hv : IsNonarchimedean v) : lcd v A = 0 :=
  le_antisymm (by simpa only [one_pow, exp_le_one_iff] using hA.1.det_le hv)
    (by simpa only [one_pow, exp_le_one_iff, lcd_inv, neg_nonpos] using hA.2.det_le hv)

theorem Iso.mk (hv : IsNonarchimedean v) (hA : Size v A 1) (h : v A.val.det = 1) : Iso v A := by
  refine ⟨hA, ?_⟩
  intro i j
  rw [← mul_one (v _), ← h, ← map_mul]
  have Hd := det_updateCol_sum A.val i (fun k => (A⁻¹) k j)
  rw [← smul_eq_mul, ← Hd]
  rw [h, ← Finset.prod_const_one (s := Finset.univ (α := n))]
  apply av_det_le v hv _ (fun _ => 1)
  intro k l
  rw [updateCol_apply]
  split
  · have hone : (A * A⁻¹) k j = ∑ i, (A⁻¹) i j • A k i := by
      rw [Units.val_mul, Matrix.mul_apply]
      exact Finset.sum_congr rfl (fun _ _ => mul_comm ..)
    rw [← hone, mul_inv_cancel]
    exact size_one k j
  · exact hA k l

def Tri (ρ : n → ℕ) (M : Matrix n n K) : Prop :=
  ∀ i j, M i j ≠ 0 → i = j ∨ ρ i < ρ j

theorem Tri.det {ρ : n → ℕ} {M : Matrix n n K} (h : Tri ρ M) :
    M.det = ∏ i, M i i := by
  rw [det_apply', Finset.sum_eq_single_of_mem (1 : Equiv.Perm n) (Finset.mem_univ _) ?_]
  · simp
  intro σ _ hσ
  apply mul_eq_zero_of_right
  by_contra! hn
  apply hσ
  have hm (i) := h (σ i) i (Finset.prod_ne_zero_iff.mp hn i (Finset.mem_univ _))
  ext i
  change σ i = i
  by_contra hi
  apply (Equiv.sum_comp σ ρ).not_lt
  exact Finset.sum_lt_sum
    (fun i _ => (hm i).elim (fun e => le_of_eq (congrArg ρ e)) le_of_lt)
    ⟨i, Finset.mem_univ _, (hm i).resolve_left hi⟩

section echelon

private theorem mul_swap_col (A : GL n K) (i j k l : n) :
    (A * GeneralLinearGroup.swap K i j) k l = A k (Equiv.swap i j l) :=
  congrFun (vecMul_swap i j (A k)) l

private theorem iso_swap (i j : n) : Iso v (GeneralLinearGroup.swap K i j) := by
  have H : Size v (GeneralLinearGroup.swap K i j) 1 := by
    intro k l
    rw [← one_mul (GeneralLinearGroup.swap K i j), mul_swap_col]
    exact size_one k _
  exact ⟨H, H⟩

private theorem shear (hv : IsNonarchimedean v) (i : n) (x : n → K)
    (h : ∀ j, v (x j) ≤ 1) (h0 : x i = 0) :
    ∃ Q : GL n K, Iso v Q ∧ ∀ (A : GL n K) k l, (A*Q) k l = A k l + A k i * x l := by
  let Y : Matrix n n K := .of fun k l => if k = i then x l else 0
  let M : Matrix n n K := 1 + Y
  have hd : M.det = 1 := by
    have ht : Tri (fun j => if j = i then 0 else 1) M := by
      intro k l hn
      refine or_iff_not_imp_left.mpr fun hkl => ?_
      by_cases hk : k = i
      · subst k; simp [Ne.symm hkl]
      · exact (hn (by simp [M, Y, hkl, hk])).elim
    rw [ht.det]
    exact Finset.prod_eq_one fun k _ => by
      by_cases hk : k = i
      · subst k; simp [M, Y, h0]
      · simp [M, Y, hk]
  let Q := GeneralLinearGroup.mkOfDetNeZero M (hd ▸ one_ne_zero)
  refine ⟨Q, Iso.mk hv ?_ ?_, ?_⟩
  · intro k l
    have hY : v (Y k l) ≤ 1 := by
      dsimp [Y]
      split
      · exact h _
      · simp
    exact (hv _ _).trans (max_le (@size_one _ _ _ v _ _ k l) hY)
  · change v M.det = 1
    rw [hd, map_one]
  · intro A k l
    change (A.val * (1 + Y)) k l = _
    rw [mul_add, mul_one, Matrix.add_apply, Matrix.mul_apply]
    simp [Y]

private theorem pivot (hv : IsNonarchimedean v) (A : GL n K)
    (s : Finset n) (hs : s.Nonempty)
    (hzero : ∀ k l, k ∉ s → l ∈ s → A k l = 0) :
    ∃ i ∈ s, ∃ Q : GL n K, Iso v Q ∧
      (∀ k l, l ∉ s → (A*Q) k l = A k l) ∧
      (∀ k l, k ∉ s → l ∈ s → (A*Q) k l = 0) ∧
      (∀ l ∈ s, i ≠ l → (A*Q) i l = 0) ∧
      (∀ k, v ((A*Q) k i) ≤ v ((A*Q) i i)) := by
  obtain ⟨⟨i,j⟩, hij, hmax⟩ :=
    Finset.exists_max_image _ (fun r : n × n => v (A r.1 r.2)) (hs.product hs)
  obtain ⟨hi,hj⟩ := Finset.mem_product.mp hij
  have perm {l} (hl : l ∈ s) : Equiv.swap i j l ∈ s := by
    by_cases hil : l = i
    · rw [hil, Equiv.swap_apply_left]; exact hj
    by_cases hjl : l = j
    · rw [hjl, Equiv.swap_apply_right]; exact hi
    rwa [Equiv.swap_apply_of_ne_of_ne hil hjl]
  let W := GeneralLinearGroup.swap K i j
  let B := A * W
  have b k l : B k l = A k (Equiv.swap i j l) := mul_swap_col ..
  have bz k l hk hl : B k l = 0 := (b k l).trans (hzero _ _ hk (perm hl))
  have bm k l (hl : l ∈ s) : v (B k l) ≤ v (B i i) := by
    by_cases hk : k ∈ s
    · rw [b, b, Equiv.swap_apply_left]
      exact hmax (k,Equiv.swap i j l) (Finset.mem_product.mpr ⟨hk, perm hl⟩)
    rw [bz k l hk hl, map_zero]
    exact v.nonneg _
  let x l := if l ∈ s ∧ i ≠ l then -(B i l / B i i) else 0
  have hx l : v (x l) ≤ 1 := by
    unfold x
    split
    · rename_i hl
      rw [v.map_neg, map_div₀]
      exact div_le_one_of_le₀ (bm _ _ hl.1) (v.nonneg _)
    · simp
  have xi : x i = 0 := ite_eq_right (fun h => h.2 rfl)
  obtain ⟨Y, iy, Hy⟩ := shear hv i x hx xi
  have col k l : (A*(W*Y)) k l = B k l + B k i * x l := by
    rw [← mul_assoc]; exact Hy ..
  refine ⟨i, hi, W*Y, (iso_swap ..).mul hv iy, ?_, ?_, ?_, ?_⟩
  · intro k l hl
    have : x l = 0 := ite_eq_right (fun h => hl h.1)
    rw [col, this, mul_zero, add_zero, b, Equiv.swap_apply_of_ne_of_ne]
    · exact ne_of_mem_of_not_mem hi hl |>.symm
    · exact ne_of_mem_of_not_mem hj hl |>.symm
  · intro k l hk hl
    rw [col, bz _ _ hk hl, bz _ _ hk hi, zero_mul, add_zero]
  · intro l hl hil
    rw [col]
    by_cases h : B i i = 0
    · have hm := bm i l hl
      rw [h, map_zero] at hm
      rw [h, zero_mul, add_zero]
      exact not_not.mp fun h' => (v.pos h').not_ge hm
    · dsimp only [x]
      rw [ite_eq_left (And.intro hl hil), mul_neg, mul_div_cancel₀ _ h, add_neg_cancel]
  · intro k
    rw [col, col i, xi, mul_zero, add_zero, mul_zero, add_zero]
    exact bm _ _ hi

private theorem echelon (hv : IsNonarchimedean v) (A : GL n K)
    (s : Finset n) (hzero : ∀ k l, k ∉ s → l ∈ s → A k l = 0) :
    ∃ (Q : GL n K) (ρ : n → ℕ), Iso v Q ∧ (∀ k, ρ k ≤ s.card) ∧
      (∀ k l, l ∉ s → (A*Q) k l = A k l) ∧
      (∀ k l, l ∈ s → v ((A*Q) k l) ≤ v ((A*Q) l l)) ∧
      (∀ k l, l ∈ s → (A*Q) k l ≠ 0 → k ∈ s ∧ (k = l ∨ ρ k < ρ l)) := by
  induction s using Finset.strongInductionOn generalizing A with | _ s ih =>
  rcases s.eq_empty_or_nonempty with rfl | hs
  · refine ⟨1, fun _ => 0, iso_one, ?_⟩; simp
  obtain ⟨i,hi,Y,iy,yoff,yz,yz',yi⟩ := pivot hv A s hs hzero
  have hz k l (hk : k ∉ s.erase i) (hl : l ∈ s.erase i) : (A*Y) k l = 0 := by
    obtain ⟨hli,hls⟩ := Finset.mem_erase.mp hl
    by_cases e : k = i
    · subst k; exact yz' _ hls hli.symm
    · exact yz _ _ (fun h => hk (Finset.mem_erase.mpr ⟨e,h⟩)) hls
  obtain ⟨Z,ρ,iz,hρ,zoff,zb,zt⟩ := ih _ (Finset.erase_ssubset hi) (A*Y) hz
  have ρlt k : ρ k < s.card := (hρ k).trans_lt (Finset.card_erase_lt_of_mem hi)
  have ci k := zoff k i (Finset.notMem_erase _ _)
  refine ⟨Y*Z, fun k => if k=i then s.card else ρ k, iy.mul hv iz, ?_⟩
  rw [← mul_assoc]
  refine ⟨fun k => ?_, fun k l hl => ?_, fun k l hl => ?_, fun k l hl hn => ?_⟩
  · beta_reduce
    split
    · exact le_rfl
    · exact (ρlt k).le
  · exact (zoff k l (fun h => hl (Finset.mem_erase.mp h).2)).trans (yoff k l hl)
  · by_cases h : l = i
    · subst l; rw [ci, ci]; exact yi k
    · exact zb _ _ (Finset.mem_erase.mpr ⟨h,hl⟩)
  · by_cases h : l = i
    · subst l
      rw [ci] at hn
      have hk : k ∈ s := not_not.mp fun h => hn (yz _ _ h hi)
      refine ⟨hk, or_iff_not_imp_left.mpr fun h => ?_⟩
      simpa only [ite_eq_right h, ite_eq_left] using ρlt k
    · obtain ⟨hk,r⟩ := zt _ _ (Finset.mem_erase.mpr ⟨h,hl⟩) hn
      obtain ⟨hki,hks⟩ := Finset.mem_erase.mp hk
      exact ⟨hks, by simpa only [ite_eq_right hki, ite_eq_right h] using r⟩

end echelon

def Sing (v : AbsoluteValue K ℝ) (A : GL n K) (d : n → Kˣ) : Prop :=
  ∃ P Q, Iso v P ∧ Iso v Q ∧ A = P * dia d * Q

def TDiag (v : AbsoluteValue K ℝ) (A : GL n K) (e : n → Kˣ) : Prop :=
  ∃ Q ρ, Iso v Q ∧ Tri ρ (A*Q).val ∧ ∀ i, (A*Q) i i = (e i : K)

theorem exists_sing_tri (hv : IsNonarchimedean v) (A : GL n K) :
    ∃ d, Sing v A d ∧ TDiag v A d := by
  obtain ⟨Q,ρ,iq,_,_,hb,ht⟩ := echelon hv A Finset.univ (by simp)
  let B := A*Q
  have t : Tri ρ B.val := fun i j h => (ht i j (Finset.mem_univ _) h).2
  have hb' i j : v (B i j) ≤ v (B j j) := hb i j (Finset.mem_univ _)
  have nd : B.val.det ≠ 0 := (GeneralLinearGroup.det B).ne_zero
  rw [t.det, Finset.prod_ne_zero_iff] at nd
  let d i := Units.mk0 (B i i) (nd i (Finset.mem_univ _))
  refine ⟨d, ?_, Q, ρ, iq, t, fun _ => rfl⟩
  let P := B * dia (d⁻¹)
  have bp : P * dia d = B := by dsimp only [P]; rw [map_inv, inv_mul_cancel_right]
  have pd : P.val.det = 1 := by
    apply mul_right_cancel₀ (show (dia d).val.det ≠ 0 from (GeneralLinearGroup.det (dia d)).ne_zero)
    rw [one_mul, ← det_mul, ← Units.val_mul, bp, t.det, dia_val, det_diagonal]
    rfl
  refine ⟨P,Q⁻¹,Iso.mk hv ?_ (by rw [pd,map_one]),iq.inv,?_⟩
  · intro i j
    apply le_of_mul_le_mul_right _ (v.pos (d j).ne_zero)
    rw [one_mul, ← map_mul, ← mul_dia, bp]
    exact hb' i j
  · rw [bp]
    exact (mul_inv_cancel_right A Q).symm

variable {d : n → Kˣ}

theorem exists_sing (hv : IsNonarchimedean v) (A : GL n K) : ∃ d, Sing v A d :=
  (exists_sing_tri hv A).imp fun _ h => h.1

theorem Sing.sum (h : Sing v A d) (hv : IsNonarchimedean v) :
    ∑ i, sp v (d i) = lcd v A := by
  obtain ⟨P,Q,hp,hq,rfl⟩ := h
  rw [lcd_mul, lcd_mul, hp.lcd_zero hv, hq.lcd_zero hv, add_zero, zero_add, lcd_dia]

theorem Sing.size (h : Sing v A d) (hv : IsNonarchimedean v)
    (hbound : ∀ i, sp v (d i) ≤ b) : Size v A (exp b) := by
  obtain ⟨P,Q,hp,hq,rfl⟩ := h
  simpa only [one_mul, mul_one] using (hp.1.mul hv (size_dia d hbound)).mul hv hq.1

theorem Sing.left (h : Sing v A d) (hv : IsNonarchimedean v) (hB : Iso v B) :
    Sing v (B*A) d := by
  obtain ⟨P,Q,hp,hq,rfl⟩ := h
  exact ⟨_, Q, hB.mul hv hp, hq, by simp only [mul_assoc]⟩

theorem Sing.right (h : Sing v A d) (hv : IsNonarchimedean v) (hB : Iso v B) :
    Sing v (A*B) d := by
  obtain ⟨P,Q,hp,hq,rfl⟩ := h
  exact ⟨P, _, hp, hq.mul hv hB, mul_assoc ..⟩

theorem TDiag.left (h : TDiag v A d) (e : n → Kˣ) : TDiag v (dia e * A) (e*d) := by
  obtain ⟨Q,ρ,hq,t,hd⟩ := h
  refine ⟨Q,ρ,hq,?_,?_⟩
  · intro i j hn
    rw [mul_assoc, dia_mul] at hn
    exact t _ _ (right_ne_zero_of_mul hn)
  · intro i
    rw [mul_assoc, dia_mul, hd]
    rfl

theorem TDiag.sum (h : TDiag v A d) (hv : IsNonarchimedean v) :
    ∑ i, sp v (d i) = lcd v A := by
  obtain ⟨Q,ρ,hq,t,hd⟩ := h
  have : lcd v (A*Q) = lcd v A := by rw [lcd_mul, hq.lcd_zero hv, add_zero]
  apply exp_injective
  rw [← this, exp_sum, exp_lcd, t.det, map_prod]
  exact Finset.prod_congr rfl fun i _ => by rw [exp_sp, hd]

end OAI.NumberTheory.Beal.Degree

end
end
end

/- OAI/NumberTheory/Beal/Degree/Determinant.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Degree

open Real Matrix

section hinge

variable {K n : Type} [Field K] [Fintype n] [DecidableEq n]
variable {v : AbsoluteValue K ℝ}
variable {A B : GL n K} {d e : n → Kˣ}

private theorem hinge_max (hv : IsNonarchimedean v)
    (hs : Sing v A d) (he : TDiag v A e) (u : Kˣ) :
    ∑ i, max (sp v (e i)) (sp v u) ≤ ∑ i, max (sp v (d i)) (sp v u) := by
  obtain ⟨R,ρ,ir,t,td⟩ := he
  let M : Matrix n n K := .of fun i j =>
    if sp v u ≤ sp v (e i) then (A*R) i j else if i=j then (u : K) else 0
  have mt : Tri ρ M := by
    intro i j
    unfold M; rw [of_apply]
    split
    · exact t i j
    · split
      · exact fun _ => Or.inl ‹_›
      · exact fun h => (h rfl).elim
  have md : v M.det = exp (∑ i, max (sp v (e i)) (sp v u)) := by
    rw [mt.det, map_prod, exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    unfold M; rw [of_apply]
    split
    · rw [td, max_eq_left ‹_›, exp_sp]
    · rename_i h
      rw [ite_eq_left rfl, max_eq_right (le_of_not_ge h), exp_sp]
  obtain ⟨P,Q,hp,hq,hA⟩ := hs.right hv ir
  rw [← exp_le_exp, ← md, exp_sum]
  have md' : v (M * (Q⁻¹).val).det = v M.det := by
    rw [det_mul, map_mul, ← exp_lcd, hq.inv.lcd_zero hv, exp_zero, mul_one]
  rw [← md']
  apply av_det_le v hv
  intro i j
  by_cases hi : sp v u ≤ sp v (e i)
  · have heq : (M * (Q⁻¹).val) i j = (P * dia d) i j := by
      calc
        _ = (A * R * Q⁻¹) i j := by
          rw [Matrix.mul_apply, Units.val_mul, Matrix.mul_apply]
          exact Finset.sum_congr rfl fun _ _ => by unfold M; rw [of_apply, ite_eq_left hi]
        _ = _ := by rw [hA, mul_inv_cancel_right]
    rw [heq, mul_dia, map_mul]
    apply le_trans (mul_le_of_le_one_left (v.nonneg _) (hp.1 i j))
    rw [← exp_sp]
    exact exp_le_exp.mpr (le_max_left ..)
  · have heq : (M * (Q⁻¹).val) i j = (u : K) * (Q⁻¹) i j := by
      rw [Matrix.mul_apply]
      simp [M, hi, ite_mul]
    rw [heq, map_mul]
    apply le_trans (mul_le_of_le_one_right (v.nonneg _) (hq.2 i j))
    rw [← exp_sp]
    exact exp_le_exp.mpr (le_max_right ..)

private theorem hinge (hv : IsNonarchimedean v)
    (hs : Sing v A d) (he : TDiag v A e) (u : Kˣ) :
    ∑ i, |sp v (e i) - sp v u| ≤ ∑ i, |sp v (d i) - sp v u| := by
  have h (x y : ℝ) : |x-y| = max x y + max x y - x - y := by
    rcases le_total y x with hy | hy
    · rw [abs_of_nonneg (sub_nonneg.mpr hy), max_eq_left hy]
      abel
    · rw [abs_of_nonpos (sub_nonpos.mpr hy), max_eq_right hy]
      abel
  simp_rw [h, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [he.sum hv, hs.sum hv]
  have H := hinge_max hv hs he u
  exact sub_le_sub_right (sub_le_sub_right (add_le_add H H) _) _

private theorem absmid (x y z t : ℝ) (h : x + y = z + z) :
    |z-t| ≤ (|x-t| + |y-t|) / 2 := by
  rw [le_div_iff₀' (by norm_num), ← abs_of_pos (show (0 : ℝ) < 2 from zero_lt_two), ← abs_mul]
  rw [two_mul, sub_add_sub_comm, ← h, ← sub_add_sub_comm]
  exact abs_add_le ..

private def energy (v : AbsoluteValue K ℝ) (d : n → Kˣ) : ℝ :=
  ∑ j, ∑ i, |sp v (d i) - sp v (d j)|

private theorem mid_energy (hv : IsNonarchimedean v)
    (hs : Sing v A d) (r m : n → Kˣ) (hr : Sing v (dia r * A) d)
    (hm : ∀ i, sp v (m i) = sp v (r i) / 2)
    (he : TDiag v (dia m * A) e) :
    energy v e + ∑ i, |sp v (m i)| ≤ energy v d := by
  let a := m⁻¹ * e
  let b := r * a
  have ha := he.left m⁻¹
  rw [map_inv, inv_mul_cancel_left] at ha
  have hb := ha.left r
  let F (u : Kˣ) i := (|sp v (a i) - sp v u| + |sp v (b i) - sp v u|) / 2
  have ea i : sp v (a i) = -sp v (m i) + sp v (e i) := by
    rw [← sp_inv, ← sp_mul]; rfl
  have eb i : sp v (b i) = sp v (m i) + sp v (e i) := by
    rw [show b i = r i * a i from rfl, sp_mul, ea, hm]; ring
  have low u i : |sp v (e i) - sp v u| ≤ F u i :=
    absmid _ _ _ _ (by rw [ea, eb]; abel)
  have spike i : F (e i) i = |sp v (m i)| := by
    unfold F
    rw [ea, eb, add_sub_cancel_right, add_sub_cancel_right, abs_neg, add_self_div_two]
  have high u : ∑ i, F u i ≤ ∑ i, |sp v (d i) - sp v u| := by
    unfold F
    rw [← Finset.sum_div, Finset.sum_add_distrib]
    exact (div_le_div_of_nonneg_right
      (add_le_add (hinge hv hs ha u) (hinge hv hr hb u)) (by norm_num)).trans_eq (add_self_div_two _)
  unfold energy
  calc
    _ ≤ ∑ j, ∑ i, F (e j) i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [← le_sub_iff_add_le', ← Finset.sum_sub_distrib]
      apply le_trans _ (Finset.single_le_sum (fun i _ => sub_nonneg.mpr (low (e j) i))
        (Finset.mem_univ j))
      rw [sub_self, abs_zero, sub_zero, spike]
    _ ≤ ∑ j, ∑ i, |sp v (d i) - sp v (e j)| := Finset.sum_le_sum fun j _ => high (e j)
    _ ≤ _ := by
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun j _ =>
        le_trans (Finset.sum_le_sum fun i _ =>
          (abs_sub_comm (sp v (d j)) _).le.trans (low (d j) i)) (high (d j))

end hinge

section SAT

variable {J K : Type} [Fintype J] [Field K]
variable {D : J → Type} [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)]

structure MatrixPrice (v : AbsoluteValue K ℝ) (f : (∀ j, GL (D j) K) → ℝ) : Prop where
  left (A B : ∀ j, GL (D j) K) (b : J → ℝ) (hb : ∀ j, Size v (A j) (exp (b j))) :
    f (A*B) ≤ f B + ∑ j, b j
  mid (A : ∀ j, GL (D j) K) (r m : ∀ j, D j → Kˣ)
      (hm : ∀ j i, sp v (m j i) = sp v (r j i) / 2) :
    f (fun j => dia (m j) * A j) ≤
      max (f A) (f (fun j => dia (r j) * A j))

variable {v : AbsoluteValue K ℝ} {f : (∀ j, GL (D j) K) → ℝ}

theorem MatrixPrice.iso (hf : MatrixPrice v f) (A B : ∀ j, GL (D j) K) (ha : ∀ j, Iso v (A j)) :
    f (A * B) ≤ f B := by
  simpa using hf.left A B (fun _ => 0) (fun j => exp_zero ▸ (ha j).1)

private def total (v : AbsoluteValue K ℝ) (d : ∀ j, D j → Kˣ) : ℝ := ∑ j, energy v (d j)

private theorem min_energy (hv : IsNonarchimedean v) (f : (∀ j, GL (D j) K) → ℝ)
    (A : ∀ j, GL (D j) K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ B d, f B ≤ f A ∧ (∀ j, lcd v (B j) = lcd v (A j)) ∧
      (∀ j, Sing v (B j) (d j)) ∧
      ∀ C e, f C ≤ f B → (∀ j, lcd v (C j) = lcd v (B j)) →
        (∀ j, Sing v (C j) (e j)) → total v d ≤ total v e + δ := by
  let S : Set ℝ := {x | ∃ B d, f B ≤ f A ∧ (∀ j, lcd v (B j) = lcd v (A j)) ∧
    (∀ j, Sing v (B j) (d j)) ∧ x = total v d}
  have hn : S.Nonempty := by
    choose d hd using fun j => exists_sing hv (A j)
    exact ⟨total v d,A,d,le_rfl,fun _ => rfl,hd,rfl⟩
  have hb : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro _ ⟨_, d, _, _, _, rfl⟩
    unfold total energy
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => abs_nonneg _
  obtain ⟨_,⟨B,d,hf,hl,hd,rfl⟩,h⟩ := exists_lt_of_csInf_lt hn (lt_add_of_pos_right _ hδ)
  refine ⟨B,d,hf,hl,hd,fun C e hc hl' he => ?_⟩
  have heS : total v e ∈ S :=
    ⟨C,e,hc.trans hf,fun j => (hl' j).trans (hl j),he,rfl⟩
  exact h.le.trans (add_le_add_left (csInf_le hb heS) _)

private theorem near_center (hv : IsNonarchimedean v) (ho : Function.Surjective (sp v))
    (hf : MatrixPrice v f) (A : ∀ j, GL (D j) K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ B, f B ≤ f A ∧ (∀ j, lcd v (B j) = lcd v (A j)) ∧
      ∀ U, (∀ j, Iso v (U j)) → f (B * U) ≤ f B →
      ∀ j, Size v (B j * U j * (B j)⁻¹) (exp (2 * δ)) := by
  obtain ⟨B,d,hBA,hBl,hBd,hmin⟩ := min_energy hv f A hδ
  refine ⟨B,hBA,hBl,?_⟩
  intro U hu hu'
  choose r hr using fun j => exists_sing hv (B j * U j * (B j)⁻¹)
  choose P Q hp hq heq using hr
  choose m hm using fun j i => ho (sp v (r j i) / 2)
  let C j := dia (m j) * (Q j * B j)
  have hr j : Sing v (B j * U j * (B j)⁻¹) (r j) := ⟨_,_,hp j,hq j,heq j⟩
  have endpoint j : dia (r j) * (Q j * B j) = (P j)⁻¹ * (B j * U j) := by
    rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, ← mul_assoc, ← heq, inv_mul_cancel_right]
  have hc : f C ≤ f B := by
    apply (hf.mid (Q*B) r m hm).trans
    refine max_le (hf.iso Q B hq) ?_
    rw [show (fun j => dia (r j) * (Q*B) j) = P⁻¹ * (B*U) from funext endpoint]
    exact (hf.iso P⁻¹ (B*U) (fun j => (hp j).inv)).trans hu'
  have hcl j : lcd v (C j) = lcd v (B j) := by
    have m0 : lcd v (dia (m j)) = 0 := by
      rw [lcd_dia]
      simp_rw [hm j]
      rw [← Finset.sum_div, (hr j).sum hv, lcd_mul, lcd_mul, lcd_inv, (hu j).lcd_zero hv,
        (add_zero), add_neg_cancel, zero_div]
    unfold C
    rw [lcd_mul, lcd_mul, m0, (hq j).lcd_zero hv, zero_add, zero_add]
  choose e he het using fun j => exists_sing_tri hv (C j)
  let Dm j := ∑ i, |sp v (m j i)|
  have energy_ok : total v e + ∑ j, Dm j ≤ total v d := by
    unfold total
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    refine mid_energy hv ((hBd j).left hv (hq j)) (r j) (m j) ?_ (hm j) (het j)
    rw [endpoint]
    exact ((hBd j).right hv (hu j)).left hv (hp j).inv
  have cost : ∑ j, Dm j ≤ δ := by
    have := energy_ok.trans (hmin C e hc hcl he)
    exact le_of_add_le_add_left this
  intro j
  have cj : Dm j ≤ δ :=
    (Finset.single_le_sum (f := Dm)
      (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (Finset.mem_univ j)).trans cost
  refine (hr j).size hv (fun i => ?_)
  rw [← div_le_iff₀' (by norm_num), ← hm j i]
  exact (le_abs_self _).trans ((Finset.single_le_sum (f := fun i => |sp v (m j i)|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans cj)

def SpanTest {n Γ : Type} [Fintype n] [DecidableEq n] (v : AbsoluteValue K ℝ)
    (U : Γ → GL n K) (loss : ℝ) : Prop :=
  ∀ (x : n → n → K) (b : ℝ),
    (∀ g, v (∑ i, ∑ j, x i j * U g i j) ≤ exp b) →
    ∀ i j, v (x i j) ≤ exp (b + loss)

private theorem inv_of_span {n Γ : Type} [Fintype n] [DecidableEq n] [Nonempty n]
    (hv : IsNonarchimedean v)
    {U : Γ → GL n K} {loss : ℝ}
    (hs : SpanTest v U loss) (B : GL n K) (b : ℝ)
    (h : ∀ g, Size v (B * U g * B⁻¹) (exp b)) :
    Size v B⁻¹ (exp (b + loss - lcd v B / Fintype.card n)) := by
  obtain ⟨⟨j,i⟩,_,hm⟩ := Finset.exists_max_image Finset.univ
    (fun p : n × n => v (B p.1 p.2)) Finset.univ_nonempty
  have hbm : Size v B (v (B j i)) := fun j i => hm (j,i) (Finset.mem_univ _)
  have lb : exp (lcd v B / Fintype.card n) ≤ v (B j i) := by
    have hn : Fintype.card n ≠ 0 := Fintype.card_ne_zero
    apply le_of_pow_le_pow_left₀ hn (v.nonneg _)
    rw [← exp_nat_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn)]
    exact hbm.det_le hv
  intro k l
  rw [exp_sub, le_div_iff₀' (exp_pos _)]
  apply (mul_le_mul_of_nonneg_right lb (v.nonneg _)).trans
  rw [← map_mul]
  refine hs (fun i k => B j i * (B⁻¹) k l) b ?_ i k
  intro g
  apply le_trans _ (h g j l)
  refine (congrArg v ?_).le
  rw [mul_assoc, Units.val_mul, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Units.val_mul, Matrix.mul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [mul_assoc, mul_comm _ (U g i k)]

open Filter Topology

theorem det_bound [∀ j, Nonempty (D j)]
    (hv : IsNonarchimedean v) (ho : Function.Surjective (sp v)) (hf : MatrixPrice v f)
    {Γ : Type} (U : Γ → ∀ j, GL (D j) K)
    (hu : ∀ g j, Iso v (U g j)) (hi : ∀ B g, f (B * U g) ≤ f B)
    (loss : J → ℝ) (hs : ∀ j, SpanTest v (fun g => U g j) (loss j))
    (A : ∀ j, GL (D j) K) :
    f 1 + ∑ j, (lcd v (A j) / Fintype.card (D j) - loss j) ≤ f A := by
  let fees δ j := 2*δ + loss j - lcd v (A j) / Fintype.card (D j)
  let bound δ := f A + ∑ j, fees δ j
  have ct : Continuous bound :=
    continuous_const.add (continuous_finsetSum _ fun _ _ =>
      ((continuous_const.mul continuous_id').add continuous_const).sub continuous_const)
  have pos (δ : ℝ) (hδ : 0 < δ) : f 1 ≤ bound δ := by
    obtain ⟨B,hBA,hBl,hconj⟩ := near_center hv ho hf A hδ
    rw [← inv_mul_cancel B]
    refine (hf.left _ _ (fees δ) ?_).trans (add_le_add_left hBA _)
    intro j
    unfold fees
    rw [← hBl]
    apply inv_of_span hv (hs j)
    exact fun g => hconj _ (hu g) (hi B g) j
  have clim : Tendsto bound (𝓝[>] 0) (𝓝 (bound 0)) :=
    (ct.tendsto 0).mono_left nhdsWithin_le_nhds
  have atZero : f 1 ≤ bound 0 := ge_of_tendsto clim (eventually_nhdsWithin_of_forall pos)
  rw [← le_sub_iff_add_le, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  simpa only [bound, fees, mul_zero, zero_add, neg_sub] using atZero

end SAT

end OAI.NumberTheory.Beal.Degree

end
end
end

/- OAI/NumberTheory/Beal/Degree/Interpolation.lean -/
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Degree
open Real Finset
open scoped Classical

variable {K : Type} [Field K] {v : AbsoluteValue K ℝ}
variable {S : Subring K}

private def Spread (v : AbsoluteValue K ℝ) (q : ℝ) (s : Finset K) : Prop :=
  ∀ x ∈ s, q ≤ ∏ y ∈ s.erase x, v (x-y)

private theorem Spread.union {q : ℝ} {s t : Finset K}
    (hs : Spread v q s) (ht : Spread v q t) (h : Disjoint s t)
    (hd : ∀ x ∈ s, ∀ y ∈ t, v (x-y) = 1) : Spread v q (s ∪ t) := by
  intro x hx
  rw [erase_union_distrib, prod_union (h.mono (erase_subset _ _) (erase_subset _ _))]
  rcases mem_union.mp hx with hx | hx
  · rw [prod_eq_one (s := t.erase x) fun y hy => hd x hx y (mem_of_mem_erase hy), mul_one]
    exact hs x hx
  · have e (y) (hy : y ∈ s.erase x) : v (x-y) = 1 := by
      rw [← neg_sub y, v.map_neg, hd y (mem_of_mem_erase hy) x hx]
    rw [prod_eq_one e, one_mul]
    exact ht x hx

private theorem tighten
    (hs : ∀ x ∈ S, v x ≤ 1)
    {ϖ : K} (hϖ : ϖ ∈ S) (hp : 0 < v ϖ) (hl : v ϖ < 1) {d : ℕ}
    (hn : ∃ s : Finset K, #s = d+1 ∧ (∀ x ∈ s, x ∈ S) ∧ Spread v (v ϖ ^ d) s)
    {z : K} (hz : z ∈ S) {m : ℕ} (hm : d+d ≤ m) :
    ∃ t : Finset K, #t = d+1 ∧ (∀ x ∈ t, x ∈ S) ∧ Spread v (v ϖ ^ m) t ∧
      ∀ x ∈ t, v (x-z) < 1 := by
  obtain ⟨s,hsd,hsm,hsp⟩ := hn
  let e : K ↪ K := ⟨fun x => z + ϖ*x, fun _ _ h =>
    mul_left_cancel₀ (v.pos_iff.mp hp) (add_left_cancel h)⟩
  refine ⟨s.map e, by rw [card_map, hsd], ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
    exact S.add_mem hz (S.mul_mem hϖ (hsm x hx))
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
    have ee t : v (e x - e t) = v ϖ * v (x - t) := by
      rw [← map_mul, mul_sub]; congr 1; exact add_sub_add_left_eq_sub ..
    rw [← map_erase, prod_map]
    simp_rw [ee]
    rw [prod_mul_distrib, prod_const, card_erase_of_mem hx, hsd, Nat.add_sub_cancel]
    apply (pow_le_pow_of_le_one hp.le hl.le hm).trans
    rw [pow_add]
    exact mul_le_mul_of_nonneg_left (hsp x hx) (pow_nonneg hp.le _)
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
    change v (z + ϖ*x - z) < 1
    rw [add_sub_cancel_left, map_mul]
    exact (mul_le_of_le_one_right hp.le (hs x (hsm x hx))).trans_lt hl

private theorem norm_one (hv : IsNonarchimedean v) {x : K} (h : v (x-1) < 1) : v x = 1 := by
  simpa using hv.add_eq_right_of_lt (AbsoluteValue.map_neg _) (a := x-1) (b := (1 : K)) (by simpa using h)

private theorem tree (hv : IsNonarchimedean v)
    (hs : ∀ x ∈ S, v x ≤ 1)
    {ϖ : K} (hϖ : ϖ ∈ S) (hp : 0 < v ϖ) (hl : v ϖ < 1) (d : ℕ) :
    ∃ s : Finset K, #s = d+1 ∧ (∀ x ∈ s, x ∈ S) ∧ Spread v (v ϖ ^ d) s := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    obtain rfl | hd := d.eq_zero_or_pos
    · exact ⟨{0}, by simp [Spread]⟩
    obtain ⟨s₁, hc₁, hm₁, hp₁, hn₁⟩ :=
      tighten hs hϖ hp hl (ih (d/2) (by omega)) S.one_mem (m := d) (by omega)
    obtain ⟨s₀, hc₀, hm₀, hp₀, hn₀⟩ :=
      tighten hs hϖ hp hl (ih ((d-1)/2) (by omega)) S.zero_mem (m := d) (by omega)
    simp only [sub_zero] at hn₀
    have hx x (h : x ∈ s₁) := norm_one hv (hn₁ x h)
    have dis : Disjoint s₁ s₀ := disjoint_left.mpr fun x h k => (hn₀ x k).ne (hx x h)
    refine ⟨s₁ ∪ s₀, ?_, ?_, hp₁.union hp₀ dis ?_⟩
    · rw [card_union_of_disjoint dis, hc₁, hc₀]; omega
    · exact fun x h => (mem_union.mp h).elim (hm₁ x) (hm₀ x)
    · intro x h y k
      rw [sub_eq_add_neg, hv.add_eq_left_of_lt (AbsoluteValue.map_neg _), hx x h]
      rw [v.map_neg, hx x h]; exact hn₀ y k

open Polynomial in
private theorem extract1 (hv : IsNonarchimedean v) (hs : ∀ x ∈ S, v x ≤ 1)
    {a : ℝ} (ha : 0 < a) (hu : ∃ ϖ ∈ S, v ϖ = exp (-a)) (d : ℕ) :
    ∃ (s : Finset K) (w : s → K),
      (∀ x : s, (x : K) ∈ S ∧ v x = 1) ∧
      (∀ x, v (w x) ≤ exp (2*a*d)) ∧
      ∀ m ≤ d, ∑ x : s, (x : K)^m * w x = if m = d then 1 else 0 := by
  obtain ⟨ϖ,hϖ,e⟩ := hu
  have hp : 0 < v ϖ := e.symm ▸ exp_pos _
  have hl : v ϖ < 1 := by simpa [e] using ha
  obtain ⟨s,hc,hm,hsp,hn⟩ :=
    tighten hs hϖ hp hl (tree hv hs hϖ hp hl d) S.one_mem le_rfl
  refine ⟨s, fun x => (∏ y ∈ s.erase x.val, (x.val - y))⁻¹,
    fun x => ⟨hm _ x.property, norm_one hv (hn _ x.property)⟩, ?_, ?_⟩
  · intro x
    rw [map_inv₀, map_prod, ← one_div]
    apply (one_div_le_one_div_of_le (pow_pos hp _) (hsp _ x.property)).trans
    rw [e, ← exp_nat_mul, one_div, ← exp_neg]
    push_cast; exact (congrArg exp (by ring)).le
  · intro m hmd
    have deg : (X^m : K[X]).degree < #s := by
      rw [degree_X_pow, hc]; exact_mod_cast Nat.lt_succ_of_le hmd
    have := Lagrange.coeff_eq_sum Function.injective_id.injOn deg
    rw [← sum_attach] at this
    simpa only [eval_pow, eval_X, id_eq, div_eq_mul_inv, hc, Nat.add_sub_cancel, coeff_X_pow,
      eq_comm (a := d), attach_eq_univ] using this.symm

theorem interpolate (hv : IsNonarchimedean v) (hs : ∀ x ∈ S, v x ≤ 1)
    {a : ℝ} (ha : 0 < a) (hu : ∃ ϖ ∈ S, v ϖ = exp (-a))
    {ι M : Type} [Fintype ι] [Fintype M]
    (ν : M → ι → ℕ) (hi : Function.Injective ν)
    (d : ℕ) (hd : ∀ m, ∑ i, ν m i = d)
    (c : M → K) {b : ℝ}
    (hc : ∀ x : ι → K, (∀ i, x i ∈ S ∧ v (x i) = 1) →
      v (∑ m, c m * ∏ i, x i ^ ν m i) ≤ exp b)
    (m : M) :
    v (c m) ≤ exp (b + 2*a*d) := by
  choose s w hx hw he using fun i => extract1 hv hs ha hu (ν m i)
  have test (l : M) :
      ∑ x : ∀ i, s i, (∏ i, (x i : K)^ν l i) * (∏ i, w i (x i)) =
        if l = m then 1 else 0 := by
    simp_rw [← prod_mul_distrib]
    rw [← Fintype.prod_sum (fun i x => (x.val)^ν l i * w i x)]
    split
    · subst l
      exact prod_eq_one fun i _ => (he i _ le_rfl).trans (ite_eq_left rfl)
    · rename_i h
      obtain ⟨i,hil⟩ : ∃ i, ν l i < ν m i := by
        by_contra! hh
        have e := (sum_eq_sum_iff_of_le (fun i _ => hh i)).mp ((hd m).trans (hd l).symm)
        exact h (hi (funext fun i => (e i (mem_univ i)).symm))
      exact prod_eq_zero (mem_univ i) ((he i _ hil.le).trans (ite_eq_right hil.ne))
  have formula :
      ∑ x : ∀ i, s i, (∑ l, c l * ∏ i, (x i : K)^ν l i) * ∏ i, w i (x i) = c m := by
    simp_rw [sum_mul, mul_assoc]
    rw [sum_comm]
    simp [← mul_sum, test]
  rw [← formula]
  apply av_sum_le hv (exp_pos _).le
  intro x _
  rw [map_mul, exp_add]
  refine mul_le_mul (hc _ fun i => hx i _) ?_ (v.nonneg _) (exp_pos _).le
  rw [map_prod, ← hd m, Nat.cast_sum, mul_sum, exp_sum]
  exact prod_le_prod₀ (fun _ _ => v.nonneg _) (fun i _ => hw i _)

end OAI.NumberTheory.Beal.Degree

end
end
end
