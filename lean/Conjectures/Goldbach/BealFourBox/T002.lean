import Mathlib
import Conjectures.Goldbach.BealFourBox.A000
import Conjectures.Goldbach.BealFourBox.A001
import Conjectures.Goldbach.BealFourBox.B002
import Conjectures.Goldbach.BealFourBox.B003
import Conjectures.Goldbach.BealFourBox.B005
import Conjectures.Goldbach.BealFourBox.G000
import Conjectures.Goldbach.BealFourBox.G002
import Conjectures.Goldbach.BealFourBox.T001
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.PriceView
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.TensorLayout

/-
SPDX-License-Identifier: Apache-2.0
OpenAI/math, d8a83e95f2784780115951f4e26343f0de305676.
Adapted for v4.36.0 by cyanseek; files listed below combined,
scopes and dependencies adjusted, explicit proofs and data.
See https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/LICENSE
-/

-- OAI.NumberTheory.Beal.Degree.Exposed
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Degree
open Filter Topology Profile MeasureTheory Cone Segre ProbeCalculus
variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
    {Ω : Type} (u : Ultrafilter Ω) (L : Ω → LocalModel B p) (b : Ω → ℝ)
    (S : Sector) (d h : ℝ) [Costs]
omit [Costs] in
private theorem query_leg (L : LocalModel B p) (s : ℝ) (i : LocalModel.ι B) :
    L.queryLeg .id s i =
      Leg.power L.lab ((L.lab.scl s) • L.lift i) := by
  unfold LocalModel.queryLeg LocalModel.powerLeg
  simp
  rfl
private theorem single_len (hb : Tendsto b u atTop) (s : Unit → ℝ) (hs : 0 < s ()) :
    oneCost u L b S (up d) (fun _ => up h) s =
      Asymptotic.pack u _ (fun ω => ((L ω).ask S (up d) (up h) (s () / b ω)).len) := by
  let f ω i := ((L ω).queryBody .id (up d) (up h) (s () / b ω) i).cost (Env.atom S _)
  refine Eq.trans (Eq.trans ?_ (Asymptotic.pack_mk u (LocalModel.U B) f).symm) ?_
  · simp [oneCost, f, LocalModel.queryBody, query_leg]
    rfl
  · apply Asymptotic.pack_congr
    filter_upwards [hb.eventually (eventually_ge_atTop 0)] with ω hω
    rw [LocalModel.ask, LocalModel.query_def, Probe.len_ofBody _ (LocalModel.BoseImpl.valid_query (div_nonneg hs.le hω))]
omit [Costs] in
private theorem roof_eq (s : Unit → ℝ) (r : ℝ) :
    roof (fun _ => h) s r = max (h - s () / r) 0 := by
  simp [roof, max_comm]
omit [Costs] in
private theorem load_eq (s : Unit → ℝ) (hh : 0 < h) (hs : 0 < s ()) :
    ∫ r, Segre.load (fun _ => h) s () r ∂logHaar = h / s () := by
  rw [show h / s () = (s () / h)⁻¹ from (inv_div ..).symm,
    ← logHaar_integral_Ioi_inv (div_pos hs hh), ← Measure.restrict_congr_set Ioi_ae_eq_Ici.symm,
    ← integral_indicator measurableSet_Ici]
  apply integral_congr_ae
  filter_upwards [logHaar_ae_pos] with r hr
  simp only [Segre.load, roof_eq, max_eq_left_iff, sub_nonneg, div_le_iff₀ hr,
    ← div_le_iff₀' hh, Set.indicator, Set.mem_Ici]
theorem exposed [Bose] (hb : Tendsto b u atTop) (s : Unit → ℝ)
    (hd : d < h) (hs : 0 < s ()) :
    Exposed u L b S (up d) (fun _ => up h) s (fun _ => (h-d)*S.mass/s ()) := by
  rintro ⟨⟩
  have hh := sub_pos.mpr hd
  let H : Unit → ℝ := fun _ => h-d
  have der := (Segre.exposure H s (fun _ _ _ => rfl) () hh hs).2.const_mul S.mass
  rw [load_eq (h-d) s hh hs, mul_neg, ← mul_div_assoc, mul_comm S.mass] at der
  refine ⟨_, der, ?_⟩
  filter_upwards [lt_mem_nhds (neg_lt_zero.mpr hs)] with t ht
  let t' : Unit → ℝ := s + Pi.single () t
  have hp : 0 < t' () := by simpa [t'] using neg_lt_iff_pos_add'.mp ht
  have hi := (radial_roof H t' (fun | () => hp)).logIntegrable_sub
    (radial_roof H s (fun | () => hs)) |t| fun _ hr => by
      simpa [t'] using roof_lip H s () t 0 hr
  refine (congrArg₂ (· - ·) (single_len _ _ _ _ _ _ hb t' hp) (single_len _ _ _ _ _ _ hb s hs)).trans ?_
  refine (map_sub ..).symm.trans ?_
  have he := Asymptotic.mk_eq_const.mpr (Bose.tends_μ L S hb hi)
  apply Eq.trans _ (Asymptotic.outer_const _ (LocalModel.U B) _)
  rw [← he, ← Asymptotic.pack_const]
  apply Asymptotic.pack_congr
  filter_upwards [hb.eventually (eventually_gt_atTop 0)] with ω hω
  have cap := (L ω).bose
  simp only [H, roof_eq, Pi.sub_apply]
  rw [integral_sub (cap.integrable_hinge _ _ _ hp) (cap.integrable_hinge _ _ _ hs),
    map_sub, ← cap.cap_ask _ (up d) _ hω hp, ← cap.cap_ask _ (up d) _ hω hs,
    Probe.cap, Probe.cap, sub_sub_sub_cancel_right, up_sub, add_sub_cancel]
end OAI.NumberTheory.Beal.Degree
end
end
end

-- OAI.NumberTheory.Beal.Degree.SingularValues
-- Copyright (c) 2023 Antoine Chambert-Loir. All rights reserved.
-- Authors: Antoine Chambert-Loir
-- Copyright (c) 2022 María Inés de Frutos-Fernández. All rights reserved.
-- Authors: María Inés de Frutos-Fernández
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Degree
open Real Matrix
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
  · rw [show (A * B)⁻¹ = B⁻¹ * A⁻¹ by group]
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

-- OAI.NumberTheory.Beal.Degree.Determinant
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
      rw [← Finset.sum_div, (hr j).sum hv, lcd_mul, lcd_mul, lcd_inv, (hu j).lcd_zero hv, add_zero, add_neg_cancel, zero_div]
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

-- OAI.NumberTheory.Beal.Degree.Tensor
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Degree
open Cone Real Matrix OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
structure Stage (L : PriceModel) (X J : Type) where
  c : Fam L.K X
  h : J → Plane
variable {L : PriceModel} {X J : Type} {D E : J → Type}
abbrev Lines (L : PriceModel) (X : Type) {J : Type} (D : J → Type) :=
  ∀ j, X → D j → L.K
def Lines.act [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)]
    (f : Lines L X D) (A : ∀ j, GL (D j) L.K) :
    Lines L X D := fun j x => (A j).val *ᵥ f j x
section
variable [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)] (f : Lines L X D)
@[simp] theorem Lines.act_one : f.act 1 = f := by funext j x; simp [act]
theorem Lines.act_mul (A B : ∀ j, GL (D j) L.K) : f.act (A*B) = (f.act B).act A := by
  funext j x
  simp [act]
theorem Lines.act_dia (r : ∀ j, D j → L.Kˣ) (j : J) (x : X) (k : D j) :
    f.act (fun j => dia (r j)) j x k = r j k * f j x k := by
  simp [act, dia, mulVec_diagonal]
end
namespace Stage
variable [Fintype J] (S : Stage L X J)
section basic
variable [∀ j, Finite (D j)]
abbrev fam (f : Lines L X D) : Fam L.K X :=
  S.c.tmul (Fam.tpi (fun j => Fam.atom (S.h j) (fun k x => f j x k)))
def val (f : Lines L X D) : WithBot ℝ :=
  L.price.val (S.fam f).lay (S.fam f).total
theorem total_apply [Fintype X] (f : Lines L X D) (p : S.c.idx × (∀ j, D j)) :
    (S.fam f).total p = ∑ x, S.c.coeff x p.1 * ∏ j, f j x (p.2 j) :=
  Fam.total_apply _ _
variable [Finite X] {f : Lines L X D}
theorem val_scale (f g : Lines L X D) (a : J → L.K) (ha : ∀ j, a j ≠ 0)
    (he : ∀ j x k, g j x k = a j * f j x k) :
    S.val g = S.val f + ↑(∑ j, log (L.av (a j))) := by
  let := Fintype.ofFinite X
  have e : (S.fam g).total = (∏ j, a j) • (S.fam f).total := by
    funext p
    simp [total_apply, he, Finset.prod_mul_distrib, Finset.mul_sum, mul_left_comm]
  rw [val, e, FlexPrice.val_smul, add_comm]
  congr 1
  rw [map_prod, logBot_prod, WithBot.coe_sum]
  exact Finset.sum_congr rfl fun j _ => logBot_of_ne_zero (L.av.pos (ha j)).ne'
theorem val_eq_ord [Nonempty X]
    (M : J → Leg L X) {b : Body L X} (hc : b.Gen S.c) (hb : b.Sep)
    (hf : ∀ j, (M j).Gen (fun k x => f j x k)) :
    S.val f = ↑(b + ∑ j, (M j).atSite (S.h j)).ord := by
  have g := hc.add (Body.gen_sum (fun j => (hf j).atSite (S.h j)))
  exact Proof.val_ord g (hb.add_right _)
theorem val_mono [∀ j, Finite (E j)] {g : Lines L X E}
    (h : ∀ j k, (fun x => f j x k) ∈
      Submodule.span L.int (Set.range (fun i x => g j x i))) :
    S.val f ≤ S.val g := by
  refine Proof.val_le_of_sim ((Fam.sim_refl S.c).tmul (Fam.Sim.tpi fun j => ?_))
  let := Fintype.ofFinite (E j)
  choose a ha using fun k => (Submodule.mem_span_range_iff_exists_fun _).mp (h j k)
  refine Fam.sim_iff.mpr ⟨(fun p => a p.2 p.1), Layout.At.pure (s := S.h j) ?_, ?_⟩
  · intro p q h; dsimp only; rw [h.1 rfl, h.2 rfl]
  · intro x k
    refine (congrFun (ha k).symm x).trans ?_
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
theorem val_le_ord [Nonempty X]
    (M : J → Leg L X) {b : Body L X} (hc : b.Gen S.c) (hb : b.Sep)
    (hf : ∀ j k, (fun x => f j x k) ∈ (M j).space) :
    S.val f ≤ ↑(b + ∑ j, (M j).atSite (S.h j)).ord := by
  choose n g hg using fun j => (M j).exists_gen
  rw [← S.val_eq_ord (f := fun j x k => g j k x) M hc hb hg]
  exact S.val_mono (fun j k => (hg j).symm.le (hf j k))
theorem val_le_reindex {g : Lines L X D}
    (e : Equiv.Perm X)
    (hc : (S.c.comap e).Sim L.int S.c)
    (hf : ∀ j x, f j x = g j (e x)) :
    S.val f ≤ S.val g := by
  have hs : ((S.fam g).comap e).Sim L.int (S.fam f) := by
    rw [show f = fun j x => g j (e x) from funext fun j => funext (hf j)]
    exact hc.tmul (Fam.sim_refl (Fam.tpi (fun j => Fam.atom (S.h j)
      (fun k x => g j (e x) k))))
  have ht : ((S.fam g).comap e).total = (S.fam g).total := by
    let := Fintype.ofFinite X
    funext p
    rw [Fam.total_apply, Fam.total_apply]
    exact Fintype.sum_equiv e _ _ fun _ => rfl
  rw [val, val, ← ht]
  exact Proof.val_le_of_sim hs
end basic
section proj
variable [Finite X] [∀ j, Finite (D j)]
variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty A]
theorem proj {s : Finset Plane}
    (hs : s.Nonempty)
    (hc : S.c.lay.supp ⊆ s)
    (hh : ∀ j, S.h j ∈ s)
    (label : ∀ j, D j → A) (f : Lines L X D) :
    ∃ d : J → A, S.val f ≤
      S.val (fun j x k => if label j k = d j then f j x k else 0) +
      ↑(Flat.width s * log (Nat.card (J → A))) := by
  classical
  have hL : (S.fam f).lay.supp ⊆ s := by
    refine (Layout.supp_prod ..).trans (Set.union_subset hc ?_)
    refine (Layout.supp_pi ..).trans (Set.iUnion_subset fun j => ?_)
    exact (Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr (hh j))
  let F (d : J → A) : Lines L X D := fun j x k =>
    if label j k = d j then f j x k else 0
  have hsum : ∑ d, (S.fam (F d)).total = (S.fam f).total := by
    let := Fintype.ofFinite X
    funext p
    refine (Finset.sum_apply p _ (fun d => (S.fam (F d)).total)).trans ?_
    rw [Finset.sum_eq_single (fun j => label j (p.2 j))]
    · simp [total_apply, F]
    · intro d _ hd
      obtain ⟨j,hj⟩ := Function.ne_iff.mp hd.symm
      rw [total_apply]
      exact Finset.sum_eq_zero fun x _ => mul_eq_zero_of_right _
        (Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj))
    · simp
  rw [Nat.card_eq_fintype_card, val, ← hsum]
  exact L.price.exists_term hs hL _
end proj
variable [Finite X] [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)]
theorem val_act_le (f : Lines L X D) (A : ∀ j, GL (D j) L.K) (b : J → ℝ)
    (hb : ∀ j, Size L.av (A j) (exp (b j))) :
    S.val (f.act A) ≤ S.val f + ↑(∑ j, b j) := by
  choose a ha using fun j => L.onto _ (exp_pos (b j))
  have n (j) : a j ≠ 0 := L.av.pos_iff.mp (by rw [ha]; exact exp_pos _)
  let g : Lines L X D := fun j x k => a j * f j x k
  have e := S.val_scale f g a n (fun _ _ _ => rfl)
  simp_rw [ha, log_exp] at e
  rw [← e]
  refine S.val_mono fun j k => ?_
  have hi (i) : A j k i / a j ∈ L.int := by
    rw [L.mem_int, map_div₀, ha, div_le_one (exp_pos _)]
    exact hb j k i
  apply (Submodule.mem_span_range_iff_exists_fun _).mpr
  refine ⟨fun i => ⟨_,hi i⟩, ?_⟩
  funext x
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (A j k i / a j) * (a j * _) = _
  rw [← mul_assoc, div_mul_cancel₀ _ (n j)]
private theorem val_half {Y : Type} [Finite Y] (M : Layout Plane Y)
    (T d₀ d₁ : Y → L.K)
    (h₀ : M.Pure d₀) (h₁ : M.Pure d₁)
    (n₀ : ∀ y, d₀ y ≠ 0) (n₁ : ∀ y, d₁ y ≠ 0)
    (hn : ∀ y, log (L.av (d₀ y)) + log (L.av (d₁ y)) = 0) :
    L.price.val M T ≤ max (L.price.val M (T*d₀)) (L.price.val M (T*d₁)) := by
  by_cases h : T = 0
  · simp [h]
  obtain ⟨y,hy⟩ := Function.ne_iff.mp h
  rw [L.price.val_eq_real _ h,
    L.price.val_eq_real _ (Function.ne_iff.mpr ⟨y,mul_ne_zero hy (n₀ y)⟩),
    L.price.val_eq_real _ (Function.ne_iff.mpr ⟨y,mul_ne_zero hy (n₁ y)⟩),
    ← WithBot.coe_max, WithBot.coe_le_coe]
  have k := L.core.diag (M.map (fun a => (a,a))) T d₀ d₁
    (t := 1/2) (by constructor <;> norm_num) (h₀.map _) (h₁.map _) n₀ n₁
    (fun y => by linear_combination hn y / 2)
  simp only [← Layout.map_comp, Function.comp_def, ← add_smul,
    sub_add_cancel, one_smul, show M.map (fun x => x) = M from M.map_id] at k
  apply k.trans
  generalize L.price.real M (T * d₀) = x, L.price.real M (T * d₁) = z
  linarith only [le_max_left x z, le_max_right x z]
theorem val_mid_aux (f : Lines L X D)
    (r s : ∀ j, D j → L.Kˣ)
    (hn : ∀ j i, sp L.av (r j i) + sp L.av (s j i) = 0) :
    S.val f ≤ max (S.val (f.act (fun j => dia (r j)))) (S.val (f.act (fun j => dia (s j)))) := by
  let d (t : ∀ j, D j → L.Kˣ) (p : (S.fam f).idx) := ∏ j, (t j (p.2 j) : L.K)
  have pure (t) : (S.fam f).lay.Pure (d t) :=
    Layout.pure_prod fun j _ => Layout.At.pure (s := S.h j) fun p q h =>
      congrArg (fun k => (t j k : L.K)) (h.2 j rfl)
  have ne (t) (p) : d t p ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun _ _ => Units.ne_zero _)
  have e (t) : (S.fam (f.act (fun j => dia (t j)))).total = (S.fam f).total * d t := by
    let := Fintype.ofFinite X
    funext p
    rw [Pi.mul_apply, total_apply, total_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [d, Lines.act_dia, Finset.prod_mul_distrib]
    ac_rfl
  unfold val
  rw [e, e]
  apply val_half _ _ _ _ (pure r) (pure s) (ne r) (ne s)
  intro p
  unfold d
  rw [map_prod, map_prod, log_prod, log_prod, ← Finset.sum_add_distrib]
  · exact Finset.sum_eq_zero fun j _ => hn j _
  all_goals exact fun _ _ => L.av.eq_zero.not.mpr (Units.ne_zero _)
theorem val_mid (f : Lines L X D)
    (r m : ∀ j, D j → L.Kˣ)
    (hm : ∀ j i, sp L.av (m j i) = sp L.av (r j i) / 2) :
    S.val (f.act (fun j => dia (m j))) ≤
      max (S.val f) (S.val (f.act (fun j => dia (r j)))) := by
  have h := S.val_mid_aux (f.act (fun j => dia (m j))) m⁻¹ (r*m⁻¹) (by
    intro j i
    simp only [Pi.inv_apply, Pi.mul_apply, sp_inv, sp_mul, hm]
    ring)
  rw [← Lines.act_mul, ← Lines.act_mul] at h
  rw [show (fun j => dia (m⁻¹ j)) * (fun j => dia (m j)) = 1 by
        funext; simp,
      show (fun j => dia ((r*m⁻¹) j)) * (fun j => dia (m j)) = fun j => dia (r j) by
        funext; simp,
      Lines.act_one] at h
  exact h
variable {W : Type} (f : W → Lines L X D)
private theorem compare (A B : ∀ j, GL (D j) L.K) : ∃ t : ℝ, ∀ w,
    S.val ((f w).act A) ≤ S.val ((f w).act B) + ↑t := by
  have size (j) : ∃ t : ℝ, Size L.av ((A * B⁻¹) j) (exp t) := by
    obtain ⟨t,ht⟩ := (Set.finite_range (fun p : D j × D j =>
      L.av ((A * B⁻¹) j p.1 p.2))).bddAbove
    exact ⟨t, fun k i => (ht ⟨(k,i),rfl⟩).trans (add_one_le_exp t |>.trans' (by linarith))⟩
  choose b hb using size
  refine ⟨∑ j, b j, fun w => ?_⟩
  rw [← inv_mul_cancel_right A B, Lines.act_mul]
  exact S.val_act_le _ _ b hb
private theorem sup_real {w₀ : W} {A : ∀ j, GL (D j) L.K} {m : ℝ}
    (hn : S.val (f w₀) ≠ ⊥) (hm : ∀ w, S.val ((f w).act A) ≤ ↑m)
    (B : ∀ j, GL (D j) L.K) :
    ∃ t : ℝ, (∀ w, S.val ((f w).act B) ≤ ↑t) ∧
      ∀ x : ℝ, (∀ w, S.val ((f w).act B) ≤ ↑x) → t ≤ x := by
  have : Nonempty W := ⟨w₀⟩
  have hb : BddAbove (Set.range (fun w => S.val ((f w).act B))) := by
    obtain ⟨t, ht⟩ := S.compare f B A
    exact ⟨↑m + ↑t, Set.forall_mem_range.mpr (fun w =>
      (ht w).trans (add_le_add (hm w) le_rfl))⟩
  have h := isLUB_ciSup hb
  have hn' : (⨆ w, S.val ((f w).act B)) ≠ ⊥ := by
    obtain ⟨t,ht⟩ := S.compare f 1 B
    intro he
    have h0 := (ht w₀).trans (add_le_add (h.1 (Set.mem_range_self w₀)) le_rfl)
    exact hn (by simpa [he] using h0)
  obtain ⟨t,e⟩ := WithBot.ne_bot_iff_exists.mp hn'
  rw [← e] at h
  exact ⟨t, fun w => h.1 ⟨w,rfl⟩, fun x hx =>
    WithBot.coe_le_coe.mp (h.2 (Set.forall_mem_range.mpr hx))⟩
theorem det [∀ j, Nonempty (D j)]
    {Γ : Type} (U : Γ → ∀ j, GL (D j) L.K)
    (hu : ∀ g j, Iso L.av (U g j))
    (hsymm : ∀ w g, ∃ w' : W, ∃ e : Equiv.Perm X,
      (S.c.comap e).Sim L.int S.c ∧ ∀ j x, (f w).act (U g) j x = f w' j (e x))
    (loss : J → ℝ) (hs : ∀ j, SpanTest L.av (fun g => U g j) (loss j))
    (A : ∀ j, GL (D j) L.K) (w₀ : W)
    {r t : ℝ}
    (lo : ↑r ≤ S.val (f w₀))
    (hi : ∀ w, S.val ((f w).act A) ≤ ↑t) :
    r + ∑ j, (lcd L.av (A j) / Fintype.card (D j) - loss j) ≤ t := by
  choose P leP Ple using S.sup_real f ((WithBot.bot_lt_coe r).trans_le lo).ne' hi
  have hP : MatrixPrice L.av P := by
    constructor
    · intro A B b hb
      refine Ple _ _ (fun w => ?_)
      rw [Lines.act_mul, WithBot.coe_add]
      exact (S.val_act_le _ A b hb).trans (add_le_add (leP B w) le_rfl)
    · intro B r m hm
      refine Ple _ _ (fun w => ?_)
      change S.val ((f w).act ((fun j => dia (m j)) * B)) ≤ _
      rw [Lines.act_mul, WithBot.coe_max]
      refine (S.val_mid _ r m hm).trans (max_le_max (leP B w) ?_)
      rw [← Lines.act_mul]
      exact leP _ w
  have rP : r ≤ P 1 :=
    WithBot.coe_le_coe.mp (lo.trans (by simpa using leP 1 w₀))
  have symm B g : P (B * U g) ≤ P B := by
    refine Ple _ _ (fun w => ?_)
    obtain ⟨w', e, he, hf⟩ := hsymm w g
    rw [Lines.act_mul]
    refine le_trans (S.val_le_reindex e he ?_) (leP B w')
    intro j x
    exact congrArg ((B j).val.mulVec ·) (hf j x)
  have ho := sp_surjective L.av L.onto
  exact (add_le_add rP le_rfl).trans ((det_bound L.ultra ho hP U hu symm loss hs A).trans
    (Ple A t hi))
end Stage
end OAI.NumberTheory.Beal.Degree
end
end
end

-- OAI.NumberTheory.Beal.Degree.Action
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Degree
open OAI.Combinatorics
open OAI.NumberTheory.Transcendence.PolyAction Matrix
variable {n : ℕ}
variable {R S : Type} [CommSemiring R] [CommSemiring S]
namespace Homog
variable {d : ℕ}
def idx (m : WeakComposition n d) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm m.val
@[simp] theorem idx_apply (m : WeakComposition n d) (j : Fin n) : idx m j = m.val j := rfl
theorem idx_inj : Function.Injective (idx (n := n) (d := d)) :=
  Finsupp.equivFunOnFinite.symm.injective.comp Subtype.val_injective
variable (d) (A B : Matrix (Fin n) (Fin n) R)
def mat : Matrix (WeakComposition n d) (WeakComposition n d) R :=
  subMat idx idx (affine A 0)
theorem closed : ClosedOn (idx (d := d)) (idx (d := d)) (affine A 0) := by
  intro m k hk
  have e : k.degree = (idx m).degree := by
    rw [Finsupp.degree_eq_weight_one]
    exact weight_eq_of_mem_support_monoEval_affine _ _ (by simp) (by simp) hk
  simp only [Finsupp.degree_eq_sum, idx_apply, m.property] at e
  exact ⟨⟨k,e⟩, by ext; rfl⟩
@[simp] theorem mat_one : mat d (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  rw [mat, affine_one, subMat_X _ idx_inj]
theorem mat_mul : mat d (A*B) = mat d A * mat d B := by
  unfold mat
  rw [subMat_mul_of_closed idx_inj (closed d A)]
  simp_rw [bind₁_affine_affine, mulVec_zero, add_zero]
theorem mat_map (φ : R →+* S) : (mat d A).map φ = mat d (A.map φ) := by
  simp [mat, map_subMat, map_affine, Function.comp_def]
  rfl
def mon (x : Fin n → R) (m : WeakComposition n d) : R :=
  ∏ j, x j ^ m.val j
theorem monoEval_idx (x : Fin n → R) (m : WeakComposition n d) :
    monoEval (idx m) x = mon d x m := monoEval_prod _ _
theorem action (x : Fin n → R) : mat d A *ᵥ mon d x = mon d (A *ᵥ x) := by
  have e := subMat_mulVec_monoEval idx_inj (closed d A) x
  simp_rw [monoEval_idx, eval_affine, add_zero] at e
  exact e
theorem mat_diagonal (x : Fin n → R) :
    mat d (diagonal x) = diagonal (mon d x) := by
  ext a b
  simp [mat, subMat_apply, monoEval_affine_diagonal, monoEval_idx,
    MvPolynomial.coeff_monomial, idx_inj.eq_iff, diagonal_apply]
variable [NeZero n]
def hub : WeakComposition n d :=
  ⟨Pi.single 0 d, by simp [Pi.single_apply]⟩
theorem mon_zero (x : Fin n → R) : mon d x (hub d) = x 0 ^ d := by
  simp [mon, hub, Pi.single_apply]
theorem mon_single : mon d (Pi.single (0 : Fin n) (1 : R)) = Pi.single (hub d) 1 := by
  funext m
  by_cases hm : m = hub d
  · rw [hm, Pi.single_eq_same, mon_zero, Pi.single_eq_same, one_pow]
  rw [Pi.single_eq_of_ne hm]
  obtain ⟨i, hi, hp⟩ : ∃ i ≠ 0, m.val i ≠ 0 := by
    by_contra! h
    apply hm
    have e : m.val 0 = d :=
      (Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _) (fun _ _ hi => h _ hi)).symm.trans m.2
    exact Subtype.ext (funext fun i => by
      by_cases hi : i = 0 <;> simp [hub, hi, e, h])
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [Pi.single_eq_of_ne hi, zero_pow hp])
theorem toHub (h : ∀ i, A i 0 = 1) (m : WeakComposition n d) :
    mat d A m (hub d) = 1 := by
  have e := congrFun (action d A (Pi.single 0 1)) m
  rw [mon_single] at e
  simpa [mon, h] using e
open MvPolynomial in
theorem fromHub (h : ∀ i, A 0 i = 1) (m : WeakComposition n d) :
    mat d A (hub d) m = (Nat.multinomial Finset.univ m.val : R) := by
  have ha : affine A 0 0 = ∑ i, X i := by simp [affine, h]
  rw [mat, subMat_apply, monoEval_idx, mon_zero, ha]
  unfold MvPolynomial.coeff
  rw [coeff_sum_X_pow_of_fintype,
    Finsupp.sum_fintype _ _ (fun _ => rfl)]
  simp only [idx_apply, m.property, ↓reduceIte]
  rw [← Finsupp.multinomial_of_support_subset (Finset.subset_univ _)]
  rfl
end Homog
open OAI.NumberTheory.Transcendence.MatrixApprox
abbrev Keys {I : Type} (n : ℕ) (d : I → ℕ) := ∀ i, WeakComposition n (d i)
variable {I : Type} [Fintype I] (d : I → ℕ)
variable (G : I → GL (Fin n) R)
def blockMon (x : I → Fin n → R) (m : Keys n d) : R :=
  ∏ i, ∏ j, x i j ^ (m i).val j
variable [DecidableEq I]
def rep : (I → GL (Fin n) R) →* GL (Keys n d) R :=
  MonoidHom.toHomUnits {
    toFun := fun G => piKronecker (fun i => Homog.mat (d i) (G i).val)
    map_one' := by simp
    map_mul' := by
      intro G H
      simp only [Pi.mul_apply, Units.val_mul, Homog.mat_mul]
      exact piKronecker_mul .. }
theorem rep_apply (m l : Keys n d) :
    rep d G m l = ∏ i, Homog.mat (d i) (G i).val (m i) (l i) := rfl
theorem rep_action (x : I → Fin n → R) :
    (rep d G).val *ᵥ blockMon d x = blockMon d (fun i => (G i).val *ᵥ x i) := by
  have e := piKronecker_mulVec (fun i => Homog.mat (d i) (G i).val)
    (fun i => Homog.mon (d i) (x i))
  simp_rw [Homog.action] at e
  exact e
theorem rep_diagonal (x : I → Fin n → R) (hg : ∀ i, (G i).val = diagonal (x i)) :
    (rep d G).val = diagonal (blockMon d x) := by
  change piKronecker (fun i => Homog.mat (d i) (G i).val) = _
  simp_rw [hg, Homog.mat_diagonal]
  exact piKronecker_diagonal _
end OAI.NumberTheory.Beal.Degree
end
end
end

-- OAI.NumberTheory.Beal.Degree.LegSum
section
section
namespace OAI.NumberTheory.Beal.Cone.Leg
variable {L : PriceModel} {X Y : Type} {ι : Type*}
theorem space_sum (s : Finset ι) (M : ι → Leg L X) :
    (∑ i ∈ s, M i).space = ∏ i ∈ s, (M i).space := by
  classical
  induction s using Finset.induction_on <;> simp [*]
theorem comap_sum (s : Finset ι) (M : ι → Leg L X) (p : Y → X) :
    (∑ i ∈ s, M i).comap p = ∑ i ∈ s, (M i).comap p :=
  map_sum (⟨⟨fun m : Leg L X => m.comap p, comap_zero _⟩,
    fun _ _ => comap_add ..⟩ : Leg L X →+ Leg L Y) M s
theorem place_sum (s : Finset ι) (M : ι → Leg L X) (a : Plane) :
    (∑ i ∈ s, M i).atSite a = ∑ i ∈ s, (M i).atSite a :=
  map_sum (⟨⟨fun m : Leg L X => m.atSite a, atSite_zero _⟩,
    fun _ _ => atSite_add ..⟩ : Leg L X →+ Body L X) M s
theorem prod_mem_sum (s : Finset ι) {M : ι → Leg L X} {f : ι → X → L.K}
    (hf : ∀ i ∈ s, f i ∈ (M i).space) :
    ∏ i ∈ s, f i ∈ (∑ i ∈ s, M i).space := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact one _
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, space_add]
    exact Submodule.mul_mem_mul (hf a (Finset.mem_insert_self ..))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
open scoped Pointwise in
theorem gen_sum {I : Type} [Fintype I] {M : I → Leg L X} {D : I → Type}
    {f : ∀ i, D i → X → L.K}
    (h : ∀ i, (M i).Gen (f i)) :
    (∑ i, M i).Gen (fun k : ∀ i, D i => ∏ i, f i (k i)) := by
  rw [Gen, space_sum]
  unfold Gen at h
  simp_rw [← h]
  rw [Submodule.prod_span]
  congr 1
  ext u
  rw [Set.mem_finsetProd]
  constructor
  · rintro ⟨k,rfl⟩
    exact ⟨fun i => f i (k i), fun _ => ⟨_,rfl⟩, rfl⟩
  · rintro ⟨g,hg,rfl⟩
    choose k hk using fun i => Set.mem_range.mp (hg (Finset.mem_univ i))
    exact ⟨k, Finset.prod_congr rfl (fun i _ => hk i)⟩
end OAI.NumberTheory.Beal.Cone.Leg
end
end

-- OAI.NumberTheory.Beal.Degree.Block
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Degree
open Cone Body Real
structure Scene (L : PriceModel) (X I J : Type) where
  c : Body L X
  h : J → Plane
  z : I → X → L.K
  d : Plane
  int : ∀ i x, L.av (z i x) ≤ 1
variable {L : PriceModel} {X I J : Type} {n : ℕ}
def copies (b : Body L X) (n : ℕ) : Body L (Fin n → X) :=
  ∑ r, b.comap (fun x => x r)
def copiesLeg (M : Leg L X) (n : ℕ) : Leg L (Fin n → X) :=
  ∑ r, M.comap (fun x => x r)
abbrev Data (L : PriceModel) (X I : Type) (n : ℕ) :=
  (Fin n → X) → I → Fin n → L.K
namespace Scene
variable [Finite X] (C : Scene L X I J)
def base : Body L X := C.c + tap L C.d id
theorem sep_base : C.base.Sep := (sep_tap _).add_left _
def stage (n : ℕ) : Stage L (Fin n → X) J :=
  ⟨Fam.tpi (fun r => C.base.out.comap (fun x => x r)), C.h⟩
theorem stage_gen (n : ℕ) : (copies C.base n).Gen (C.stage n).c :=
  gen_sum fun _ => C.base.out_gen.comap _
theorem copies_sep (n : ℕ) : (copies C.base n).Sep :=
  sep_pi fun _ => C.sep_base
def data (n : ℕ) : Data L X I n := fun x i r => C.z i (x r)
def input (s : I → J → ℝ) (j : J) (i : I) : X → L.K :=
  L.scl (s i j) • C.z i
omit [Finite X] in
theorem input_int {s : I → J → ℝ} (hs : 0 ≤ s) (j i x) : L.av (C.input s j i x) ≤ 1 :=
  L.int.mul_mem (L.scl_mem_int.mpr (hs i j)) (C.int i x)
section
variable [Fintype J]
def body (M : J → Leg L X) : Body L X :=
  C.base + ∑ j, (M j).atSite (C.h j)
theorem ord_copies [Costs] [Nonempty X] (n : ℕ) (M : J → Leg L X) :
    (copies C.base n + ∑ j, (copiesLeg (M j) n).atSite (C.h j)).ord =
      n * (C.body M).ord := by
  have h : (C.body M).Sep := C.sep_base.add_right _
  have e := Costs.ord_pi (fun _ : Fin n => h)
  simp only [copiesLeg, Leg.place_sum]
  rw [Finset.sum_comm]
  simpa [body, copies, Finset.sum_add_distrib] using e
end
variable [Fintype I]
def raw (s : I → J → ℝ) (j : J) : Leg L X :=
  ∑ i, Leg.power L (C.input s j i)
end Scene
section
variable [Fintype I]
def entry (s : I → J → ℝ) (j : J) (w : Data L X I n) (k : Fin n → I → ℕ)
    (x : Fin n → X) : L.K :=
  ∏ r, ∏ i, (L.scl (s i j) * w x i r) ^ k r i
def parts {d : I → ℕ} (m : Keys n d) (r : Fin n) (i : I) : ℕ :=
  (m i).val r
def block (s : I → J → ℝ) (d : J → I → ℕ) (w : Data L X I n) :
    Lines L (Fin n → X) (fun j => Keys n (d j)) :=
  fun j x m => entry s j w (parts m) x
theorem block_eq (s : I → J → ℝ) (d : J → I → ℕ) (w : Data L X I n)
    (j : J) (x : Fin n → X) :
    block s d w j x = blockMon (d j) (fun i => L.scl (s i j) • w x i) :=
  by
    funext m
    unfold block entry blockMon
    rw [Finset.prod_comm]
    rfl
end
namespace Scene
variable [Finite X] [Fintype I] (C : Scene L X I J)
variable {s : I → J → ℝ}
private theorem gen_raw {D : Type} (n : ℕ) (j : J) (e : D → ℕ)
    (h : ∀ i, (Leg.power L (C.input s j i)).Gen (fun k => C.input s j i ^ e k)) :
    (copiesLeg (C.raw s j) n).Gen
      (fun k : Fin n → I → D => entry s j (C.data n) (fun r i => e (k r i))) := by
  have g := Leg.gen_sum fun r : Fin n =>
    (Leg.gen_sum h).comap (fun x : Fin n → X => x r)
  refine (congrArg ((copiesLeg (C.raw s j) n).Gen) ?_).mp g
  funext k x
  simp [entry, data, input, Finset.prod_apply]
variable [Fintype J] [Nonempty X]
theorem block_le [Costs] (hs : 0 ≤ s) (d : J → I → ℕ) (n : ℕ) :
    (C.stage n).val (block s d (C.data n)) ≤ ↑(n * (C.body (C.raw s)).ord) := by
  rw [← C.ord_copies]
  apply (C.stage n).val_le_ord _ (C.stage_gen n) (C.copies_sep n)
  intro j m
  exact (C.gen_raw n j id (fun i => Leg.gen_power (C.input_int hs j i))).mem (parts m)
def Good (s : I → J → ℝ) (ε : ℝ) (n : ℕ) (d : J → I → ℕ) : Prop :=
  ↑(n * ((C.body (C.raw s)).ord - ε)) ≤ (C.stage n).val (block s d (C.data n))
open Filter OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
private theorem choose_n (w : ℝ) (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ w * log (Nat.card (J → I → Fin (n*m+1))) ≤ n * ε := by
  classical
  have h := (Gauss.tendsto_log_linear m (by positivity)).const_mul
    (w * Fintype.card J * Fintype.card I)
  rw [mul_zero] at h
  obtain ⟨n, hn, h⟩ := ((eventually_gt_atTop 0).and (h.eventually
    (ge_mem_nhds hε))).exists
  refine ⟨n, hn, ?_⟩
  rw [← div_le_iff₀' (by positivity)]
  simp [Nat.card_eq_fintype_card, log_pow, ← mul_assoc]
  simpa only [← mul_div_assoc] using h
theorem good [Costs] (hs : 0 ≤ s) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ ∃ d, C.Good s ε n d := by
  classical
  let T : Finset Plane := insert 0
    (C.base.out.lay.finite_supp.toFinset ∪ Finset.univ.image C.h)
  obtain ⟨n, hn, ht⟩ := choose_n (I := I) (J := J) (Flat.width T) (Nat.card X) hε
  let S := C.stage n
  have hc : S.c.lay.supp ⊆ T := by
    refine (Layout.supp_pi ..).trans (Set.iUnion_subset fun _ => ?_)
    change C.base.out.lay.supp ⊆ T
    intro x hx
    simp [T,hx]
  have hh (j) : S.h j ∈ T := by change C.h j ∈ T; simp [T]
  let D := Fin n → I → Fin (Nat.card X)
  let f : Lines L (Fin n → X) (fun _ : J => D) := fun j x k =>
    entry s j (C.data n) (fun r i => (k r i).val) x
  let label (_ : J) (k : D) (i : I) : Fin (n * Nat.card X + 1) :=
    ⟨∑ r, (k r i).val, Nat.lt_succ_of_le (by
      simpa using Finset.sum_le_sum (s := Finset.univ) (fun r _ => (k r i).isLt.le))⟩
  obtain ⟨a,ha⟩ := S.proj (Finset.insert_nonempty ..) hc hh label f
  let d j i := (a j i).val
  have hv : S.val f = ↑(n * (C.body (C.raw s)).ord) := by
    rw [← C.ord_copies]
    apply S.val_eq_ord _ (C.stage_gen n) (C.copies_sep n)
    exact fun j => C.gen_raw n j Fin.val (fun i => Leg.gen_power_card (C.input_int hs j i))
  refine ⟨n,hn,d,?_⟩
  unfold Good
  rw [← WithBot.add_le_add_iff_right (WithBot.coe_ne_bot (a := (n:ℝ) * ε)),
    ← WithBot.coe_add, mul_sub, sub_add_cancel, ← hv]
  refine ha.trans (add_le_add (S.val_mono ?_) (WithBot.coe_le_coe.mpr ht))
  intro j k
  by_cases hk : label j k = a j
  · simp only [hk, ↓reduceIte]
    let m : Keys n (d j) :=
      fun i => ⟨fun r => (k r i).val, congrArg Fin.val (congrFun hk i)⟩
    exact Submodule.subset_span ⟨m,rfl⟩
  · simp only [hk, ↓reduceIte]
    exact Submodule.zero_mem _
variable {C}
theorem Good.perturb [Costs] [NeZero n] {d : J → I → ℕ} {ε : ℝ} {t : I → J → ℝ}
    (h : C.Good s ε n d) (ht : 0 ≤ t) :
    (C.body (C.raw s)).ord - ε +
      ∑ j, ∑ i, ((d j i:ℝ)/n) * (s i j - t i j) ≤ (C.body (C.raw t)).ord := by
  let c j i := L.scl (t i j) / L.scl (s i j)
  let a j := ∏ i, c j i ^ d j i
  have nc j i : c j i ≠ 0 := by simp [c]
  have na j : a j ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (nc j i))
  have be j x m : block t d (C.data n) j x m = a j * block s d (C.data n) j x m := by
    rw [block_eq, block_eq]
    unfold a blockMon
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    have e : c j i ^ d j i = ∏ r, c j i ^ (m i).val r := by
      rw [Finset.prod_pow_eq_pow_sum, (m i).property]
    rw [e, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun r _ => by
      simp [← mul_pow, c, ← mul_assoc])
  have pn : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have logeq j :
      (n:ℝ) * ∑ i, ((d j i:ℝ)/n) * (s i j - t i j) = log (L.av (a j)) := by
    unfold a
    rw [map_prod, log_prod, Finset.mul_sum]
    · refine Finset.sum_congr rfl (fun i _ => ?_)
      unfold c
      rw [map_pow, map_div₀, L.av_scl, L.av_scl, ← exp_sub, log_pow,
        log_exp, ← mul_assoc, mul_div_cancel₀ _ pn.ne', neg_sub_neg]
    · exact fun i _ => L.av.eq_zero.not.mpr (pow_ne_zero _ (nc j i))
  rw [← mul_le_mul_iff_right₀ pn, mul_add, Finset.mul_sum]
  simp_rw [logeq]
  rw [← WithBot.coe_le_coe, WithBot.coe_add]
  apply le_trans _ (C.block_le ht d n)
  rw [(C.stage n).val_scale _ _ a na be]
  exact add_le_add h le_rfl
end Scene
end OAI.NumberTheory.Beal.Degree
end
end
end

-- OAI.NumberTheory.Beal.Degree.Gain
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Degree
open Cone Body Real
variable {L : PriceModel} {X I J : Type} {n : ℕ}
def Load [Fintype I] (M : Leg L X) (z : I → X → L.K) (pen : (I → ℕ) → ℝ) : Prop :=
  ∀ k, L.scl (pen k) • ∏ i, z i ^ k i ∈ M.space
namespace Load
variable [Fintype I] {M : Leg L X} {z : I → X → L.K} {pen : (I → ℕ) → ℝ}
theorem comap (h : Load M z pen) {Y : Type} (p : Y → X) :
    Load (M.comap p) (fun i => z i ∘ p) pen := by
  intro k
  refine Leg.mem_comap.mpr ⟨_,h k,?_⟩
  ext
  simp [Finset.prod_apply]
theorem translate (h : Load M z pen) (hm : Monotone pen) {E : Leg L X}
    (hc : E.Closed) {y : I → X → L.K} (hy : ∀ i, y i - z i ∈ E.space) :
    Load (M+E) y pen := by
  classical
  intro k
  let b i (m : Fin (k i + 1)) := (y i - z i) ^ (k i - m.val) * (k i).choose m.val
  have e i : y i ^ k i = ∑ m : Fin (k i + 1), z i ^ m.val * b i m := by
    simpa only [add_sub_cancel, mul_assoc, ← Fin.sum_univ_eq_sum_range] using add_pow (z i) (y i - z i) (k i)
  simp_rw [e]
  rw [Fintype.prod_sum, Finset.smul_sum]
  refine Submodule.sum_mem _ fun m _ => ?_
  rw [Finset.prod_mul_distrib, ← smul_mul_assoc]
  refine Submodule.mul_mem_mul
    (L.shrink_scl (hm (show (fun i => (m i).val) ≤ k from
      fun i => Nat.lt_succ_iff.mp (m i).isLt)) (h _)) ?_
  exact hc.subring.prod_mem (fun i _ => hc.mul_mem (hc.pow_mem (hy i) _) (natCast_mem hc.subring _))
end Load
def net [Fintype I] (s : I → J → ℝ) (g : J → (I → ℕ) → ℝ) (j : J) (k : I → ℕ) : ℝ :=
  (∑ i, (k i:ℝ) * s i j) - g j k
theorem load_net [Fintype I] (M : Leg L X) (z : I → X → L.K)
    (s : I → J → ℝ) (g : J → (I → ℕ) → ℝ) (j : J) :
    Load M z (net s g j) ↔
    ∀ k, L.scl (-g j k) • ∏ i, (L.scl (s i j) • z i) ^ k i ∈ M.space := by
  refine forall_congr' fun k => ?_
  simp only [smul_pow]
  rw [Finset.prod_smul, smul_smul]
  have h : L.av (L.scl (net s g j k)) =
      L.av (L.scl (-g j k) * ∏ i, L.scl (s i j) ^ k i) := by
    simp [net, sub_eq_add_neg, neg_add_rev, ← Finset.sum_neg_distrib, exp_add, exp_sum,
      ← exp_nat_mul]
  exact ⟨L.shrink h.ge, L.shrink h.le⟩
theorem tap_pi (L : PriceModel) {Y : I → Type} [Fintype I] [∀ i, Finite (Y i)] (d : Plane) :
    ∑ i, tap L d (fun x : ∀ i, Y i => x i) = tap L d id := by
  unfold tap
  rw [← view_join]
  exact congrArg _ (OAI.NumberTheory.ExtendedRiemannHypothesis.View.ext (fun _ _ _ =>
    ⟨fun h ha => funext fun i => h i ha, fun h i ha => congrFun (h ha) i⟩))
namespace Scene
variable (C : Scene L X I J)
def Near (q : ℝ) (w : Data L X I n) : Prop :=
  ∀ x i r, L.av (w x i r - C.z i (x r)) ≤ exp (-q)
def err (w : Data L X I n) (r : Fin n) (i : I) : (Fin n → X) → L.K :=
  fun x => w x i r - C.z i (x r)
variable [Finite X]
theorem copies_base (n : ℕ) :
    copies C.base n = copies C.c n + tap L C.d id := by
  simp [copies, base, Finset.sum_add_distrib, tap_pi]
variable [Fintype I]
def plus (M : Leg L X) (w : Data L X I n) : Leg L (Fin n → X) :=
  copiesLeg M n + ∑ r, ∑ i, Leg.power L (C.err w r i)
variable {C} {s : I → J → ℝ} {g : J → (I → ℕ) → ℝ} {q : ℝ} {w : Data L X I n}
def factor (L : PriceModel) (g : J → (I → ℕ) → ℝ)
    (j : J) (k : Fin n → I → ℕ) : L.Kˣ :=
  ∏ r, Units.mk0 (L.scl (-g j (k r))) (L.scl_ne_zero _)
theorem Near.mem_plus (hw : C.Near q w) (hq : 0 < q) (j : J) (M : Leg L X)
    (h : Load M C.z (net s g j)) (hm : Monotone (net s g j))
    (k : Fin n → I → ℕ) :
    (fun x => (factor L g j k : L.K) * entry s j w k x) ∈ (C.plus M w).space := by
  let obs (r : Fin n) (i : I) : (Fin n → X) → L.K := fun x => w x i r
  have e : (fun x => (factor L g j k : L.K) * entry s j w k x) =
      ∏ r, L.scl (-g j (k r)) • ∏ i, (L.scl (s i j) • obs r i) ^ k r i := by
    ext
    simp [factor, entry, obs, Finset.prod_apply, Finset.prod_mul_distrib]
  rw [e, plus, copiesLeg, ← Finset.sum_add_distrib]
  refine Leg.prod_mem_sum _ (fun r _ => (load_net _ _ _ _ _).mp ?_ (k r))
  apply (h.comap _).translate hm (Leg.Closed.sum (fun _ _ => Leg.closed_power ..))
  intro i
  have hl : Leg.power L (C.err w r i) ≤ ∑ i, Leg.power L (C.err w r i) :=
    Finset.single_le_sum (fun i _ => Leg.nonneg (Leg.power L (C.err w r i))) (Finset.mem_univ i)
  exact hl (Leg.mem_power fun x => (hw x i r).trans (by simpa using hq.le))
open Matrix
variable [Fintype J]
def budget (I : Type) [Fintype I] (d : Plane) (h : J → Plane) (q : ℝ) : ℝ :=
  ∑ j, ∑ _ : I, boseCost (dist d (h j)) q
variable [Costs] [Nonempty X]
theorem Near.plus_bound (hw : C.Near q w) (hq : 0 < q) (M : J → Leg L X) :
    (copies C.base n + ∑ j, (C.plus (M j) w).atSite (C.h j)).ord ≤
      n * ((C.body M).ord + budget I C.d C.h q) := by
  let T := tap L C.d (id : (Fin n → X) → _)
  have he : (T + ∑ j, ∑ r, ∑ i, (Leg.power L (C.err w r i)).atSite (C.h j)).FrameLE
      T (∑ j, ∑ _ : Fin n, ∑ _ : I, boseCost (dist C.d (C.h j)) q) := by
    refine frameLE_pay_sum _ _ fun j _ => frameLE_pay_sum _ _ fun r _ =>
      frameLE_pay_sum _ _ fun i _ =>
      wire_power (fun _ _ e => congrArg _ e) hq (fun x => hw x i r) _ _
  let B := copies C.base n + ∑ j, (copiesLeg (M j) n).atSite (C.h j)
  have hT : B + T = B := by
    unfold B T
    rw [C.copies_base, add_right_comm, add_assoc (copies C.c n), tap_add_self]
  have h := he id B ((C.copies_sep n).add_right _)
  rw [comap_id, comap_id, ← add_assoc, hT] at h
  simp only [plus, Leg.atSite_add, Leg.place_sum, Finset.sum_add_distrib]
  rw [← add_assoc, mul_add, ← C.ord_copies]
  simpa [B, budget, Finset.mul_sum] using h
variable [DecidableEq I]
def mat (L : PriceModel) (g : J → (I → ℕ) → ℝ) (n : ℕ) (d : J → I → ℕ) (j : J) :
    GL (Keys n (d j)) L.K :=
  dia (fun m => factor L g j (parts m))
theorem Near.val_bound (hw : C.Near q w) (hq : 0 < q) (M : J → Leg L X)
    (h : ∀ j, Load (M j) C.z (net s g j))
    (hm : ∀ j, Monotone (net s g j))
    (d : J → I → ℕ) :
    (C.stage n).val ((block s d w).act (mat L g n d)) ≤
      ↑(n * ((C.body M).ord + budget I C.d C.h q)) := by
  apply le_trans _ (WithBot.coe_le_coe.mpr (hw.plus_bound hq M))
  apply (C.stage n).val_le_ord _ (C.stage_gen n) (C.copies_sep n)
  intro j m
  unfold mat
  simp only [Lines.act_dia]
  exact hw.mem_plus hq j _ (h j) (hm j) (parts m)
end Scene
end OAI.NumberTheory.Beal.Degree
end
end
end

-- OAI.NumberTheory.Beal.Degree.Transfer
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Degree.Penalty
open Cone Body Real
open Prod (fst snd)
variable {L : PriceModel} {X Y : Type} [Finite X] [Finite Y]
theorem sep {r : Body L (X × Y)} (hr : r.Encodes fst) {c : Body L Y} (hc : c.Sep) :
    (r + c.comap snd).Sep :=
  (hr.add_right _).pair ((hc.encodes_comap snd).add_left _)
theorem decouple [Costs] [Nonempty X] [Nonempty Y] (A : Env X) (B : Env Y)
    {b : Body L X} (hb : b.Sep) {c : Body L Y} (hc : c.Sep)
    {r : Body L (X × Y)} (hr : r.Encodes fst) (h : ℝ)
    (eq : r + tap L (up h) snd = b.comap fst + tap L (up h) snd) :
    b.cost A + c.cost B ≤ (r + c.comap snd).cost (A.prod B) := by
  obtain ⟨I,hI⟩ := (A.prod B).typed_exists
  obtain ⟨d,hd⟩ := Costs.free_low hc I
  have sep' (u) : (r.shift u + c.comap snd).Sep := sep (hr.map _) hc
  have affine t (ht : t ≤ d-h) :
      (r.shift (up t) + c.comap snd).cost (A.prod B) = b.cost A + A.drift (up t) + c.cost B := by
    have free w hs := hd (show (A.prod B).Typed I snd from hI.post _) w hs {up (h+t)}
      (by simpa [temp_up] using (show ∀ _s ∈ I, h+t ≤ d from fun _ _ => by linarith))
    rw [← Costs.cost_shift _ hb, ← Costs.cost_prod _ _ (hb.shift _) hc,
      ← free _ (sep' _), ← free _ ((hb.shift _).prod hc), taps_singleton,
      up_add, ← shift_tap, comap_shift, add_right_comm, ← add_shift, eq, add_shift, add_right_comm]
  let t := min (d-h) 0
  have slide := Costs.cost_slide (A.prod B)
    (((Slide.refl r).shift 0 (up (t+t))).add (.refl (c.comap snd)))
    (show (1/2:ℝ) ∈ Set.Icc 0 1 by constructor <;> norm_num)
    (sep' _) (sep' _) (sep' _)
  have drift : A.drift (up (t+t)) = A.drift (up t) + A.drift (up t) := by
    simpa only [one_smul, one_mul, up_add] using Costs.drift_mix A 1 1 (up t) (up t)
  rw [smul_zero, zero_add, ← up_mul, show 1/2*(t+t) = t by ring, shift_zero,
    affine t (min_le_left ..), affine (t+t) (add_le_of_nonpos_of_le (min_le_right ..)
      (min_le_left ..)), drift] at slide
  linarith only [slide]
private abbrev Integral (z : X → L.K) := ∀ x, L.av (z x) ≤ 1
variable {pen : ℕ → ℝ}
private theorem translate {z y : X → L.K} (hz : Integral z) (hy : Integral y)
    (h0 : pen 0 = 0) (hm : Monotone pen) :
    Leg.power L (y-z) + Leg.series L y pen ≤ Leg.series L z pen + Leg.power L (y-z) := by
  let p := fun k : Unit → ℕ => pen (k ())
  have ld : Load (Leg.series L z pen) (fun _ => z) p := by
    intro k
    simpa [p] using (Leg.gen_series hz h0 hm).mem (k ())
  have tr := ld.translate (fun _ _ h => hm (h ())) (Leg.closed_power L (y-z))
    (y := fun _ => y) (fun _ => Leg.mem_power (fun x => L.int.sub_mem (hy x) (hz x)))
  rw [add_comm]
  have le : Leg.series L y pen ≤ Leg.series L z pen + Leg.power L (y-z) :=
    (Leg.gen_series hy h0 hm).le fun k => by simpa [p] using tr (fun _ => k)
  exact (add_le_add le le_rfl).trans
    (by rw [add_assoc]; exact add_le_add le_rfl (Leg.closed_power ..).le)
private theorem latch {z y : X → L.K} (hz : Integral z) (hy : Integral y)
    {E : Leg L X} (hc : E.Closed) (he : y ∈ E.space) :
    Leg.power L (y-z) + E = Leg.power L z + E := by
  have le {w} (hw : Integral w) : Leg.power L (y-w) + E ≤ Leg.power L w + E := by
    have h := (Leg.closed_power L w).add hc
    exact h.add_le (h.power_le (Submodule.sub_mem _ (Leg.le_add_right _ _ he)
      (Leg.le_add_left _ _ (Leg.mem_power hw)))) (Leg.le_add_right ..)
  have hi : Integral (y-z) := fun x => L.int.sub_mem (hy x) (hz x)
  exact le_antisymm (le hz) (by simpa using le hi)
theorem transfer [Costs] [Nonempty X] [Nonempty Y]
    (A : Env X) (S : Sector) {c : Body L X} (hc : c.Sep)
    {z : X → L.K} (hz : ∀ x, L.av (z x) ≤ 1) (ht : A.Typed S z)
    {y : Y → L.K} (hy : ∀ x, L.av (y x) ≤ 1)
    (h0 : pen 0 = 0) (hm : Monotone pen)
    {b : ℝ} (hb : 0 < b) (σ : L.K → Equiv.Perm Y)
    (hp : ∀ x v, L.av (y v - z x - y (σ (z x) v)) ≤ exp (-b))
    (d : Plane) (h : ℝ) :
    (c + (Leg.series L z 0).atSite (up h)).cost A +
      (tap L d id + (Leg.series L y pen).atSite (up h)).cost (.atom S Y) ≤
    (c + (Leg.series L z pen).atSite (up h) + tap L d z).cost A +
      (tap L d id + (Leg.power L y).atSite (up h)).cost (.atom S Y) +
      boseCost (dist d (up h)) b := by
  rw [Leg.series_zero_pen hz]
  let mix := y ∘ snd - z ∘ fst
  let r := c.comap fst + (Leg.power L mix).atSite (up h)
  have hr : r.Encodes fst := (hc.encodes_comap fst).add_right _
  have iz : Integral (z ∘ (fst : X × Y → _)) := fun _ => hz _
  have iy : Integral (y ∘ (snd : X × Y → _)) := fun _ => hy _
  refine (decouple _ _ (hc.add_right _) ((sep_tap _).add_right _) hr h ?_).trans ?_
  · unfold r mix
    rw [comap_add, Leg.comap_atSite, Leg.comap_power hz, add_assoc, add_assoc, ← Leg.tap_atSite, ← Leg.atSite_add, ← Leg.atSite_add,
      latch iz iy (Leg.closed_tap _) ⟨iy,fun _ _ => congrArg y⟩]
  let e := Equiv.prodCongrRight (fun x => σ (z x))
  let A' := A.prod (.atom S Y)
  have iso : A'.IsIso A' e := by
    rintro I ⟨x,v⟩ ⟨x',v'⟩
    simp only [A', Env.prod_rel, Env.atom_rel, e, Equiv.prodCongrRight_apply]
    exact and_congr_right fun h => imp_congr_right fun hl => by rw [ht.mono hl h, EmbeddingLike.apply_eq_iff_eq]
  rw [← Costs.cost_prod _ _ ((hc.add_right _).add_right _) ((sep_tap _).add_right _),
    ← Costs.cost_iso iso (((hc.add_right _).add_right _).prod ((sep_tap _).add_right _))]
  refine FrameLE.cost ?_ _ (sep hr ((sep_tap _).add_right _))
    ((((hc.add_right _).add_right _).prod ((sep_tap _).add_right _)).comap e.injective)
  rw [comap_add, comap_add, comap_comap, comap_comap, show fst ∘ e = fst from rfl]
  simp only [r, comap_add, comap_tap, Function.id_comp, Leg.comap_atSite,
    Leg.comap_power hy, Leg.comap_series hy h0 hm, Leg.comap_series hz h0 hm]
  rw [add_assoc, add_assoc, add_assoc]
  refine FrameLE.add_left ?_ _
  let key u := (z (fst u), snd (e u))
  let y' := y ∘ (snd ∘ e)
  let err := mix - y'
  have recovers u v (h : key u = key v) : snd u = snd v := by
    obtain ⟨hx,hv⟩ := Prod.mk.inj h
    change σ _ _ = σ _ _ at hv
    rwa [hx, EmbeddingLike.apply_eq_iff_eq] at hv
  have err_small : ∀ u, L.av (err u) ≤ exp (-b) := fun _ => hp _ _
  have err_key u v (h : key u = key v) : err u = err v := by
    simp only [err,mix,y',Pi.sub_apply,Function.comp_apply,recovers u v h,
      (Prod.mk.inj h).1,(Prod.mk.inj h).2]
  have wire := wire_power err_key hb err_small d (up h)
  rw [add_left_comm, ← add_assoc (tap L d (z ∘ fst)), ← tap_pair, add_left_comm ((Leg.series L (z ∘ fst) pen).atSite _)]
  refine (wire.add_right _).sandwich ?_ le_rfl
  rw [add_assoc]
  refine add_le_add (tap_mono _ _ recovers) ?_
  rw [add_left_comm ((Leg.power L err).atSite _)]
  simp only [← Leg.atSite_add]
  apply Leg.atSite_mono
  refine (translate iz iy h0 hm).trans (add_le_add le_rfl ?_)
  rw [show y ∘ snd - z ∘ fst = err + y' from (sub_add_cancel ..).symm]
  exact Leg.power_add_le (fun u => (err_small u).trans (by simpa using hb.le)) (fun _ => hy _)
end OAI.NumberTheory.Beal.Degree.Penalty
end
end
end

-- OAI.NumberTheory.Beal.Degree.Interpolation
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
  induction d using Nat.strongRecOn with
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

-- OAI.NumberTheory.Beal.Degree.Multinomial
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Degree
open Real
variable {p : ℕ}
section
variable {K : Type} [Field K] {v : AbsoluteValue K ℝ}
theorem av_eq_one_of_coprime (hv : IsNonarchimedean v) (hp : v p < 1)
    {m : ℕ} (h : p.Coprime m) : v m = 1 := by
  apply (hv.apply_natCast_le_one (map_zero_le v 1) (map_one v)).eq_or_lt.resolve_right
  intro hm
  obtain ⟨x,y,e⟩ := h.isCoprime
  have e' : (x:K) * p + y * m = 1 := by simpa using congrArg (Int.cast (R := K)) e
  have small (a : ℤ) {b : K} (hb : v b < 1) : v ((a:K)*b) < 1 := by
    rw [map_mul]
    exact (mul_le_of_le_one_left (v.nonneg _) (hv.apply_intCast_le_one (map_zero_le v 1) (map_one v) v.map_neg)).trans_lt hb
  have := (hv _ _).trans_lt (max_lt (small x hp) (small y hm))
  simp [e'] at this
theorem av_nat (hv : IsNonarchimedean v) (hp : p.Prime) (hl : v p < 1)
    {m : ℕ} (hm : m ≠ 0) : v m = v p ^ multiplicity p m := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨e,k,hk,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm p hp.ne_one
  rw [Nat.multiplicity_mul (left_ne_zero_of_mul hm) (right_ne_zero_of_mul hm),
    Nat.multiplicity_pow, Nat.multiplicity_self hp.one_lt, multiplicity_eq_zero_of_not_dvd hk,
    mul_one, add_zero, Nat.cast_mul, Nat.cast_pow, map_mul, map_pow,
    av_eq_one_of_coprime hv hl (hp.coprime_iff_not_dvd.mpr hk), mul_one]
end
private def defect (p m : ℕ) : ℝ := (m:ℝ) / (p-1) - multiplicity p m.factorial
private theorem defect_nonneg (hp : p.Prime) (m : ℕ) : 0 ≤ defect p m := by
  have : Fact p.Prime := ⟨hp⟩
  have h : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  rw [defect, sub_nonneg, le_div_iff₀' (sub_pos.mpr h)]
  obtain rfl | hm := m.eq_zero_or_pos
  · simp
  · rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub hp.one_lt.le]
    exact_mod_cast (sub_one_mul_multiplicity_factorial_lt_of_ne_zero p hm.ne').le
private theorem defect_step (hp : p.Prime) (m : ℕ) :
    defect p m ≤ defect p (m/p) + 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have h : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have hm : (m:ℝ) + 1 ≤ (p:ℝ) + p * ((m/p:ℕ):ℝ) := by
    exact_mod_cast (show m + 1 ≤ p + p*(m/p) by
      have := Nat.mod_lt m hp.pos; have := Nat.mod_add_div m p; omega)
  rw [defect, ← multiplicity_mul_div_factorial, multiplicity_factorial_mul, Nat.cast_add, defect]
  have := sub_pos.mpr h
  field_simp
  linarith
private theorem defect_le_nat (hp : p.Prime) (m s : ℕ) :
    defect p m ≤ s + (m:ℝ)/(s+1) := by
  have h : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  induction s generalizing m with
  | zero =>
    simpa only [Nat.cast_zero, zero_add, div_one] using
      (show defect p m ≤ m from
        (sub_le_self _ (by positivity)).trans (div_le_self (by positivity) (by linarith)))
  | succ s ih =>
    calc
      _ ≤ defect p (m/p) + 1 := defect_step hp m
      _ ≤ _ := by
        have halve : (((m/p:ℕ):ℝ))/(s+1) ≤ m/(s+1+1:ℝ) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hm : ((m/p:ℕ):ℝ)*2 ≤ m := by
            exact_mod_cast (Nat.mul_le_mul_left (m/p) hp.two_le).trans (Nat.div_mul_le_self m p)
          apply le_trans _ (mul_le_mul_of_nonneg_right hm (by positivity))
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        rw [Nat.cast_succ]
        linarith only [ih (m/p), halve]
private theorem defect_le (hp : p.Prime) (m : ℕ) {t : ℝ} (ht : 0 < t) :
    defect p m ≤ t + (m:ℝ)/t :=
  (defect_le_nat hp m ⌊t⌋₊).trans (add_le_add (Nat.floor_le ht.le)
    (div_le_div_of_nonneg_left (by positivity) ht (Nat.lt_floor_add_one t).le))
open Finset
theorem vp_multinomial_le (hp : p.Prime) {ι : Type} (s : Finset ι) (f : ι → ℕ)
    {t : ℝ} (ht : 0 < t) :
    (multiplicity p (Nat.multinomial s f):ℝ) ≤ #s * t + (∑ i ∈ s, (f i:ℝ))/t := by
  have e := congrArg (fun n => n.factorization p) (Nat.multinomial_spec s f)
  have hne (i) (_ : i ∈ s) := Nat.factorial_ne_zero (f i)
  rw [Nat.factorization_mul (prod_ne_zero_iff.mpr hne) (Nat.multinomial_pos ..).ne',
    Finsupp.add_apply, Nat.factorization_prod_apply hne] at e
  simp only [Nat.factorization_def _ hp] at e
  have e' := congrArg (Nat.cast (R := ℝ)) e
  push_cast at e'
  calc
    _ ≤ ∑ i ∈ s, defect p (f i) := by
      simp only [defect, sum_sub_distrib, ← sum_div]
      have := defect_nonneg hp (∑ i ∈ s, f i)
      rw [defect, Nat.cast_sum] at this
      linarith only [this, e']
    _ ≤ _ := by
      simpa [sum_add_distrib, ← sum_div] using sum_le_sum (s := s) (fun i _ => defect_le hp (f i) ht)
theorem av_multinomial {K : Type} [Field K] [CharZero K] {v : AbsoluteValue K ℝ}
    (hv : IsNonarchimedean v) (hp : p.Prime) (hl : v p < 1)
    {ι : Type} (s : Finset ι) (f : ι → ℕ)
    {t : ℝ} (ht : 0 < t) :
    exp ((#s * t + (∑ i ∈ s, (f i:ℝ))/t) * log (v p)) ≤ v (Nat.multinomial s f) := by
  have hvp := v.pos (Nat.cast_ne_zero.mpr hp.ne_zero)
  rw [av_nat hv hp hl (Nat.multinomial_pos ..).ne']
  have := mul_le_mul_of_nonpos_right (vp_multinomial_le hp s f ht) (log_nonpos hvp.le hl.le)
  simpa only [exp_nat_mul, exp_log hvp] using exp_le_exp.mpr this
end OAI.NumberTheory.Beal.Degree
end
end
end
