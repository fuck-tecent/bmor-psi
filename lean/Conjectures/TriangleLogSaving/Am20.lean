import Mathlib

/- Split into half-open cells. In each nonempty clipped cell choose an
   actual representative with h W(x) at least the integral on the cell.
   Thus floor indices never collide, including the right endpoint. -/


open MeasureTheory

noncomputable section

namespace Cells20

def cell (u v h : ℝ) (k : ℤ) :=
  Set.Icc u v ∩ Set.Ico (k*h) (((k:ℝ)+1)*h)

lemma in_cell {u v h x : ℝ} (hh : 0 < h) (k : ℤ) :
    x ∈ cell u v h k ↔ x ∈ Set.Icc u v ∧ ⌊x / h⌋ = k := by
  simp only [cell, Set.mem_inter_iff, Set.mem_Ico, Int.floor_eq_iff,
    le_div_iff₀ hh, div_lt_iff₀ hh]

lemma populated {u v h : ℝ} (hh : 0 < h) (huv : u ≤ v) {k : ℤ}
    (hk : ⌊u/h⌋ ≤ k) (hk' : k ≤ ⌊v/h⌋) :
    (cell u v h k).Nonempty := by
  have hk₁ := (le_div_iff₀ hh).mp ((show (k:ℝ) ≤ (⌊v/h⌋:ℝ) by
    exact_mod_cast hk').trans (Int.floor_le _))
  have hk₂ := (div_lt_iff₀ hh).mp ((Int.lt_floor_add_one (u/h)).trans_le
    (show (⌊u/h⌋:ℝ)+1 ≤ (k:ℝ)+1 by gcongr))
  exact ⟨max u ((k:ℝ)*h), ⟨le_max_left _ _, max_le huv hk₁⟩,
    le_max_right _ _, max_lt hk₂ (by linarith)⟩

lemma mass {u v h : ℝ} (hh : 0 < h) (k : ℤ) : volume.real (cell u v h k) ≤ h := by
  apply le_trans (measureReal_mono (Set.inter_subset_right (s:=Set.Icc u v)
    (t:=Set.Ico ((k:ℝ)*h) (((k:ℝ)+1)*h))) (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top))
  rw [Real.volume_real_Ico]
  exact max_le (by linarith) hh.le

lemma icell {u v h : ℝ} (k : ℤ) {W : ℝ → ℝ} (hc : Continuous W) :
    IntegrableOn W (cell u v h k) :=
  (hc.continuousOn.integrableOn_Icc (a:=u) (b:=v)).mono_set Set.inter_subset_left

lemma measurableCell {u v h : ℝ} (k : ℤ) : MeasurableSet (cell u v h k) :=
  measurableSet_Icc.inter measurableSet_Ico

lemma take_sample {u v h : ℝ} (hh : 0 < h) (huv : u ≤ v) {k : ℤ}
    (hk : ⌊u/h⌋ ≤ k) (hk' : k ≤ ⌊v/h⌋)
    {W : ℝ → ℝ} (hc : Continuous W) (hw : ∀ x, 0 ≤ W x) :
    ∃ x ∈ cell u v h k, (∫ y in cell u v h k, W y) ≤ h * W x := by
  let S := cell u v h k
  let A := (∫ y in S, W y) / h
  have ha : 0 ≤ A := div_nonneg (integral_nonneg (fun x => hw x)) hh.le
  by_contra! he
  have hh' (x : ℝ) (hx : x ∈ S) : 0 < A - W x :=
    sub_pos.mpr ((lt_div_iff₀ hh).mpr (by rw [mul_comm]; exact he x hx))
  have hv : 0 < volume S := by
    by_contra! h0
    obtain ⟨x,hx⟩ := populated hh huv hk hk'
    have hzero : (∫ y in S, W y) = 0 := by
      rw [Measure.restrict_eq_zero.mpr (nonpos_iff_eq_zero.mp h0), integral_zero_measure]
    exact (not_lt_of_ge (mul_nonneg hh.le (hw x))) ((he x hx).trans_eq hzero)
  have hi : IntegrableOn W S := icell k hc
  have hi' : IntegrableOn (fun _ => A) S := icell k continuous_const
  have hp : 0 < ∫ x in S, A - W x := by
    have hii : Integrable (fun x => A-W x) (volume.restrict S) := hi'.sub hi
    rw [integral_pos_iff_support_of_nonneg_ae _ hii]
    · exact lt_of_lt_of_le hv ((le_of_eq (Measure.restrict_apply_self (μ:=volume)
        (s:=S)).symm).trans (measure_mono fun x hx => (hh' x hx).ne'))
    · exact (ae_restrict_mem (measurableCell k)).mono (fun x hx => (hh' x hx).le)
  rw [integral_sub hi' hi, setIntegral_const, smul_eq_mul] at hp
  have hle := mul_le_mul_of_nonneg_right (mass (u:=u) (v:=v) hh k) ha
  have hid : h*A = ∫ y in S, W y := mul_div_cancel₀ _ hh.ne'
  exact (not_lt_of_ge (hle.trans hid.le)) (sub_pos.mp hp)

end Cells20

end


open MeasureTheory

namespace Cells20

theorem integrate_samples {u v h K B : ℝ} (hh : 0 < h) (hb : 0 ≤ B) (huv : u < v)
    {W : ℝ → ℝ} (hc : Continuous W) (hw : ∀ x, 0 ≤ W x)
    (hs : ∀ (J : ℕ) (x : Fin J → ℝ), (∀ j, x j ∈ Set.Icc u v) →
      (∀ i j, i ≠ j → ⌊x i / h⌋ ≠ ⌊x j / h⌋) → (∑ j, W (x j)) ≤ B*(K+J)) :
    (∫ x in Set.Icc u v, W x) ≤ B*((K+2)*h + (v-u)) := by
  let J := (⌊v/h⌋ - ⌊u/h⌋ + 1).toNat
  let k := fun i : Fin J => ⌊u/h⌋ + (i.val : ℤ)
  have huv' := Int.floor_mono (div_le_div_of_nonneg_right huv.le hh.le)
  have hJ : (J:ℤ) = ⌊v/h⌋ - ⌊u/h⌋ + 1 := Int.toNat_of_nonneg (by omega)
  have hk (i : Fin J) : ⌊u/h⌋ ≤ k i ∧ k i ≤ ⌊v/h⌋ := by
    have hi := i.isLt
    unfold k
    omega
  have hki : Function.Injective k := by
    intro i j he
    apply Fin.ext
    unfold k at he
    omega
  let S := fun i : Fin J => cell u v h (k i)
  have he : Set.Icc u v = ⋃ i, S i := by
    ext x
    rw [Set.mem_iUnion]
    constructor
    · intro hx
      have hxl := Int.floor_mono (div_le_div_of_nonneg_right hx.1 hh.le)
      have hxr := Int.floor_mono (div_le_div_of_nonneg_right hx.2 hh.le)
      let i : Fin J := ⟨(⌊x/h⌋ - ⌊u/h⌋).toNat, by omega⟩
      refine ⟨i, (in_cell hh _).mpr ⟨hx, ?_⟩⟩
      unfold k i
      simp only
      omega
    · rintro ⟨i,hi⟩
      exact ((in_cell hh _).mp hi).1
  have hd : Pairwise (Function.onFun Disjoint S) := by
    intro i j hij
    refine Set.disjoint_left.mpr fun x hx hy => hij (hki ?_)
    exact ((in_cell hh _).mp hx).2.symm.trans ((in_cell hh _).mp hy).2
  choose x hx hi using fun i : Fin J => take_sample hh huv.le (hk i).1 (hk i).2 hc hw
  have hhx := hs J x (fun i => ((in_cell hh _).mp (hx i)).1) (by
    intro i j hij
    rw [((in_cell hh _).mp (hx i)).2, ((in_cell hh _).mp (hx j)).2]
    exact hki.ne hij)
  have hJr : (J:ℝ) = (⌊v/h⌋:ℝ) - (⌊u/h⌋:ℝ) + 1 := by exact_mod_cast hJ
  have hJu : (J:ℝ) ≤ (v-u)/h + 2 := by
    rw [hJr, sub_div]
    linarith [Int.floor_le (v/h), Int.lt_floor_add_one (u/h)]
  have hmul := (le_div_iff₀ hh).mp (show (J:ℝ) - 2 ≤ (v-u)/h by linarith)
  calc
    _ = ∑ i, ∫ x in S i, W x := by
      rw [he]
      exact integral_iUnion_fintype (fun i => measurableCell (k i)) hd
        (fun i => icell (k i) hc)
    _ ≤ ∑ i, h * W (x i) := Finset.sum_le_sum (fun i _ => hi i)
    _ = h * ∑ i, W (x i) := (Finset.mul_sum _ _ _).symm
    _ ≤ h * (B*(K+J)) := mul_le_mul_of_nonneg_left hhx hh.le
    _ = B * ((K+J)*h) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hb

end Cells20

theorem Conjectures.TriangleLogSaving.Am20 : open MeasureTheory in
open scoped Classical in
let e := fun x : ℝ => Complex.exp (Complex.I * x)

∀ (m : ℕ) (a : Fin m → ℂ) (γ : Fin m → ℝ) (l B K u v : ℝ),
0 < l → 0 ≤ B → 0 ≤ K → u < v →
let W := fun x : ℝ => ‖∑ j, a j * e (γ j*x)‖^2
let h := 2*Real.pi/l
(∀ (J : ℕ) (x : Fin J → ℝ), (∀ j, x j ∈ Set.Icc u v) →
 (∀ i j, i ≠ j → ⌊x i / h⌋ ≠ ⌊x j / h⌋) →
 (∑ j, W (x j)) ≤ B*(K+J)) →
(∫ x in Set.Icc u v, W x) ≤ B*((K+2)*h + (v-u)) := by
  intro e m a γ l B K u v hl hb _ huv W h hs
  have hh : 0 < h := by unfold h; positivity
  exact Cells20.integrate_samples hh hb huv
    (show Continuous W by unfold W e; fun_prop)
    (fun x => sq_nonneg _) hs
