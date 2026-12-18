import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.Boxes
import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.Parameters
import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.Repetitions

/-! Rectangles in logarithmic norm coordinates. We intersect each interval
with the original class band before rounding both endpoints down, so the
partition respects the open left and closed right endpoint conventions. -/
open Finset Filter Real
open scoped Classical
noncomputable section
namespace Disc35
namespace Rect

def mesh (X : ℕ) := 1 / (log X)^50
def spread (X : ℕ) := 1 / (log X)^48
def indexSet (X n : ℕ) : Finset (Fin n → ℕ) :=
  Fintype.piFinset (fun _ => range ⌈2*log X / mesh X⌉₊)

structure Frame (n : ℕ) where
  cls : Fin n → Cl
  lo : Fin n → ℝ
  hi : Fin n → ℝ

variable {n X : ℕ} {x y : Fin n → Idl} {j k : Fin n → ℕ}
variable (F : Frame n)

def Frame.lower (F : Frame n) (i : Fin n) := ⌊exp (F.lo i)⌋₊
def Frame.upper (F : Frame n) (i : Fin n) := ⌊exp (F.hi i)⌋₊
def Frame.points (F : Frame n) := box F.cls F.lower F.upper

structure Valid (F : Frame n) (X : ℕ) : Prop where
  principal : ∏ i, F.cls i = 1
  lower : ∀ i, 3*logScale X ≤ F.lo i
  upper : ∀ i, F.hi i ≤ 2*log X

def Frame.cell (F : Frame n) (X : ℕ) (j : Fin n → ℕ) : Frame n where
  cls := F.cls
  lo i := max (F.lo i) (j i * mesh X)
  hi i := min (F.hi i) (((j i:ℝ)+1) * mesh X)

def sizeOfTuple (x : Fin n → Idl) := massN (idealProduct x)
def inside (X : ℕ) (x : Fin n → Idl) := (X:ℝ)/2 < sizeOfTuple x ∧ sizeOfTuple x ≤ X
def Frame.shell (F : Frame n) (X : ℕ) := F.points.filter (inside X)
def Frame.active (F : Frame n) (X : ℕ) :=
  (indexSet X n).filter fun j => ((F.cell X j).shell X).Nonempty
def Frame.cover (F : Frame n) (X : ℕ) :=
  (F.active X).biUnion fun j => (F.cell X j).points

variable {F}

theorem mesh_pos (hx : 1 < X) : 0 < mesh X :=
  one_div_pos.mpr (pow_pos (log_pos (by exact_mod_cast hx)) _)

theorem mem_points : x ∈ F.points ↔ ∀ i, Prime (x i) ∧ cl (x i) = F.cls i ∧
    F.lo i < ell (x i) ∧ ell (x i) ≤ F.hi i := by
  rw [Frame.points,box,Fintype.mem_piFinset]
  apply forall_congr'
  intro i
  rw [mem_band]
  refine and_congr_right fun hp => and_congr_right fun _ => ?_
  rw [Frame.lower,Frame.upper,Nat.floor_lt (exp_pos _).le,Nat.le_floor_iff (exp_pos _).le,
    ell,lt_log_iff_exp_lt (massN_pos hp.ne_zero),log_le_iff_le_exp (massN_pos hp.ne_zero)]
  rfl

theorem mem_cell : x ∈ (F.cell X j).points ↔ x ∈ F.points ∧
    ∀ i, (j i:ℝ) * mesh X < ell (x i) ∧ ell (x i) ≤ ((j i:ℝ)+1)*mesh X := by
  simp only [mem_points,Frame.cell,max_lt_iff,le_min_iff]
  constructor
  · intro h
    exact ⟨fun i => ⟨(h i).1,(h i).2.1,(h i).2.2.1.1,(h i).2.2.2.1⟩,
      fun i => ⟨(h i).2.2.1.2,(h i).2.2.2.2⟩⟩
  rintro ⟨h,h'⟩ i
  exact ⟨(h i).1,(h i).2.1,⟨(h i).2.2.1,(h' i).1⟩,(h i).2.2.2,(h' i).2⟩

theorem Valid.cell (h : Valid F X) (j : Fin n → ℕ) : Valid (F.cell X j) X :=
  ⟨h.principal,fun i => (h.lower i).trans (le_max_left ..),
    fun i => (min_le_left ..).trans (h.upper i)⟩

def Thin (F : Frame n) (X : ℕ) := ∀ i, F.hi i ≤ F.lo i + mesh X

theorem thin_cell (F : Frame n) (X : ℕ) (j : Fin n → ℕ) : Thin (F.cell X j) X := by
  intro i
  refine (min_le_right ..).trans ?_
  rw [add_mul,one_mul]
  exact add_le_add (le_max_right ..) le_rfl

theorem cells_disjoint (hx : 1 < X) (F : Frame n) (h : j ≠ k) :
    Disjoint (F.cell X j).points (F.cell X k).points := by
  apply disjoint_left.mpr
  intro x hj hk
  apply h
  funext i
  have hj' := (mem_cell.mp hj).2 i
  have hk' := (mem_cell.mp hk).2 i
  have h₁ := lt_of_mul_lt_mul_right (hj'.1.trans_le hk'.2) (mesh_pos hx).le
  have h₂ := lt_of_mul_lt_mul_right (hk'.1.trans_le hj'.2) (mesh_pos hx).le
  exact Nat.eq_of_lt_succ_of_not_lt (by exact_mod_cast h₁) (by
    exact not_lt_of_ge (Nat.le_of_lt_succ (by exact_mod_cast h₂)))

theorem choose_interval {v u w : ℝ} (hw : 0 < w) (hv : 0 < v) (hu : v ≤ u) :
    ∃ j ∈ range ⌈u/w⌉₊, (j:ℝ)*w < v ∧ v ≤ ((j:ℝ)+1)*w := by
  have hn := Nat.ceil_pos.mpr (div_pos hv hw)
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hj' : j < ⌈v/w⌉₊ := by omega
  refine ⟨j,mem_range.mpr (lt_of_lt_of_le hj' (Nat.ceil_mono (div_le_div_of_nonneg_right hu hw.le))),
    (lt_div_iff₀ hw).mp (Nat.lt_ceil.mp hj'),?_⟩
  rw [← div_le_iff₀ hw,← Nat.cast_succ,← hj]
  exact Nat.le_ceil _

theorem shell_eq (h : Valid F X) (hx : 1 < X) :
    F.shell X = (F.active X).biUnion fun j => (F.cell X j).shell X := by
  ext x
  rw [mem_biUnion]
  constructor
  · intro hm
    obtain ⟨hp,hi⟩ := mem_filter.mp hm
    have he (i : Fin n) := choose_interval (mesh_pos hx)
      (ell_pos (mem_points.mp hp i).1) ((mem_points.mp hp i).2.2.2.trans (h.upper i))
    choose j hj hj' using he
    have hc : x ∈ (F.cell X j).shell X := mem_filter.mpr ⟨mem_cell.mpr ⟨hp,hj'⟩,hi⟩
    exact ⟨j,mem_filter.mpr ⟨Fintype.mem_piFinset.mpr hj,⟨x,hc⟩⟩,hc⟩
  rintro ⟨j,_,hj⟩
  exact mem_filter.mpr ⟨(mem_cell.mp (mem_filter.mp hj).1).1,(mem_filter.mp hj).2⟩

theorem cells_pairwise (hx : 1 < X) (F : Frame n) :
    (↑(F.active X) : Set (Fin n → ℕ)).PairwiseDisjoint (fun j => (F.cell X j).points) :=
  fun _ _ _ _ h => cells_disjoint hx F h

theorem shell_pairwise (hx : 1 < X) (F : Frame n) :
    (↑(F.active X) : Set (Fin n → ℕ)).PairwiseDisjoint (fun j => (F.cell X j).shell X) :=
  fun _ _ _ _ h => (cells_disjoint hx F h).mono (filter_subset ..) (filter_subset ..)

theorem card_grid (F : Frame n) (hx : 1 ≤ log X) :
    ((F.active X).card:ℝ) ≤ 3^n * log X^(51*n) := by
  refine (Nat.cast_le.mpr (card_filter_le ..)).trans ?_
  simp only [indexSet,Fintype.card_piFinset,card_range,prod_const,card_univ,
    Fintype.card_fin,Nat.cast_pow,pow_mul,← mul_pow]
  apply pow_le_pow_left₀ (Nat.cast_nonneg _) _ n
  have h : 0 ≤ log X := zero_le_one.trans hx
  have he : 2 * log X / mesh X = 2 * log X^51 := by
    rw [mesh,div_div_eq_mul_div,div_one,pow_succ]; ring
  rw [he]
  exact (Nat.ceil_lt_add_one (by positivity)).le.trans (by linarith [one_le_pow₀ (n:=51) hx])

end Rect
open Rect

theorem box_partition {X n : ℕ} {F : Frame n} (h : Valid F X) (hx : 1 < X)
    (hl : 1 ≤ log X) :
    F.shell X = (F.active X).biUnion (fun j => (F.cell X j).shell X) ∧
    (↑(F.active X) : Set (Fin n → ℕ)).PairwiseDisjoint (fun j => (F.cell X j).points) ∧
    ((F.active X).card:ℝ) ≤ 3^n * log X^(51*n) :=
  ⟨shell_eq h hx,cells_pairwise hx F,card_grid F hl⟩

namespace Rect

structure Fine (n X : ℕ) : Prop where
  large : 1 < X
  log_ge : 1 ≤ log X
  start : 1 ≤ 3*logScale X
  small : 2*n*mesh X ≤ spread X
  scale : 1 ≤ spread X * X

theorem fine (n : ℕ) : ∀ᶠ X : ℕ in atTop, Fine n X := by
  filter_upwards [eventually_gt_atTop 1,logScale_top.eventually (eventually_ge_atTop 1),
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
      (eventually_ge_atTop (2*(n:ℝ))),ss_absorb 1 48 (by norm_num : (0:ℝ) < 1)]
    with X hx h hn hs
  change 2*(n:ℝ) ≤ log X at hn
  have hl : 1 ≤ log X := by unfold logScale at h; linarith
  have hp := zero_lt_one.trans_le hl
  refine ⟨hx,hl,by linarith,?_,?_⟩
  · rw [mesh,spread,mul_one_div,show 50 = 2 + 48 by decide,pow_add,← div_div]
    exact div_le_div_of_nonneg_right ((div_le_one (by positivity)).mpr
      (hn.trans (show log X ≤ log X ^ 2 by nlinarith only [hl]))) (by positivity)
  rw [rpow_zero,rpow_one,mul_one,one_mul] at hs
  rw [spread,one_div,inv_mul_eq_div,one_le_div (by positivity)]
  exact hs

variable {n X : ℕ} {F : Frame n} {x y : Fin n → Idl}

theorem spread_pos (hx : 1 < X) : 0 < spread X :=
  one_div_pos.mpr (pow_pos (log_pos (by exact_mod_cast hx)) _)

theorem spread_le (hl : 1 ≤ log X) : spread X ≤ 1 :=
  (div_le_one (pow_pos (zero_lt_one.trans_le hl) _)).mpr (one_le_pow₀ hl)

theorem Fine.exp_le (h : Fine n X) : exp (n * mesh X) ≤ 1 + spread X := by
  have hs := h.small
  have hb := spread_le h.log_ge
  have hp := mesh_pos h.large
  apply (exp_bound_div_one_sub_of_interval (by positivity) (by linarith)).trans
  rw [div_le_iff₀ (by linarith)]
  nlinarith only [hs,mul_nonneg (show 0 ≤ (n:ℝ)*mesh X by positivity)
    (sub_nonneg.mpr hb)]

theorem Fine.product (h : Fine n X) {u v : Fin n → ℝ} (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (he : ∀ i, u i ≤ exp (mesh X) * v i) :
    ∏ i, u i ≤ (1+spread X) * ∏ i, v i := by
  apply (prod_le_prod₀ (fun i _ => hu i) (fun i _ => he i)).trans
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,← exp_nat_mul]
  exact mul_le_mul_of_nonneg_right h.exp_le (prod_nonneg fun i _ => hv i)

theorem size_prod (x : Fin n → Idl) : sizeOfTuple x = ∏ i, massN (x i) := by
  rw [sizeOfTuple,idealProduct,massN,map_prod,Nat.cast_prod]
  rfl

theorem size_le (hx : x ∈ F.points) : sizeOfTuple x ≤ ∏ i, (F.upper i:ℝ) := by
  rw [size_prod]
  refine prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) fun i _ => Nat.cast_le.mpr ?_
  exact (mem_band.mp (Fintype.mem_piFinset.mp hx i)).2.2.2

theorem upper_le_size (h : Fine n X) (ht : Thin F X) (hx : x ∈ F.points) :
    ∏ i, (F.upper i:ℝ) ≤ (1+spread X) * sizeOfTuple x := by
  rw [size_prod]
  refine h.product (fun i => Nat.cast_nonneg _) (fun i => Nat.cast_nonneg _) fun i => ?_
  have hm := mem_points.mp hx i
  refine (Nat.floor_le (exp_pos (F.hi i)).le).trans ?_
  have he : F.hi i ≤ mesh X + ell (x i) := by linarith [ht i,hm.2.2.1]
  simpa only [exp_add,ell,exp_log (massN_pos hm.1.ne_zero)] using exp_le_exp.mpr he

theorem upper_prod (h : Fine n X) (ht : Thin F X) (hm : (F.shell X).Nonempty) :
    (∏ i, (F.upper i:ℝ)) ≤ 2*X := by
  obtain ⟨x,hx⟩ := hm
  obtain ⟨hp,hi⟩ := mem_filter.mp hx
  exact (upper_le_size h ht hp).trans (mul_le_mul (by linarith [spread_le h.log_ge])
    hi.2 (Nat.cast_nonneg _) (by norm_num))

theorem size_diff (h : Fine n X) (ht : Thin F X) (hm : (F.shell X).Nonempty)
    (hx : x ∈ F.points) (hy : y ∈ F.points) :
    sizeOfTuple x - sizeOfTuple y ≤ 2 * (spread X * X) := by
  have hh := (size_le hx).trans (upper_le_size h ht hy)
  have he := mul_le_mul_of_nonneg_left ((size_le hy).trans (upper_prod h ht hm))
    (spread_pos h.large).le
  linarith

end Rect
end Disc35
end
