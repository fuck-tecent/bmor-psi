import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.RectProjection

section

noncomputable section

open Set MeasureTheory

namespace AquilaSpline
namespace KernelCert

def numLeft (j : ℕ) : ℕ := (7-2*(j % 4))*grains j

def numRight (j : ℕ) : ℕ := (2*(j % 4)+1)*grains j

def leftBlock (k : ℕ) : ℕ := ∑ r ∈ Finset.range 4, if 64 ≤ 4*k+r then numLeft (4*k+r) else 0

def rightBlock (k : ℕ) : ℕ := ∑ r ∈ Finset.range 4, if 64 ≤ 4*k+r then numRight (4*k+r) else 0

def atomNum (k : ℕ) : ℕ :=
  (if k < 1024 then leftBlock k else 0)+(if k=0 then 0 else rightBlock (k-1))

def atomDiff (k : ℕ) : ℤ := (if k=0 then 34359738368 else 0)-(atomNum k : ℤ)

theorem midpoint_weights (j : ℕ) :
    (coarseHi j-mid j)/(coarseHi j-coarseLo j) = (7-2*(j % 4) : ℕ)/8 ∧
    (mid j-coarseLo j)/(coarseHi j-coarseLo j) = (2*(j % 4)+1 : ℕ)/8 := by
  have hmod := Nat.mod_lt j (by decide : 0<4)
  have hu : 2*(j % 4) ≤ 7 := by omega
  have hd : ((4:ℕ) * (j/4) + (j % 4) : ℕ) = j := by simpa only [add_comm] using Nat.mod_add_div j 4
  have hD : (4:ℝ)*(j/4:ℕ)+((j % 4):ℕ) = (j:ℝ) := by exact_mod_cast hd
  rw [coarse_width]
  unfold coarseHi coarseLo gridPt mid fineLo fineHi gridPt
  push_cast [hu]
  constructor <;> linarith

theorem atom_row (j : ℕ) (s : ℝ) (f : RealL2) :
    fineMass j • chordPath j s f (mid j) = (1/34359738368:ℝ) •
      ((numLeft j:ℝ) • path s f (gridPt 16 (j/4)) +
       (numRight j:ℝ) • path s f (gridPt 16 (j/4+1))) := by
  obtain ⟨hl,hr⟩ := midpoint_weights j
  unfold chordPath chord
  rw [hl,hr,smul_add,smul_add,smul_smul,smul_smul,smul_smul,smul_smul]
  unfold numLeft numRight fineMass
  push_cast only [Nat.cast_mul]
  congr 1 <;> congr 1 <;> ring

theorem range_four {E : Type*} [AddCommMonoid E] (n : ℕ) (f : ℕ → E) :
    ∑ j ∈ Finset.range (4*n), f j = ∑ k ∈ Finset.range n, ∑ r ∈ Finset.range 4, f (4*k+r) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ,Finset.sum_range_add,ih,Finset.sum_range_succ (fun k ↦ ∑ r ∈ Finset.range 4, f (4*k+r))]

theorem fill_fine {E : Type*} [AddCommMonoid E] (f : ℕ → E) :
    ∑ j ∈ fineSet, f j = ∑ j ∈ Finset.range 4096, if 64 ≤ j then f j else 0 := by
  rw [← Finset.sum_range_add_sum_Ico (fun j ↦ if 64 ≤ j then f j else 0) (by decide : 64 ≤ 4096)]
  rw [Finset.sum_eq_zero (fun j hj ↦ if_neg (not_le.mpr (Finset.mem_range.mp hj))),zero_add]
  exact Finset.sum_congr rfl (fun j hj ↦ (if_pos (Finset.mem_Ico.mp hj).1).symm)

set_option maxRecDepth 4096 in
theorem atom_sum {E : Type*} [AddCommGroup E] [Module ℝ E] (F : ℕ → E) :
    (∑ j ∈ fineSet, ((numLeft j:ℝ) • F (j/4)+(numRight j:ℝ) • F (j/4+1))) =
      ∑ k ∈ Finset.range 1025, (atomNum k:ℝ) • F k := by
  have hn : 4096 = 4*1024 := by decide
  rw [fill_fine,hn,range_four]
  have hblocks (k : ℕ) : (∑ r ∈ Finset.range 4, if 64 ≤ 4*k+r then
      (numLeft (4*k+r):ℝ) • F ((4*k+r)/4)+(numRight (4*k+r):ℝ) • F ((4*k+r)/4+1) else 0) =
      (leftBlock k:ℝ) • F k+(rightBlock k:ℝ) • F (k+1) := by
    unfold leftBlock rightBlock
    push_cast only [Nat.cast_sum]
    rw [Finset.sum_smul,Finset.sum_smul,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r hr
    have he : (4*k+r)/4 = k := by have := Finset.mem_range.mp hr; omega
    by_cases h : 64 ≤ 4*k+r <;> simp [h,he]
  simp_rw [hblocks]
  rw [Finset.sum_add_distrib]
  unfold atomNum
  push_cast only [Nat.cast_add]
  simp_rw [add_smul]
  rw [Finset.sum_add_distrib,show 1025=1024+1 by decide,
    Finset.sum_range_succ (fun k ↦ (↑(if k<1024 then leftBlock k else 0):ℝ) • F k),
    Finset.sum_range_succ' (fun k ↦ (↑(if k=0 then 0 else rightBlock (k-1)):ℝ) • F k)]
  simp only [lt_irrefl,if_false,Nat.cast_zero,zero_smul,add_zero,if_true,Nat.add_one_ne_zero,
    Nat.add_one_sub_one]
  apply congrArg₂ (·+·) _ rfl
  apply Finset.sum_congr rfl
  intro k hk
  rw [if_pos (Finset.mem_range.mp hk)]

theorem projected_atoms (s : ℝ) (f : RealL2) :
    projected s f = ∑ k ∈ Finset.range 1025, ((atomDiff k:ℝ)/34359738368) • path s f (gridPt 16 k) := by
  unfold projected
  simp_rw [atom_row]
  rw [← Finset.smul_sum,atom_sum (fun k ↦ path s f (gridPt 16 k))]
  unfold atomDiff
  push_cast only [Int.cast_sub,Int.cast_natCast]
  simp_rw [sub_div,sub_smul]
  rw [Finset.sum_sub_distrib]
  apply congrArg₂ (·-·)
  · rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by decide : 0 < 1025))]
    · simp [path,gridPt,translateL_zero]
    · intro k _ hk
      simp [hk]
  · rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [smul_smul]
    congr 1
    ring

end KernelCert
end AquilaSpline

end
end

section

noncomputable section

open Set MeasureTheory
open scoped RealInnerProductSpace

namespace AquilaSpline
namespace KernelCert

def vecCorr (f : RealL2) (t : ℝ) : ℝ := ⟪f,translateL t f⟫

theorem vecCorr_zero (f : RealL2) : vecCorr f 0 = ‖f‖^2 := by
  rw [vecCorr,translateL_zero,real_inner_self_eq_norm_sq]

theorem translate_inner (a : ℝ) (u v : RealL2) :
    ⟪translateL a u,translateL a v⟫ = ⟪u,v⟫ := by
  change ⟪(Lp.compMeasurePreservingₗᵢ ℝ _ _ : RealL2 →ₗᵢ[ℝ] RealL2) u,
    (Lp.compMeasurePreservingₗᵢ ℝ _ _ : RealL2 →ₗᵢ[ℝ] RealL2) v⟫ = _
  exact LinearIsometry.inner_map_map _ _ _

theorem inner_pair_shift (f : RealL2) (a b : ℝ) :
    ⟪translateL a f,translateL b f⟫ = vecCorr f (b-a) := by
  conv_lhs =>
    rhs
    rw [← show a+(b-a) = b by ring,translateL_add]
  exact translate_inner _ _ _

theorem vecCorr_neg (f : RealL2) (t : ℝ) : vecCorr f (-t) = vecCorr f t := by
  rw [show -t=0-t by ring,← inner_pair_shift,translateL_zero,real_inner_comm]
  rfl

theorem vecCorr_toLp {f : ℝ → ℝ} (hf : MemLp f 2) (t : ℝ) :
    vecCorr (hf.toLp f) t = corrReal f t := by
  rw [vecCorr,MeasureTheory.L2.inner_def,corrReal]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp,translateL_ae hf t] with x hx hy
  simp [hx,hy,mul_comm]

theorem vecCorr_diff (f : RealL2) (t v : ℝ) :
    vecCorr (diffL v f) t = 2*vecCorr f t-vecCorr f (t+v)-vecCorr f (t-v) := by
  unfold vecCorr diffL
  rw [map_sub,inner_sub_left,inner_sub_right,inner_sub_right,← translateL_add,inner_pair_shift,
    inner_pair_shift]
  rw [show t+v-v=t by ring]
  dsimp only [vecCorr]
  ring

theorem diff_sq (f : RealL2) (v : ℝ) :
    ‖diffL v f‖^2 = 2*(vecCorr f 0-vecCorr f v) := by
  rw [← vecCorr_zero,vecCorr_diff]
  simp only [zero_add,zero_sub,vecCorr_neg]
  ring

theorem double_diff_sq (f : RealL2) (s v : ℝ) :
    ‖diffL v (diffL s f)‖^2 = 4*vecCorr f 0-4*(vecCorr f v+vecCorr f s)+
      2*(vecCorr f (s-v)+vecCorr f (s+v)) := by
  rw [diff_sq,vecCorr_zero,diff_sq,vecCorr_diff]
  rw [show v-s= -(s-v) by ring,vecCorr_neg,add_comm v s]
  ring

theorem projected_diff (l s : ℝ) (f : RealL2) : projected l (diffL s f) = diffL s (projected l f) := by
  rw [projected_atoms,projected_atoms]
  simp only [diffL,map_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [path,map_sub,smul_sub,map_smul,path,← translateL_add,← translateL_add,add_comm]

theorem group_pairs {ι β R : Type*} [DecidableEq β] [CommRing R] (I : Finset ι) (T : Finset β)
    (tag : ι → ι → β) (w : ι → ι → R) (F : β → R) (h : ∀ i ∈ I, ∀ j ∈ I, tag i j ∈ T) :
    (∑ i ∈ I, ∑ j ∈ I, w i j*F (tag i j)) =
      ∑ k ∈ T, (∑ i ∈ I, ∑ j ∈ I, if tag i j=k then w i j else 0)*F k := by
  simp only [Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.sum_eq_single_of_mem (tag i j) (h i hi j hj)]
  · simp
  · intro c _ hc
    simp [Ne.symm hc]

def offsets : Finset ℤ := Finset.Icc (-1024) 1024

def diagonal (k : ℤ) : ℤ := ∑ i ∈ Finset.range 1025, ∑ j ∈ Finset.range 1025,
  if (j:ℤ)-i = k then atomDiff i*atomDiff j else 0

theorem atomOffset_mem (i j : ℕ) (hi : i ∈ Finset.range 1025) (hj : j ∈ Finset.range 1025) :
    (j:ℤ)-i ∈ offsets := by
  obtain hi := Finset.mem_range.mp hi
  obtain hj := Finset.mem_range.mp hj
  apply Finset.mem_Icc.mpr
  omega

theorem projected_corr (l t : ℝ) (f : RealL2) :
    vecCorr (projected l f) t =
      (∑ k ∈ offsets, (diagonal k:ℝ)*vecCorr f (t+l*(k:ℝ)/16))/34359738368^2 := by
  rw [vecCorr,projected_atoms,map_sum]
  simp only [map_smul,sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right,path,← translateL_add,
    inner_pair_shift]
  have he : ∀ i ∈ Finset.range 1025, ∀ j ∈ Finset.range 1025, (j:ℤ)-i ∈ offsets :=
    fun i hi j hj ↦ atomOffset_mem i j hi hj
  have h := group_pairs (Finset.range 1025) offsets (fun i j ↦ (j:ℤ)-i)
    (fun i j ↦ (atomDiff i:ℝ)*atomDiff j) (fun k ↦ vecCorr f (t+l*(k:ℝ)/16)) he
  unfold diagonal
  push_cast only [Int.cast_sum,Int.cast_ite,Int.cast_mul,Int.cast_zero]
  rw [← h,Finset.sum_div]
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  unfold gridPt
  push_cast
  rw [show t+l*(j/16)-l*(i/16) = t+l*(j-i)/16 by ring]
  ring

end KernelCert
end AquilaSpline

end
end
