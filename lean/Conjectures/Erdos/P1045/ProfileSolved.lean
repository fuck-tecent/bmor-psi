import Mathlib
import Conjectures.Erdos.P1045.Defs
import Conjectures.Erdos.P1045.FastCore
import Conjectures.Erdos.P1045.FastProfileSound
import Conjectures.Erdos.P1045.Prof00
import Conjectures.Erdos.P1045.ProfCertSolved
import Conjectures.Erdos.P1045.ProfileTheory

namespace Conjectures.Erdos.P1045.ProfileSolved

open FastProfileSound Real

variable {spec : FastCore.ProfileSpec}

private theorem averaged_eq (header : RealProfileHeader spec) (aa bb : MatrixR) (pos : ℝ) (row : ℤ) :
    ProfileTheory.averaged 162 (P spec) aa bb pos row = panel spec aa bb row.toNat pos := by
  rcases le_total 0 row with hr | hr
  · obtain ⟨base,rfl⟩ := Int.eq_ofNat_of_zero_le hr
    simp [ProfileTheory.averaged,panel,coeff]
  · have hz (lag : ℕ) : P spec 0 lag = 0 := by
      by_contra hn
      have := (header.support 0 lag hn).1
      omega
    simp [ProfileTheory.averaged,panel,Int.toNat_of_nonpos hr,hz]

private theorem roof_eq (header : RealProfileHeader spec) (aa bb : MatrixR) (pos : ℝ) (row : ℕ) :
    ProfileTheory.W (ProfileTheory.averaged 162 (P spec) aa bb pos) row = W spec aa bb row pos := by
  simp only [ProfileTheory.W,W,averaged_eq header,Int.toNat_natCast,
    show ((row : ℤ) - 1).toNat = row - 1 by omega,show ((row : ℤ) + 1).toNat = row + 1 by omega]

private theorem bern_eq (header : RealProfileHeader spec) (aa bb : MatrixR) (cell degree : ℕ) (hd : degree < 4) :
    ProfileTheory.profileBern 162 grid (P spec) aa bb cell degree = P_bern spec aa bb cell degree := by
  simp only [ProfileTheory.profileBern,show (cell : ℤ) + 1 = ((cell + 1 : ℕ) : ℤ) by omega,roof_eq header]
  interval_cases degree <;> norm_num [P_bern,poly] <;> ring

private theorem tail_eq (cell degree : ℕ) (hd : degree < 4) :
    ProfileTheory.tailBern (3061/10000) (1605/1000) grid cell degree = t_tail cell degree := by
  by_cases hc : cell < 2
  · interval_cases cell <;> interval_cases degree <;>
      norm_num [ProfileTheory.tailBern,t_tail,tailWeight] <;> ring
  have hz : 2 - (cell : ℝ) - degree/3 ≤ 0 := by
    have h2 : (2 : ℝ) ≤ cell := by exact_mod_cast (by omega : 2 ≤ cell)
    linarith [Nat.cast_nonneg (α := ℝ) degree]
  simp [ProfileTheory.tailBern,t_tail,tailWeight,show cell ≠ 0 by omega,show cell ≠ 1 by omega,
    max_eq_right hz,show 6 - 3*cell - degree = 0 by omega]

private theorem tag_bound {idx : ℕ} (cert : RealProfileTag spec idx) :
    ProfileTheory.TagBound 162 grid (3061/10000) (1605/1000) (P spec)
      (fun arg par => costAt (pt spec idx) arg par) (denomAt (pt spec idx)) (bound spec idx) := by
  obtain ⟨aa,bb,lines,cells,_⟩ := cert.coefficients
  refine ⟨aa,bb,?_,?_⟩
  · intro base lag hn arg hr
    have hg := grid_bounds.1
    have htop := (cert.header.support base lag hn).2.2.2
    have hidx : lag + 2 ≤ 162 := by
      by_contra! hh
      have he := grid_mono hh.le
      rw [Nat.cast_ofNat,grid_end] at he
      linarith [pi_gt_three]
    have hi : ((lag+2 : ℕ) : ℝ)*grid = ProfileTheory.high grid lag := by
      simp [ProfileTheory.high]
    have hnear : (near base lag : ℝ)*grid ≤
        min (ProfileTheory.low grid base) (π/2 - ProfileTheory.high grid lag) := by
      refine le_min (grid_mono (min_le_left _ _)) ((grid_mono (min_le_right _ _)).trans ?_)
      rw [Nat.cast_sub hidx,Nat.cast_ofNat,sub_mul,grid_end,hi]
    have hl := (le_div_iff₀ hg).mpr (show ((lag-2 : ℕ) : ℝ)*grid ≤ arg from hr.1)
    have hu := (div_le_iff₀ hg).mpr (show arg ≤ ((lag:ℝ)+2)*grid from hr.2)
    refine ⟨(lines base lag hn).2 _ (by linarith only [hl]) (by linarith),?_⟩
    intro par hd hs
    exact (lines base lag hn).1 arg par hr.1 (hr.2.trans_eq hi.symm) (hnear.trans hd) hs
  · intro cell hc degree hd hn
    rw [bern_eq cert.header aa bb cell degree hd,tail_eq cell degree hd]
    exact cells cell hc degree hd hn

private noncomputable def fromCertificates (header : RealProfileHeader spec)
    (tags : ∀ idx, idx < 59 → RealProfileTag spec idx) : ProfileTheory.ProfileInput where
  N0 := 324
  M := 162
  g := grid
  α := 3061/10000
  γ := 1605/1000
  P := P spec
  h_order := by decide
  h_half := by decide
  h_grid := by norm_num [grid,ProfileTheory.grid]
  h_alpha := by norm_num
  h_gamma := by norm_num
  h_nonneg := header.nonnegative
  h_symm := header.symmetric
  h_support := by
    intro base lag hn
    simpa only [ProfileTheory.high,Nat.cast_add,Nat.cast_ofNat] using header.support base lag hn
  h_mass := header.mass
  h_cap := header.cap
  h_short_M := header.small
  h_short_sin := by
    intro arg hl hu
    rw [show (1.001 : ℝ) = 1001/1000 by norm_num]
    exact header.sine arg hl hu
  h_tail_const := by simpa only [alpha,header.tailFactor,Nat.cast_ofNat] using header.tail
  h_right_const := by
    have hr := header.right
    norm_num at hr ⊢
    exact hr
  h_t0 := by
    rw [show (1.001 : ℝ) = 1001/1000 by norm_num]
    exact header.total
  T := 57
  h_T := by decide
  tag := tag spec
  h_first := header.tagFirst
  h_last := header.tagLast
  B_left := bound spec 0
  B_right := bound spec 58
  B := fun idx => bound spec (idx+1)
  h_left := header.costs 0 (by decide)
  h_right := header.costs 58 (by decide)
  h_B := fun idx hi => header.costs (idx+1) (by omega)
  h_bridges := header.intervals
  left_tag := by
    simpa only [header.left,costAt,denomAt,ite_eq_right (by decide : 0 ≠ FastCore.unit),ite_true] using
      tag_bound (tags 0 (by decide))
  ordinary_tag := by
    intro idx hi
    obtain ⟨hl,hu⟩ := header.toGridFacts.ordinary (idx := idx+1) (by omega) (by omega)
    have hz : pt spec (idx+1) ≠ 0 := by omega
    simpa only [costAt,denomAt,ite_eq_right hu.ne,ite_eq_right hz,tag] using
      tag_bound (tags (idx+1) (by omega))
  right_tag := by
    simpa only [header.rightPoint,costAt,denomAt,ite_true] using tag_bound (tags 58 (by decide))

noncomputable def profileInput : ProfileTheory.ProfileInput :=
  fromCertificates ProfCertSolved.prof_cert_header ProfCertSolved.prof_cert_tag

theorem profile_solved (n : ℕ) (ho : Odd n) (hn : 324 ≤ n) :
    ∃ p H : ℕ → ℕ → ℝ,
      SymmetricSplittingLaw n ((n - 1) / 2) p ∧
      RowMasses n ((n - 1) / 2) p H ∧
      RowCriterion n H 1 :=
  ProfileTheory.profile_implies_row_criterion profileInput n ho hn

end Conjectures.Erdos.P1045.ProfileSolved
