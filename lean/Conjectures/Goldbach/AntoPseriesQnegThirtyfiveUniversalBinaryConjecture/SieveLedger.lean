import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.SieveKernel
import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.PrimeBands

/-! Weighted Buchstab identity. Each squarefree divisor pays its absolute
error just once. This specializes the branching and balance arguments of
Disc47 (Apache-2.0) to a direct sum of errors at the available level. -/
open Finset Filter Topology Mine41
open scoped Classical
noncomputable section
namespace Disc35
namespace Sieve

variable {ι X : Type*} {s d : Finset ι} {i : ι} {w g : ι → ℝ}
  {t y σ b c ρ : ℝ} {a : Weight X} {m : ι → X → Prop}

def screened (a : Weight X) (m : ι → X → Prop) (s : Finset ι) :=
  a.measure (safe m s)

def err (a : Weight X) (m : ι → X → Prop) (g : ι → ℝ) (y : ℝ) (d : Finset ι) :=
  |a.measure (allHit m d) - y * coeff g d|

def cap (a : Weight X) (m : ι → X → Prop) (g w : ι → ℝ) (s : Finset ι) (y t : ℝ) :=
  ∑ d ∈ cut w s t, err a m g y d

def Control (a : Weight X) (m : ι → X → Prop) (g w : ι → ℝ)
    (s : Finset ι) (y t σ b : ℝ) : Prop :=
  σ * (screened a m s - y * V g s) ≤ y * V g s * b + cap a m g w s y t

theorem cap_nonneg (a : Weight X) (m : ι → X → Prop) (g w : ι → ℝ)
    (s : Finset ι) (y t : ℝ) : 0 ≤ cap a m g w s y t :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem cap_empty (a : Weight X) (m : ι → X → Prop) (g w : ι → ℝ)
    (y : ℝ) (ht : 0 ≤ t) :
    cap a m g w ∅ y t = |screened a m ∅ - y| := by
  have h : cut w ∅ t = {∅} := by
    ext d
    rw [mem_cut,mem_singleton,subset_empty]
    exact ⟨And.left,fun hd => ⟨hd,by rw [hd];simpa [wt] using ht⟩⟩
  have he : allHit m ∅ = safe m ∅ := by funext x; simp [safe,allHit]
  simp [cap,h,err,coeff,screened,he]

theorem Control.enlarge (h : Control a m g w s y t σ b) (hy : 0 ≤ y)
    (hg : Regular g s) (hb : b ≤ c) : Control a m g w s y t σ c :=
  h.trans (add_le_add (mul_le_mul_of_nonneg_left hb (mul_nonneg hy hg.V_pos.le)) le_rfl)

theorem empty (a : Weight X) (m : ι → X → Prop) (g w : ι → ℝ) (hy : 0 ≤ y) (ht : 0 ≤ t)
    (hσ : |σ| ≤ 1) (hb : 0 ≤ b) : Control a m g w ∅ y t σ b := by
  rw [Control,cap_empty a m g w y ht,show V g ∅ = 1 by simp [V],mul_one]
  exact (le_abs_self _).trans (by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hσ).trans (le_add_of_nonneg_left (mul_nonneg hy hb)))

variable [DecidableEq ι]

theorem struck (a : Weight X) (m : ι → X → Prop) (hi : i ∉ d) (g : ι → ℝ) (y : ℝ) :
    err (a.restrict (m i)) m g (y*g i) d = err a m g y (insert i d) := by
  rw [err,err,a.restrict_measure,coeff_insert _ hi,mul_assoc]
  congr 2
  exact a.congr fun _ _ => by simp [allHit]

theorem balance (a : Weight X) (m : ι → X → Prop) (s : Finset ι) (i : ι) :
    screened a m (insert i s) + screened (a.restrict (m i)) m s = screened a m s := by
  have he : safe m (insert i s) = fun x => ¬ m i x ∧ safe m s x := by
    funext x; simp [safe]
  rw [screened,he]
  exact a.split (m i) (safe m s)

theorem cap_fork (hi : i ∉ s) (a : Weight X) (m : ι → X → Prop) (g w : ι → ℝ) (y t : ℝ) :
    cap a m g w s y t + cap (a.restrict (m i)) m g w s (y*g i) (t-w i) ≤
    cap a m g w (insert i s) y t := by
  unfold cap
  rw [← sum_filter_add_sum_filter_not (cut w (insert i s) t) (i ∈ ·)]
  conv_rhs => rw [add_comm]
  refine add_le_add (sum_le_sum_of_subset_of_nonneg ?_ ?_) ?_
  · intro d hd
    obtain ⟨hs,ht⟩ := mem_cut.mp hd
    exact mem_filter.mpr ⟨mem_cut.mpr ⟨hs.trans (subset_insert _ _),ht⟩,fun h => hi (hs h)⟩
  · exact fun _ _ _ => abs_nonneg _
  apply sum_le_sum_of_injOn (insert i)
  · intro d hd e he h
    have hn : i ∉ d := fun h => hi ((mem_cut.mp hd).1 h)
    have hn' : i ∉ e := fun h => hi ((mem_cut.mp he).1 h)
    simpa only [erase_insert hn,erase_insert hn'] using congrArg (fun d => erase d i) h
  · intro d hd
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hd
    obtain ⟨hs,ht⟩ := mem_cut.mp hq
    have hn : i ∉ q := fun h => hi (hs h)
    refine mem_filter.mpr ⟨mem_cut.mpr ⟨insert_subset_insert i hs,?_⟩,mem_insert_self ..⟩
    rw [wt,sum_insert hn,add_comm]
    exact le_sub_iff_add_le.mp ht
  · intro d hd
    exact (struck a m (fun h => hi ((mem_cut.mp hd).1 h)) g y).le
  · exact fun _ _ _ => abs_nonneg _

theorem combine (hd : d ⊆ s)
    (h : Control a m g w d y t σ b)
    (hs : ∀ i ∈ s, ∀ e ⊆ s, i ∉ e → Control (a.restrict (m i)) m g w e (y*g i) (t-w i) (-σ) c) :
    σ * (screened a m s - y * V g s) ≤
      y * V g d * (b+c) - y * V g s * c + cap a m g w s y t := by
  refine grow (P:=fun e => σ * (screened a m e - y * V g e) ≤
    y * V g d * (b+c) - y * V g e * c + cap a m g w e y t) hd ?_ ?_
  · unfold Control at h
    linarith
  intro i hi e he hn ih
  have hc := cap_fork hn a m g w y t
  have hp := hs i hi e he hn
  unfold Control at hp
  rw [V_insert _ hn,eq_sub_of_add_eq (balance a m e i)]
  linarith

end Sieve
open Sieve

theorem ledger_apply {ι X : Type*} [DecidableEq ι] {s d : Finset ι} {w g : ι → ℝ}
    {t y σ b c ρ b' : ℝ} {a : Weight X} {m : ι → X → Prop}
    (hg : Regular g s) (hy : 0 ≤ y) (hd : d ⊆ s)
    (h : Control a m g w d y t σ b)
    (hs : ∀ i ∈ s, ∀ e ⊆ s, i ∉ e → Control (a.restrict (m i)) m g w e (y*g i) (t-w i) (-σ) c)
    (hr : V g d ≤ V g s * ρ) (hb : 0 ≤ b+c) (hb' : ρ*(b+c) ≤ b'+c) :
    Control a m g w s y t σ b' := by
  refine (Sieve.combine hd h hs).trans (add_le_add ?_ le_rfl)
  rw [sub_le_iff_le_add,← mul_add]
  exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr hy) hb)
    (by rw [← mul_assoc,mul_assoc _ ρ];exact mul_le_mul_of_nonneg_left hb' (mul_nonneg hy hg.V_pos.le))

end Disc35
end
