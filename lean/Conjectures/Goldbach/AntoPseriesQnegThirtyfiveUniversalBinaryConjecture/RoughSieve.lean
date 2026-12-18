import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.SieveMesh

/-! Shifted sieve with a disjoint large-prime divisor. In the error sum
the large primes are recovered by deleting the small sieve band. This
will let all marked divisors share a single level of distribution. -/
open Finset Filter Topology Real Mine41
open scoped Classical
noncomputable section
namespace Disc35
namespace Sieve
open Prices

structure Base (B : ℝ) : Prop where
  low : 2 ≤ B
  mild : Mild B
  covers : ∀ q i, i ≤ 1100 → Covers freq (dir q) (levelAt i) (cost slim q i) B

theorem base : ∀ᶠ B in atTop, Base B := by
  filter_upwards [eventually_ge_atTop (2:ℝ),mild,cover_1100] with B h₁ h₂ h₃
  exact ⟨h₁,h₂,h₃⟩

def mark (z : R) (p : Idl) (x : R) : Prop := p ∣ prin (z-x)

def Clean (B : ℝ) (z : R) (a : Weight R) :=
  ∀ x ∈ a.points, prin (z-x) ≠ 0 ∧ ∀ p : Idl, Prime p → mark z p x → B < ell p

def sift (z : R) (X : ℕ) (a : Weight R) (I : Idl) :=
  a.measure (fun x => Rough X (prin (z-x)) ∧ I ∣ prin (z-x))

def discrepancySum (B : ℝ) (z : R) (X : ℕ) (a : Weight R) (y : ℝ) :=
  ∑ d ∈ level B X, err a (mark z) freq y d

def portion (B : ℝ) (z : R) (X : ℕ) (a : Weight R) (y : ℝ) (D : Finset Idl) :=
  ∑ d ∈ level B X with d \ primeBand B (cutoff X) = D, err a (mark z) freq y d

variable {B y : ℝ} {z : R} {X : ℕ} {a : Weight R} {D d : Finset Idl}

theorem safe_iff (hx : 1 < X) (ha : Clean B z a) {x : R} (hm : x ∈ a.points) :
    safe (mark z) (primeBand B (cutoff X)) x ↔ Rough X (prin (z-x)) := by
  constructor
  · refine fun h => ⟨(ha x hm).1,fun p hp hd => ?_⟩
    rw [coord,lt_div_iff₀ (logScale_pos hx)]
    exact lt_of_not_ge fun hn => h p (mem_primeBand.mpr ⟨hp,(ha x hm).2 p hp hd,hn⟩) hd
  intro h p hp hd
  obtain ⟨hp,_,hb⟩ := mem_primeBand.mp hp
  exact ((lt_div_iff₀ (logScale_pos hx)).mp (h.2 p hp hd)).not_ge hb

theorem screened_eq (hx : 1 < X) (ha : Clean B z a) (hD : Primes D) :
    screened (a.restrict (allHit (mark z) D)) (mark z) (primeBand B (cutoff X)) =
      sift z X a (∏ p ∈ D, p) := by
  rw [screened,Weight.restrict_measure]
  refine a.congr fun x hm => ?_
  rw [safe_iff hx ha hm,hD.prod_dvd,and_comm]
  rfl

theorem err_union (h : Disjoint D d) :
    err (a.restrict (allHit (mark z) D)) (mark z) freq (y * coeff freq D) d =
      err a (mark z) freq y (D ∪ d) := by
  rw [err,Weight.restrict_measure,err,coeff,coeff,coeff,prod_union h,← mul_assoc]
  have he : (fun x => allHit (mark z) D x ∧ allHit (mark z) d x) =
      allHit (mark z) (D ∪ d) := by
    funext x
    simp only [allHit,Finset.forall_mem_union]
  rw [he]

theorem cap_portion (hx : 1 < X) (hb : B ≤ cutoff X) (hD : D ⊆ primeBand (cutoff X) (log X)) :
    cap (a.restrict (allHit (mark z) D)) (mark z) freq ell (primeBand B (cutoff X))
      (y * coeff freq D) (budget X - wt ell D) ≤ portion B z X a y D := by
  let s := primeBand B (cutoff X)
  have hdis : Disjoint D s := disjoint_left.mpr fun _ hp hq =>
    (mem_primeBand.mp (hD hp)).2.1.not_ge (mem_primeBand.mp hq).2.2
  have hrec {e : Finset Idl} (he : e ⊆ s) : (D ∪ e) \ s = D := by
    ext p
    rw [Finset.mem_sdiff,mem_union]
    exact ⟨fun h => h.1.resolve_right (fun hp => h.2 (he hp)),
      fun h => ⟨Or.inl h,disjoint_left.mp hdis h⟩⟩
  apply sum_le_sum_of_injOn (fun d => D ∪ d)
  · intro d hd e he heq
    have hr {r : Finset Idl} (hr : r ⊆ s) : (D ∪ r) \ D = r := by
      ext p
      rw [Finset.mem_sdiff,mem_union]
      exact ⟨fun h => h.1.resolve_left h.2,fun h => ⟨Or.inr h,
        fun h' => disjoint_left.mp hdis h' (hr h)⟩⟩
    exact (hr (mem_cut.mp hd).1).symm.trans
      ((congrArg (· \ D) heq).trans (hr (mem_cut.mp he).1))
  · intro e he
    obtain ⟨d,hd,rfl⟩ := mem_image.mp he
    obtain ⟨hd,ht⟩ := mem_cut.mp hd
    refine mem_filter.mpr ⟨mem_level.mpr ⟨union_subset (hD.trans (band_subset hb le_rfl))
      (hd.trans (band_subset le_rfl (cutoff_le hx))),?_⟩,hrec hd⟩
    rw [wt,sum_union (hdis.mono_right hd),add_comm]
    exact le_sub_iff_add_le.mp ht
  · intro d hd
    exact (err_union (hdis.mono_right (mem_cut.mp hd).1)).le
  exact fun _ _ _ => abs_nonneg _

def multiplier (q : Bool) (i : ℕ) := 1 + dir q * cost slim q i

end Sieve
open Sieve Prices

theorem rough_bounds {B y : ℝ} {z : R} {X i : ℕ} {a : Weight R} {D : Finset Idl}
    (hb : Base B) (hx : 1 < X) (hb' : B ≤ cutoff X) (ha : Clean B z a) (hy : 0 ≤ y)
    (hD : D ⊆ primeBand (cutoff X) (log X)) (q : Bool) (hi : i ≤ 1100)
    (ht : wt ell D + levelAt i * cutoff X ≤ budget X) :
    dir q * (sift z X a (∏ p ∈ D, p) -
      y * survival B X * (coeff freq D * multiplier q i)) ≤ portion B z X a y D := by
  have hp := (band_primes _ _).sub hD
  have h := hb.covers q i hi (cutoff_pos hx) Subset.rfl
    (mul_nonneg hy hp.coeff_pos.le) (show levelAt i * cutoff X ≤ budget X - wt ell D by linarith)
    (a.restrict (allHit (mark z) D)) (mark z)
  rw [Control,screened_eq hx ha hp] at h
  have hu := h.trans (add_le_add le_rfl (cap_portion hx hb' hD))
  unfold survival euler multiplier
  cases q <;> norm_num [dir] at hu ⊢ <;> linarith only [hu]

end Disc35
end
