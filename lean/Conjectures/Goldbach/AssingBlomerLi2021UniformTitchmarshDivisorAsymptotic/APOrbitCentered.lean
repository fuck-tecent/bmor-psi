import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APOrbitApply
import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APMeanHit

/-! Isolate one residue of the common period and subtract its full-period contribution. -/

noncomputable section
open Dwork.Tau.Mean.Geom Finset
open scoped Classical

namespace TDAP.Complete


open Goldbach.Dyadic2k.HighModulus
open scoped SchwartzMap FourierTransform
open scoped ContDiff Topology

open Fold Filter

variable {x M N Q c n m g e f d s : ℕ} {a Δ : ℤ}


variable {q w : ℕ}

def center (M : ℕ) (T : ℕ) (f : ℕ → ℝ) : ℂ :=
  (∑ l ∈ Icc 1 ⌊4*(M:ℝ)⌋₊, big ((l:ℝ)/M) * (f l:ℂ)) -
    (M:ℂ) * majorHat 0 * (((∑ l ∈ range T, f l)/(T:ℝ):ℝ):ℂ)

def cross (M : ℕ) (a : ℤ) (n m q w : ℕ) : ℂ :=
  center M (q.lcm w) (fun l => hit a q (l*n) * hit a w (l*m))

def band (Q : ℕ) (S r : ℝ) (q : ℕ) : ℂ := cutC S r ((q:ℝ)/Q)

def weighted (M Q : ℕ) (S r : ℝ) (a : ℤ) (n m q w : ℕ) : ℂ :=
  band Q S r q * band Q S r w * cross M a n m q w

theorem cross_zero (M : ℕ) (hq : 0 < q) (ha : (q.gcd w).Coprime a.natAbs)
    (hc : ¬ ((q.gcd w):ℤ) ∣ (n:ℤ) - m) : cross M a n m q w = 0 := by
  simp [cross,center,Mean.hit_incompatible hq ha hc]

theorem joint_solution (a : ℤ) (hq : 0 < q) (hw : 0 < w)
    (hn : n.Coprime q) (hm : m.Coprime w) (hc : ((q.gcd w):ℤ) ∣ (n:ℤ) - m) :
    ∃ z : ℤ, (q:ℤ) ∣ z*n-a ∧ (w:ℤ) ∣ z*m-a ∧
      ∀ l : ℕ, hit a q (l*n) * hit a w (l*m) =
        if (l:ZMod (q.lcm w)) = z then 1 else 0 := by
  obtain ⟨t,ht,ht'⟩ := Nat.chineseRemainder' (Nat.modEq_iff_dvd.mpr hc).symm
  have hu : t.Coprime (q.lcm w) := by
    rw [Mean.coprime_lcm,Nat.coprime_iff_gcd_eq_one,Nat.coprime_iff_gcd_eq_one,
      ht.gcd_eq,ht'.gcd_eq]
    exact ⟨hn,hm⟩
  let : NeZero (q.lcm w) := ⟨(Nat.lcm_pos hq hw).ne'⟩
  let y : ZMod (q.lcm w) := a*(t:ZMod (q.lcm w))⁻¹
  have he : ∀ l : ℕ, hit a q (l*n) * hit a w (l*m) =
      if (l:ZMod (q.lcm w)) = (y.val:ℤ) then 1 else 0 := by
    intro l
    rw [Mean.compatible ht ht',hit]
    simp only [Mean.hit_residue a hu,Int.cast_natCast,ZMod.natCast_zmod_val,y]
  refine ⟨y.val,?_,?_,he⟩
  all_goals
    have hh := he y.val
    rw [Int.cast_natCast,ite_eq_left rfl] at hh
    simp only [hit,Nat.cast_mul] at hh
    split_ifs at hh <;> simp_all

theorem cross_eq (M : ℕ) (a : ℤ) (hq : 0 < q) (hw : 0 < w)
    (hn : n.Coprime q) (hm : m.Coprime w) (hc : ((q.gcd w):ℤ) ∣ (n:ℤ) - m) :
    ∃ z : ℤ, (q:ℤ) ∣ z*n-a ∧ (w:ℤ) ∣ z*m-a ∧
    cross M a n m q w =
      (∑ l ∈ Icc 1 ⌊4*(M:ℝ)⌋₊, big ((l:ℝ)/M) *
        (if (l:ZMod (q.lcm w)) = z then 1 else 0)) -
         (((M:ℝ)/(q.lcm w):ℝ):ℂ)*majorHat 0 := by
  obtain ⟨z,h₁,h₂,hz⟩ := joint_solution a hq hw hn hm hc
  let : NeZero (q.lcm w) := ⟨(Nat.lcm_pos hq hw).ne'⟩
  let y : ZMod (q.lcm w) := z
  have he : (∑ l ∈ range (q.lcm w), hit a q (l*n)*hit a w (l*m)) = 1 := by
    rw [sum_eq_single_of_mem y.val (mem_range.mpr y.val_lt),hz,ZMod.natCast_zmod_val]
    · exact ite_eq_left rfl
    intro l hl hn'
    rw [hz,ite_eq_right]
    intro h
    exact hn' ((ZMod.val_natCast_of_lt (mem_range.mp hl)).symm.trans (congrArg ZMod.val h))
  refine ⟨z,h₁,h₂,?_⟩
  rw [cross,center,he]
  simp only [hz,apply_ite Complex.ofReal,Complex.ofReal_one,Complex.ofReal_zero,
    Complex.ofReal_div,Complex.ofReal_natCast]
  ring

end TDAP.Complete
end
