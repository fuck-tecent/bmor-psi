import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.Bilinear.Scale
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.TypeI.TypeIIc
namespace KcShift95.Bilinear
open scoped BigOperators
open Finset Classical KcSec10 KcSec10.Bil KcShift95.Reduction
noncomputable section

def cofactor (N : ℤ) (c : ℕ → ℂ) (m a : ℕ) : ℂ :=
  if 0 < (m : ℤ)-N ∧ a ∣ ((m:ℤ)-N).toNat then c (((m:ℤ)-N).toNat/a) else 0

lemma cofactor_eq_qsum (H : ℕ) (N : ℤ) (c : ℕ → ℂ) (m a : ℕ)
    (ha : 1 ≤ a) (hm : m ≤ 4*H) (hN : N.natAbs ≤ H) :
    cofactor N c m a =
      ∑ q ∈ Icc 1 ⌊5*(H:ℝ)⌋₊, if (m:ℤ)-N = (a:ℤ)*(q:ℤ) then c q else 0 := by
  classical
  let u := (m:ℤ)-N
  have ha0 : (0:ℤ) < a := by exact_mod_cast (by omega : 0 < a)
  have hfloor : ⌊5*(H:ℝ)⌋₊ = 5*H := by
    exact_mod_cast Nat.floor_natCast (5*H)
  unfold cofactor
  by_cases hc : 0 < u ∧ a ∣ u.toNat
  · rw [if_pos hc]
    let q := u.toNat/a
    have hqeq : (a:ℤ)*(q:ℤ) = u := by
      have h := Nat.mul_div_cancel' hc.2
      simpa only [Int.natCast_mul,Int.toNat_of_nonneg hc.1.le] using congrArg (fun n : ℕ => (n:ℤ)) h
    have hqpos : 1 ≤ q := by
      rcases Nat.eq_zero_or_pos q with hzero | hpos
      · rw [hzero,Nat.cast_zero,mul_zero] at hqeq
        exact (hc.1.ne' hqeq.symm).elim
      · exact hpos
    have hu : u ≤ (5*H:ℕ) := by
      have hNi : (N.natAbs:ℤ) ≤ H := by exact_mod_cast hN
      have hm' : (m:ℤ) ≤ 4*(H:ℤ) := by exact_mod_cast hm
      rw [Int.natCast_natAbs] at hNi
      have hn := (abs_le.mp hNi).1
      push_cast
      unfold u
      linarith
    have hqcap : q ≤ 5*H := by
      have h1 : (1:ℤ) ≤ a := by exact_mod_cast ha
      have hq0 : (0:ℤ) ≤ q := by positivity
      have hh := mul_le_mul_of_nonneg_right h1 hq0
      rw [one_mul,hqeq] at hh
      exact_mod_cast hh.trans hu
    have hqm : q ∈ Icc 1 ⌊5*(H:ℝ)⌋₊ := by rw [hfloor]; exact mem_Icc.mpr ⟨hqpos,hqcap⟩
    rw [sum_eq_single q]
    · rw [if_pos hqeq.symm]
    · intro q' hq' hne
      apply if_neg
      intro he
      have ht : (q:ℤ) = q' := mul_left_cancel₀ ha0.ne' (hqeq.trans he)
      exact hne (by exact_mod_cast ht.symm)
    · exact fun h => (h hqm).elim
  · rw [if_neg hc]
    symm
    refine sum_eq_zero fun q hq => if_neg ?_
    intro he
    have hq0 : (0:ℤ) < q := by exact_mod_cast (by have := (mem_Icc.mp hq).1; omega : 0 < q)
    have hu : u = (a:ℤ)*(q:ℤ) := he
    have hup : 0 < u := hu.symm ▸ mul_pos ha0 hq0
    have hd : a ∣ u.toNat := by
      rw [hu, Int.toNat_mul ha0.le hq0.le, Int.toNat_natCast, Int.toNat_natCast]
      exact dvd_mul_right _ _
    exact hc ⟨hup,hd⟩

lemma bilinear_scale_identity (H : ℕ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (I₁ I₂ : Finset ℕ)
    (α β h c : ℕ → ℂ) (T : ℕ → ℝ × ℝ) (Y : ℕ) (hY : 1 ≤ Y)
    (hprod : ∀ m ∈ I₁, ∀ n ∈ I₂, m*n ≤ 4*H) (hN : N.natAbs ≤ H) :
    (∑ q ∈ Icc 1 ⌊5*(H:ℝ)⌋₊, c q*SYc (H:ℝ) N k lam KcThm26.bump0
      (cellWeight h T) I₁ I₂ α β Y q) =
      ∑ a ∈ KcShiftTII.AY (H:ℝ) N k lam Y, ∑ m ∈ I₁, ∑ n ∈ I₂,
        ((KcThm26.bump0 ((a:ℝ)/(Y:ℝ)):ℝ):ℂ)*cellWeight h T a (m*n)*α m*β n*cofactor N c (m*n) a := by
  unfold SYc
  simp only [Finset.mul_sum,Finset.sum_filter]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun a ha => ?_
  rw [Finset.sum_comm]
  refine sum_congr rfl fun m hm => ?_
  rw [Finset.sum_comm]
  refine sum_congr rfl fun n hn => ?_
  have ha1 := hY.trans (mem_Icc.mp (mem_filter.mp ha).1).1
  rw [cofactor_eq_qsum H N c (m*n) a ha1 (hprod m hm n hn) hN,mul_sum]
  refine sum_congr rfl fun q _ => ?_
  split_ifs <;> ring

end
end KcShift95.Bilinear
