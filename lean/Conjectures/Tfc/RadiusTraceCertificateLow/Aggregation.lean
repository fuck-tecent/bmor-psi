import Mathlib
import Conjectures.Tfc.RadiusTraceCertificateLow.Layer
import Conjectures.Tfc.RadiusIntervalLogTailUpperBound

namespace LowSum
open LowTree LowFixed Set MeasureTheory

def eta : ℚ := 1 / (72*2^28)
def finish : ℚ := 1 - eta

def ordered (a : ℚ) : List Slice → Bool
  | [] => decide (a = finish)
  | s :: xs => decide (s.slab.1 = a ∧ s.slab.1 ≤ s.slab.2) && ordered s.slab.2 xs

def total : List Slice → ℚ
  | [] => 0
  | s :: xs => Q s.u * (s.slab.2^3-s.slab.1^3)/3 + total xs

def left : List Slice → ℕ → ℚ
  | [], _ => finish
  | s :: _, 0 => s.slab.1
  | _ :: xs, i+1 => left xs i

def weight : List Slice → ℕ → ℚ
  | [], _ => 0
  | s :: _, 0 => Q s.u
  | _ :: xs, i+1 => weight xs i

theorem first {a : ℚ} {xs : List Slice} (h : ordered a xs = true) : left xs 0 = a := by
  cases xs with
  | nil => exact (of_decide_eq_true h).symm
  | cons s xs => exact (of_decide_eq_true (Bool.and_eq_true_iff.mp h).1).1

theorem last (xs : List Slice) : left xs xs.length = finish := by
  induction xs with
  | nil => rfl
  | cons s xs ih => simpa only [List.length_cons,left] using ih

theorem cell {a : ℚ} {xs : List Slice} (h : ordered a xs = true) (i : ℕ) (hi : i < xs.length) :
    ∃ s ∈ xs, left xs i = s.slab.1 ∧ left xs (i+1) = s.slab.2 ∧ weight xs i = Q s.u ∧
      s.slab.1 ≤ s.slab.2 := by
  induction xs generalizing a i with
  | nil => simp at hi
  | cons s xs ih =>
    rw [ordered, Bool.and_eq_true_iff,decide_eq_true_eq] at h
    cases i with
    | zero => exact ⟨s, List.mem_cons_self, rfl, first h.2, rfl, h.1.2⟩
    | succ i =>
      obtain ⟨r,hr,ha,hb,hc,hd⟩ := ih h.2 i (Nat.lt_of_succ_lt_succ hi)
      exact ⟨r,List.mem_cons_of_mem _ hr,ha,hb,hc,hd⟩

theorem tally {a : ℚ} {xs : List Slice} (h : ordered a xs = true) :
    ∑ i ∈ Finset.range xs.length,
      (weight xs i:ℝ) * (((left xs (i+1):ℝ))^3-(left xs i:ℝ)^3)/3 = (total xs:ℝ) := by
  induction xs generalizing a with
  | nil => simp [total]
  | cons s xs ih =>
    rw [ordered,Bool.and_eq_true_iff] at h
    rw [List.length_cons,Finset.sum_range_succ',total]
    simp only [left,weight,first h.2,ih h.2]
    push_cast
    ring

private theorem cutoff :
    (eta:ℝ)*(50000+5*(Real.log (2/(eta:ℝ))^2+2*Real.log (2/(eta:ℝ))+2)) ≤
      ((3045/1073741824:ℚ):ℝ) := by
  have h : Real.log (2/(eta:ℝ)) ≤ 30 := by
    calc
      _ ≤ Real.log ((2:ℝ)^40) := Real.log_le_log (by norm_num [eta]) (by norm_num [eta])
      _ ≤ 30 := by rw [Real.log_pow]; norm_num; linarith [Real.log_two_lt_d9]
  have h0 : 0 ≤ Real.log (2/(eta:ℝ)) := Real.log_nonneg (by norm_num [eta])
  have h1 := pow_le_pow_left₀ h0 h 2
  generalize Real.log (2/(eta:ℝ)) = w at h h1 ⊢
  norm_num [eta]
  linarith

theorem aggregate (xs : List Slice) (f : ℝ → ℝ) (ho : ordered 0 xs = true)
    (ht : total xs + (3045/1073741824:ℚ) ≤ 887299559/1000000000)
    (hi : IntegrableOn f (Ioo (0:ℝ) 1))
    (hb : ∀ s ∈ xs, ∀ t ∈ Ioo (s.slab.1:ℝ) (s.slab.2:ℝ), f t ≤ (Q s.u:ℝ)*t^2)
    (hz : ∀ t ∈ Ioo (1-(eta:ℝ)) 1, f t ≤ 50000 + 5*Real.log (2/(1-t))^2) :
    (∫ t in Ioo (0:ℝ) 1, f t) ≤ 887299559/1000000000 := by
  have hstep := Conjectures.Tfc.RadiusIntervalLogTailUpperBound xs.length
    (fun i => (left xs i : ℝ)) (fun i => (weight xs i : ℝ)) (eta:ℝ) 50000 5 f
    (by norm_num [eta]) (by norm_num [eta])
    (by rw [first ho]; norm_num) (by rw [last,finish]; push_cast; rfl)
    (fun i h => by
      obtain ⟨s,_,ha,hb',_,hle⟩ := cell ho i h
      rw [ha,hb']; exact_mod_cast hle)
    (by norm_num) (by norm_num) hi
    (fun i h => by
      obtain ⟨s,hs,ha,hb',hu,_⟩ := cell ho i h
      rw [ha,hb',hu]
      exact hb s hs) hz
  rw [tally ho] at hstep
  refine hstep.trans ((add_le_add_right cutoff _).trans ?_)
  have ht' : ((total xs + (3045/1073741824:ℚ):ℚ):ℝ) ≤ ((887299559/1000000000:ℚ):ℝ) :=
    Rat.cast_le.mpr ht
  push_cast at ht' ⊢
  exact ht'

end LowSum
