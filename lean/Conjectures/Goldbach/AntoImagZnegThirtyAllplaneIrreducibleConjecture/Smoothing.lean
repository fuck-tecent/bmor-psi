import Mathlib
import Conjectures.Goldbach.AntoImagZnegThirtyAllplaneIrreducibleConjecture.Core
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.N23Count
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.MAYRayPrimeTheorem
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.MAYRayGeneratorUniform

-- Adapted from littlett0704, AgfImagZnegTwentyoneIrreducibleAllplaneConjecture, 03cd43662, and andrewli06, ed5f9ad1f (Apache-2.0).

section
-- Adapted for the field of discriminant -120 from andrewli06, ed5f9ad1f, Smoothing.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred30

namespace Residues

variable {I : Idl} {f g : R → ℝ} {n : ℕ} {ε : ℝ}

theorem fibres (_hi : I ≠ 0) [Fintype (O ⧸ I)] (hf : Based I f) (c : ℤ) (n : ℕ) :
    (∑ x ∈ box c n, f x) = ∑ r : O ⧸ I, ((fibre I r c n).card:ℝ) * f (rep I r) := by
  unfold fibre
  simp_rw [card_filter,Nat.cast_sum,Finset.sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro a ha
  simp only [Nat.cast_ite,Nat.cast_zero,Nat.cast_one,ite_mul,one_mul,zero_mul,
    sum_ite_eq,mem_univ,ite_true]
  exact hf (red_rep I (red I a)).symm

def step (n : ℕ) (f : R → ℝ) (b : R) : ℝ := (∑ x ∈ box 0 n, f (x+b)) / (n:ℝ)^2

theorem mean_error (hi : I ≠ 0) (hf : Based I f) (hn : 0 < n)
    (he : ε ≤ 1) (h : 252 * Real.sqrt (I.absNorm:ℝ) ≤ ε * n) (a : R) :
    |step n f a - mean I f| ≤ ε * mean I (fun x => |f x|) := by
  have := red_finite hi
  let := Fintype.ofFinite (O ⧸ I)
  have hn' : (0:ℝ) < (n:ℝ)^2 := by positivity
  have hm := mass_pos hi
  rw [← mean_shift hi hf a, ← mean_shift hi hf.abs a, step, fibres hi (hf.shift a),
    mean_eq hi,mean_eq hi,Finset.sum_div, Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,
    ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r _ => ?_)
  have hc := area_error hi r 0 he h
  have bd : |((fibre I r 0 n).card : ℝ) / (n:ℝ)^2 - invN I| ≤ ε * invN I := by
    change |_ - (I.absNorm:ℝ)⁻¹| ≤ ε * (I.absNorm:ℝ)⁻¹
    change (0:ℝ) < I.absNorm at hm
    rw [← one_div,div_sub_div _ _ hn'.ne' hm.ne',abs_div,abs_of_pos (mul_pos hn' hm),
      div_le_iff₀ (mul_pos hn' hm)]
    convert hc using 1
    · ring_nf
    · field_simp
  convert mul_le_mul_of_nonneg_right bd (abs_nonneg (f (rep I r+a))) using 1
  · rw [← abs_mul]
    congr 1
    ring
  · ring

theorem Based.step (hf : Based I f) (n : ℕ) : Based I (step n f) := by
  intro a b h
  unfold Irred30.Residues.step
  congr 1
  exact sum_congr rfl fun x _ => hf (by rw [map_add,map_add,h])

theorem step_mean (hi : I ≠ 0) (hf : Based I f) (hn : 0 < n) :
    mean I (step n f) = mean I f := by
  have hs (x : R) : mean I (fun y => f (x+y)) = mean I f := by
    simpa only [add_comm x] using mean_shift hi hf x
  change mean I (fun y => (∑ x ∈ box 0 n, f (x+y)) / (n:ℝ)^2) = _
  rw [(mean I).divide,(mean I).sum]
  simp only [hs,sum_const,size_box,nsmul_eq_mul,Nat.cast_pow]
  field_simp

def smooth (n : ℕ) : ℕ → (R → ℝ) → R → ℝ
  | 0, f => f
  | k+1, f => step n (smooth n k f)

theorem Based.smooth (hf : Based I f) (n k : ℕ) : Based I (smooth n k f) := by
  induction k with
  | zero => exact hf
  | succ k ih => exact ih.step n

theorem smooth_mean (hi : I ≠ 0) (hf : Based I f) (hn : 0 < n) (k : ℕ) :
    mean I (smooth n k f) = mean I f := by
  induction k with
  | zero => rfl
  | succ k ih => exact (step_mean hi (hf.smooth n k) hn).trans ih

theorem smooth_small (hi : I ≠ 0) (hf : Based I f) (hn : 0 < n)
    (he₀ : 0 ≤ ε) (he : ε ≤ 1) (h : 252 * Real.sqrt (I.absNorm:ℝ) ≤ ε * n)
    (hz : mean I f = 0) (k : ℕ) (a : R) :
    |smooth n (k+1) f a| ≤ ε^(k+1) * mean I (fun x => |f x|) := by
  induction k generalizing a with
  | zero =>
    simpa only [smooth,hz,sub_zero,Nat.zero_add,pow_one] using mean_error hi hf hn he h a
  | succ k ih =>
    have ha := mean_error hi (hf.smooth n (k+1)) hn he h a
    rw [smooth_mean hi hf hn,hz,sub_zero] at ha
    refine ha.trans ?_
    have hb := (mean I).mono ih
    rw [mean_const hi] at hb
    refine (mul_le_mul_of_nonneg_left hb he₀).trans_eq ?_
    ring

end Residues
end Irred30
end
end

section
-- Adapted for the field of discriminant -120 from andrewli06, ed5f9ad1f, Averaging.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred30

namespace Residues
variable {I J : Idl} {f g : R → ℝ} {n : ℕ} {ε : ℝ}

theorem mean_change (hi : I ≠ 0) (hj : J ≠ 0) (hf : Based I f) (hg : Based J f) :
    mean I f = mean J f := by
  have := red_finite hj
  let := Fintype.ofFinite (O ⧸ J)
  calc
    _ = mean J (fun y => mean I (fun x => f (x+y))) := by
      simp only [mean_shift hi hf,mean_const hj]
    _ = mean I (fun x => mean J (fun y => f (x+y))) := by
      simp only [mean_eq hj,(mean I).mul,(mean I).sum]
    _ = mean J f := by
      have he (a : R) : mean J (fun y => f (a+y)) = mean J f := by
        simpa only [add_comm a] using mean_shift hj hg a
      simp only [he,mean_const hi]

theorem step_nonneg (hf : ∀ a, 0 ≤ f a) (n : ℕ) (a : R) : 0 ≤ step n f a :=
  div_nonneg (sum_nonneg fun _ _ => hf _) (sq_nonneg _)

theorem step_upper (hn : 0 < n) {c : ℝ} (h : ∀ a, f a ≤ c) (a : R) : step n f a ≤ c := by
  apply (div_le_iff₀ (by positivity : 0 < (n:ℝ)^2)).mpr
  refine (sum_le_sum (fun i _ => h (i+a))).trans_eq ?_
  rw [sum_const, size_box, nsmul_eq_mul, Nat.cast_pow, mul_comm]

theorem smooth_nonneg (hf : ∀ a, 0 ≤ f a) (n k : ℕ) : ∀ a, 0 ≤ smooth n k f a := by
  induction k with
  | zero => exact hf
  | succ k ih => exact step_nonneg ih n

theorem smooth_diag (hi : I ≠ 0) (hf : Based I f) (hp : ∀ a, 0 ≤ f a) (hn : 0 < n)
    (h : 252 * Real.sqrt (I.absNorm:ℝ) ≤ 1 * n) (k : ℕ) (a : R) :
    smooth n (k+1) f a ≤ 2 * mean I f := by
  have hu := (abs_le.mp (mean_error hi (hf.smooth n k) hn le_rfl h a)).2
  simp only [abs_of_nonneg (smooth_nonneg hp n k _),smooth_mean hi hf hn, one_mul] at hu
  rw [smooth]
  linarith

theorem smooth_sum {ι : Type*} (s : Finset ι) (F : ι → R → ℝ) (n k : ℕ) (a : R) :
    smooth n k (fun x => ∑ i ∈ s, F i x) a = ∑ i ∈ s, smooth n k (F i) a := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    simp only [smooth,step,ih]
    rw [sum_comm,Finset.sum_div]

theorem spread_once (hf : ∀ a, 0 ≤ f a) {c : ℤ} {d : ℕ} (hn : 0 < n) :
    (∑ x ∈ box c d, f x) ≤ ∑ a ∈ box (c-n) (d+n), step n f a := by
  have shift (x : R) (hx : x ∈ box 0 n) :
      (∑ a ∈ box c d, f a) ≤ ∑ a ∈ box (c-n) (d+n), f (x+a) := by
    let e : R ↪ R := ⟨fun a => a-x, fun _ _ h => sub_left_inj.mp h⟩
    have hb : (box c d).map e ⊆ box (c-n) (d+n) := by
      intro a ha
      obtain ⟨b,hb,rfl⟩ := mem_map.mp ha
      change b-x ∈ _
      rw [mem_box] at hb hx ⊢
      change _ ≤ b.re-x.re ∧ b.re-x.re < _ ∧ _ ≤ b.im-x.im ∧ b.im-x.im < _
      omega
    have hu := sum_le_sum_of_subset_of_nonneg (f:=fun a => f (x+a)) hb (fun _ _ _ => hf _)
    rw [sum_map] at hu
    have he (a : R) : x + e a = a := by change x+(a-x) = a; abel
    simpa only [he] using hu
  simp only [step]
  rw [← Finset.sum_div,sum_comm,le_div_iff₀ (by positivity : 0 < (n:ℝ)^2)]
  have hb := sum_le_sum shift
  rw [sum_const,size_box,nsmul_eq_mul,Nat.cast_pow,mul_comm] at hb
  exact hb

theorem spread (hf : ∀ a, 0 ≤ f a) (hn : 0 < n) (k : ℕ) (c : ℤ) (d : ℕ) :
    (∑ x ∈ box c d, f x) ≤
      ∑ a ∈ box (c-↑(k*n)) (d+k*n), smooth n k f a := by
  induction k with
  | zero => simp [smooth]
  | succ k ih =>
    refine ih.trans ?_
    rw [Nat.succ_mul,← add_assoc,Nat.cast_add,← sub_sub,smooth]
    exact spread_once (smooth_nonneg hf n k) hn

end Residues
end Irred30
end
end

section
-- Adapted for the field of discriminant -120 from andrewli06, ed5f9ad1f, Frame.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred30

namespace Residues
variable {ι : Type*} {s : Finset ι} {F : ι → R → ℝ} {W : ι → ℝ} {T ε : ℝ}
    {n k : ℕ} {i j : ι}

/-- Only moduli for pairs of rows enter the bound. -/
structure Orthogonal (s : Finset ι) (F : ι → R → ℝ) (W : ι → ℝ) (T : ℝ) : Prop where
  row : ∀ i ∈ s, ∃ I : Idl, I ≠ 0 ∧ Real.sqrt (mass I) ≤ T ∧
    Based I (F i) ∧ mean I (fun a => F i a ^ 2) = W i
  pair : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∃ I : Idl, I ≠ 0 ∧ Real.sqrt (mass I) ≤ T ∧
    Based I (F i) ∧ Based I (F j) ∧ mean I (fun a => F i a * F j a) = 0

namespace Orthogonal

theorem nonneg (h : Orthogonal s F W T) (hi : i ∈ s) : 0 ≤ W i := by
  obtain ⟨I,_,_,_,hw⟩ := h.row i hi
  rw [← hw]
  exact (mean I).nonneg _ fun a => sq_nonneg _

theorem agreed (h : Orthogonal s F W T) (hi : i ∈ s)
    {I : Idl} (hn : I ≠ 0) (hf : Based I (F i)) : mean I (fun a => F i a ^ 2) = W i := by
  obtain ⟨J,hj,_,hg,hw⟩ := h.row i hi
  exact (mean_change hn hj hf.square hg.square).trans hw

theorem smoothed (h : Orthogonal s F W T) (hi : i ∈ s) (hj : j ∈ s)
    (hn : 0 < n) (he : 0 ≤ ε) (hu : ε ≤ 1) (hT : 252*T ≤ ε*n) (k : ℕ) (a : R) :
    smooth n (k+1) (fun x => F i x * F j x) a ≤
      (if i = j then 2 * W i else 0) + ε^(k+1) * (W i + W j) := by
  by_cases e : i = j
  · subst j
    simp only [ite_true,← sq]
    obtain ⟨I,hi',hI,hf,hw⟩ := h.row i hi
    have hb : 252 * Real.sqrt (I.absNorm:ℝ) ≤ 1 * n :=
      (mul_le_mul_of_nonneg_left hI (by norm_num : (0:ℝ) ≤ 252)).trans
        (hT.trans (mul_le_mul_of_nonneg_right hu (by positivity)))
    have hc := smooth_diag hi' hf.square (fun _ => sq_nonneg _) hn hb k a
    rw [hw] at hc
    have := h.nonneg hi
    exact hc.trans (le_add_of_nonneg_right (by positivity))
  rw [ite_eq_right e,zero_add]
  obtain ⟨I,hi',hI,hf,hg,hz⟩ := h.pair i hi j hj e
  have h₁ := smooth_small hi' (hf.mul hg) hn he hu
    ((mul_le_mul_of_nonneg_left hI (by norm_num : (0:ℝ) ≤ 252)).trans hT) hz k a
  refine (le_abs_self _).trans (h₁.trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  rw [← h.agreed hi hi' hf,← h.agreed hj hi' hg,← (mean I).add]
  apply (mean I).mono
  intro x
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (F i x + F j x),sq_nonneg (F i x - F j x)]

theorem point (h : Orthogonal s F W T)
    (hn : 0 < n) (he : 0 ≤ ε) (hu : ε ≤ 1) (hT : 252*T ≤ ε*n)
    (hc : ε^(k+1) * s.card ≤ 1) (a : R) :
    smooth n (k+1) (fun x => (∑ i ∈ s, F i x)^2) a ≤ 4 * ∑ i ∈ s, W i := by
  have heq (x : R) : (∑ i ∈ s, F i x)^2 = ∑ i ∈ s, ∑ j ∈ s, F i x * F j x := by
    rw [sq,Finset.sum_mul]
    simp only [Finset.mul_sum]
  simp only [heq,smooth_sum]
  refine (sum_le_sum fun i hi => sum_le_sum fun j hj => h.smoothed hi hj hn he hu hT k a).trans ?_
  rw [show (∑ i ∈ s, ∑ j ∈ s,
      ((if i = j then 2 * W i else 0) + ε^(k+1) * (W i + W j))) =
      2 * (∑ i ∈ s, W i) + 2 * (ε^(k+1) * s.card) * ∑ i ∈ s, W i from ?_]
  · have hw := sum_nonneg (s:=s) (fun i hi => h.nonneg hi)
    linarith [mul_le_mul_of_nonneg_right hc hw]
  simp only [sum_add_distrib, sum_ite_eq, ← Finset.mul_sum,sum_const,nsmul_eq_mul]
  rw [sum_congr rfl (show ∀ i ∈ s, (if i ∈ s then 2*W i else 0) = 2 * W i
    from fun _ hi => ite_eq_left hi),← Finset.mul_sum]
  ring

theorem large_sieve (h : Orthogonal s F W T)
    (hn : 0 < n) (he : 0 ≤ ε) (hu : ε ≤ 1) (hT : 252*T ≤ ε*n)
    (hc : ε^(k+1) * s.card ≤ 1) (c : ℤ) (d : ℕ) :
    (∑ x ∈ box c d, (∑ i ∈ s, F i x)^2) ≤
      ((d:ℝ) + ((k:ℝ)+1)*n)^2 * (4 * ∑ i ∈ s, W i) := by
  refine (spread (fun _ => sq_nonneg _) hn (k+1) c d).trans ?_
  refine (sum_le_sum (fun a _ => h.point hn he hu hT hc a)).trans_eq ?_
  rw [sum_const,size_box,nsmul_eq_mul]
  push_cast
  ring

end Orthogonal
end Residues
end Irred30
end
end

section
-- Adapted for the field of discriminant -120 from andrewli06, ed5f9ad1f, Packets.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred30

namespace Residues

variable {s t : Finset Idl}

def entry (s : Finset Idl) (x : R) (p : Idl) (a : R) :=
  if p ∈ s then centred p x a else 1

theorem entry_prod (h : s ⊆ t) (x a : R) :
    (∏ p ∈ t, entry s x p a) = kernel s x a := by
  rw [← prod_subset h (f:=fun p => entry s x p a)
    (fun p _ hp => by simp [entry,hp])]
  exact prod_congr rfl fun p hp => by simp [entry,hp]

theorem entry_based (s : Finset Idl) (x : R) (p : Idl) : Based p (entry s x p) := by
  by_cases h : p ∈ s
  · intro a b e
    simpa only [entry,h,ite_true] using centred_based p x e
  intro a b _
  simp [entry,h]

theorem kernel_cross (hs : Primes s) (ht : Primes t) (hne : s ≠ t) (x y : R) :
    mean (md (s ∪ t)) (fun a => kernel s x a * kernel t y a) = 0 := by
  simp only [← entry_prod (subset_union_left (s₁:=s) (s₂:=t)),
    ← entry_prod (subset_union_right (s₁:=s) (s₂:=t)),← prod_mul_distrib]
  rw [prod_means (hs.union ht) _ (fun p _ => (entry_based _ _ p).mul (entry_based _ _ p))]
  by_cases h : s ⊆ t
  · obtain ⟨p,hp,hn⟩ := not_subset.mp (show ¬ t ⊆ s from fun hh => hne (Subset.antisymm h hh))
    apply prod_eq_zero (mem_union_right s hp)
    simpa only [entry,hp,hn,ite_true,ite_false,one_mul] using centred_mean (ht p hp) y
  obtain ⟨p,hp,hn⟩ := not_subset.mp h
  apply prod_eq_zero (mem_union_left t hp)
  simpa only [entry,hp,hn,ite_true,ite_false,mul_one] using centred_mean (hs p hp) x

variable {X Y : Type*} {A : Finset X} {B : Finset Y} {w : X → ℝ} {v : Y → ℝ}
    {x : X → R} {y : Y → R}

def packet (A : Finset X) (w : X → ℝ) (x : X → R) (s : Finset Idl) (a : R) : ℝ :=
  mass (md s) * ∑ i ∈ A, w i * kernel s (x i) a

def energy (A : Finset X) (w : X → ℝ) (x : X → R) (s : Finset Idl) : ℝ :=
  ∑ i ∈ A, w i * packet A w x s (x i)

theorem packet_based (A : Finset X) (w : X → ℝ) (x : X → R) (s : Finset Idl) :
    Based (md s) (packet A w x s) :=
  (Based.sum (s:=A) (fun i _ => (kernel_based s (x i)).scaled (w i))).scaled _

theorem packet_eval (A : Finset X) (w : X → ℝ) (x : X → R)
    (hs : Primes s) (hy : ∀ i ∈ B, Good s (y i)) (v : Y → ℝ) :
    mean (md s) (fun a => packet A w x s a * packet B v y s a) =
      ∑ i ∈ A, w i * packet B v y s (x i) := by
  have he (i : X) : mean (md s) (fun a => kernel s (x i) a * packet B v y s a)
      = invN (md s) * packet B v y s (x i) := by
    have ha (a : R) : kernel s (x i) a * packet B v y s a =
        mass (md s) * (∑ j ∈ B, v j * (kernel s (x i) a * kernel s (y j) a)) := by
      rw [packet,mul_left_comm,Finset.mul_sum _ _ (kernel _ _ _)]
      exact congrArg (_ * ·) (sum_congr rfl fun j _ => mul_left_comm ..)
    simp only [ha,(mean _).mul,(mean _).sum]
    rw [sum_congr rfl (show ∀ j ∈ B, v j * mean (md s)
        (fun a => kernel s (x i) a * kernel s (y j) a) =
        invN (md s) * (v j * kernel s (y j) (x i))
      from fun j hj => by rw [kernel_pair hs (hy j hj),mul_left_comm])]
    rw [← Finset.mul_sum,packet,mul_left_comm]
  have hb (a : R) : packet A w x s a * packet B v y s a =
      mass (md s) * ∑ i ∈ A, w i * (kernel s (x i) a * packet B v y s a) := by
    rw [packet,mul_assoc,Finset.sum_mul]
    simp only [mul_assoc]
  simp only [hb, (mean _).mul,(mean _).sum,he]
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_left_comm _ (w i), invN, mul_inv_cancel_left₀ (mass_pos hs.nz).ne']

theorem packet_square (A : Finset X) (w : X → ℝ)
    (hs : Primes s) (hx : ∀ i ∈ A, Good s (x i)) :
    mean (md s) (fun a => packet A w x s a ^ 2) = energy A w x s := by
  simp only [sq,energy,packet_eval A w x hs hx]

theorem packet_cross (A : Finset X) (w : X → ℝ) (x : X → R)
    (hs : Primes s) (ht : Primes t) (hne : s ≠ t) :
    mean (md (s ∪ t)) (fun a => packet A w x s a * packet A w x t a) = 0 := by
  have he (a : R) : packet A w x s a * packet A w x t a =
      (mass (md s) * mass (md t)) *
       ∑ i ∈ A, w i * (∑ j ∈ A, w j * (kernel s (x i) a * kernel t (x j) a)) := by
    rw [packet,packet,mul_mul_mul_comm,Finset.sum_mul]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [mul_assoc,Finset.mul_sum _ _ (kernel s _ _)]
    exact congrArg (_ * ·) (sum_congr rfl fun j _ => mul_left_comm ..)
  simp only [he,(mean _).mul,(mean _).sum,kernel_cross hs ht hne,mul_zero,sum_const_zero]

end Residues
end Irred30
end
end

section
-- Adapted for the field of discriminant -120 from andrewli06, ed5f9ad1f, Bessel.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred30

namespace Residues
variable {X Y : Type*} {A : Finset X} {w : X → ℝ} {x : X → R} {U : Finset (Finset Idl)}
    {T H ε Z : ℝ} {n k d : ℕ} {c : ℤ}

structure Block (U : Finset (Finset Idl)) (T : ℝ) : Prop where
  primes : ∀ s ∈ U, Primes s
  high : ∀ s ∈ U, mass (md s) ≤ T

def Fits (U : Finset (Finset Idl)) (A : Finset X) (x : X → R) :=
  ∀ s ∈ U, ∀ i ∈ A, Good s (x i)

def Bound (A : Finset X) (w : X → ℝ) (x : X → R) (c : ℤ) (d : ℕ) (Z : ℝ) :=
  ∀ f : R → ℝ, (∑ i ∈ A, w i * f (x i))^2 ≤ Z * ∑ a ∈ box c d, (f a)^2

theorem bound_of_fibres (hw : ∀ i ∈ A, 0 ≤ w i) (hx : ∀ i ∈ A, x i ∈ box c d)
    (hb : ∀ a ∈ box c d, (∑ i ∈ A with x i = a, w i) ≤ Z) :
    Bound A w x c d ((∑ i ∈ A, w i)*Z) := by
  intro f
  have he := sum_sq_le_sum_mul_sum_of_sq_le_mul A (r:=fun i => w i * f (x i))
    hw (g:=fun i => w i * f (x i)^2) (fun i h => mul_nonneg (hw i h) (sq_nonneg _))
    (fun i _ => by apply le_of_eq;ring)
  refine he.trans ?_
  rw [mul_assoc,Finset.mul_sum _ _ Z]
  apply mul_le_mul_of_nonneg_left _ (sum_nonneg hw)
  calc
    _ = ∑ a ∈ box c d, (∑ i ∈ A with x i = a, w i) * f a^2 := by
       simp only [sum_filter,Finset.sum_mul,ite_mul,zero_mul]
       rw [sum_comm]
       exact sum_congr rfl fun i hi => by simp [hx i hi]
    _ ≤ _ := sum_le_sum fun a ha => mul_le_mul_of_nonneg_right (hb a ha) (sq_nonneg _)

theorem md_union (s t : Finset Idl) : md (s ∪ t) ∣ md s * md t :=
  ⟨md (s ∩ t), (prod_union_inter (f:=id) (s₁:=s) (s₂:=t)).symm⟩

theorem mass_ge_one {I : Idl} (hi : I ≠ 0) : 1 ≤ mass I := by
  unfold mass
  exact_mod_cast norm_pos hi

theorem Block.orthogonal (hu : Block U T) (hx : Fits U A x) (w : X → ℝ) :
    Orthogonal U (packet A w x) (energy A w x) T := by
  constructor
  · intro s hs
    have hp := hu.primes s hs
    refine ⟨_,hp.nz,?_,packet_based A w x s,packet_square _ _ hp (hx s hs)⟩
    have ha := mass_ge_one hp.nz
    refine le_trans (b:=mass (md s)) ?_ (hu.high s hs)
    exact Real.sqrt_le_iff.mpr ⟨(mass_pos hp.nz).le, by nlinarith⟩
  · intro s hs t ht h
    have hp := hu.primes s hs
    have hq := hu.primes t ht
    refine ⟨_,(hp.union hq).nz,?_,(packet_based A w x s).lift (md_mono subset_union_left),
      (packet_based A w x t).lift (md_mono subset_union_right),packet_cross _ _ _ hp hq h⟩
    have h₁ := mass_pos hp.nz
    have h₂ := mass_pos hq.nz
    have hT := h₁.trans_le (hu.high s hs)
    apply Real.sqrt_le_iff.mpr
    refine ⟨hT.le,(mass_le (md_union s t) (mul_ne_zero hp.nz hq.nz)).trans ?_⟩
    rw [mass_mul,sq]
    exact mul_le_mul (hu.high s hs) (hu.high t ht) h₂.le hT.le

theorem bessel (hu : Block U T) (hx : Fits U A x)
    (hb : Bound A w x c d Z) (hz : 0 ≤ Z)
    (hn : 0 < n) (he : 0 ≤ ε) (he' : ε ≤ 1) (hT : 252 * T ≤ ε * n)
    (hc : ε^(k+1) * U.card ≤ 1) :
    (∑ s ∈ U, energy A w x s) ≤ 4 * Z * ((d:ℝ) + ((k:ℝ)+1)*n)^2 := by
  have h := hu.orthogonal hx w
  have ha := hb fun a => ∑ s ∈ U, packet A w x s a
  simp only [Finset.mul_sum] at ha
  rw [sum_comm (s:=A) (t:=U)] at ha
  by_cases hpos : 0 < ∑ s ∈ U, energy A w x s
  · apply le_of_mul_le_mul_right _ hpos
    rw [← sq]
    have hb₁ : (∑ s ∈ U, energy A w x s)^2 ≤ Z * ∑ a ∈ box c d, (∑ s ∈ U, packet A w x s a)^2 := by
      simpa only [energy,Finset.mul_sum] using ha
    refine (hb₁.trans (mul_le_mul_of_nonneg_left (h.large_sieve hn he he' hT hc c d) hz)).trans_eq ?_
    ring
  · exact (le_of_not_gt hpos).trans (by positivity)

end Residues
end Irred30
end
end

section
-- Adapted for the field of discriminant -120 from andrewli06, ed5f9ad1f, Bilinear.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred30

namespace Residues

variable {I : Idl} {s : Finset Idl} {X Y : Type*}
    {A : Finset X} {B : Finset Y} {w : X → ℝ} {v : Y → ℝ}
    {x : X → R} {y z : Y → R}

theorem mean_cauchy (hi : I ≠ 0) (f g : R → ℝ) :
    (mean I (fun a => f a * g a))^2 ≤
      mean I (fun a => f a ^ 2) * mean I (fun a => g a ^ 2) := by
  have := red_finite hi
  let := Fintype.ofFinite (O ⧸ I)
  rw [mean_eq hi,mean_eq hi,mean_eq hi,mul_pow,mul_mul_mul_comm (invN I) _ (invN I),← sq]
  exact mul_le_mul_of_nonneg_left (sum_mul_sq_le_sq_mul_sq _
    (fun r => f (rep I r)) (fun r => g (rep I r))) (sq_nonneg _)

theorem energy_nonneg (hs : Primes s) (hx : ∀ i ∈ A, Good s (x i)) (w : X → ℝ) :
    0 ≤ energy A w x s := by
  rw [← packet_square A w hs hx]
  exact (mean _).nonneg _ fun _ => sq_nonneg _

theorem energy_congr (hy : ∀ j ∈ B, Good s (y j)) (hz : ∀ j ∈ B, Good s (z j))
    (he : ∀ p ∈ s, ∀ i ∈ B, ∀ j ∈ B,
      red p (y i) = red p (y j) ↔ red p (z i) = red p (z j)) (v : Y → ℝ) :
    energy B v y s = energy B v z s := by
  apply sum_congr rfl
  intro i hi
  apply congrArg (v i * ·)
  unfold packet
  apply congrArg (mass (md s) * ·)
  apply sum_congr rfl
  intro j hj
  apply congrArg (v j * ·)
  apply prod_congr rfl
  intro p hp
  rw [centred_at (hy i hi p hp),centred_at (hz i hi p hp),he p hp i hi j hj]

def corr (A : Finset X) (B : Finset Y) (w : X → ℝ) (v : Y → ℝ)
    (x : X → R) (z : Y → R) (s : Finset Idl) :=
  ∑ i ∈ A, w i * ∑ j ∈ B, v j * kernel s (z j) (x i)

theorem corr_sq (hs : Primes s) (hx : ∀ i ∈ A, Good s (x i))
    (hz : ∀ j ∈ B, Good s (z j)) (w : X → ℝ) (v : Y → ℝ) :
    (mass (md s) * corr A B w v x z s)^2 ≤ energy A w x s * energy B v z s := by
  have h := mean_cauchy hs.nz (packet A w x s) (packet B v z s)
  rw [packet_eval A w x hs hz,packet_square A w hs hx,packet_square B v hs hz] at h
  have eq : mass (md s) * corr A B w v x z s = ∑ i ∈ A, w i * packet B v z s (x i) := by
    rw [corr,Finset.mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm ..
  rwa [eq]

variable {S : Finset Idl} {U : Finset (Finset Idl)} {T D ε Z W : ℝ}
    {n k d₁ d₂ : ℕ} {c₁ c₂ : ℤ}

theorem corr_bound (hu : Block U T) (hl : ∀ s ∈ U, D ≤ mass (md s)) (hD : 0 ≤ D)
    (hx : Fits U A x) (hy : Fits U B y) (hz : Fits U B z)
    (heq : ∀ s ∈ U, ∀ p ∈ s, ∀ i ∈ B, ∀ j ∈ B,
      red p (y i) = red p (y j) ↔ red p (z i) = red p (z j))
    (h₁ : Bound A w x c₁ d₁ Z) (h₂ : Bound B v y c₂ d₂ W)
    (hZ : 0 ≤ Z) (hW : 0 ≤ W)
    (hn : 0 < n) (he : 0 ≤ ε) (he' : ε ≤ 1) (hT : 252 * T ≤ ε * n)
    (hc : ε^(k+1) * U.card ≤ 1) :
    (D * ∑ s ∈ U, |corr A B w v x z s|)^2 ≤
      (4 * Z * ((d₁:ℝ) + ((k:ℝ)+1)*n)^2) * (4 * W * ((d₂:ℝ) + ((k:ℝ)+1)*n)^2) := by
  have hp (s) (h : s ∈ U) : 0 ≤ energy A w x s := energy_nonneg (hu.primes s h) (hx s h) w
  have hq (s) (h : s ∈ U) : 0 ≤ energy B v y s := energy_nonneg (hu.primes s h) (hy s h) v
  rw [Finset.mul_sum]
  refine (sum_sq_le_sum_mul_sum_of_sq_le_mul U hp hq ?_).trans
    (mul_le_mul (bessel hu hx h₁ hZ hn he he' hT hc) (bessel hu hy h₂ hW hn he he' hT hc)
      (sum_nonneg hq) (by positivity))
  intro s hs
  rw [energy_congr (hy s hs) (hz s hs) (heq s hs)]
  refine le_trans ?_ (corr_sq (hu.primes s hs) (hx s hs) (hz s hs) w v)
  rw [mul_pow,mul_pow,sq_abs]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hD (hl s hs) _) (sq_nonneg _)

end Residues
end Irred30
end
end

section
-- Adapted for the field of discriminant -120 from andrewli06, ed5f9ad1f, Scale.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred30

namespace Residues

variable {u a b T : ℝ}

theorem scale_expansion (hu : 4 ≤ u) (hT : u^40 ≤ T)
    (ha : u^40 ≤ a) (hb : u^40 ≤ b) (hp : T*u^40 ≤ a*b) :
    (u*a + u^4*T) * (u*b + u^4*T) * u^29 ≤ T*(a*b) := by
  have hu₁ : 1 ≤ u := by linarith
  have hu₀ : 0 < u := by linarith
  have ha₀ := (show 0 < u^40 by positivity).trans_le ha
  have hb₀ := (show 0 < u^40 by positivity).trans_le hb
  have hT₀ := (show 0 < u^40 by positivity).trans_le hT
  have pow (m : ℕ) (hm : m ≤ 39) : 4 * u^m ≤ u^40 := by
    calc
      _ ≤ u * u^39 := mul_le_mul hu (pow_le_pow_right₀ hu₁ hm) (by positivity) (by positivity)
      _ = _ := (pow_succ' u 39).symm
  have h₁ := mul_le_mul_of_nonneg_right ((pow 31 (by decide)).trans hT) (mul_pos ha₀ hb₀).le
  have h₂ := mul_le_mul_of_nonneg_left ((pow 34 (by decide)).trans ha) (mul_pos hT₀ hb₀).le
  have h₃ := mul_le_mul_of_nonneg_left ((pow 34 (by decide)).trans hb) (mul_pos hT₀ ha₀).le
  have h₄ := mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left (pow 37 (by decide)) hT₀.le).trans hp) hT₀.le
  linarith only [h₁,h₂,h₃,h₄]

theorem scale_right (hu : 4 ≤ u) (hT : u^40 ≤ T) (ha : u^40 ≤ a)
    (hb : u^40 ≤ b) (hp : T*u^40 ≤ a*b) :
    (4 * (u*a^2) * (u*a + u^4*T)^2) * (4 * (u*b^2) * (u*b + u^4*T)^2) ≤
      (T / u * (a^2*b^2 / u^20))^2 := by
  have hu₁ : 1 ≤ u := by linarith
  have hu₀ : 0 < u := by linarith
  have ha₀ := (show 0 < u^40 by positivity).trans_le ha
  have hb₀ := (show 0 < u^40 by positivity).trans_le hb
  have hT₀ := (show 0 < u^40 by positivity).trans_le hT
  let c := (u*a + u^4*T) * (u*b + u^4*T)
  have hc : 0 ≤ c := by unfold c; positivity
  have h : 4 * u * (a*b) * c ≤ T/u * (a^2*b^2/u^20) := by
    rw [div_mul_div_comm,le_div_iff₀ (by positivity)]
    calc
      _ = (a*b) * (c * (4 * u^22)) := by ring
      _ ≤ (a*b) * (c * u^29) := by
        have he : 4 * u^22 ≤ u^29 := by
          calc
            _ ≤ u * u^28 := mul_le_mul hu (pow_le_pow_right₀ hu₁ (by decide))
              (by positivity) hu₀.le
            _ = _ := (pow_succ' u 28).symm
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he hc) (by positivity)
      _ ≤ (a*b) * (T*(a*b)) := mul_le_mul_of_nonneg_left (scale_expansion hu hT ha hb hp) (by positivity)
      _ = _ := by ring
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) h 2)
  unfold c
  exact le_of_eq (by ring)

theorem choose_side (hu : 40000 ≤ u) (hT : 1 ≤ T) :
    ∃ n : ℕ, 0 < n ∧ 252*T ≤ u⁻¹ * n ∧ (30000+1:ℝ)*n ≤ u^4*T := by
  have hu' : 1 ≤ u := by linarith
  have h₀ : 0 < u := by linarith
  have h₁ : 0 < T := by linarith
  refine ⟨⌈u^2*T⌉₊,Nat.ceil_pos.mpr (by positivity),?_,?_⟩
  · rw [le_inv_mul_iff₀ h₀]
    refine le_trans ?_ (Nat.le_ceil _)
    rw [← mul_assoc,sq]
    gcongr
    linarith
  · have hn : (⌈u^2*T⌉₊:ℝ) ≤ u^3*T := by
      refine (Nat.ceil_lt_add_one (by positivity : 0 ≤ u^2*T)).le.trans ?_
      have hm := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n:=2) hu') hT
      linarith only [hm,mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ u by linarith)
        (show 0 ≤ u^2*T by positivity)]
    refine (mul_le_mul (show (30000+1:ℝ) ≤ u by linarith) hn (by positivity) h₀.le).trans_eq ?_
    ring

end Residues
end Irred30
end
end

section
-- Adapted for the field of discriminant -120 from andrewli06, ed5f9ad1f, Block.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred30

namespace Residues
variable {a b T u : ℝ} {X Y : Type*} {U : Finset (Finset Idl)}
    {A : Finset X} {B : Finset Y} {w : X → ℝ} {v : Y → ℝ}
    {x : X → R} {y z : Y → R}

/-- Quantities that can be absorbed by a small power of the conductor. -/
structure Wide (a b T u : ℝ) : Prop where
  base : 40000 ≤ u
  scale : u^40 ≤ T
  first : u^40 ≤ a
  last : u^40 ≤ b
  level : T*u^40 ≤ a*b
  small : T ≤ u^10000

structure Short (A : Finset X) (w : X → ℝ) (x : X → R) (a u : ℝ) : Prop where
  bound : ∃ (c : ℤ) (d : ℕ), (d:ℝ) ≤ u*a ∧ Bound A w x c d (u*a^2)

theorem corr_scaled (hw : Wide a b T u)
    (hu : Block U T) (hl : ∀ s ∈ U, T/u ≤ mass (md s))
    (hc : (U.card:ℝ) ≤ T^3)
    (hx : Fits U A x) (hy : Fits U B y) (hz : Fits U B z)
    (heq : ∀ s ∈ U, ∀ p ∈ s, ∀ i ∈ B, ∀ j ∈ B,
      red p (y i) = red p (y j) ↔ red p (z i) = red p (z j))
    (h₁ : Short A w x a u) (h₂ : Short B v y b u) :
    (∑ s ∈ U, |corr A B w v x z s|) ≤ a^2*b^2 / u^20 := by
  have hbase := hw.base
  have hu' : 1 ≤ u := by linarith
  have hu₀ : 0 < u := by linarith
  have hT : 1 ≤ T := (one_le_pow₀ hu').trans hw.scale
  have hT' : 0 < T := zero_lt_one.trans_le hT
  have ha := (show 0 < u^40 by positivity).trans_le hw.first
  have hb := (show 0 < u^40 by positivity).trans_le hw.last
  obtain ⟨n,hn,hv,ht⟩ := choose_side hbase hT
  obtain ⟨c,d,hd,hc'⟩ := h₁.bound
  obtain ⟨c',d',hd',hc''⟩ := h₂.bound
  have hp : u⁻¹^(30000+1) * U.card ≤ 1 := by
    rw [inv_pow,inv_mul_le_iff₀ (by positivity),mul_one]
    refine hc.trans ((pow_le_pow_left₀ hT'.le hw.small 3).trans ?_)
    rw [← pow_mul]
    exact pow_le_pow_right₀ hu' (by decide)
  have hs := corr_bound hu hl (by positivity) hx hy hz heq hc' hc'' (by positivity) (by positivity)
    hn (by positivity) (inv_le_one_of_one_le₀ hu') hv hp
  apply le_of_mul_le_mul_left _ (show 0 < T/u by positivity)
  apply le_of_sq_le_sq _ (by positivity)
  refine hs.trans (le_trans ?_ (scale_right (by linarith : 4 ≤ u)
    hw.scale hw.first hw.last hw.level))
  have h₃ : ((30000:ℕ):ℝ) + 1 = 30000+1 := by norm_num
  rw [h₃]
  gcongr

theorem Short.of_pointwise {C h : ℝ}
    (hC : 1 ≤ C) (ha : 1 ≤ a) (hh : 1 ≤ h)
    (hu : 8 * C^2 * h^2 ≤ u)
    (hd : (A.card:ℝ) ≤ C * a^2) (hw : ∀ i ∈ A, 0 ≤ w i ∧ w i ≤ h)
    (hx : ∀ i ∈ A, |((x i).re:ℝ)| ≤ C*a ∧ |((x i).im:ℝ)| ≤ C*a)
    (hinj : Set.InjOn x A) : Short A w x a u := by
  have ha₀ : 0 < a := by linarith
  have hC₀ : 0 < C := by linarith
  have hh₀ : 0 < h := by linarith
  have hb := one_le_mul_of_one_le_of_one_le hC ha
  let m := ⌈C*a⌉₊
  have hm : (m:ℝ) ≤ C*a+1 := (Nat.ceil_lt_add_one (by positivity)).le
  have h1 : C*a ≤ m := Nat.le_ceil _
  have h2 : 5*C ≤ u := by
    have h3 := mul_le_mul_of_nonneg_left (one_le_pow₀ (n:=2) hh) (by positivity : 0 ≤ 8*C^2)
    nlinarith
  refine ⟨⟨-(m:ℤ),2*m+1,?_,?_⟩⟩
  · push_cast
    linarith [mul_le_mul_of_nonneg_right h2 ha₀.le]
  have hx' (i) (hi : i ∈ A) : x i ∈ box (-(m:ℤ)) (2*m+1) := by
    have hr : |(x i).re| ≤ (m:ℤ) := by exact_mod_cast (hx i hi).1.trans h1
    have hj : |(x i).im| ≤ (m:ℤ) := by exact_mod_cast (hx i hi).2.trans h1
    rw [mem_box]
    rw [abs_le] at hr hj
    omega
  have hb' (r : R) : (∑ i ∈ A with x i = r, w i) ≤ h := by
    have hc : (A.filter (fun i => x i = r)).card ≤ 1 := by
      apply card_le_one.mpr
      intro i hi j hj
      exact hinj (mem_filter.mp hi).1 (mem_filter.mp hj).1
        ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
    refine (sum_le_sum (fun i hi => (hw i (mem_filter.mp hi).1).2)).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_of_le_one_left hh₀.le (by exact_mod_cast hc)
  intro f
  refine (bound_of_fibres (fun i hi => (hw i hi).1) hx' (fun r _ => hb' r) f).trans ?_
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun _ _ => sq_nonneg _)
  have hs : (∑ i ∈ A, w i) ≤ C*a^2*h := by
    have hv := sum_le_sum (s:=A) (fun i hi => (hw i hi).2)
    rw [sum_const,nsmul_eq_mul] at hv
    exact hv.trans (mul_le_mul_of_nonneg_right hd hh₀.le)
  refine (mul_le_mul_of_nonneg_right hs hh₀.le).trans ?_
  rw [show C*a^2*h*h = C*h^2*a^2 by ring]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right (show C ≤ 8*C^2 by nlinarith) (sq_nonneg h)).trans hu)
    (sq_nonneg _)

end Residues
end Irred30
end
end

section
-- Adapted for the field of discriminant -120 from andrewli06, ed5f9ad1f, Conductor.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred30

open Real

theorem ball_count : ∃ C : ℝ, 1 ≤ C ∧ ∀ x : ℝ, 0 ≤ x → ((ball x).card:ℝ) ≤ C*x := by
  obtain ⟨C,hC,h⟩ := CMGold.NP.card_idealBall_le K
  refine ⟨C,hC,fun x hx => (h ⌊x⌋₊).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (Nat.floor_le hx) (zero_le_one.trans hC)

namespace Residues

variable {s t : Finset Idl} {p : Idl} {U : Finset (Finset Idl)}
    {C T L a b l : ℝ}

theorem Primes.mem (hs : Primes s) (hp : Prime p) : p ∣ md s ↔ p ∈ s := by
  refine ⟨?_,fun h => dvd_prod_of_mem id h⟩
  intro h
  obtain ⟨q,hq,hd⟩ := hp.exists_mem_finset_dvd (f:=id) h
  have e : p = q := associated_iff_eq.mp (hp.irreducible.associated_of_dvd (hs q hq).irreducible hd)
  exact e.symm ▸ hq

theorem md_inj (hs : Primes s) (ht : Primes t) (h : md s = md t) : s = t := by
  ext p
  by_cases hp : Prime p
  · rw [← hs.mem hp,← ht.mem hp,h]
  · exact iff_of_false (fun he => hp (hs _ he)) (fun he => hp (ht _ he))

theorem md_log (hs : Primes s) : ell (md s) = ∑ p ∈ s, ell p := by
  rw [md,ell,mass_prod,log_prod (fun p hp => (mass_pos (hs p hp).ne_zero).ne')]
  rfl

theorem Block.card (h : Block U T) (ht : 1 ≤ T) (hc : C ≤ T)
    (hb : ∀ x : ℝ, 0 ≤ x → ((ball x).card:ℝ) ≤ C*x) :
    (U.card:ℝ) ≤ T^3 := by
  have ht₀ := zero_le_one.trans ht
  have hh : (U.card:ℝ) ≤ (ball T).card := by
    apply Nat.cast_le.mpr
    exact card_le_card_of_injOn md (fun s hs => (mem_ball ht₀).mpr
      ⟨(h.primes s hs).nz,h.high s hs⟩)
      (fun s hs t ht => md_inj (h.primes s hs) (h.primes t ht))
  refine (hh.trans (hb T ht₀)).trans ?_
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_right (hc.trans (by nlinarith)) ht₀

theorem log_wide (h₁ : L/3 ≤ a) (h₂ : L/3 ≤ b) (h₃ : 395/100*L ≤ a+b)
    (h₄ : l ≤ 3932/1000*L) (h₅ : 40000 ≤ exp (l/10000)) :
    Wide (exp a) (exp b) (exp l) (exp (l/10000)) := by
  have hl : 0 ≤ l/10000 := one_le_exp_iff.mp (by linarith)
  constructor
  · exact h₅
  · rw [← exp_nat_mul,exp_le_exp]; push_cast; linarith
  · rw [← exp_nat_mul,exp_le_exp]; push_cast; linarith
  · rw [← exp_nat_mul,exp_le_exp]; push_cast; linarith
  · rw [← exp_nat_mul,← exp_add,← exp_add,exp_le_exp]; push_cast; linarith
  · rw [← exp_nat_mul,exp_le_exp]; push_cast; linarith

def toll (s : Finset Idl) : ℝ := 256^s.card

theorem toll_nonneg (s : Finset Idl) : 0 ≤ toll s := by unfold toll; positivity

theorem toll_le (hs : Primes s) (hh : ∀ p ∈ s, 100000 ≤ ell p) :
    toll s ≤ exp (ell (md s) / 10000) := by
  have he : (256:ℝ) ≤ exp 10 := by
    have h₁ : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp 1]
    have h₂ := pow_le_pow_left₀ (by norm_num) h₁ 10
    rw [← exp_nat_mul] at h₂
    norm_num at h₂
    linarith
  refine (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 256) he s.card).trans ?_
  rw [← exp_nat_mul, exp_le_exp,md_log hs]
  have ht := sum_le_sum (s:=s) hh
  rw [sum_const,nsmul_eq_mul] at ht
  linarith

theorem toll_union : toll (s ∪ t) ≤ toll s * toll t := by
  unfold toll
  rw [← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (card_union_le ..)

end Residues
end Irred30
end
end

section
-- Adapted for the field of discriminant -120 from andrewli06, ed5f9ad1f, High.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred30

open Real

namespace Residues
variable {X Y : Type*} {U : Finset (Finset Idl)}
    {A : Finset X} {B : Finset Y} {w : X → ℝ} {v : Y → ℝ}
    {x : X → R} {y z : Y → R} {a b L C : ℝ}

def width (L : ℝ) := exp (100 * log L)

def threshold (L : ℝ) := 1000000 * log L

def loss (L : ℝ) (r : ℕ) := exp (-(r:ℝ) * log L)

structure High (U : Finset (Finset Idl)) (L : ℝ) : Prop where
  primes : ∀ s ∈ U, Primes s
  low : ∀ s ∈ U, threshold L ≤ ell (md s)
  high : ∀ s ∈ U, ell (md s) ≤ 393/100*L
  big : ∀ s ∈ U, ∀ p ∈ s, 100000 ≤ ell p

theorem Short.grow {u t : ℝ} (hs : Short A w x a u) (ha : 0 ≤ a) (h : u ≤ t) :
    Short A w x a t := by
  obtain ⟨c,d,hd,hb⟩ := hs.bound
  refine ⟨⟨c,d,hd.trans (mul_le_mul_of_nonneg_right h ha),fun f => (hb f).trans ?_⟩⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (sq_nonneg _))
    (sum_nonneg fun _ _ => sq_nonneg _)

theorem width_large (hL : 1000 ≤ L) : 40000 ≤ width L := by
  have pL : 0 < L := by linarith
  have hw : 2*log L ≤ 100 * log L := by linarith [log_nonneg (by linarith : 1 ≤ L)]
  refine le_trans ?_ (exp_le_exp.mpr hw)
  rw [two_mul,exp_add,exp_log pL]
  nlinarith

theorem loss_pos (L : ℝ) (r : ℕ) : 0 < loss L r := exp_pos _

theorem loss_rule (L : ℝ) (r : ℕ) (hL : 0 < L) :
    loss L (r+1) * L = loss L r := by
  unfold loss
  nth_rw 2 [← exp_log hL]
  rw [← exp_add]
  congr 1
  push_cast
  ring

theorem high_corr (h : High U L) (hL : 1000 ≤ L) (hC : C ≤ width L)
    (hball : ∀ t : ℝ, 0 ≤ t → ((ball t).card:ℝ) ≤ C*t)
    (ha : L/3 ≤ a) (hb : L/3 ≤ b) (hp : 395/100*L ≤ a+b)
    (hx : Fits U A x) (hy : Fits U B y) (hz : Fits U B z)
    (heq : ∀ s ∈ U, ∀ p ∈ s, ∀ i ∈ B, ∀ j ∈ B,
      red p (y i) = red p (y j) ↔ red p (z i) = red p (z j))
    (h₁ : Short A w x (exp a) (width L)) (h₂ : Short B v y (exp b) (width L)) :
    (∑ s ∈ U, toll s * |corr A B w v x z s|) ≤
      (exp a)^2 * (exp b)^2 * loss L 1800 := by
  let ind (s : Finset Idl) := ⌈ell (md s)⌉₊
  let N := ⌈393/100*L⌉₊
  have hN : (N:ℝ) ≤ 393/100*L+1 := (Nat.ceil_lt_add_one (by linarith : 0 ≤ 393/100*L)).le
  let V := Icc ⌈threshold L⌉₊ N
  have hm : ∀ s ∈ U, ind s ∈ V := fun s hs =>
    mem_Icc.mpr ⟨Nat.ceil_mono (h.low s hs),Nat.ceil_mono (h.high s hs)⟩
  rw [← sum_fiberwise_of_maps_to hm]
  have hv (j : ℕ) (hj : j ∈ V) :
      (∑ s ∈ U with ind s = j, toll s * |corr A B w v x z s|) ≤
        (exp a)^2 * (exp b)^2 * loss L 1900 := by
    have hd := mem_Icc.mp hj
    have hj₀ : threshold L ≤ (j:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hd.1)
    have hj₁ : (j:ℝ) ≤ 3932/1000*L := by
      have := (Nat.cast_le (α:=ℝ)).mpr hd.2
      linarith
    let u := exp ((j:ℝ)/10000)
    have hw : width L ≤ u := exp_le_exp.mpr (by unfold threshold at hj₀;linarith)
    have hhu := (width_large hL).trans hw
    have hu : 1 ≤ u := by linarith
    have hw' := log_wide ha hb hp hj₁ hhu
    have ht := (one_le_pow₀ (n:=40) hu).trans hw'.scale
    let S := U.filter (fun s => ind s = j)
    have hsub := filter_subset (fun s => ind s = j) U
    have htop (s) (hs : s ∈ S) : ell (md s) ≤ j :=
      (Nat.le_ceil _).trans_eq (congrArg Nat.cast (mem_filter.mp hs).2)
    have hbot (s) (hs : s ∈ S) : (j:ℝ) ≤ ell (md s)+1 := by
      rw [← (mem_filter.mp hs).2]
      exact (Nat.ceil_lt_add_one (ell_nonneg (h.primes s (hsub hs)).nz)).le
    have ht₁ := hC.trans (hw.trans ((le_self_pow₀ hu (by decide : (40:ℕ) ≠ 0)).trans hw'.scale))
    have hu' : exp 1 ≤ u := by linarith [Real.exp_one_lt_d9]
    have hblk : Block S (exp j) := ⟨fun s hs => h.primes s (hsub hs),
      fun s hs => (ell_le (h.primes s (hsub hs)).nz).mp (htop s hs)⟩
    have hlo (s) (hs : s ∈ S) : exp j/u ≤ mass (md s) := by
      apply (div_le_iff₀ (zero_lt_one.trans_le hu)).mpr
      have hh := exp_le_exp.mpr (hbot s hs)
      rw [exp_add,exp_ell (hblk.primes s hs).nz] at hh
      exact hh.trans (mul_le_mul_of_nonneg_left hu' (mass_pos (hblk.primes s hs).nz).le)
    have hs := corr_scaled hw' hblk hlo (hblk.card ht ht₁ hball)
      (fun s hs => hx s (hsub hs)) (fun s hs => hy s (hsub hs)) (fun s hs => hz s (hsub hs))
      (fun s hs => heq s (hsub hs)) (h₁.grow (exp_pos _).le hw) (h₂.grow (exp_pos _).le hw)
    have ht' (s) (hss : s ∈ S) : toll s ≤ u :=
      (toll_le (hblk.primes s hss) (h.big s (hsub hss))).trans
        (exp_le_exp.mpr (div_le_div_of_nonneg_right (htop s hss) (by norm_num)))
    refine (sum_le_sum (s:=S) (fun s hss => mul_le_mul_of_nonneg_right (ht' s hss)
      (abs_nonneg (corr A B w v x z s)))).trans ?_
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left hs (zero_le_one.trans hu)).trans ?_
    have huu : 0 < u := zero_lt_one.trans_le hu
    rw [show u * (exp a^2*exp b^2 / u^20) = exp a^2*exp b^2 / u^19 by field_simp,
      show loss L 1900 = (width L ^ 19)⁻¹ by
        rw [loss,width,← exp_nat_mul,← exp_neg];congr 1;push_cast;ring,
      ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (by positivity) (by unfold width; positivity)
      (pow_le_pow_left₀ (exp_pos _).le hw _)
  refine (sum_le_sum hv).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have hvs : (V.card:ℝ) ≤ width L := by
    have hh : V.card ≤ N+1 := by rw [show V = Icc ⌈threshold L⌉₊ N from rfl,Nat.card_Icc];omega
    have he : (V.card:ℝ) ≤ (N:ℝ)+1 := by exact_mod_cast hh
    have hll := log_nonneg (by linarith : 1 ≤ L)
    refine le_trans ?_ (exp_le_exp.mpr (show 2*log L ≤ 100*log L by linarith))
    rw [two_mul,exp_add,exp_log (by linarith : 0 < L)]
    nlinarith
  refine (mul_le_mul_of_nonneg_right hvs (by have := loss_pos L 1900;positivity)).trans_eq ?_
  have hwl : width L * loss L 1900 = loss L 1800 := by
    rw [width,loss,loss,← exp_add];congr 1;push_cast;ring
  rw [mul_left_comm,hwl]

end Residues
end Irred30
end
end

section
-- Adapted for the field of discriminant -120 from andrewli06, ed5f9ad1f, Generators.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred30

open NumberField

instance domR : IsDomain R := Function.Injective.isDomain iso iso.injective

variable {a b c r x : R} {I J : Idl}

theorem prin_mul (a b : R) : prin (a*b) = prin a * prin b := by
  rw [prin,prin,prin,map_mul,Ideal.span_singleton_mul_span_singleton]

theorem prin_neg (a : R) : prin (-a) = prin a := by
  rw [prin,prin,map_neg,Ideal.span_singleton_neg]

theorem prin_nz (h : a ≠ 0) : prin a ≠ 0 := by
  rw [ne_eq,prin,Ideal.zero_eq_bot,Ideal.span_singleton_eq_bot]
  exact (map_ne_zero_iff iso iso.injective).mpr h

theorem prin_zero : prin 0 = 0 := by simp [prin]

theorem ne_of_prin (h : prin a ≠ 0) : a ≠ 0 := by rintro rfl;exact h prin_zero

theorem prin_unit (a : R) : prin a = 1 ↔ IsUnit a := by
  rw [prin,Ideal.one_eq_top,Ideal.span_singleton_eq_top,isUnit_map_iff]

theorem prin_dvd : prin a ∣ prin b ↔ a ∣ b := by
  rw [prin,prin,Ideal.span_singleton_dvd_span_singleton_iff_dvd]
  refine ⟨fun h => ?_,fun h => map_dvd iso h⟩
  simpa only [RingEquiv.symm_apply_apply] using map_dvd iso.symm h

theorem units (hu : IsUnit a) : a = 1 ∨ a = -1 := by
  have ht := norm_prin a
  rw [(prin_unit a).mpr hu,map_one,Nat.cast_one] at ht
  have hi : a.im = 0 := by nlinarith [sq_nonneg a.re]
  rw [hi] at ht
  have hr : a.re = 1 ∨ a.re = -1 := by
    have h := mul_eq_zero.mp (show (a.re-1)*(a.re+1) = 0 by nlinarith)
    omega
  rcases hr with h|h
  · exact Or.inl (Zsqrtd.ext h hi)
  · exact Or.inr (Zsqrtd.ext h (by simpa))

theorem pair_sign (h : prin a = prin b) : b = a ∨ b = -a := by
  obtain ⟨u,rfl⟩ := dvd_dvd_iff_associated.mp
    (show a ∣ b ∧ b ∣ a from ⟨prin_dvd.mp h.dvd,prin_dvd.mp h.symm.dvd⟩)
  rcases units u.isUnit with he|he
  · left;rw [he,mul_one]
  · right;rw [he,mul_neg_one]

def hasGen (I : Idl) := ∃ a : R, prin a = I

def chosen (I : Idl) : R := if h : hasGen I then Classical.choose h else 0

theorem chosen_eq (h : hasGen I) : prin (chosen I) = I := by
  rw [chosen,dite_eq_left h]
  exact Classical.choose_spec h

def gens (I : Idl) : Finset R := if hasGen I then {chosen I, -chosen I} else ∅

theorem mem_gens : a ∈ gens I ↔ prin a = I := by
  rw [gens]
  by_cases h : hasGen I
  · rw [ite_eq_left h,mem_insert,mem_singleton]
    exact ⟨fun e => e.elim (fun he => he ▸ chosen_eq h)
      (fun he => by rw [he,prin_neg,chosen_eq h]),fun e => pair_sign ((chosen_eq h).trans e.symm)⟩
  rw [ite_eq_right h]
  exact iff_of_false (notMem_empty _) fun e => h ⟨_,e⟩

theorem gens_card (I : Idl) : (gens I).card ≤ 2 := by
  rw [gens]
  split
  · exact (card_insert_le ..).trans (by simp)
  simp

theorem gens_equiv (h : prin x * I = prin c * J) (hc : c ≠ 0)
    (ha : a ∈ gens I) : ∃ b ∈ gens J, x*a = c*b := by
  have he : prin (x*a) = prin c * J := by rw [prin_mul,mem_gens.mp ha,h]
  obtain ⟨b,hb⟩ := prin_dvd.mp (show prin c ∣ prin (x*a) from ⟨_,he⟩)
  rw [hb,prin_mul] at he
  exact ⟨b,mem_gens.mpr (mul_left_cancel₀ (prin_nz hc) he),hb⟩

theorem gens_swap (h : prin x * I = prin c * J) (hx : x ≠ 0) (hc : c ≠ 0)
    (f g : R → ℝ) (hf : ∀ a ∈ gens I, ∀ b ∈ gens J, x*a = c*b → f a = g b) :
    ∑ a ∈ gens I, f a = ∑ b ∈ gens J, g b := by
  choose v hv he using fun a ha => gens_equiv h hc (a:=a) ha
  refine sum_bij v hv ?_ ?_ (fun a ha => hf a ha _ (hv a ha) (he a ha))
  · intro a ha b hb h'
    apply mul_left_cancel₀ hx
    rw [he a ha,he b hb,h']
  · intro b hb
    obtain ⟨a,ha,e⟩ := gens_equiv h.symm hx hb
    exact ⟨a,ha,mul_left_cancel₀ hc ((he a ha).symm.trans e.symm)⟩

theorem prin_diff (I : Idl) (x y : R) :
    red I x = red I y ↔ I ∣ prin (x-y) := by
  rw [← red_iff_dvd,map_sub, sub_eq_zero]

theorem coords_bound (a : R) {m : ℝ} (hm : 0 ≤ m) (h : mass (prin a) ≤ m^2) :
    |(a.re:ℝ)| ≤ m ∧ |(a.im:ℝ)| ≤ m := by
  rw [mass,norm_cast] at h
  exact ⟨le_of_sq_le_sq (by rw [sq_abs]; nlinarith [sq_nonneg (a.im:ℝ)]) hm,
    le_of_sq_le_sq (by rw [sq_abs]; nlinarith [sq_nonneg (a.im:ℝ),sq_nonneg (a.re:ℝ)]) hm⟩

end Irred30
end
end

section
-- Adapted for the field of discriminant -120 from andrewli06, ed5f9ad1f, Shift.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred30

variable {I : Idl} {a : R}

theorem unit_red : IsUnit (red I a) ↔ IsCoprime (prin a) I :=
  MaynardFiniteRay.unit_residue (iso a)

namespace Residues
variable {s t : Finset Idl} {p : Idl} {x y z c : R}

theorem product_unit (hs : Primes s) (hx : Good s x) : IsUnit (red (md s) x) := by
  rw [unit_red]
  apply IsCoprime.prod_right
  intro p hp
  have hm := max_prime (hs p hp)
  let := Ideal.Quotient.field p
  rw [← unit_red,isUnit_iff_ne_zero]
  exact hx p hp

theorem exists_match (hs : Primes s) (hy : Good s y) (z : R) :
    ∃ b : R, ∀ p ∈ s, red p y * red p b = red p z := by
  obtain ⟨u,hu⟩ := isUnit_iff_exists_inv.mp (product_unit hs hy)
  obtain ⟨b,hb⟩ := red_surj (md s) (u * red (md s) z)
  refine ⟨b,fun p hp => ?_⟩
  have h : red (md s) (y*b) = red (md s) z := by rw [map_mul,hb,← mul_assoc,hu,one_mul]
  rw [← map_mul]
  exact red_lower (Ideal.dvd_iff_le.mp (dvd_prod_of_mem id hp)) h

def matchAt (s : Finset Idl) (z y : R) :=
  if h : Primes s ∧ Good s y then (exists_match h.1 h.2 z).choose else 0

theorem match_eq (hs : Primes s) (hy : Good s y) (z : R) (hp : p ∈ s) :
    red p y * red p (matchAt s z y) = red p z := by
  rw [matchAt,dite_eq_left ⟨hs,hy⟩]
  exact (exists_match hs hy z).choose_spec p hp

theorem match_good (hs : Primes s) (hy : Good s y) (hz : Good s z) :
    Good s (matchAt s z y) := by
  intro p hp e
  apply hz p hp
  rw [← match_eq hs hy _ hp,e,mul_zero]

theorem match_equal (hs : Primes s) (hy : Good s y) (hx : Good s x) (hz : Good s z)
    (hp : p ∈ s) :
    red p y = red p x ↔ red p (matchAt s z y) = red p (matchAt s z x) := by
  have hm := max_prime (hs p hp)
  have h := (match_eq hs hy z hp).trans (match_eq hs hx z hp).symm
  constructor
  · intro he
    rw [he] at h
    exact mul_left_cancel₀ (hx p hp) h
  · intro he
    rw [he] at h
    exact mul_right_cancel₀ (match_good hs hx hz p hp) h

def test (s : Finset Idl) (z a : R) : ℝ :=
  ∏ p ∈ s, ((if red p a = red p z then 1 else 0) - freq p)

theorem Good.mul (hs : Primes s) (hx : Good s x) (hy : Good s y) :
    Good s (x*y) := by
  intro p hp
  have hm := max_prime (hs p hp)
  rw [map_mul]
  exact mul_ne_zero (hx _ hp) (hy _ hp)

theorem test_kernel (hs : Primes s) (hx : Good s x) (hy : Good s y) (hc : Good s c)
    (htt : t ⊆ s) (h : x * y = c * a) (z : R) :
    test t z a = kernel t (matchAt s (c*z) y) x := by
  apply prod_congr rfl
  intro p hp
  have hm := max_prime (hs p (htt hp))
  rw [centred_at (hx p (htt hp))]
  have e : red p a = red p z ↔ red p x = red p (matchAt s (c*z) y) := by
    conv_rhs => rw [← mul_right_inj' (hy p (htt hp)),match_eq hs hy _ (htt hp)]
    rw [← mul_right_inj' (hc p (htt hp)),← map_mul,← map_mul,← map_mul, ← h,mul_comm y x]
  simp only [e]

theorem test_unit (_hs : Primes s) (ha : Good s a) (z : R) :
    test s z a = kernel s z a :=
  prod_congr rfl fun p hp => (centred_at (ha p hp) z).symm

end Residues
end Irred30
end
end

section
-- Adapted for the field of discriminant -120 from andrewli06, ed5f9ad1f, Bridge.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred30

open scoped nonZeroDivisors
open Residues

/-- Sum over all generators in one prescribed lattice class. -/
def inClass (H : Idl) (r : R) (I : Idl) (f : R → ℝ) :=
  ∑ a ∈ gens I, if red H a = red H r then f a else 0

def pairs (H : Idl) (r : R) (F : Idl) (P J : Finset Idl) (w : Idl → ℝ) (f : R → ℝ) :=
  ∑ p ∈ P, w p * ∑ j ∈ J, inClass H r (p*(F*j)) f

/-- A fixed integral representative for each class, with complement. -/
structure Bridge (C : Cl) where
  I : Idl
  D : Idl
  c : R
  ni : I ≠ 0
  nd : D ≠ 0
  cls : cl I = C
  relation : I * D = prin c

theorem bridge_exists (C : Cl) : Nonempty (Bridge C) := by
  obtain ⟨I,hi⟩ := ClassGroup.mk0_surjective C
  have hn := nonZeroDivisors.coe_ne_zero I
  obtain ⟨D,hd,h,_,_⟩ := complement hn
  exact ⟨⟨I,D,I.val.absNorm,hn,hd,(cl_eq hn).trans hi,by rw [prin,map_natCast];exact h⟩⟩

def bridge (C : Cl) : Bridge C := Classical.choice (bridge_exists C)

namespace Bridge

variable {C : Cl} (E : Bridge C) {p j H F : Idl} {s t : Finset Idl}
    {z r a b : R}

def left (p : Idl) := chosen (p*E.I)
def right (F j : Idl) := gens (F*j*E.D)
def usable (P : Finset Idl) := P.filter (fun p => hasGen (p*E.I))

theorem ne : E.c ≠ 0 :=
  ne_of_prin (E.relation ▸ mul_ne_zero E.ni E.nd)

theorem left_eq (h : hasGen (p*E.I)) : prin (E.left p) = p*E.I := chosen_eq h

theorem left_inj (P : Finset Idl) : Set.InjOn E.left (E.usable P) := by
  intro p hp q hq he
  apply mul_right_cancel₀ E.ni
  rw [← E.left_eq (mem_filter.mp hp).2,← E.left_eq (mem_filter.mp hq).2,he]

theorem right_inj (hF : F ≠ 0) (J : Finset Idl) :
    Set.InjOn (fun x : Σ _ : Idl, R => x.2) (J.sigma (E.right F)) := by
  rintro ⟨i,u⟩ hi ⟨j,v⟩ hj (he : u=v)
  subst v
  obtain ⟨_,hi⟩ := mem_sigma.mp hi
  obtain ⟨_,hj⟩ := mem_sigma.mp hj
  have h : i=j := mul_left_cancel₀ hF (mul_right_cancel₀ E.nd
    ((mem_gens.mp hi).symm.trans (mem_gens.mp hj)))
  subst j
  rfl

theorem needed (hp : p ≠ 0) (hj : F*j ≠ 0) (h : cl (F*j) = C)
    (ha : a ∈ gens (p*(F*j))) : hasGen (p*E.I) := by
  have ht := cl_mul hp hj
  rw [← mem_gens.mp ha,prin,cl_span,h] at ht
  have hh : cl (p*E.I) = 1 := by rw [cl_mul hp E.ni,E.cls,← ht]
  obtain ⟨b,hb⟩ := (cl_principal (mul_ne_zero hp E.ni)).mp hh
  exact ⟨b,hb.symm⟩

theorem space_cond {c : R} (hc : c ≠ 0) (H : Idl) (a r : R) :
    red H a = red H r ↔ red (prin c * H) (c*a) = red (prin c * H) (c*r) := by
  rw [prin_diff,prin_diff,← mul_sub,prin_mul,mul_dvd_mul_iff_left (prin_nz hc)]

theorem swap (hp : p ≠ 0) (hp' : hasGen (p*E.I)) (F j : Idl)
    (hs : Primes s) (hx : Good s (E.left p))
    (hy : ∀ y ∈ E.right F j, Good s y) (hc : Good s E.c) (ht : t ⊆ s)
    (H : Idl) (z r : R) :
    inClass H r (p*(F*j)) (Residues.test t z) =
      ∑ y ∈ E.right F j, if red (prin E.c * H) (E.left p * y) = red (prin E.c * H) (E.c*r)
        then kernel t (matchAt s (E.c*z) y) (E.left p) else 0 := by
  have h : prin E.c * (p*(F*j)) = prin (E.left p) * (F*j*E.D) := by
    rw [E.left_eq hp',← E.relation]; ring
  have hn : E.left p ≠ 0 := ne_of_prin ((E.left_eq hp').trans_ne (mul_ne_zero hp E.ni))
  apply gens_swap h E.ne hn
  intro a ha b hb he
  rw [space_cond E.ne H,he,test_kernel hs hx (hy b hb) hc ht he.symm]

end Bridge
end Irred30
end
end

section
-- Adapted for the field of discriminant -120 from andrewli06, ed5f9ad1f, Channel.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred30

open scoped nonZeroDivisors
open MaynardFiniteRay NumberField

/-- A congruence class whose fixed ideal factor is F. -/
structure Channel (F D : Idl) (r : R) : Prop where
  fixed : F ≠ 0
  modulus : D ≠ 0
  common : F ∣ prin r
  exactness : ∀ p : Idl, Prime p → p ∣ D → ¬ F * p ∣ prin r
  distinguish : ¬ D ∣ prin 2

namespace Channel

variable {F D M E Q I J : Idl} {r x y a b c z : R}

theorem full (h : Channel F D r) : F*D ≠ 0 := mul_ne_zero h.fixed h.modulus

theorem lift (h : Channel F D r) (hQ : Q ≠ 0)
    (he : red (F*D) a = red (F*D) r) (ha : IsUnit (red Q a)) :
    Channel F (D * Q) a := by
  have lift_dvd (T : Idl) (ht : T ∣ F*D) : T ∣ prin a ↔ T ∣ prin r := by
    rw [← red_iff_dvd,← red_iff_dvd,red_lower (Ideal.dvd_iff_le.mp ht) he]
  refine ⟨h.fixed,mul_ne_zero h.modulus hQ,(lift_dvd F (dvd_mul_right ..)).mpr h.common,
    ?_,fun e => h.distinguish ((dvd_mul_right ..).trans e)⟩
  intro p hp hd hv
  rcases hp.dvd_or_dvd hd with h₁|h₂
  · exact h.exactness _ hp h₁ ((lift_dvd (F*p) (mul_dvd_mul_left _ h₁)).mp hv)
  · exact hp.not_isUnit ((unit_red.mp ha).isUnit_of_dvd' ((dvd_mul_left p F).trans hv) h₂)

theorem multiplier (h : Channel F D r) :
    ∃ E : Idl, ∃ x c : R, x ≠ 0 ∧ c ≠ 0 ∧ E ≠ 0 ∧ IsCoprime E (F*D) ∧
      prin x * F = prin c * E := by
  obtain ⟨E,hE,hc⟩ := ClassGroup.exists_mk0_eq_and_isCoprime (cl F) h.full
  have he := nonZeroDivisors.coe_ne_zero E
  have hec : cl E.val = cl F := (cl_eq he).trans hE
  obtain ⟨J,hj,hm,_,hv⟩ := complement h.fixed
  have h₁ : cl (E.val*J) = 1 := by rw [cl_mul he hj,hec,hv]
  obtain ⟨x,hx⟩ := (cl_principal (mul_ne_zero he hj)).mp h₁
  have hy : F*J = prin F.absNorm := by rw [prin,map_natCast];exact hm
  refine ⟨E,x,F.absNorm,ne_of_prin (hx.symm.trans_ne (mul_ne_zero he hj)),
    ne_of_prin (hy.symm.trans_ne (mul_ne_zero h.fixed hj)),he,hc,?_⟩
  rw [← hx,← hy]
  ring

theorem transport (he : IsCoprime E (F*D)) (hf : F ≠ 0) (hc : c ≠ 0)
    (ht : prin x * F = prin c * E) (ha : x*a = c*b) (hr : x*r = c*y) :
    red (F*D) a = red (F*D) r ↔ red D b = red D y := by
  have hd : x*(a-r) = c*(b-y) := by rw [mul_sub,ha,hr,mul_sub]
  have hu : prin x * prin (a-r) = prin c * prin (b-y) := by rw [← prin_mul,hd,prin_mul]
  rw [prin_diff,prin_diff,← mul_dvd_mul_iff_left (prin_nz hc) (b:=D),
    ← hu, ← mul_dvd_mul_iff_left (b:=prin c * D) hf, ← mul_assoc F (prin x), mul_comm F (prin x),ht,
    ← mul_assoc F (prin c), mul_comm F (prin c), mul_assoc (prin c),mul_assoc (prin c),
    mul_dvd_mul_iff_left (prin_nz hc)]
  exact ⟨fun e => e.mul_left _,he.symm.dvd_of_dvd_mul_left⟩

theorem quotient (h : Channel F D r) :
    ∃ M : Idl, prin r = F * M ∧ IsCoprime M D := by
  obtain ⟨M,he⟩ := h.common
  refine ⟨M,he,IsCoprime.symm (coprime_test h.modulus ?_)⟩
  intro p hp hd hv
  apply h.exactness p hp hd
  rw [he]
  exact mul_dvd_mul_left _ hv

theorem unique (hd : ¬ D ∣ prin 2) (hy : IsUnit (red D y))
    (ha : red D a = red D y) (hb : red D b = red D y) (he : prin a = prin b) : a = b := by
  rcases pair_sign he with hu|hu
  · exact hu.symm
  apply False.elim
  apply hd
  rw [← red_iff_dvd]
  apply hy.mul_left_cancel
  rw [hu,map_neg,ha] at hb
  rw [mul_zero,map_ofNat,mul_two,← neg_eq_iff_add_eq_zero]
  exact hb

end Channel
end Irred30
end
end

section
-- Adapted for the field of discriminant -120 from andrewli06, ed5f9ad1f, Lift.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred30

open MaynardFiniteRay NumberField CMGold
open scoped nonZeroDivisors
namespace Channel
variable {F D I J : Idl} {r y : R}

theorem characteristic (hd : ¬ D ∣ prin 2) (hy : IsUnit (red D y))
    (J : (Ideal (𝓞 K))⁰) (p : Idl) :
    inClass D y (p*J.val) (fun _ => 1) =
      if generatorResidue J hy.unit p then 1 else 0 := by
  rw [inClass]
  split
  next h =>
    obtain ⟨w,hw,he⟩ := h
    let b := iso.symm w
    have hb : b ∈ gens (p*J.val) := by
      rw [mem_gens,prin,hw]
      simp only [b,RingEquiv.apply_symm_apply,spanI]
    have ht : red D b = red D y := by
      change Ideal.Quotient.mk D (iso (iso.symm w)) = _
      rw [RingEquiv.apply_symm_apply]
      exact he
    rw [sum_eq_single_of_mem b hb,ite_eq_left ht]
    intro a ha e
    exact ite_eq_right (fun h' => e (unique hd hy h' ht
      ((mem_gens.mp ha).trans (mem_gens.mp hb).symm)))
  next h =>
    apply sum_eq_zero
    intro a ha
    refine ite_eq_right ?_
    intro e
    exact h ⟨iso a,(mem_gens.mp ha).symm,e⟩

theorem transfer (h : Channel F D r) (hj : J ≠ 0) (hd : IsCoprime J D) :
    ∃ T : (Ideal (𝓞 K))⁰, IsCoprime T.val D ∧ ∃ u : (O ⧸ D)ˣ, ∀ p : Idl,
      inClass (F*D) r (p*(F*J)) (fun _ => 1) =
        if generatorResidue T u p then 1 else 0 := by
  obtain ⟨E,x,c,hx,hc,he,hE,ht⟩ := h.multiplier
  obtain ⟨M,hm,hM⟩ := h.quotient
  have h₁ : IsCoprime E D := hE.of_isCoprime_of_dvd_right (dvd_mul_left _ _)
  have h₂ (Q : Idl) : prin x * (F*Q) = prin c * (E*Q) := by
    rw [← mul_assoc,ht,mul_assoc]
  obtain ⟨y,hy,hr⟩ := gens_equiv (h₂ M) hc (mem_gens.mpr hm)
  have h₃ : IsUnit (red D y) := by
    rw [unit_red,mem_gens.mp hy]
    exact h₁.mul_left hM
  let T : (Ideal (𝓞 K))⁰ := ⟨E*J,mem_nonZeroDivisors_of_ne_zero (mul_ne_zero he hj)⟩
  refine ⟨T,h₁.mul_left hd,h₃.unit,fun p => ?_⟩
  have eq : prin x * (p*(F*J)) = prin c * (p*T.val) := by
    change _ = prin c * (p*(E*J))
    rw [mul_left_comm (prin x),h₂,mul_left_comm p]
  rw [← characteristic h.distinguish h₃ T p]
  apply gens_swap eq hx hc
  intro a ha b hb hab
  rw [transport hE h.fixed hc ht hab hr]

def count (F D : Idl) (r : R) (J : Idl) (n : ℝ) :=
  ∑ p ∈ ball n, vm p * inClass (F*D) r (p*(F*J)) (fun _ => 1)

theorem control (A B : ℝ) (hA : 0 < A) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℝ in atTop, ∀ {F D : Idl} {r : R},
      Channel F D r → mass D ≤ (Real.log n)^B → ∀ {J : Idl}, J ≠ 0 → IsCoprime J D →
      |count F D r J n - residueDensity D*n| ≤ C*n/(Real.log n)^A := by
  obtain ⟨C,hC,h⟩ := generator_vm_polylog K A B hA hB
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with n hn
  intro F D r hr hd J hj hco
  obtain ⟨T,ht,u,hu⟩ := transfer hr hj hco
  have hmain := hn D hr.modulus hd T ht u
  unfold count
  rw [sum_filter] at hmain
  simpa only [hu,mul_ite,mul_one,mul_zero,ball,idealBall] using hmain

end Channel
end Irred30
end
end

section
-- Adapted for the field of discriminant -120 from andrewli06, ed5f9ad1f, PowerTail.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred30

open Real Residues CMGold

namespace Residues
variable {L : ℝ} {r m : ℕ}

theorem loss_anti (hL : 1 ≤ L) (hr : m ≤ r) : loss L r ≤ loss L m := by
  apply exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_right (neg_le_neg (Nat.cast_le.mpr hr)) (log_nonneg hL)

theorem loss_mul (h : 0 < L) (k n : ℕ) :
    L^k * loss L (n+k) = loss L n := by
  rw [loss,loss,← exp_log (pow_pos h k),log_pow,← exp_add]
  congr 1;push_cast;ring

theorem loss_small (n : ℕ) (c : ℝ) (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, exp (-c*L) ≤ loss L n := by
  have h := isLittleO_log_id_atTop.bound (show 0 < c / (n+1:ℝ) by positivity)
  filter_upwards [h,eventually_ge_atTop (1:ℝ)] with L hL hn
  rw [Real.norm_of_nonneg (log_nonneg hn),id, Real.norm_of_nonneg (zero_le_one.trans hn),
    div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at hL
  exact exp_le_exp.mpr (by linarith [log_nonneg hn])

theorem loss_power (h : 0 < L) (r : ℕ) : loss L r = 1 / L^(r:ℝ) := by
  rw [loss,one_div,Real.rpow_def_of_pos h,← exp_neg,neg_mul,mul_comm]

end Residues

theorem ell_pow {p : Idl} (_hp : p ≠ 0) (k : ℕ) :
    ell (p^k) = k * ell p := by
  simp only [ell,mass,map_pow,Nat.cast_pow,Real.log_pow]

def higher (m : ℝ) := (ball (exp m)).filter fun p => IsPrimePow p ∧ ¬Prime p

theorem higher_count {m C : ℝ} (hm : 1 ≤ m)
    (hC : ∀ x : ℝ, 0 ≤ x → ((ball x).card:ℝ) ≤ C*x) :
    ((higher m).card:ℝ) ≤ C * exp (m/2) * (3*m) := by
  let V := ball (exp (m/2)) ×ˢ range (⌊2*m⌋₊+1)
  have hs : higher m ⊆ V.image (fun t : Idl × ℕ => t.1 ^ t.2) := by
    intro p hp
    obtain ⟨h₁,⟨q,k,hq,hk,rfl⟩,h₂⟩ := mem_filter.mp hp
    have he : 2 ≤ k := by
      have hk₁ : k ≠ 1 := by rintro rfl;rw [pow_one] at h₂;exact h₂ hq
      omega
    have hq₁ : 1/2 ≤ ell q := by
      have h := log_le_log (by norm_num) (show (2:ℝ) ≤ mass q by
        unfold mass
        exact_mod_cast (show 2 ≤ q.absNorm from prime_norm hq))
      exact le_trans (by linarith [log_two_gt_d9] : 1/2 ≤ log 2) h
    have hu := (ell_le (pow_ne_zero k hq.ne_zero)).mpr ((mem_ball (exp_pos m).le).mp h₁).2
    rw [ell_pow hq.ne_zero] at hu
    have hq₂ : ell q ≤ m/2 := by nlinarith [show (2:ℝ) ≤ k by exact_mod_cast he]
    have hk₂ : (k:ℝ) ≤ 2*m := by nlinarith [Nat.cast_nonneg (α:=ℝ) k]
    exact mem_image.mpr ⟨(q,k),mem_product.mpr
      ⟨(mem_ball (exp_pos _).le).mpr ⟨hq.ne_zero,(ell_le hq.ne_zero).mp hq₂⟩,
        mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hk₂))⟩,rfl⟩
  have ht := (Nat.cast_le (α:=ℝ)).mpr ((card_le_card hs).trans card_image_le)
  rw [show V = _ from rfl,card_product,card_range] at ht
  push_cast at ht
  refine ht.trans (mul_le_mul (hC _ (exp_pos _).le) ?_ (by positivity)
    ((Nat.cast_nonneg _).trans (hC _ (exp_pos _).le)))
  linarith [Nat.floor_le (by linarith : 0 ≤ 2*m)]

namespace Channel
variable {F D J : Idl} {r : R}

theorem simple_bound (H : Idl) (r : R) (I : Idl) :
    0 ≤ inClass H r I (fun _ => 1) ∧ inClass H r I (fun _ => 1) ≤ 2 := by
  unfold inClass
  constructor
  · exact sum_nonneg fun _ _ => by split <;> norm_num
  refine (sum_le_sum (g:=fun _ => (1:ℝ)) fun _ _ => ?_).trans ?_
  · split <;> norm_num
  · rw [sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast gens_card I

def theta (F D : Idl) (r : R) (J : Idl) (m : ℝ) :=
  ∑ p ∈ primes m, ell p * inClass (F*D) r (p*(F*J)) (fun _ => 1)

theorem prime_change {m C : ℝ} (hm : 1 ≤ m)
    (hC : ∀ x : ℝ, 0 ≤ x → ((ball x).card:ℝ) ≤ C*x) :
    |count F D r J (exp m) - theta F D r J m| ≤ 6*C*m^2 * exp (m/2) := by
  let v (p : Idl) := vm p * inClass (F*D) r (p*(F*J)) (fun _ => 1)
  have he : theta F D r J m = ∑ p ∈ primes m, v p := by
    exact sum_congr rfl fun p h => by unfold v; rw [vm_prime (mem_primes.mp h).1];rfl
  have hh : count F D r J (exp m) - theta F D r J m = ∑ p ∈ higher m, v p := by
    rw [he,sub_eq_iff_eq_add,count,higher,primes,sum_filter,sum_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro p _
    change v p = _
    by_cases hp : Prime p
    · simp [hp]
    by_cases hq : IsPrimePow p
    · simp [hp,hq]
    simp [v,hp,hq,vm]
  rw [hh]
  have hu (p) (hp : p ∈ higher m) : |v p| ≤ m * 2 := by
    have hv := simple_bound (F*D) r (p*(F*J))
    have h := (mem_ball (exp_pos m).le).mp (mem_filter.mp hp).1
    rw [abs_of_nonneg (show 0 ≤ v p from mul_nonneg (vm_nonneg _) hv.1)]
    exact mul_le_mul ((vm_le_log_absNorm p).trans ((ell_le h.1).mpr h.2)) hv.2 hv.1 (by linarith)
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hu).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (higher_count hm hC) (by linarith : 0 ≤ m*2)).trans_eq ?_
  ring

end Channel
end Irred30
end
end

section
-- Adapted for the field of discriminant -120 from andrewli06, ed5f9ad1f, Ray.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred30

open Real Residues MaynardFiniteRay

namespace Residues

theorem loss_mono {L m : ℝ} (hL : 0 < L) (hm : L ≤ m) (n : ℕ) :
    loss m n ≤ loss L n :=
  exp_le_exp.mpr (mul_le_mul_of_nonpos_left (log_le_log hL hm) (by simp))

theorem loss_pay {L w t : ℝ} (hL : 0 < L) (hw : 0 ≤ w) (n : ℕ) (h : t ≤ L) :
    t * (w * loss L (n+1)) ≤ w * loss L n := by
  refine (mul_le_mul_of_nonneg_right h (mul_nonneg hw (loss_pos _ _).le)).trans_eq ?_
  rw [mul_comm L,mul_assoc w,loss_rule _ _ hL]

theorem loss_pair {L w : ℝ} (hL : 2 ≤ L) (hw : 0 ≤ w) (n : ℕ) :
    w * loss L (n+1) + w * loss L (n+1) ≤ w * loss L n := by
  rw [← two_mul]
  exact loss_pay (by linarith) hw n hL

end Residues

namespace Channel
variable {F D J : Idl} {r : R} {E m L : ℝ}

theorem theta_approx (n : ℕ) (hE : 0 ≤ E) :
    ∀ᶠ m in atTop, ∀ {F D : Idl} {r : R}, Channel F D r →
      mass D ≤ exp (E * log m) → ∀ {J : Idl}, J ≠ 0 → IsCoprime J D →
      |theta F D r J m - residueDensity D * exp m| ≤ exp m * loss m n := by
  obtain ⟨A,hA,h⟩ := control ((n+1+1:ℕ):ℝ) E (by positivity) hE
  obtain ⟨C,hC,hc⟩ := ball_count
  filter_upwards [tendsto_exp_atTop.eventually h,eventually_ge_atTop (2:ℝ),
    eventually_ge_atTop A,eventually_ge_atTop (6*C),loss_small (n+1+3) (1/2) (by norm_num)] with
    m hm hm₀ hm₁ hm₂ hm₃
  intro F D r hr hu J hj hco
  have hp : 0 < m := by linarith
  have ht : mass D ≤ log (exp m)^E := by
    rw [log_exp,rpow_def_of_pos hp,mul_comm]
    exact hu
  have hk := hm hr ht hj hco
  rw [log_exp] at hk
  have h₁ : |count F D r J (exp m) - residueDensity D * exp m| ≤ exp m * loss m (n+1) := by
    refine hk.trans ?_
    have hv := loss_pay hp (exp_pos m).le (n+1) hm₁
    rw [loss_power hp] at hv
    exact le_trans (le_of_eq (by ring)) hv
  have h₂ : |theta F D r J m - count F D r J (exp m)| ≤ exp m * loss m (n+1) := by
    rw [abs_sub_comm]
    refine (prime_change (by linarith : 1 ≤ m) hc).trans ?_
    calc
      _ ≤ m*m^2 * exp (m/2) := by gcongr
      _ = exp m * (m^3 * exp (-(1/2)*m)) := by
        rw [mul_left_comm (exp m),← exp_add,show m + -(1/2)*m = m/2 by ring]
        ring
      _ ≤ exp m * (m^3 * loss m (n+1+3)) := by gcongr
      _ = _ := by rw [loss_mul hp]
  exact (abs_sub_le _ _ _).trans ((add_le_add h₂ h₁).trans (loss_pair hm₀ (exp_pos _).le n))

def window (F D : Idl) (r : R) (J : Idl) (L m : ℝ) :=
  ∑ p ∈ band L m, ell p * inClass (F*D) r (p*(F*J)) (fun _ => 1)

theorem win_sub (h : L ≤ m) (F D : Idl) (r : R) (J : Idl) :
    window F D r J L m = theta F D r J m - theta F D r J L := by
  have hb : band L m = primes m \ primes L := by
    apply Finset.ext
    intro p
    rw [Finset.mem_sdiff,mem_band,Irred30.mem_primes]
    constructor
    · rintro ⟨hp,h₁,h₂⟩
      exact ⟨⟨hp,h₂⟩,fun e => h₁.not_ge (Irred30.mem_primes.mp e).2⟩
    · rintro ⟨⟨hp,h₁⟩,h₂⟩
      exact ⟨hp,lt_of_not_ge fun e => h₂ (Irred30.mem_primes.mpr ⟨hp,e⟩),h₁⟩
  have hp : primes L ⊆ primes m := by
    intro p he
    obtain ⟨h₁,h₂⟩ := mem_primes.mp he
    exact mem_primes.mpr ⟨h₁,h₂.trans h⟩
  rw [window,hb,theta,theta,sum_sdiff_eq_sub hp]

def Accurate (L : ℝ) (n : ℕ) (E : ℝ) :=
  ∀ m : ℝ, L ≤ m → ∀ {F D : Idl} {r : R}, Channel F D r →
    mass D ≤ exp (E * log L) → ∀ {J : Idl}, J ≠ 0 → IsCoprime J D →
    |window F D r J L m - residueDensity D * (exp m - exp L)| ≤ exp m * loss L n

theorem accurate (n : ℕ) (hE : 0 ≤ E) :
    ∀ᶠ L in atTop, Accurate L n E := by
  obtain ⟨l,hl⟩ := eventually_atTop.1 (theta_approx (n+1) hE)
  filter_upwards [eventually_ge_atTop l,eventually_ge_atTop (2:ℝ)] with L h hl'
  intro m hm F D r hc hd J hj hco
  have hp : 0 < L := by linarith
  have h₁ := hl L h hc hd hj hco
  have h₂ := hl m (h.trans hm) hc
    (hd.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (log_le_log hp hm) hE))) hj hco
  rw [win_sub hm,mul_sub,sub_sub_sub_comm]
  refine (abs_sub _ _).trans ((add_le_add h₂ h₁).trans ?_)
  refine le_trans ?_ (loss_pair hl' (exp_pos m).le n)
  exact add_le_add (mul_le_mul_of_nonneg_left (loss_mono hp hm _) (exp_pos m).le)
    (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hm) (loss_pos _ _).le)

end Channel
end Irred30
end
end

section
-- Adapted for the field of discriminant -120 from andrewli06, ed5f9ad1f, Factor.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred30

open Residues

namespace Bridge
variable {C : Cl} (E : Bridge C) {H F : Idl} {s t : Finset Idl}
    {P J : Finset Idl} {z r : R}

abbrev modH (H : Idl) : Idl := prin E.c * H
def A (P : Finset Idl) (H : Idl) (u : O ⧸ E.modH H) :=
  (E.usable P).filter fun p => red (E.modH H) (E.left p) = u

abbrev Index := Σ _ : Idl, R
def snd (i : Index) : R := i.2

def B (F : Idl) (J : Finset Idl) (H : Idl) (r : R) (u : O ⧸ E.modH H) :=
  (J.sigma (E.right F)).filter fun i =>
    u * red (E.modH H) i.2 = red (E.modH H) (E.c*r)

def dual (s : Finset Idl) (z : R) (i : Index) := matchAt s (E.c*z) i.2

theorem mod_ne (hH : H ≠ 0) : E.modH H ≠ 0 := mul_ne_zero (prin_nz E.ne) hH

theorem tidy (hp : ∀ p ∈ P, p ≠ 0) (hj : ∀ j ∈ J, F*j ≠ 0 ∧ cl (F*j) = C)
    (w : Idl → ℝ) (H : Idl) (r : R) (f : R → ℝ) :
    pairs H r F P J w f =
      ∑ p ∈ E.usable P, w p * ∑ j ∈ J, inClass H r (p*(F*j)) f := by
  refine (sum_subset (filter_subset _ _) ?_).symm
  intro p hp' he
  have he' : ¬hasGen (p*E.I) := fun h => he (mem_filter.mpr ⟨hp',h⟩)
  rw [sum_eq_zero, mul_zero]
  intro j hj'
  exact sum_eq_zero fun a ha => (he' (E.needed (hp p hp') (hj j hj').1 (hj j hj').2 ha)).elim

theorem sigma_eval (w : Idl → ℝ) (H F : Idl) (r z : R) (t s : Finset Idl)
    (J : Finset Idl) {p : Idl} (u : O ⧸ E.modH H) (hu : red (E.modH H) (E.left p) = u) :
    (w p * ∑ j ∈ J, ∑ y ∈ E.right F j,
      if red (prin E.c * H) (E.left p * y) = red (prin E.c * H) (E.c*r)
      then kernel t (matchAt s (E.c*z) y) (E.left p) else 0) =
    w p * ∑ i ∈ E.B F J H r u, (1:ℝ) * kernel t (E.dual s z i) (E.left p) := by
  rw [B,sum_filter,sum_sigma]
  subst u
  simp only [dual,map_mul,one_mul]

theorem factor (hp : ∀ p ∈ P, p ≠ 0)
    (hj : ∀ j ∈ J, F*j ≠ 0 ∧ cl (F*j) = C)
    (hs : Primes s) (hx : ∀ p ∈ E.usable P, Good s (E.left p))
    (hy : ∀ j ∈ J, ∀ y ∈ E.right F j, Good s y) (hc : Good s E.c)
    (ht : t ⊆ s) (w : Idl → ℝ) (r z : R) [Fintype (O ⧸ E.modH H)] :
    pairs H r F P J w (Residues.test t z) =
     ∑ u : O ⧸ E.modH H,
      corr (E.A P H u) (E.B F J H r u) w (fun _ => 1) E.left (E.dual s z) t := by
  rw [E.tidy hp hj]
  have hu : ∀ p ∈ E.usable P, red (E.modH H) (E.left p) ∈ (univ : Finset (O ⧸ E.modH H)) :=
    fun _ _ => mem_univ _
  rw [← sum_fiberwise_of_maps_to hu]
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro p hpu
  obtain ⟨hpp,he⟩ := mem_filter.mp hpu
  refine Eq.trans ?_ (E.sigma_eval w H F r z t s J u he)
  apply congrArg (w p * ·)
  exact sum_congr rfl fun j h => E.swap (hp p (mem_filter.mp hpp).1)
    (mem_filter.mp hpp).2 F j hs (hx p hpp) (hy j h) hc ht H z r

end Bridge

theorem sum_triangle {ι κ : Type*} (s : Finset ι) (t : Finset κ) (w : ι → ℝ)
    (f : ι → κ → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i * |∑ j ∈ t, f i j|) ≤ ∑ j ∈ t, ∑ i ∈ s, w i * |f i j| := by
  rw [sum_comm (s:=t)]
  apply sum_le_sum
  intro i hi
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (hw i hi)

end Irred30
end
end

section
-- Adapted for the field of discriminant -120 from andrewli06, ed5f9ad1f, Supports.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred30

open Residues Real

def Avoid (s : Finset Idl) (I : Idl) := ∀ p ∈ s, ¬ p ∣ I

variable {s : Finset Idl} {I J : Idl} {a : R}

theorem Avoid.mul (hs : Primes s) (hi : Avoid s I) (hj : Avoid s J) : Avoid s (I*J) :=
  fun p hp he => ((hs p hp).dvd_or_dvd he).elim (hi p hp) (hj p hp)

theorem Avoid.good (hi : Avoid s (prin a)) : Good s a :=
  fun p hp he => hi p hp ((red_iff_dvd _ _).mp he)

theorem Avoid.of_dvd (hi : Avoid s I) (h : J ∣ I) : Avoid s J :=
  fun p hp hd => hi p hp (hd.trans h)

theorem Avoid.of_small (hi : I ≠ 0) (h : ∀ p ∈ s, ell I < ell p) : Avoid s I :=
  fun p hp hd => (h p hp).not_ge (ell_mono hd hi)

theorem good_avoid (h : Good s a) : Avoid s (prin a) :=
  fun p hp hd => h p hp ((red_iff_dvd _ _).mpr hd)

theorem avoid_of_rough {B L : ℝ} (hi : Rough L I) : Avoid (band B L) I :=
  fun p hp hd => (hi.2 p (mem_band.mp hp).1 hd).not_ge (mem_band.mp hp).2.2

theorem primes_band (B L : ℝ) : Primes (band B L) := fun _ h => (mem_band.mp h).1

structure Grouped (s P : Finset Idl) (m : ℝ) : Prop where
  nz : ∀ p ∈ P, p ≠ 0
  avoid : ∀ p ∈ P, Avoid s p
  size : ∀ p ∈ P, mass p ≤ (exp m)^2

namespace Grouped
variable {P Q : Finset Idl} {m D : ℝ}

theorem sub (h : Grouped s P m) (he : Q ⊆ P) : Grouped s Q m :=
  ⟨fun p hp => h.nz p (he hp),fun p hp => h.avoid p (he hp),fun p hp => h.size p (he hp)⟩

theorem count (h : Grouped s P m) (hb : ∀ t : ℝ, 0 ≤ t → ((ball t).card:ℝ) ≤ D*t) :
    (P.card:ℝ) ≤ D * (exp m)^2 := by
  refine le_trans ?_ (hb _ (sq_nonneg _))
  exact Nat.cast_le.mpr (card_le_card (fun p hp =>
      (mem_ball (sq_nonneg _)).mpr ⟨h.nz p hp,h.size p hp⟩))

end Grouped

namespace Bridge

variable {C : Cl} (E : Bridge C) {P T : Finset Idl} {H F : Idl}
    {x y L D : ℝ} {p : Idl} {w : Idl → ℝ} {r : R}

theorem left_good (hs : Primes s) (hc : Good s E.c) (hp : Grouped s P x) :
    ∀ p ∈ E.usable P, Good s (E.left p) := by
  intro p h
  have hd : E.I ∣ prin E.c := ⟨_,E.relation.symm⟩
  have hm := Avoid.mul hs (hp.avoid p (mem_filter.mp h).1) ((good_avoid hc).of_dvd hd)
  rw [← E.left_eq (mem_filter.mp h).2] at hm
  exact hm.good

theorem right_good (hs : Primes s) (hc : Good s E.c) (hf : Avoid s F) (hj : Grouped s T y) :
    ∀ j ∈ T, ∀ a ∈ E.right F j, Good s a := by
  intro j h a ha
  have hd : E.D ∣ prin E.c := ⟨_,by rw [← E.relation,mul_comm]⟩
  have hm := Avoid.mul hs (Avoid.mul hs hf (hj.avoid _ h)) ((good_avoid hc).of_dvd hd)
  rw [← mem_gens.mp ha] at hm
  exact hm.good

theorem left_short (u : O ⧸ E.modH H) (hd : 1 ≤ D) (hL : 1000 ≤ L)
    (hb : ∀ t : ℝ, 0 ≤ t → ((ball t).card:ℝ) ≤ D*t)
    (hi : mass E.I ≤ (2*D)^2)
    (hu : 8*(2*D)^2*(10*L)^2 ≤ width L)
    (hx : 0 ≤ x) (hp : Grouped s P x) (hw : ∀ i ∈ P, 0 ≤ w i ∧ w i ≤ 10*L) :
    Short (E.A P H u) w E.left (exp x) (width L) := by
  have hs : E.A P H u ⊆ E.usable P := filter_subset _ _
  have ht : E.A P H u ⊆ P := hs.trans (filter_subset _ _)
  apply Short.of_pointwise (C:=2*D) (h:=10*L) (by linarith) (one_le_exp hx) (by linarith) hu
  · refine ((hp.sub ht).count hb).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  · exact fun i h => hw i (ht h)
  · intro i h
    apply coords_bound _ (mul_nonneg (by linarith) (exp_pos _).le)
    rw [E.left_eq (mem_filter.mp (hs h)).2, mass_mul, mul_pow, mul_comm (mass i)]
    exact mul_le_mul hi (hp.size i (ht h)) (mass_pos (hp.nz i (ht h))).le (sq_nonneg _)
  · exact (E.left_inj P).mono hs

theorem right_short (u : O ⧸ E.modH H) (r : R) (hd : 1 ≤ D) (hL : 1000 ≤ L)
    (hb : ∀ t : ℝ, 0 ≤ t → ((ball t).card:ℝ) ≤ D*t)
    (hi : mass F * mass E.D ≤ (2*D)^2) (hF : F ≠ 0)
    (hu : 8*(2*D)^2*(10*L)^2 ≤ width L)
    (hy : 0 ≤ y) (hj : Grouped s T y) :
    Short (E.B F T H r u) (fun _ => 1) snd (exp y) (width L) := by
  have hs : E.B F T H r u ⊆ T.sigma (E.right F) := filter_subset _ _
  apply Short.of_pointwise (C:=2*D) (h:=10*L) (by linarith) (one_le_exp hy) (by linarith) hu
  · have he : (E.B F T H r u).card ≤ T.card * 2 := by
      refine (card_le_card hs).trans ?_
      rw [card_sigma]
      simpa only [sum_const,smul_eq_mul] using sum_le_sum (s:=T)
        (fun j _ => show (E.right F j).card ≤ 2 from gens_card _)
    refine (Nat.cast_le (α:=ℝ)).mpr he |>.trans ?_
    push_cast
    linarith [hj.count hb]
  · exact fun _ _ => ⟨zero_le_one, by linarith⟩
  · intro i h
    obtain ⟨h₁,h₂⟩ := mem_sigma.mp (hs h)
    apply coords_bound _ (mul_nonneg (by linarith) (exp_pos _).le)
    rw [snd,mem_gens.mp h₂, mass_mul, mass_mul, mul_pow, mul_right_comm (mass F)]
    exact mul_le_mul hi (hj.size i.1 h₁) (mass_pos (hj.nz _ h₁)).le (sq_nonneg _)
  · exact (E.right_inj hF T).mono hs

end Bridge
end Irred30
end
end

section
-- Adapted for the field of discriminant -120 from andrewli06, ed5f9ad1f, HighPairs.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred30

open Real Residues

namespace Bridge

variable {C : Cl} (E : Bridge C) {H F : Idl} {s P J : Finset Idl}
    {U : Finset (Finset Idl)} {w : Idl → ℝ} {z : R} {x y L D : ℝ}

theorem class_sum (r : R) (hH : H ≠ 0) (hF : F ≠ 0)
    (hs : Primes s) (hc : Good s E.c) (hf : Avoid s F) (hz : Good s z)
    (hh : High U L) (he : ∀ t ∈ U, t ⊆ s)
    (hp : Grouped s P x) (hj : Grouped s J y)
    (hcls : ∀ j ∈ J, cl (F*j) = C) (hw : ∀ p ∈ P, 0 ≤ w p ∧ w p ≤ 10*L)
    (hx : L/3 ≤ x) (hy : L/3 ≤ y) (hm : 395/100*L ≤ x+y)
    (hd : 1 ≤ D) (hL : 1000 ≤ L)
    (hb : ∀ t : ℝ, 0 ≤ t → ((ball t).card:ℝ) ≤ D*t)
    (hi : mass E.I ≤ (2*D)^2) (ht : mass F * mass E.D ≤ (2*D)^2)
    (hu : 8*(2*D)^2*(10*L)^2 ≤ width L) (hd' : D ≤ width L) :
    (∑ t ∈ U, toll t * |pairs H r F P J w (Residues.test t z)|) ≤
        mass (E.modH H) * ((exp x)^2 * (exp y)^2 * loss L 1800) := by
  have := red_finite (E.mod_ne hH)
  let := Fintype.ofFinite (O ⧸ E.modH H)
  have h₁ := E.left_good hs hc hp
  have h₂ := E.right_good hs hc hf hj
  have h₃ := Good.mul hs hc hz
  let f (t : Finset Idl) (u : O ⧸ E.modH H) :=
    corr (E.A P H u) (E.B F J H r u) w (fun _ => 1) E.left (E.dual s z) t
  have hex (t : Finset Idl) (ht : t ∈ U) :
      pairs H r F P J w (Residues.test t z) = ∑ u, f t u :=
    E.factor hp.nz (fun j he => ⟨mul_ne_zero hF (hj.nz j he),hcls j he⟩)
      hs h₁ h₂ hc (he t ht) w r z
  rw [sum_congr rfl (show ∀ t ∈ U,
      toll t * |pairs H r F P J w (Residues.test t z)| = toll t * |∑ u, f t u| from
        fun t ht => by rw [hex t ht])]
  refine (sum_triangle U univ toll f (fun t _ => toll_nonneg t)).trans ?_
  have hbound (u : O ⧸ E.modH H) (_ : u ∈ univ) :
      (∑ t ∈ U, toll t * |f t u|) ≤ (exp x)^2 * (exp y)^2 * loss L 1800 := by
    have ha := E.left_short u hd hL hb hi hu (by linarith : 0 ≤ x) hp hw
    have hb' := E.right_short u r hd hL hb ht hF hu (by linarith : 0 ≤ y) hj
    have hg (i : Index) (h : i ∈ E.B F J H r u) : Good s (snd i) := by
      obtain ⟨a,b⟩ := mem_sigma.mp (mem_filter.mp h).1
      exact h₂ _ a _ b
    exact high_corr hh hL hd' hb hx hy hm
      (fun t h i hi => (h₁ i (mem_filter.mp hi).1).sub (he t h))
      (fun t h i hi => (hg i hi).sub (he t h))
      (fun t h i hi => (match_good hs (hg i hi) h₃).sub (he t h))
      (fun t h p hh i hi j hj => match_equal hs (hg i hi) (hg j hj) h₃ (he t h hh))
      ha hb'
  refine (sum_le_sum hbound).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card,red_card,mass]

theorem constants (F : Idl) :
    ∃ D : ℝ, 1 ≤ D ∧ (∀ t : ℝ, 0 ≤ t → ((ball t).card:ℝ) ≤ D*t) ∧
      mass E.I ≤ (2*D)^2 ∧ mass F * mass E.D ≤ (2*D)^2 := by
  obtain ⟨A,hA,h⟩ := ball_count
  let D := max A (max (mass E.I) (mass F * mass E.D))
  have h₀ : A ≤ D := le_max_left _ _
  have h₁ : mass E.I ≤ D := le_max_of_le_right (le_max_left _ _)
  have h₂ : mass F * mass E.D ≤ D := le_max_of_le_right (le_max_right _ _)
  have h₃ : D ≤ (2*D)^2 := by nlinarith
  exact ⟨D,hA.trans h₀, fun t ht => (h t ht).trans (mul_le_mul_of_nonneg_right h₀ ht),
    h₁.trans h₃,h₂.trans h₃⟩

theorem room (hD : 1 ≤ D) :
    ∀ᶠ L : ℝ in atTop, 1000 ≤ L ∧ 8*(2*D)^2*(10*L)^2 ≤ width L ∧ D ≤ width L := by
  filter_upwards [eventually_ge_atTop (4000:ℝ),eventually_ge_atTop D] with L hL ha
  have hl : 1 ≤ L := by linarith
  have hu : 0 < L := by linarith
  have h : L^5 ≤ width L := by
    rw [width,← exp_log (pow_pos hu 5),log_pow]
    exact exp_le_exp.mpr (by push_cast; linarith [log_nonneg hl])
  refine ⟨by linarith,le_trans ?_ h, ha.trans ((le_self_pow₀ hl (by decide)).trans h)⟩
  have h₁ : 8 * (2*D)^2 * (10*L)^2 ≤ 8 * (2*L)^2 * (10*L)^2 := by
    have : 0 < D := by linarith
    gcongr
  refine h₁.trans ?_
  linarith only [mul_le_mul_of_nonneg_right (show 3200 ≤ L by linarith) (by positivity : 0 ≤ L^4)]

end Bridge
end Irred30
end
end

section
-- Adapted for the field of discriminant -120 from andrewli06, ed5f9ad1f, AllClasses.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred30

open Real Residues

namespace Bridge

def Enough (F : Idl) (L : ℝ) : Prop :=
  ∀ C : Cl, ∃ D : ℝ, 1 ≤ D ∧ (∀ t : ℝ, 0 ≤ t → ((ball t).card:ℝ) ≤ D*t) ∧
    mass (bridge C).I ≤ (2*D)^2 ∧ mass F * mass (bridge C).D ≤ (2*D)^2 ∧
    8*(2*D)^2*(10*L)^2 ≤ width L ∧ D ≤ width L

theorem enough (F : Idl) : ∀ᶠ L in atTop, Enough F L := by
  unfold Enough
  apply eventually_all.mpr
  intro C
  obtain ⟨D,hD,hb,hi,ht⟩ := (bridge C).constants F
  filter_upwards [room hD] with L h
  exact ⟨D,hD,hb,hi,ht,h.2⟩

def mult (H : Idl) := ∑ C : Cl, mass ((bridge C).modH H)

def Base (B : ℝ) := 100000 ≤ B ∧ ∀ C : Cl, ell (prin (bridge C).c) ≤ B

theorem base : ∀ᶠ B : ℝ in atTop, Base B := by
  unfold Base
  exact (eventually_ge_atTop _).and (eventually_all.mpr fun C => eventually_ge_atTop _)

theorem Base.good {B : ℝ} (h : Base B) (L : ℝ) (C : Cl) : Good (band B L) (bridge C).c :=
  (Avoid.of_small (prin_nz (bridge C).ne)
    (fun _ hp => (h.2 C).trans_lt (mem_band.mp hp).2.1)).good

end Bridge

variable {P J : Finset Idl} {F H : Idl} {z r : R}
    {B L x y : ℝ} {U : Finset (Finset Idl)} {w : Idl → ℝ}

theorem class_split (H : Idl) (r : R) (F : Idl) (P J : Finset Idl)
    (w : Idl → ℝ) (f : R → ℝ) :
    pairs H r F P J w f =
      ∑ C : Cl, pairs H r F P (J.filter fun j => cl (F*j) = C) w f := by
  unfold pairs
  rw [sum_comm (s:=univ)]
  apply sum_congr rfl
  intro p _
  rw [← Finset.mul_sum]
  exact congrArg (w p * ·) (sum_fiberwise_of_maps_to
    (fun j _ => mem_univ (cl (F*j))) _).symm

def HReady (F H : Idl) (L : ℝ) := 1000 ≤ L ∧ Bridge.Enough F L ∧ Bridge.mult H ≤ L

theorem hready (F H : Idl) : ∀ᶠ L in atTop, HReady F H L :=
  (eventually_ge_atTop _).and ((Bridge.enough F).and (eventually_ge_atTop _))

theorem high_all (h : HReady F H L) (hB : Bridge.Base B) (hH : H ≠ 0) (hF : F ≠ 0)
    (hf : Avoid (band B L) F) (hz : Good (band B L) z)
    (hh : High U L) (he : ∀ t ∈ U, t ⊆ band B L) (r : R)
    (hp : Grouped (band B L) P x) (hj : Grouped (band B L) J y)
    (hw : ∀ p ∈ P, 0 ≤ w p ∧ w p ≤ 10*L)
    (hx : L/3 ≤ x) (hy : L/3 ≤ y) (hm : 395/100*L ≤ x+y) :
    (∑ t ∈ U, toll t * |pairs H r F P J w (Residues.test t z)|) ≤
      (exp x)^2 * (exp y)^2 * loss L 1799 := by
  let f (t : Finset Idl) (C : Cl) :=
    pairs H r F P (J.filter fun j => cl (F*j) = C) w (Residues.test t z)
  have h₁ (C : Cl) (_ : C ∈ univ) : (∑ t ∈ U, toll t * |f t C|) ≤
      mass ((bridge C).modH H) * (exp x^2 * exp y^2 * loss L 1800) := by
    obtain ⟨D,hd,hb,hi,ht,hu,hd'⟩ := h.2.1 C
    exact (bridge C).class_sum r hH hF (primes_band B L) (hB.good L C) hf hz
      hh he hp (hj.sub (filter_subset _ _)) (fun _ he => (mem_filter.mp he).2)
      hw hx hy hm hd h.1 hb hi ht hu hd'
  simp_rw [class_split H r F P J w]
  refine (sum_triangle U univ toll f (fun t _ => toll_nonneg t)).trans ((sum_le_sum h₁).trans ?_)
  rw [← Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_right h.2.2 (by have := loss_pos L 1800; positivity)).trans_eq ?_
  rw [mul_comm L,mul_assoc _ (loss L 1800),loss_rule L 1799 (by linarith [h.1])]

end Irred30
end
end

section
-- Adapted for the field of discriminant -120 from andrewli06, ed5f9ad1f, Resolving.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred30

open Residues
namespace Residues
variable {s : Finset Idl} {p Q H : Idl} {r z a : R}

theorem kernel_zero (_hs : Primes s) (hz : Good s z) (ha : ¬ Good s a) :
    kernel s z a = 0 := by
  unfold Good at ha
  push Not at ha
  obtain ⟨p,hp,he⟩ := ha
  exact prod_eq_zero hp ((centred_based p z (he.trans (map_zero _).symm)).trans
    (centred_zero (hz _ hp)))

theorem kernel_support (hs : Primes s) (hz : Good s z) (ha : kernel s z a ≠ 0) :
    IsUnit (red (md s) a) := product_unit hs (by_contra fun e => ha (kernel_zero hs hz e))

theorem kernel_small (hs : Primes s) (hz : Good s z) (a : R) : |kernel s z a| ≤ 1 := by
  by_cases ha : Good s a
  · rw [kernel,abs_prod]
    refine prod_le_one₀ (fun _ _ => abs_nonneg _) ?_
    intro p hp
    have hx : 2 ≤ mass p := by unfold mass;exact_mod_cast (show 2 ≤ _ from prime_norm (hs p hp))
    have hl := freq_pos (hs p hp)
    have hu : freq p ≤ 1 := inv_le_one_of_one_le₀ (by linarith : 1 ≤ mass p - 1)
    rw [centred_at (ha _ hp),abs_le]
    split <;> constructor <;> linarith
  rw [kernel_zero hs hz ha,abs_zero]
  exact zero_le_one

theorem kernel_null (hs : Primes s) (hne : s.Nonempty) (z : R)
    [Fintype (O ⧸ md s)] :
    ∑ u : O ⧸ md s, kernel s z (rep _ u) = 0 := by
  apply mul_left_cancel₀ (invN_pos hs.nz).ne'
  rw [mul_zero,← mean_eq hs.nz]
  unfold kernel
  rw [prod_means hs _ (fun p _ => centred_based p z)]
  obtain ⟨p,h⟩ := hne
  exact prod_eq_zero h (centred_mean (hs p h) z)

theorem join_exists (hc : IsCoprime H Q) (r : R) (u : O ⧸ Q) :
    ∃ w : R, ∀ a, red (H*Q) a = red (H*Q) w ↔ red H a = red H r ∧ red Q a = u := by
  obtain ⟨v,h⟩ := crt hc (red H r) u
  obtain ⟨w,hw⟩ := red_surj _ v
  exact ⟨w,by rw [hw];exact h⟩

def merge (hc : IsCoprime H Q) (r : R) (u : O ⧸ Q) : R := (join_exists hc r u).choose

theorem merge_iff (hc : IsCoprime H Q) (r : R) (u : O ⧸ Q) (a : R) :
    red (H*Q) a = red (H*Q) (merge hc r u) ↔ red H a = red H r ∧ red Q a = u :=
  (join_exists hc r u).choose_spec a

theorem merge_ok (hc : IsCoprime H Q) (r : R) (u : O ⧸ Q) :
    red H (merge hc r u) = red H r ∧ red Q (merge hc r u) = u :=
  (merge_iff hc r u _).mp rfl

theorem resolve (hc : IsCoprime H (md s)) (r z : R) (I : Idl)
    [Fintype (O ⧸ md s)] :
    inClass H r I (kernel s z) =
      ∑ u : O ⧸ md s, kernel s z (rep _ u) *
        inClass (H*md s) (merge hc r u) I (fun _ => 1) := by
  unfold inClass
  simp only [Finset.mul_sum]
  rw [sum_comm (s:=univ)]
  apply sum_congr rfl
  intro a ha
  rw [sum_eq_single_of_mem (red (md s) a) (mem_univ _)]
  · simp only [merge_iff, and_true, (kernel_based s z (red_rep (md s) (red (md s) a))),
      mul_ite,mul_one,mul_zero]
  · intro u _ hu
    rw [ite_eq_right (fun he => hu ((merge_iff hc r u a).mp he).2.symm),mul_zero]

end Residues
end Irred30
end
end

section
-- Adapted for the field of discriminant -120 from andrewli06, ed5f9ad1f, Cancellation.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred30

open Residues Real MaynardFiniteRay

namespace Channel

variable {s t : Finset Idl} {F D J : Idl} {r z : R} {L m B : ℝ} {n : ℕ}

def centre (F D : Idl) (r z : R) (J : Idl) (L m : ℝ) (s : Finset Idl) :=
  ∑ p ∈ band L m, ell p * inClass (F*D) r (p*(F*J)) (Residues.test s z)

theorem centre_eq (hc : IsCoprime (F*D) (md s))
    (hs : Primes s) (hf : Avoid s F) (hj : Avoid s J)
    (hp : ∀ p ∈ band L m, Avoid s p) (r z : R)
    [Fintype (O ⧸ md s)] :
    centre F D r z J L m s =
      ∑ u : O ⧸ md s, kernel s z (rep _ u) * window F (D*md s) (merge hc r u) J L m := by
  rw [centre]
  simp only [window,Finset.mul_sum]
  rw [sum_comm (s:=univ)]
  apply sum_congr rfl
  intro p h
  have he : inClass (F*D) r (p*(F*J)) (Residues.test s z) =
      inClass (F*D) r (p*(F*J)) (kernel s z) := by
    apply sum_congr rfl
    intro a ha
    have hg := Avoid.mul hs (hp _ h) (Avoid.mul hs hf hj)
    rw [← mem_gens.mp ha] at hg
    rw [test_unit hs hg.good]
  rw [he,resolve hc,Finset.mul_sum]
  apply sum_congr rfl
  intro u _
  rw [mul_left_comm, mul_assoc F D]

theorem cancellation (h : Channel F D r) (hs : Primes s) (hn : s.Nonempty)
    (hc : IsCoprime (F*D) (md s)) (hf : Avoid s F)
    (hj : IsCoprime J (D*md s)) (hj' : J ≠ 0) (ht : Avoid s J)
    (hp : ∀ p ∈ band L m, Avoid s p) (hz : Good s z)
    (ha : Accurate L n B) (hd : mass (D*md s) ≤ exp (B * log L)) (hm : L ≤ m) :
    |centre F D r z J L m s| ≤ mass (md s) * (exp m * loss L n) := by
  have := red_finite hs.nz
  let := Fintype.ofFinite (O ⧸ md s)
  let v := residueDensity (D*md s) * (exp m - exp L)
  let W (u : O ⧸ md s) := window F (D*md s) (merge hc r u) J L m
  let K (u : O ⧸ md s) := kernel s z (rep _ u)
  have hzero : ∑ u, K u = 0 := kernel_null hs hn z
  have he : centre F D r z J L m s = ∑ u, K u * (W u - v) := by
    simp only [mul_sub,sum_sub_distrib,← Finset.sum_mul,hzero,zero_mul,sub_zero]
    exact centre_eq hc hs hf ht hp r z
  have hbound (u : O ⧸ md s) (_ : u ∈ univ) :
      |K u * (W u-v)| ≤ exp m * loss L n := by
    by_cases eq : K u = 0
    · rw [eq,zero_mul,abs_zero]
      exact mul_nonneg (exp_pos _).le (loss_pos _ _).le
    obtain ⟨h₁,h₂⟩ := merge_ok hc r u
    have hu : IsUnit (red (md s) (merge hc r u)) := by
      rw [h₂]
      simpa only [red_rep] using kernel_support hs hz (a:=rep _ u) eq
    have hw : |W u-v| ≤ exp m * loss L n :=
      ha m hm (h.lift hs.nz h₁ hu) hd hj' hj
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (kernel_small hs hz _)).trans hw
  rw [he]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hbound).trans_eq ?_)
  rw [sum_const,card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card,red_card,mass]

end Channel
end Irred30
end
end

section
-- Adapted for the field of discriminant -120 from andrewli06, ed5f9ad1f, Low.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred30

open Real Residues

def Below (B : ℝ) (I : Idl) := ∀ p : Idl, Prime p → p ∣ I → ell p ≤ B

variable {I J F D : Idl} {r z : R} {B L m y : ℝ} {s : Finset Idl}

theorem Below.sub (hi : Below B I) (h : J ∣ I) : Below B J :=
  fun p hp hd => hi p hp (hd.trans h)

theorem Below.absent (hi : Below B I) (h : s ⊆ band B L) : Avoid s I :=
  fun p hp hd => (mem_band.mp (h hp)).2.1.not_ge (hi p (mem_band.mp (h hp)).1 hd)

theorem Below.coprime (hi : Below B I) (hj : Rough L J) (hl : B ≤ L) : IsCoprime J I :=
  coprime_test hj.1 fun p hp h₁ h₂ => (hj.2 p hp h₁).not_ge ((hi p hp h₂).trans hl)

theorem avoid_coprime (hi : I ≠ 0) (hs : Primes s) (hh : Avoid s I) :
    IsCoprime I (md s) :=
  coprime_test hi fun p hp hd he => hh p ((hs.mem hp).mp he) hd

theorem band_rough {p : Idl} (hp : p ∈ band L m) : Rough L p := by
  obtain ⟨hq,h,_⟩ := mem_band.mp hp
  refine ⟨hq.ne_zero,fun q ht hd => ?_⟩
  rwa [associated_iff_eq.mp ((ht.dvd_prime_iff_associated hq).mp hd)]

namespace Channel

def LowReady (D : Idl) (L : ℝ) :=
  1000 ≤ L ∧ mass D ≤ L ∧ Accurate L 4000000 1000001 ∧
    ∀ t : ℝ, 0 ≤ t → ((ball t).card:ℝ) ≤ L*t

theorem low_ready (D : Idl) : ∀ᶠ L in atTop, LowReady D L := by
  obtain ⟨C,hc,hh⟩ := ball_count
  filter_upwards [eventually_ge_atTop (1000:ℝ),eventually_ge_atTop (mass D),
    accurate 4000000 (by norm_num : (0:ℝ) ≤ 1000001),eventually_ge_atTop C] with L h₁ h₂ h₃ h₄
  exact ⟨h₁,h₂,h₃,fun t ht => (hh t ht).trans (mul_le_mul_of_nonneg_right h₄ ht)⟩

theorem tiny (h : Channel F D r) (ha : LowReady D L) (hb : B ≤ L)
    (hc : Below B (F*D)) (hz : Good (band B L) z)
    (hj : Rough L J) (hm : L ≤ m) (hs : s ⊆ band B L) (hn : s.Nonempty)
    (ht : ell (md s) ≤ threshold L) :
    |centre F D r z J L m s| ≤ exp (threshold L) * (exp m * loss L 4000000) := by
  have hp := (primes_band B L).sub hs
  have hq := (ell_le hp.nz).mp ht
  have h₁ : Avoid s J := fun q hq => avoid_of_rough hj q (hs hq)
  have h₂ : IsCoprime J (D * md s) :=
    ((hc.sub (dvd_mul_left D F)).coprime hj hb).mul_right (avoid_coprime hj.1 hp h₁)
  have h₃ : mass (D*md s) ≤ exp (1000001 * log L) := by
    have hL : 0 < L := by linarith [ha.1]
    rw [mass_mul]
    refine (mul_le_mul ha.2.1 hq (mass_pos hp.nz).le hL.le).trans_eq ?_
    conv_lhs => lhs; rw [← exp_log hL]
    rw [← exp_add,threshold]
    congr 1;ring
  have h₄ : ∀ p ∈ band L m, Avoid s p :=
    fun p he q hq => avoid_of_rough (band_rough he) q (hs hq)
  exact (cancellation h hp hn (avoid_coprime h.full hp (hc.absent hs))
    ((hc.sub (dvd_mul_right ..)).absent hs) h₂ hj.1 h₁ h₄ (hz.sub hs) ha.2.2.1 h₃ hm).trans
    (mul_le_mul_of_nonneg_right hq (mul_nonneg (exp_pos _).le (loss_pos _ _).le))

theorem decomposed (F D : Idl) (r z : R) (T : Finset Idl) (L m : ℝ) (s : Finset Idl) :
    pairs (F*D) r F (band L m) T ell (Residues.test s z) =
      ∑ j ∈ T, centre F D r z j L m s := by
  simp only [pairs,centre,Finset.mul_sum]
  rw [sum_comm]

end Channel
end Irred30
end
end

section
-- Adapted for the field of discriminant -120 from andrewli06, ed5f9ad1f, LowPairs.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred30

open Real Residues
namespace Channel
variable {F D : Idl} {r z : R} {B L n m : ℝ} {T : Finset Idl} {U : Finset (Finset Idl)}

theorem low_clean (hL : 1 ≤ L) (m n : ℝ) :
    L * exp (threshold L) *
      (exp (threshold L) * (L * exp n * (exp (threshold L) * (exp m * loss L 4000000)))) ≤
      exp m * exp n * loss L 1799 := by
  have hp : 0 < L := zero_lt_one.trans_le hL
  have ha : L * exp (threshold L) *
      (exp (threshold L) * (L * exp (threshold L) * loss L 4000000)) = loss L 999998 := by
    unfold threshold loss
    conv_lhs => rw [← exp_log hp]
    simp only [log_exp,← exp_add]
    congr 1; push_cast;ring
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (loss_anti hL (by decide : 1799 ≤ 999998))
    (mul_pos (exp_pos m) (exp_pos n)).le)
  rw [← ha]
  exact le_of_eq (by ring)

theorem low_all (h : Channel F D r) (ha : LowReady D L) (hb : B ≤ L) (hB : Bridge.Base B)
    (hc : Below B (F*D)) (hz : Good (band B L) z)
    (hj : ∀ j ∈ T, Rough L j) (ht : ∀ j ∈ T, mass j ≤ exp n)
    (hm : L ≤ m)
    (hs : ∀ s ∈ U, s ⊆ band B L) (hn : ∀ s ∈ U, s.Nonempty)
    (hh : ∀ s ∈ U, ell (md s) ≤ threshold L) :
    (∑ s ∈ U, toll s * |pairs (F*D) r F (band L m) T ell (Residues.test s z)|) ≤
      exp m * exp n * loss L 1799 := by
  have hL : 1 ≤ L := by linarith [ha.1]
  have hp (s) (he : s ∈ U) := (primes_band B L).sub (hs s he)
  have hu : (U.card:ℝ) ≤ L * exp (threshold L) := by
    refine le_trans ?_ (ha.2.2.2 _ (exp_pos _).le)
    apply Nat.cast_le.mpr
    exact card_le_card_of_injOn md (fun s he => (mem_ball (exp_pos _).le).mpr
        ⟨(hp s he).nz,(ell_le (hp s he).nz).mp (hh s he)⟩)
      (fun s he t he' => md_inj (hp s he) (hp t he'))
  have hjc : (T.card:ℝ) ≤ L * exp n := by
    refine le_trans ?_ (ha.2.2.2 _ (exp_pos _).le)
    exact Nat.cast_le.mpr (card_le_card (fun j he => (mem_ball (exp_pos _).le).mpr
      ⟨(hj j he).1,ht j he⟩))
  have hp₁ (s) (he : s ∈ U) : toll s ≤ exp (threshold L) := by
    have he' (p) (h : p ∈ s) : 100000 ≤ ell p :=
      hB.1.trans (mem_band.mp (hs s he h)).2.1.le
    exact (toll_le (hp s he) he').trans (exp_le_exp.mpr
      (by linarith [ell_nonneg (hp s he).nz,hh s he]))
  let cost := exp (threshold L) * (exp m * loss L 4000000)
  have hc₀ : 0 ≤ cost := mul_nonneg (exp_pos _).le (mul_nonneg (exp_pos _).le (loss_pos _ _).le)
  have h₁ (s) (he : s ∈ U) :
      toll s * |pairs (F*D) r F (band L m) T ell (Residues.test s z)| ≤
        exp (threshold L) * (L * exp n * cost) := by
    rw [decomposed]
    refine mul_le_mul (hp₁ s he) ?_ (abs_nonneg _) (exp_pos _).le
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have h₂ := sum_le_sum (s:=T) (fun j he' =>
      tiny h ha hb hc hz (hj j he') hm (hs s he) (hn s he) (hh s he))
    rw [sum_const,nsmul_eq_mul] at h₂
    exact h₂.trans (mul_le_mul_of_nonneg_right hjc hc₀)
  refine (sum_le_sum h₁).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hu (by have := zero_lt_one.trans_le hL; positivity)).trans
    (low_clean hL m n)

end Channel
end Irred30
end
end

section
-- Adapted for the field of discriminant -120 from andrewli06, ed5f9ad1f, Switched.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred30

open Real Residues

namespace Channel

def Ready (F D : Idl) (L : ℝ) : Prop :=
  HReady F (F*D) L ∧ LowReady D L

theorem ready (F D : Idl) : ∀ᶠ L in atTop, Ready F D L :=
  (hready _ _).and (low_ready _)

variable {F D : Idl} {r z : R} {B L n m : ℝ} {T : Finset Idl} {U : Finset (Finset Idl)}

theorem upper (h : Channel F D r) (ha : Ready F D L) (_hb : B ≤ L) (hB : Bridge.Base B)
    (hc : Below B (F*D)) (hz : Good (band B L) z)
    (hj : ∀ j ∈ T, Rough L j) (ht : ∀ j ∈ T, mass j ≤ exp n)
    (hm : L ≤ m) (hm' : m ≤ 10*L) (hn : L ≤ n) (hx : 790/100*L ≤ m+n)
    (hs : ∀ s ∈ U, s ⊆ band B L) (hh : High U L) :
    (∑ s ∈ U, toll s * |pairs (F*D) r F (band L m) T ell (Residues.test s z)|) ≤
      exp m * exp n * loss L 1799 := by
  have hL := ha.1.1
  have gp : Grouped (band B L) (band L m) (m/2) := by
    refine ⟨fun _ hp => (band_rough hp).1,fun _ hp => avoid_of_rough (band_rough hp),?_⟩
    intro p hp
    rw [sq,← exp_add,add_halves]
    exact (ell_le (band_rough hp).1).mp (mem_band.mp hp).2.2
  have gj : Grouped (band B L) T (n/2) := by
    refine ⟨fun _ h => (hj _ h).1,fun _ h => avoid_of_rough (hj _ h),?_⟩
    intro j h
    rw [sq,← exp_add,add_halves]
    exact ht j h
  have hw (p) (hp : p ∈ band L m) : 0 ≤ ell p ∧ ell p ≤ 10*L :=
    ⟨ell_nonneg (band_rough hp).1, (mem_band.mp hp).2.2.trans hm'⟩
  have hf := (hc.sub (dvd_mul_right F D)).absent (Subset.rfl : band B L ⊆ band B L)
  have hh' := high_all ha.1 hB h.full h.fixed hf hz hh hs r gp gj hw
    (by linarith) (by linarith) (by linarith)
  rwa [sq,sq,← exp_add,← exp_add (n/2),add_halves,add_halves] at hh'

theorem switched (h : Channel F D r) (ha : Ready F D L) (hb : B ≤ L) (hB : Bridge.Base B)
    (hc : Below B (F*D)) (hz : Good (band B L) z)
    (hj : ∀ j ∈ T, Rough L j) (ht : ∀ j ∈ T, mass j ≤ exp n)
    (hm : L ≤ m) (hm' : m ≤ 10*L) (hn : L ≤ n) (hx : 790/100*L ≤ m+n)
    (hs : ∀ s ∈ U, s ⊆ band B L)
    (he : ∀ s ∈ U, s.Nonempty)
    (htop : ∀ s ∈ U, ell (md s) ≤ 393/100*L) :
    (∑ s ∈ U, toll s * |pairs (F*D) r F (band L m) T ell (Residues.test s z)|) ≤
      exp m * exp n * loss L 1798 := by
  let small (s : Finset Idl) := ell (md s) ≤ threshold L
  have hsub := filter_subset small U
  have hsub' := filter_subset (fun s => ¬ small s) U
  have lo := low_all h ha.2 hb hB hc hz hj ht hm (fun s e => hs s (hsub e))
    (fun s e => he s (hsub e)) (fun s e => (mem_filter.mp e).2)
  have hh : High (U.filter fun s => ¬ small s) L :=
    ⟨fun s e => (primes_band B L).sub (hs s (hsub' e)),
      fun s e => (lt_of_not_ge (mem_filter.mp e).2).le,
      fun s e => htop s (hsub' e),
      fun s e p hp => hB.1.trans (mem_band.mp (hs s (hsub' e) hp)).2.1.le⟩
  have hi := upper h ha hb hB hc hz hj ht hm hm' hn hx (fun s e => hs s (hsub' e)) hh
  rw [← sum_filter_add_sum_filter_not U small]
  exact (add_le_add lo hi).trans (loss_pair (by linarith [ha.1.1]) (by positivity) 1798)

def law (F D : Idl) (r : R) (T : Finset Idl) (L m : ℝ) : Weight R where
  val := {
    toFun := pairs (F*D) r F (band L m) T ell
    map_add' := by
      intro f g
      have eq (p : Prop) [Decidable p] (a b : ℝ) :
          (if p then a+b else 0) = (if p then a else 0) + (if p then b else 0) := by
        split <;> simp
      simp only [pairs,inClass,Pi.add_apply,eq,sum_add_distrib,mul_add]
    map_smul' := by
      intro c f
      simp only [pairs,inClass,Pi.smul_apply,RingHom.id_apply,smul_eq_mul,← mul_ite_zero,
        ← Finset.mul_sum]
      rw [Finset.mul_sum _ _ c]
      exact sum_congr rfl fun _ _ => mul_left_comm .. }
  pos := by
    intro f hf
    exact sum_nonneg fun p hp => mul_nonneg (ell_nonneg (band_rough hp).1)
      (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split;exact hf _;exact le_rfl)

end Channel
end Irred30
end
end
