import Mathlib
import Conjectures.Goldbach.AntoImagZnegThirtythreeAllplaneIrreducibleConjecture.Uniform
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.N23Count

section
-- Adapted for the field of discriminant -132 from andrewli06, ed5f9ad1f, Kernel.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred33

namespace Residues

def freq (p : Idl) : ℝ := (mass p - 1)⁻¹

def spike (p : Idl) (y x : R) : ℝ := if red p x = red p y then 1 else 0

def centred (p : Idl) (y x : R) : ℝ := spike p y x - freq p * (1 - spike p 0 x)

variable {p : Idl} {x y : R} {f : R → ℝ}

theorem freq_pos (hp : Prime p) : 0 < freq p := inv_pos.mpr (sub_pos.mpr (prime_mass hp))

theorem spike_based (p : Idl) (y : R) : Based p (spike p y) :=
  fun _ _ h => by simp only [spike,h]

theorem centred_based (p : Idl) (y : R) : Based p (centred p y) :=
  fun _ _ h => by simp only [centred,spike,h]

theorem centred_at (hx : red p x ≠ 0) (y : R) :
    centred p y x = (if red p x = red p y then 1 else 0) - freq p := by
  simp [centred,spike,hx]

theorem centred_zero (hy : red p y ≠ 0) : centred p y 0 = 0 := by
  simp [centred,spike,Ne.symm hy]

theorem spike_eval (hp : p ≠ 0) (hf : Based p f) (y : R) :
    mean p (fun x => spike p y x * f x) = invN p * f y := by
  have := red_finite hp
  let := Fintype.ofFinite (O ⧸ p)
  rw [mean_eq hp]
  simp only [spike,red_rep,ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,ite_true]
  rw [hf (red_rep p (red p y))]

theorem spike_mean (hp : p ≠ 0) (y : R) : mean p (spike p y) = invN p := by
  simpa only [mul_one] using spike_eval hp (f:=fun _ => 1) (fun _ _ _ => rfl) y

theorem centred_mean (hp : Prime p) (y : R) : mean p (centred p y) = 0 := by
  change mean p (fun x => spike p y x - freq p * (1 - spike p 0 x)) = _
  rw [(mean p).sub,(mean p).mul,(mean p).sub,spike_mean hp.ne_zero,
    spike_mean hp.ne_zero,mean_const hp.ne_zero]
  have h₁ := (sub_pos.mpr (prime_mass hp)).ne'
  have h₂ := (mass_pos hp.ne_zero).ne'
  unfold invN freq
  field_simp
  ring

theorem centred_pair (hp : Prime p) (hy : red p y ≠ 0) (x : R) :
    mean p (fun a => centred p x a * centred p y a) = invN p * centred p y x := by
  have hm (a : R) : centred p x a * centred p y a =
      spike p x a * centred p y a - freq p * (centred p y a - spike p 0 a * centred p y a) := by
    unfold centred
    ring
  simp only [hm,(mean p).sub,(mean p).mul,spike_eval hp.ne_zero (centred_based p y),
    centred_mean hp,centred_zero hy,mul_zero,sub_zero]

def md (s : Finset Idl) := ∏ p ∈ s, p
def kernel (s : Finset Idl) (y x : R) : ℝ := ∏ p ∈ s, centred p y x
def Good (s : Finset Idl) (y : R) : Prop := ∀ p ∈ s, red p y ≠ 0
def Primes (s : Finset Idl) : Prop := ∀ p ∈ s, Prime p

variable {s t : Finset Idl}

theorem Primes.sub (hs : Primes s) (ht : t ⊆ s) : Primes t := fun p h => hs p (ht h)
theorem Good.sub (hs : Good s y) (ht : t ⊆ s) : Good t y := fun p h => hs p (ht h)
theorem Primes.union (hs : Primes s) (ht : Primes t) : Primes (s ∪ t) :=
  fun p h => (mem_union.mp h).elim (hs p) (ht p)

theorem Primes.nz (hs : Primes s) : md s ≠ 0 :=
  prod_ne_zero_iff.mpr fun p hp => (hs p hp).ne_zero

theorem md_mono (hs : s ⊆ t) : md s ∣ md t := prod_dvd_prod_of_subset s t id hs

theorem kernel_based (s : Finset Idl) (y : R) : Based (md s) (kernel s y) := by
  intro x z e
  apply prod_congr rfl
  intro p hp
  exact (centred_based p y).lift (dvd_prod_of_mem id hp) e

theorem prod_means (hs : Primes s) (f : Idl → R → ℝ)
    (hf : ∀ p ∈ s, Based p (f p)) :
    mean (md s) (fun x => ∏ p ∈ s, f p x) = ∏ p ∈ s, mean p (f p) := by
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty,md,mean_const one_ne_zero]
  | @insert p s hp ih =>
    have ht := hs.sub (subset_insert p s)
    have hq := hs p (mem_insert_self _ _)
    have he : IsCoprime p (md s) :=
      IsCoprime.prod_right fun q h => coprime_distinct hq (ht q h) (by rintro rfl; exact hp h)
    have hb : Based (md s) (fun x => ∏ q ∈ s, f q x) := by
      intro x z e
      exact prod_congr rfl fun q h => (hf q (mem_insert_of_mem h)).lift (dvd_prod_of_mem id h) e
    rw [show md (insert p s) = p * md s from prod_insert hp]
    simp only [prod_insert hp]
    rw [mean_prod hq.ne_zero ht.nz he (hf p (mem_insert_self _ _)) hb,
      ih ht (fun q h => hf q (mem_insert_of_mem h))]

theorem kernel_pair (hs : Primes s) (hy : Good s y) (x : R) :
    mean (md s) (fun a => kernel s x a * kernel s y a) =
      invN (md s) * kernel s y x := by
  unfold kernel
  simp only [← prod_mul_distrib]
  rw [prod_means hs _ (fun p _ => (centred_based p x).mul (centred_based p y))]
  rw [prod_congr rfl (fun p hp => centred_pair (hs p hp) (hy p hp) x),prod_mul_distrib]
  simp only [md,invN,mass_prod,prod_inv_distrib]

end Residues
end Irred33
end
end

section
-- Adapted for the field of discriminant -132 from andrewli06, ed5f9ad1f, Smoothing.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred33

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
  unfold Irred33.Residues.step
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
end Irred33
end
end

section
-- Adapted for the field of discriminant -132 from andrewli06, ed5f9ad1f, Averaging.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred33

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
end Irred33
end
end

section
-- Adapted for the field of discriminant -132 from andrewli06, ed5f9ad1f, Frame.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred33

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
end Irred33
end
end

section
-- Adapted for the field of discriminant -132 from andrewli06, ed5f9ad1f, Packets.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred33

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
end Irred33
end
end

section
-- Adapted for the field of discriminant -132 from andrewli06, ed5f9ad1f, Bessel.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred33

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
end Irred33
end
end

section
-- Adapted for the field of discriminant -132 from andrewli06, ed5f9ad1f, Bilinear.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred33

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
end Irred33
end
end

section
-- Adapted for the field of discriminant -132 from andrewli06, ed5f9ad1f, Scale.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred33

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
end Irred33
end
end

section
-- Adapted for the field of discriminant -132 from andrewli06, ed5f9ad1f, Block.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred33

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
end Irred33
end
end

section
-- Adapted for the field of discriminant -132 from andrewli06, ed5f9ad1f, Conductor.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred33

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
end Irred33
end
end

section
-- Adapted for the field of discriminant -132 from andrewli06, ed5f9ad1f, High.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred33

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
end Irred33
end
end
