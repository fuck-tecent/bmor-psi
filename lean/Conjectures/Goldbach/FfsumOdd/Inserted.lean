import Conjectures.Goldbach.FfsumOdd.Supply

/-!
Adapted for arbitrary finite fields of odd order from
Conjectures.Goldbach.FfsumMass.FFInserted in CGandGameEngineLearner/goldbach-proofs,
commit 275fa8c, under the Apache License, Version 2.0.
The analytic argument follows Sihan Chen,
Critical polynomials and factorization patterns,
https://hexagonmath.org/2612.01695v1, CC BY 4.0.
-/

open OddCarrier
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]


section FFProjectionMean

/-!
Local density in every projection cell of a nonexceptional row.
The selection is a real indicator, and its local average is the
real part of the truncated Fourier expansion.
-/

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Pick

open Critical

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ι → ℕ}
    {u v s r h j i a H U y : ℕ} {B E F J I P M : Poly}
variable {m n : ℕ} {A C x : Poly}

theorem row_move (he : monicAt v E) (hm : monicAt h C)
    (hl : v+m ≤ h) (hx : x ∈ vectors m) : monicAt h (C-E*x) := by
  have hd : (E*x).degree < h := (small_mul_iff he.1.ne_zero
    (by rw [he.2]; omega : E.natDegree ≤ h)).mpr
    ((mem_vectors.mp hx).trans_le (by rw [he.2]; exact_mod_cast (show m ≤ h-v by omega)))
  rw [sub_eq_add_neg]
  exact monicAt_add hm (by rw [degree_neg]; exact hd)

def localDensity (E J C I : Poly) (a m n s : ℕ) (D : ι → ℕ) (x : Poly) : ℝ :=
  (wave (keptModes m I n) (combined m (directions s D) (signal E J C a)) x).re

theorem proj_identity (he : monicAt v E) (hc : IsCoprime E I)
    (hm : monicAt h C) (hl : v+m ≤ h) (hx : x ∈ vectors m) (hn : n ≤ m)
    (ht : j+v+n=h) (hf : IsCoprime E F) (hj : IsCoprime E J) (ha : E*A+J*C=F)
    (D : ι → ℕ) (s a : ℕ) :
    ((shifts I n).card:ℝ)*localDensity E J C I a m n s D x =
      ((∑ P ∈ primes s, choices E J F P D a h (digits I j (C-E*x)):ℕ):ℝ) := by
  have H := probe_projection (directions s D) (signal E J C a) hx hn I
  rw [signal_mass (j := j) he.1 hc (row_move he hm hl hx) (by rw [he.2]; exact ht) hf hj ha] at H
  simpa only [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero,localDensity]
    using congrArg Complex.re H.symm

theorem Panel.density (p : Panel D u v s r h j i H U y)
    (he : monicAt v E) (hr : rough y E) (hk : monicAt u J) (hj : rough y J)
    (hej : IsCoprime E J) (hi : monicAt i I) (hm : monicAt h C)
    (hl : v+m ≤ h) (hx : x ∈ vectors m) (hn : n ≤ m) (ht : j+v+n=h)
    (hf : IsCoprime E F) (ha : E*A+J*C=F)
    (hh : J ∉ rare E F I D a h j H U u s) :
    (U:ℝ)*(directions s D).card ≤ 16*H*localDensity E J C I a m n s D x := by
  have hs : i ≤ n := by have := p.space; omega
  have hc := rough_small hr hi.1 (hi.2.le.trans p.small)
  have h₀ := p.average he hr hk hj hej hi (digits I j (C-E*x)) hh
  have h₁ := proj_identity he hc hm hl hx hn ht hf hej ha D s a
  rw [shifts_card hi.1.ne_zero (by rw [hi.2]; exact hs),hi.2] at h₁
  rw [show h-j-i-v = n-i by omega] at h₀
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < ((𝓺^(n-i):ℕ):ℝ))).mp
  rw [directions,card_product,mul_left_comm _ (16*(H:ℝ)),h₁,← mul_assoc _ (U:ℝ),
    mul_comm _ (U:ℝ)]
  exact_mod_cast h₀

end Pick

end
end OddGoldbach

end FFProjectionMean

section FFRecovered

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Pick
open Critical

variable {m n : ℕ} {I : Poly} {T : Finset Frequency}
  {H F : Poly → ℂ} {R L : ℝ}

theorem phase_mul (f g : Frequency) (x : Poly) :
    phase f x * phase g x = phase (f+g) x := by
  simp only [phase,LinearMap.add_apply,AddChar.map_add_eq_mul]

theorem wave_shift (b : Frequency → ℂ) {t : Poly} (ht : t ∈ shifts I n) (m : ℕ) (x : Poly) :
    wave (keptModes m I n) b (x+t) = wave (keptModes m I n) b x := by
  obtain ⟨hv,hd⟩ := mem_filter.mp ht
  refine sum_congr rfl fun f hf => ?_
  rw [phase_add,phase_one f t ((mem_filter.mp hf).2 t hv hd),mul_one]

def periodicOn (H : Poly → ℂ) (m n : ℕ) (I : Poly) : Prop :=
  ∀ t ∈ shifts I n, ∀ x ∈ vectors m, H (x+t) = H x

theorem restore_expansion (hn : n ≤ m) (hh : periodicOn H m n I)
    {x : Poly} (hx : x ∈ vectors m) :
    wave (keptModes m I n) (Critical.fourier m H) x = H x := by
  refine Eq.trans ?_ (inversion H hx)
  apply sum_subset (filter_subset _ _)
  intro f hf h
  have hn' : ¬ Through n I f := fun he => h (mem_filter.mpr ⟨hf,he⟩)
  unfold Through at hn'
  push Not at hn'
  obtain ⟨t,ht,hd,hne⟩ := hn'
  have ht' : t ∈ vectors m :=
    mem_vectors.mpr ((mem_vectors.mp ht).trans_le (by exact_mod_cast hn))
  rw [fourier_zero ht' hne (fun b => hh (b • t) (mem_filter.mpr ⟨vector_scale ht b,scale_dvd hd b⟩)),zero_mul]

theorem fourier_bound (hb : ∀ x ∈ vectors m, ‖H x‖ ≤ L) (f : Frequency) : ‖Critical.fourier m H f‖ ≤ L := by
  rw [Critical.fourier,norm_div,norm_pow,Complex.norm_natCast]
  refine (div_le_iff₀ (by positivity)).mpr ((norm_sum_le _ _).trans ?_)
  have he : L*(𝓺:ℝ)^m = (∑ _x ∈ vectors m, L) := by
    rw [sum_const,nsmul_eq_mul,card_vectors,Nat.cast_pow,mul_comm]
  rw [he]
  refine sum_le_sum fun x hx => ?_
  rw [norm_mul,Complex.norm_conj,phase_norm,mul_one]
  exact hb x hx

theorem restore_bound (hn : n ≤ m) (hh : periodicOn H m n I)
    (hb : ∀ x ∈ vectors m, ‖H x‖ ≤ L) (hl : 0 ≤ L)
    (hf : ∀ f : Frequency, ‖∑ x ∈ vectors m, F x*phase f x‖ ≤ R)
    (g : Frequency) :
    ‖∑ x ∈ vectors m, H x * F x * phase g x‖ ≤
      (keptModes m I n).card * (L*R) := by
  have he : ∑ x ∈ vectors m, H x * F x * phase g x =
      ∑ f ∈ keptModes m I n, Critical.fourier m H f * ∑ x ∈ vectors m, F x * phase (f+g) x := by
    simp_rw [mul_sum]
    rw [sum_comm (s := keptModes m I n)]
    refine sum_congr rfl fun x hx => ?_
    rw [← restore_expansion hn hh hx,wave,sum_mul,sum_mul]
    refine sum_congr rfl fun f _ => ?_
    rw [← phase_mul]
    ring
  rw [he,← nsmul_eq_mul,← sum_const]
  refine (norm_sum_le _ _).trans (sum_le_sum fun f _ => ?_)
  rw [norm_mul]
  exact mul_le_mul (fourier_bound hb f) (hf (f+g)) (norm_nonneg _) hl

end Pick

end
end OddGoldbach

end FFRecovered

section FFInverse

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Pick

open Critical

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ι → ℕ}
    {u v s r h j i a H U y : ℕ} {B E F J I P M : Poly}
variable {m n : ℕ} {A C : Poly} {L : ℝ}

def projectionValue (E J C I : Poly) (a m n s : ℕ) (D : ι → ℕ) (x : Poly) : ℂ :=
  wave (keptModes m I n) (combined m (directions s D) (signal E J C a)) x

def restore (E J C I : Poly) (a m n s : ℕ) (D : ι → ℕ) (x : Poly) : ℂ :=
  (directions s D).card / projectionValue E J C I a m n s D x

def thick (E J C I : Poly) (a m n s : ℕ) (D : ι → ℕ) (L : ℝ) : Prop :=
  ∀ x ∈ vectors m, ((directions s D).card:ℝ) ≤ L*localDensity E J C I a m n s D x

theorem Panel.thick (p : Panel D u v s r h j i H U y)
    (he : monicAt v E) (hr : rough y E) (hk : monicAt u J) (hj : rough y J)
    (hej : IsCoprime E J) (hi : monicAt i I) (hm : monicAt h C)
    (hl : v+m ≤ h) (hn : n ≤ m) (ht : j+v+n=h) (hf : IsCoprime E F)
    (ha : E*A+J*C=F) (hh : J ∉ rare E F I D a h j H U u s) :
    Pick.thick E J C I a m n s D (16*(H:ℝ)/U) := by
  intro x hx
  have hu := p.scale
  have hu' : 0 < (U:ℝ) := by exact_mod_cast (by omega : 0 < U)
  rw [div_mul_eq_mul_div,le_div_iff₀ hu',mul_comm]
  exact p.density he hr hk hj hej hi hm hl hx hn ht hf ha hh

theorem restore_periodic (E J C I : Poly) (a m n s : ℕ) (D : ι → ℕ) :
    periodicOn (restore E J C I a m n s D) m n I := by
  intro t ht x _
  rw [restore,restore,projectionValue,projectionValue,wave_shift _ ht]

theorem restore_eval (ht : thick E J C I a m n s D L) (hL : 0 ≤ L)
    {x : Poly} (hx : x ∈ vectors m) :
    ‖restore E J C I a m n s D x‖ ≤ L ∧
    restore E J C I a m n s D x * projectionValue E J C I a m n s D x = (directions s D).card := by
  let q := projectionValue E J C I a m n s D x
  have h : ((directions s D).card:ℝ) ≤ L*‖q‖ :=
    (ht x hx).trans (mul_le_mul_of_nonneg_left (Complex.re_le_norm q) hL)
  by_cases hz : q = 0
  · rw [hz,norm_zero,mul_zero] at h
    have h0 : (directions s D).card = 0 := by exact_mod_cast h.antisymm (by positivity)
    simp [restore,h0,hL]
  exact ⟨by rw [restore,norm_div,Complex.norm_natCast]; exact (div_le_iff₀ (norm_pos_iff.mpr hz)).mpr h,
    div_mul_cancel₀ _ hz⟩

theorem restore_point (ht : thick E J C I a m n s D L) (hL : 0 ≤ L)
    {x : Poly} (hx : x ∈ vectors m) (z : ℂ) :
    ‖(directions s D).card - restore E J C I a m n s D x * z‖ ≤
      L*‖z - projectionValue E J C I a m n s D x‖ := by
  obtain ⟨hu,he⟩ := restore_eval ht hL hx
  rw [← he,← mul_sub,norm_mul,norm_sub_rev]
  exact mul_le_mul_of_nonneg_right hu (norm_nonneg _)

end Pick

end
end OddGoldbach

end FFInverse

section FFWeights

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

open Sieve SuperPolyChar2.Part52JointEventPolynomial
open SuperPolyChar2.Part52JointBinBound SuperPolyChar2.Part52BinnedEventPolynomial
open SuperPolyChar2.Part52DyadicModel SuperPolyChar2.Part63.S86CaseTwo

open Critical

namespace Trunc

variable {m z k L : ℕ} {F A B : Poly}

def pass (z : ℕ) (F Y : Poly) : ℝ :=
  if rough z Y ∧ rough z (F-Y) then 1 else 0

def weight (z k : ℕ) (F Y : Poly) : ℝ :=
  testWeight z (3+4*(k+2)*z) (coeff z k) (fun _ => True) (fun _ => True) F Y

theorem pass_iff (F A B : Poly) (z : ℕ) (x : Poly) :
    survives (affineTests F A B) (primeSet z) x ↔ rough z (A+B*x) ∧ rough z (F-(A+B*x)) := by
  simp only [survives,tests_iff,rough]
  grind

theorem pass_eq (F A B : Poly) (z : ℕ) (x : Poly) :
    direct z (affineTests F A B) x = pass z F (A+B*x) := by
  unfold direct pass
  by_cases h : survives (affineTests F A B) (primeSet z) x
  · rw [ite_eq_left h,ite_eq_left ((pass_iff _ _ _ _ _).mp h)]
  · rw [ite_eq_right h,ite_eq_right (mt (pass_iff _ _ _ _ _).mpr h)]

theorem valid_affine (F A B : Poly) (z : ℕ) :
    valid (affineTests F A B) (fun _ => True) (fun _ => True) F A B z := by
  intro P _ x
  have he := tests_iff F A B P x
  simp only [true_and]
  exact not_iff_not.mp (he.trans not_or.symm)

theorem prob_affine (F A : Poly) (hz : 1 ≤ z) (hb : rough z B) :
    prob z (affineTests F A B) (badProb F) = avoid z F := by
  have he (P : Poly) (hp : P ∈ primeSet tinyCut) :
      freq P (affineTests F A B P)ᶜ = localWeight F P :=
    affineTests_compl F A B P (mem_primeSet.mp hp).1 (mem_primeSet.mp hp).2.1
      (hb P (tiny_subset hz hp))
  rw [prob,prod_congr rfl he]
  change (∏ P ∈ primeSet tinyCut, localWeight F P) * (∏ P ∈ primeSet z \ primeSet tinyCut,
    localWeight F P) = _
  rw [← prod_union sdiff_disjoint.symm,union_sdiff_of_subset (tiny_subset hz)]
  rfl

theorem weight_error (F A : Poly) (hz : 1 ≤ z) (hd : 3+4*(k+2)*z ≤ m) (hb : rough z B) :
    (∑ x ∈ vectors m, |weight z k F (A+B*x) - pass z F (A+B*x)|) ≤
      (𝓺:ℝ)^m * avoid z F * rate 2 k := by
  have he := screen_error hz (valid_affine F A B z) hd (badProb_nonneg F) (fun _ => le_rfl)
    (fun P hp => affineTests_freq F A B P (mem_primeSet.mp (mem_sdiff.mp hp).1).2.1
      (hb P (mem_sdiff.mp hp).1))
  simp_rw [pass_eq,prob_affine F A hz hb] at he
  exact he

end Trunc

end
end OddGoldbach

end FFWeights

section FFInsertion

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Pick
open Critical

variable {A T Q P b : ℂ} {d w L : ℝ}

theorem insertion (hb : ‖b‖ ≤ 1) (hq : ‖Q‖ ≤ d) (hr : ‖A‖ ≤ L) (hl : 0 ≤ L)
    (hp : A*P = (d:ℂ)) (T : ℂ) (p : Prop) [Decidable p] :
    ‖(d:ℂ) * ((if p then (1:ℂ) else 0)*b) - A*(Q*(w:ℂ)*b)‖ ≤
      L*((if p then ‖T-P‖ else 0)+‖T-Q‖+d*|w-(if p then (1:ℝ) else 0)|) := by
  let t := if p then (1:ℝ) else 0
  have ht : ‖(t:ℂ)‖ ≤ 1 := by unfold t; split <;> simp
  have he : ‖P*t-Q*w‖ ≤ (if p then ‖T-P‖ else 0)+‖T-Q‖+d*|w-t| := by
    have h₁ : ‖(P-T)*t‖ ≤ if p then ‖T-P‖ else 0 := by
      unfold t
      split <;> simp [norm_sub_rev P T]
    have h₂ : ‖(T-Q)*t‖ ≤ ‖T-Q‖ := by
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) ht
    have h₃ : ‖Q*((t:ℂ)-w)‖ ≤ d*|w-t| := by
      rw [norm_mul,norm_sub_rev,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hq (abs_nonneg _)
    rw [show P*(t:ℂ)-Q*w = (P-T)*t+(T-Q)*t+Q*(t-w) by ring]
    exact (norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add h₁ h₂)) h₃)
  rw [show (if p then (1:ℂ) else 0) = (t:ℂ) by unfold t; split <;> simp,
    ← hp,show A*P*((t:ℂ)*b)-A*(Q*w*b) = A*(P*t-Q*w)*b by ring,norm_mul]
  refine (mul_le_of_le_one_right (norm_nonneg _) hb).trans ?_
  rw [norm_mul]
  exact mul_le_mul hr he (norm_nonneg _) hl

variable {m n : ℕ} {I : Poly} {G H : Poly → ℂ} {M R : ℝ}

theorem band_transfer (hn : n ≤ m) (hh : periodicOn H m n I)
    (hb : ∀ x ∈ vectors m, ‖H x‖ ≤ L) (hl : 0 ≤ L) (hd : 0 ≤ d)
    (F : Poly → ℂ)
    (he : (∑ x ∈ vectors m, ‖(d:ℂ)*F x-H x*G x‖) ≤ M)
    (hg : ∀ f : Frequency, ‖∑ x ∈ vectors m, G x*phase f x‖ ≤ R)
    (f : Frequency) :
    d*‖∑ x ∈ vectors m, F x*phase f x‖ ≤ M + (keptModes m I n).card * (L*R) := by
  let v := ∑ x ∈ vectors m, H x * G x * phase f x
  let u := (d:ℂ) * ∑ x ∈ vectors m, F x * phase f x
  have hv : ‖v‖ ≤ _ := restore_bound hn hh hb hl hg f
  have hu : ‖u-v‖ ≤ M := by
    unfold u v
    rw [mul_sum,← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((sum_le_sum ?_).trans he)
    intro x _
    rw [← mul_assoc,← sub_mul,norm_mul,phase_norm,mul_one]
  have h := (norm_add_le (u-v) v).trans (add_le_add hu hv)
  rw [sub_add_cancel] at h
  simpa only [u,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hd] using h

end Pick

end
end OddGoldbach

end FFInsertion

section FFInserted

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Pick

open Critical
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ι → ℕ}
    {u v s r h j i a H U y : ℕ} {B E F J I P M : Poly}
variable {m n k : ℕ} {A C X V : Poly} {L R : ℝ} {G W : Poly → ℂ}

def hit (E J C : Poly) (a s : ℕ) (D : ι → ℕ) (x : Poly) : ℂ :=
  ∑ t ∈ directions s D, signal E J C a t x

def deviation (E J C I : Poly) (a m n s : ℕ) (D : ι → ℕ) (S : Finset Poly) : ℝ :=
  ∑ x ∈ S, ‖hit E J C a s D x - projectionValue E J C I a m n s D x‖

def omission (E J C : Poly) (a m s : ℕ) (D : ι → ℕ) (G : Poly → ℂ) : ℝ :=
  ∑ x ∈ vectors m, ‖hit E J C a s D x - G x‖

theorem hit_error (ht : thick E J C I a m n s D L) (hl : 0 ≤ L)
    (hw : ∀ x ∈ vectors m, ‖W x‖ ≤ 1)
    (hg : ∀ x ∈ vectors m, ‖G x‖ ≤ (directions s D).card)
    (hy : 1 ≤ y) (hm : 3+4*(k+2)*y ≤ m) (hv : rough y V) (F X : Poly) :
    (∑ x ∈ vectors m, ‖((directions s D).card:ℂ)*((Trunc.pass y F (X+V*x):ℂ)*W x) -
      restore E J C I a m n s D x*(G x*Trunc.weight y k F (X+V*x)*W x)‖) ≤
      L*(deviation E J C I a m n s D (sifted m y F X V) + omission E J C a m s D G +
        (directions s D).card*((𝓺:ℝ)^m*avoid y F*SuperPolyChar2.Part52JointBinBound.rate 2 k)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (Trunc.weight_error F X hy hm hv) (Nat.cast_nonneg _))) hl)
  rw [deviation,sifted,sum_filter,omission,mul_sum (s := vectors m) (a := ((directions s D).card:ℝ)),
    ← sum_add_distrib,← sum_add_distrib,mul_sum]
  refine sum_le_sum fun x hx => ?_
  obtain ⟨h₁,h₂⟩ := restore_eval ht hl hx
  rw [← Complex.ofReal_natCast] at h₂
  have he := insertion (w := Trunc.weight y k F (X+V*x)) (hw x hx) (hg x hx) h₁ hl h₂
    (hit E J C a s D x) (rough y (X+V*x) ∧ rough y (F-(X+V*x)))
  by_cases hp : rough y (X+V*x) ∧ rough y (F-(X+V*x)) <;>
    simpa [hp,Trunc.pass] using he

def correlation (m : ℕ) (W : Poly → ℂ) (f : Frequency) : ℂ :=
  ∑ x ∈ vectors m, W x*phase f x

theorem row_transfer (ht : thick E J C I a m n s D L) (hl : 0 ≤ L) (hn : n ≤ m)
    (hw : ∀ x ∈ vectors m, ‖W x‖ ≤ 1)
    (hg : ∀ x ∈ vectors m, ‖G x‖ ≤ (directions s D).card)
    (hy : 1 ≤ y) (hm : 3+4*(k+2)*y ≤ m) (hv : rough y V) (F X : Poly)
    (hR : ∀ f, ‖correlation m (fun x => G x*Trunc.weight y k F (X+V*x)*W x) f‖ ≤ R)
    (f : Frequency) :
    (directions s D).card*‖correlation m (fun x => (Trunc.pass y F (X+V*x):ℂ)*W x) f‖ ≤
      L*(deviation E J C I a m n s D (sifted m y F X V) + omission E J C a m s D G +
        (directions s D).card*((𝓺:ℝ)^m*avoid y F*SuperPolyChar2.Part52JointBinBound.rate 2 k)) +
      (keptModes m I n).card*(L*R) := by
  have he := hit_error ht hl hw hg hy hm hv F X
  simp_rw [← Complex.ofReal_natCast (directions s D).card] at he
  exact band_transfer hn (restore_periodic _ _ _ _ _ _ _ _ _)
    (fun _ hx => (restore_eval ht hl hx).1) hl (Nat.cast_nonneg _) _ he hR f

end Pick

end
end OddGoldbach

end FFInserted
