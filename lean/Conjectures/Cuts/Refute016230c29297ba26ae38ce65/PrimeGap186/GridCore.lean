import Conjectures.Cuts.Refute016230c29297ba26ae38ce65.PrimeGap186.SourceArithmeticCore
import Conjectures.Cuts.Refute016230c29297ba26ae38ce65.PrimeGap186.SourcePackedCore
import Conjectures.Cuts.Refuteb4039d9492594af3980ee694.PrimeGap186.StepRows
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Polynomial.Fourier
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Conjectures.Cuts.Refutebad33df25a1d5dd0e282cee3.PrimeGap186Filter.FilterBernoulliCore
import Conjectures.Cuts.Refutebad33df25a1d5dd0e282cee3.PrimeGap186Filter.FilterMassCore
import Conjectures.Cuts.Refutebad33df25a1d5dd0e282cee3.PrimeGap186Filter.FilterNumeratorCore
import Conjectures.Cuts.Refutebad33df25a1d5dd0e282cee3.PrimeGap186Filter.FilterLinkCore

section
section
namespace Physical186.Coarse
noncomputable section

structure Near (δ q : ℝ) (d : ℕ) (V : ℝ) (a b : ℂ) : Prop where
  left : δ^d * ‖a‖ ≤ V
  right : δ^d * ‖b‖ ≤ V
  gap : δ^d * ‖a-b‖ ≤ 2 * d * q * V

theorem near_atom {δ ε p q V : ℝ} {a c : ℂ}
    (hδ : 0 ≤ δ) (h : δ ≤ ε) (hp : 0 ≤ p) (hq : 0 ≤ q) (he : p+q = 1)
    (ha : δ * ‖a‖ ≤ V) (hc : ε * ‖c‖ ≤ V) :
    Near δ q 1 V a ((p:ℂ)*a+(q:ℂ)*c) := by
  have hc' : δ * ‖c‖ ≤ V := (mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans hc
  have he' : a-((p:ℂ)*a+(q:ℂ)*c) = (q:ℂ)*(a-c) := by
    have : p = 1-q := by linarith
    rw [this]
    push_cast
    ring
  constructor
  · simpa using ha
  · rw [pow_one]
    refine (mul_le_mul_of_nonneg_left (norm_add_le ..) hδ).trans ?_
    rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
      Real.norm_eq_abs,abs_of_nonneg hp,abs_of_nonneg hq]
    calc
      _ = p*(δ*‖a‖)+q*(δ*‖c‖) := by ring
      _ ≤ p*V+q*V := add_le_add (mul_le_mul_of_nonneg_left ha hp) (mul_le_mul_of_nonneg_left hc' hq)
      _ = V := by rw [← add_mul,he,one_mul]
  · rw [pow_one,he',norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hq]
    have he'' := (mul_le_mul_of_nonneg_left (norm_sub_le a c) hδ).trans
      (show δ * (‖a‖+‖c‖) ≤ V+V by rw [mul_add]; exact add_le_add ha hc')
    calc
      _ = q * (δ * ‖a-c‖) := by ring
      _ ≤ q * (V+V) := mul_le_mul_of_nonneg_left he'' hq
      _ = _ := by push_cast; ring

theorem Near.add {δ q V W : ℝ} {d : ℕ} {a b c e : ℂ}
    (hδ : 0 ≤ δ) (ha : Near δ q d V a b) (hc : Near δ q d W c e) :
    Near δ q d (V+W) (a+c) (b+e) := by
  have h0 := pow_nonneg hδ d
  constructor
  · refine (mul_le_mul_of_nonneg_left (norm_add_le ..) h0).trans ?_
    rw [mul_add]; exact add_le_add ha.left hc.left
  · refine (mul_le_mul_of_nonneg_left (norm_add_le ..) h0).trans ?_
    rw [mul_add]; exact add_le_add ha.right hc.right
  · rw [show a+c-(b+e) = (a-b)+(c-e) by ring]
    refine (mul_le_mul_of_nonneg_left (norm_add_le ..) h0).trans ?_
    rw [mul_add,mul_add]; exact add_le_add ha.gap hc.gap

theorem Near.mul {δ q V W : ℝ} {d k : ℕ} {a b c e : ℂ}
    (hδ : 0 ≤ δ) (ha : Near δ q d V a b) (hc : Near δ q k W c e) :
    Near δ q (d+k) (V*W) (a*c) (b*e) := by
  have h0 := pow_nonneg hδ d
  have h1 := pow_nonneg hδ k
  have hV : 0 ≤ V := le_trans (by positivity) ha.left
  have hW : 0 ≤ W := le_trans (by positivity) hc.left
  constructor
  · rw [pow_add,norm_mul,mul_mul_mul_comm]
    exact mul_le_mul ha.left hc.left (by positivity) hV
  · rw [pow_add,norm_mul,mul_mul_mul_comm]
    exact mul_le_mul ha.right hc.right (by positivity) hV
  · rw [show a*c-b*e=(a-b)*c+b*(c-e) by ring]
    refine (mul_le_mul_of_nonneg_left (norm_add_le ..) (pow_nonneg hδ (d+k))).trans ?_
    rw [pow_add,norm_mul,norm_mul,mul_add,mul_mul_mul_comm (δ^d) (δ^k) ‖a-b‖,
      mul_mul_mul_comm (δ^d) (δ^k) ‖b‖]
    refine (add_le_add (mul_le_mul ha.gap hc.left (by positivity) (le_trans (by positivity) ha.gap))
      (mul_le_mul ha.right hc.gap (by positivity) hV)).trans ?_
    push_cast
    exact le_of_eq (by ring)

theorem Near.scale {δ q V : ℝ} {d : ℕ} {a b : ℂ}
    (ha : Near δ q d V a b) (r : ℝ) (hr : 0 ≤ r) :
    Near δ q d (r*V) ((r:ℂ)*a) ((r:ℂ)*b) := by
  have hn : ‖(r:ℂ)‖ = r := by simp [Complex.norm_real,abs_of_nonneg hr]
  constructor
  · rw [norm_mul,hn,mul_left_comm];exact mul_le_mul_of_nonneg_left ha.left hr
  · rw [norm_mul,hn,mul_left_comm];exact mul_le_mul_of_nonneg_left ha.right hr
  · rw [← mul_sub,norm_mul,hn,mul_left_comm (δ^d) r]
    rw [mul_left_comm (2 * (d : ℝ) * q) r];exact mul_le_mul_of_nonneg_left ha.gap hr

structure PairBound (δ ε q : ℝ) (d : ℕ) (V : ℝ) (a b : ℂ) : Prop where
  eq_zero : q=0 → a=b
  left : δ^d * ‖a‖ ≤ V
  near : δ≤ε → Near δ q d V a b
  far : ε≤δ → ε^d * ‖b‖ ≤ V

theorem pair_atom {δ ε p q V : ℝ} {a c : ℂ}
    (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (hp : 0 ≤ p) (hq : 0 ≤ q) (he : p+q = 1)
    (ha : δ * ‖a‖ ≤ V) (hc : ε * ‖c‖ ≤ V) :
    PairBound δ ε q 1 V a ((p:ℂ)*a+(q:ℂ)*c) := by
  refine ⟨?_,by simpa using ha,fun h => near_atom hδ h hp hq he ha hc,?_⟩
  · intro h
    have : p=1 := by linarith
    simp [this,h]
  · intro h
    rw [add_comm]
    exact (near_atom hε h hq hp (by linarith) hc ha).right

theorem PairBound.add {δ ε q V W : ℝ} {d : ℕ} {a b c e : ℂ}
    (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (ha : PairBound δ ε q d V a b) (hc : PairBound δ ε q d W c e) :
    PairBound δ ε q d (V+W) (a+c) (b+e) := by
  refine ⟨fun h => congrArg₂ (·+·) (ha.eq_zero h) (hc.eq_zero h),?_,
    fun h => Near.add hδ (ha.near h) (hc.near h),?_⟩
  · refine (mul_le_mul_of_nonneg_left (norm_add_le ..) (pow_nonneg hδ d)).trans ?_
    rw [mul_add]; exact add_le_add ha.left hc.left
  · intro h
    refine (mul_le_mul_of_nonneg_left (norm_add_le ..) (pow_nonneg hε d)).trans ?_
    rw [mul_add]; exact add_le_add (ha.far h) (hc.far h)

theorem PairBound.mul {δ ε q V W : ℝ} {d k : ℕ} {a b c e : ℂ}
    (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (ha : PairBound δ ε q d V a b) (hc : PairBound δ ε q k W c e) :
    PairBound δ ε q (d+k) (V*W) (a*c) (b*e) := by
  have hV : 0 ≤ V := le_trans (by positivity) ha.left
  refine ⟨fun h => congrArg₂ (·*·) (ha.eq_zero h) (hc.eq_zero h),?_,
    fun h => Near.mul hδ (ha.near h) (hc.near h),?_⟩
  · rw [pow_add,norm_mul,mul_mul_mul_comm]
    exact mul_le_mul ha.left hc.left (by positivity) hV
  · intro h
    rw [pow_add,norm_mul,mul_mul_mul_comm]
    exact mul_le_mul (ha.far h) (hc.far h) (by positivity) hV

theorem PairBound.scale {δ ε q V : ℝ} {d : ℕ} {a b : ℂ}
    (ha : PairBound δ ε q d V a b) (r : ℝ) (hr : 0 ≤ r) :
    PairBound δ ε q d (r*V) ((r:ℂ)*a) ((r:ℂ)*b) := by
  have hn : ‖(r:ℂ)‖ = r := by simp [Complex.norm_real,abs_of_nonneg hr]
  refine ⟨fun h => congrArg (fun x => (r:ℂ)*x) (ha.eq_zero h),?_,
    fun h => Near.scale (ha.near h) r hr,?_⟩
  · rw [norm_mul,hn,mul_left_comm];exact mul_le_mul_of_nonneg_left ha.left hr
  · intro h
    rw [norm_mul,hn,mul_left_comm];exact mul_le_mul_of_nonneg_left (ha.far h) hr

theorem PairBound.finish {δ ε p q V : ℝ} {d : ℕ} {a b : ℂ}
    (ha : PairBound δ ε q d V a b)
    (hδ : 0 ≤ δ) (hp : 0 ≤ p) (hq : 0 ≤ q) (he : p+q=1)
    (hfar : ε ≤ δ → 1 ≤ δ) (hnear : q ≤ δ^d) (hsmall : p ≤ ε^d)
    (hd : 1 ≤ d) :
    ‖a-(p:ℂ)*b‖ ≤ (2*d+1)*V := by
  have hV : 0 ≤ V := le_trans (by positivity) ha.left
  have hn : ‖(p:ℂ)‖ = p := by simp [Complex.norm_real,abs_of_nonneg hp]
  rcases le_total δ ε with h|h
  · by_cases hz : q=0
    · rw [ha.eq_zero hz,show p=1 by linarith]
      simp only [Complex.ofReal_one,one_mul,sub_self,norm_zero]
      positivity
    have hq' : 0 < q := lt_of_le_of_ne hq (Ne.symm hz)
    have hA := ha.near h
    apply le_of_mul_le_mul_left _ (hq'.trans_le hnear)
    have he' : a-(p:ℂ)*b=(a-b)+(q:ℂ)*b := by
      rw [show p=1-q by linarith]
      push_cast
      ring
    rw [he']
    refine (mul_le_mul_of_nonneg_left (norm_add_le ..) (pow_nonneg hδ _)).trans ?_
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hq,mul_add,
      mul_left_comm (δ^d) q]
    refine (add_le_add hA.gap (mul_le_mul_of_nonneg_left hA.right hq)).trans ?_
    calc
      _ = q*((2*d+1)*V) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hnear (by positivity)
  · have h1 := hfar h
    refine (norm_sub_le ..).trans ?_
    rw [norm_mul,hn]
    have hl : ‖a‖ ≤ V := le_trans (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ h1)) ha.left
    have hr := (mul_le_mul_of_nonneg_right hsmall (norm_nonneg b)).trans (ha.far h)
    have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
    refine (add_le_add hl hr).trans ?_
    nlinarith

theorem variation_down {δ ε p q V : ℝ} {a c : ℂ}
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 2) (hε : 0 ≤ ε) (hε' : ε ≤ 2)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (he : p+q=1)
    (ha : δ*‖a‖ ≤ V) (hc : ε*‖c‖ ≤ V) :
    δ*ε*‖(p:ℂ)*a+(q:ℂ)*c‖ ≤ 2*V := by
  have hV : 0 ≤ V := le_trans (by positivity) ha
  refine (mul_le_mul_of_nonneg_left (norm_add_le ..) (by positivity)).trans ?_
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg hp,abs_of_nonneg hq]
  calc
    _ = p*(ε*(δ*‖a‖))+q*(δ*(ε*‖c‖)) := by ring
    _ ≤ p*(2*V)+q*(2*V) := by
      exact add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul hε' ha (by positivity) (by norm_num)) hp)
        (mul_le_mul_of_nonneg_left (mul_le_mul hδ' hc (by positivity) (by norm_num)) hq)
    _ = 2*V := by rw [← add_mul,he,one_mul]

end
end Physical186.Coarse
end

section
open Finset Polynomial
namespace Physical186.Coarse
open PackedNat

noncomputable def finiteColumn (n : ℕ) (a : ℕ → ℤ) : ℤ[X] :=
  ∑ i ∈ range n, monomial i (a i)

theorem finiteColumn_coeff (n : ℕ) (a : ℕ → ℤ) (i : ℕ) :
    (finiteColumn n a).coeff i = if i<n then a i else 0 := by
  classical
  simp only [finiteColumn,finsetSum_coeff,coeff_monomial]
  by_cases h : i<n
  · rw [ite_eq_left h,sum_eq_single_of_mem i (mem_range.mpr h)]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
  · rw [ite_eq_right h]
    refine sum_eq_zero fun j hj => ?_
    have hne : i≠j := fun p => h (p.symm ▸ mem_range.mp hj)
    simp [hne]

theorem finiteColumn_eval (w n : ℕ) (a : ℕ → ℤ) :
    (finiteColumn n a).eval (2^w) = ∑ i ∈ range n, a i*(2^w)^i := by
  simp only [finiteColumn,eval_finsetSum,eval_monomial]

theorem finiteColumn_from_coeff (n : ℕ) (a : ℤ[X]) (h : ∀ i≥n,a.coeff i=0) :
    finiteColumn n a.coeff = a := by
  ext i
  rw [finiteColumn_coeff]
  split
  · rfl
  · exact (h i (by omega)).symm

theorem finiteColumn_plus (n : ℕ) (a b : ℕ → ℤ) :
    finiteColumn n (fun i => a i+b i) = finiteColumn n a+finiteColumn n b := by
  ext i
  simp only [finiteColumn_coeff,coeff_add]
  split <;> simp

theorem finiteColumn_nat_eval (w n : ℕ) (a : ℕ → ℕ) :
    (finiteColumn n (fun i => (a i:ℤ))).eval (2^w) = (pack (2^w) n a:ℤ) := by
  simp [finiteColumn_eval,pack]

theorem finiteColumn_signed_eval (w n : ℕ) (up lo : ℕ → ℕ) :
    (finiteColumn n (fun i => (up i:ℤ)-lo i)).eval (2^w) =
      (pack (2^w) n up:ℤ)-pack (2^w) n lo := by
  simp only [finiteColumn_eval,sub_mul,sum_sub_distrib]
  simp [pack]

def pricePackedMul (w len bias : ℕ) (p n kPos kNeg : ℕ) :=
  (((p:ℤ)-n)*((kPos:ℤ)-kNeg) + (bias:ℤ)*DickmanNat.rep w len).toNat

theorem pricePackedMul_eq {w len bias : ℕ} (hw : 0<w) (a k : ℤ[X])
    (p n kPos kNeg : ℕ)
    (ha : a.eval (2^w) = (p:ℤ)-n) (hk : k.eval (2^w) = (kPos:ℤ)-kNeg)
    (hdegree : ∀ i≥len, (a*k).coeff i=0)
    (hbias : ∀ i<len, 0≤(bias:ℤ)+(a*k).coeff i) :
    pricePackedMul w len bias p n kPos kNeg =
      pack (2^w) len (fun i => ((bias:ℤ)+(a*k).coeff i).toNat) := by
  let c (i : ℕ) := ((bias:ℤ)+(a*k).coeff i).toNat
  have hrep : (DickmanNat.rep w len:ℤ) = ∑ i ∈ range len,(2^w)^i := by
    have hh := DickmanNat.rep_eq_pack hw len 1
    rw [Nat.mul_one,DickmanNat.pack_eq_packedNat] at hh
    simp only [hh,pack,one_mul,Nat.cast_sum,Nat.cast_pow,Nat.cast_ofNat]
  have he : (finiteColumn len (fun i => (bias:ℤ)+(a*k).coeff i)).eval (2^w) =
      ((p:ℤ)-n)*((kPos:ℤ)-kNeg)+(bias:ℤ)*DickmanNat.rep w len := by
    rw [finiteColumn_plus,finiteColumn_from_coeff _ _ hdegree,eval_add,eval_mul,ha,hk,
      finiteColumn_eval,hrep,mul_sum]
    ring
  have hcast : (finiteColumn len (fun i => (c i:ℤ))).eval (2^w) =
      (finiteColumn len (fun i => (bias:ℤ)+(a*k).coeff i)).eval (2^w) := by
    simp only [finiteColumn_eval]
    refine sum_congr rfl fun i hi => ?_
    rw [Int.toNat_of_nonneg (hbias i (mem_range.mp hi))]
  rw [finiteColumn_nat_eval] at hcast
  have hmain := hcast.trans he
  unfold pricePackedMul
  rw [←hmain,Int.toNat_natCast]

theorem pricePackedMul_get {w len bias i : ℕ} (hw : 0<w) (a k : ℤ[X])
    (p n kPos kNeg : ℕ)
    (ha : a.eval (2^w) = (p:ℤ)-n) (hk : k.eval (2^w) = (kPos:ℤ)-kNeg)
    (hdegree : ∀ i≥len, (a*k).coeff i=0)
    (hbias : ∀ i<len, 0≤(bias:ℤ)+(a*k).coeff i)
    (hfit : ∀ i<len, (bias:ℤ)+(a*k).coeff i < 2^w) (hi : i<len) :
    (get w (pricePackedMul w len bias p n kPos kNeg) i:ℤ) = (bias:ℤ)+(a*k).coeff i := by
  have hh (j : ℕ) (hj : j<len) : ((bias:ℤ)+(a*k).coeff j).toNat < 2^w := by
    exact_mod_cast ((Int.toNat_of_nonneg (hbias j hj)).symm ▸ hfit j hj)
  rw [pricePackedMul_eq hw a k p n kPos kNeg ha hk hdegree hbias,get_pack hi _ hh,
    Int.toNat_of_nonneg (hbias i hi)]

def pickStride (w stride first len x : ℕ) :=
  let k := len.log2+1
  resize (w*stride) w k len ((x >>> (w*first)) &&& gapMask w (w*stride) k)

private theorem getGapMask {w stride k i : ℕ} (hw : 0<w) (hs : 0<stride) (hi : i<2^k) :
    get (w*stride) (gapMask w (w*stride) k) i = 2^w-1 := by
  have hws : 0<w*stride := Nat.mul_pos hw hs
  rw [gapMask_eq _ hws,DickmanNat.rep_eq_pack hws,DickmanNat.pack_eq_packedNat,Nat.shiftLeft_eq,one_mul]
  exact get_pack hi _ (fun j hj => (Nat.sub_lt (Nat.two_pow_pos _) (by decide)).trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right _ hs)))

private theorem getSelected {w stride k i x : ℕ} (hw : 0<w) (hs : 0<stride) (hi : i<2^k) :
    get (w*stride) (x &&& gapMask w (w*stride) k) i = get w x (stride*i) := by
  rw [get_land,getGapMask hw hs hi,Nat.and_two_pow_sub_one_eq_mod,get_eq_div_mod,get_eq_div_mod,
    Nat.mod_mod_of_dvd _ (pow_dvd_pow _ (Nat.le_mul_of_pos_right w hs)),←pow_mul,←pow_mul,Nat.mul_assoc]

theorem pickStride_get {w stride first len x i : ℕ} (hw : 0<w) (hs : 0<stride) (hi : i<len) :
    get w (pickStride w stride first len x) i = get w x (first+stride*i) := by
  have hlen : len≤2^(len.log2+1) := Nat.lt_log2_self.le
  have hmost (j : ℕ) (hj : j<len) :
      get (w*stride) ((x >>> (w*first)) &&& gapMask w (w*stride) (len.log2+1)) j < 2^w := by
    rw [getSelected hw hs (hj.trans_le hlen)]
    exact get_lt ..
  rw [pickStride,get_resize (Nat.le_mul_of_pos_right w hs) hlen hmost hi,
    getSelected hw hs (hi.trans_le hlen)]
  simp only [PackedNat.get,Nat.shiftRight_add,Nat.mul_add]

def divideDigits (w frac len x : ℕ) := floorPacked frac x (highMask w frac len)

def projectPrice (w frac stride first len all bias p n kPos kNeg : ℕ) : ℕ :=
  divideDigits w frac len (pickStride w stride first len
    (pricePackedMul w all (bias*2^frac) p n kPos kNeg))

theorem projectPrice_get {w frac stride first len all bias i : ℕ}
    (hw : 0<w) (hf : frac≤w) (hs : 0<stride) (a k : ℤ[X]) (p n kPos kNeg : ℕ)
    (ha : a.eval (2^w) = (p:ℤ)-n) (hk : k.eval (2^w) = (kPos:ℤ)-kNeg)
    (hdegree : ∀ i≥all, (a*k).coeff i=0)
    (hbias : ∀ i<all, 0≤(bias*2^frac:ℕ)+(a*k).coeff i)
    (hfit : ∀ i<all, (bias*2^frac:ℕ)+(a*k).coeff i < (2:ℤ)^w)
    (hi : i<len) (hj : first+stride*i<all) :
    (get w (projectPrice w frac stride first len all bias p n kPos kNeg) i:ℤ)-bias =
      (a*k).coeff (first+stride*i)/2^frac := by
  have hcast : ∀ j<all, (((bias*2^frac:ℕ):ℤ)+(a*k).coeff j) < ((2^w:ℕ):ℤ) := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using hfit
  rw [projectPrice,divideDigits,get_rounded hw hf hi,pickStride_get hw hs hi,Int.natCast_ediv,
    pricePackedMul_get hw a k p n kPos kNeg ha hk hdegree hbias hcast hj,
    Nat.cast_pow,Nat.cast_ofNat,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat, add_comm _ ((a*k).coeff (first+stride*i)),Int.add_mul_ediv_right _ _ (by positivity),add_sub_cancel_right]

theorem projectPrice_floor_error (z : ℤ) (d : ℕ) (h : 0<d) :
    ((z/(d:ℤ):ℤ):ℝ) ≤ (z:ℝ)/d ∧ (z:ℝ)/d < ((z/(d:ℤ):ℤ):ℝ)+1 := by
  have hpos : 0<(d:ℤ) := by exact_mod_cast h
  have hpos' : 0<(d:ℝ) := by exact_mod_cast h
  have hm := Int.emod_nonneg z hpos.ne'
  have ht := Int.emod_lt_of_pos z hpos
  have he := Int.emod_add_ediv_mul z (d:ℤ)
  constructor
  · apply (le_div_iff₀ hpos').mpr
    exact_mod_cast (show z/(d:ℤ)*(d:ℤ)≤z by omega)
  · apply (div_lt_iff₀ hpos').mpr
    rw [add_mul,one_mul]
    exact_mod_cast (show z<z/(d:ℤ)*(d:ℤ)+(d:ℤ) by omega)

theorem reversedPriceConvolution (a k : ℤ[X]) {A K j : ℕ}
    (ha : a.natDegree≤A) (hk : k.natDegree≤K) (hpal : reflect K k = k) (hj : j≤A+K) :
    (reflect A a*k).coeff (A+K-j) = (a*k).coeff j := by
  calc
    _ = (reflect (A+K) (a*k)).coeff (A+K-j) := by rw [reflect_mul a k ha hk,hpal]
    _ = _ := by rw [coeff_reflect,revAt_le (by omega : A+K-j≤A+K),show A+K-(A+K-j)=j by omega]

end Physical186.Coarse
end

section
open Finset Polynomial
namespace Physical186.Coarse

def integerHorner (x : ℤ) (cs : List ℤ) : ℤ := cs.foldr (fun c v => c+x*v) 0

theorem integerHorner_sum (x : ℤ) (cs : List ℤ) :
    integerHorner x cs = ∑ i ∈ range cs.length, (cs[i]?.getD 0)*x^i := by
  induction cs with
  | nil => simp [integerHorner]
  | cons c cs ih =>
    rw [List.length_cons,sum_range_succ',show integerHorner x (c::cs)=c+x*integerHorner x cs by rfl,ih,mul_sum]
    simp only [List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some,pow_zero,mul_one]
    rw [add_comm c]
    congr 1
    apply sum_congr rfl
    intro i hi
    rw [pow_succ]
    ring

def integerKernelValue (x : ℤ) : ℤ := integerHorner x kernelList

theorem kernelNumerPoly_finite : kernelNumerPoly = finiteColumn 81 kernelNumer := by
  simp only [kernelNumerPoly,finiteColumn,C_mul_X_pow_eq_monomial]

theorem integerKernelValue_eval (x : ℤ) : integerKernelValue x = kernelNumerPoly.eval x := by
  simp only [integerKernelValue,integerHorner_sum,show kernelList.length=81 by decide,kernelNumerPoly,
    eval_finsetSum,eval_mul,eval_pow,eval_C,eval_X,kernelNumer]

def integerKernel4Value (x : ℤ) : ℤ :=
  integerKernelValue x * integerKernelValue (x^2) * integerKernelValue (x^4) * integerKernelValue (x^8)

theorem integerKernel4Value_eval (x : ℤ) : integerKernel4Value x = kernelNumerPoly4.eval x := by
  simp only [integerKernel4Value,integerKernelValue_eval,kernelNumerPoly4,eval_mul,
    expand_eq_comp_X_pow,eval_comp,eval_pow,eval_X]

theorem kernelNumerPoly_degree : kernelNumerPoly.natDegree≤80 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro i hi
  rw [kernelNumerPoly_finite,finiteColumn_coeff,ite_eq_right (by omega : ¬i<81)]

theorem kernelNumerPoly4_degree : kernelNumerPoly4.natDegree≤1200 := by
  have h := kernelNumerPoly_degree
  have ex (p : ℕ) : (expand ℤ p kernelNumerPoly).natDegree≤80*p :=
    (natDegree_expand p kernelNumerPoly).le.trans (Nat.mul_le_mul_right _ h)
  unfold kernelNumerPoly4
  exact natDegree_mul_le.trans (Nat.add_le_add
    (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add h (ex 2))) (ex 4))) (ex 8))

private theorem kernelList_mirror : ∀ i : Fin 81, kernelNumer (80-i.val)=kernelNumer i.val := by
  decide +kernel

theorem kernel_reflect : reflect 80 kernelNumerPoly = kernelNumerPoly := by
  ext i
  rw [coeff_reflect]
  by_cases hi : i≤80
  · rw [revAt_le hi,kernelNumerPoly_finite,finiteColumn_coeff,finiteColumn_coeff,
      ite_eq_left (by omega : 80-i<81),ite_eq_left (by omega : i<81)]
    exact kernelList_mirror ⟨i,by omega⟩
  · have hlt : 80 < i := by omega
    rw [revAt_eq_self_of_lt hlt]

private theorem reflect_sum (K : ℕ) {α : Type*} (s : Finset α) (f : α → ℤ[X]) :
    reflect K (∑ i∈s,f i) = ∑ i∈s,reflect K (f i) := by
  ext i
  simp only [coeff_reflect,finsetSum_coeff]

private theorem reflect_expand (p : ℤ[X]) {K : ℕ} (h : p.natDegree≤K) (H : ℕ) :
    reflect (K*H) (expand ℤ H p) = expand ℤ H (reflect K p) := by
  have hp : p = ∑ i ∈ p.support, C (p.coeff i)*X^i := (sum_C_mul_X_pow_eq p).symm
  conv_lhs => arg 2; arg 2; rw [hp]
  conv_rhs => arg 2; arg 2; rw [hp]
  simp only [map_sum,reflect_sum,map_mul,map_pow,expand_C,expand_X,reflect_C_mul_X_pow,←pow_mul]
  refine sum_congr rfl fun j hj => ?_
  have hj' : j≤K := (le_natDegree_of_mem_supp _ hj).trans h
  rw [show H*j=j*H by exact Nat.mul_comm _ _,revAt_le (Nat.mul_le_mul_right H hj'),revAt_le hj',
    Nat.mul_comm H (K-j),Nat.sub_mul]

theorem kernel4_reflect : reflect 1200 kernelNumerPoly4 = kernelNumerPoly4 := by
  have h := kernelNumerPoly_degree
  have h2 : (expand ℤ 2 kernelNumerPoly).natDegree≤80*2 :=
    (natDegree_expand _ _).le.trans (Nat.mul_le_mul_right _ h)
  have h4 : (expand ℤ 4 kernelNumerPoly).natDegree≤80*4 :=
    (natDegree_expand _ _).le.trans (Nat.mul_le_mul_right _ h)
  have h8 : (expand ℤ 8 kernelNumerPoly).natDegree≤80*8 :=
    (natDegree_expand _ _).le.trans (Nat.mul_le_mul_right _ h)
  have h12 : (kernelNumerPoly*expand ℤ 2 kernelNumerPoly).natDegree≤80+80*2 :=
    natDegree_mul_le.trans (Nat.add_le_add h h2)
  have h124 : (kernelNumerPoly*expand ℤ 2 kernelNumerPoly*expand ℤ 4 kernelNumerPoly).natDegree≤80+80*2+80*4 :=
    natDegree_mul_le.trans (Nat.add_le_add h12 h4)
  unfold kernelNumerPoly4
  change reflect (80+80*2+80*4+80*8) _ = _
  rw [reflect_mul _ _ h124 h8,reflect_mul _ _ h12 h4,reflect_mul _ _ h h2,
    reflect_expand _ h 2,reflect_expand _ h 4,reflect_expand _ h 8,kernel_reflect]

end Physical186.Coarse
end

section
open Finset Polynomial
namespace Physical186.Coarse
open PackedNat

noncomputable def columnMass (p : ℤ[X]) : ℕ := p.sum (fun _ a => a.natAbs)

private theorem massSubset (p : ℤ[X]) {s : Finset ℕ} (hs : p.support ⊆ s) :
    columnMass p = ∑ i ∈ s,(p.coeff i).natAbs :=
  Polynomial.sum_eq_of_subset _ (fun _ => rfl) hs

private theorem massMonomial (i : ℕ) (c : ℤ) :
    columnMass (monomial i c) = c.natAbs :=
  sum_monomial_index c (fun _ a => a.natAbs) rfl

private theorem massAdd (p q : ℤ[X]) :
    columnMass (p+q) ≤ columnMass p+columnMass q := by
  rw [massSubset _ support_add,massSubset p Finset.subset_union_left,
    massSubset q Finset.subset_union_right,←sum_add_distrib]
  exact sum_le_sum fun i _ => by rw [coeff_add]; exact Int.natAbs_add_le _ _

private theorem massSum {α : Type*} (s : Finset α) (a : α → ℤ[X]) :
    columnMass (∑ i ∈ s,a i) ≤ ∑ i ∈ s,columnMass (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [columnMass]
  | insert i s hi ih =>
    simpa only [sum_insert hi] using (massAdd (a i) (∑ j ∈ s,a j)).trans (Nat.add_le_add_left ih _)

private theorem massMul (p q : ℤ[X]) : columnMass (p*q) ≤ columnMass p*columnMass q := by
  rw [mul_eq_sum_sum,show columnMass p*columnMass q =
    ∑ i ∈ p.support,∑ j ∈ q.support,(p.coeff i).natAbs*(q.coeff j).natAbs by
    simpa only [columnMass,sum_def,sum_mul,mul_sum] using (sum_comm
      (s := q.support) (t := p.support)
      (f := fun j i => (p.coeff i).natAbs*(q.coeff j).natAbs))]
  apply (massSum _ _).trans
  refine sum_le_sum fun i _ => ?_
  rw [sum_def]
  exact (massSum _ _).trans (sum_le_sum (fun j _ => by rw [massMonomial,Int.natAbs_mul]))

private theorem massExpand (p : ℤ[X]) (k : ℕ) : columnMass (expand ℤ k p) ≤ columnMass p := by
  have h : expand ℤ k p = ∑ i ∈ p.support,monomial (i*k) (p.coeff i) := by
    conv_lhs => arg 2; rw [←sum_monomial_eq p]
    simp only [sum_def,map_sum,expand_monomial]
  rw [h,columnMass,sum_def]
  exact (massSum _ _).trans (sum_le_sum (fun i _ => by rw [massMonomial]))

theorem kernelMass : columnMass kernelNumerPoly ≤ 2^76 := by
  have hs : kernelNumerPoly.support ⊆ range 81 := by
    intro i hi
    have hp := (le_natDegree_of_mem_supp _ hi).trans kernelNumerPoly_degree
    exact mem_range.mpr (by omega)
  rw [massSubset _ hs]
  have he (i : ℕ) (hi : i ∈ range 81) : kernelNumerPoly.coeff i = kernelNumer i := by
    rw [kernelNumerPoly_finite,finiteColumn_coeff,ite_eq_left (mem_range.mp hi)]
  simpa only [sum_congr rfl (fun i hi => congrArg Int.natAbs (he i hi))] using kernelNumer_mass

theorem kernel4Mass : columnMass kernelNumerPoly4 ≤ 2^304 := by
  have hh (k : ℕ) : columnMass (expand ℤ k kernelNumerPoly) ≤ 2^76 :=
    (massExpand _ _).trans kernelMass
  unfold kernelNumerPoly4
  have h2 := (massMul kernelNumerPoly (expand ℤ 2 kernelNumerPoly)).trans (Nat.mul_le_mul kernelMass (hh 2))
  have h4 := (massMul (kernelNumerPoly * expand ℤ 2 kernelNumerPoly)
    (expand ℤ 4 kernelNumerPoly)).trans (Nat.mul_le_mul h2 (hh 4))
  have h8 := (massMul (kernelNumerPoly * expand ℤ 2 kernelNumerPoly * expand ℤ 4 kernelNumerPoly)
    (expand ℤ 8 kernelNumerPoly)).trans (Nat.mul_le_mul h4 (hh 8))
  exact h8.trans (by rw [←pow_add,←pow_add,←pow_add])

private theorem sumAbs {α : Type*} (s : Finset α) (a : α → ℤ) :
    (∑ i ∈ s,a i).natAbs ≤ ∑ i ∈ s,(a i).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simpa only [sum_insert hi] using (Int.natAbs_add_le (a i) (∑ j ∈ s,a j)).trans (Nat.add_le_add_left ih _)

theorem coeffMulBound (a k : ℤ[X]) {A : ℕ} (ha : ∀ i,(a.coeff i).natAbs≤A) (i : ℕ) :
    ((a*k).coeff i).natAbs ≤ A*columnMass k := by
  rw [mul_comm a k,coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ (fun u v => k.coeff u*a.coeff v)]
  apply (sumAbs _ _).trans
  have ht : ∑ j ∈ range (i+1),(k.coeff j).natAbs ≤ columnMass k := by
    rw [massSubset k Finset.subset_union_right]
    exact sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun _ _ _ => Nat.zero_le _)
  calc
    _ ≤ ∑ j ∈ range (i+1),A*(k.coeff j).natAbs := by
      refine sum_le_sum fun j _ => ?_
      rw [Int.natAbs_mul,Nat.mul_comm (k.coeff j).natAbs]
      exact Nat.mul_le_mul_right _ (ha (i-j))
    _ ≤ A*columnMass k := by rw [←mul_sum]; exact Nat.mul_le_mul_left _ ht

def project16 (width fine first len : ℕ) (pos neg : ℕ) : ℕ :=
  let p := widen width 640 (fine.log2+1) fine pos
  let n := widen width 640 (fine.log2+1) fine neg
  let k := integerKernel4Value (2^640)
  projectPrice 640 300 16 first len (fine+1200) (2^339) p n k.toNat (-k).toNat

set_option maxRecDepth 4096 in
theorem project16_digit_lt {width fine first len pos neg i : ℕ} (hi : i<len) :
    get 640 (project16 width fine first len pos neg) i < 2^340 := by
  unfold project16 projectPrice divideDigits
  rw [get_rounded (by decide : 0<640) (by decide : 300≤640) hi]
  apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
  rw [←pow_add]
  exact get_lt ..

theorem project16_get {width fine first len pos neg i : ℕ}
    (hw : width≤640) (hn : 0<fine)
    (hc : ∀ j<fine, ((get width pos j:ℤ)-get width neg j).natAbs≤2^334)
    (hi : i<len) (hj : first+16*i<fine+1200) :
    (get 640 (project16 width fine first len pos neg) i:ℤ)-2^339 =
      (finiteColumn fine (fun j => (get width pos j:ℤ)-get width neg j) * kernelNumerPoly4).coeff
        (first+16*i)/2^300 := by
  let a := finiteColumn fine (fun j => (get width pos j:ℤ)-get width neg j)
  have hlen : fine≤2^(fine.log2+1) := Nat.lt_log2_self.le
  have ha : a.eval (2^640) = (widen width 640 (fine.log2+1) fine pos:ℤ)-
      widen width 640 (fine.log2+1) fine neg := by
    rw [show a = finiteColumn fine _ from rfl,finiteColumn_signed_eval,widen_eq hw (by decide) hlen,
      widen_eq hw (by decide) hlen]
  have hk : kernelNumerPoly4.eval (2^640) =
      ((integerKernel4Value (2^640)).toNat:ℤ)-(-integerKernel4Value (2^640)).toNat := by
    rw [Int.toNat_sub_toNat_neg,integerKernel4Value_eval]
  have hdegree : ∀ j≥fine+1200,(a*kernelNumerPoly4).coeff j=0 := by
    have hA : a.natDegree≤fine-1 := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro j h
      rw [finiteColumn_coeff,ite_eq_right (by omega : ¬j<fine)]
    have h := natDegree_mul_le.trans (Nat.add_le_add hA kernelNumerPoly4_degree)
    exact fun j hj => coeff_eq_zero_of_natDegree_lt (by omega)
  have hcap (j : ℕ) : ((a*kernelNumerPoly4).coeff j).natAbs ≤ 2^638 := by
    have ha' (t : ℕ) : (a.coeff t).natAbs≤2^334 := by
      rw [finiteColumn_coeff]
      split
      · exact hc _ (by assumption)
      · exact Nat.zero_le _
    exact (coeffMulBound a kernelNumerPoly4 ha' j).trans <|
      (Nat.mul_le_mul_left _ kernel4Mass).trans (by rw [←pow_add])
  have hb (j : ℕ) : 0≤(((2^339*2^300:ℕ):ℤ)+(a*kernelNumerPoly4).coeff j) := by
    have h := hcap j
    norm_num
    omega
  have hf (j : ℕ) : (((2^339*2^300:ℕ):ℤ)+(a*kernelNumerPoly4).coeff j)<(2:ℤ)^640 := by
    have h := hcap j
    norm_num
    omega
  unfold project16
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using
    projectPrice_get (by decide : 0<640) (by decide : 300≤640) (by decide : 0<16)
      a kernelNumerPoly4 _ _ _ _ ha hk hdegree (fun j _ => hb j) (fun j _ => hf j) hi hj

end Physical186.Coarse
end

section
open PrimeGap186 Polynomial Finset
namespace Physical186.Coarse
open PackedNat
noncomputable section

def blockWidth : ℕ := 592
def frac : ℕ := 256
def base : ℕ := 2^blockWidth
def half : ℕ := 2^(blockWidth-1)
def coarseScale : ℕ := 2^frac
def atomDrop : ℕ := 224+296-frac
def coarseLen (stop : ℕ) := (stop+15)/16 + 1640
def regRange (n : ℕ) := 1 <<< (blockWidth*n)
def regMask (n : ℕ) := regRange n - 1
def broadcast (n : ℕ) (u : ℕ) := u * DickmanNat.rep blockWidth n
def centered (n bias value : ℕ) := (value+regRange n - broadcast n bias) &&& regMask n
structure Column where
  packed : ℕ
  mass : ℕ
  loss : ℕ

def empty : Column := ⟨0,0,0⟩

def projectAtom (first length x : ℕ) : ℕ :=
  let len := (first+length+1240+15)/16
  let width := blockWidth
  let total := first+length+1240
  let y := widen 480 width (length.log2+1) length x <<< (width*(first+40))
  let k := integerKernel4Value (2^width)
  projectPrice width atomDrop 16 0 len total (2^(width-1-atomDrop)) y 0 k.toNat (-k).toNat

def plus (n : ℕ) (a b : Column) : Column :=
  ⟨(a.packed+b.packed) &&& regMask n,a.mass+b.mass,a.loss+b.loss⟩

def scaled (n c : ℕ) (a : Column) : Column :=
  ⟨(c*a.packed) &&& regMask n,c*a.mass,c*a.loss⟩

def upperDivide (v : ℕ) := (v+coarseScale-1) >>> frac

def roundedProduct (n x y : ℕ) :=
  let t := floorPacked frac (x*y+broadcast n half) (highMask blockWidth frac n)
  centered n (half >>> frac) t

def times (n : ℕ) (a b : Column) : Column :=
  ⟨roundedProduct n a.packed b.packed,upperDivide (a.mass*b.mass)+n,
    upperDivide (a.loss*(b.mass+b.loss)+a.mass*b.loss)+n⟩


end
end Physical186.Coarse
end

section
open PrimeGap186 Polynomial Finset
namespace Physical186.Coarse
open PackedNat
noncomputable section

def represented (n : ℕ) (a : ℕ → ℤ) : ℤ := ∑ i ∈ range n,a i*(base:ℤ)^i
def Equivalent (n x : ℕ) (a : ℕ → ℤ) : Prop :=
  (x:ℤ) ≡ represented n a [ZMOD (regRange n:ℤ)]

structure Encoding (n : ℕ) (x : Column) (a : ℕ → ℤ) : Prop where
  encoded : Equivalent n x.packed a
  total : ∑ i ∈ range n,(a i).natAbs ≤ x.mass

def discrepancy (n : ℕ) (A : ℂ[X]) (a : ℕ → ℤ) : ℝ :=
  ∑ i ∈ range n,‖(coarseScale:ℂ)*A.coeff i - (a i:ℂ)‖

def Tracks (n : ℕ) (A : ℂ[X]) (x : Column) : Prop :=
  ∃ a : ℕ → ℤ, Encoding n x a ∧ discrepancy n A a ≤ x.loss

theorem range_eq (n : ℕ) : regRange n = base^n := by
  rw [regRange,Nat.shiftLeft_eq,one_mul,pow_mul,base]

theorem mask_eq (x n : ℕ) : x &&& regMask n = x % regRange n := by
  rw [regMask,regRange,Nat.shiftLeft_eq,one_mul,Nat.and_two_pow_sub_one_eq_mod]

theorem mask_congr (x n : ℕ) : ((x &&& regMask n:ℕ):ℤ) ≡ (x:ℤ) [ZMOD (regRange n:ℤ)] := by
  rw [mask_eq,Int.natCast_emod]
  exact Int.mod_modEq _ _

theorem encoded_flat (n x : ℕ) :
    Equivalent n x (fun i => (get blockWidth x i : ℤ)) := by
  unfold Equivalent represented
  have hp := congrArg (Nat.cast : ℕ → ℤ) (pack_get blockWidth n x)
  simp only [pack,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Int.natCast_emod] at hp
  rw [range_eq,base]
  push_cast
  rw [hp]
  exact (Int.mod_modEq _ _).symm

theorem broadcast_pack (n b : ℕ) : broadcast n b = pack base n (fun _ => b) := by
  rw [broadcast,mul_comm,DickmanNat.rep_eq_pack (by decide : 0<blockWidth)]
  rw [DickmanNat.pack_eq_packedNat,base]

theorem represented_broadcast (n b : ℕ) :
    (broadcast n b:ℤ) = represented n (fun _ => b) := by
  rw [broadcast_pack,pack,represented]
  push_cast
  rfl

theorem represented_add (n : ℕ) (a b : ℕ → ℤ) :
    represented n (fun i => a i + b i) = represented n a + represented n b := by
  simp only [represented,add_mul,sum_add_distrib]

theorem represented_scale (n c : ℕ) (a : ℕ → ℤ) :
    represented n (fun i => c * a i) = (c:ℤ) * represented n a := by
  simp only [represented,mul_sum,mul_assoc]

theorem Equivalent.centered {n x : ℕ} {a : ℕ → ℤ} (ha : Equivalent n x a)
    (b : ℕ) (hb : b < base) :
    Equivalent n (centered n b x) (fun i => a i - (b:ℤ)) := by
  have hl : broadcast n b < regRange n := by
    rw [broadcast_pack,range_eq]
    exact pack_lt _ fun _ _ => hb
  unfold Equivalent Physical186.Coarse.centered
  refine (mask_congr _ _).trans ?_
  rw [Int.ofNat_sub (show broadcast n b ≤ x+regRange n by omega),Int.natCast_add]
  have hh : (regRange n:ℤ) ≡ 0 [ZMOD (regRange n:ℤ)] := by simp [Int.ModEq]
  have e := (Int.ModEq.add ha hh).sub (Int.ModEq.refl (n := (regRange n:ℤ)) (broadcast n b:ℤ))
  simpa only [add_zero,represented,sub_mul,sum_sub_distrib,represented_broadcast] using e

theorem represented_eval (n : ℕ) (a : ℕ → ℤ) :
    represented n a = (finiteColumn n a).eval (base:ℤ) := by
  rw [represented,base,Nat.cast_pow,Nat.cast_ofNat,finiteColumn_eval]

theorem eval_mod_low (n : ℕ) (f : ℤ[X]) :
    f.eval (base:ℤ) ≡ represented n f.coeff [ZMOD (regRange n:ℤ)] := by
  rw [eval_eq_sum_range' (show f.natDegree < n+(f.natDegree+1) by omega),sum_range_add]
  apply Int.modEq_iff_dvd.mpr
  unfold represented
  rw [show ∀ u v:ℤ, u - (u+v) = -v by intros; ring]
  apply dvd_neg.mpr
  refine Finset.dvd_sum fun i _ => dvd_mul_of_dvd_right ?_ _
  rw [range_eq,Nat.cast_pow,pow_add]
  exact dvd_mul_right .. 

theorem Equivalent.congr {n x : ℕ} {a b : ℕ → ℤ} (ha : Equivalent n x a)
    (h : ∀ i<n,a i=b i) : Equivalent n x b := by
  have he : represented n a=represented n b := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [h _ (Finset.mem_range.mp hi)]
  unfold Equivalent at *
  rwa [← he]

theorem Equivalent.add {n x y : ℕ} {a b : ℕ → ℤ} (ha : Equivalent n x a)
    (hb : Equivalent n y b) : Equivalent n (x+y) (fun i => a i+b i) := by
  unfold Equivalent
  rw [Nat.cast_add,represented_add]
  exact Int.ModEq.add ha hb

theorem Equivalent.scale {n x : ℕ} {a : ℕ → ℤ} (ha : Equivalent n x a)
    (c : ℕ) : Equivalent n (c*x) (fun i => c * a i) := by
  unfold Equivalent
  rw [Nat.cast_mul,represented_scale]
  exact Int.ModEq.mul (Int.ModEq.refl _) ha

theorem Equivalent.mul {n x y : ℕ} {a b : ℕ → ℤ} (ha : Equivalent n x a)
    (hb : Equivalent n y b) :
    Equivalent n (x*y) (finiteColumn n a * finiteColumn n b).coeff := by
  unfold Equivalent
  rw [Nat.cast_mul]
  refine (Int.ModEq.mul ha hb).trans ?_
  rw [represented_eval,represented_eval,← eval_mul]
  exact eval_mod_low .. 

theorem Equivalent.clip {n x : ℕ} {a : ℕ → ℤ} (ha : Equivalent n x a) :
    Equivalent n (x &&& regMask n) a := (mask_congr _ _).trans ha

end
end Physical186.Coarse
end

section
open PrimeGap186 Polynomial Finset
namespace Physical186.Coarse
open PackedNat
noncomputable section

theorem represented_congr {n : ℕ} {a b : ℕ → ℤ} (h : ∀ i<n,a i=b i) :
    represented n a = represented n b := by
  apply Finset.sum_congr rfl
  intro i hi
  rw [h _ (Finset.mem_range.mp hi)]

theorem get_of_equiv {n x i : ℕ} {a : ℕ → ℤ} (ha : Equivalent n x a)
    (hfit : ∀ j<n,0 ≤ a j ∧ a j < (base:ℤ)) (hi : i<n) :
    (get blockWidth x i:ℤ) = a i := by
  let f := fun j => (a j).toNat
  have hf : ∀ j<n,f j < base := by
    intro j hj
    have hh := hfit j hj
    unfold f
    omega
  have hpack : represented n a = ((pack base n f:ℕ):ℤ) := by
    rw [pack,represented,Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Nat.cast_mul,Nat.cast_pow,Int.toNat_of_nonneg (hfit j (mem_range.mp hj)).1]
  have hh : x % regRange n = pack base n f := by
    have ht : (x:ℤ) % regRange n = represented n a % regRange n := ha
    rw [hpack,← Int.natCast_emod,← Int.natCast_emod] at ht
    have hu := Int.natCast_inj.mp ht
    rwa [Nat.mod_eq_of_lt (show pack base n f < regRange n by rw [range_eq];exact pack_lt _ hf)] at hu
  have hu : pack base n (get blockWidth x) = pack base n f := by
    rw [← hh,range_eq,base,pack_get]
  have hw := congrArg (fun v => get blockWidth v i) hu
  change get blockWidth (pack (2^blockWidth) n _) i = get blockWidth (pack (2^blockWidth) n _) i at hw
  rw [get_pack hi _ (fun _ _ => get_lt ..),get_pack hi _ hf] at hw
  change get blockWidth x i = (a i).toNat at hw
  rw [hw,Int.toNat_of_nonneg (hfit i hi).1]

theorem half_twice : half+half=base := by decide +kernel

theorem biased_get {n x i : ℕ} {a : ℕ → ℤ} (ha : Equivalent n x a)
    (hfit : ∀ j<n,(a j).natAbs < half) (hi : i<n) :
    (get blockWidth (x+broadcast n half) i:ℤ)=a i+half := by
  have hb : Equivalent n (broadcast n half) (fun _ => half) :=
    (show (broadcast n half:ℤ) ≡ _ [ZMOD (regRange n:ℤ)] by
      rw [represented_broadcast])
  apply get_of_equiv (ha.add hb) _ hi
  intro j hj
  have h := hfit j hj
  have := half_twice
  omega

theorem half_shift : (half >>> frac)*coarseScale = half := by decide +kernel

theorem Equivalent.round {n x : ℕ} {a : ℕ → ℤ} (ha : Equivalent n x a)
    (hfit : ∀ j<n,(a j).natAbs < half) :
    Equivalent n (Physical186.Coarse.centered n (half >>> frac)
      (floorPacked frac (x+broadcast n half) (highMask blockWidth frac n)))
      (fun j => a j / (coarseScale:ℤ)) := by
  refine ((encoded_flat _ _).centered _ (by decide +kernel : half >>> frac < base)).congr ?_
  intro i hi
  rw [get_rounded (by decide : 0 < blockWidth) (by decide : frac≤blockWidth) hi,
    Int.natCast_ediv,biased_get ha hfit hi]
  have hb : (half:ℤ) = ((half >>> frac:ℕ):ℤ)*(coarseScale:ℤ) :=
    by exact_mod_cast half_shift.symm
  change (a i + (half:ℤ)) / (coarseScale:ℤ) - _ = _
  rw [hb,Int.add_mul_ediv_right _ _ (by decide +kernel : (coarseScale:ℤ)≠0)]
  ring

theorem Equivalent.roundedProduct {n x y : ℕ} {a b : ℕ → ℤ}
    (ha : Equivalent n x a) (hb : Equivalent n y b)
    (hfit : ∀ j<n, ((finiteColumn n a*finiteColumn n b).coeff j).natAbs < half) :
    Equivalent n (roundedProduct n x y)
      (fun i => (finiteColumn n a*finiteColumn n b).coeff i / (coarseScale:ℤ)) :=
  (ha.mul hb).round hfit
end
end Physical186.Coarse
end

section
open PrimeGap186 Polynomial Finset
namespace Physical186.Coarse
noncomputable section
theorem sum_conv_bound (n : ℕ) (f g : ℕ → ℝ) (hf : ∀ i,0≤f i) (hg : ∀ i,0≤g i) :
    ∑ k ∈ range n, ∑ i ∈ range (k+1), f i * g (k-i) ≤
      (∑ i ∈ range n,f i)*(∑ i ∈ range n,g i) := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    have he : (∑ k ∈ range (n+1), ∑ i ∈ range (k+1), f i*g (k-i)) =
        f 0 * (∑ i ∈ range (n+1),g i) +
        ∑ k ∈ range n,∑ i ∈ range (k+1),f (i+1)*g (k-i) := by
      have term (k : ℕ) :
          (∑ i ∈ range (k+1), f i * g (k-i)) =
          (∑ i ∈ range k, f (i+1) * g (k-(i+1))) + f 0*g k := by
        rw [sum_range_succ',Nat.sub_zero]
      simp_rw [term]
      rw [sum_add_distrib,← mul_sum,add_comm]
      congr 1
      rw [sum_range_succ']
      simp
    rw [he,sum_range_succ' f,add_mul,add_comm _ (f 0 * _)]
    refine add_le_add le_rfl ((ih (fun i => f (i+1)) (fun _ => hf _)).trans ?_)
    exact mul_le_mul_of_nonneg_left (by rw [sum_range_succ]; exact le_add_of_nonneg_right (hg _))
      (sum_nonneg (fun i _ => hf _))

def energy (n : ℕ) (A : ℂ[X]) : ℝ := ∑ i ∈ range n,‖A.coeff i‖

theorem energy_nonneg (n : ℕ) (A : ℂ[X]) : 0 ≤ energy n A :=
  sum_nonneg fun _ _ => norm_nonneg _

theorem energy_add (n : ℕ) (A B : ℂ[X]) :
    energy n (A+B) ≤ energy n A + energy n B := by
  rw [energy,energy,energy,← sum_add_distrib]
  exact sum_le_sum fun i _ => by rw [coeff_add]; exact norm_add_le ..

theorem energy_sub (n : ℕ) (A B : ℂ[X]) :
    energy n (A-B) ≤ energy n A + energy n B := by
  rw [energy,energy,energy,← sum_add_distrib]
  exact sum_le_sum fun i _ => by rw [coeff_sub]; exact norm_sub_le ..

theorem energy_scale (n : ℕ) (A : ℂ[X]) (c : ℕ) :
    energy n (C (c:ℂ)*A) = (c:ℝ)*energy n A := by
  simp only [energy,coeff_C_mul,norm_mul,Complex.norm_natCast,mul_sum]

theorem energy_mul (n : ℕ) (A B : ℂ[X]) :
    energy n (A*B) ≤ energy n A*energy n B := by
  refine le_trans ?_ (sum_conv_bound n (fun i => ‖A.coeff i‖) (fun i => ‖B.coeff i‖)
    (fun i => norm_nonneg _) (fun i => norm_nonneg _))
  refine sum_le_sum fun i _ => ?_
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun u v => A.coeff u*B.coeff v)]
  exact (norm_sum_le ..).trans (le_of_eq (sum_congr rfl fun _ _ => norm_mul ..))

def liftInteger (a : ℤ[X]) := a.map (Int.castRingHom ℂ)

def signal (n : ℕ) (a : ℕ → ℤ) := liftInteger (finiteColumn n a)

theorem signal_coeff (n : ℕ) (a : ℕ → ℤ) (i : ℕ) (hi : i<n) :
    (signal n a).coeff i = (a i:ℂ) := by
  rw [signal,liftInteger,coeff_map,finiteColumn_coeff,ite_eq_left hi]
  rfl

theorem energy_signal (n : ℕ) (a : ℕ → ℤ) :
    energy n (signal n a) = ((∑ i ∈ range n,(a i).natAbs:ℕ):ℝ) := by
  rw [energy,Nat.cast_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [signal_coeff _ _ _ (mem_range.mp hi)]
  simp

theorem energy_liftInteger (n : ℕ) (a : ℤ[X]) :
    energy n (liftInteger a) = ((∑ i ∈ range n,(a.coeff i).natAbs:ℕ):ℝ) := by
  rw [energy,Nat.cast_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [liftInteger,coeff_map]
  simp

theorem discrepancy_eq (n : ℕ) (A : ℂ[X]) (a : ℕ → ℤ) :
    discrepancy n A a = energy n (C (coarseScale:ℂ)*A - signal n a) := by
  refine sum_congr rfl fun i hi => ?_
  rw [coeff_sub,coeff_C_mul,signal_coeff _ _ _ (mem_range.mp hi)]

theorem Encoding.energy_le {n : ℕ} {a : ℕ → ℤ} {x : Column} (ha : Encoding n x a) :
    energy n (signal n a) ≤ x.mass := by
  rw [energy_signal]
  exact_mod_cast ha.total

theorem Encoding.absolute_mul {n : ℕ} {a b : ℕ → ℤ} {x y : Column}
    (ha : Encoding n x a) (hb : Encoding n y b) :
    (∑ i ∈ range n,((finiteColumn n a*finiteColumn n b).coeff i).natAbs) ≤ x.mass*y.mass := by
  have h := (energy_mul n (signal n a) (signal n b)).trans
    (mul_le_mul ha.energy_le hb.energy_le (energy_nonneg ..) (Nat.cast_nonneg _))
  have he : signal n a*signal n b = liftInteger (finiteColumn n a*finiteColumn n b) := by
    simp only [signal,liftInteger,Polynomial.map_mul]
  rw [he,energy_liftInteger] at h
  exact_mod_cast h

end
end Physical186.Coarse
end

section
open PrimeGap186 Polynomial Finset
namespace Physical186.Coarse
noncomputable section

theorem Tracks.add {n : ℕ} {A B : ℂ[X]} {x y : Column} (ha : Tracks n A x)
    (hb : Tracks n B y) : Tracks n (A+B) (plus n x y) := by
  obtain ⟨a,ha,he⟩ := ha
  obtain ⟨b,hb,hf⟩ := hb
  refine ⟨fun i => a i+b i,⟨(ha.encoded.add hb.encoded).clip,?_⟩,?_⟩
  · refine le_trans ?_ (add_le_add ha.total hb.total)
    rw [← sum_add_distrib]
    exact sum_le_sum fun _ _ => Int.natAbs_add_le ..
  · have h := add_le_add he hf
    simp only [discrepancy,← sum_add_distrib] at h
    refine le_trans ?_ (show _ ≤ ((plus n x y).loss:ℝ) by simpa only [plus,Nat.cast_add] using h)
    apply sum_le_sum
    intro i hi
    rw [coeff_add,Int.cast_add,mul_add,add_sub_add_comm]
    exact norm_add_le ..

theorem Tracks.scale {n : ℕ} {A : ℂ[X]} {x : Column} (ha : Tracks n A x)
    (c : ℕ) : Tracks n (C (c:ℂ)*A) (scaled n c x) := by
  obtain ⟨a,ha,he⟩ := ha
  refine ⟨fun i => (c:ℤ)*a i,⟨(ha.encoded.scale c).clip,?_⟩,?_⟩
  · simp only [Int.natAbs_mul,Int.natAbs_natCast,← mul_sum,scaled]
    exact Nat.mul_le_mul_left _ ha.total
  · simp only [discrepancy,coeff_C_mul,Int.cast_mul,Int.cast_natCast,mul_left_comm (coarseScale:ℂ) (c:ℂ),
      ← mul_sub,norm_mul,Complex.norm_natCast,← mul_sum,scaled,Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)

theorem scale_pos : 0 < coarseScale := by decide +kernel

theorem upperDivide_mul (t : ℕ) : t ≤ upperDivide t * coarseScale := by
  rw [upperDivide,Nat.shiftRight_eq_div_pow]
  have h := Nat.mod_add_div (t+coarseScale-1) coarseScale
  have hm := Nat.mod_lt (t+coarseScale-1) scale_pos
  rw [mul_comm]
  change t ≤ coarseScale * ((t+coarseScale-1)/coarseScale)
  omega

theorem upperDivide_bound (t : ℕ) : (t:ℝ) ≤ (upperDivide t:ℝ) * coarseScale := by
  exact_mod_cast upperDivide_mul t

theorem rounded_integer (z : ℤ) (s : ℕ) (hs : 0<s) :
    ‖(z:ℂ)-(s:ℂ)*((z/(s:ℤ):ℤ):ℂ)‖ ≤ (s:ℝ) := by
  have h : 0<(s:ℤ) := by exact_mod_cast hs
  have e : z - (s:ℤ)*(z/s) = z % s := by rw [Int.emod_def]
  rw [show (z:ℂ)-(s:ℂ)*((z/(s:ℤ):ℤ):ℂ) = ((z % (s:ℤ):ℤ):ℂ) by
    rw [← e];push_cast;rfl]
  rw [Complex.norm_intCast]
  have hl := Int.emod_nonneg z h.ne'
  have hu := Int.emod_lt_of_pos z h
  rw [abs_of_nonneg (by exact_mod_cast hl)]
  exact_mod_cast hu.le

def roundedDigits (f : ℤ[X]) (i : ℕ) : ℤ := f.coeff i / (coarseScale:ℤ)

theorem energy_round (n : ℕ) (f : ℤ[X]) :
    energy n (liftInteger f - C (coarseScale:ℂ)*signal n (roundedDigits f))
      ≤ n*(coarseScale:ℝ) := by
  have he : (n:ℝ)*coarseScale = ∑ _ ∈ range n,(coarseScale:ℝ) := by simp
  rw [he]
  refine sum_le_sum fun i hi => ?_
  rw [coeff_sub,coeff_C_mul,signal_coeff _ _ _ (mem_range.mp hi),liftInteger,coeff_map]
  exact rounded_integer _ _ scale_pos

theorem rounded_mass (n : ℕ) (f : ℤ[X]) (M : ℕ) (hm : energy n (liftInteger f) ≤ M) :
    (∑ i ∈ range n,(roundedDigits f i).natAbs) ≤ upperDivide M+n := by
  have h := energy_sub n (liftInteger f) (liftInteger f-C (coarseScale:ℂ)*signal n (roundedDigits f))
  rw [sub_sub_cancel,energy_scale,energy_signal] at h
  have h₁ := h.trans (add_le_add (hm.trans (upperDivide_bound _)) (energy_round n f))
  rw [← add_mul,mul_comm (coarseScale:ℝ)] at h₁
  have he := le_of_mul_le_mul_right h₁ (by exact_mod_cast scale_pos : 0<(coarseScale:ℝ))
  exact_mod_cast he

theorem Encoding.mul {n : ℕ} {a b : ℕ → ℤ} {x y : Column}
    (ha : Encoding n x a) (hb : Encoding n y b) (h : x.mass*y.mass < half) :
    Encoding n (times n x y) (roundedDigits (finiteColumn n a*finiteColumn n b)) := by
  have hh := ha.absolute_mul hb
  constructor
  · apply Equivalent.roundedProduct ha.encoded hb.encoded
    intro i hi
    exact lt_of_le_of_lt (single_le_sum (f := fun j => ((finiteColumn n a*finiteColumn n b).coeff j).natAbs)
      (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)) (hh.trans_lt h)
  · refine rounded_mass _ _ (x.mass*y.mass) ?_
    rw [energy_liftInteger]
    exact_mod_cast hh

theorem Tracks.mul {n : ℕ} {A B : ℂ[X]} {x y : Column} (ha : Tracks n A x)
    (hb : Tracks n B y) (h : x.mass*y.mass < half) : Tracks n (A*B) (times n x y) := by
  obtain ⟨a,ha,he⟩ := ha
  obtain ⟨b,hb,hf⟩ := hb
  rw [discrepancy_eq] at he hf
  let f := finiteColumn n a * finiteColumn n b
  let S := C (coarseScale:ℂ)
  refine ⟨roundedDigits f,ha.mul hb h,?_⟩
  rw [discrepancy_eq]
  have h₁ : energy n (S*B) ≤ y.mass+(y.loss:ℝ) := by
    have ht := (energy_add n (signal n b) (S*B-signal n b)).trans (add_le_add hb.energy_le hf)
    rwa [add_sub_cancel] at ht
  have h₂ : energy n ((S*A-signal n a)*(S*B)) ≤ (x.loss:ℝ)*(y.mass+(y.loss:ℝ)) :=
    (energy_mul ..).trans (mul_le_mul he h₁ (energy_nonneg ..) (Nat.cast_nonneg _))
  have h₃ : energy n (signal n a*(S*B-signal n b)) ≤ (x.mass:ℝ)*y.loss :=
    (energy_mul ..).trans (mul_le_mul ha.energy_le hf (energy_nonneg ..) (Nat.cast_nonneg _))
  have h₄ := (energy_add ..).trans (add_le_add ((energy_add ..).trans (add_le_add h₂ h₃)) (energy_round n f))
  have h₅ : liftInteger f = signal n a*signal n b := by simp [f,liftInteger,signal,Polynomial.map_mul]
  have hz : 0 < (coarseScale:ℝ) := by exact_mod_cast scale_pos
  rw [h₅] at h₄
  apply le_of_mul_le_mul_right _ hz
  rw [mul_comm _ (coarseScale:ℝ),← energy_scale]
  have hh : S*(S*(A*B)-signal n (roundedDigits f)) =
      (S*A-signal n a)*(S*B)+signal n a*(S*B-signal n b)+
        (signal n a*signal n b - S*signal n (roundedDigits f)) := by ring
  rw [hh]
  refine h₄.trans ?_
  simp only [times,Nat.cast_add,add_mul]
  apply add_le_add _ le_rfl
  simpa only [Nat.cast_mul,Nat.cast_add] using
    upperDivide_bound (x.loss*(y.mass+y.loss)+x.mass*y.loss)

end
end Physical186.Coarse
end

section
namespace Physical186.Coarse
open Polynomial
noncomputable section

def value (s : ℕ) (a : ℂ[X]) (z : ℂ) : ℂ := a.eval z / z^s

def down (k a : ℂ[X]) : ℂ[X] := contract 2 (k*a)

def up (k b : ℂ[X]) : ℂ[X] := C (2:ℂ)⁻¹ * k * expand ℂ 2 b

theorem eval_pair_contract (a : ℂ[X]) (z : ℂ) :
    (contract 2 a).eval (z^2) + (contract 2 a).eval (z^2) = a.eval z + a.eval (-z) := by
  induction a using Polynomial.induction_on' with
  | add a b ha hb =>
    simp only [contract_add (by decide : 2 ≠ 0), eval_add]
    linear_combination ha + hb
  | monomial n r =>
    rcases Nat.even_or_odd n with ⟨m,rfl⟩ | ⟨m,rfl⟩
    · have h : contract 2 (monomial (m+m) r) = monomial m r := by
        ext i
        rw [coeff_contract (by decide), coeff_monomial, coeff_monomial]
        simp only [Finsupp.single_apply, show m+m=i*2 ↔ m=i by omega]
      rw [h]
      simp only [eval_monomial, ← two_mul, pow_mul, neg_sq]
    · have h : contract 2 (monomial (2*m+1) r) = 0 := by
        ext i
        rw [coeff_contract (by decide), coeff_monomial, coeff_zero]
        rw [Finsupp.single_apply, ite_eq_right (by omega)]
      rw [h]
      simp only [eval_zero, eval_monomial, pow_add, pow_mul, neg_sq, pow_one]
      ring

theorem value_mul (s t : ℕ) (a b : ℂ[X]) (z : ℂ) :
    value (s+t) (a*b) z = value s a z * value t b z := by
  rw [value, value, value, eval_mul, pow_add, div_mul_div_comm]

theorem value_sub (s : ℕ) (a b : ℂ[X]) (z : ℂ) :
    value s (a-b) z = value s a z - value s b z := by
  rw [value, value, value, eval_sub, sub_div]

theorem value_down (k a : ℂ[X]) (s t : ℕ) (hst : 2*t=s+40) (z : ℂ) :
    value t (down k a) (z^2) =
      value 40 k z / 2 * value s a z + value 40 k (-z) / 2 * value s a (-z) := by
  have hz : (z^2)^t = z^40*z^s := by rw [← pow_mul, hst, add_comm, pow_add]
  have hn : (z^2)^t = (-z)^40*(-z)^s := by
    rw [← pow_add, add_comm, ← hst, pow_mul, neg_sq]
  have hpair := eval_pair_contract (k*a) z
  rw [eval_mul, eval_mul] at hpair
  have ho (u : ℂ) : value 40 k u / 2 * value s a u =
      (k.eval u*a.eval u)/(u^40*u^s) / 2 := by
    rw [value, value, ← div_mul_div_comm]
    ring
  rw [ho, ho, ← hz, ← hn, ← add_div, ← add_div, ← hpair, value, down]
  ring

theorem value_up (k b : ℂ[X]) (t : ℕ) (z : ℂ) :
    value (2*t+40) (up k b) z = value 40 k z / 2 * value t b (z^2) := by
  simp only [value, up, eval_mul, eval_C, expand_eval, pow_add, pow_mul]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem norm_value (s : ℕ) (a : ℂ[X]) (z : ℂ) (hz : ‖z‖ = 1) :
    ‖value s a z‖ = ‖a.eval z‖ := by
  simp [value, norm_pow, hz]

theorem coeff_le_circle (a : ℂ[X]) (B : ℝ) (h : ∀ z : ℂ, ‖z‖ = 1 → ‖a.eval z‖ ≤ B)
    (i : ℕ) : ‖a.coeff i‖ ≤ B := by
  have hn : 0 ≤ B := (norm_nonneg _).trans (h 1 norm_one)
  by_cases hi : i ∈ a.support
  · have h₁ : ‖a.coeff i‖^2 ≤ ∑ j ∈ a.support, ‖a.coeff j‖^2 :=
      Finset.single_le_sum (f := fun j => ‖a.coeff j‖^2) (fun _ _ => sq_nonneg _) hi
    rw [a.sum_sq_norm_coeff_eq_circleAverage] at h₁
    have h₂ : Real.circleAverage (fun z => ‖a.eval z‖^2) 0 1 ≤ B^2 := by
      apply Real.circleAverage_mono_on_of_le_circle
      · exact ContinuousOn.circleIntegrable' (a.continuous.norm.pow 2).continuousOn
      · intro z hz
        simp only [Metric.mem_sphere, dist_zero_right, abs_one] at hz
        exact pow_le_pow_left₀ (norm_nonneg _) (h z hz) _
    nlinarith
  · rw [Polynomial.notMem_support_iff.mp hi, norm_zero]
    exact hn

theorem coeff_le_of_value_le (s : ℕ) (a : ℂ[X]) (B : ℝ)
    (h : ∀ z : ℂ, ‖z‖ = 1 → ‖value s a z‖ ≤ B) (i : ℕ) : ‖a.coeff i‖ ≤ B := by
  apply coeff_le_circle a B _ i
  intro z hz
  rw [← norm_value s a z hz]
  exact h z hz

def variation (a : ℂ[X]) : ℝ :=
  ∑ i ∈ ((1-X)*a).support, ‖(((1-X)*a) : ℂ[X]).coeff i‖

theorem value_variation (s : ℕ) (a : ℂ[X]) (z : ℂ) (hz : ‖z‖ = 1) :
    ‖1-z‖ * ‖value s a z‖ ≤ variation a := by
  rw [norm_value s a z hz, ← norm_mul,
    show (1-z)*a.eval z = (((1-X)*a) : ℂ[X]).eval z by simp]
  rw [eval_eq_sum, Polynomial.sum]
  apply (norm_sum_le _ _).trans
  simp [norm_pow, hz, variation]

end
end Physical186.Coarse
end

section
namespace Physical186.Coarse

open Finset Polynomial PackedNat SourceCertificate

/-- Sum both signs of a difference in guarded radix lanes. -/
def diffMass (w n x y : ℕ) : ℕ :=
  digitSum w (clipDiff (w-1) n x y) + digitSum w (clipDiff (w-1) n y x)

theorem diffMass_pack {w n : ℕ} (hw : 0 < w) (f g : ℕ → ℕ)
    (hf : ∀ i < n, f i < 2^(w-1)) (hg : ∀ i < n, g i < 2^(w-1))
    (hfg : (∑ i ∈ range n, (f i - g i)) < 2^w-1)
    (hgf : (∑ i ∈ range n, (g i - f i)) < 2^w-1) :
    diffMass w n (pack (2^w) n f) (pack (2^w) n g) =
      ∑ i ∈ range n, ((f i - g i) + (g i - f i)) := by
  have he : w-1+1 = w := by omega
  have hp := clipDiff_eq f g hf hg
  have hq := clipDiff_eq g f hg hf
  rw [he] at hp hq
  rw [diffMass, hp, hq, digitSum_pack _ hfg, digitSum_pack _ hgf, sum_add_distrib]

theorem diffMass_eq {w n x y : ℕ} (hw : 0 < w)
    (hx : x < (2^w)^n) (hy : y < (2^w)^n)
    (hf : ∀ i < n, get w x i < 2^(w-1)) (hg : ∀ i < n, get w y i < 2^(w-1))
    (hfg : (∑ i ∈ range n, (get w x i - get w y i)) < 2^w-1)
    (hgf : (∑ i ∈ range n, (get w y i - get w x i)) < 2^w-1) :
    diffMass w n x y = ∑ i ∈ range n, ((get w x i : ℤ) - get w y i).natAbs := by
  have h := diffMass_pack hw (get w x) (get w y) hf hg hfg hgf
  rw [pack_get, pack_get, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h
  rw [h]
  refine sum_congr rfl fun i _ => ?_
  omega

private def digit (w n x i : ℕ) : ℕ := if i < n then get w x i else 0
private def prev (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => f i

private theorem pack_digit (w W n x : ℕ) :
    pack (2^W) (n+1) (digit w n x) = pack (2^W) n (get w x) := by
  rw [pack, sum_range_succ, show digit w n x n = 0 by simp [digit], zero_mul, add_zero, pack]
  exact sum_congr rfl fun i hi => by rw [digit, ite_eq_left (mem_range.mp hi)]

private theorem pack_prev (w W n x : ℕ) :
    pack (2^W) (n+1) (prev (digit w n x)) =
      pack (2^W) n (get w x) <<< W := by
  rw [Nat.shiftLeft_eq, pack, sum_range_succ', pack, sum_mul]
  simp only [prev, zero_mul, add_zero]
  exact sum_congr rfl fun i hi => by rw [digit, ite_eq_left (mem_range.mp hi), pow_succ, ← mul_assoc]

/-- Exact variation of a nonnegative packed vector with zero endpoints. -/
def varBound (w n x : ℕ) : ℕ :=
  let k := Nat.clog 2 (n+1)
  let W := w+k+2
  let z := widen w W k n x
  diffMass W (n+1) z (z <<< W)

/-- Variation using the guard already present in a sufficiently wide row. -/
def varFast (w n x : ℕ) : ℕ := diffMass w (n+1) x (x <<< w)

private theorem digit_lt (w n x i : ℕ) : digit w n x i < 2^w := by
  unfold digit
  split
  · exact get_lt ..
  · positivity

private theorem prev_lt {f : ℕ → ℕ} {B : ℕ} (hB : 0 < B) (h : ∀ i, f i < B) (i : ℕ) :
    prev f i < B := by cases i with | zero => exact hB | succ i => exact h i

private theorem sum_diffs_lt {n w k : ℕ} (hn : n ≤ 2^k) {f g : ℕ → ℕ}
    (hf : ∀ i, f i < 2^w) :
    (∑ i ∈ range n, (f i - g i)) < 2^(w+k+2)-1 := by
  calc
    _ ≤ ∑ _i ∈ range n, (2:ℕ)^w :=
      sum_le_sum fun i _ => (Nat.sub_le ..).trans (hf i).le
    _ = n * 2^w := by simp
    _ ≤ 2^k * 2^w := Nat.mul_le_mul_right _ hn
    _ < 2^(w+k+2)-1 := by
      rw [mul_comm, ← pow_add, pow_add 2 (w+k) 2, show (2:ℕ)^2 = 4 by decide]
      have := Nat.two_pow_pos (w+k)
      omega

theorem varBound_eq (w n x : ℕ) :
    varBound w n x =
      ∑ i ∈ range (n+1), ((digit w n x i - prev (digit w n x) i) +
        (prev (digit w n x) i - digit w n x i)) := by
  let k := Nat.clog 2 (n+1)
  have hk : n+1 ≤ 2^k := Nat.le_pow_clog (by decide) _
  have h₁ (i : ℕ) : digit w n x i < 2^w := digit_lt ..
  have h₂ (i : ℕ) : prev (digit w n x) i < 2^w := prev_lt (Nat.two_pow_pos w) h₁ i
  have h₃ : (2:ℕ)^w ≤ 2^(w+k+2-1) := Nat.pow_le_pow_right (by decide) (by omega)
  change diffMass (w+k+2) (n+1) _ _ = _
  rw [widen_eq (by omega : w ≤ w+k+2) (by omega : 0 < w+k+2) (by omega : n ≤ 2^k)]
  rw [← pack_prev, ← pack_digit]
  exact diffMass_pack (by omega) _ _ (fun i _ => (h₁ i).trans_le h₃)
    (fun i _ => (h₂ i).trans_le h₃) (sum_diffs_lt hk h₁) (sum_diffs_lt hk h₂)

private theorem digit_sum (w n x : ℕ) :
    (∑ i ∈ range (n+1), digit w n x i) = ∑ i ∈ range n, get w x i := by
  rw [sum_range_succ, show digit w n x n = 0 by simp [digit], add_zero]
  exact sum_congr rfl fun i hi => by simp [digit,mem_range.mp hi]

private theorem prev_sum (w n x : ℕ) :
    (∑ i ∈ range (n+1), prev (digit w n x) i) = ∑ i ∈ range n, get w x i := by
  rw [sum_range_succ']
  simp only [prev, add_zero]
  exact sum_congr rfl fun i hi => by simp [digit,mem_range.mp hi]

theorem varFast_eq {w n x : ℕ} (hw : 0 < w) (hx : x < (2^w)^n)
    (hm : (∑ i ∈ range n, get w x i) < 2^(w-1)) : varFast w n x = varBound w n x := by
  have hb : (2:ℕ)^(w-1) ≤ 2^w-1 := by
    rw [show w = (w-1)+1 by omega, pow_succ]
    simp only [Nat.add_sub_cancel]
    have := Nat.two_pow_pos (w-1)
    omega
  have bound (f : ℕ → ℕ) (hf : (∑ i ∈ range (n+1), f i) < 2^(w-1))
      (g : ℕ → ℕ) :
      (∀ i < n+1, f i < 2^(w-1)) ∧ (∑ i ∈ range (n+1), (f i - g i)) < 2^w-1 := by
    refine ⟨fun i hi => (single_le_sum (f := f) (fun j _ => Nat.zero_le (f j)) (mem_range.mpr hi)).trans_lt hf,
      (sum_le_sum fun _ _ => Nat.sub_le ..).trans_lt (hf.trans_le hb)⟩
  have hf := bound _ ((digit_sum w n x) ▸ hm) (prev (digit w n x))
  have hg := bound _ ((prev_sum w n x) ▸ hm) (digit w n x)
  rw [varBound_eq, varFast]
  have hp : pack (2^w) n (get w x) = x := by rw [pack_get, Nat.mod_eq_of_lt hx]
  have hq := diffMass_pack hw _ _ hf.1 hg.1 hf.2 hg.2
  rwa [pack_prev, pack_digit, hp] at hq

private theorem coeff_row (w b n : ℕ) (a : Row) (i : ℕ) :
    ((∑ j : Fin n, (C (estimate w b n a j) * X^j.val) : ℝ[X]).map
      Complex.ofRealHom).coeff i = (((digit w n a.packed i : ℝ) / 2^b : ℝ) : ℂ) := by
  rw [coeff_map]
  simp only [finsetSum_coeff, coeff_C_mul_X_pow]
  by_cases hi : i < n
  · rw [sum_eq_single (⟨i,hi⟩ : Fin n)]
    · simp [digit,hi,estimate,PackedNat.scaled]
    · intro j _ hj
      rw [ite_eq_right]
      exact fun h => hj (Fin.ext h.symm)
    · simp
  · rw [sum_eq_zero]
    · simp [digit,hi]
    · intro j _
      rw [ite_eq_right]
      exact fun h => hi (h.symm ▸ j.isLt)

private theorem coeff_row_diff (w b n : ℕ) (a : Row) (i : ℕ) :
    ((1-X) * (∑ j : Fin n, (C (estimate w b n a j) * X^j.val) : ℝ[X]).map
      Complex.ofRealHom).coeff i =
      ((((digit w n a.packed i : ℝ) - prev (digit w n a.packed) i) / 2^b : ℝ) : ℂ) := by
  rw [sub_mul, one_mul, coeff_sub]
  cases i with
  | zero => rw [coeff_X_mul_zero, sub_zero, coeff_row, prev, Nat.cast_zero, sub_zero]
  | succ i => rw [coeff_X_mul, coeff_row, coeff_row, prev, sub_div, Complex.ofReal_sub]

private theorem abs_nat_sub (a b : ℕ) :
    |(a : ℝ) - b| = (((a-b)+(b-a):ℕ) : ℝ) := by
  rcases le_total a b with h | h
  · rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h, abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr h))]
    ring
  · rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]

theorem variation_estimate_eq (w b n offset : ℕ) (a : Row) :
    variation ((∑ j : Fin n, (C (estimate w b n a j) * X^j.val) : ℝ[X]).map
      Complex.ofRealHom * X^offset) = (varBound w n a.packed : ℝ) / 2^b := by
  let q : ℂ[X] := (∑ j : Fin n, (C (estimate w b n a j) * X^j.val) : ℝ[X]).map Complex.ofRealHom
  let p : ℂ[X] := (1-X)*q
  have hc (i : ℕ) : p.coeff i =
      ((((digit w n a.packed i : ℝ) - prev (digit w n a.packed) i) / 2^b : ℝ) : ℂ) :=
    coeff_row_diff w b n a i
  have hzero (j : ℕ) (hj : n+1 ≤ j) : p.coeff j = 0 := by
    rw [hc, digit, ite_eq_right (by omega)]
    obtain ⟨i,rfl⟩ : ∃ i, j = i+1 := ⟨j-1, by omega⟩
    simp [prev,digit,show ¬ i < n by omega]
  change variation (q * X^offset) = _
  unfold variation
  rw [← mul_assoc]
  change (∑ i ∈ (p*X^offset).support, ‖(p*X^offset).coeff i‖) = _
  have hs : (p*X^offset).support ⊆ range (offset+(n+1)) := by
    intro i hi
    rw [mem_support_iff] at hi
    refine mem_range.mpr (lt_of_not_ge fun hn => hi ?_)
    rw [coeff_mul_X_pow', ite_eq_left (by omega), hzero (i-offset) (by omega)]
  rw [sum_subset hs (fun i _ hi => by rw [notMem_support_iff.mp hi, norm_zero]), sum_range_add]
  have hpre : (∑ i ∈ range offset, ‖(p*X^offset).coeff i‖) = 0 := by
    apply sum_eq_zero
    intro i hi
    rw [coeff_mul_X_pow', ite_eq_right (Nat.not_le.mpr (mem_range.mp hi)), norm_zero]
  rw [hpre, zero_add, varBound_eq, Nat.cast_sum, sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [add_comm offset i, coeff_mul_X_pow, hc, Complex.norm_real, Real.norm_eq_abs, abs_div,
    abs_of_pos (by positivity : (0:ℝ) < 2^b), abs_nat_sub]

theorem variation_estimate_le {w b n offset : ℕ} {P : ℝ[X]} {a : Row}
    (_h : Sound w b n P a) :
    variation ((∑ j : Fin n, (C (estimate w b n a j) * X^j.val) : ℝ[X]).map
      Complex.ofRealHom * X^offset) ≤ (varBound w n a.packed : ℝ) / 2^b :=
  (variation_estimate_eq w b n offset a).le

theorem variation_estimate_fast {w b n offset : ℕ} {P : ℝ[X]} {a : Row}
    (h : Sound w b n P a) (hw : 0 < w) (hm : a.massBound < 2^(w-1)) :
    variation ((∑ j : Fin n, (C (estimate w b n a j) * X^j.val) : ℝ[X]).map
      Complex.ofRealHom * X^offset) = (varFast w n a.packed : ℝ) / 2^b := by
  rw [variation_estimate_eq, varFast_eq hw h.fits (h.mass_le.trans_lt hm)]

theorem varBound_le_mass (w n x : ℕ) :
    varBound w n x ≤ 2 * ∑ i ∈ range n, get w x i := by
  rw [varBound_eq, sum_add_distrib, two_mul]
  apply add_le_add
  · rw [← digit_sum]
    exact sum_le_sum fun _ _ => Nat.sub_le ..
  · rw [← prev_sum]
    exact sum_le_sum fun _ _ => Nat.sub_le ..

theorem variation_estimate_mass {w b n offset : ℕ} {P : ℝ[X]} {a : Row}
    (h : Sound w b n P a) :
    variation ((∑ j : Fin n, (C (estimate w b n a j) * X^j.val) : ℝ[X]).map
      Complex.ofRealHom * X^offset) ≤ ((2*a.massBound : ℕ) : ℝ) / 2^b := by
  rw [variation_estimate_eq]
  exact div_le_div_of_nonneg_right
    (Nat.cast_le.mpr ((varBound_le_mass w n a.packed).trans (Nat.mul_le_mul_left 2 h.mass_le)))
    (by positivity)

end Physical186.Coarse
end

section
namespace Physical186.Coarse
open Polynomial
noncomputable section

def samples (a : ℂ[X]) : ℕ → ℂ[X]
  | 0 => a
  | j+1 => down massKernel (samples a j)

theorem samples_succ (a : ℂ[X]) (j : ℕ) (z : ℂ) (hz : ‖z‖=1) :
    value 40 (samples a (j+1)) (z^2) =
      (massFilter z : ℂ)*value 40 (samples a j) z +
      (massFilter (-z) : ℂ)*value 40 (samples a j) (-z) := by
  rw [samples, value_down _ _ 40 40 (by decide)]
  rw [show value 40 massKernel z / 2 = (massFilter z : ℂ) from massKernel_eval hz,
    show value 40 massKernel (-z) / 2 = (massFilter (-z) : ℂ) from
      massKernel_eval (by rwa [norm_neg])]

theorem samples_variation {a : ℂ[X]} {V : ℝ} (h : ∀ z : ℂ, ‖z‖ = 1 →
    ‖1-z‖ * ‖value 40 a z‖ ≤ V) (j : ℕ) (z : ℂ) (hz : ‖z‖=1) :
    ‖1-z‖ * ‖value 40 (samples a j) z‖ ≤ 2^j*V := by
  induction j generalizing z with
  | zero => simpa [samples] using h z hz
  | succ j ih =>
    obtain ⟨w,rfl⟩ := IsAlgClosed.exists_pow_nat_eq z (show 0 < 2 by decide)
    have hw : ‖w‖ = 1 := by
      rw [norm_pow] at hz
      nlinarith [norm_nonneg w]
    have hc := ih (-w) (by rwa [norm_neg])
    rw [sub_neg_eq_add] at hc
    have h₁ : ‖1-w‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_one,hw]; norm_num)
    have h₂ : ‖1+w‖ ≤ 2 := (norm_add_le _ _).trans (by rw [norm_one,hw]; norm_num)
    rw [samples_succ a j w hw, show 1-w^2=(1-w)*(1+w) by ring, norm_mul,
      pow_succ', mul_assoc 2 _ V]
    exact variation_down (norm_nonneg _) h₁ (norm_nonneg _) h₂ (massFilter_nonneg _)
      (massFilter_nonneg _) (massFilter_sum hw) (ih w hw) hc

def Certified (d : ℕ) (V : ℝ) (F : ℕ → ℂ[X]) : Prop :=
  ∀ (j : ℕ) (z : ℂ), ‖z‖=1 →
  PairBound ‖1-z‖ ‖1+z‖ (massFilter (-z)) d ((2^j)^d*V)
    (value (40*d) (F j) z) (value (40*d) (F (j+1)) (z^2))

theorem Certified.atom {a : ℂ[X]} {V : ℝ} (h : ∀ z : ℂ, ‖z‖ = 1 →
    ‖1-z‖ * ‖value 40 a z‖ ≤ V) : Certified 1 V (samples a) := by
  intro j z hz
  have hc := samples_variation h j (-z) (by rwa [norm_neg])
  rw [sub_neg_eq_add] at hc
  rw [mul_one, pow_one, samples_succ a j z hz]
  exact pair_atom (norm_nonneg _) (norm_nonneg _) (massFilter_nonneg _) (massFilter_nonneg _)
    (massFilter_sum hz) (samples_variation h j z hz) hc

theorem Certified.input (a : ℂ[X]) :
    Certified 1 (variation a) (samples (a*X^40)) := by
  apply Certified.atom
  intro z hz
  rw [norm_value _ _ _ hz, eval_mul, eval_pow, eval_X, norm_mul, norm_pow, hz, one_pow, mul_one]
  rw [← norm_value 40 _ _ hz]
  exact value_variation 40 a z hz

variable {F G : ℕ → ℂ[X]} {d k : ℕ} {V W : ℝ}

theorem Certified.add (ha : Certified d V F) (hb : Certified d W G) :
    Certified d (V+W) (fun j => F j + G j) := by
  intro j z hz
  have h := PairBound.add (norm_nonneg _) (norm_nonneg _) (ha j z hz) (hb j z hz)
  simpa only [value, eval_add, add_div, mul_add] using h

theorem Certified.mul (ha : Certified d V F) (hb : Certified k W G) :
    Certified (d+k) (V*W) (fun j => F j * G j) := by
  intro j z hz
  rw [mul_add, value_mul, value_mul, pow_add, mul_mul_mul_comm]
  exact PairBound.mul (norm_nonneg _) (norm_nonneg _) (ha j z hz) (hb j z hz)

theorem Certified.scale (ha : Certified d V F) (r : ℝ) (hr : 0 ≤ r) :
    Certified d (r*V) (fun j => C (r : ℂ)*F j) := by
  intro j z hz
  simpa only [value, eval_mul, eval_C, mul_div_assoc, mul_left_comm r]
    using (ha j z hz).scale r hr

theorem Certified.one_step (ha : Certified d V F) (hd : 1 ≤ d) (hD : d ≤ 40)
    (j : ℕ) (z : ℂ) (hz : ‖z‖=1) :
    ‖value (40*d) (F j) z -
      (massFilter z : ℂ) * value (40*d) (F (j+1)) (z^2)‖ ≤ (2*d+1)*((2^j)^d*V) :=
  (ha j z hz).finish (norm_nonneg _) (massFilter_nonneg _) (massFilter_nonneg _)
    (massFilter_sum hz) (circle_order hz) (massFilter_le' hz hD) (massFilter_le hz hD) hd


def restore : ℕ → ℂ[X] → ℂ[X]
  | 0, b => b
  | J+1, b => up massKernel (restore J b)

def origin (s : ℕ) : ℕ → ℕ
  | 0 => s
  | J+1 => 2*origin s J + 40

theorem restore_succ (s J : ℕ) (b : ℂ[X]) (z : ℂ) (hz : ‖z‖=1) :
    value (origin s (J+1)) (restore (J+1) b) z =
      (massFilter z : ℂ) * value (origin s J) (restore J b) (z^2) := by
  rw [restore, origin, value_up,
    show value 40 massKernel z / 2 = (massFilter z : ℂ) from massKernel_eval hz]

theorem Certified.iterate (ha : Certified d V F) (hd : 1 ≤ d) (hD : d ≤ 40)
    (j J : ℕ) (z : ℂ) (hz : ‖z‖=1) :
    ‖value (40*d) (F j) z -
      value (origin (40*d) J) (restore J (F (j+J))) z‖ ≤
      ∑ r ∈ Finset.range J, (2*d+1)*((2^(j+r))^d*V) := by
  induction J generalizing z j with
  | zero => simp [restore, origin]
  | succ J ih =>
    rw [restore_succ _ _ _ _ hz, Finset.sum_range_succ', Nat.add_zero, add_comm (∑ _ ∈ _, _),
      show j+(J+1)=j+1+J by omega]
    have hc : ‖(massFilter z : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (massFilter_nonneg _)]
      linarith [massFilter_sum hz, massFilter_nonneg (-z)]
    apply (norm_sub_le_norm_sub_add_norm_sub _
      ((massFilter z : ℂ)*value (40*d) (F (j+1)) (z^2)) _).trans
    apply add_le_add (ha.one_step hd hD j z hz)
    rw [← mul_sub, norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) hc).trans ?_
    apply (ih (j+1) (z^2) (by rw [norm_pow,hz,one_pow])).trans
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro i _
    rw [show j+(i+1)=j+1+i by omega]

theorem aligned_coeff (a b : ℂ[X]) (s t : ℕ) (B : ℝ)
    (h : ∀ z : ℂ, ‖z‖=1 → ‖value s a z - value t b z‖ ≤ B) (i : ℕ) :
    ‖a.coeff (i+s)-b.coeff (i+t)‖ ≤ B := by
  have he : ∀ z : ℂ, ‖z‖=1 → ‖value (s+t) (a*X^t-b*X^s) z‖ ≤ B := by
    intro z hz
    have hn : z ≠ 0 := by intro hzero; simp [hzero] at hz
    rw [value_sub, value_mul, add_comm s t, value_mul]
    have hx (k : ℕ) : value k (X^k) z = 1 := by
      rw [value, eval_pow, eval_X, div_self (pow_ne_zero _ hn)]
    rw [hx,hx,mul_one,mul_one]
    exact h z hz
  have hb := coeff_le_of_value_le _ _ _ he (i+s+t)
  rw [coeff_sub, coeff_mul_X_pow, show i+s+t=i+t+s by omega, coeff_mul_X_pow] at hb
  exact hb

theorem Certified.project (ha : Certified d V F) (hd : 1 ≤ d) (hD : d ≤ 40)
    (J i : ℕ) :
    ‖(F 0).coeff (i+40*d) - (restore J (F J)).coeff (i+origin (40*d) J)‖ ≤
      ((2*d+1) * ∑ r ∈ Finset.range J, ((2:ℝ)^r)^d) * V := by
  apply aligned_coeff
  intro z hz
  simpa only [zero_add, Finset.mul_sum, Finset.sum_mul, mul_assoc] using
    ha.iterate hd hD 0 J z hz

theorem Certified.project16 (ha : Certified d V F) (hd : d=39 ∨ d=40)
    (i : ℕ) :
    ‖(F 0).coeff (i+40*d) - (restore 4 (F 4)).coeff (i+(640*d+600))‖ ≤
      (82*8^d)*V := by
  have hV : 0 ≤ V := by
    have h := (ha 0 1 norm_one).left
    simp only [pow_zero, one_pow, one_mul] at h
    exact (by positivity : 0 ≤ ‖1-(1:ℂ)‖^d * ‖value (40*d) (F 0) 1‖).trans h
  rw [show 640*d+600=origin (40*d) 4 by simp [origin]; ring]
  apply (ha.project (by omega) (by omega) 4 i).trans
  apply mul_le_mul_of_nonneg_right _ hV
  rcases hd with rfl|rfl <;> norm_num [Finset.sum_range_succ]

end
end Physical186.Coarse
end

section
namespace Physical186.Coarse
open Polynomial
noncomputable section

theorem restore_four (b : ℂ[X]) :
    restore 4 b = C (16:ℂ)⁻¹ * massKernel4 * expand ℂ 16 b := by
  have hc : C (16:ℂ)⁻¹ = (C (2:ℂ)⁻¹)^4 := by
    rw [← map_pow]
    norm_num
  simp only [restore, up, massKernel4, map_mul, expand_C, expand_expand, hc]
  norm_num
  ring

private theorem two_steps {m : ℕ} (hm : m ≠ 0) (k f : ℂ[X]) :
    down k (contract m f) = contract (m*2) (f * expand ℂ m k) := by
  rw [down, mul_comm k, ← contract_mul_expand hm]
  ext i
  rw [coeff_contract (by decide), coeff_contract hm, coeff_contract (by omega)]
  rw [show i*2*m=i*(m*2) by ring]

theorem samples_four (a : ℂ[X]) :
    samples a 4 = contract 16 (a * massKernel4) := by
  have h₁ : samples a 1 = contract 2 (a * massKernel) := by
    rw [samples, samples, down, mul_comm]
  rw [samples, samples, samples, h₁, two_steps (by decide), two_steps (by decide),
    two_steps (by decide)]
  simp only [massKernel4, mul_assoc]
  rfl

theorem Certified.project16_explicit {d : ℕ} {V : ℝ} {F : ℕ → ℂ[X]}
    (ha : Certified d V F) (hd : d=39 ∨ d=40) (i : ℕ) :
    ‖(F 0).coeff (i+40*d) -
      (C (16:ℂ)⁻¹ * massKernel4 * expand ℂ 16 (F 4)).coeff (i+(640*d+600))‖ ≤
      (82*8^d)*V := by
  rw [← restore_four]
  exact ha.project16 hd i

end
end Physical186.Coarse
end

section
namespace Physical186.Coarse
open Polynomial Finset ConvolutionError SourceCertificate
noncomputable section

/-- A local estimate on the retained segment. The auxiliary polynomial Q
    has exact real coefficients at every internal multiplication. -/
structure Budget (n : ℕ) (P Q : ℝ[X]) (M E : ℝ) : Prop where
  lower : ∀ i, 0 ≤ truncate n Q i
  below : ∀ i, truncate n Q i ≤ truncate n P i
  total : ConvolutionError.mass (truncate n Q) ≤ M
  gap : ConvolutionError.mass (truncate n P - truncate n Q) ≤ E

variable {P Q R T : ℝ[X]} {n m : ℕ} {M E U V : ℝ}

theorem Budget.enlarge (h : Budget n P Q M E) (hM : M ≤ U) (hE : E ≤ V) :
    Budget n P Q U V :=
  ⟨h.lower, h.below, h.total.trans hM, h.gap.trans hE⟩

theorem Budget.restrict (h : Budget n P Q M E) (hle : m ≤ n) : Budget m P Q M E := by
  refine ⟨fun i => h.lower ⟨i, i.isLt.trans_le hle⟩,
    fun i => h.below ⟨i, i.isLt.trans_le hle⟩, ?_, ?_⟩
  · apply le_trans _ h.total
    change (∑ i : Fin m, Q.coeff i.val) ≤ ∑ i : Fin n, Q.coeff i.val
    rw [Fin.sum_univ_eq_sum_range Q.coeff, Fin.sum_univ_eq_sum_range Q.coeff]
    exact sum_le_sum_of_subset_of_nonneg (range_mono hle)
      (fun i hi _ => h.lower ⟨i,mem_range.mp hi⟩)
  · apply le_trans _ h.gap
    change (∑ i : Fin m, (P.coeff i.val-Q.coeff i.val)) ≤
      ∑ i : Fin n, (P.coeff i.val-Q.coeff i.val)
    rw [Fin.sum_univ_eq_sum_range (fun i => P.coeff i-Q.coeff i),
      Fin.sum_univ_eq_sum_range (fun i => P.coeff i-Q.coeff i)]
    exact sum_le_sum_of_subset_of_nonneg (range_mono hle)
      (fun i hi _ => sub_nonneg.mpr (h.below ⟨i,mem_range.mp hi⟩))

theorem Budget.add (h : Budget n P Q M E) (g : Budget n R T U V) :
    Budget n (P+R) (Q+T) (M+U) (E+V) := by
  constructor
  · rw [truncate_add]
    exact fun i => add_nonneg (h.lower i) (g.lower i)
  · rw [truncate_add,truncate_add]
    exact fun i => add_le_add (h.below i) (g.below i)
  · rw [truncate_add]
    simpa only [ConvolutionError.mass,Pi.add_apply,sum_add_distrib] using add_le_add h.total g.total
  · rw [truncate_add,truncate_add, add_sub_add_comm]
    simpa only [ConvolutionError.mass,Pi.add_apply,sum_add_distrib] using add_le_add h.gap g.gap

theorem Budget.scale (h : Budget n P Q M E) (a : ℝ) (ha : 0 ≤ a) :
    Budget n (C a * P) (C a * Q) (a*M) (a*E) := by
  constructor
  · rw [truncate_C_mul]
    exact fun i => mul_nonneg ha (h.lower i)
  · rw [truncate_C_mul,truncate_C_mul]
    exact fun i => mul_le_mul_of_nonneg_left (h.below i) ha
  · rw [truncate_C_mul, ConvolutionError.mass, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left h.total ha
  · rw [truncate_C_mul,truncate_C_mul,ConvolutionError.mass]
    simp only [Pi.sub_apply,← mul_sub,← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left h.gap ha

theorem Budget.mul (h : Budget n P Q M E) (g : Budget n R T U V) :
    Budget n (P*R) (Q*T) (M*U) (E*(U+V)+M*V) := by
  have hd : ∀ i, 0 ≤ (truncate n P - truncate n Q) i :=
    fun i => sub_nonneg.mpr (h.below i)
  have he : ∀ i, 0 ≤ (truncate n R - truncate n T) i :=
    fun i => sub_nonneg.mpr (g.below i)
  have hx : ∀ i, 0 ≤ conv (truncate n Q) (truncate n T) i - truncate n (Q*T) i ∧
      conv (truncate n Q) (truncate n T) i - truncate n (Q*T) i ≤ 0 := by
    rw [truncate_mul]; simp
  obtain ⟨hl,hr⟩ := propagated_error h.lower g.lower hd he h.total g.total h.gap g.gap hx
  have h₁ : (fun i => truncate n Q i + (truncate n P - truncate n Q) i) = truncate n P := by
    ext i; simp
  have h₂ : (fun i => truncate n T i + (truncate n R - truncate n T) i) = truncate n R := by
    ext i; simp
  rw [h₁,h₂,← truncate_mul] at hl hr
  refine ⟨?_, fun i => sub_nonneg.mp (hl i), ?_, ?_⟩
  · rw [truncate_mul]
    exact conv_nonneg h.lower g.lower
  · rw [truncate_mul]
    exact (mass_conv_le h.lower g.lower).trans
      (mul_le_mul h.total g.total (mass_nonneg g.lower) ((mass_nonneg h.lower).trans h.total))
  · rw [show E*(U+V)+M*V=E*U+M*V+E*V+(n:ℝ)*0 by ring]
    exact hr

private theorem shift_mass (n l : ℕ) (P : ℝ[X]) :
    ConvolutionError.mass (truncate (l+n) (X^l * P)) = ConvolutionError.mass (truncate n P) := by
  have heq (k : ℕ) (R : ℝ[X]) :
      ConvolutionError.mass (truncate k R) = ∑ i ∈ range k, R.coeff i :=
    Fin.sum_univ_eq_sum_range (fun i => R.coeff i) k
  rw [heq,heq,sum_range_add]
  have he : ∑ i ∈ range l, (X^l*P).coeff i = 0 := by
    apply sum_eq_zero
    intro i hi
    rw [coeff_X_pow_mul', ite_eq_right (Nat.not_le.mpr (mem_range.mp hi))]
  rw [he,zero_add]
  exact sum_congr rfl (fun i _ => by rw [add_comm l i,coeff_X_pow_mul])

theorem Budget.shift (h : Budget n P Q M E) (l : ℕ) :
    Budget (l+n) (X^l * P) (X^l * Q) M E := by
  constructor
  · intro i
    rw [truncate,coeff_X_pow_mul']
    split_ifs with hi
    · exact h.lower ⟨i.val-l,by omega⟩
    · exact le_rfl
  · intro i
    rw [truncate, truncate, coeff_X_pow_mul', coeff_X_pow_mul']
    split_ifs with hi
    · exact h.below ⟨i.val-l,by omega⟩
    · exact le_rfl
  · rw [shift_mass]; exact h.total
  · rw [ConvolutionError.mass]; simp only [Pi.sub_apply,sum_sub_distrib]
    change ConvolutionError.mass (truncate (l+n) (X^l*P))-ConvolutionError.mass (truncate (l+n) (X^l*Q)) ≤ E
    rw [shift_mass, shift_mass]
    simpa [ConvolutionError.mass,sum_sub_distrib] using h.gap

def inputPoly (w b n : ℕ) (a : Row) : ℝ[X] :=
  ∑ i : Fin n, C (estimate w b n a i)*X^i.val

theorem Budget.input {w b : ℕ} {a : Row} (h : Sound w b n P a) :
    Budget n P (inputPoly w b n a) ((a.massBound:ℝ)/2^b) ((a.loss:ℝ)/2^b) := by
  have ht : truncate n (inputPoly w b n a) = estimate w b n a := truncate_poly _ _
  constructor
  · rw [ht]
    exact PackedNat.scaled_nonneg _ _ _ _
  · rw [ht]; exact h.below
  · rw [ht]; exact h.mass_estimate
  · rw [ht]; exact h.loss_le

end
end Physical186.Coarse
end

section
namespace Physical186.Coarse
open Polynomial Finset SourceCertificate

structure Shape where
  first : ℕ
  length : ℕ
  degree : ℕ
  mass : ℕ
  loss : ℕ
  variation : ℕ

def Shape.input (u k : ℕ) (a : Stored) : Shape :=
  ⟨u,a.length,1,a.row.massBound,a.row.loss,k⟩

def Shape.shift (s : Shape) (l : ℕ) : Shape :=
  {s with first := s.first-l, length := l+s.length}

def Shape.scale (s : Shape) (c : ℕ) : Shape :=
  {s with mass := c*s.mass, loss := c*s.loss, variation := c*s.variation}

def Shape.add (s t : Shape) (n : ℕ) : Shape :=
  ⟨s.first,n,s.degree,s.mass+t.mass,s.loss+t.loss,s.variation+t.variation⟩

def Shape.mul (s t : Shape) (n b : ℕ) : Shape :=
  ⟨s.first+t.first,n,s.degree+t.degree,DickmanNat.up (s.mass*t.mass) (2^b),
    DickmanNat.up (s.loss*(t.mass+t.loss)+s.mass*t.loss) (2^b),s.variation*t.variation⟩

noncomputable section

def charge (b : ℕ) (s : Shape) : ℝ := s.variation / ((2:ℝ)^b)^s.degree

def liftReal (Q : ℝ[X]) := Q.map Complex.ofRealHom

/-- P is the original local polynomial, Q the exact evaluation of the graph
    on the rounded inputs, and F is the same graph on projected inputs. -/
structure Spec (b : ℕ) (s : Shape) (P Q : ℝ[X]) (F : ℕ → ℂ[X]) : Prop where
  budget : Budget s.length P Q (s.mass / (2:ℝ)^b) (s.loss / (2:ℝ)^b)
  certified : Certified s.degree (charge b s) F
  fine : F 0 = liftReal Q * X^(s.first+40*s.degree)

variable {b : ℕ} {s t : Shape} {P Q R T : ℝ[X]} {F G : ℕ → ℂ[X]}

theorem Spec.input {w u k : ℕ} {a : Stored} (h : Realizes w b a P)
    (hv : variation (liftReal (inputPoly w b a.length a.row)*X^u) ≤ (k:ℝ)/2^b) :
    Spec b (Shape.input u k a) P (inputPoly w b a.length a.row)
      (samples (liftReal (inputPoly w b a.length a.row) * X^(u+40))) := by
  refine ⟨Budget.input h, ?_, rfl⟩
  apply Certified.atom
  intro z hz
  rw [pow_add,← mul_assoc,norm_value _ _ _ hz,eval_mul,eval_pow,eval_X,norm_mul,norm_pow,
    hz,one_pow,mul_one,← norm_value 40 _ _ hz]
  apply (value_variation _ _ _ hz).trans
  simpa only [charge, Shape.input, pow_one] using hv

theorem Spec.shift (h : Spec b s P Q F) {l : ℕ} (hl : l ≤ s.first) :
    Spec b (s.shift l) (X^l * P) (X^l * Q) F := by
  refine ⟨h.budget.shift l,h.certified,?_⟩
  rw [h.fine]
  simp only [Shape.shift,liftReal,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X]
  rw [mul_comm (X^l),mul_assoc,← pow_add,show l+(s.first-l+40*s.degree)=s.first+40*s.degree by omega]

theorem Spec.scale (h : Spec b s P Q F) (c : ℕ) :
    Spec b (s.scale c) (C (c:ℝ)*P) (C (c:ℝ)*Q) (fun j => C (c:ℂ)*F j) := by
  refine ⟨?_,?_,?_⟩
  · simpa only [Shape.scale, Nat.cast_mul, mul_div_assoc] using
      h.budget.scale c (by positivity)
  · simpa only [Shape.scale, charge, Nat.cast_mul, mul_div_assoc, Complex.ofReal_natCast] using
      h.certified.scale c (by positivity)
  · rw [h.fine]
    simp [liftReal,Shape.scale,mul_assoc]

theorem Spec.add (h : Spec b s P Q F) (g : Spec b t R T G) {n : ℕ}
    (hn : n ≤ s.length) (hn' : n ≤ t.length) (ho : s.first = t.first)
    (hd : s.degree = t.degree) :
    Spec b (s.add t n) (P+R) (Q+T) (fun j => F j+G j) := by
  refine ⟨?_,?_,?_⟩
  · simpa only [Shape.add,Nat.cast_add,add_div] using
      (h.budget.restrict hn).add (g.budget.restrict hn')
  · have hg := g.certified
    unfold charge at hg
    rw [← hd] at hg
    simpa only [Shape.add,charge,Nat.cast_add,add_div] using h.certified.add hg
  · simp [h.fine,g.fine,Shape.add,liftReal,Polynomial.map_add,ho,hd,add_mul]

private theorem rounded_bound (n b : ℕ) :
    (n:ℝ)/2^b/2^b ≤ (DickmanNat.up n (2^b):ℝ)/2^b := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  simpa using DickmanNat.le_up n (2^b) (Nat.two_pow_pos _)

theorem Spec.mul (h : Spec b s P Q F) (g : Spec b t R T G) {n : ℕ}
    (hn : n ≤ s.length) (hn' : n ≤ t.length) :
    Spec b (s.mul t n b) (P*R) (Q*T) (fun j => F j*G j) := by
  refine ⟨?_,?_,?_⟩
  · apply ((h.budget.restrict hn).mul (g.budget.restrict hn')).enlarge
    · apply le_trans _ (rounded_bound (s.mass*t.mass) b)
      push_cast
      exact le_of_eq (by ring)
    · apply le_trans _ (rounded_bound (s.loss*(t.mass+t.loss)+s.mass*t.loss) b)
      push_cast
      exact le_of_eq (by ring)
  · simpa only [Shape.mul,charge,Nat.cast_mul,pow_add,div_mul_div_comm] using
      h.certified.mul g.certified
  · rw [h.fine,g.fine,mul_mul_mul_comm,← pow_add]
    simp only [Shape.mul,liftReal,Polynomial.map_mul]
    rw [show s.first+40*s.degree+(t.first+40*t.degree)=s.first+t.first+40*(s.degree+t.degree)
          by omega]

theorem Spec.coeff (h : Spec b s P Q F) (hd : s.degree=39 ∨ s.degree=40) (i : ℕ) :
    ‖(Q.coeff i:ℂ) -
      (restore 4 (F 4)).coeff (i+(640*s.degree+600+s.first))‖ ≤
      (82*8^s.degree)*charge b s := by
  have hc := h.certified.project16 hd (i+s.first)
  rw [h.fine, add_assoc i s.first, coeff_mul_X_pow, liftReal, coeff_map,
    show i+s.first+(640*s.degree+600)=i+(640*s.degree+600+s.first) by omega] at hc
  exact hc

end
end Physical186.Coarse
end

section
open PrimeGap186 Finset Polynomial
namespace Physical186.Coarse
open SourceCertificate PackedNat
noncomputable section

def atomBias := 2^(blockWidth-1-atomDrop)
def atomLength (first len : ℕ) := (first+len+1240+15)/16
def unbias (n k x bias : ℕ) := (x+regRange n - broadcast k bias) &&& regMask n

def makeInput (n first len x : ℕ) : Column :=
  let k := atomLength first len
  let z := projectAtom first len x &&& regMask k
  ⟨unbias n k z atomBias,diffMass blockWidth k z (broadcast k atomBias),k⟩

def rawAtom (first len x : ℕ) : ℤ[X] :=
  finiteColumn len (fun i => (get 480 x i:ℤ)) * X^(first+40)

def atomDigits (first len x i : ℕ) : ℤ :=
  (rawAtom first len x * kernelNumerPoly4).coeff (16*i) / 2^atomDrop

theorem rawAtom_degree (first len x : ℕ) :
    (rawAtom first len x * kernelNumerPoly4).natDegree < first+len+1240 := by
  by_cases hl : len=0
  · simp [hl,rawAtom,finiteColumn]
  have hA : (finiteColumn len (fun i => (get 480 x i:ℤ))).natDegree ≤ len-1 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro j h
    rw [finiteColumn_coeff,ite_eq_right (by omega : ¬j<len)]
  unfold rawAtom
  have ha := natDegree_mul_le.trans (Nat.add_le_add hA (natDegree_X_pow_le (R := ℤ) (first+40)))
  have hb := natDegree_mul_le.trans (Nat.add_le_add ha kernelNumerPoly4_degree)
  omega

theorem rawAtom_bound {len x : ℕ} (hcap : ∀ i<len,get 480 x i ≤ 2^286) (first j : ℕ) :
    ((rawAtom first len x*kernelNumerPoly4).coeff j).natAbs ≤ 2^590 := by
  have ha : ∀ i,((rawAtom first len x).coeff i).natAbs ≤ 2^286 := by
    intro i
    rw [rawAtom,coeff_mul_X_pow',finiteColumn_coeff]
    split_ifs
    · rw [Int.natAbs_natCast]; exact hcap _ (by assumption)
    · exact Nat.zero_le _
    · exact Nat.zero_le _
  exact (coeffMulBound _ _ ha j).trans <|
    (Nat.mul_le_mul_left _ kernel4Mass).trans (by rw [←pow_add])

theorem atom_eval (first len x : ℕ) :
    (rawAtom first len x).eval (2^blockWidth) =
      (((widen 480 blockWidth (len.log2+1) len x <<< (blockWidth*(first+40)) : ℕ):ℤ)-0) := by
  rw [rawAtom,eval_mul,eval_pow,eval_X,finiteColumn_nat_eval,
      widen_eq (by decide : 480≤blockWidth) (by decide) (Nat.lt_log2_self.le),
      Nat.shiftLeft_eq,pow_mul]
  push_cast
  ring

theorem atom_zero (first len x i : ℕ) (hi : atomLength first len ≤ i) :
    atomDigits first len x i = 0 := by
  unfold atomLength at hi
  rw [atomDigits,coeff_eq_zero_of_natDegree_lt ((rawAtom_degree first len x).trans_le (by omega))]
  simp

theorem atom_get {first len x i : ℕ}
    (hcap : ∀ j<len,get 480 x j ≤ 2^286) (hi : i<atomLength first len) :
    (get blockWidth (projectAtom first len x) i:ℤ)-atomBias = atomDigits first len x i := by
  have hk : kernelNumerPoly4.eval (2^blockWidth) =
      ((integerKernel4Value (2^blockWidth)).toNat:ℤ)-(-integerKernel4Value (2^blockWidth)).toNat := by
    rw [Int.toNat_sub_toNat_neg,integerKernel4Value_eval]
  have hd := rawAtom_degree first len x
  have hdeg : ∀ j≥first+len+1240, (rawAtom first len x*kernelNumerPoly4).coeff j=0 :=
    fun _ hj => coeff_eq_zero_of_natDegree_lt (hd.trans_le hj)
  have hb (j : ℕ) : 0≤(((atomBias*2^atomDrop:ℕ):ℤ)+(rawAtom first len x*kernelNumerPoly4).coeff j) := by
    have hn : atomBias*2^atomDrop=2^591 := by decide +kernel
    rw [hn]
    have h := rawAtom_bound hcap first j
    have h₁ : (2:ℕ)^590 ≤ 2^591 := by decide +kernel
    omega
  have hf (j : ℕ) :
      (((atomBias*2^atomDrop:ℕ):ℤ)+(rawAtom first len x*kernelNumerPoly4).coeff j)<(2:ℤ)^blockWidth := by
    have hn : atomBias*2^atomDrop=2^591 := by decide +kernel
    rw [hn,blockWidth]
    have h := rawAtom_bound hcap first j
    have h₂ : ((2^591:ℕ):ℤ)+((2^590:ℕ):ℤ) < (2:ℤ)^592 := by decide +kernel
    omega
  have hstep : 0+16*i<first+len+1240 := by unfold atomLength at hi;omega
  have h := projectPrice_get (w:=blockWidth) (stride:=16) (frac:=atomDrop) (bias:=atomBias)
    (by decide) (by decide) (by decide) _ _ _ 0 _ _ (atom_eval first len x) hk hdeg
      (fun j _ => hb j) (fun j _ => hf j) hi hstep
  rw [Nat.zero_add] at h
  exact h
end
end Physical186.Coarse
end

section
open PrimeGap186 Finset
open Polynomial hiding map_mul map_pow
namespace Physical186.Coarse
open SourceCertificate PackedNat
noncomputable section

private theorem cast_real (x : ℝ) : Complex.ofRealHom x = (x:ℂ) := rfl
private theorem cast_int (x : ℤ) : Int.castRingHom ℂ x = (x:ℂ) := rfl

theorem signal_input (a : Row) (len : ℕ) :
    liftReal (inputPoly 480 224 len a) =
      C ((2:ℂ)⁻¹)^224 * signal len (fun i => (get 480 a.packed i:ℤ)) := by
  rw [inputPoly,show (∑ i : Fin len, C (estimate 480 224 len a i)*X^i.val) =
    ∑ i ∈ range len, C ((get 480 a.packed i:ℝ)/2^224)*X^i from
      Fin.sum_univ_eq_sum_range (fun i => C ((get 480 a.packed i:ℝ)/2^224)*X^i) len]
  unfold liftReal signal liftInteger finiteColumn
  rw [Polynomial.map_sum,Polynomial.map_sum,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← C_mul_X_pow_eq_monomial,Polynomial.map_mul,Polynomial.map_mul,
    Polynomial.map_C,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_pow,
    Polynomial.map_X,Polynomial.map_X,cast_real]
  simp only [div_eq_mul_inv,Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_pow,
    Complex.ofReal_ofNat,Complex.ofReal_natCast,cast_int,Int.cast_natCast]
  rw [← map_pow,← mul_assoc,← map_mul,inv_pow,mul_comm ((2:ℂ)^224)⁻¹]

theorem signal_project (a : Row) (first len i : ℕ) :
    (coarseScale:ℂ) * (samples (liftReal (inputPoly 480 224 len a)*X^(first+40)) 4).coeff i =
      (((rawAtom first len a.packed * kernelNumerPoly4).coeff (16*i):ℤ):ℂ) / (2:ℂ)^atomDrop := by
  rw [samples_four,signal_input,massKernel4_eq,coeff_contract (by decide),Nat.mul_comm i 16]
  have hp (x y z t w : ℂ[X]) : (x*y*z)*(t*w) = (x*t)*(y*z*w) := by ring
  rw [hp,← pow_add,← map_pow,coeff_C_mul]
  have he : signal len (fun i => (get 480 a.packed i:ℤ))*X^(first+40)*
      kernelNumerPoly4.map (Int.castRingHom ℂ) =
      (rawAtom first len a.packed*kernelNumerPoly4).map (Int.castRingHom ℂ) := by
    simp only [signal,liftInteger,rawAtom,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X]
  rw [he,coeff_map,cast_int]
  have ht : 224+296 = frac+atomDrop := by decide +kernel
  rw [ht,pow_add,coarseScale]
  push_cast
  rw [inv_pow,inv_pow,div_eq_mul_inv]
  field_simp

theorem project_error_aux (z : ℤ) (f : ℕ) :
    ‖(z:ℂ)/(2:ℂ)^f - ((z/2^f:ℤ):ℂ)‖ ≤ 1 := by
  let t : ℕ := 2^f
  have ht : (0:ℝ)<t := by unfold t;positivity
  have h := rounded_integer z t (by unfold t;positivity)
  have he : (2:ℂ)^f = (t:ℂ) := by simp [t]
  rw [he,show (2:ℤ)^f=(t:ℤ) by simp [t]]
  apply le_of_mul_le_mul_right _ ht
  rw [one_mul,show (t:ℝ)=‖(t:ℂ)‖ by simp,← norm_mul,
    sub_mul,div_mul_cancel₀ _ (by exact_mod_cast (show t≠0 by unfold t;positivity)),mul_comm _ (t:ℂ),
    Complex.norm_natCast]
  exact h

theorem project_discrepancy (a : Row) (first len n : ℕ)
    (hk : atomLength first len ≤ n) :
    discrepancy n (samples (liftReal (inputPoly 480 224 len a)*X^(first+40)) 4)
      (atomDigits first len a.packed) ≤ (atomLength first len:ℝ) := by
  unfold discrepancy
  have hx (i : ℕ) (hi : i<n) (hi' : ¬ i<atomLength first len) :
      ‖(coarseScale:ℂ)*(samples (liftReal (inputPoly 480 224 len a)*X^(first+40)) 4).coeff i -
        ((atomDigits first len a.packed i):ℂ)‖=0 := by
    rw [signal_project,atom_zero _ _ _ _ (by omega)]
    unfold atomLength at hi'
    rw [coeff_eq_zero_of_natDegree_lt ((rawAtom_degree first len a.packed).trans_le (by omega : first+len+1240≤16*i))]
    simp
  rw [← Finset.sum_subset (range_subset_range.mpr hk) (fun i hi hi' => hx i (mem_range.mp hi) (by simpa using hi'))]
  refine le_trans (sum_le_sum (g:=fun _ => (1:ℝ)) fun i _ => ?_) (by simp)
  rw [signal_project,atomDigits]
  exact project_error_aux _ _

end
end Physical186.Coarse
end

section
open PrimeGap186 Finset Polynomial
namespace Physical186.Coarse
open SourceCertificate PackedNat
noncomputable section

theorem first_mass {k x y : ℕ} (hk : k≤2^17)
    (hx : x<regRange k) (hy : y<regRange k)
    (h₁ : ∀ i<k,get blockWidth x i < 2^328) (h₂ : ∀ i<k,get blockWidth y i < 2^328) :
    diffMass blockWidth k x y =
      ∑ i ∈ range k,((get blockWidth x i:ℤ)-get blockWidth y i).natAbs := by
  rw [range_eq,base] at hx hy
  have hl : (2:ℕ)^328 ≤ 2^(blockWidth-1) := by decide +kernel
  have he (v w : ℕ) (h : ∀ i<k,get blockWidth v i < 2^328) :
      (∑ i ∈ range k,(get blockWidth v i - get blockWidth w i)) < 2^blockWidth-1 := by
    refine lt_of_le_of_lt (b := k*2^328) ?_ ((Nat.mul_le_mul_right _ hk).trans_lt (by decide +kernel))
    simpa only [Finset.sum_const,Finset.card_range,smul_eq_mul] using (sum_le_sum (s := range k) (f:=fun i => get blockWidth v i - get blockWidth w i)
      (g:=fun _ => (2:ℕ)^328) (fun i hi => (Nat.sub_le ..).trans (h i (mem_range.mp hi)).le))
  exact diffMass_eq (by decide) hx hy (fun i hi => (h₁ i hi).trans_le hl)
    (fun i hi => (h₂ i hi).trans_le hl) (he x y h₁) (he y x h₂)

theorem represented_early {k n : ℕ} {a : ℕ → ℤ} (hkn : k ≤ n)
    (hz : ∀ i, k ≤ i → a i=0) :
    represented n a = represented k a := by
  unfold represented
  symm
  apply sum_subset (range_subset_range.mpr hkn)
  intro i hi hi'
  rw [hz _ (by simpa using hi'),zero_mul]

theorem get_clipped (x k i : ℕ) (hi : i<k) :
    get blockWidth (x &&& regMask k) i = get blockWidth x i := by
  rw [mask_eq,range_eq,base,← pack_get]
  exact get_pack hi _ (fun _ _ => get_lt ..)

theorem encoded_first {n k x b : ℕ} {a : ℕ → ℤ} (hkn : k≤n)
    (hx : x<regRange k) (hb : b<base)
    (he : ∀ i<k,(get blockWidth x i:ℤ)-b = a i) (hz : ∀ i, k ≤ i → a i=0) :
    Equivalent n (unbias n k x b) a := by
  have hh : broadcast k b < regRange k := by
    rw [broadcast_pack,range_eq]
    exact pack_lt _ (fun _ _ => hb)
  have hm : regRange k≤regRange n := by
    rw [range_eq,range_eq]
    exact Nat.pow_le_pow_right (by decide +kernel : 0<base) hkn
  have heq : represented k a = (x:ℤ) - broadcast k b := by
    rw [← represented_congr (n:=k) (a:=fun i => (get blockWidth x i:ℤ)-b) he,represented_broadcast]
    have hx' : x % (2^blockWidth)^k = x := Nat.mod_eq_of_lt (by rwa [range_eq,base] at hx)
    have hp := congrArg (Nat.cast : ℕ → ℤ) ((pack_get blockWidth k x).trans hx')
    simp only [pack,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hp
    simp only [represented,sub_mul,sum_sub_distrib,base,Nat.cast_pow,Nat.cast_ofNat,hp]
  unfold Equivalent unbias
  refine (mask_congr _ _).trans ?_
  rw [Int.ofNat_sub (by omega),Nat.cast_add,represented_early hkn hz,heq]
  have hr : (regRange n:ℤ) ≡ 0 [ZMOD (regRange n:ℤ)] := by simp [Int.ModEq]
  simpa only [add_zero] using ((Int.ModEq.refl (x:ℤ)).add hr).sub (Int.ModEq.refl (broadcast k b:ℤ))

theorem input_encoding {n first len x : ℕ} (hcap : ∀ i<len,get 480 x i ≤ 2^286)
    (hkn : atomLength first len ≤ n) (hn : n ≤ 2^17) :
    Encoding n (makeInput n first len x) (atomDigits first len x) := by
  let k := atomLength first len
  let y := projectAtom first len x &&& regMask k
  have hr : 0 < regRange k := by rw [range_eq]; exact pow_pos (by decide +kernel : 0<base) _
  have hy : y < regRange k := by unfold y; rw [mask_eq];exact Nat.mod_lt _ hr
  have hb : atomBias<base := by decide +kernel
  have hb' : broadcast k atomBias<regRange k := by
    rw [broadcast_pack,range_eq];exact pack_lt _ (fun _ _ => hb)
  have hg (i : ℕ) (hi : i<k) : get blockWidth (broadcast k atomBias) i = atomBias := by
    rw [broadcast_pack];exact get_pack hi _ (fun _ _ => hb)
  have hh (i : ℕ) (hi : i<k) : (get blockWidth y i:ℤ)-atomBias = atomDigits first len x i := by
    unfold y
    rw [get_clipped _ _ _ hi]
    exact atom_get hcap hi
  have h₁ (i : ℕ) (hi : i<k) : get blockWidth y i < 2^328 := by
    unfold y
    rw [get_clipped _ _ _ hi]
    simp only [projectAtom,projectPrice,divideDigits]
    rw [get_rounded (by decide : 0<blockWidth) (by decide : atomDrop≤blockWidth) (show i < (first+len+1240+15)/16 from hi)]
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
    rw [← pow_add (2:ℕ) 328 atomDrop,show 328+atomDrop=blockWidth by decide +kernel]
    exact get_lt ..
  have h₂ (i : ℕ) (hi : i<k) : get blockWidth (broadcast k atomBias) i < 2^328 := by
    rw [hg i hi]
    decide +kernel
  refine ⟨encoded_first hkn hy hb hh (atom_zero first len x),?_⟩
  change (∑ i ∈ range n,(atomDigits first len x i).natAbs) ≤ diffMass blockWidth k y (broadcast k atomBias)
  rw [first_mass (hkn.trans hn) hy hb' h₁ h₂]
  apply le_of_eq
  rw [← sum_subset (f:=fun i => (atomDigits first len x i).natAbs)
    (range_subset_range.mpr hkn) (fun i _ hi => by rw [atom_zero _ _ _ _ (by simpa using hi)];rfl)]
  exact sum_congr rfl fun i hi => by rw [hg i (mem_range.mp hi),hh i (mem_range.mp hi)]

theorem Tracks.input {n first len : ℕ} {a : Row}
    (hcap : ∀ i<len,get 480 a.packed i ≤ 2^286)
    (hkn : atomLength first len ≤ n) (hn : n ≤ 2^17) :
    Tracks n (samples (liftReal (inputPoly 480 224 len a)*X^(first+40)) 4)
      (makeInput n first len a.packed) :=
  ⟨_,input_encoding hcap hkn hn,project_discrepancy a _ _ _ hkn⟩
end
end Physical186.Coarse
end

section
namespace Physical186.Coarse
open PackedNat

def evenK := (integerKernel4Value (2^480) + integerKernel4Value (-(2^480))) / 2
def oddK := (integerKernel4Value (2^480) - integerKernel4Value (-(2^480))) / 2

def evenProduct (first len x : ℕ) : ℕ :=
  let all := first + len + 1240
  let y := lowField 480 len x <<< (480*(first+40))
  let e := y &&& gapMask 480 960 (all.log2+1)
  let v := (e:ℤ)*evenK + ((y-e:ℕ):ℤ)*oddK
  (v + ((atomBias*2^atomDrop:ℕ):ℤ)*DickmanNat.rep 960 ((all+1)/2)).toNat

def evenProject (first len x : ℕ) :=
  let n := atomLength first len
  let k := n.log2+1
  let t := evenProduct first len x &&& gapMask blockWidth (960*8) k
  divideDigits blockWidth atomDrop n (resize (960*8) blockWidth k n t)

def evenInput (m first len x : ℕ) : Column :=
  let k := atomLength first len
  let z := evenProject first len x &&& regMask k
  ⟨unbias m k z atomBias,diffMass blockWidth k z (broadcast k atomBias),k⟩

end Physical186.Coarse
end

section
namespace Physical186.Coarse
open PackedNat Polynomial Finset

theorem partialDigit {u v w k i : ℕ} (hu : 0<u) (huv : u≤v) (hw : 0<w)
    (hi : i<2^k) (x : ℕ) :
    get (v*w) (x &&& gapMask u (v*w) k) i = get v x (w*i) % 2^u := by
  have ht := huv.trans (Nat.le_mul_of_pos_right v hw)
  have hm : get (v*w) (gapMask u (v*w) k) i = 2^u-1 := by
    have hv := hu.trans_le ht
    rw [gapMask_eq _ hv,DickmanNat.rep_eq_pack hv,DickmanNat.pack_eq_packedNat,Nat.shiftLeft_eq,one_mul]
    exact get_pack hi _ fun j hj => (Nat.sub_lt (Nat.two_pow_pos _) (by decide)).trans_le
      (Nat.pow_le_pow_right (by decide) ht)
  rw [get_land,hm,Nat.and_two_pow_sub_one_eq_mod,get_eq_div_mod,get_eq_div_mod,
    Nat.mod_mod_of_dvd _ (pow_dvd_pow _ ht),Nat.mod_mod_of_dvd _ (pow_dvd_pow _ huv),
    ← pow_mul,← pow_mul,Nat.mul_assoc]

theorem dirDigit {u v w k n i : ℕ} (hu : 0<u) (huv : u≤v) (hw : 0<w)
    (hn : n≤2^k) (hi : i<n) (x : ℕ) :
    get u (resize (v*w) u k n (x &&& gapMask u (v*w) k)) i =
      get v x (w*i) % 2^u := by
  have hfit (j : ℕ) (hj : j<n) : get (v*w) (x &&& gapMask u (v*w) k) j < 2^u := by
    rw [partialDigit hu huv hw (hj.trans_le hn)]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  rw [get_resize (huv.trans (Nat.le_mul_of_pos_right _ hw)) hn hfit hi,
    partialDigit hu huv hw (hi.trans_le hn)]

theorem eval_even_sum (a : ℤ[X]) (z : ℤ) :
    (contract 2 a).eval (z^2) + (contract 2 a).eval (z^2) = a.eval z + a.eval (-z) := by
  induction a using Polynomial.induction_on' with
  | add a b ha hb =>
    simp only [contract_add (by decide : 2 ≠ 0), eval_add]
    omega
  | monomial n r =>
    rcases Nat.even_or_odd n with ⟨m,rfl⟩ | ⟨m,rfl⟩
    · have h : contract 2 (monomial (m+m) r) = monomial m r := by
        ext i
        rw [coeff_contract (by decide), coeff_monomial, coeff_monomial]
        simp only [Finsupp.single_apply, show m+m=i*2 ↔ m=i by omega]
      rw [h]
      simp only [eval_monomial, ← two_mul, pow_mul, neg_sq]
    · have h : contract 2 (monomial (2*m+1) r) = 0 := by
        ext i
        rw [coeff_contract (by decide), coeff_monomial, coeff_zero]
        rw [Finsupp.single_apply, ite_eq_right (by omega)]
      rw [h]
      simp only [eval_zero, eval_monomial, pow_add, pow_mul, neg_sq, pow_one]
      ring

theorem evenValue {a : ℤ[X]} {k x : ℕ}
    (h : a.eval (2^480) = (x:ℤ)) (hd : ∀ i≥2^k,a.coeff i=0)
    (hf : ∀ i,0≤a.coeff i ∧ a.coeff i<(2:ℤ)^480) :
    (contract 2 a).eval (2^960) = ((x &&& gapMask 480 960 k:ℕ):ℤ) := by
  let y := x &&& gapMask 480 960 k
  have hl : y < (2^960)^ (2^k) := by
    apply Nat.and_le_right.trans_lt
    rw [gapMask_eq _ (by decide : 0<960),DickmanNat.rep_eq_pack (by decide : 0<960),
      DickmanNat.pack_eq_packedNat,Nat.shiftLeft_eq,one_mul]
    exact pack_lt _ (fun _ _ => by decide +kernel)
  have hg : ∀ i,((get 480 x i:ℕ):ℤ) = a.coeff i := by
    intro i
    have he : a.eval (2^480) = (x:ℤ)-0 := by rw [h,sub_zero]
    have h₁ : ∀ j≥2^k+i+1,(a*1).coeff j = 0 := by
      intro j hj
      rw [mul_one]
      exact hd _ (by omega)
    have hv := pricePackedMul_get (w:=480) (len:=2^k+i+1) (i:=i) (bias:=0)
      (by decide) a 1 x 0 1 0 he (by simp) h₁
      (by intro j hj;simpa using (hf j).1)
      (by intro j hj;simpa using (hf j).2) (Nat.lt_succ_of_le (Nat.le_add_left i (2^k)))
    simpa [pricePackedMul] using hv
  have hc : contract 2 a = finiteColumn (2^k) (fun j => (get 960 y j:ℤ)) := by
    ext j
    rw [coeff_contract (by decide),finiteColumn_coeff]
    split
    · rename_i hj
      have hm := partialDigit (u:=480) (v:=480) (w:=2) (by decide) le_rfl (by decide) hj x
      change get 960 y j = get 480 x (2*j) % 2^480 at hm
      rw [hm,Nat.mod_eq_of_lt (get_lt ..),hg,mul_comm]
    · exact hd _ (by omega)
  rw [hc,finiteColumn_nat_eval, pack_get, Nat.mod_eq_of_lt hl]
end Physical186.Coarse
end

section
namespace Physical186.Coarse
open Polynomial Finset PackedNat
noncomputable section

theorem evenKernel_halves :
    evenK+evenK = kernelNumerPoly4.eval (2^480) + kernelNumerPoly4.eval (-(2^480)) ∧
    oddK+oddK = kernelNumerPoly4.eval (2^480) - kernelNumerPoly4.eval (-(2^480)) := by
  unfold evenK oddK
  rw [integerKernel4Value_eval,integerKernel4Value_eval]
  have h := eval_even_sum kernelNumerPoly4 (2^480)
  omega

theorem evenMul_aux {a b p q e f z x y : ℤ}
    (h₁ : e+e=x+y) (h₂ : p+p=a+b) (h₃ : q+q=a-b) (h₄ : z+z=x*a+y*b)
    (h₅ : f=x-e) : z=e*p+f*q := by
  rw [h₅]
  apply Int.eq_of_mul_eq_mul_left (show (2:ℤ) ≠ 0 by decide)
  linear_combination h₄ - e*h₂ - (x-e)*h₃ - b*h₁

theorem evenMul {a : ℤ[X]} {k x : ℕ}
    (h : a.eval (2^480) = (x:ℤ)) (hd : ∀ i≥2^k,a.coeff i=0)
    (hf : ∀ i,0≤a.coeff i ∧ a.coeff i<(2:ℤ)^480) :
    (contract 2 (a*kernelNumerPoly4)).eval (2^960) =
      let e := x &&& gapMask 480 960 k
      (e:ℤ)*evenK + ((x-e:ℕ):ℤ)*oddK := by
  have h₁ := eval_even_sum a (2^480)
  have h₂ := eval_even_sum (a*kernelNumerPoly4) (2^480)
  have ht : ((2:ℤ)^480)^2=2^960 := by rw [← pow_mul]
  rw [ht,evenValue h hd hf,h] at h₁
  rw [ht,eval_mul,eval_mul,h] at h₂
  exact evenMul_aux h₁ evenKernel_halves.1 evenKernel_halves.2 h₂
    (Int.ofNat_sub Nat.and_le_left)

theorem evenProduct_get {first len x i : ℕ} (hcap : ∀ j<len,get 480 x j ≤ 2^286)
    (hi : 2*i<first+len+1240) :
    (get 960 (evenProduct first len x) i : ℤ) =
      ((atomBias*2^atomDrop:ℕ):ℤ) + (rawAtom first len x*kernelNumerPoly4).coeff (2*i) := by
  let y := lowField 480 len x <<< (480*(first+40))
  let k := (first+len+1240).log2+1
  let a := rawAtom first len x
  let A := contract 2 (a*kernelNumerPoly4)
  have h : a.eval (2^480) = (y:ℤ) := by
    rw [show a=rawAtom first len x by rfl,rawAtom,eval_mul,eval_pow,eval_X,finiteColumn_nat_eval]
    unfold y
    rw [lowField_pack,Nat.shiftLeft_eq,pow_mul]
    push_cast
    ring
  have hd : ∀ i≥2^k,a.coeff i=0 := by
    intro j hj
    have hn : first+len+1240<2^k := Nat.lt_log2_self
    unfold a
    rw [rawAtom,coeff_mul_X_pow',finiteColumn_coeff,ite_eq_right (by omega : ¬ j-(first+40)<len)]
    simp
  have hf (i : ℕ) : 0≤a.coeff i ∧ a.coeff i<(2:ℤ)^480 := by
    unfold a
    rw [rawAtom,coeff_mul_X_pow',finiteColumn_coeff]
    split_ifs
    · exact ⟨Int.natCast_nonneg _, by exact_mod_cast get_lt ..⟩
    · exact ⟨le_rfl,by positivity⟩
    · exact ⟨le_rfl,by positivity⟩
  let e := y &&& gapMask 480 960 k
  let v := (e:ℤ)*evenK + ((y-e:ℕ):ℤ)*oddK
  have hv : A.eval (2^960) = (v.toNat:ℤ)-(-v).toNat := by
    rw [Int.toNat_sub_toNat_neg]
    exact evenMul h hd hf
  have hc (j : ℕ) : (A*1).coeff j = (rawAtom first len x*kernelNumerPoly4).coeff (2*j) := by
    rw [mul_one,show A=contract 2 (a*kernelNumerPoly4) by rfl, coeff_contract (by decide),Nat.mul_comm]
  have hzero : ∀ j≥(first+len+1240+1)/2, (A*1).coeff j = 0 := by
    intro j hj
    rw [hc]
    exact coeff_eq_zero_of_natDegree_lt ((rawAtom_degree first len x).trans_le (by omega))
  have hb (j : ℕ) :
      0≤((atomBias*2^atomDrop:ℕ):ℤ)+(A*1).coeff j ∧
      ((atomBias*2^atomDrop:ℕ):ℤ)+(A*1).coeff j < (2:ℤ)^960 := by
    rw [hc,show atomBias*2^atomDrop=2^591 by decide +kernel]
    have hh := rawAtom_bound hcap first (2*j)
    have ht : (2:ℕ)^590 ≤ 2^591 := by decide +kernel
    have hh' : ((2^591:ℕ):ℤ)+((2^590:ℕ):ℤ) < (2:ℤ)^960 := by decide +kernel
    omega
  have he := pricePackedMul_get (w:=960) (bias:=atomBias*2^atomDrop) (i:=i)
    (by decide) A 1 v.toNat (-v).toNat 1 0 hv (by simp) hzero
    (fun j _ => (hb j).1) (fun j _ => (hb j).2) (by omega)
  rw [hc,pricePackedMul,Int.toNat_sub_toNat_neg] at he
  simp only [Nat.cast_one,Nat.cast_zero,sub_zero,mul_one] at he
  exact he
end
end Physical186.Coarse
end

section
namespace Physical186.Coarse
open Polynomial Finset PackedNat

theorem even_get {first len x i : ℕ}
    (hcap : ∀ j<len,get 480 x j ≤ 2^286) (hi : i<atomLength first len) :
    (get blockWidth (evenProject first len x) i:ℤ)-atomBias = atomDigits first len x i := by
  have hj : 2*(8*i)<first+len+1240 := by unfold atomLength at hi;omega
  have hv := evenProduct_get hcap hj
  rw [show 2*(8*i) = 16*i by omega] at hv
  have hfit : get 960 (evenProduct first len x) (8*i) < 2^blockWidth := by
    have h₁ : (2^591:ℕ)+2^590 < 2^blockWidth := by decide +kernel
    have h₂ := rawAtom_bound hcap first (16*i)
    rw [show atomBias*2^atomDrop=2^591 by decide +kernel] at hv
    omega
  have hn : atomLength first len ≤ 2^((atomLength first len).log2+1) := Nat.lt_log2_self.le
  rw [evenProject,divideDigits,get_rounded (by decide : 0<blockWidth) (by decide : atomDrop≤blockWidth) hi,
    dirDigit (by decide : 0<blockWidth) (by decide : blockWidth≤960) (by decide : 0<8) hn hi,
    Nat.mod_eq_of_lt hfit, Int.natCast_ediv, hv, Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
    atomDigits,add_comm _ ((rawAtom first len x * kernelNumerPoly4).coeff (16*i)),
    Int.add_mul_ediv_right _ _ (by positivity),add_sub_cancel_right]

theorem evenInput_eq {first len x : ℕ} (hcap : ∀ j<len,get 480 x j ≤ 2^286) (m : ℕ) :
    evenInput m first len x = makeInput m first len x := by
  have he : evenProject first len x &&& regMask (atomLength first len) =
      projectAtom first len x &&& regMask (atomLength first len) := by
    rw [mask_eq,mask_eq,range_eq,base,← pack_get,← pack_get,pack,pack]
    refine sum_congr rfl (fun i hi => ?_)
    have h := (even_get hcap (mem_range.mp hi)).trans (atom_get hcap (mem_range.mp hi)).symm
    rw [show get blockWidth (evenProject first len x) i = get blockWidth (projectAtom first len x) i by omega]
  simp only [evenInput,makeInput,he]

end Physical186.Coarse

namespace Physical186.Coarse
open SourceCertificate PackedNat Polynomial

theorem Tracks.evenInput {n first len : ℕ} {a : Row}
    (hcap : ∀ i<len,get 480 a.packed i ≤ 2^286)
    (hkn : atomLength first len ≤ n) (hn : n ≤ 2^17) :
    Tracks n (samples (liftReal (inputPoly 480 224 len a)*X^(first+40)) 4)
      (Physical186.Coarse.evenInput n first len a.packed) := by
  rw [evenInput_eq hcap]
  exact Tracks.input hcap hkn hn

end Physical186.Coarse
end
end
