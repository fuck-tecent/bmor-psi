import Conjectures.Goldbach.R32S0LeFour.Batch04
import Mathlib
import Conjectures.Goldbach.R32S0LeFour.Index02

/- Adapted for version 4.36 and regrouped from elliotglazer/ternary-goldbach
   commit 3ca2fcf7e3dd1897ff242d8e482aa7f82abe263b, Apache License 2.0.
   Elliot Glazer and contributors, building on Charlie Reams,
   Copyright 2026 Charlie Reams, and the proof by Harald Helfgott. -/

-- AtanCertificate
noncomputable section
open Real
namespace GoldbachEnergy

noncomputable def atanLower (x : ℝ) : ℝ := x-x^3/3+x^5/5-x^7/7+x^9/9-x^11/11

private theorem atanLower_derivative (x : ℝ) :
    HasDerivAt atanLower (1-x^2+x^4-x^6+x^8-x^10) x := by
  let h := hasDerivAt_id x
  have hp := ((((h.sub ((h.pow 3).div_const 3)).add ((h.pow 5).div_const 5)).sub
    ((h.pow 7).div_const 7)).add ((h.pow 9).div_const 9)).sub ((h.pow 11).div_const 11)
  convert hp using 1 <;> first | rfl | (norm_num [id] <;> ring)

theorem arctan_enclosure {x : ℝ} (hx : 0 ≤ x) :
    atanLower x ≤ Real.arctan x ∧ Real.arctan x ≤ atanLower x+x^13/13 := by
  have lower := monotone_of_hasDerivAt_nonneg
    (fun t : ℝ => (Real.hasDerivAt_arctan t).sub (atanLower_derivative t)) (fun t => by
      have h : 0 < 1+t^2 := by positivity
      apply sub_nonneg.mpr
      rw [le_div_iff₀ h]
      nlinarith only [show 0 ≤ t^12 by positivity])
  have upper := monotone_of_hasDerivAt_nonneg
    (fun t : ℝ => ((atanLower_derivative t).add (((hasDerivAt_id t).pow 13).div_const 13)).sub
      (Real.hasDerivAt_arctan t)) (fun t => by
      have h : 0 < 1+t^2 := by positivity
      apply sub_nonneg.mpr
      rw [div_le_iff₀ h]
      dsimp only [id]
      nlinarith only [show 0 ≤ t^14 by positivity])
  have hlo := lower hx
  have hhi := upper hx
  simp [atanLower] at hlo hhi ⊢
  exact ⟨by linarith,by linarith⟩

end GoldbachEnergy
end

-- LogCertificate
noncomputable section
open Real Finset
namespace GoldbachEnergy

def expPoly (s : ℚ) : ℚ := 1+s+s^2/2+s^3/6+s^4/24+s^5/120

private theorem exp_poly {s : ℚ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    (expPoly s : ℝ) ≤ Real.exp s ∧ Real.exp s ≤ ((expPoly s + s^6*7/4320 : ℚ):ℝ) := by
  have hs0 : 0 ≤ (s:ℝ) := by exact_mod_cast h0
  have hs1 : (s:ℝ) ≤ 1 := by exact_mod_cast h1
  have low := Real.sum_le_exp_of_nonneg hs0 6
  have high := Real.exp_bound' hs0 hs1 (by decide : 0<6)
  norm_num [Finset.sum_range_succ,Nat.factorial] at low high
  unfold expPoly; push_cast
  constructor <;> linarith

theorem lower_log_certificate (k : ℕ) (s x : ℚ) (hs0 : 0≤ s) (hs1 : s≤1)
    (h : (27182818286/10000000000:ℚ)^k*(expPoly s+s^6*7/4320) ≤ x) :
    (k:ℝ)+(s:ℝ) ≤ Real.log x := by
  have ht := (exp_poly hs0 hs1).2
  have hpos : (0:ℝ) ≤ ((expPoly s+s^6*7/4320:ℚ):ℝ) := (Real.exp_pos _).le.trans ht
  have ha : Real.exp 1 ≤ ((27182818286/10000000000:ℚ):ℝ) := by
    rw [show (((27182818286/10000000000:ℚ):ℝ)) = 2.7182818286 by norm_num]
    exact Real.exp_one_lt_d9.le
  have hh := mul_le_mul (pow_le_pow_left₀ (Real.exp_pos _).le ha k) ht (Real.exp_pos _).le (by positivity)
  have v : Real.exp ((k:ℝ)+s) ≤ (x:ℝ) := by
    rw [Real.exp_add,show (k:ℝ)=(k:ℝ)*1 by ring,Real.exp_nat_mul]
    exact hh.trans (by exact_mod_cast h)
  exact (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le v)).mpr v

theorem upper_log_certificate (k : ℕ) (s x : ℚ) (hx : 0<x) (hs0 : 0≤ s) (hs1 : s≤1)
    (h : x ≤ (27182818283/10000000000:ℚ)^k*expPoly s) :
    Real.log x ≤ (k:ℝ)+(s:ℝ) := by
  have ht := (exp_poly hs0 hs1).1
  have ha : ((27182818283/10000000000:ℚ):ℝ) ≤ Real.exp 1 := by
    rw [show (((27182818283/10000000000:ℚ):ℝ)) = 2.7182818283 by norm_num]
    exact Real.exp_one_gt_d9.le
  have he : (0:ℝ) ≤ (expPoly s:ℝ) := by
    have : (0:ℝ)≤ s := by exact_mod_cast hs0
    unfold expPoly; push_cast; positivity
  apply (Real.log_le_iff_le_exp (by exact_mod_cast hx)).mpr
  rw [Real.exp_add,show (k:ℝ)=(k:ℝ)*1 by ring,Real.exp_nat_mul]
  exact (show (x:ℝ) ≤ _ by exact_mod_cast h).trans
    (mul_le_mul (pow_le_pow_left₀ (by norm_num) ha k) ht he (by positivity))

theorem jensen_denominator {W : ℝ} (hW : W ∈ Set.Icc (7:ℝ) 7.01) :
    0.96 ≤ Real.log (10/Real.sqrt (9/4+(W/2)^2)) := by
  have hc : (0.96:ℝ) ≤ Real.log 2.62 := by
    have h := lower_log_certificate 0 (96/100) (262/100) (by norm_num) (by norm_num)
      (by norm_num [expPoly])
    norm_num at h ⊢; exact h
  have hp : 0 < 9/4+(W/2)^2 := by positivity
  have hs : Real.sqrt (9/4+(W/2)^2) ≤ 3.816 := by
    apply (Real.sqrt_le_left (by norm_num)).mpr
    nlinarith [sq_le_sq' (by linarith [hW.1] : -(7.01:ℝ) ≤ W) hW.2]
  apply hc.trans (Real.log_le_log (by norm_num) _)
  rw [le_div_iff₀ (Real.sqrt_pos.mpr hp)]; linarith

end GoldbachEnergy
end

-- ExpSteps
noncomputable section
open Real
namespace GoldbachEnergy

structure RatBounds where
  lo : ℚ
  hi : ℚ
  deriving DecidableEq

def RatBounds.Contains (b : RatBounds) (x : ℝ) : Prop := b.lo ≤ x ∧ x ≤ b.hi

def checkSquares (b : RatBounds) : List RatBounds → Bool
  | [] => true
  | c::cs => decide (0 ≤ b.lo ∧ c.lo ≤ b.lo*b.lo ∧ b.hi*b.hi ≤ c.hi) && checkSquares c cs

def finalBounds (b : RatBounds) : List RatBounds → RatBounds
  | [] => b
  | c::cs => finalBounds c cs

theorem squares_sound {b : RatBounds} {x : ℝ} (hx : b.Contains (Real.exp x))
    (cs : List RatBounds) (hc : checkSquares b cs = true) :
    (finalBounds b cs).Contains (Real.exp ((2:ℝ)^cs.length*x)) := by
  induction cs generalizing x b with
  | nil => simpa [finalBounds] using hx
  | cons c cs ih =>
    change (decide _ && checkSquares c cs) = true at hc
    obtain ⟨hr,hc'⟩ := Bool.and_eq_true_iff.mp hc
    obtain ⟨hp,hl,hu⟩ := of_decide_eq_true hr
    have hp' : (0:ℝ) ≤ b.lo := by exact_mod_cast hp
    have hl' : (c.lo:ℝ) ≤ (b.lo:ℝ)*b.lo := by exact_mod_cast hl
    have hu' : (b.hi:ℝ)*b.hi ≤ (c.hi:ℝ) := by exact_mod_cast hu
    have hp1 := (Real.exp_pos x).le
    have hsq : c.Contains (Real.exp (2*x)) := by
      rw [two_mul,Real.exp_add]
      exact ⟨hl'.trans (mul_self_le_mul_self hp' hx.1),
        (mul_self_le_mul_self hp1 hx.2).trans hu'⟩
    have h := ih hsq hc'
    simpa only [finalBounds,List.length_cons,pow_succ,mul_assoc] using h

theorem exp_seed {b : RatBounds} (s : ℚ) (hs : 0 ≤ s ∧ s ≤ 1)
    (h : b.lo ≤ expPoly s ∧ expPoly s+s^6*7/4320 ≤ b.hi) :
    b.Contains (Real.exp s) := by
  have hs0 : 0 ≤ (s:ℝ) := by exact_mod_cast hs.1
  have hs1 : (s:ℝ) ≤ 1 := by exact_mod_cast hs.2
  have a := Real.sum_le_exp_of_nonneg hs0 6
  have b' := Real.exp_bound' hs0 hs1 (by decide : 0 < 6)
  have l : (b.lo:ℝ) ≤ (expPoly s:ℝ) := by exact_mod_cast h.1
  have u : ((expPoly s+s^6*7/4320:ℚ):ℝ) ≤ (b.hi:ℝ) := by exact_mod_cast h.2
  norm_num [Finset.sum_range_succ,Nat.factorial] at a b'
  unfold expPoly at l u
  push_cast at l u
  exact ⟨by linarith,by linarith⟩

end GoldbachEnergy
end

-- BoxFunctions
noncomputable section
open Real
namespace GoldbachEnergy

theorem exp_neg_bounds {l u x : ℝ} (hl : 0 < l) (h : l ≤ Real.exp x ∧ Real.exp x ≤ u) :
    u⁻¹ ≤ Real.exp (-x) ∧ Real.exp (-x) ≤ l⁻¹ := by
  rw [Real.exp_neg]
  exact ⟨inv_anti₀ (Real.exp_pos _) h.2,inv_anti₀ hl h.1⟩

theorem log_by_exp {x l u : ℝ} (hl : Real.exp l ≤ x) (hu : x ≤ Real.exp u) :
    l ≤ Real.log x ∧ Real.log x ≤ u := by
  have hx := lt_of_lt_of_le (Real.exp_pos _) hl
  exact ⟨(Real.le_log_iff_exp_le hx).mpr hl,(Real.log_le_iff_le_exp hx).mpr hu⟩

theorem sqrt_by_squares {x l u : ℝ} (hu : 0 ≤ u) (h : l*l ≤ x ∧ x ≤ u*u) :
    l ≤ Real.sqrt x ∧ Real.sqrt x ≤ u := by
  exact ⟨Real.le_sqrt_of_sq_le (by nlinarith [h.1]),
    (Real.sqrt_le_left hu).mpr (by nlinarith [h.2])⟩

theorem atan_shift {x : ℝ} (hx : 0 ≤ x) :
    Real.arctan x = π/4 - Real.arctan ((1-x)/(1+x)) := by
  have h : 0 < 1+x := by linarith
  have hp : x*((1-x)/(1+x)) < 1 := by
    rw [← mul_div_assoc,div_lt_iff₀ h]
    nlinarith [sq_nonneg x]
  have hr := Real.arctan_add hp
  have he : (x+(1-x)/(1+x))/(1-x*((1-x)/(1+x)))=1 := by
    have hn : 0 < 1-x*((1-x)/(1+x)) := by linarith
    apply (div_eq_iff hn.ne').mpr
    field_simp [h.ne']
    <;> ring
  rw [he,Real.arctan_one] at hr
  linarith

end GoldbachEnergy
end

-- AtanCheck
noncomputable section
open Real
namespace GoldbachEnergy

def piLower : ℚ := 314159265358979323846/10^20
def piUpper : ℚ := 314159265358979323847/10^20

theorem pi_endpoint_bounds : (piLower:ℝ) ≤ π ∧ π ≤ (piUpper:ℝ) := by
  rw [show (piLower:ℝ)=3.14159265358979323846 by norm_num [piLower],
      show (piUpper:ℝ)=3.14159265358979323847 by norm_num [piUpper]]
  exact ⟨Real.pi_gt_d20.le,Real.pi_lt_d20.le⟩

def smallAtan (t : ℚ) : RatBounds :=
  let l := t-t^3/3+t^5/5-t^7/7+t^9/9-t^11/11
  ⟨l,l+t^13/13⟩

theorem smallAtan_sound (t : ℚ) (ht : 0 ≤ t) : (smallAtan t).Contains (Real.arctan t) := by
  simpa [smallAtan,atanLower,RatBounds.Contains] using
    (arctan_enclosure (by exact_mod_cast ht : 0 ≤ (t:ℝ)))

def piPartMinus (d : ℚ) (s : RatBounds) : RatBounds := ⟨piLower/d-s.hi,piUpper/d-s.lo⟩

theorem piPartMinus_sound (d : ℚ) (hd : 0 < d) {s : RatBounds} {x : ℝ} (h : s.Contains x) :
    (piPartMinus d s).Contains (π/d-x) := by
  have hd' : 0 ≤ (d:ℝ) := by exact_mod_cast hd.le
  simpa [RatBounds.Contains,piPartMinus] using And.intro
    (sub_le_sub (div_le_div_of_nonneg_right pi_endpoint_bounds.1 hd') h.2)
    (sub_le_sub (div_le_div_of_nonneg_right pi_endpoint_bounds.2 hd') h.1)

def atanUnit (t : ℚ) : RatBounds :=
  if t ≤ 1/2 then smallAtan t else piPartMinus 4 (smallAtan ((1-t)/(1+t)))

theorem atanUnit_sound (t : ℚ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : (atanUnit t).Contains (Real.arctan t) := by
  unfold atanUnit; split
  · exact smallAtan_sound _ h0
  · rw [atan_shift (by exact_mod_cast h0 : 0 ≤ (t:ℝ))]
    have h := piPartMinus_sound 4 (by norm_num)
      (smallAtan_sound ((1-t)/(1+t)) (div_nonneg (sub_nonneg.mpr h1) (by positivity)))
    simpa using h

def atanPos (t : ℚ) := if t ≤ 1 then atanUnit t else piPartMinus 2 (atanUnit t⁻¹)

theorem atanPos_sound (t : ℚ) (ht : 0 ≤ t) : (atanPos t).Contains (Real.arctan t) := by
  unfold atanPos; split
  · exact atanUnit_sound _ ht (by assumption)
  · rename_i hh
    have hr := lt_of_not_ge hh
    have h0 : 0 < t := by linarith
    have h := piPartMinus_sound 2 (by norm_num) (atanUnit_sound t⁻¹ (inv_nonneg.mpr ht) (inv_le_one_of_one_le₀ hr.le))
    have he := Real.arctan_inv_of_pos (by exact_mod_cast h0 : 0 < (t:ℝ))
    simpa [he] using h

end GoldbachEnergy
end

-- LookupSamples
noncomputable section
namespace ExpLookup

structure Sample where
  n : Nat
  lo : Nat
  hi : Nat

def Sample.check (s : Sample) : Bool :=
  decide (s.n+1<16^31 ∧ 0<s.lo ∧ s.lo≤(RadixExp.eval RadixExp.arithmeticScale rows s.n).lo ∧
    (RadixExp.eval RadixExp.arithmeticScale rows (s.n+1)).hi≤ s.hi)

end ExpLookup
end

-- BankAccess
noncomputable section
open ExpLookup RadixExp

namespace ExpLookup

def fallback : Sample := ⟨0,arithmeticScale,arithmeticScale+arithmeticScale/ticks+2^25+2⟩

theorem fallback_checked : fallback.check=true := by decide +kernel

def sampleAt (samples : Array Sample) (i : Nat) := samples.getD i fallback

theorem sampleAt_checked (samples : Array Sample) (h : samples.all Sample.check=true) (i : Nat) :
    (sampleAt samples i).check=true := by
  by_cases hi : i < samples.size
  · simpa [sampleAt,Array.getD,hi] using (Array.all_eq_true.mp h) i hi
  · simpa [sampleAt,Array.getD,hi] using fallback_checked

inductive BankTree where
  | leaf (samples : Array Sample)
  | branch (splitAt : Nat) (left right : BankTree)

def BankTree.checked : BankTree → Prop
  | .leaf arr => arr.all Sample.check=true
  | .branch _ left right => left.checked ∧ right.checked

def BankTree.fetch : BankTree → Nat → Sample
  | .leaf arr,i => sampleAt arr i
  | .branch k l r,i => if i < k then l.fetch i else r.fetch (i-k)

theorem BankTree.fetch_checked (b : BankTree) (hb : b.checked) (i : Nat) : (b.fetch i).check=true := by
  induction b generalizing i with
  | leaf a => exact sampleAt_checked _ hb _
  | branch k l r il ir =>
    by_cases h : i < k
    · simpa only [fetch,if_pos h] using il hb.1 i
    · simpa only [fetch,if_neg h] using ir hb.2 (i-k)

end ExpLookup
end

-- PreciseExp
noncomputable section
open Real Finset
namespace GoldbachEnergy

def partialExp (s : ℚ) (n : ℕ) : ℚ :=
  ∑ i ∈ range n, s^i / i.factorial

theorem exp_seed_order {b : RatBounds} (n : ℕ) (s : ℚ) (hn : 0<n) (hs : 0 ≤ s ∧ s ≤ 1)
    (h : b.lo ≤ partialExp s n ∧ partialExp s n+s^n*(n+1)/(n.factorial*n) ≤ b.hi) :
    b.Contains (Real.exp s) := by
  have h0 : (0:ℝ) ≤ s := by exact_mod_cast hs.1
  have h1 : (s:ℝ) ≤ 1 := by exact_mod_cast hs.2
  have he := Real.exp_bound' h0 h1 hn
  have hl := Real.sum_le_exp_of_nonneg h0 n
  have hlo := h.1
  have hhi := h.2
  unfold partialExp at hlo hhi
  constructor
  · exact (by exact_mod_cast hlo : (b.lo:ℝ) ≤ ∑ i ∈ range n, (s:ℝ)^i/i.factorial).trans hl
  · apply he.trans
    exact_mod_cast hhi

end GoldbachEnergy
end

-- ExpCheck
noncomputable section
open Real
namespace GoldbachEnergy

structure ExpCert where
  seed : RatBounds
  steps : List RatBounds

def ExpCert.input (e : ExpCert) (x : ℚ) := |x|/(2:ℚ)^e.steps.length
def ExpCert.output (e : ExpCert) (x : ℚ) : RatBounds :=
  let t := finalBounds e.seed e.steps
  if 0 ≤ x then t else ⟨t.hi⁻¹,t.lo⁻¹⟩

def ExpCert.check (e : ExpCert) (x : ℚ) : Bool :=
  let s := e.input x
  let n := 18
  let b := e.seed
  decide (s ≤ 1 ∧ b.lo ≤ partialExp s n ∧ partialExp s n+s^n*(n+1)/(n.factorial*n) ≤ b.hi ∧
    0 < (finalBounds b e.steps).lo) && checkSquares b e.steps

theorem ExpCert.sound (e : ExpCert) (x : ℚ) (h : e.check x = true) :
    (e.output x).Contains (Real.exp (x:ℝ)) := by
  obtain ⟨hs,hc⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h1,hlo,hhi,hp⟩ := of_decide_eq_true hs
  have h0 : 0 ≤ e.input x := by unfold input; positivity
  have hseed := exp_seed_order 18 (e.input x) (by decide) ⟨h0,h1⟩ ⟨hlo,hhi⟩
  have he := squares_sound hseed e.steps hc
  have hi : (2:ℝ)^e.steps.length*((e.input x:ℚ):ℝ) = |(x:ℝ)| := by
    unfold input; push_cast; field_simp
  rw [hi] at he
  by_cases hx : 0 ≤ x
  · rw [output,if_pos hx]
    rwa [abs_of_nonneg (by exact_mod_cast hx : 0 ≤ (x:ℝ))] at he
  · have hh : (0:ℝ) < (finalBounds e.seed e.steps).lo := by exact_mod_cast hp
    rw [abs_of_neg (by exact_mod_cast lt_of_not_ge hx : (x:ℝ) < 0)] at he
    have hv := exp_neg_bounds hh he
    simpa [output,hx,RatBounds.Contains] using hv

end GoldbachEnergy
end

-- RadixExpSound
noncomputable section
open Real GoldbachEnergy
namespace RadixExp

def Interval.Holds (b : Interval) (S : Nat) (x : ℝ) : Prop := (b.lo:ℝ) ≤ x*S ∧ x*S ≤ b.hi

theorem unit_holds (S : Nat) : (unit S).Holds S 1 := by simp [unit,Interval.Holds]

theorem mul_holds {S : Nat} (hS : 0<S) {a b : Interval} {x y : ℝ}
    (hx : a.Holds S x) (hy : b.Holds S y) : (mul S a b).Holds S (x*y) := by
  have h : (0:ℝ)<S := by exact_mod_cast hS
  have xl := hx.1
  have yl := hy.1
  have xu := hx.2
  have yu := hy.2
  have y0 : 0 ≤ y*S := (Nat.cast_nonneg b.lo).trans yl
  have lower := mul_le_mul xl yl (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans xl)
  have upper := mul_le_mul xu yu y0 (Nat.cast_nonneg _)
  have roundLo : ((mul S a b).lo:ℝ)*S ≤ a.lo*b.lo := by
    exact_mod_cast Nat.div_mul_le_self (a.lo*b.lo) S
  have roundHi : (a.hi:ℝ)*b.hi ≤ ((mul S a b).hi:ℝ)*S := by
    have ht := (Nat.lt_mul_div_succ (a.hi*b.hi) hS).le
    rw [Nat.mul_comm S] at ht
    exact_mod_cast ht
  constructor
  · apply le_of_mul_le_mul_right _ h
    nlinarith only [roundLo,lower]
  · apply le_of_mul_le_mul_right _ h
    nlinarith only [roundHi,upper]

theorem digit_holds {S : Nat} (hS : 0<S) {b : Interval} {x : ℝ} (hb : b.Holds S (Real.exp x)) (d : Nat) :
    (digit S b d).Holds S (Real.exp (d*x)) := by
  induction d with
  | zero => simpa [digit] using unit_holds S
  | succ d ih =>
    rw [Nat.cast_succ,add_mul,one_mul,Real.exp_add]
    exact mul_holds hS ih hb

theorem row_at {S d : Nat} (s : Interval) (hd : d<17) :
    (oneRow S s).digits[d]! = digit S s d := by simp [oneRow,getElem!_pos,hd]

theorem eval_holds {S : Nat} (hS : 0<S) (rows : Nat) (b : Interval) (x : ℝ)
    (hb : b.Holds S (Real.exp x)) (n : Nat) (cut : n<16^rows) :
    (eval S (table S rows b) n).Holds S (Real.exp (n*x)) := by
  induction rows generalizing b x n with
  | zero =>
    have : n=0 := by simpa using cut
    subst n; simpa [table,eval] using unit_holds S
  | succ k ih =>
    by_cases z : n=0
    · subst n; simpa [table,eval] using unit_holds S
    have hcut : n/16<16^k := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa [pow_succ] using cut)
    have h16 := digit_holds hS hb 16
    have hnext : ((oneRow S b).digits[16]!).Holds S (Real.exp (16*x)) := by
      simpa [row_at b (by decide : 16<17)] using h16
    have high := ih _ (16*x) hnext (n/16) hcut
    have hd : n % 16<17 := by omega
    have low := digit_holds hS hb (n % 16)
    have v := mul_holds hS low high
    have e : (n % 16:Nat)+(n/16)*16=n := by omega
    have e' : ((n % 16:Nat):ℝ)+((n/16:Nat):ℝ)*16=n := by exact_mod_cast e
    simp only [table,eval,if_neg z,row_at b hd]
    rwa [← Real.exp_add,show ((n % 16:Nat):ℝ)*x+((n/16:Nat):ℝ)*(16*x)=(n:ℝ)*x by
      linear_combination x*e'] at v

end RadixExp
end

-- RadixEndpoints
noncomputable section
open Real GoldbachEnergy RadixExp
namespace ExpLookup

def asBounds (b : Interval) : RatBounds := ⟨(b.lo:ℚ)/arithmeticScale,(b.hi:ℚ)/arithmeticScale⟩

theorem asBounds_iff (b : Interval) (x : ℝ) : (asBounds b).Contains x ↔ b.Holds arithmeticScale x := by
  have h : (0:ℝ)<(arithmeticScale:ℕ) := by norm_num [arithmeticScale]
  simp [asBounds,RatBounds.Contains,Interval.Holds,Rat.cast_div,div_le_iff₀ h,le_div_iff₀ h]

theorem seed_sound : seed.Holds arithmeticScale (Real.exp (1/(ticks:ℝ))) := by
  let s : ℚ := 1/(ticks:ℚ)
  have h := exp_seed_order (b:=asBounds seed) 2 s (by decide) (by decide +kernel) (by decide +kernel)
  apply (asBounds_iff _ _).mp
  simpa [s] using h

theorem at_ticks (n : Nat) (hn : n<16^31) :
    (asBounds (eval arithmeticScale rows n)).Contains (Real.exp ((n:ℝ)/ticks)) := by
  rw [asBounds_iff,table_check]
  have h := eval_holds (S:=arithmeticScale) (by decide) 31 seed _ seed_sound n hn
  simpa [standardRows,div_eq_mul_inv] using h

def positiveBounds (n : Nat) : RatBounds :=
  ⟨(asBounds (eval arithmeticScale rows n)).lo,(asBounds (eval arithmeticScale rows (n+1))).hi⟩

def valid (x : ℚ) (n : Nat) := decide (n+1<16^31 ∧ (n:ℚ)/ticks ≤ |x| ∧ |x| ≤ ((n+1:Nat):ℚ)/ticks ∧
    0 < (eval arithmeticScale rows n).lo)

def enclosure (x : ℚ) (n : Nat) : RatBounds :=
  let b := positiveBounds n
  if 0 ≤ x then b else ⟨b.hi⁻¹,b.lo⁻¹⟩

theorem enclosure_sound (x : ℚ) (n : Nat) (hc : valid x n=true) : (enclosure x n).Contains (Real.exp (x:ℝ)) := by
  obtain ⟨hn,hl,hh,hpos⟩ := of_decide_eq_true hc
  have hlo : (n:ℝ)/(ticks:ℝ) ≤ |(x:ℝ)| := by
    have c : (↑((n:ℚ)/ticks) : ℝ) ≤ ((|x|:ℚ):ℝ) := Rat.cast_le.mpr hl
    simpa only [Rat.cast_div,Rat.cast_natCast,Rat.cast_abs] using c
  have hhi : |(x:ℝ)| ≤ ((n+1:Nat):ℝ)/(ticks:ℝ) := by
    have c : ((|x|:ℚ):ℝ) ≤ (↑(((n+1:Nat):ℚ)/ticks) : ℝ) := Rat.cast_le.mpr hh
    simpa only [Rat.cast_div,Rat.cast_natCast,Rat.cast_abs] using c
  have b : (positiveBounds n).Contains (Real.exp |(x:ℝ)|) :=
    ⟨(at_ticks n (by omega)).1.trans (Real.exp_le_exp.mpr hlo),
     (Real.exp_le_exp.mpr hhi).trans (at_ticks (n+1) hn).2⟩
  by_cases hx : 0 ≤ x
  · simpa [enclosure,hx,abs_of_nonneg (by exact_mod_cast hx : (0:ℝ)≤x)] using b
  · have hneg : (x:ℝ)<0 := by exact_mod_cast lt_of_not_ge hx
    have lower : (0:ℝ)<(positiveBounds n).lo := by
      simp only [positiveBounds,asBounds,Rat.cast_div,Rat.cast_natCast]
      exact div_pos (by exact_mod_cast hpos) (by norm_num [arithmeticScale])
    have hb := exp_neg_bounds lower b
    simpa [enclosure,hx,abs_of_neg hneg,RatBounds.Contains] using hb

end ExpLookup
end

-- RoundArithmetic
noncomputable section
namespace GoldbachEnergy
namespace RatBounds

def addB (a b : RatBounds) : RatBounds := ⟨a.lo+b.lo,a.hi+b.hi⟩
def negB (a : RatBounds) : RatBounds := ⟨-a.hi,-a.lo⟩
def minB (a b : RatBounds) : RatBounds := ⟨min a.lo b.lo,min a.hi b.hi⟩
def maxB (a b : RatBounds) : RatBounds := ⟨max a.lo b.lo,max a.hi b.hi⟩
def invB (a : RatBounds) : RatBounds := ⟨a.hi⁻¹,a.lo⁻¹⟩
def mulB (a b : RatBounds) : RatBounds :=
  ⟨min (min (a.lo*b.lo) (a.hi*b.lo)) (min (a.lo*b.hi) (a.hi*b.hi)),
   max (max (a.lo*b.lo) (a.hi*b.lo)) (max (a.lo*b.hi) (a.hi*b.hi))⟩

theorem weaken {s t : RatBounds} {x : ℝ} (hx : s.Contains x) (h : t.lo ≤ s.lo ∧ s.hi ≤ t.hi) :
    t.Contains x := ⟨(by exact_mod_cast h.1 : (t.lo:ℝ) ≤ s.lo).trans hx.1,
      hx.2.trans (by exact_mod_cast h.2 : (s.hi:ℝ) ≤ t.hi)⟩

theorem add_sound {a b : RatBounds} {x y : ℝ} (ha : a.Contains x) (hb : b.Contains y) :
    (addB a b).Contains (x+y) := by
  simpa [addB,Contains] using And.intro (add_le_add ha.1 hb.1) (add_le_add ha.2 hb.2)

theorem neg_sound {a : RatBounds} {x : ℝ} (ha : a.Contains x) : (negB a).Contains (-x) := by
  simpa [negB,Contains] using And.intro (neg_le_neg ha.2) (neg_le_neg ha.1)

theorem min_sound {a b : RatBounds} {x y : ℝ} (ha : a.Contains x) (hb : b.Contains y) :
    (minB a b).Contains (min x y) := by
  simpa [minB,Contains] using And.intro (min_le_min ha.1 hb.1) (min_le_min ha.2 hb.2)

theorem max_sound {a b : RatBounds} {x y : ℝ} (ha : a.Contains x) (hb : b.Contains y) :
    (maxB a b).Contains (max x y) := by
  simpa [maxB,Contains] using And.intro (max_le_max ha.1 hb.1) (max_le_max ha.2 hb.2)

theorem inv_sound {a : RatBounds} {x : ℝ} (ha : a.Contains x) (hp : 0 < a.lo) :
    (invB a).Contains x⁻¹ := by
  have h : (0:ℝ) < a.lo := by exact_mod_cast hp
  simpa [invB,Contains] using And.intro (inv_anti₀ (h.trans_le ha.1) ha.2) (inv_anti₀ h ha.1)

private theorem lower_linear {a b x v w : ℝ} (hx : a ≤ x ∧ x ≤ b) (ha : w ≤ a*v) (hb : w ≤ b*v) : w ≤ x*v := by
  rcases le_total 0 v with h|h
  · exact ha.trans (mul_le_mul_of_nonneg_right hx.1 h)
  · exact hb.trans (mul_le_mul_of_nonpos_right hx.2 h)

private theorem upper_linear {a b x v w : ℝ} (hx : a ≤ x ∧ x ≤ b) (ha : a*v ≤ w) (hb : b*v ≤ w) : x*v ≤ w := by
  rcases le_total 0 v with h|h
  · exact (mul_le_mul_of_nonneg_right hx.2 h).trans hb
  · exact (mul_le_mul_of_nonpos_right hx.1 h).trans ha

theorem mul_sound {a b : RatBounds} {x y : ℝ} (ha : a.Contains x) (hb : b.Contains y) :
    (mulB a b).Contains (x*y) := by
  simp only [mulB,Contains,Rat.cast_min,Rat.cast_max,Rat.cast_mul]
  rw [mul_comm x y]
  constructor
  · apply lower_linear hb
    · rw [mul_comm (b.lo:ℝ) x]; apply lower_linear ha <;> exact (min_le_left _ _).trans (by first | apply min_le_left | apply min_le_right)
    · rw [mul_comm (b.hi:ℝ) x]; apply lower_linear ha <;> exact (min_le_right _ _).trans (by first | apply min_le_left | apply min_le_right)
  · apply upper_linear hb
    · rw [mul_comm (b.lo:ℝ) x]; apply upper_linear ha <;> apply le_trans _ (le_max_left _ _) <;> first | apply le_max_left | apply le_max_right
    · rw [mul_comm (b.hi:ℝ) x]; apply upper_linear ha <;> apply le_trans _ (le_max_right _ _) <;> first | apply le_max_left | apply le_max_right

end RatBounds
end GoldbachEnergy
end

-- RealBoxEval
noncomputable section
open Real
namespace GoldbachEnergy

inductive ScalarOp where
  | lit (x : ℚ) | input (i : ℕ) | pi
  | add | neg | mul | inv | min | max | sqrt | atan
  | exp (a b : ExpCert) | log (a b : ExpCert)

noncomputable def ScalarOp.value (op : ScalarOp) (input : ℕ → ℝ) (x y : ℝ) : ℝ :=
  match op with
  | .lit r => r | .input i => input i | .pi => π
  | .add => x+y | .neg => -x | .mul => x*y | .inv => x⁻¹ | .min => Min.min x y | .max => Max.max x y
  | .sqrt => Real.sqrt x | .atan => Real.arctan x
  | .exp .. => Real.exp x | .log .. => Real.log x

def fits (s t : RatBounds) := decide (t.lo ≤ s.lo ∧ s.hi ≤ t.hi)

def ScalarOp.check (op : ScalarOp) (inputs : ℕ → RatBounds) (s a b : RatBounds) : Bool :=
  match op with
  | .lit x => fits ⟨x,x⟩ s | .input i => fits (inputs i) s | .pi => fits ⟨piLower,piUpper⟩ s
  | .add => fits (a.addB b) s | .neg => fits a.negB s | .mul => fits (a.mulB b) s
  | .min => fits (a.minB b) s | .max => fits (a.maxB b) s
  | .inv => decide (0 < a.lo) && fits a.invB s
  | .sqrt => decide (0 ≤ s.hi ∧ s.lo*s.lo ≤ a.lo ∧ a.hi ≤ s.hi*s.hi)
  | .atan => decide (0 ≤ a.lo ∧ 0 ≤ a.hi) && fits ⟨(atanPos a.lo).lo,(atanPos a.hi).hi⟩ s
  | .exp l h => l.check a.lo && h.check a.hi && fits ⟨(l.output a.lo).lo,(h.output a.hi).hi⟩ s
  | .log l h => l.check s.lo && h.check s.hi && decide ((l.output s.lo).hi ≤ a.lo ∧ a.hi ≤ (h.output s.hi).lo)

theorem fits_sound {s t : RatBounds} {v : ℝ} (h : fits s t = true) (hv : s.Contains v) : t.Contains v :=
  RatBounds.weaken hv (of_decide_eq_true h)

theorem ScalarOp.sound (op : ScalarOp) {inputs : ℕ → RatBounds} {input : ℕ → ℝ}
    (hi : ∀ i, (inputs i).Contains (input i)) {a b s : RatBounds} {x y : ℝ}
    (hx : a.Contains x) (hy : b.Contains y) (hc : op.check inputs s a b = true) :
    s.Contains (op.value input x y) := by
  cases op with
  | lit r => exact fits_sound hc ⟨le_rfl,le_rfl⟩
  | input i => exact fits_sound hc (hi i)
  | pi => exact fits_sound hc pi_endpoint_bounds
  | add => exact fits_sound hc (RatBounds.add_sound hx hy)
  | neg => exact fits_sound hc (RatBounds.neg_sound hx)
  | mul => exact fits_sound hc (RatBounds.mul_sound hx hy)
  | min => exact fits_sound hc (RatBounds.min_sound hx hy)
  | max => exact fits_sound hc (RatBounds.max_sound hx hy)
  | inv =>
    obtain ⟨hp,h⟩ := Bool.and_eq_true_iff.mp hc
    exact fits_sound h (RatBounds.inv_sound hx (of_decide_eq_true hp))
  | sqrt =>
    obtain ⟨hp,hl,hu⟩ := of_decide_eq_true hc
    exact sqrt_by_squares (by exact_mod_cast hp) ⟨(by exact_mod_cast hl : (s.lo:ℝ)*s.lo ≤ a.lo).trans hx.1,
      hx.2.trans (by exact_mod_cast hu : (a.hi:ℝ) ≤ (s.hi:ℝ)*s.hi)⟩
  | atan =>
    obtain ⟨hp,h⟩ := Bool.and_eq_true_iff.mp hc
    obtain ⟨hl,hu⟩ := of_decide_eq_true hp
    exact fits_sound h ⟨(atanPos_sound a.lo hl).1.trans (Real.arctan_le_arctan_iff.mpr hx.1),
      (Real.arctan_le_arctan_iff.mpr hx.2).trans (atanPos_sound a.hi hu).2⟩
  | exp l h =>
    obtain ⟨hh,fit⟩ := Bool.and_eq_true_iff.mp hc
    obtain ⟨hl,hu⟩ := Bool.and_eq_true_iff.mp hh
    exact fits_sound fit ⟨(l.sound _ hl).1.trans (Real.exp_le_exp.mpr hx.1),
      (Real.exp_le_exp.mpr hx.2).trans (h.sound _ hu).2⟩
  | log l h =>
    obtain ⟨hh,fit⟩ := Bool.and_eq_true_iff.mp hc
    obtain ⟨hl,hu⟩ := Bool.and_eq_true_iff.mp hh
    obtain ⟨h1,h2⟩ := of_decide_eq_true fit
    exact log_by_exp ((l.sound _ hl).2.trans ((by exact_mod_cast h1 : ((l.output s.lo).hi:ℝ) ≤ a.lo).trans hx.1))
      (hx.2.trans ((by exact_mod_cast h2 : (a.hi:ℝ) ≤ (h.output s.hi).lo).trans (h.sound _ hu).1))

end GoldbachEnergy
end

-- ScalarProgram
noncomputable section
open Real
namespace GoldbachEnergy

structure Instruction where
  op : ScalarOp
  left : Nat
  right : Nat
  bound : RatBounds

def zeroBounds : RatBounds := ⟨0,0⟩

noncomputable def values (input : ℕ → ℝ) : List Instruction → Array ℝ → Array ℝ
  | [], v => v
  | i::is, v =>
      let t := i.op.value input (v.getD i.left 0) (v.getD i.right 0)
      values input is (v.push t)

def checkProgram (input : ℕ → RatBounds) : List Instruction → Array RatBounds → Bool
  | [], _ => true
  | i::is, b =>
      i.op.check input i.bound (b.getD i.left zeroBounds) (b.getD i.right zeroBounds) &&
        checkProgram input is (b.push i.bound)

def programBounds : List Instruction → Array RatBounds → Array RatBounds
  | [], b => b
  | i::is, b => programBounds is (b.push i.bound)

def Consistent (b : Array RatBounds) (v : Array ℝ) : Prop :=
  b.size=v.size ∧ ∀ j, (b.getD j zeroBounds).Contains (v.getD j 0)

private theorem push_consistent {b : Array RatBounds} {v : Array ℝ} (hc : Consistent b v)
    {s : RatBounds} {x : ℝ} (hx : s.Contains x) : Consistent (b.push s) (v.push x) := by
  obtain ⟨hs,h⟩ := hc
  constructor
  · simp [hs]
  intro j
  by_cases hj : j < b.size
  · have hv : j < v.size := hs ▸ hj
    simpa [Array.getD,hj,hv,hj.le,hv.le,Array.getElem_push] using h j
  by_cases he : j=b.size
  · subst j; simpa [Array.getD,hs,Array.getElem_push] using hx
  · have hb : ¬j < (b.push s).size := by simp; omega
    have hv : ¬j < (v.push x).size := by simp; omega
    have hnb : ¬j ≤ b.size := by omega
    have hnv : ¬j ≤ v.size := by omega
    simp [Array.getD,hnb,hnv,zeroBounds,RatBounds.Contains]

theorem checkProgram_sound (is : List Instruction) {inputs : ℕ → RatBounds} {input : ℕ → ℝ}
    (hi : ∀ j, (inputs j).Contains (input j)) {b : Array RatBounds} {v : Array ℝ}
    (hc : Consistent b v) (h : checkProgram inputs is b=true) :
    Consistent (programBounds is b) (values input is v) := by
  induction is generalizing b v with
  | nil => exact hc
  | cons i is ih =>
    obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
    exact ih (push_consistent hc (i.op.sound hi (hc.2 _) (hc.2 _) h1)) h2

theorem program_from_empty (is : List Instruction) {inputs : ℕ → RatBounds} {input : ℕ → ℝ}
    (hi : ∀ j, (inputs j).Contains (input j)) (hc : checkProgram inputs is #[]=true) (j : ℕ) :
    ((programBounds is #[]).getD j zeroBounds).Contains ((values input is #[]).getD j 0) :=
  (checkProgram_sound is hi ⟨rfl,by simp [Array.getD,zeroBounds,RatBounds.Contains]⟩ hc).2 j

end GoldbachEnergy
end

-- ScalarTemplate
noncomputable section
open Real
namespace GoldbachEnergy

inductive OpCode where
  | lit (r : ℚ) | input (i : ℕ) | pi | add | neg | mul | inv | min | max | sqrt | atan | exp | log
  deriving DecidableEq

def ScalarOp.code : ScalarOp → OpCode
  | .lit r => .lit r | .input i => .input i | .pi => .pi
  | .add => .add | .neg => .neg | .mul => .mul | .inv => .inv | .min => .min | .max => .max
  | .sqrt => .sqrt | .atan => .atan | .exp .. => .exp | .log .. => .log

noncomputable def OpCode.value (op : OpCode) (input : ℕ → ℝ) (x y : ℝ) : ℝ :=
  match op with
  | .lit r => r | .input i => input i | .pi => π
  | .add => x+y | .neg => -x | .mul => x*y | .inv => x⁻¹ | .min => Min.min x y | .max => Max.max x y
  | .sqrt => Real.sqrt x | .atan => Real.arctan x | .exp => Real.exp x | .log => Real.log x

theorem code_value (op : ScalarOp) (input : ℕ → ℝ) (x y : ℝ) :
    op.code.value input x y = op.value input x y := by cases op <;> rfl

structure TemplateStep where
  code : OpCode
  left : Nat
  right : Nat
  deriving DecidableEq

def Instruction.shape (s : Instruction) : TemplateStep := ⟨s.op.code,s.left,s.right⟩

noncomputable def templateValues (input : ℕ → ℝ) : List TemplateStep → Array ℝ → Array ℝ
  | [], v => v
  | i::is,v => templateValues input is (v.push (i.code.value input (v.getD i.left 0) (v.getD i.right 0)))

theorem same_scalar_formula (is : List Instruction) (input : ℕ → ℝ) (v : Array ℝ) :
    templateValues input (is.map Instruction.shape) v = values input is v := by
  induction is generalizing v with
  | nil => rfl
  | cons i is ih =>
      simp only [List.map_cons,templateValues,Instruction.shape,values,code_value,ih]

theorem template_from_witness (is : List Instruction) (ts : List TemplateStep) (hs : is.map Instruction.shape=ts)
    {inputs : ℕ → RatBounds} {input : ℕ → ℝ} (hi : ∀ j, (inputs j).Contains (input j))
    (hc : checkProgram inputs is #[]=true) (j : ℕ) :
    ((programBounds is #[]).getD j zeroBounds).Contains ((templateValues input ts #[]).getD j 0) := by
  rw [← hs,same_scalar_formula]
  exact program_from_empty is hi hc j

end GoldbachEnergy
end

-- LookupOperation
noncomputable section
namespace GoldbachEnergy
open ExpLookup

structure LookupEntry where
  x : ℚ
  n : Nat
  bound : RatBounds

def LookupEntry.zero : LookupEntry := ⟨0,0,⟨1,1⟩⟩

def LookupEntry.test (e : LookupEntry) := valid e.x e.n && fits (enclosure e.x e.n) e.bound
def LookupEntry.Correct (e : LookupEntry) : Prop := e.bound.Contains (Real.exp (e.x:ℝ))

theorem LookupEntry.zero_correct : LookupEntry.zero.Correct := by
  simp [LookupEntry.zero,LookupEntry.Correct,RatBounds.Contains]

theorem entry_correct (e : LookupEntry) (h : e.test=true) : e.Correct := by
  obtain ⟨tick,fit⟩ := Bool.and_eq_true_iff.mp h
  exact fits_sound fit (enclosure_sound _ _ tick)

theorem table_correct (t : Array LookupEntry) (h : t.all LookupEntry.test=true) (j : Nat) :
    (t.getD j LookupEntry.zero).Correct := by
  by_cases hj : j<t.size
  · simpa [Array.getD,hj] using entry_correct t[j] ((Array.all_eq_true.mp h) j hj)
  · simpa [Array.getD,hj] using LookupEntry.zero_correct

inductive LookupOp where
  | ordinary (op : ScalarOp)
  | exp (lo hi : Nat)
  | log (lo hi : Nat)

def LookupOp.code : LookupOp → OpCode
  | .ordinary op => op.code | .exp .. => .exp | .log .. => .log

def LookupOp.test (op : LookupOp) (table : Nat → LookupEntry) (inputs : Nat → RatBounds)
    (s a b : RatBounds) : Bool :=
  match op with
  | .ordinary f => f.check inputs s a b
  | .exp l h =>
    decide ((table l).x = a.lo ∧ (table h).x = a.hi) &&
      fits ⟨(table l).bound.lo,(table h).bound.hi⟩ s
  | .log l h =>
    decide ((table l).x=s.lo ∧ (table h).x=s.hi ∧ (table l).bound.hi ≤ a.lo ∧ a.hi ≤ (table h).bound.lo)

theorem LookupOp.correct (op : LookupOp) {table : Nat → LookupEntry} (cert : ∀ i,(table i).Correct)
    {inputs : ℕ → RatBounds} {input : ℕ → ℝ} (hi : ∀ i,(inputs i).Contains (input i))
    {s a b : RatBounds} {x y : ℝ} (hx : a.Contains x) (hy : b.Contains y) (hc : op.test table inputs s a b=true) :
    s.Contains (op.code.value input x y) := by
  cases op with
  | ordinary f => simpa [LookupOp.code,code_value] using f.sound hi hx hy hc
  | exp l h =>
    obtain ⟨coords,fit⟩ := Bool.and_eq_true_iff.mp hc
    obtain ⟨hl,hh⟩ := of_decide_eq_true coords
    have low := (cert l).1
    have high := (cert h).2
    rw [hl] at low; rw [hh] at high
    exact fits_sound fit ⟨low.trans (Real.exp_le_exp.mpr hx.1),(Real.exp_le_exp.mpr hx.2).trans high⟩
  | log l h =>
    obtain ⟨hl,hh,ls,hs⟩ := of_decide_eq_true hc
    have low := (cert l).2
    have high := (cert h).1
    rw [hl] at low; rw [hh] at high
    exact log_by_exp (low.trans ((by exact_mod_cast ls : ((table l).bound.hi:ℝ) ≤ a.lo).trans hx.1))
      (hx.2.trans ((by exact_mod_cast hs : (a.hi:ℝ) ≤ (table h).bound.lo).trans high))

end GoldbachEnergy
end

-- SampleTransfer
noncomputable section
open RadixExp GoldbachEnergy
namespace ExpLookup

def Sample.positive (s : Sample) : RatBounds := asBounds ⟨s.lo,s.hi⟩
def Sample.atSign (s : Sample) (x : ℚ) : RatBounds :=
  let b := s.positive
  if 0≤x then b else ⟨b.hi⁻¹,b.lo⁻¹⟩

theorem sample_sound (s : Sample) (hs : s.check=true) (x : ℚ)
    (hl : (s.n:ℚ)/ticks ≤ |x|) (hh : |x| ≤ ((s.n+1:Nat):ℚ)/ticks) :
    (s.atSign x).Contains (Real.exp (x:ℝ)) := by
  obtain ⟨hn,hp,hL,hH⟩ := of_decide_eq_true hs
  have p : (0:ℝ) < (s.positive.lo:ℝ) := by
    simp only [Sample.positive,asBounds,Rat.cast_div,Rat.cast_natCast]
    exact div_pos (by exact_mod_cast hp) (by norm_num [arithmeticScale])
  have lx : (s.n:ℝ)/ticks ≤ |(x:ℝ)| := by
    have h : (↑((s.n:ℚ)/ticks):ℝ) ≤ ((|x|:ℚ):ℝ) := Rat.cast_le.mpr hl
    simpa only [Rat.cast_div,Rat.cast_natCast,Rat.cast_abs] using h
  have hx : |(x:ℝ)| ≤ ((s.n+1:Nat):ℝ)/ticks := by
    have h : ((|x|:ℚ):ℝ) ≤ (↑(((s.n+1:Nat):ℚ)/ticks):ℝ) := Rat.cast_le.mpr hh
    simpa only [Rat.cast_div,Rat.cast_natCast,Rat.cast_abs] using h
  have L := (at_ticks s.n (by omega)).1.trans (Real.exp_le_exp.mpr lx)
  have H := (Real.exp_le_exp.mpr hx).trans (at_ticks (s.n+1) hn).2
  have b : s.positive.Contains (Real.exp |(x:ℝ)|) := by
    simp only [asBounds,Sample.positive,RatBounds.Contains,Rat.cast_div,Rat.cast_natCast] at L H ⊢
    refine ⟨(div_le_div_of_nonneg_right (by exact_mod_cast hL) (by positivity)).trans L,
      H.trans (div_le_div_of_nonneg_right (by exact_mod_cast hH) (by positivity))⟩
  by_cases pos : 0≤x
  · simpa [Sample.atSign,pos,abs_of_nonneg (by exact_mod_cast pos : (0:ℝ)≤x)] using b
  · have neg : (x:ℝ)<0 := by exact_mod_cast lt_of_not_ge pos
    simpa [Sample.atSign,pos,abs_of_neg neg,RatBounds.Contains] using exp_neg_bounds p b

end ExpLookup
end

-- BankEntry
noncomputable section
namespace ExpLookup
open GoldbachEnergy RadixExp

def entryFits (s : Sample) (e : LookupEntry) :=
  decide ((s.n:ℚ)/ticks ≤ |e.x| ∧ |e.x| ≤ ((s.n+1:Nat):ℚ)/ticks) && fits (s.atSign e.x) e.bound

theorem matches_sound (s : Sample) (ok : s.check=true) (e : LookupEntry) (h : entryFits s e=true) :
    e.Correct := by
  obtain ⟨inside,outer⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨lo,hi⟩ := of_decide_eq_true inside
  exact fits_sound outer (sample_sound s ok e.x lo hi)

def testBank (entries : Array LookupEntry) (index : Array Nat) (bank : Nat → Sample) :=
  (Array.range entries.size).all fun i => entryFits (bank (index.getD i 0)) (entries.getD i LookupEntry.zero)

theorem bank_table_correct {entries : Array LookupEntry} (index : Array Nat) (bank : Nat → Sample)
    (ok : ∀ i,(bank i).check=true) (pass : testBank entries index bank=true) (i : Nat) :
    (entries.getD i LookupEntry.zero).Correct := by
  by_cases hi : i < entries.size
  · have member : i < (Array.range entries.size).size := by simpa using hi
    have h := (Array.all_eq_true.mp pass) i member
    apply matches_sound (bank (index.getD i 0)) (ok _)
    simpa using h
  · simpa [Array.getD,hi] using LookupEntry.zero_correct

end ExpLookup
end

-- CalcLanguage
noncomputable section
namespace GoldbachEnergy

inductive MathExpr where
  | rational (x : ℚ) | varRef (i : Nat) | pi
  | unary (code : OpCode) (a : MathExpr)
  | binary (code : OpCode) (a b : MathExpr)
  deriving DecidableEq

noncomputable def MathExpr.real (input : ℕ → ℝ) : MathExpr → ℝ
  | .rational r => r | .varRef i => input i | .pi => Real.pi
  | .unary op a => op.value input (a.real input) 0
  | .binary op a b => op.value input (a.real input) (b.real input)

def OpCode.expr (op : OpCode) (a b : MathExpr) : MathExpr :=
  match op with
  | .lit r => .rational r | .input i => .varRef i | .pi => .pi
  | .neg | .sqrt | .atan | .inv | .exp | .log => .unary op a
  | .add | .mul | .min | .max => .binary op a b

theorem expr_value (c : OpCode) (input : ℕ → ℝ) (a b : MathExpr) :
    (c.expr a b).real input = c.value input (a.real input) (b.real input) := by cases c <;> rfl

def buildFormula : List TemplateStep → Array MathExpr → Array MathExpr
  | [], a => a
  | i::is,a => buildFormula is (a.push (i.code.expr (a.getD i.left (.rational 0)) (a.getD i.right (.rational 0))))

private theorem at_mapped (input : ℕ → ℝ) (a : Array MathExpr) (i : Nat) :
    (a.map (MathExpr.real input)).getD i 0 = (a.getD i (.rational 0)).real input := by
  by_cases h : i < a.size
  · simp [Array.getD,h]
  · simp [Array.getD,h,MathExpr.real]

theorem compiled_formula (is : List TemplateStep) (input : ℕ → ℝ) (a : Array MathExpr) :
    templateValues input is (a.map (MathExpr.real input)) = (buildFormula is a).map (MathExpr.real input) := by
  induction is generalizing a with
  | nil => rfl
  | cons i is ih =>
    simp only [templateValues,buildFormula]
    rw [← ih,Array.map_push,expr_value,at_mapped,at_mapped]

theorem explicit_expression_bound (is : List Instruction) (ts : List TemplateStep) (hs : is.map Instruction.shape=ts)
    {inputs : ℕ → RatBounds} {input : ℕ → ℝ} (hi : ∀ j, (inputs j).Contains (input j))
    (hc : checkProgram inputs is #[]=true) (j : ℕ) (e : MathExpr)
    (he : (buildFormula ts #[]).getD j (.rational 0) = e) :
    ((programBounds is #[]).getD j zeroBounds).Contains (e.real input) := by
  have h := template_from_witness is ts hs hi hc j
  have hval := compiled_formula ts input #[]
  simp only [Array.map_empty] at hval
  rwa [hval,at_mapped,he] at h

end GoldbachEnergy
end

-- GlobalPool
noncomputable section
open Real
namespace GoldbachEnergy

structure PoolNode where
  op : LookupOp
  left : Nat
  right : Nat
  bound : RatBounds

def PoolNode.zero : PoolNode := ⟨.ordinary (.lit 0),0,0,zeroBounds⟩
abbrev Pool := Array PoolNode

def Pool.node (p : Pool) (i : Nat) := p.getD i PoolNode.zero
def Pool.prior (p : Pool) (i j : Nat) := if j < i then (p.node j).bound else zeroBounds

def Pool.test (p : Pool) (t : Nat → LookupEntry) (i : Nat) : Bool :=
  let n := p.node i
  n.op.test t (fun _ => zeroBounds) n.bound (p.prior i n.left) (p.prior i n.right)

noncomputable def Pool.value (p : Pool) (i : Nat) : ℝ :=
  let n := p.node i
  n.op.code.value (fun _ => 0) (if h : n.left < i then p.value n.left else 0)
    (if h : n.right < i then p.value n.right else 0)
termination_by i

theorem Pool.correct (p : Pool) {t : Nat → LookupEntry} (ht : ∀ j,(t j).Correct)
    (hc : ∀ i,i < p.size → p.test t i=true) (i : Nat) (hi : i < p.size) : (p.node i).bound.Contains (p.value i) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have prior (j : Nat) : (p.prior i j).Contains (if j < i then p.value j else 0) := by
      by_cases hj : j < i
      · simpa [Pool.prior,hj] using ih j hj (hj.trans hi)
      · simp [Pool.prior,hj,zeroBounds,RatBounds.Contains]
    rw [Pool.value]
    exact (p.node i).op.correct ht (fun _ => (show zeroBounds.Contains (0:ℝ) by simp [zeroBounds,RatBounds.Contains]))
      (prior _) (prior _) (hc i hi)

end GoldbachEnergy
end

-- BindPool
noncomputable section
namespace GoldbachEnergy

def OpCode.instantiateAt (f : Nat → ℚ) : OpCode → OpCode
  | .input i => .lit (f i)
  | c => c

def OpCode.leftUsed : OpCode → Bool
  | .lit _ | .input _ | .pi => false
  | _ => true

def OpCode.rightUsed : OpCode → Bool
  | .add | .mul | .min | .max => true
  | _ => false

theorem OpCode.instantiate_value (f : Nat → ℚ) (c : OpCode) (x y a b : ℝ)
    (hl : c.leftUsed=true → x=a) (hr : c.rightUsed=true → y=b) :
    c.value (fun i => f i) x y = (c.instantiateAt f).value (fun _ => 0) a b := by
  cases c <;> simp_all [leftUsed,rightUsed,instantiateAt,OpCode.value]

def wireOK (ids : Array Nat) (localRef globalRef current : Nat) :=
  decide (localRef < ids.size ∧ globalRef < current ∧ ids.getD localRef 0=globalRef)

def boundAt (p : Pool) (f : Nat → ℚ) (ids : Array Nat) (step : TemplateStep) (i : Nat) :=
  let n := p.node i
  decide (i < p.size ∧ step.code.instantiateAt f=n.op.code) &&
    (!step.code.leftUsed || wireOK ids step.left n.left i) &&
    (!step.code.rightUsed || wireOK ids step.right n.right i)

theorem boundAt_value {p : Pool} {f : Nat → ℚ} {ids : Array Nat} {s : TemplateStep} {i : Nat}
    (h : boundAt p f ids s i=true) :
    s.code.value (fun j => f j) ((ids.map p.value).getD s.left 0) ((ids.map p.value).getD s.right 0)=p.value i := by
  obtain ⟨h1,hR⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hc,hL⟩ := Bool.and_eq_true_iff.mp h1
  obtain ⟨_,eqn⟩ := of_decide_eq_true hc
  have wire (used : Bool) (localRef globalRef : Nat) (pass : (!used || wireOK ids localRef globalRef i)=true)
      (hu : used=true) :
      (ids.map p.value).getD localRef 0=(if globalRef < i then p.value globalRef else 0) := by
    have test : wireOK ids localRef globalRef i=true := by simpa [hu] using pass
    obtain ⟨loc,glob,eqref⟩ := of_decide_eq_true test
    simp [Array.getD,loc] at eqref
    simp [Array.getD,loc,glob,eqref]
  rw [Pool.value,← eqn]
  exact s.code.instantiate_value f _ _ _ _ (wire _ _ _ hL) (wire _ _ _ hR)

def checkBindings (p : Pool) (f : Nat → ℚ) : List (TemplateStep × Nat) → Array Nat → Bool
  | [],_ => true
  | (s,i)::ss,ids => boundAt p f ids s i && checkBindings p f ss (ids.push i)

def bindingOutput : List (TemplateStep × Nat) → Array Nat → Array Nat
  | [],ids => ids
  | (_,i)::ss,ids => bindingOutput ss (ids.push i)

theorem bindings_sound (p : Pool) (f : Nat → ℚ) (ss : List (TemplateStep × Nat)) (ids : Array Nat)
    (h : checkBindings p f ss ids=true) :
    templateValues (fun j => f j) (ss.map Prod.fst) (ids.map p.value)=
      (bindingOutput ss ids).map p.value := by
  induction ss generalizing ids with
  | nil => rfl
  | cons pair ss ih =>
    obtain ⟨s,i⟩ := pair
    obtain ⟨one,rest⟩ := Bool.and_eq_true_iff.mp h
    simp only [List.map_cons,templateValues,bindingOutput]
    rw [boundAt_value one,← Array.map_push]
    exact ih _ rest

end GoldbachEnergy
end

-- ScaledData
noncomputable section
namespace ScaledGrid

def scale : Int := 9134385233318143238773030204476768872849578393600000000000000000000
def piLo : Int := (314159265358979323846 : Int)*(scale/10^20)
def piHi : Int := (314159265358979323847 : Int)*(scale/10^20)

structure Bounds where
  lo : Int
  hi : Int
  deriving Inhabited, DecidableEq

structure Entry where
  x : Int
  b : Bounds
  deriving Inhabited

inductive Op where
  | lit | pi | add | neg | mul | inv | min | max | sqrt
  | atan (lo hi : Nat) | exp (lo hi : Nat) | log (lo hi : Nat)
  deriving Inhabited

structure Node where
  op : Op
  left : Nat
  right : Nat
  b : Bounds
  deriving Inhabited

inductive Table (α : Type) where
  | leaf (a : Array α)
  | branch (cut : Nat) (l r : Table α)
  deriving Inhabited

def Table.fetch {α : Type} [Inhabited α] : Table α → Nat → α
  | .leaf a, i => a.getD i default
  | .branch k l r, i => if i < k then l.fetch i else r.fetch (i-k)

def inside (b : Bounds) (l h : Int) : Bool := decide (b.lo ≤ l ∧ h ≤ b.hi)

def oneProduct (b : Bounds) (a c : Int) : Bool :=
  decide (b.lo*scale ≤ a*c ∧ a*c ≤ b.hi*scale)

def unaryTable (t : Nat → Entry) (l h : Nat) (s a : Bounds) :=
  decide ((t l).x=a.lo ∧ (t h).x=a.hi ∧ s.lo ≤ (t l).b.lo ∧ (t h).b.hi ≤ s.hi)

def Op.test (op : Op) (expT atanT : Nat → Entry) (s a b : Bounds) : Bool :=
  match op with
  | .lit => decide (s.lo=s.hi)
  | .pi => inside s piLo piHi
  | .add => inside s (a.lo+b.lo) (a.hi+b.hi)
  | .neg => inside s (-a.hi) (-a.lo)
  | .mul => oneProduct s a.lo b.lo && oneProduct s a.lo b.hi &&
      oneProduct s a.hi b.lo && oneProduct s a.hi b.hi
  | .inv => decide (0 < a.lo ∧ s.lo*a.hi ≤ scale*scale ∧ scale*scale ≤ s.hi*a.lo)
  | .min => inside s (Min.min a.lo b.lo) (Min.min a.hi b.hi)
  | .max => inside s (Max.max a.lo b.lo) (Max.max a.hi b.hi)
  | .sqrt => decide (0 ≤ s.hi ∧ s.lo*s.lo ≤ a.lo*scale ∧ a.hi*scale ≤ s.hi*s.hi)
  | .exp l h => unaryTable expT l h s a
  | .atan l h => unaryTable atanT l h s a
  | .log l h => decide ((expT l).x=s.lo ∧ (expT h).x=s.hi ∧
      (expT l).b.hi ≤ a.lo ∧ a.hi ≤ (expT h).b.lo)

def prior (pool : Nat → Node) (i j : Nat) : Bounds :=
  if j < i then (pool j).b else ⟨0,0⟩

def testAt (pool : Nat → Node) (expT atanT : Nat → Entry) (i : Nat) :=
  let n := pool i
  n.op.test expT atanT n.b (prior pool i n.left) (prior pool i n.right)

def segment (test : Nat → Bool) (start count : Nat) :=
  (Array.range count).all fun j => test (start+j)

def Checked (test : Nat → Bool) (lo hi : Nat) := ∀ i, lo ≤ i → i < hi → test i=true

theorem segment_sound {test : Nat → Bool} {lo size : Nat} (h : segment test lo size=true) :
    Checked test lo (lo+size) := by
  intro i hl hh
  have mem : i-lo < (Array.range size).size := by simp; omega
  have q := (Array.all_eq_true.mp h) (i-lo) mem
  simpa [Nat.add_sub_of_le hl] using q

theorem Checked.join {test : Nat → Bool} {a b c : Nat}
    (l : Checked test a b) (r : Checked test b c) : Checked test a c := by
  intro i lo hi
  by_cases h : i < b
  · exact l i lo h
  · exact r i (Nat.le_of_not_lt h) hi

end ScaledGrid
end

-- ScaledRefs
noncomputable section
namespace ScaledGrid
inductive Tag where
  | literal (x : Int) | input (j : Nat) | pi | add | neg | mul | inv | min | max | sqrt | atan | exp | log
  deriving Inhabited, DecidableEq

def Tag.fill (f : Nat → Int) : Tag → Tag
  | .input j => .literal (f j)
  | k => k

def Op.tag (x : Int) : Op → Tag
  | .lit => .literal x | .pi => .pi | .add => .add | .neg => .neg | .mul => .mul | .inv => .inv
  | .min => .min | .max => .max | .sqrt => .sqrt | .atan .. => .atan | .exp .. => .exp | .log .. => .log

def Tag.leftUsed : Tag → Bool
  | .literal .. | .input .. | .pi => false
  | _ => true

def Tag.rightUsed : Tag → Bool
  | .add | .mul | .min | .max => true
  | _ => false

structure Step where
  tag : Tag
  left : Nat
  right : Nat
  deriving Inhabited

def WireOK (ids : Nat → Nat) (localRef globalRef loc glob : Nat) :=
  localRef < loc ∧ globalRef < glob ∧ ids localRef=globalRef

def wire (ids : Nat → Nat) (localRef globalRef loc glob : Nat) :=
  decide (localRef < loc ∧ globalRef < glob ∧ ids localRef=globalRef)

def binding (pool : Nat → Node) (size : Nat) (f : Nat → Int) (tape : Nat → Step) (ids : Nat → Nat) (j : Nat) :=
  let g := ids j
  let n := pool g
  let s := tape j
  decide (g < size ∧ s.tag.fill f=n.op.tag n.b.lo) &&
    (!s.tag.leftUsed || wire ids s.left n.left j g) &&
    (!s.tag.rightUsed || wire ids s.right n.right j g)

def entryRefs (ne na : Nat) : Op → Bool
  | .log l h | .exp l h => decide (l < ne ∧ h < ne)
  | .atan l h => decide (l < na ∧ h < na)
  | _ => true

end ScaledGrid
end

-- DirectData
noncomputable section
namespace ScaledGrid

structure Witness where
  b : Bounds
  l : Nat
  h : Nat
  deriving Inhabited

def Tag.op (l h : Nat) : Tag → Op
  | .literal _ | .input _ => .lit
  | .pi => .pi | .add => .add | .neg => .neg | .mul => .mul | .min => .min | .max => .max
  | .inv => .inv | .sqrt => .sqrt | .atan => .atan l h | .exp => .exp l h | .log => .log l h

def Tag.bounds (v : Nat → Int) (b : Bounds) : Tag → Bounds
  | .literal x => ⟨x,x⟩ | .input j => ⟨v j,v j⟩ | _ => b

def directNode (tape : Nat → Step) (v : Nat → Int) (w : Nat → Witness) (j : Nat) : Node :=
  let s := tape j
  let a := w j
  ⟨s.tag.op a.l a.h,s.left,s.right,s.tag.bounds v a.b⟩

def directTest (tape : Nat → Step) (v : Nat → Int) (w : Nat → Witness)
    (e a : Nat → Entry) (ne na : Nat) (j : Nat) : Bool :=
  let pool := directNode tape v w
  testAt pool e a j && entryRefs ne na (pool j).op

end ScaledGrid
end

-- ScaledSound
noncomputable section
open Real GoldbachEnergy
namespace ScaledGrid

def rational (x : Int) : ℚ := (x:ℚ)/(scale:ℚ)
noncomputable def val (x : Int) : ℝ := (x:ℝ)/(scale:ℝ)
def Bounds.Holds (b : Bounds) (x : ℝ) := val b.lo ≤ x ∧ x ≤ val b.hi

private theorem spos : (0:ℝ) < (scale:ℝ) := by norm_num [scale]
@[simp] theorem rational_cast (x : Int) : (rational x : ℝ)=val x := by simp [rational,val]
@[simp] theorem val_zero : val 0=0 := by simp [val]
@[simp] theorem val_scale : val scale=1 := div_self spos.ne'
@[simp] theorem val_neg (a : Int) : val (-a)= -(val a) := by simp [val,neg_div]
@[simp] theorem val_add (a b : Int) : val (a+b)=val a+val b := by simp [val,add_div]
theorem val_mono {a b : Int} (h : a ≤ b) : val a ≤ val b :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) spos.le
theorem val_strict {a b : Int} (h : a < b) : val a < val b :=
  div_lt_div_of_pos_right (by exact_mod_cast h) spos
@[simp] theorem val_min (a b : Int) : val (min a b)=min (val a) (val b) :=
  (show Monotone val from fun _ _ h => val_mono h).map_min
@[simp] theorem val_max (a b : Int) : val (max a b)=max (val a) (val b) :=
  (show Monotone val from fun _ _ h => val_mono h).map_max

private theorem product_le {a b c d : Int} (h : a*b ≤ c*d) :
    val a*val b ≤ val c*val d := by
  unfold val
  rw [div_mul_div_comm,div_mul_div_comm]
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (mul_nonneg spos.le spos.le)

theorem interval_of_inside (s : Bounds) (l h : Int) (p : inside s l h=true)
    {x : ℝ} (low : val l ≤ x) (high : x ≤ val h) : s.Holds x := by
  obtain ⟨a,b⟩ := of_decide_eq_true p
  exact ⟨(val_mono a).trans low,high.trans (val_mono b)⟩

private theorem corner (s : Bounds) {a b : Int} (h : oneProduct s a b=true) :
    s.Holds (val a*val b) := by
  obtain ⟨l,u⟩ := of_decide_eq_true h
  exact ⟨by simpa using product_le l,by simpa using product_le u⟩

private theorem interpolate {a b t z l u : ℝ}
    (ht : a ≤ t ∧ t ≤ b) (ha : l ≤ a*z ∧ a*z ≤ u) (hb : l ≤ b*z ∧ b*z ≤ u) :
    l ≤ t*z ∧ t*z ≤ u := by
  rcases le_total 0 z with h|h
  · exact ⟨ha.1.trans (mul_le_mul_of_nonneg_right ht.1 h),(mul_le_mul_of_nonneg_right ht.2 h).trans hb.2⟩
  · exact ⟨hb.1.trans (mul_le_mul_of_nonpos_right ht.2 h),(mul_le_mul_of_nonpos_right ht.1 h).trans ha.2⟩

theorem interval_mul {e t : Nat → Entry} {s a b : Bounds} {x y : ℝ} (hx : a.Holds x) (hy : b.Holds y)
    (p : Op.mul.test e t s a b=true) : s.Holds (x*y) := by
  obtain ⟨⟨⟨ll,lh⟩,hl⟩,hh⟩ := (by simpa only [Op.test,Bool.and_eq_true_iff] using p :
    ((oneProduct s a.lo b.lo=true ∧ oneProduct s a.lo b.hi=true) ∧ oneProduct s a.hi b.lo=true) ∧ oneProduct s a.hi b.hi=true)
  have lb := interpolate hx (corner s ll) (corner s hl)
  have ub := interpolate hx (corner s lh) (corner s hh)
  rw [mul_comm] at lb ub ⊢
  exact interpolate hy lb ub

theorem interval_inv {e t : Nat → Entry} {s a b : Bounds} {x : ℝ} (hx : a.Holds x)
    (p : Op.inv.test e t s a b=true) : s.Holds x⁻¹ := by
  obtain ⟨pos,l,h⟩ := of_decide_eq_true p
  have ap : 0 < val a.lo := by simpa using val_strict pos
  have xp := ap.trans_le hx.1
  have bp := xp.trans_le hx.2
  have lower : val s.lo * val a.hi ≤ 1 := by simpa using product_le l
  have upper : 1 ≤ val s.hi * val a.lo := by simpa using product_le h
  have le : val s.lo ≤ 1/val a.hi := (le_div_iff₀ bp).2 lower
  have ge : 1/val a.lo ≤ val s.hi := (div_le_iff₀ ap).2 upper
  simp only [one_div] at le ge
  exact ⟨le.trans (inv_anti₀ xp hx.2),(inv_anti₀ ap hx.1).trans ge⟩

theorem interval_sqrt {e t : Nat → Entry} {s a b : Bounds} {x : ℝ} (hx : a.Holds x)
    (p : Op.sqrt.test e t s a b=true) : s.Holds (Real.sqrt x) := by
  obtain ⟨hp,hl,hh⟩ := of_decide_eq_true p
  have h0 : 0 ≤ val s.hi := by simpa using val_mono hp
  have h1 : val s.lo*val s.lo ≤ val a.lo := by simpa using product_le hl
  have h2 : val a.hi ≤ val s.hi*val s.hi := by simpa using product_le hh
  exact sqrt_by_squares h0 ⟨h1.trans hx.1,hx.2.trans h2⟩

end ScaledGrid
end

-- ScaledEval
noncomputable section
open GoldbachEnergy
namespace ScaledGrid

def Op.code (lit : Int) : Op → OpCode
  | .lit => .lit (rational lit) | .pi => .pi | .add => .add | .neg => .neg | .mul => .mul
  | .min => .min | .max => .max | .inv => .inv | .sqrt => .sqrt
  | .exp .. => .exp | .log .. => .log | .atan .. => .atan

def ExpEntry (e : Entry) := e.b.Holds (Real.exp (val e.x))
def AtanEntry (e : Entry) := e.b.Holds (Real.arctan (val e.x))

def Op.Lookups (e t : Nat → Entry) : Op → Prop
  | .exp l h | .log l h => ExpEntry (e l) ∧ ExpEntry (e h)
  | .atan l h => AtanEntry (t l) ∧ AtanEntry (t h)
  | _ => True

theorem unary_sound {f : ℝ → ℝ} (hf : Monotone f) (t : Nat → Entry) (l h : Nat) (s a : Bounds)
    {x : ℝ} (hx : a.Holds x)
    (lo : (t l).b.Holds (f (val (t l).x))) (hi : (t h).b.Holds (f (val (t h).x)))
    (p : unaryTable t l h s a=true) : s.Holds (f x) := by
  obtain ⟨pl,ph,cl,ch⟩ := of_decide_eq_true p
  rw [pl] at lo
  rw [ph] at hi
  exact ⟨(val_mono cl).trans (lo.1.trans (hf hx.1)),(hf hx.2).trans (hi.2.trans (val_mono ch))⟩

theorem eval_one (op : Op) {e t : Nat → Entry} {s a b : Bounds} {x y : ℝ}
    (hs : op.Lookups e t) (hx : a.Holds x) (hy : b.Holds y) (p : op.test e t s a b=true) :
    s.Holds ((op.code s.lo).value (fun _ => 0) x y) := by
  cases op with
  | lit =>
    have eqn : s.lo=s.hi := of_decide_eq_true p
    simp [Op.code,OpCode.value,Bounds.Holds,rational_cast,eqn]
  | pi =>
    change s.Holds Real.pi
    apply interval_of_inside _ _ _ p
    · convert pi_endpoint_bounds.1 using 1 <;> norm_num [val,piLo,scale,piLower]
    · convert pi_endpoint_bounds.2 using 1 <;> norm_num [val,piHi,scale,piUpper]
  | add =>
    apply interval_of_inside _ _ _ p
    · simpa [Op.code,OpCode.value] using add_le_add hx.1 hy.1
    · simpa [Op.code,OpCode.value] using add_le_add hx.2 hy.2
  | neg =>
    apply interval_of_inside _ _ _ p
    · simpa [Op.code,OpCode.value] using neg_le_neg hx.2
    · simpa [Op.code,OpCode.value] using neg_le_neg hx.1
  | min =>
    apply interval_of_inside _ _ _ p
    · simpa [Op.code,OpCode.value] using min_le_min hx.1 hy.1
    · simpa [Op.code,OpCode.value] using min_le_min hx.2 hy.2
  | max =>
    apply interval_of_inside _ _ _ p
    · simpa [Op.code,OpCode.value] using max_le_max hx.1 hy.1
    · simpa [Op.code,OpCode.value] using max_le_max hx.2 hy.2
  | mul => exact interval_mul hx hy p
  | inv => exact interval_inv hx p
  | sqrt => exact interval_sqrt (e := e) (t := t) (b := b) hx p
  | exp l h => exact unary_sound Real.exp_monotone e l h s a hx hs.1 hs.2 p
  | atan l h => exact unary_sound (fun _ _ h => Real.arctan_le_arctan_iff.mpr h) t l h s a hx hs.1 hs.2 p
  | log l h =>
    obtain ⟨coordsL,coordsH,low,high⟩ := of_decide_eq_true p
    have left := hs.1.2
    have right := hs.2.1
    rw [coordsL] at left
    rw [coordsH] at right
    exact log_by_exp (left.trans ((val_mono low).trans hx.1)) (hx.2.trans ((val_mono high).trans right))

noncomputable def nodeValue (pool : Nat → Node) (i : Nat) : ℝ :=
  let n := pool i
  (n.op.code n.b.lo).value (fun _ => 0) (if _h : n.left < i then nodeValue pool n.left else 0)
    (if _h : n.right < i then nodeValue pool n.right else 0)
termination_by i

theorem table_holds (pool : Nat → Node) (e t : Nat → Entry) {size : Nat}
    (valid : ∀ i, i < size → (pool i).op.Lookups e t)
    (checked : Checked (testAt pool e t) 0 size) (i : Nat) (hi : i < size) :
    (pool i).b.Holds (nodeValue pool i) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have prior_holds (j : Nat) : (prior pool i j).Holds (if j < i then nodeValue pool j else 0) := by
      by_cases hj : j < i
      · simpa [prior,hj] using ih j hj (hj.trans hi)
      · simp [prior,hj,Bounds.Holds]
    rw [nodeValue]
    exact eval_one _ (valid i hi) (prior_holds _) (prior_holds _) (checked i (Nat.zero_le _) hi)

end ScaledGrid
end

-- ScaledBinding
noncomputable section
open GoldbachEnergy
namespace ScaledGrid

def Tag.code : Tag → OpCode
  | .literal x => .lit (rational x) | .input i => .input i | .pi => .pi | .add => .add
  | .neg => .neg | .mul => .mul | .min => .min | .max => .max | .inv => .inv | .sqrt => .sqrt
  | .atan => .atan | .exp => .exp | .log => .log

theorem filled_code (s : Tag) (f : Nat → Int) :
    (s.fill f).code = s.code.instantiateAt (fun j => rational (f j)) := by cases s <;> rfl

theorem tag_code (op : Op) (k : Int) : (op.tag k).code=op.code k := by cases op <;> rfl

def expression (tape : Nat → Step) (i : Nat) : MathExpr :=
  let s := tape i
  s.tag.code.expr (if _h : s.left < i then expression tape s.left else .rational 0)
    (if _h : s.right < i then expression tape s.right else .rational 0)
termination_by i

theorem connected (pool : Nat → Node) (size : Nat) (f : Nat → Int) (tape : Nat → Step)
    (ids : Nat → Nat) {count : Nat} (ok : Checked (binding pool size f tape ids) 0 count)
    (j : Nat) (hj : j < count) :
    (expression tape j).real (fun i => val (f i)) = nodeValue pool (ids j) := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    have pass := ok j (Nat.zero_le _) hj
    obtain ⟨h₁,hr⟩ := Bool.and_eq_true_iff.mp pass
    obtain ⟨hc,hl⟩ := Bool.and_eq_true_iff.mp h₁
    obtain ⟨_,tag_eq⟩ := of_decide_eq_true hc
    have code_eq := congrArg Tag.code tag_eq
    rw [filled_code,tag_code] at code_eq
    let v : Nat → ℝ := fun i => val (f i)
    have use_wire (used : Bool) (localRef globalRef : Nat)
        (hw : (!used || wire ids localRef globalRef j (ids j))=true) (hu : used=true) :
        (if localRef < j then expression tape localRef else MathExpr.rational 0).real v =
          (if globalRef < ids j then nodeValue pool globalRef else 0) := by
      have pass : wire ids localRef globalRef j (ids j)=true := by simpa [hu] using hw
      obtain ⟨loc,glob,eqn⟩ := of_decide_eq_true pass
      rw [if_pos loc,if_pos glob,← eqn]
      exact ih localRef loc (loc.trans hj)
    rw [expression,expr_value,nodeValue,←code_eq]
    have lused : (tape j).tag.code.leftUsed=(tape j).tag.leftUsed := by cases (tape j).tag <;> rfl
    have rused : (tape j).tag.code.rightUsed=(tape j).tag.rightUsed := by cases (tape j).tag <;> rfl
    have transfer := (tape j).tag.code.instantiate_value (fun i => rational (f i))
      _ _ _ _ (fun u => use_wire _ _ _ hl (lused ▸ u)) (fun u => use_wire _ _ _ hr (rused ▸ u))
    simpa only [rational_cast,v,dite_eq_ite] using transfer

theorem accepted_root {pool : Nat → Node} {expT atanT : Nat → Entry} {size : Nat}
    (hs : ∀ i, i < size → (pool i).op.Lookups expT atanT) (hc : Checked (testAt pool expT atanT) 0 size)
    {f : Nat → Int} {tape : Nat → Step} {ids : Nat → Nat} {count : Nat}
    (hw : Checked (binding pool size f tape ids) 0 count) (j : Nat) (hj : j < count)
    (e : MathExpr) (eqn : expression tape j=e) (cap : (pool (ids j)).b.hi*1000 ≤ 315*scale) :
    e.real (fun i => val (f i)) ≤ 0.315 := by
  have passed := hw j (Nat.zero_le _) hj
  have hk := (of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp passed).1).1).1
  have bound := (table_holds pool expT atanT hs hc _ hk).2
  rw [←eqn,connected pool size f tape ids hw j hj]
  apply bound.trans
  unfold val
  rw [div_le_iff₀ (by norm_num [scale] : (0:ℝ) < scale)]
  have cast : ((pool (ids j)).b.hi:ℝ)*1000 ≤ 315*(scale:ℝ) := by exact_mod_cast cap
  linarith only [cast]

end ScaledGrid
end

-- ScaledEntries
noncomputable section
open GoldbachEnergy ExpLookup
namespace ScaledGrid

def Bounds.toRat (b : Bounds) : RatBounds := ⟨rational b.lo,rational b.hi⟩

theorem toRat_iff (b : Bounds) (x : ℝ) : b.toRat.Contains x ↔ b.Holds x := by
  simp [Bounds.toRat,RatBounds.Contains,Bounds.Holds]

def Entry.asLookup (e : Entry) : LookupEntry := ⟨rational e.x,0,e.b.toRat⟩

def expTest (bank : Nat → Sample) (index : Nat → Nat) (table : Nat → Entry) (i : Nat) :=
  let e := table i
  if e.x=0 then inside e.b scale scale else entryFits (bank (index i)) e.asLookup

theorem expTest_sound {bank : Nat → Sample} (valid : ∀ i,(bank i).check=true) (index : Nat → Nat)
    (table : Nat → Entry) (i : Nat) (p : expTest bank index table i=true) : ExpEntry (table i) := by
  by_cases hz : (table i).x=0
  · have pass : inside (table i).b scale scale=true := by simpa [expTest,hz] using p
    unfold ExpEntry
    rw [hz,val_zero,Real.exp_zero]
    exact interval_of_inside _ _ _ pass (by simp) (by simp)
  · have pass : entryFits (bank (index i)) (table i).asLookup=true := by simpa [expTest,hz] using p
    have h := matches_sound _ (valid _) _ pass
    apply (toRat_iff _ _).mp
    simpa [LookupEntry.Correct,Entry.asLookup,ExpEntry] using h

def atanTest (table : Nat → Entry) (i : Nat) :=
  let e := table i
  decide (0 ≤ e.x) && fits (atanPos (rational e.x)) e.b.toRat

theorem atanTest_sound (table : Nat → Entry) (i : Nat) (p : atanTest table i=true) : AtanEntry (table i) := by
  obtain ⟨pos,pass⟩ := Bool.and_eq_true_iff.mp p
  have hz : 0 ≤ (table i).x := of_decide_eq_true pos
  have hq : 0 ≤ rational (table i).x := div_nonneg (by exact_mod_cast hz) (by norm_num [scale])
  have h := fits_sound pass (atanPos_sound _ hq)
  apply (toRat_iff _ _).mp
  simpa [AtanEntry] using h

theorem checked_refs (op : Op) {ne na : Nat} {e a : Nat → Entry}
    (he : ∀ i, i < ne → ExpEntry (e i)) (ha : ∀ i, i < na → AtanEntry (a i))
    (ref : entryRefs ne na op=true) : op.Lookups e a := by
  cases op <;> try trivial
  case atan l h =>
    obtain ⟨p,q⟩ := of_decide_eq_true ref
    exact ⟨ha l p,ha h q⟩
  case exp l h =>
    obtain ⟨p,q⟩ := of_decide_eq_true ref
    exact ⟨he l p,he h q⟩
  case log l h =>
    obtain ⟨p,q⟩ := of_decide_eq_true ref
    exact ⟨he l p,he h q⟩

end ScaledGrid
end

-- DirectSound
noncomputable section
open GoldbachEnergy
namespace ScaledGrid

theorem direct_value (tape : Nat → Step) (v : Nat → Int) (w : Nat → Witness) (j : Nat) :
    (expression tape j).real (fun k => val (v k)) = nodeValue (directNode tape v w) j := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    have arg (k : Nat) :
        (if k < j then expression tape k else MathExpr.rational 0).real (fun k => val (v k)) =
        (if k < j then nodeValue (directNode tape v w) k else 0) := by
      split
      · rename_i hk; exact ih k hk
      · simp [MathExpr.real]
    rw [expression,expr_value,nodeValue]
    simp only [dite_eq_ite,directNode,arg]
    cases ht : (tape j).tag <;> simp [Tag.code,Tag.op,Tag.bounds,Op.code,OpCode.value,rational_cast]
    all_goals by_cases hl : (tape j).left < j <;> by_cases hr : (tape j).right < j <;> simp [hl,hr]

theorem direct_upper {tape : Nat → Step} {v : Nat → Int} {w : Nat → Witness} {n ne na : Nat}
    {e a : Nat → Entry} (he : ∀ i, i < ne → ExpEntry (e i)) (ha : ∀ i, i < na → AtanEntry (a i))
    (ok : Checked (directTest tape v w e a ne na) 0 n) (j : Nat) (hj : j < n)
    (expr : MathExpr) (shape : expression tape j=expr)
    (cap : (directNode tape v w j).b.hi*1000 ≤ 315*scale) :
    expr.real (fun i => val (v i)) ≤ 0.315 := by
  let pool := directNode tape v w
  have good (i : Nat) (hi : i<n) := Bool.and_eq_true_iff.mp (ok i (Nat.zero_le _) hi)
  have bound := (table_holds pool e a
    (fun i hi => checked_refs _ he ha (good i hi).2) (fun i _ hi => (good i hi).1) j hj).2
  rw [←shape,direct_value tape v w j]
  apply bound.trans
  unfold val
  rw [div_le_iff₀ (by norm_num [scale] : (0:ℝ)<scale)]
  have cast : ((directNode tape v w j).b.hi:ℝ)*1000 ≤ 315*(scale:ℝ) := by exact_mod_cast cap
  dsimp [pool] at *
  linarith only [cast]

end ScaledGrid
end

namespace FourPrime.Raw
set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
theorem ckBatch04x13 : RangeOK 107540905990 108581093382 :=
  checked dataBatch04x13 (by decide +kernel) (by decide) (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
theorem ckBatch04x14 : RangeOK 108581093382 109621280774 :=
  checked dataBatch04x14 (by decide +kernel) (by decide) (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
theorem ckBatch04x15 : RangeOK 109621280774 110661468166 :=
  checked dataBatch04x15 (by decide +kernel) (by decide) (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
theorem ckBatch04x16 : RangeOK 110661468166 111701655558 :=
  checked dataBatch04x16 (by decide +kernel) (by decide) (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
theorem ckBatch04x17 : RangeOK 111701655558 112741842950 :=
  checked dataBatch04x17 (by decide +kernel) (by decide) (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
theorem ckBatch04x18 : RangeOK 112741842950 113684512774 :=
  checked dataBatch04x18 (by decide +kernel) (by decide) (by decide +kernel)
end FourPrime.Raw
