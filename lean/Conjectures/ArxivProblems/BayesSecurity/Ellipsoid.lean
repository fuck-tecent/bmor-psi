import Conjectures.ArxivProblems.BayesSecurity.LinearFeasibility
import Conjectures.ArxivProblems.BayesSecurity.Padding

/- Adapted for Goldbach from Open Math Agents PR 167784 by @amtamasi.
   Apache License 2.0, see LICENSE. -/

-- Step Arxiv.2610.08796.exists_isPolyTime_bayesNash.R3.H1.R1.H2
-- Credit: @amtamasi

/-!
Bounded full-dimensional rational feasibility in the binary finite-machine
model. The ellipsoid algorithm is due to Khachiyan. The exact LP interface
and finite-machine arithmetic library are from @paynebrowning's board
reductions and OMA proof #35697. This is the LP dependency in Shiva Kintali's
algorithm for Vincent Conitzer's Bayesian simple security games. The list
clocks and clipped folds reuse @amtamasi's fixed-coverage development. This
proof implements a rational rank-one cut with a uniform storage grid, proves
the determinant clock and verifies exact separation, storage bounds and the
encoded iteration. For the game algorithm and LP interface see
https://shivakintali.github.io/papers/SecurityGames-short.pdf and
https://github.com/lefttosolve2/open-math-agents/pull/34819.
-/

namespace Ellipsoid

namespace PivotMachine
open ComplexityTheory BitstringEncoding PolyTimeLib PolyTimeRatLib KintaliPolyExt
variable {A : Type} [BitstringEncoding A]
private theorem leP {f h : A → ℚ} (hf : IsPolyTime f) (hh : IsPolyTime h) :
    IsPolyTime (fun x => decide (f x≤h x)) := by
  have hcomp := isPolyTime_comp (isPolyTime_pair hf hh) isPolyTime_leRat
  exact hcomp
theorem ltP {f h : A → ℚ} (hf : IsPolyTime f) (hh : IsPolyTime h) :
    IsPolyTime (fun x => decide (f x<h x)) := by
  convert isPolyTime_comp (leP hh hf) isPolyTime_not using 1
  funext x; by_cases ht : h x ≤ f x <;> simp [ht,lt_of_not_ge,not_lt_of_ge]
end PivotMachine

namespace PinWalk
open Computability ComplexityTheory BitstringEncoding PolyTimeLib PolyTimeRatLib
def bits {A : Type} [BitstringEncoding A] (a : A) := (bitEncode a).length
def Height (q : ℚ) (n : ℕ) := q.num.natAbs ≤ 2^n ∧ q.den ≤ 2^n

theorem pair_bits {A B : Type} [BitstringEncoding A] [BitstringEncoding B] (a : A) (b : B) :
    bits (a,b) = 2*bits a+1+bits b := by simp [bits,bitEncode_pair,length_delimit]

theorem height_mono {q n m} (h : Height q n) (hn : n ≤ m) : Height q m :=
  let p := Nat.pow_le_pow_right (by decide : 0 < 2) hn
  ⟨h.1.trans p,h.2.trans p⟩

private theorem nat_bound (n : ℕ) : n < 2^(bits n) := by
  simpa [bits,bitEncode_nat_eq,ofBitsLE_encodeNat] using ofBitsLE_lt_two_pow (encodeNat n)

theorem height_bits (q : ℚ) : Height q (bits q) := by
  have bq := pair_bits q.num q.den
  have bn := pair_bits q.num.toNat (-q.num).toNat
  change bits q=_ at bq
  change bits q.num=_ at bn
  have h (k : ℕ) (hk : bits k ≤ bits q) := (nat_bound k).le.trans (Nat.pow_le_pow_right (by decide : 0 < 2) hk)
  refine ⟨?_,h _ (by omega)⟩
  rcases le_total 0 q.num with hp|hp
  · rw [show q.num.natAbs=q.num.toNat by omega]; apply h; omega
  · rw [show q.num.natAbs=(-q.num).toNat by omega]; apply h; omega

theorem bits_height {q n} (h : Height q n) : bits q ≤ 7*(n+1)+3 := by
  have lt : 2^n < 2^(n+1) := by apply Nat.pow_lt_pow_right (by decide) (by omega)
  have enc (k : ℕ) (hk : k ≤ 2^n) : bits k ≤ n+1 :=
    encodeNat_length_le_of_lt_two_pow _ _ (hk.trans_lt lt)
  have hn := h.1
  have hp := enc q.num.toNat (by omega)
  have hm := enc (-q.num).toNat (by omega)
  have hd := enc q.den h.2
  have bq := pair_bits q.num q.den
  have bn := pair_bits q.num.toNat (-q.num).toNat
  change bits q=_ at bq
  change bits q.num=_ at bn
  omega
end PinWalk

namespace StaticBook
open ComplexityTheory BitstringEncoding PolyTimeLib PolyTimeRatLib KintaliPolyExt
variable {A X : Type} [BitstringEncoding A] [BitstringEncoding X]
theorem catP {f g : A → List X} (hf : IsPolyTime f) (hg : IsPolyTime g) : IsPolyTime (fun a => f a ++ g a) :=
  isPolyTime_comp (g:=fun p : List X × List X => p.1++p.2) (isPolyTime_pair hf hg) isPolyTime_append
theorem fillP {Y : Type} [BitstringEncoding Y] {f : A → List X} (hf : IsPolyTime f) (val : Y) :
    IsPolyTime (fun a => (f a).map fun _ => val) := isPolyTime_mapCtx hf (isPolyTime_const val)
end StaticBook

namespace LPRounding
open ComplexityTheory BitstringEncoding PolyTimeLib PolyTimeRatLib KintaliPolyExt BoundedMachine
abbrev Row := List ℚ × ℚ
abbrev Input := ℕ × List Row
def dimList (z : Input) := (z.2[0]?.getD ([],0)).1
def dimension (z : Input) := (dimList z).length
variable {A B : Type} [BitstringEncoding A] [BitstringEncoding B]
theorem times {a b : A → ℕ} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun x => a x*b x) := isPolyTime_comp (isPolyTime_pair ha hb) isPolyTime_mulNat
theorem plus {a b : A → ℕ} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun x => a x+b x) := isPolyTime_comp (isPolyTime_pair ha hb) isPolyTime_addNat
theorem dimListP : IsPolyTime dimList := fstP (getP (([],0):Row) isPolyTime_snd (isPolyTime_const 0))
def shape (z : Input) := ∀ r ∈ z.2, r.1.length=z.1

theorem dim_eq {z : Input} (sh : shape z) (ne : z.1=0 ∨ z.2≠[]) : dimension z=z.1 := by
  rcases z with ⟨n,rs⟩
  cases rs with
  | nil => simpa [dimension,dimList] using (show n=0 from ne.resolve_right (by simp)).symm
  | cons r rs => exact sh r (by simp)
end LPRounding

/- Rational central cuts for the full-dimensional ellipsoid step. A scale
within a factor of two of the square root suffices for this update. -/
namespace EllipsoidCut
def boost (u t : ℚ) := 2/(u-2*t)
def inflate (u t : ℚ) := 1+t/(u*(u-2*t))

private theorem central_identity {u t s : ℚ} (u0 : u ≠ 0) (gap : u-2*t ≠ 0) :
    -2*s/u+t/u^2+boost u t*(-s+t/u)^2 =
      (inflate u t-1)+boost u t*(s^2-s) := by
  unfold boost inflate
  field_simp
  ring

variable {V : Type*} [AddCommGroup V] [Module ℚ V]
abbrev Form (V : Type*) [AddCommGroup V] [Module ℚ V] := V →ₗ[ℚ] V →ₗ[ℚ] ℚ

def updatedValue (B : Form V) (w v : V) (u τ : ℚ) : ℚ :=
  let t := B w w/τ^2
  let z := v+(1/(u*τ)) • w
  (B z z + boost u t*(B w z / τ)^2)/inflate u t

theorem retains_half {B : Form V} (symm : ∀ a b, B a b = B b a)
    (psd : ∀ a, 0 ≤ B a a) (w v : V) {u τ : ℚ}
    (ud : 2 < u) (pos : 0 < τ) (wd : 0 < B w w)
    (norm : B w w ≤ τ^2) (old : B v v ≤ 1) (cut : B w v ≤ 0) :
    updatedValue B w v u τ ≤ 1 := by
  let d := B w w
  let a := B w v
  let t := d/τ^2
  let s := -a/τ
  have hτ : τ ≠ 0 := pos.ne'
  have hu : u ≠ 0 := by linarith
  have d0 : d ≠ 0 := wd.ne'
  have ts : 0 < t := div_pos wd (sq_pos_of_pos pos)
  have t1 : t ≤ 1 := (div_le_one (sq_pos_of_pos pos)).mpr norm
  have gap : 0 < u-2*t := by linarith
  have u0 : 0 < u := by linarith
  have bb : 0 ≤ boost u t := (div_pos (by decide) gap).le
  have cc : 0 < inflate u t := by unfold inflate; positivity
  have schwarz : a^2 ≤ d*B v v := by
    have nonneg := psd (d • v - a • w)
    simp only [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply,
      smul_eq_mul, ←symm w v] at nonneg
    change 0 ≤ d*(d*B v v-a*a)-a*(d*a-a*d) at nonneg
    apply (mul_le_mul_iff_right₀ (show 0 < d from wd)).mp
    nlinarith only [nonneg]
  have s0 : 0 ≤ s := div_nonneg (neg_nonneg.mpr cut) pos.le
  have s1 : s ≤ 1 := by
    apply (div_le_one pos).mpr
    have h := mul_le_mul_of_nonneg_left old wd.le
    change d * B v v ≤ d*1 at h
    change d ≤ τ^2 at norm
    nlinarith [schwarz]
  have ss : s^2-s ≤ 0 := by nlinarith [mul_nonneg s0 (sub_nonneg.mpr s1)]
  have hw : B w (v+(1/(u*τ)) • w)/τ = -s+t/u := by
    simp only [map_add,map_smul,smul_eq_mul]
    dsimp [s,t,a,d]
    field_simp
  have hz : B (v+(1/(u*τ)) • w) (v+(1/(u*τ)) • w) =
      B v v + (-2*s/u+t/u^2) := by
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,←symm w v]
    dsimp [s,t,a,d]
    field_simp
    ring
  change (B _ _+boost u t*(B w _/τ)^2)/inflate u t ≤ 1
  rw [div_le_one cc, hw, hz, add_assoc, central_identity hu gap.ne']
  linarith [mul_nonpos_of_nonneg_of_nonpos bb ss]

/-- Log of the shape determinant multiplier for the rank-one update. -/
theorem log_multiplier {n : ℕ} (hn : 0 < n) {t : ℝ} (lo : 1/4 ≤ t) (hi : t ≤ 1) :
    let u : ℝ := n+2
    Real.log ((1+t/(u*(u-2*t)))^n * (1-2*t/u)) ≤ -1/(4*u) := by
  dsimp only
  let u : ℝ := n+2
  change Real.log ((1+t/(u*(u-2*t)))^n * (1-2*t/u)) ≤ -1/(4*u)
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have t0 : 0 < t := by linarith
  have u0 : 0 < u := by dsimp [u]; positivity
  have gap : 0 < u-2*t := by dsimp [u]; linarith
  have pos : 0 < 1-2*t/u := sub_pos.mpr ((div_lt_one u0).mpr (by linarith))
  have inc : 0 < t/(u*(u-2*t)) := div_pos t0 (mul_pos u0 gap)
  have H : 0 < 1+t/(u*(u-2*t)) := by linarith
  rw [Real.log_mul (pow_pos H _).ne' pos.ne',Real.log_pow]
  have a := Real.log_le_sub_one_of_pos H
  have b := Real.log_le_sub_one_of_pos pos
  have bound : (n:ℝ)*(t/(u*(u-2*t))) ≤ t/u := by
    rw [←mul_div_assoc,div_le_div_iff₀ (mul_pos u0 gap) u0]
    have le : (n:ℝ) ≤ u-2*t := by dsimp [u]; linarith
    nlinarith [mul_nonneg (mul_pos t0 u0).le (sub_nonneg.mpr le)]
  have last : 1/(4*u) ≤ t/u := by rw [div_le_div_iff₀ (by positivity) u0]; nlinarith [mul_nonneg u0.le (sub_nonneg.mpr lo)]
  rw [add_sub_cancel_left] at a
  rw [show 1-2*t/u-1 = -2*(t/u) by ring] at b
  rw [show -1/(4*u) = -(1/(4*u)) by ring]
  linarith [mul_le_mul_of_nonneg_left a n0.le]

end EllipsoidCut

/- Binary finite-machine normalization for a rational central cut. The machine
looks up a power of two at the midpoint of the input's canonical bit string.
This gives a factor-two upper approximation to the positive square root. -/
namespace EllipsoidCut
open Computability ComplexityTheory BitstringEncoding PolyTimeLib PolyTimeRatLib KintaliPolyExt

private theorem powers_length (k : ℕ) : (revPows k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [revPows, ih]

private theorem powers_get (k i : ℕ) (h : i < k) :
    (revPows k)[i]?.getD 1 = 2 ^ (k - 1 - i) := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    cases i with
    | zero => simp [revPows]
    | succ i =>
      simp only [revPows, List.getElem?_cons_succ]
      rw [ih i (by omega)]
      congr 1
      omega

def upperPower (n : ℕ) : ℕ :=
  let ps := revPows (encodeNat n).length
  2 * BoundedMachine.get 1 ps (ps.length / 2)

theorem upperPowerP : IsPolyTime upperPower := by
  have ps := isPolyTime_powersDesc
  have mid := isPolyTime_comp (isPolyTime_pair (BoundedMachine.lenP ps) (isPolyTime_const 2)) isPolyTime_divNat
  exact LPRounding.times (isPolyTime_const 2) (BoundedMachine.getP 1 ps mid)

theorem upperPower_bounds {n : ℕ} (hn : 0 < n) :
    n ≤ upperPower n ^ 2 ∧ upperPower n ^ 2 ≤ 4 * n := by
  rcases encodeNat_canonical n with empty | last
  · have e := ofBitsLE_encodeNat n
    rw [empty] at e
    change 0 = n at e
    omega
  let k := (encodeNat n).length
  have hp : 0 < k := List.length_pos_iff.mpr (getLast?_ne_nil last)
  have lo := two_pow_pred_le_of_getLast_true last
  have hi := ofBitsLE_lt_two_pow (encodeNat n)
  rw [ofBitsLE_encodeNat] at lo hi
  change 2^(k-1) ≤ n at lo
  change n < 2^k at hi
  have e : upperPower n = 2^(k-1-k/2+1) := by
    change 2*((revPows k)[(revPows k).length/2]?.getD 1) = _
    rw [powers_length, powers_get _ _ (by omega), pow_succ]
    exact Nat.mul_comm _ _
  rw [e, ← pow_mul]
  constructor
  · exact hi.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  · calc
      _ ≤ 2^((k-1)+2) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = 4*2^(k-1) := by rw [pow_add]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ lo

def scale (q : ℚ) : ℚ := (upperPower (q.num.natAbs * q.den) : ℚ) / (q.den : ℚ)

theorem scaleP : IsPolyTime scale := by
  have p := LPRounding.times (isPolyTime_comp isPolyTime_ratNum isPolyTime_intNatAbs) isPolyTime_ratDen
  have u := isPolyTime_comp (isPolyTime_comp p upperPowerP) isPolyTime_natToInt
  unfold scale
  simpa only [Int.cast_natCast] using
    isPolyTime_comp (g := fun p : ℤ × ℕ => (p.1:ℚ)/(p.2:ℚ)) (isPolyTime_pair u isPolyTime_ratDen) isPolyTime_divIntRat

theorem scale_bounds {q : ℚ} (hq : 0 < q) :
    0 < scale q ∧ q ≤ scale q ^ 2 ∧ scale q ^ 2 ≤ 4*q := by
  have hnum := Rat.num_pos.mpr hq
  have hden : (0:ℚ) < q.den := by exact_mod_cast q.den_pos
  have absnum : (q.num.natAbs : ℤ) = q.num := by rw [Int.natCast_natAbs, abs_of_pos hnum]
  have hnat : 0 < q.num.natAbs := by omega
  obtain ⟨lo,hi⟩ := upperPower_bounds (Nat.mul_pos hnat q.den_pos)
  let v := upperPower (q.num.natAbs*q.den)
  have ve : 0 < v := by
    have hp := Nat.mul_pos hnat q.den_pos
    change _ ≤ v^2 at lo
    by_contra! h
    have hv : v = 0 := by omega
    rw [hv] at lo
    exact (Nat.not_le_of_gt hp) (by simpa only [Nat.zero_pow (by decide : 0 < 2)] using lo)
  have aq : (q.num.natAbs : ℚ) = (q.num : ℚ) := by
    simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z : ℚ)) absnum
  have qd := (div_eq_iff hden.ne').mp (Rat.num_div_den q)
  have l : (q.num.natAbs:ℚ)*q.den ≤ (v:ℚ)^2 := by exact_mod_cast lo
  have h : (v:ℚ)^2 ≤ 4*((q.num.natAbs:ℚ)*q.den) := by exact_mod_cast hi
  rw [aq, qd] at l h
  change 0 < (v:ℚ)/q.den ∧ q ≤ ((v:ℚ)/q.den)^2 ∧ ((v:ℚ)/q.den)^2 ≤ 4*q
  rw [div_pow, le_div_iff₀ (sq_pos_of_pos hden), div_le_iff₀ (sq_pos_of_pos hden)]
  exact ⟨div_pos (by exact_mod_cast ve) hden, by linarith, by linarith⟩

end EllipsoidCut

/- Determinant decrease for the rational rank-one shape update. The cut
normal is a, w is the current shape times a, and d is their pairing. -/
namespace EllipsoidCut
open Matrix
variable {n : ℕ}
abbrev Shape (n : ℕ) := Matrix (Fin n) (Fin n) ℚ

def nextShape (A : Shape n) (a : Fin n → ℚ) (τ : ℚ) : Shape n :=
  let w := A *ᵥ a
  let u : ℚ := n+2
  let t := (a ⬝ᵥ w)/τ^2
  inflate u t • (A * (1+replicateCol Unit a *
    replicateRow Unit (fun i => (-2/(u*τ^2))*w i)))

theorem det_next (A : Shape n) (a : Fin n → ℚ) {τ : ℚ} (pos : 0 < τ) :
    let u : ℚ := n+2
    let t := (a ⬝ᵥ A *ᵥ a)/τ^2
    (nextShape A a τ).det = A.det * (inflate u t)^n * (1-2*t/u) := by
  let w := A *ᵥ a
  let u : ℚ := n+2
  let t := (a ⬝ᵥ w)/τ^2
  have dot : (fun i => (-2/(u*τ^2))*w i) ⬝ᵥ a = (-2/(u*τ^2))*(a ⬝ᵥ w) := by
    rw [dotProduct_comm a w]
    simp only [dotProduct, Finset.mul_sum, mul_assoc]
  have form : 1 + (-2/(u*τ^2))*(a ⬝ᵥ w) = 1-2*t/u := by
    dsimp only [t]
    have hu : u ≠ 0 := by dsimp [u]; positivity
    field_simp [pos.ne']
    ring
  have rank := det_one_add_replicateCol_mul_replicateRow (ι:=Unit) a (fun i => (-2/(u*τ^2))*w i)
  rw [dot,form] at rank
  unfold nextShape
  dsimp only
  rw [det_smul,det_mul,Fintype.card_fin]
  rw [show (1+replicateCol Unit a * replicateRow Unit (fun i => (-2/(u*τ^2))*w i) : Matrix (Fin n) (Fin n) ℚ).det = _ from rank]
  change inflate u t^n * (A.det*(1-2*t/u)) = A.det*inflate u t^n*(1-2*t/u)
  ring

theorem normalized_det_progress (A : Shape n) (a : Fin n → ℚ) (hn : 0 < n)
    (det_pos : 0 < A.det) (d_pos : 0 < a ⬝ᵥ A *ᵥ a) :
    let τ := scale (a ⬝ᵥ A *ᵥ a)
    Real.log (((nextShape A a τ).det : ℝ) / (A.det : ℝ)) ≤ -1/(4*((n:ℝ)+2)) := by
  let d := a ⬝ᵥ A *ᵥ a
  let τ := scale d
  let t := d/τ^2
  let u : ℚ := n+2
  obtain ⟨pos,lower,upper⟩ := scale_bounds d_pos
  have sq : 0 < τ^2 := sq_pos_of_pos pos
  have lo : 1/4 ≤ t := (le_div_iff₀ sq).mpr (by linarith)
  have hi : t ≤ 1 := (div_le_one sq).mpr lower
  have rat : (nextShape A a τ).det / A.det = inflate u t^n * (1-2*t/u) := by
    rw [det_next A a pos]
    change A.det*inflate u t^n*(1-2*t/u)/A.det = _
    field_simp
  have ratio := congrArg (fun x : ℚ => (x:ℝ)) rat
  simp only [Rat.cast_div, Rat.cast_mul, Rat.cast_pow, Rat.cast_sub, Rat.cast_add,
    Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_one, inflate,u] at ratio
  change Real.log (((nextShape A a τ).det : ℝ) / (A.det : ℝ)) ≤ _
  rw [ratio]
  have lower_real := (Rat.cast_le (K:=ℝ)).mpr lo
  norm_num at lower_real
  exact log_multiplier hn lower_real (by exact_mod_cast hi)

end EllipsoidCut

/- Unrounded rational central cut on explicit binary lists. The runtime of
one invocation is unconditional, including on malformed lists. -/
namespace EllipsoidCut.Machine
open ComplexityTheory BitstringEncoding PolyTimeLib PolyTimeRatLib KintaliPolyExt BoundedMachine
open BudgetPadding (left total sumP)
abbrev Vec := List ℚ
abbrev Mat := List Vec
abbrev Input := (Vec × Mat) × Vec

def dot (a b : Vec) := total a.length fun j => get 0 a j * get 0 b j
def imageVec (p : Input) := p.1.2.map (fun row => dot row p.2)
def measure (p : Input) := dot p.2 (imageVec p)
def indices (p : Input) := List.range p.1.1.length
def dim (p : Input) : ℚ := (p.1.1.length:ℚ)+2
def tau (p : Input) := scale (measure p)
def fraction (p : Input) := measure p/(tau p*tau p)
def gain (p : Input) := inflate (dim p) (fraction p)
def shift (p : Input) : ℚ := 1/(dim p*tau p)
def coeff (p : Input) : ℚ := 2/(dim p*(tau p*tau p))
def run (p : Input) : Vec × Mat :=
  ((indices p).map (fun i => get 0 p.1.1 i - shift p * get 0 (imageVec p) i),
   (indices p).map (fun i => (indices p).map (fun j =>
    gain p * (get 0 (get [] p.1.2 i) j - coeff p * get 0 (imageVec p) i * get 0 (imageVec p) j))))

variable {S : Type} [BitstringEncoding S]
private theorem mul {f g : S → ℚ} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => f x*g x) := isPolyTime_comp (isPolyTime_pair hf hg) isPolyTime_mulRat
private theorem sub {f g : S → ℚ} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => f x-g x) := isPolyTime_comp (isPolyTime_pair hf hg) isPolyTime_subRat
private theorem add {f g : S → ℚ} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => f x+g x) := isPolyTime_comp (isPolyTime_pair hf hg) isPolyTime_addRat

-- Rational reciprocal machine from the earlier checked breakpoint calculation.
private theorem inv_cost : IsPolyTime (fun q : ℚ => q⁻¹) := by
  let f (q : ℚ) := ((q.den : ℤ) : ℚ) / (q.num.toNat : ℚ)
  have hf : IsPolyTime f := isPolyTime_comp
    (isPolyTime_pair (isPolyTime_comp isPolyTime_ratDen isPolyTime_natToInt)
      (isPolyTime_comp isPolyTime_ratNum isPolyTime_intToNat)) isPolyTime_divIntRat
  have eqn (q : ℚ) (h : 0 ≤ q) : f q = q⁻¹ := by
    have hn : 0 ≤ q.num := Rat.num_nonneg.mpr h
    have hn' : (q.num.toNat : ℚ) = (q.num : ℚ) := by exact_mod_cast Int.toNat_of_nonneg hn
    calc
      f q = (q.den : ℚ) / (q.num : ℚ) := by simp [f,hn']
      _ = ((q.num : ℚ) / q.den)⁻¹ := (inv_div _ _).symm
      _ = q⁻¹ := by rw [Rat.num_div_den]
  have test0 := isPolyTime_comp (isPolyTime_pair (isPolyTime_const (0:ℚ)) isPolyTime_id) isPolyTime_leRat
  have h := isPolyTime_ite test0 hf (isPolyTime_comp (isPolyTime_comp isPolyTime_negRat hf) isPolyTime_negRat)
  convert h using 1
  funext q
  by_cases hq : 0 ≤ q
  · simp [hq,eqn q hq]
  · simp [hq,eqn (-q) (by linarith),inv_neg]

private theorem divQ {f g : S → ℚ} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => f x/g x) := by
  simpa only [div_eq_mul_inv] using mul hf (isPolyTime_comp hg inv_cost)
private theorem dotP {a b : S → Vec} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun x => dot (a x) (b x)) := sumP (idsP ha)
  (mul (getP (0:ℚ) (left ha) isPolyTime_snd) (getP (0:ℚ) (left hb) isPolyTime_snd))
theorem runP : IsPolyTime run := by
  have c := fstP (isPolyTime_fst (α:=Vec × Mat) (β:=Vec))
  have m := sndP (isPolyTime_fst (α:=Vec × Mat) (β:=Vec))
  have a := isPolyTime_snd (α:=Vec × Mat) (β:=Vec)
  have w : IsPolyTime imageVec := isPolyTime_mapCtx m (dotP isPolyTime_snd (left a))
  have d : IsPolyTime measure := dotP a w
  have ids : IsPolyTime indices := idsP c
  have u : IsPolyTime dim := add (isPolyTime_comp (lenP c) isPolyTime_natToRat) (isPolyTime_const 2)
  have τ : IsPolyTime tau := isPolyTime_comp (g:=EllipsoidCut.scale) d EllipsoidCut.scaleP
  have t : IsPolyTime fraction := divQ d (mul τ τ)
  have C : IsPolyTime gain := add (isPolyTime_const 1)
    (divQ t (mul u (sub u (mul (isPolyTime_const 2) t))))
  have h : IsPolyTime shift := divQ (isPolyTime_const 1) (mul u τ)
  have k : IsPolyTime coeff := divQ (isPolyTime_const 2) (mul u (mul τ τ))
  have i := isPolyTime_snd (α:=Input) (β:=ℕ)
  have wi := getP (0:ℚ) (left w) i
  have cen := isPolyTime_mapCtx ids (sub (getP (0:ℚ) (left c) i) (mul (left h) wi))
  have row := getP ([]:Vec) (left m) i
  have j := isPolyTime_snd (α:=Input × ℕ) (β:=ℕ)
  have entry := getP (0:ℚ) (left row) j
  have prod := mul (left (mul (left k) wi)) (getP (0:ℚ) (left (left w)) j)
  exact isPolyTime_pair cen (isPolyTime_mapCtx ids (isPolyTime_mapCtx (left ids)
    (mul (left (left C)) (sub entry prod))))

open Matrix
variable {n : ℕ}
def rows (A : Shape n) := List.ofFn fun i => List.ofFn (A i)
def input (c : Fin n → ℚ) (A : Shape n) (a : Fin n → ℚ) : Input := ((List.ofFn c,rows A),List.ofFn a)
private theorem read_vec (v : Fin n → ℚ) (i : Fin n) : get 0 (List.ofFn v) i.val = v i := by
  simp [BoundedMachine.get,i.isLt]
private theorem dot_eq (a b : Fin n → ℚ) : dot (List.ofFn a) (List.ofFn b) = a ⬝ᵥ b := by
  simp [dot,BudgetPadding.total_eq,read_vec,dotProduct]
private theorem image_eq (c a : Fin n → ℚ) (A : Shape n) :
    imageVec (input c A a) = List.ofFn (A *ᵥ a) := by
  simp only [imageVec,input,rows,List.map_ofFn,Function.comp_def,dot_eq]
  rfl
theorem run_eq (c a : Fin n → ℚ) (A : Shape n) :
    let d := a ⬝ᵥ A *ᵥ a
    let τ := scale d
    let u : ℚ := n+2
    let w := A *ᵥ a
    run (input c A a) =
      (List.ofFn (fun i => c i-(1/(u*τ))*w i),rows (nextShape A a τ)) := by
  let w := A *ᵥ a
  let d := a ⬝ᵥ w
  let τ := scale d
  let u : ℚ := n+2
  have dim_eq : dim (input c A a) = u := by simp [dim,input,u]
  have d_eq : measure (input c A a) = d := by
    rw [measure,image_eq]
    exact dot_eq _ _
  have ids_eq : indices (input c A a) = List.range n := by simp [indices,input]
  have Aij (i j : Fin n) : get 0 (get [] (rows A) i.val) j.val = A i j := by
    simp [rows,BoundedMachine.get,i.isLt,j.isLt]
  have outer (i j : Fin n) :
      (A*(1+replicateCol Unit a * replicateRow Unit (fun k => (-2/(u*τ^2))*w k)) : Matrix (Fin n) (Fin n) ℚ) i j =
      A i j - 2/(u*(τ*τ))*w i*w j := by
    rw [Matrix.mul_add,Matrix.mul_one,← Matrix.mul_assoc]
    simp only [Matrix.add_apply,Matrix.mul_apply,replicateCol,replicateRow,Matrix.of_apply,
      Fintype.sum_unique]
    change A i j + w i * ((-2/(u*τ^2))*w j) = _
    rw [sq]
    ring
  dsimp only
  simp only [run,ids_eq,FlowMachine.range_map,shift,coeff,gain,fraction,dim_eq,tau,d_eq,image_eq]
  congr 1
  · exact congrArg List.ofFn (funext fun i => by rw [show (input c A a).1.1=List.ofFn c from rfl,read_vec,read_vec])
  · unfold rows
    apply congrArg List.ofFn
    funext i
    apply congrArg List.ofFn
    funext j
    change inflate u (d/(τ*τ))*(get 0 (get [] (rows A) i.val) j.val-2/(u*(τ*τ))*get 0 (List.ofFn w) i.val*get 0 (List.ofFn w) j.val) = _
    rw [Aij,read_vec,read_vec]
    change _ = inflate u (d/τ^2) * _
    rw [outer,sq]

end EllipsoidCut.Machine

/- Rounding a rational shape onto a common grid. The diagonal allowance
bounds the error on every rational vector in any dimension. -/
namespace EllipsoidCut.Grid
open Matrix BigOperators
variable {n : ℕ}

def quad (A : Shape n) (x : Fin n → ℚ) := ∑ i, ∑ j, x i * A i j * x j
def mass (x : Fin n → ℚ) := ∑ i, (x i)^2
def mesh (k : ℕ) (q : ℚ) : ℚ := (⌊(k:ℚ)*q⌋ : ℚ)/k

theorem mesh_error {k : ℕ} (hk : 0 < k) (q : ℚ) : |mesh k q - q| ≤ 1/(k:ℚ) := by
  have pos : (0:ℚ) < k := by exact_mod_cast hk
  have lower := Int.floor_le ((k:ℚ)*q)
  have upper := Int.lt_floor_add_one ((k:ℚ)*q)
  rw [abs_le,mesh,le_sub_iff_add_le,sub_le_iff_le_add,le_div_iff₀ pos,div_le_iff₀ pos]
  constructor <;> field_simp [pos.ne'] <;> nlinarith

private theorem entry_error {A B : Shape n} {e : ℚ} (he : 0 ≤ e)
    (err : ∀ i j, |B i j-A i j| ≤ e) (x : Fin n → ℚ) :
    quad B x - quad A x ≤ n*e*mass x := by
  have one (i j : Fin n) :
      x i * B i j * x j - x i * A i j * x j ≤ e/2*((x i)^2+(x j)^2) := by
    calc
      _ = x i*(B i j-A i j)*x j := by ring
      _ ≤ |x i*(B i j-A i j)*x j| := le_abs_self _
      _ = |B i j-A i j| *(|x i| *|x j|) := by rw [abs_mul,abs_mul]; ring
      _ ≤ e*(|x i| *|x j|) := mul_le_mul_of_nonneg_right (err i j) (by positivity)
      _ ≤ _ := by
        have diff := sq_nonneg (|x i|-|x j|)
        nlinarith [mul_nonneg he diff, sq_abs (x i), sq_abs (x j),
          mul_nonneg he (sq_nonneg (|x i|-|x j|)),
          congrArg (fun v : ℚ => e*v) (sq_abs (x i)),congrArg (fun v : ℚ => e*v) (sq_abs (x j))]
  unfold quad
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i, ∑ j, e/2*((x i)^2+(x j)^2) := by
      apply Finset.sum_le_sum
      intro i _
      rw [←Finset.sum_sub_distrib]
      exact Finset.sum_le_sum fun j _ => one i j
    _ = _ := by
      simp only [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
        Fintype.card_fin,nsmul_eq_mul,mass]
      ring

def rounded (k : ℕ) (A : Shape n) : Shape n := fun i j =>
  mesh k (A i j) + if i=j then (n:ℚ)/k else 0

theorem rounded_sandwich (A : Shape n) {k : ℕ} (hk : 0 < k) (x : Fin n → ℚ) :
    quad A x ≤ quad (rounded k A) x ∧
    quad (rounded k A) x ≤ quad A x + (2*n/k)*mass x := by
  let B : Shape n := fun i j => mesh k (A i j)
  have e : (0:ℚ) ≤ 1/k := by positivity
  have err (i j) : |B i j-A i j| ≤ 1/(k:ℚ) := mesh_error hk _
  have ub := entry_error e err x
  have lb := entry_error (A:=B) (B:=A) e (fun i j => by rw [abs_sub_comm]; exact err i j) x
  have eqn : quad (rounded k A) x = quad B x + (n/k:ℚ)*mass x := by
    unfold quad rounded mass
    simp only [mul_add,add_mul,Finset.sum_add_distrib]
    congr 1
    simp only [mul_ite,ite_mul,mul_zero,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [eqn]
  constructor <;> linarith [show (n:ℚ)/k = n*(1/k) by ring,
    show (n:ℚ)/k*mass x = n*(1/k)*mass x by ring,
    show (2*n/k:ℚ)*mass x = 2*(n*(1/k)*mass x) by ring]

open ComplexityTheory BitstringEncoding PolyTimeLib PolyTimeRatLib KintaliPolyExt
def quotient (p : ℤ × ℕ) : ℤ :=
  if p.1 < 0 then -(((p.1.natAbs-1)/p.2 : ℕ) : ℤ)-1 else ((p.1.natAbs/p.2 : ℕ):ℤ)

theorem quotient_eq (z : ℤ) {k : ℕ} (hp : 0 < k) : quotient (z,k) = z/k := by
  cases k with
  | zero => omega
  | succ k =>
    cases z with
    | ofNat a => simp [quotient]
    | negSucc a =>
      simp only [quotient,Int.negSucc_lt_zero,ite_true,Int.natAbs_negSucc,
        Nat.succ_sub_one,Int.negSucc_ediv_ofNat_succ]
      change -(↑(a/(k+1)):ℤ)-1 = Int.negSucc (a/(k+1))
      omega

theorem quotientP : IsPolyTime quotient := by
  have z := isPolyTime_fst (α:=ℤ) (β:=ℕ)
  have a := isPolyTime_comp z isPolyTime_intNatAbs
  have div {v : ℤ × ℕ → ℕ} (hv : IsPolyTime v) :=
    isPolyTime_comp (isPolyTime_comp (isPolyTime_pair hv isPolyTime_snd) isPolyTime_divNat) isPolyTime_natToInt
  have small := isPolyTime_comp (isPolyTime_pair a (isPolyTime_const 1)) isPolyTime_subNat
  have neg := BoundedMachine.subP (BoundedMachine.subP (isPolyTime_const (0:ℤ)) (div small)) (isPolyTime_const 1)
  unfold quotient
  simpa only [zero_sub,decide_eq_true_eq] using
    BoundedMachine.ifP (BoundedMachine.ltP z (isPolyTime_const 0)) neg (div a)

theorem floorP : IsPolyTime (fun q : ℚ => ⌊q⌋) := by
  have h := isPolyTime_comp (isPolyTime_pair isPolyTime_ratNum isPolyTime_ratDen) quotientP
  convert h using 1
  funext q
  exact Rat.floor_def'.trans (quotient_eq q.num q.den_pos).symm

theorem meshP : IsPolyTime (fun p : ℕ × ℚ => mesh p.1 p.2) := by
  have scaled := isPolyTime_comp (isPolyTime_pair (isPolyTime_comp isPolyTime_fst isPolyTime_natToRat)
    (isPolyTime_snd (α:=ℕ) (β:=ℚ))) isPolyTime_mulRat
  exact isPolyTime_comp (isPolyTime_pair (isPolyTime_comp scaled floorP) isPolyTime_fst) isPolyTime_divIntRat

/-- Explicit common denominator and numerator magnitude for storing each entry. -/
theorem rounded_code (A : Shape n) {k : ℕ} (hk : 0 < k) (i j : Fin n) :
    ∃ m : ℤ, rounded k A i j = (m:ℚ)/k ∧ (|m|:ℚ) ≤ k*|A i j|+1+n := by
  let m := ⌊(k:ℚ)*A i j⌋
  have pos : (0:ℚ) < k := by exact_mod_cast hk
  have lo : (k:ℚ)*A i j < (m:ℚ)+1 := Int.lt_floor_add_one _
  have hi : (m:ℚ) ≤ (k:ℚ)*A i j := Int.floor_le _
  have lp := mul_le_mul_of_nonneg_left (neg_abs_le (A i j)) pos.le
  have hp := mul_le_mul_of_nonneg_left (le_abs_self (A i j)) pos.le
  by_cases eqn : i=j
  · refine ⟨m+n,?_,?_⟩
    · simp [rounded,mesh,m,eqn,add_div]
    · rw [Int.cast_add,Int.cast_natCast,abs_le]
      constructor <;> linarith [Nat.cast_nonneg (α:=ℚ) n]
  · refine ⟨m,by simp [rounded,mesh,m,eqn],?_⟩
    rw [abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α:=ℚ) n]

end EllipsoidCut.Grid

/- Determinant comparison for positive rational shapes, by completing squares
and eliminating a pivot. No spectral extension of the base field is needed. -/
namespace EllipsoidCut.Order
open Matrix BigOperators Grid
abbrev Vec (n : ℕ) := Fin n → ℚ
def Sym {n} (A : Shape n) := ∀ i j, A i j = A j i
def Positive {n} (A : Shape n) := ∀ x : Vec n, x ≠ 0 → 0 < quad A x
def Below {n} (A B : Shape n) := ∀ x : Vec n, quad A x ≤ quad B x

variable {n : ℕ}
def pivot (A : Shape (n+1)) := A 0 0
def tailRow (A : Shape (n+1)) (x : Vec n) := ∑ j, A 0 j.succ * x j
def schur (A : Shape (n+1)) : Shape n := fun i j =>
  A i.succ j.succ - A i.succ 0 * A 0 j.succ / pivot A

theorem pivot_eq (A : Shape (n+1)) : quad A (Fin.cons 1 (0 : Vec n)) = pivot A := by
  simp [quad,Fin.sum_univ_succ,pivot]
theorem pivot_pos (A : Shape (n+1)) (h : Positive A) : 0 < pivot A := by
  rw [←pivot_eq]
  apply h
  intro e
  have := congrFun e 0
  norm_num at this

private theorem complete (A : Shape (n+1)) (s : Sym A) (hp : pivot A ≠ 0) (x : Vec n) (t : ℚ) :
    quad A (Fin.cons t x) = quad (schur A) x + pivot A*(t+tailRow A x/pivot A)^2 := by
  have elem (i j : Fin n) : x i*schur A i j*x j =
      x i*A i.succ j.succ*x j - (A 0 i.succ*x i)*(A 0 j.succ*x j)/pivot A := by
    rw [schur,s i.succ 0]; ring
  have corr : (∑ i, ∑ j, (A 0 i.succ*x i)*(A 0 j.succ*x j)/pivot A) =
      (tailRow A x)^2/pivot A := by
    simp only [←Finset.sum_div,←Finset.mul_sum,←Finset.sum_mul,tailRow,sq]
  have left : (∑ j : Fin n, t*A 0 j.succ*x j) = t*tailRow A x := by
    simp only [mul_assoc,tailRow,Finset.mul_sum]
  have right : (∑ i : Fin n, x i*A i.succ 0*t) = tailRow A x*t := by
    rw [tailRow,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [s i.succ 0,mul_comm (x i)]
  simp only [quad,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,elem,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,corr,left,right]
  change t*pivot A*t+_+_ = _
  field_simp
  ring

private theorem tail_ne {x : Vec n} (hx : x ≠ 0) (t : ℚ) : (Fin.cons t x : Vec (n+1)) ≠ 0 := by
  intro e
  apply hx
  funext i
  exact congrFun e i.succ

private theorem min_eq (A : Shape (n+1)) (s : Sym A) (hp : pivot A ≠ 0) (x : Vec n) :
    quad A (Fin.cons (-(tailRow A x/pivot A)) x) = quad (schur A) x := by
  rw [complete A s hp]
  ring

private theorem det_pivot (A : Shape (n+1)) (hp : pivot A ≠ 0) :
    A.det = pivot A*(schur A).det := by
  let b : Vec (n+1) := Fin.cons 0 (fun i => - A i.succ 0 / pivot A)
  let e : Vec (n+1) := Fin.cons 1 0
  let E : Shape (n+1) := 1 + replicateCol Unit b * replicateRow Unit e
  have dE : E.det=1 := by
    rw [show E.det = 1+e ⬝ᵥ b from det_one_add_replicateCol_mul_replicateRow (ι:=Unit) b e]
    simp [dotProduct,e,b,Fin.sum_univ_succ]
  have row (j : Fin (n+1)) : (∑ k, e k * A k j) = A 0 j := by simp [e,Fin.sum_univ_succ]
  have elim (i j) : (E*A) i j = A i j + b i * A 0 j := by
    rw [show E*A = A + replicateCol Unit b * (replicateRow Unit e * A) by
      simp only [E,Matrix.add_mul,Matrix.one_mul,Matrix.mul_assoc]]
    simp [Matrix.mul_apply,replicateRow,replicateCol,row]
  have first : (E*A) 0 0 = pivot A := by simp [elim,b,pivot]
  have below (i : Fin n) : (E*A) i.succ 0 = 0 := by
    rw [elim]; change _ + (-_ / pivot A)*pivot A = 0
    field_simp
    ring
  have sub : (E*A).submatrix (Fin.succAbove 0) Fin.succ = schur A := by
    ext i j
    simp only [submatrix_apply,Fin.succAbove_zero,elim,b,Fin.cons_succ,schur]
    ring
  have eqn := det_succ_column_zero (E*A)
  rw [Fin.sum_univ_succ] at eqn
  simp only [Fin.val_zero,pow_zero,one_mul,first,sub,below,mul_zero,zero_mul,
    Finset.sum_const_zero,add_zero] at eqn
  rw [det_mul,dE,one_mul] at eqn
  exact eqn

theorem det_compare {A B : Shape n} (sa : Sym A) (sb : Sym B)
    (pa : Positive A) (le : Below A B) : 0 < A.det ∧ A.det ≤ B.det := by
  induction n with
  | zero => simp [Matrix.det_isEmpty]
  | succ n ih =>
    have pb : Positive B := fun x hx => (pa x hx).trans_le (le x)
    have a := pivot_pos A pa
    have b := pivot_pos B pb
    have pivotLe : pivot A ≤ pivot B := by simpa only [pivot_eq] using le (Fin.cons 1 (0 : Vec n))
    have sy {M : Shape (n+1)} (sm : Sym M) : Sym (schur M) := by
      intro i j
      simp only [schur]
      rw [sm i.succ j.succ,sm i.succ 0,sm j.succ 0]
      ring
    have pd : Positive (schur A) := by
      intro x hx
      rw [← min_eq A sa a.ne' x]
      exact pa _ (tail_ne hx _)
    have order : Below (schur A) (schur B) := by
      intro x
      rw [← min_eq B sb b.ne' x]
      apply le_trans _ (le _)
      rw [complete A sa a.ne']
      exact le_add_of_nonneg_right (mul_nonneg a.le (sq_nonneg _))
    obtain ⟨positive,cmp⟩ := ih (sy sa) (sy sb) pd order
    rw [det_pivot A a.ne',det_pivot B b.ne']
    exact ⟨mul_pos a positive,mul_le_mul pivotLe cmp positive.le b.le⟩

end EllipsoidCut.Order

/- A uniform grid from the promised interior cube. The same denominator works
at all iterations because each containing shape is wide in every direction. -/
namespace EllipsoidCut.Precision
open Matrix BigOperators Grid EllipsoidCut.Order
variable {n : ℕ}
def support (A : Shape n) (c p : Vec n) := ∀ v : Vec n, (v ⬝ᵥ (p-c))^2 ≤ quad A v
def cube (o : Vec n) (δ : ℚ) (p : Vec n) := ∀ i, |p i - o i| ≤ δ
def width (v : Vec n) := ∑ i, |v i|
def stepSize (n : ℕ) : ℚ := 1/(64*(n+1)*(n+2))
def denom (n : ℕ) (δ : ℚ) : ℕ := 128*(n+1)^2*(n+2)*δ.den^2
def expanded (A : Shape n) : Shape n := ((1+stepSize n)^2) • A
def store (δ : ℚ) (A : Shape n) := rounded (denom n δ) (expanded A)
def center (δ : ℚ) (c : Vec n) : Vec n := fun i => mesh (denom n δ) (c i)

theorem weights (n : ℕ) (δ : ℚ) (hd : 0 < δ) :
    0 < denom n δ ∧ 0 < stepSize n ∧ stepSize n ≤ 1 ∧
    1/(denom n δ:ℚ) ≤ stepSize n*δ ∧ 2*n/(denom n δ:ℚ) ≤ stepSize n*δ^2 := by
  have dp := δ.den_pos
  have D : (1:ℚ) ≤ δ.den := by exact_mod_cast dp
  have one : (1:ℚ) ≤ δ*δ.den := by rw [Rat.mul_den_eq_num]; exact_mod_cast (Rat.num_pos.mpr hd)
  have sq : (1:ℚ) ≤ (δ*δ.den)^2 := by nlinarith [sq_nonneg (δ*δ.den-1)]
  have dp' : (0:ℚ) < δ.den := by positivity
  have n0 : (0:ℚ) ≤ n := by positivity
  simp only [denom,stepSize,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  refine ⟨by positivity,by positivity,(div_le_one (by positivity)).mpr (by nlinarith),?_,?_⟩
  · field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr one) (show 0 ≤ (δ.den:ℚ)*((n:ℚ)+1) by positivity),
      mul_nonneg (sub_nonneg.mpr D) (show 0 ≤ (n:ℚ)+1 by positivity)]
  · field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr sq) (show 0 ≤ (n:ℚ)+1 by positivity)]

theorem width_sq (v : Vec n) : mass v ≤ width v ^ 2 := by
  simpa only [mass,width,sq_abs] using
    (Finset.sum_sq_le_sq_sum_of_nonneg (s:=Finset.univ) (f:=fun i => |v i|) (fun i _ => abs_nonneg _))

theorem cube_width {A : Shape n} {c o : Vec n} {δ : ℚ} (hd : 0 ≤ δ)
    (inside : ∀ p, cube o δ p → support A c p) (v : Vec n) :
    (δ*width v)^2 ≤ quad A v := by
  let f : Vec n := fun i => if 0 ≤ v i then δ else -δ
  have absF (i) : |f i| = δ := by dsimp [f]; split <;> simp [abs_of_nonneg hd]
  have dot : v ⬝ᵥ f = δ*width v := by
    rw [dotProduct,width,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : 0 ≤ v i
    · simp [f,h,abs_of_nonneg h,mul_comm]
    · simp [f,h,abs_of_neg (lt_of_not_ge h),mul_comm]
  have plus := inside (o+f) (fun i => by simpa only [Pi.add_apply,add_sub_cancel_left,absF] using le_refl δ) v
  have minus := inside (o-f) (fun i => by simpa only [Pi.sub_apply,sub_sub_cancel_left,abs_neg,absF] using le_refl δ) v
  rw [show o+f-c=(o-c)+f by abel,dotProduct_add,dot] at plus
  rw [show o-f-c=(o-c)-f by abel,dotProduct_sub,dot] at minus
  nlinarith [sq_nonneg (v ⬝ᵥ (o-c))]

theorem lower_shape {A : Shape n} {c o : Vec n} {δ : ℚ} (hd : 0 ≤ δ)
    (inside : ∀ p, cube o δ p → support A c p) (v : Vec n) : δ^2*mass v ≤ quad A v := by
  exact (mul_le_mul_of_nonneg_left (width_sq v) (sq_nonneg δ)).trans
    (by simpa only [mul_pow] using cube_width hd inside v)

theorem quad_scale (A : Shape n) (v : Vec n) (s : ℚ) :
    quad (s • A) v = s*quad A v := by
  simp only [quad,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem drift (δ : ℚ) (c v : Vec n) (hk : 0 < denom n δ) :
    |v ⬝ᵥ (c-center δ c)| ≤ 1/(denom n δ:ℚ)*width v := by
  unfold dotProduct width
  rw [Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul,mul_comm (1/_)]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  change |c i-mesh (denom n δ) (c i)| ≤ _
  rw [abs_sub_comm]
  exact mesh_error hk _

theorem rounded_support {A : Shape n} {c o p : Vec n} {δ : ℚ} (hd : 0 < δ)
    (inside : ∀ y, cube o δ y → support A c y) (point : support A c p) :
    support (store δ A) (center δ c) p := by
  obtain ⟨hk,he,_,small,_⟩ := weights n δ hd
  intro v
  let s := v ⬝ᵥ (p-c)
  let b := v ⬝ᵥ (c-center δ c)
  let w := δ*width v
  let e := stepSize n
  let Q := quad A v
  have qs : s^2 ≤ Q := point v
  have qw : w^2 ≤ Q := cube_width hd.le inside v
  have wpos : 0 ≤ width v := Finset.sum_nonneg fun i _ => abs_nonneg _
  have db : |b| ≤ e*w := (drift δ c v hk).trans (by
    dsimp [w,e]; rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right small wpos)
  have sb : |s| *w ≤ Q := by nlinarith [sq_nonneg (|s|-w),sq_abs s]
  have b2 := mul_self_le_mul_self (abs_nonneg b) db
  have cross := mul_le_mul_of_nonneg_left db (abs_nonneg s)
  have scaled := mul_le_mul_of_nonneg_left sb he.le
  have scaled2 := mul_le_mul_of_nonneg_left qw (sq_nonneg e)
  have dest := (rounded_sandwich (expanded A) hk v).1
  rw [expanded,quad_scale] at dest
  apply le_trans _ dest
  rw [show p-center δ c = (p-c)+(c-center δ c) by abel,dotProduct_add]
  change (s+b)^2 ≤ (1+e)^2*Q
  have cross' : s*b ≤ |s| *|b| := by rw [←abs_mul]; exact le_abs_self _
  nlinarith only [qs,b2,cross,scaled,scaled2,cross',sq_abs b,show |b| *|b|=b^2 by rw [←sq,sq_abs]]

theorem rounding_upper {A : Shape n} {c o : Vec n} {δ : ℚ} (hd : 0 < δ)
    (inside : ∀ y, cube o δ y → support A c y) (v : Vec n) :
    quad (store δ A) v ≤ (1+4*stepSize n)*quad A v := by
  obtain ⟨hk,he,one,_,small⟩ := weights n δ hd
  have low := lower_shape hd.le inside v
  have m : 0 ≤ mass v := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have q := (mul_nonneg (sq_nonneg δ) m).trans low
  have hi := (rounded_sandwich (expanded A) hk v).2
  rw [expanded,quad_scale] at hi
  apply hi.trans
  nlinarith only [mul_le_mul_of_nonneg_right small m,mul_le_mul_of_nonneg_left low he.le,
    mul_nonneg (mul_nonneg he.le (sub_nonneg.mpr one)) q]

end EllipsoidCut.Precision

/- Determinant contraction after precision rounding and an explicit iteration
limit in the board's binary input sizes. -/
namespace EllipsoidCut.Precision
open Matrix BigOperators Grid EllipsoidCut.Order
variable {n : ℕ}

theorem positive_from_cube {A : Shape n} {c o : Vec n} {δ : ℚ} (hd : 0 < δ)
    (inside : ∀ y, cube o δ y → support A c y) : Positive A := by
  intro x hx
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := by contrapose! hx; ext j; exact hx j
  have h := Finset.single_le_sum (f:=fun j => (x j)^2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  exact (mul_pos (sq_pos_of_pos hd) ((sq_pos_of_ne_zero hi).trans_le h)).trans_le (lower_shape hd.le inside x)

theorem stored_sym {A : Shape n} (sa : Sym A) (δ : ℚ) : Sym (store δ A) := by
  intro i j
  simp only [store,rounded,expanded,Matrix.smul_apply,smul_eq_mul,sa i j,eq_comm]

theorem det_lower {A : Shape n} (sa : Sym A) {c o : Vec n} {δ : ℚ} (hd : 0 < δ)
    (inside : ∀ y, cube o δ y → support A c y) : (δ^2)^n ≤ A.det := by
  let I : Shape n := δ^2 • (1 : Shape n)
  have identity (v : Vec n) : quad I v = δ^2*mass v := by
    rw [show I=δ^2 • (1:Shape n) from rfl,quad_scale]
    simp [quad,Matrix.one_apply,Grid.mass,mul_ite,ite_mul,sq]
  have sy : Sym I := by intro i j; simp [I,Matrix.one_apply,eq_comm]
  have pos : Positive I := by
    intro v hv
    rw [identity]
    obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := by contrapose! hv; ext j; exact hv j
    exact mul_pos (sq_pos_of_pos hd) ((sq_pos_of_ne_zero hi).trans_le (Finset.single_le_sum
      (f:=fun j => (v j)^2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)))
  have le : Below I A := fun v => (identity v).le.trans (lower_shape hd.le inside v)
  simpa [I,Matrix.det_smul] using (det_compare sy sa pos le).2

theorem stored_progress {A : Shape n} (a : Vec n) {δ : ℚ} (c o : Vec n)
    (hd : 0 < δ) (hn : 0 < n) (da : 0 < A.det) (d : 0 < a ⬝ᵥ A *ᵥ a)
    (sr : Sym (nextShape A a (scale (a ⬝ᵥ A *ᵥ a))))
    (inside : ∀ y, cube o δ y → support (nextShape A a (scale (a ⬝ᵥ A *ᵥ a))) c y) :
    let R := nextShape A a (scale (a ⬝ᵥ A *ᵥ a))
    Real.log (((store δ R).det:ℝ)/(A.det:ℝ)) ≤ -1/(8*((n:ℝ)+2)) := by
  let R := nextShape A a (scale (a ⬝ᵥ A *ᵥ a))
  let e := stepSize n
  let h := 1+4*e
  have hp := positive_from_cube hd inside
  have sp : Positive (store δ R) := by
    have inc := (weights n δ hd).2.1
    intro v hv
    have room := (rounded_sandwich (expanded R) (weights n δ hd).1 v).1
    rw [expanded,quad_scale] at room
    exact (mul_pos (by positivity) (hp v hv)).trans_le room
  have sh : Sym (h • R) := by intro i j; exact congrArg (h*·) (sr i j)
  have le : Below (store δ R) (h • R) := by intro v; rw [quad_scale]; exact rounding_upper hd inside v
  obtain ⟨pos,upper⟩ := det_compare (stored_sym sr δ) sh sp le
  have rpos := (det_compare sr sr hp (fun _ => le_rfl)).1
  rw [Matrix.det_smul,Fintype.card_fin] at upper
  have dr : (0:ℝ)<R.det := by exact_mod_cast rpos
  have ds : (0:ℝ)<(store δ R).det := by exact_mod_cast pos
  have dA : (0:ℝ)<A.det := by exact_mod_cast da
  have hr : (0:ℚ)<h := by dsimp [h,e,stepSize]; positivity
  have hr' : (0:ℝ)<(h:ℝ) := by exact_mod_cast hr
  have castUpper : ((store δ R).det:ℝ) ≤ (h:ℝ)^n*(R.det:ℝ) := by exact_mod_cast upper
  have ul := Real.log_le_log ds castUpper
  rw [Real.log_mul (pow_pos hr' _).ne' dr.ne',Real.log_pow] at ul
  have contraction := normalized_det_progress A a hn da d
  change Real.log ((R.det:ℝ)/(A.det:ℝ)) ≤ _ at contraction
  rw [Real.log_div dr.ne' dA.ne'] at contraction
  change Real.log (((store δ R).det:ℝ)/(A.det:ℝ)) ≤ _
  rw [Real.log_div ds.ne' dA.ne']
  have logh := Real.log_le_sub_one_of_pos hr'
  have budget : (n:ℝ)*((h:ℝ)-1) ≤ 1/(8*((n:ℝ)+2)) := by
    dsimp only [h,e,stepSize]
    push_cast
    field_simp
    nlinarith [Nat.cast_nonneg (α:=ℝ) n]
  have halves : 1/(4*((n:ℝ)+2))=2*(1/(8*((n:ℝ)+2))) := by field_simp; ring
  simp only [neg_div] at contraction ⊢
  linarith [mul_le_mul_of_nonneg_left logh (Nat.cast_nonneg (α:=ℝ) n)]

def logBudget (n : ℕ) (radius δ : ℚ) := n + 2*PinWalk.bits radius + 2*PinWalk.bits δ + 1
def ticks (n : ℕ) (radius δ : ℚ) := 8*(n+2)*n*logBudget n radius δ+1

theorem clock_exhausts (n : ℕ) (radius δ : ℚ) (hr : 0 < radius) (hd : 0 < δ) (hn : 0 < n)
    (D : ℕ → ℝ) (pos : ∀ i, 0 < D i)
    (initial : D 0 ≤ ((n:ℝ)*(radius:ℝ)^2)^n)
    (floorD : ((δ:ℝ)^2)^n ≤ D (ticks n radius δ))
    (cuts : ∀ i < ticks n radius δ, Real.log (D (i+1)/D i) ≤ -1/(8*((n:ℝ)+2))) : False := by
  let T := ticks n radius δ
  have hR : (0:ℝ)<(radius:ℝ) := by exact_mod_cast hr
  have hδ : (0:ℝ)<(δ:ℝ) := by exact_mod_cast hd
  have hN : (0:ℝ)<n := by exact_mod_cast hn
  have ln2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have Rbound : (radius:ℝ) ≤ 2^PinWalk.bits radius := by
    have num := (PinWalk.height_bits radius).1
    have h0 := Rat.num_pos.mpr hr
    have den : (1:ℚ) ≤ radius.den := by exact_mod_cast radius.den_pos
    have x : radius ≤ (radius.num.natAbs : ℚ) := by
      have h := mul_le_mul_of_nonneg_left den hr.le
      rw [Rat.mul_den_eq_num,mul_one] at h
      have eqn : (radius.num.natAbs : ℤ)=radius.num := by rw [Int.natCast_natAbs,abs_of_pos h0]
      exact h.trans_eq (by simpa only [Int.cast_natCast] using congrArg (fun a : ℤ => (a:ℚ)) eqn.symm)
    exact_mod_cast x.trans (show (radius.num.natAbs:ℚ) ≤ 2^PinWalk.bits radius by exact_mod_cast num)
  have δbound : 1/(δ:ℝ) ≤ 2^PinWalk.bits δ := by
    have one : (1:ℚ) ≤ δ*δ.den := by rw [Rat.mul_den_eq_num]; exact_mod_cast Rat.num_pos.mpr hd
    have q : 1/δ ≤ (δ.den:ℚ) := (div_le_iff₀ hd).mpr (by linarith)
    have bound := (PinWalk.height_bits δ).2
    exact_mod_cast q.trans (show (δ.den:ℚ) ≤ 2^PinWalk.bits δ by exact_mod_cast bound)
  have logcap {q : ℝ} (hq : 0<q) {k : ℕ} (cap : q ≤ 2^k) : Real.log q ≤ k := by
    have h := Real.log_le_log hq cap
    rw [Real.log_pow] at h
    exact h.trans (by nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (sub_nonneg.mpr ln2)])
  have r := logcap hR Rbound
  have tiny := logcap (one_div_pos.mpr hδ) δbound
  rw [Real.log_div one_ne_zero hδ.ne',Real.log_one,zero_sub] at tiny
  have head := Real.log_le_log (pos 0) initial
  have tail := Real.log_le_log (pow_pos (sq_pos_of_pos hδ) n) floorD
  rw [Real.log_pow,Real.log_mul hN.ne' (sq_pos_of_pos hR).ne',Real.log_pow] at head
  rw [Real.log_pow,Real.log_pow] at tail
  have spread : Real.log (D 0) - Real.log (D T) ≤ (n:ℝ)*(logBudget n radius δ:ℕ) := by
    have nn := Real.log_le_sub_one_of_pos hN
    simp only [logBudget,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
    push_cast at head tail
    nlinarith [mul_nonneg hN.le (sub_nonneg.mpr r),mul_nonneg hN.le (sub_nonneg.mpr tiny),
      mul_nonneg hN.le (sub_nonneg.mpr nn)]
  have dx : ∀ j ≤ T, Real.log (D j) ≤ Real.log (D 0)-(j:ℝ)/(8*((n:ℝ)+2)) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      have h := cuts j (by omega)
      rw [Real.log_div (pos _).ne' (pos _).ne'] at h
      simp only [neg_div] at h
      rw [Nat.cast_succ,add_div]
      linarith [ih (by omega)]
  have final := dx T le_rfl
  have gap : (n:ℝ)*(logBudget n radius δ:ℕ) < (T:ℝ)/(8*((n:ℝ)+2)) := by
    rw [lt_div_iff₀ (by positivity)]
    simp only [T,ticks,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
    linarith
  linarith

end EllipsoidCut.Precision

/- The primal rational rank-one shape encloses every retained point. Express
the displacement in the old shape and pair the rank-one precision update with
its inverse on an arbitrary support direction. -/
namespace EllipsoidCut.Precision
open Matrix BigOperators Grid EllipsoidCut.Order
variable {n : ℕ}
def rawCenter (A : Shape n) (c a : Vec n) :=
  c - (1/(((n:ℚ)+2)*scale (a ⬝ᵥ A *ᵥ a))) • (A *ᵥ a)
def raw (A : Shape n) (a : Vec n) := nextShape A a (scale (a ⬝ᵥ A *ᵥ a))

theorem raw_entry (A : Shape n) (a : Vec n) (τ : ℚ) (i j : Fin n) :
    let w := A *ᵥ a
    let u : ℚ := n+2
    nextShape A a τ i j = inflate u ((a ⬝ᵥ w)/τ^2) * (A i j - 2/(u*τ^2)*w i*w j) := by
  dsimp only
  unfold nextShape
  rw [Matrix.mul_add,Matrix.mul_one,←Matrix.mul_assoc]
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.add_apply,Matrix.mul_apply,replicateCol,
    replicateRow,Matrix.of_apply,Fintype.sum_unique]
  change _ * (A i j + (A *ᵥ a) i * ((-2/_)*(A *ᵥ a) j)) = _
  ring

theorem raw_sym {A : Shape n} (sa : Sym A) (a : Vec n) : Sym (raw A a) := by
  intro i j
  simp only [raw,raw_entry,sa i j]
  ring

private theorem cs {V : Type*} [AddCommGroup V] [Module ℚ V] (B : Form V)
    (s : ∀ x y, B x y = B y x) (p : ∀ x, 0 ≤ B x x) (x y : V) :
    (B x y)^2 ≤ B x x*B y y := by
  have disc := discrim_le_zero (a:=B x x) (b:=2*B x y) (c:=B y y) (fun q => by
    have h := p (q • x+y)
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,s y x] at h
    linarith)
  unfold discrim at disc
  linarith

theorem raw_support {A : Shape n} {a c p : Vec n} (hn : 0 < n) (sa : Sym A) (pa : Positive A)
    (ha : a ≠ 0) (old : support A c p) (cut : a ⬝ᵥ (p-c) ≤ 0) :
    support (raw A a) (rawCenter A c a) p := by
  let B : Form (Vec n) := A.toBilin'
  let w := A *ᵥ a
  let d := B a a
  let τ := scale d
  let u : ℚ := n+2
  let t := d/τ^2
  let f := 2/(u*τ^2)
  let g := boost u t/τ^2
  let C := inflate u t
  let z := A⁻¹ *ᵥ (p-c)
  let y := z + (1/(u*τ)) • a
  have dot (i j : Vec n) : B i j = i ⬝ᵥ A *ᵥ j := Matrix.toBilin'_apply' ..
  have quadB (i : Vec n) : B i i = quad A i := Matrix.toBilin'_apply ..
  have trans : Aᵀ=A := by ext i j; exact sa j i
  have sym (i j : Vec n) : B i j = B j i := by
    simpa only [dot,trans] using Matrix.dotProduct_transpose_mulVec A i j
  have psd (i : Vec n) : 0 ≤ B i i := by
    by_cases h : i=0
    · simp [h]
    · exact (quadB i).symm ▸ (pa i h).le
  have de : a ⬝ᵥ A *ᵥ a = d := (dot a a).symm
  have dpos : 0 < d := by change 0 < B a a; rw [quadB]; exact pa a ha
  obtain ⟨τpos,upper,_⟩ := scale_bounds dpos
  have sqp := sq_pos_of_pos τpos
  have t0 : 0 < t := div_pos dpos sqp
  have t1 : t ≤ 1 := (div_le_one sqp).mpr upper
  have u2 : 2 < u := by dsimp [u]; exact_mod_cast (by omega : 2 < n+2)
  have u0 : 0 < u := by linarith
  have gap : 0 < u-2*t := by linarith
  have gp : 0 ≤ g := div_nonneg (div_nonneg (by decide) gap.le) sqp.le
  have cp : 0 < C := by dsimp [C,inflate]; positivity
  have inv := (det_compare sa sa pa (fun _ => le_rfl)).1
  have Az : A *ᵥ z = p-c := by
    rw [show A *ᵥ z = (A*A⁻¹) *ᵥ (p-c) from Matrix.mulVec_mulVec ..,
      Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr inv.ne'),Matrix.one_mulVec]
  have oz := old z
  rw [← Az,←dot,←quadB] at oz
  have bz : B z z ≤ 1 := by nlinarith
  have az : B a z ≤ 0 := by rwa [dot,Az]
  have ref := retains_half sym psd a z u2 τpos dpos upper bz az
  let J : Form (Vec n) := B + g • (B a).smulRight (B a)
  have Jdef (x v : Vec n) : J x v = B x v + g*(B a x*B a v) := rfl
  have Jsym (x v : Vec n) : J x v = J v x := by rw [Jdef,Jdef,sym x v]; ring
  have Jpos (x : Vec n) : 0 ≤ J x x := by rw [Jdef]; exact add_nonneg (psd _) (mul_nonneg gp (mul_self_nonneg _))
  have Jy : J y y ≤ C := by
    change (B y y+boost u t*(B a y/τ)^2)/C ≤ 1 at ref
    rw [div_le_one cp] at ref
    apply le_trans _ ref
    rw [Jdef]; dsimp only [g]; rw [div_pow]; exact le_of_eq (by ring)
  have cancel : g*(1-f*d)=f := by
    have fact : 1-f*d = (u-2*t)/u := by dsimp only [f,t]; field_simp [u0.ne',ne_of_gt (show 0<τ from τpos)]
    rw [fact]; dsimp only [g,f,boost]; field_simp [gap.ne']
  intro v
  let U := v-(f*B a v) • a
  have dual (k : Vec n) : J U k = B v k := by
    simp only [Jdef,U,map_sub,LinearMap.sub_apply,map_smul,LinearMap.smul_apply,smul_eq_mul]
    change B v k + g*(B a v*B a k) - f*B a v*(B a k+g*(d*B a k)) = B v k
    linear_combination (B a v*B a k)*cancel
  have Jnorm : J U U = B v v-f*(B a v)^2 := by
    rw [dual]; simp only [U,map_sub,map_smul,smul_eq_mul,sym v a]; ring
  have cc := (cs J Jsym Jpos U y).trans (mul_le_mul_of_nonneg_left Jy (Jpos U))
  rw [dual,Jnorm] at cc
  have atC : p-rawCenter A c a = A *ᵥ y := by
    rw [show A *ᵥ y = A *ᵥ z + (1/(u*τ)) • w by rw [Matrix.mulVec_add,Matrix.mulVec_smul],Az,rawCenter,de]
    change p-(c-(1/(u*τ)) • w) = (p-c)+(1/(u*τ)) • w
    abel
  rw [atC,←dot]
  apply cc.trans_eq
  have sumw : ∑ i, v i*w i = B a v := (dot v a).symm.trans (sym v a)
  have corr : (∑ i, ∑ j, f*(v i*w i)*(v j*w j)) = f*(B a v)^2 := by
    simp only [←Finset.mul_sum,←Finset.sum_mul,sumw,sq]
    ring
  have entry (i j) : v i*raw A a i j*v j =
      C*(v i*A i j*v j-f*(v i*w i)*(v j*w j)) := by
    rw [raw,raw_entry,de]
    change v i*(C*(A i j-f*w i*w j))*v j = _
    ring
  symm
  calc
    quad (raw A a) v = ∑ i, ∑ j, C*(v i*A i j*v j-f*(v i*w i)*(v j*w j)) := by simp only [quad,entry]
    _ = C*(quad A v - ∑ i, ∑ j, f*(v i*w i)*(v j*w j)) := by
      simp only [quad,Finset.mul_sum,mul_sub,Finset.sum_sub_distrib]
    _ = _ := by rw [corr,quadB,mul_comm]
end EllipsoidCut.Precision

/- A finite sequence of rounded states for rational half-spaces. Feasible
centers are absorbing, and every other center supplies an exact central cut. -/
namespace EllipsoidCut.Solver
open Matrix BigOperators Grid Precision EllipsoidCut.Order
variable {n : ℕ}
abbrev State (n : ℕ) := Vec n × Shape n
abbrev Row (n : ℕ) := Vec n × ℚ
def feasible (rs : List (Row n)) (p : Vec n) := ∀ r ∈ rs, r.1 ⬝ᵥ p ≤ r.2
def violated (rs : List (Row n)) (c : Vec n) := rs.filter fun r => decide (r.2 < r.1 ⬝ᵥ c)
def big (R : ℚ) := R.num.natAbs+1
def diagVal (n : ℕ) (R : ℚ) := n*(big R)^2
def start (n : ℕ) (R : ℚ) : State n := (0,(diagVal n R:ℚ) • (1:Shape n))
def move (δ : ℚ) (s : State n) (a : Vec n) : State n :=
  (center δ (rawCenter s.2 s.1 a), store δ (raw s.2 a))
def step (rs : List (Row n)) (δ : ℚ) (s : State n) : State n :=
  match violated rs s.1 with
  | [] => s
  | r::_ => move δ s r.1
def stage (rs : List (Row n)) (δ R : ℚ) (j : ℕ) := (step rs δ)^[j] (start n R)
def clock (n : ℕ) (R δ : ℚ) := ticks n (big R:ℚ) δ
theorem big_pos (R : ℚ) : 0 < big R := Nat.succ_pos _
theorem radius_bound {R : ℚ} (h : 0 < R) : R ≤ (big R:ℚ) := by
  have h0 := Rat.num_pos.mpr h
  have den : (1:ℚ) ≤ R.den := by exact_mod_cast R.den_pos
  have b := mul_le_mul_of_nonneg_left den h.le
  rw [Rat.mul_den_eq_num,mul_one] at b
  have eqn : (R.num.natAbs:ℤ)=R.num := by rw [Int.natCast_natAbs,abs_of_pos h0]
  unfold big
  push_cast
  linarith [show (R.num.natAbs:ℚ)=(R.num:ℚ) by simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z:ℚ)) eqn]

theorem initial_support {p : Vec n} {R : ℚ} (hR : 0 < R) (bd : ∀ i, |p i| ≤ R) :
    support (start n R).2 (start n R).1 p := by
  intro v
  have cs := Finset.sum_mul_sq_le_sq_mul_sq (R:=ℚ) Finset.univ v p
  have cap (i) : p i ^2 ≤ (big R:ℚ)^2 := by
    have b := (bd i).trans (radius_bound hR)
    nlinarith [mul_self_le_mul_self (abs_nonneg _) b,sq_abs (p i)]
  have tot := Finset.sum_le_sum fun i (_ : i∈Finset.univ) => cap i
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at tot
  change (v ⬝ᵥ (p-0))^2 ≤ quad ((diagVal n R:ℚ) • (1:Shape n)) v
  rw [sub_zero,quad_scale]
  simp only [quad,Matrix.one_apply,mul_ite,ite_mul,mul_one,mul_zero,zero_mul,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true,←sq,diagVal,Nat.cast_mul,Nat.cast_pow]
  exact cs.trans (by nlinarith [mul_le_mul_of_nonneg_left tot (Finset.sum_nonneg (fun i (_ : i∈Finset.univ) => sq_nonneg (v i)))])

theorem empty_iff (rs : List (Row n)) (p : Vec n) : violated rs p=[] ↔ feasible rs p := by
  simp [violated,feasible,List.filter_eq_nil_iff]
theorem stationary (rs : List (Row n)) (δ : ℚ) (s : State n) (h : feasible rs s.1) : step rs δ s=s := by
  rw [step,(empty_iff ..).mpr h]
theorem stage_succ (rs : List (Row n)) (δ R : ℚ) (j : ℕ) :
    stage rs δ R (j+1) = step rs δ (stage rs δ R j) := Function.iterate_succ_apply' ..
theorem stays {rs : List (Row n)} {δ R : ℚ} {i j : ℕ} (h : i ≤ j)
    (ok : feasible rs (stage rs δ R i).1) : feasible rs (stage rs δ R j).1 := by
  induction j,h using Nat.le_induction with
  | base => exact ok
  | succ j _ ih => rw [stage_succ,stationary _ _ _ ih]; exact ih

structure Good (o : Vec n) (δ : ℚ) (s : State n) : Prop where
  sym : Sym s.2
  cubeSupport : ∀ p, cube o δ p → support s.2 s.1 p

theorem step_good {rs : List (Row n)} {o : Vec n} {δ : ℚ} {s : State n} (hn : 0<n)
    (hd : 0<δ) (promise : ∀ p, cube o δ p → feasible rs p) (good : Good o δ s) :
    Good o δ (step rs δ s) ∧ (¬feasible rs s.1 →
      Real.log (((step rs δ s).2.det:ℝ)/(s.2.det:ℝ)) ≤ -1/(8*((n:ℝ)+2))) := by
  cases pick : violated rs s.1 with
  | nil =>
    rw [step,pick]
    exact ⟨good,fun bad => False.elim (bad ((empty_iff ..).mp pick))⟩
  | cons r tail =>
    have mem : r ∈ violated rs s.1 := by simp [pick]
    obtain ⟨inList,strict⟩ : r ∈ rs ∧ r.2 < r.1 ⬝ᵥ s.1 := by simpa [violated] using mem
    have atO := promise o (fun i => by simpa using hd.le) r inList
    have nz : r.1 ≠ 0 := by intro eq; simp only [eq,zero_dotProduct] at atO strict; linarith
    have pos := positive_from_cube hd good.cubeSupport
    have d : 0 < r.1 ⬝ᵥ s.2 *ᵥ r.1 := by
      rw [←Matrix.toBilin'_apply',Matrix.toBilin'_apply]; exact pos _ nz
    have inside (p) (hp : cube o δ p) : support (raw s.2 r.1) (rawCenter s.2 s.1 r.1) p := by
      apply raw_support hn good.sym pos nz (good.cubeSupport p hp)
      rw [dotProduct_sub]
      linarith [promise p hp r inList]
    have sym := raw_sym good.sym r.1
    rw [step,pick]
    exact ⟨⟨stored_sym sym δ,fun p h => rounded_support hd inside (inside p h)⟩,fun _ =>
      stored_progress _ _ _ hd hn (det_compare good.sym good.sym pos (fun _ => le_rfl)).1 d sym inside⟩

theorem stage_good {rs : List (Row n)} {o : Vec n} {δ R : ℚ} (hn : 0<n) (hd : 0<δ) (hr : 0<R)
    (box : ∀ p, cube o δ p → ∀ i, |p i| ≤ R) (promise : ∀ p, cube o δ p → feasible rs p) (j : ℕ) :
    Good o δ (stage rs δ R j) := by
  induction j with
  | zero =>
    refine ⟨?_,fun p h => initial_support hr (box p h)⟩
    intro i j
    simp [stage,start,Matrix.one_apply,eq_comm]
  | succ j ih => rw [stage_succ]; exact (step_good hn hd promise ih).1

theorem finishes {rs : List (Row n)} {o : Vec n} {δ R : ℚ} (hn : 0<n) (hd : 0<δ) (hr : 0<R)
    (box : ∀ p, cube o δ p → ∀ i, |p i| ≤ R) (promise : ∀ p, cube o δ p → feasible rs p)
    {N : ℕ} (hN : clock n R δ ≤ N) : feasible rs (stage rs δ R N).1 := by
  apply stays hN
  by_contra bad
  let D := fun j => ((stage rs δ R j).2.det:ℝ)
  have gs := stage_good hn hd hr box promise
  have pos (i) : 0 < D i := by
    have p := positive_from_cube hd (gs i).cubeSupport
    dsimp only [D]
    exact_mod_cast (det_compare (gs i).sym (gs i).sym p (fun _ => le_rfl)).1
  apply clock_exhausts n (big R:ℚ) δ (by exact_mod_cast big_pos R) hd hn D pos
  · simp [D,stage,start,diagVal]
  · dsimp only [D]
    exact_mod_cast det_lower (gs (clock n R δ)).sym hd (gs _).cubeSupport
  · intro i hi
    have bad' : ¬feasible rs (stage rs δ R i).1 := fun yes => bad (stays hi.le yes)
    simpa only [D,stage_succ] using (step_good hn hd promise (gs i)).2 bad'

end EllipsoidCut.Solver

/- Canonical bit-size bound on the entire encoded center and shape for every
specified initial segment. Valid inputs can therefore use an unconditionally clipped
finite-machine fold. -/
namespace EllipsoidCut.Solver
open Matrix BigOperators Grid Precision EllipsoidCut.Order
variable {n : ℕ}

def limit (n : ℕ) (R : ℚ) (t : ℕ) := 4^t * (diagVal n R + big R + 1)
def heightCap (n : ℕ) (δ R : ℚ) (t : ℕ) := denom n δ * (3*limit n R t+2)
def ratBits (n : ℕ) (δ R : ℚ) (t : ℕ) := 7*(PinWalk.bits (heightCap n δ R t)+1)+3
def pack (s : State n) : Machine.Vec × Machine.Mat := (List.ofFn s.1,Machine.rows s.2)
def common (k : ℕ) (q : ℚ) := ∃ m : ℤ, q=(m:ℚ)/k

private theorem at_unit (A : Shape n) (i j : Fin n) :
    A.toBilin' (Pi.single i 1) (Pi.single j 1) = A i j := by simp

theorem diag_test (A : Shape n) (i : Fin n) : quad A (Pi.single i 1) = A i i := by
  rw [← at_unit A i i,Matrix.toBilin'_apply]; rfl

theorem stored_diag {A : Shape n} {a c o : Vec n} {δ : ℚ} (hd : 0 < δ)
    (hn : 0<n) (d : 0 < a ⬝ᵥ A *ᵥ a) (i : Fin n) (pos : 0 ≤ A i i)
    (inside : ∀ y, cube o δ y → support (raw A a) c y) :
    store δ (raw A a) i i ≤ 4*A i i := by
  have ub := rounding_upper hd inside (Pi.single i 1)
  rw [diag_test,diag_test] at ub
  have small := (weights n δ hd).2.1
  have e : stepSize n ≤ 1/4 := by unfold stepSize; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [Nat.cast_nonneg (α:=ℚ) n]
  let τ := scale (a ⬝ᵥ A *ᵥ a)
  let u : ℚ := n+2
  let t := (a ⬝ᵥ A *ᵥ a)/τ^2
  obtain ⟨tp,lb,_⟩ := scale_bounds d
  have t0 : 0 ≤ t := div_nonneg d.le (sq_nonneg _)
  have t1 : t ≤ 1 := (div_le_one (sq_pos_of_pos tp)).mpr lb
  have u3 : 3 ≤ u := by dsimp [u]; exact_mod_cast (by omega : 3 ≤ n+2)
  have gap : 1 ≤ u-2*t := by linarith
  have pp : 0 < u*(u-2*t) := mul_pos (by linarith) (by linarith)
  have C0 : 0 ≤ inflate u t := by unfold inflate; positivity
  have C2 : inflate u t ≤ 2 := by
    unfold inflate
    have h : t/(u*(u-2*t)) ≤ 1 := (div_le_one pp).mpr (by nlinarith [mul_le_mul_of_nonneg_left gap (show 0 ≤ u by linarith)])
    linarith
  let w := (A *ᵥ a) i
  have nz : 0 ≤ 2/(u*τ^2)*w*w := by rw [mul_assoc]; exact mul_nonneg (div_nonneg (by norm_num) (mul_nonneg (by linarith) (sq_nonneg _))) (mul_self_nonneg _)
  have rawle : raw A a i i ≤ 2*A i i := by
    rw [raw,raw_entry]
    change inflate u t*(A i i-2/(u*τ^2)*w*w) ≤ _
    exact (mul_le_mul_of_nonneg_left (sub_le_self _ nz) C0).trans (mul_le_mul_of_nonneg_right C2 pos)
  exact ub.trans ((mul_le_mul_of_nonneg_left rawle (by positivity)).trans (by nlinarith [mul_nonneg (sub_nonneg.mpr e) pos]))

theorem state_bounds {rs : List (Row n)} {o : Vec n} {δ R : ℚ} (hn : 0<n) (hd : 0<δ) (hr : 0<R)
    (box : ∀ p, cube o δ p → ∀ i, |p i| ≤ R) (promise : ∀ p, cube o δ p → feasible rs p) (t : ℕ) :
    let s := stage rs δ R t
    (∀ i, s.2 i i ≤ (limit n R t:ℚ)) ∧
    (∀ i, common (denom n δ) (s.1 i)) ∧ (∀ i j, common (denom n δ) (s.2 i j)) := by
  have K := (weights n δ hd).1
  have grid (z : ℚ) : common (denom n δ) (mesh (denom n δ) z) := ⟨_,rfl⟩
  induction t with
  | zero =>
    change (∀ i, _ ≤ _) ∧ _ ∧ _
    constructor
    · intro i; simp [stage,start,limit]; linarith [Nat.cast_nonneg (α:=ℚ) (big R)]
    constructor
    · intro i; exact ⟨0,by simp [stage,start]⟩
    · intro i j
      refine ⟨if i=j then ((diagVal n R*denom n δ : ℕ):ℤ) else 0,?_⟩
      by_cases h : i=j <;> simp [stage,start,h,Nat.ne_of_gt K]
  | succ t ih =>
    let s := stage rs δ R t
    have gs := stage_good hn hd hr box promise t
    have inc : limit n R (t+1)=4*limit n R t := by simp [limit,pow_succ]; ring
    rw [stage_succ]
    cases eqn : violated rs s.1 with
    | nil =>
      have same : step rs δ s=s := stationary _ _ _ ((empty_iff ..).mp eqn)
      rw [same,inc,Nat.cast_mul,Nat.cast_ofNat]
      exact ⟨fun i => (ih.1 i).trans (by linarith [Nat.cast_nonneg (α:=ℚ) (limit n R t)]),ih.2⟩
    | cons r tail =>
      have mem : r ∈ violated rs s.1 := by simp [eqn]
      obtain ⟨mem,strict⟩ : r∈rs ∧ r.2 < r.1 ⬝ᵥ s.1 := by simpa [violated] using mem
      have atO := promise o (fun i => by simpa using hd.le) r mem
      have nz : r.1 ≠ 0 := by intro eq; simp only [eq,zero_dotProduct] at strict atO; linarith
      have p := positive_from_cube hd gs.cubeSupport
      have d : 0<r.1 ⬝ᵥ s.2 *ᵥ r.1 := by rw [←Matrix.toBilin'_apply',Matrix.toBilin'_apply]; exact p _ nz
      have inside (y) (h : cube o δ y) : support (raw s.2 r.1) (rawCenter s.2 s.1 r.1) y := by
        apply raw_support hn gs.sym p nz (gs.cubeSupport y h)
        rw [dotProduct_sub]; linarith [promise y h r mem]
      change (∀ i, (step rs δ s).2 i i ≤ _) ∧ _
      rw [step,eqn,inc,Nat.cast_mul,Nat.cast_ofNat]
      refine ⟨fun i => (stored_diag hd hn d i ?_ inside).trans (mul_le_mul_of_nonneg_left (ih.1 i) (by norm_num)),fun _ => grid _,?_⟩
      · have lower := lower_shape hd.le gs.cubeSupport (Pi.single i 1)
        rw [diag_test] at lower
        exact (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans lower
      · intro i j
        obtain ⟨m,hm,_⟩ := rounded_code (expanded (raw s.2 r.1)) K i j
        exact ⟨m,hm⟩

theorem encoded_entry {k cap : ℕ} (hk : 0<k) {q : ℚ} (cm : common k q)
    (den : k ≤ cap) (size : (k:ℚ)*|q| ≤ cap) :
    PinWalk.bits q ≤ 7*(PinWalk.bits cap+1)+3 := by
  obtain ⟨m,hm⟩ := cm
  have dvd := Rat.den_dvd m (k:ℤ)
  rw [Rat.divInt_eq_div,Int.cast_natCast,←hm] at dvd
  have denle : q.den ≤ k := Nat.le_of_dvd hk (by exact_mod_cast dvd)
  have num : q.num.natAbs ≤ cap := by
    have eqn := congrArg abs (Rat.mul_den_eq_num q)
    simp only [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℚ) q.den),←Int.cast_abs,←Int.natCast_natAbs,Int.cast_natCast] at eqn
    exact_mod_cast (show (q.num.natAbs:ℚ) ≤ cap from eqn ▸
      ((mul_le_mul_of_nonneg_left (show (q.den:ℚ) ≤ k by exact_mod_cast denle) (abs_nonneg q)).trans (by simpa only [mul_comm] using size)))
  have exp : cap ≤ 2^(PinWalk.bits cap) := by
    simpa only [PinWalk.bits,PolyTimeLib.bitEncode_nat_eq,PolyTimeLib.ofBitsLE_encodeNat] using
      (PolyTimeLib.ofBitsLE_lt_two_pow (Computability.encodeNat cap)).le
  exact PinWalk.bits_height ⟨num.trans exp,denle.trans (den.trans exp)⟩

theorem entry_bounds {rs : List (Row n)} {o : Vec n} {δ R : ℚ} (hn : 0<n) (hd : 0<δ) (hr : 0<R)
    (box : ∀ p, cube o δ p → ∀ i, |p i| ≤ R) (promise : ∀ p, cube o δ p → feasible rs p) {t T : ℕ} (ht : t ≤ T) :
    let s := stage rs δ R t
    (∀ i, PinWalk.bits (s.1 i) ≤ ratBits n δ R T) ∧ ∀ i j, PinWalk.bits (s.2 i j) ≤ ratBits n δ R T := by
  let s := stage rs δ R t
  let L := limit n R T
  have gs := stage_good hn hd hr box promise t
  have bounds := state_bounds hn hd hr box promise t
  have le : limit n R t ≤ L := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) ht)
  have base : big R ≤ L := by
    change _ ≤ 4^T*_
    have p : 1 ≤ 4^T := Nat.one_le_pow _ _ (by decide)
    nlinarith [Nat.mul_le_mul_right (diagVal n R+big R+1) p]
  have diag (i) : s.2 i i ≤ (L:ℚ) := (bounds.1 i).trans (by exact_mod_cast le)
  have sym := gs.sym
  have pos := positive_from_cube hd gs.cubeSupport
  have entries (i j) : |s.2 i j| ≤ (L:ℚ) := by
    have h (v : Vec n) : 0 ≤ quad s.2 v := by
      by_cases hv : v=0
      · simp [hv,quad]
      · exact (pos v hv).le
    let ei : Vec n := Pi.single i 1
    let ej : Vec n := Pi.single j 1
    have plus := h (ei+ej)
    have minus := h (ei-ej)
    unfold quad at plus minus
    rw [←Matrix.toBilin'_apply] at plus minus
    simp only [map_add,map_sub,LinearMap.add_apply,LinearMap.sub_apply,ei,ej,at_unit] at plus minus
    have cross : s.2 j i = s.2 i j := sym j i
    rw [abs_le]; constructor <;> linarith [diag i,diag j,cross]
  have K := (weights n δ hd).1
  have fits {q : ℚ} (grid : common (denom n δ) q) (size : |q| ≤ 3*(L:ℚ)+1) : PinWalk.bits q ≤ ratBits n δ R T := by
    apply encoded_entry K grid
    · unfold heightCap; nlinarith [Nat.zero_le (denom n δ*limit n R T)]
    · unfold heightCap
      push_cast
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  refine ⟨?_,fun i j => fits (bounds.2.2 i j) ((entries i j).trans (by linarith [Nat.cast_nonneg (α:=ℚ) L]))⟩
  intro i
  have admissible : cube o δ o := fun j => by simpa using hd.le
  have dir := gs.cubeSupport o admissible (Pi.single i 1)
  rw [diag_test,single_dotProduct,one_mul,Pi.sub_apply] at dir
  have sqcap : (o i - s.1 i)^2 ≤ (L:ℚ) := dir.trans (diag i)
  have dist : |s.1 i - o i| ≤ (L:ℚ)+1 := by
    rw [abs_sub_comm]; nlinarith [sq_abs (o i-s.1 i),sq_nonneg (|o i-s.1 i|-1/2)]
  have oBound := (box o admissible i).trans ((radius_bound hr).trans (by exact_mod_cast base : (big R:ℚ) ≤ L))
  apply fits (bounds.2.1 i)
  have h := abs_add_le (s.1 i-o i) (o i)
  rw [sub_add_cancel] at h
  linarith [Nat.cast_nonneg (α:=ℚ) L]

def stateBits (n : ℕ) (δ R : ℚ) (T : ℕ) :=
  let row := n*(2*ratBits n δ R T+1)
  2*row+1+n*(2*row+1)

theorem state_bits {rs : List (Row n)} {o : Vec n} {δ R : ℚ} (hn : 0<n) (hd : 0<δ) (hr : 0<R)
    (box : ∀ p, cube o δ p → ∀ i, |p i| ≤ R) (promise : ∀ p, cube o δ p → feasible rs p) {t T : ℕ} (ht : t ≤ T) :
    PinWalk.bits (pack (stage rs δ R t)) ≤ stateBits n δ R T := by
  obtain ⟨c,a⟩ := entry_bounds hn hd hr box promise ht
  have cv := FlowMachine.ofFn_bits _ _ c
  have ma := FlowMachine.ofFn_bits _ _ (fun i => FlowMachine.ofFn_bits _ _ (a i))
  rw [pack,PinWalk.pair_bits]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ cv) _) ma

end EllipsoidCut.Solver

/- Box faces and the public list representation for the promised feasibility leaf
of paynebrowning's LP reduction. The executable specification reads its dimension
from an explicit row, including on malformed inputs. -/
namespace EllipsoidCut.Solver
open Matrix BigOperators Precision EllipsoidCut.Order
variable {n : ℕ}
abbrev Input := LPRounding.Input × (ℚ × ℚ)
def readVec (n : ℕ) (xs : List ℚ) : Vec n := fun i => xs[i.val]?.getD 0
def axis {n : ℕ} (i : Fin n) : Vec n := Pi.single i 1
def augment (n : ℕ) (rs : List LPRounding.Row) (R : ℚ) : List (Row n) :=
  rs.map (fun r => (readVec n r.1,r.2)) ++
    List.ofFn (fun i : Fin n => (axis i,R)) ++ List.ofFn (fun i : Fin n => (-axis i,R))
theorem augment_iff {rs : List LPRounding.Row} {R : ℚ} (p : Vec n) :
    feasible (augment n rs R) p ↔ (∀ i, |p i| ≤ R) ∧
      ∀ r ∈ rs, readVec n r.1 ⬝ᵥ p ≤ r.2 := by
  simp only [feasible,augment,List.mem_append,List.mem_map,List.mem_ofFn,axis]
  constructor
  · intro h
    refine ⟨fun i => abs_le.mpr ⟨?_,?_⟩,?_⟩
    · have k := h (-Pi.single i 1,R) (Or.inr ⟨i,rfl⟩)
      simp only [neg_dotProduct,single_dotProduct,one_mul] at k
      linarith
    · simpa using h (Pi.single i 1,R) (Or.inl (Or.inr ⟨i,rfl⟩))
    · intro r hr; exact h _ (Or.inl (Or.inl ⟨r,hr,rfl⟩))
  · rintro ⟨box,rows⟩ r ((⟨u,hu,rfl⟩|⟨i,rfl⟩)|⟨i,rfl⟩)
    · exact rows u hu
    · simpa using (abs_le.mp (box i)).2
    · simpa using neg_le.mpr (abs_le.mp (box i)).1

def answerAt (n : ℕ) (rs : List LPRounding.Row) (δ R : ℚ) (T : ℕ) :=
  List.ofFn (stage (augment n rs R) δ R T).1
def answer (z : Input) :=
  let d := LPRounding.dimension z.1
  answerAt d z.1.2 z.2.1 z.2.2 (clock d z.2.2 z.2.1)

def promiseAt (n : ℕ) (rs : List LPRounding.Row) (δ R : ℚ) :=
  0 < δ ∧ 0 < R ∧ ∃ v : Vec n,
    (∀ p, cube v δ p → ∀ i, |p i| ≤ R) ∧
    (∀ p, cube v δ p → feasible (augment n rs R) p)
def Promised (q : Input) := promiseAt (LPRounding.dimension q.1) q.1.2 q.2.1 q.2.2

theorem leaf_of_machine (f : Input → List ℚ) (machine : ComplexityTheory.IsPolyTime f)
    (T : Input → ℕ) (time : ∀ q, clock (LPRounding.dimension q.1) q.2.2 q.2.1 ≤ T q)
    (agrees : ∀ q, Promised q → f q = answerAt (LPRounding.dimension q.1) q.1.2 q.2.1 q.2.2 (T q)) :
    OMA.R_Arxiv_2610_08796_exists_isPolyTime_bayesNash_R3_H1_R1.H2 := by
  refine ⟨f,machine,?_⟩
  intro n rs δ R hd hr shape nonempty witness
  obtain ⟨o,_,ob,inside⟩ := witness
  let q : Input := ((n,rs),δ,R)
  let v := readVec n o
  have goodBox : ∀ p, cube v δ p → ∀ i, |p i| ≤ R := by
    intro p hp i
    have h := abs_add_le (p i - v i) (v i)
    rw [sub_add_cancel] at h
    have small : |p i-v i| ≤ δ := hp i
    have cap : |v i|+δ ≤ R := ob i
    linarith
  have promise : ∀ p, cube v δ p → feasible (augment n rs R) p := by
    intro p hp
    refine (augment_iff _).mpr ⟨goodBox p hp,?_⟩
    have h := inside (List.ofFn p) (by simp) (fun j => by simpa [readVec,v,j.isLt] using hp j)
    intro r mem
    simpa [readVec,dotProduct] using h r mem
  have dim : LPRounding.dimension (n,rs)=n := LPRounding.dim_eq shape nonempty
  have ok : Promised q := by change promiseAt (LPRounding.dimension (n,rs)) rs δ R; rw [dim]; exact ⟨hd,hr,v,goodBox,promise⟩
  let p := (stage (augment n rs R) δ R (T q)).1
  have out : f q = List.ofFn p := by
    have h := agrees q ok
    change f q = answerAt (LPRounding.dimension (n,rs)) rs δ R (T q) at h
    rw [dim] at h
    exact h
  change (f q).length = n ∧ _
  rw [out]
  refine ⟨List.length_ofFn,?_⟩
  have hT : clock n R δ ≤ T q := by simpa only [q,dim] using time q
  have sol : feasible (augment n rs R) p := by
    by_cases hn : 0<n
    · exact finishes hn hd hr goodBox promise hT
    · have z : n=0 := by omega
      have unique : p=v := funext fun i => False.elim (by have hi := i.isLt; omega)
      rw [unique]
      exact promise v (fun _ => by simpa using hd.le)
  obtain ⟨box,rows⟩ := (augment_iff _).mp sol
  constructor
  · intro i; simpa [i.isLt] using box i
  · intro r hr'
    simpa [dotProduct,readVec] using rows r hr'
end EllipsoidCut.Solver

/- A unary iteration clock and a unary workspace budget in the board's binary
machine model. Both are constructible on all typed inputs. -/
namespace EllipsoidCut.Solver
open ComplexityTheory BitstringEncoding PolyTimeLib PolyTimeRatLib KintaliPolyExt
open BoundedMachine (fstP sndP lenP)
open LPRounding (times plus)
open Precision
abbrev RawInput := LPRounding.Input × (ℚ × ℚ)
abbrev Unary {S : Type} [BitstringEncoding S] (f : S → ℕ) :=
  IsPolyTime (fun x => List.replicate (f x) true)
variable {S X : Type} [BitstringEncoding S] [BitstringEncoding X]
private theorem constU (n : ℕ) : Unary (fun _ : S => n) := isPolyTime_const _
private theorem lengthU {f : S → List X} (h : IsPolyTime f) : Unary (fun x => (f x).length) := by
  simpa only [List.map_const'] using StaticBook.fillP h true
private theorem addU {f g : S → ℕ} (hf : Unary f) (hg : Unary g) : Unary (fun x => f x+g x) := by
  simpa only [List.replicate_append_replicate] using StaticBook.catP hf hg
private theorem mulU {f g : S → ℕ} (hf : Unary f) (hg : Unary g) : Unary (fun x => f x*g x) := by
  have eqn (a b : ℕ) : (List.replicate a true).flatMap (fun _ => List.replicate b true) = List.replicate (a*b) true := by
    induction a with
    | zero => simp
    | succ a ih => simp [List.replicate_succ,ih,List.replicate_append_replicate,Nat.succ_mul,Nat.add_comm]
  simpa only [eqn] using isPolyTime_flatMapCtx hf (BudgetPadding.left (C:=Bool) hg)
private theorem bitsU {f : S → X} (hf : IsPolyTime f) : Unary (fun x => PinWalk.bits (f x)+1) :=
  isPolyTime_comp (g:=fun v : X => List.replicate ((bitEncode v).length+1) true) hf isPolyTime_unaryBitLenSucc
def stop (n : ℕ) (R δ : ℚ) := 8*(n+2)*n*(n+2*(PinWalk.bits (big R:ℚ)+1)+2*(PinWalk.bits δ+1)+1)+1
theorem clock_le_stop (n : ℕ) (R δ : ℚ) : clock n R δ ≤ stop n R δ := by
  unfold clock ticks logBudget stop
  gcongr <;> omega
def dimQ (q : RawInput) := LPRounding.dimension q.1
def countQ (q : RawInput) := stop (dimQ q) q.2.2 q.2.1
def gridQ (q : RawInput) := denom (dimQ q) q.2.1
def padQ (q : RawInput) := List.replicate (stateBits (dimQ q) q.2.1 q.2.2 (countQ q)) true
theorem dimU : Unary dimQ := lengthU (isPolyTime_comp isPolyTime_fst LPRounding.dimListP)
theorem dimP : IsPolyTime dimQ := lenP (isPolyTime_comp isPolyTime_fst LPRounding.dimListP)
theorem bigP : IsPolyTime big := plus (isPolyTime_comp isPolyTime_ratNum isPolyTime_intNatAbs) (isPolyTime_const 1)
theorem countU : Unary countQ := by
  have b := isPolyTime_comp (sndP (isPolyTime_snd (α:=LPRounding.Input) (β:=ℚ × ℚ))) bigP
  have δ := fstP (isPolyTime_snd (α:=LPRounding.Input) (β:=ℚ × ℚ))
  exact addU (mulU (mulU (mulU (constU 8) (addU dimU (constU 2))) dimU)
    (addU (addU (addU dimU (mulU (constU 2) (bitsU (isPolyTime_comp b isPolyTime_natToRat))))
    (mulU (constU 2) (bitsU δ))) (constU 1))) (constU 1)
theorem gridP : IsPolyTime gridQ := by
  have a := plus dimP (isPolyTime_const 1)
  have d := isPolyTime_comp (fstP (isPolyTime_snd (α:=LPRounding.Input) (β:=ℚ × ℚ))) isPolyTime_ratDen
  change IsPolyTime (fun q : RawInput => denom (dimQ q) q.2.1)
  simpa only [denom,sq] using times (times (times (isPolyTime_const 128) (times a a))
    (plus dimP (isPolyTime_const 2))) (times d d)
theorem capP : IsPolyTime (fun q : RawInput => heightCap (dimQ q) q.2.1 q.2.2 (countQ q)) := by
  let b (q : RawInput) := big q.2.2
  have hb : IsPolyTime b := isPolyTime_comp (sndP isPolyTime_snd) bigP
  have pow := isPolyTime_comp (isPolyTime_mapCtx countU (isPolyTime_const (4:ℕ))) CapacityCost.product_poly
  have pow' : IsPolyTime (fun q : RawInput => 4^countQ q) := by
    simpa only [List.map_replicate,List.prod_replicate] using pow
  simpa only [heightCap,limit,diagVal,sq,b,gridQ] using times gridP
    (plus (times (isPolyTime_const 3) (times pow' (plus (plus (times dimP (times hb hb)) hb) (isPolyTime_const 1)))) (isPolyTime_const 2))
theorem padP : IsPolyTime padQ := by
  have entry := addU (mulU (constU 7) (bitsU capP)) (constU 3)
  have row := mulU dimU (addU (mulU (constU 2) entry) (constU 1))
  have head := addU (mulU (constU 2) row) (constU 1)
  exact addU head (mulU dimU head)
end EllipsoidCut.Solver

/- Explicit binary state transition, using exact separation and the existing
single-cut and grid machines. The input dimension is bounded by an explicit list. -/
namespace EllipsoidCut.Solver
open Matrix Grid Precision EllipsoidCut.Order
open ComplexityTheory BitstringEncoding PolyTimeLib PolyTimeRatLib KintaliPolyExt BoundedMachine
open BudgetPadding (left sumP)
abbrev Store := Machine.Vec × Machine.Mat
abbrev StepArg := RawInput × Store
def ids (q : RawInput) := List.range (dimQ q)
def tab {X : Type} (q : RawInput) (f : ℕ → X) := (ids q).map f
def cell (i j : ℕ) (x : ℚ) : ℚ := if i=j then x else 0
def lists (q : RawInput) : List LPRounding.Row :=
  q.1.2.map (fun r => (tab q (get 0 r.1),r.2)) ++
  tab q (fun i => (tab q (fun j => cell i j 1),q.2.2)) ++
  tab q (fun i => (tab q (fun j => cell i j (-1)),q.2.2))
def init (q : RawInput) : Store :=
  (tab q (fun _ => 0),tab q (fun i => tab q (fun j => cell i j (diagVal (dimQ q) q.2.2:ℚ))))
def hits (p : StepArg) := (lists p.1).filter fun r => decide (r.2 < Machine.dot r.1 p.2.1)
def roundedList (q : RawInput) (s : Store) : Store :=
  (s.1.map (mesh (gridQ q)),tab q (fun i => tab q (fun j =>
     mesh (gridQ q) ((1+stepSize (dimQ q))^2*get 0 (get [] s.2 i) j) +
     cell i j ((dimQ q:ℚ)/(gridQ q:ℚ)))))
def update (p : StepArg) : Store := if (hits p).length=0 then p.2 else
  roundedList p.1 (Machine.run (p.2,(get (([],0):LPRounding.Row) (hits p) 0).1))
variable {S X : Type} [BitstringEncoding S] [BitstringEncoding X]
theorem idsCost : IsPolyTime ids := idsP (isPolyTime_comp isPolyTime_fst LPRounding.dimListP)
theorem tabP {q : S → RawInput} {f : S × ℕ → X} (hq : IsPolyTime q) (hf : IsPolyTime f) :
    IsPolyTime (fun s => tab (q s) (fun i => f (s,i))) :=
  isPolyTime_mapCtx (isPolyTime_comp hq idsCost) hf
theorem cellP {i j : S → ℕ} {x : S → ℚ} (hi : IsPolyTime i) (hj : IsPolyTime j) (hx : IsPolyTime x) :
    IsPolyTime (fun s => cell (i s) (j s) (x s)) := by
  simpa only [cell,decide_eq_true_eq] using ifP (eqP hi hj) hx (isPolyTime_const 0)
theorem listsP : IsPolyTime lists := by
  let r := isPolyTime_snd (α:=RawInput) (β:=LPRounding.Row)
  have orig := isPolyTime_mapCtx (sndP (isPolyTime_fst (α:=LPRounding.Input) (β:=ℚ × ℚ)))
    (isPolyTime_pair (tabP isPolyTime_fst (getP (0:ℚ) (left (fstP r)) isPolyTime_snd)) (sndP r))
  have face (v : ℚ) := tabP (isPolyTime_id (α:=RawInput)) (isPolyTime_pair
    (tabP isPolyTime_fst (cellP (left isPolyTime_snd) isPolyTime_snd (isPolyTime_const v)))
    (left (sndP isPolyTime_snd)))
  exact StaticBook.catP (StaticBook.catP orig (face 1)) (face (-1))
theorem initP : IsPolyTime init := by
  have b := isPolyTime_comp (sndP (isPolyTime_snd (α:=LPRounding.Input) (β:=ℚ × ℚ))) bigP
  have d : IsPolyTime (fun q : RawInput => (diagVal (dimQ q) q.2.2:ℚ)) := by
    simpa only [diagVal,sq] using isPolyTime_comp (LPRounding.times dimP (LPRounding.times b b)) isPolyTime_natToRat
  exact isPolyTime_pair (tabP isPolyTime_id (isPolyTime_const 0)) (tabP isPolyTime_id (tabP isPolyTime_fst
    (cellP (left isPolyTime_snd) isPolyTime_snd (left (left d)))))
private theorem prodQ {a b : S → ℚ} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun s => a s*b s) := isPolyTime_comp (isPolyTime_pair ha hb) isPolyTime_mulRat
private theorem sumQ {a b : S → ℚ} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun s => a s+b s) := isPolyTime_comp (isPolyTime_pair ha hb) isPolyTime_addRat
theorem hitsP : IsPolyTime hits := by
  have a := fstP (isPolyTime_snd (α:=StepArg) (β:=LPRounding.Row))
  have b := left (fstP (isPolyTime_snd (α:=RawInput) (β:=Store))) (C:=LPRounding.Row)
  have dot : IsPolyTime (fun z : StepArg × LPRounding.Row => Machine.dot z.2.1 z.1.2.1) := sumP (idsP a)
    (prodQ (getP 0 (left a) isPolyTime_snd) (getP 0 (left b) isPolyTime_snd))
  exact PivotMachine.filterCtx (isPolyTime_comp isPolyTime_fst listsP) (PivotMachine.ltP (sndP isPolyTime_snd) dot)
theorem roundedP : IsPolyTime (fun p : StepArg => roundedList p.1 p.2) := by
  let q := isPolyTime_fst (α:=RawInput) (β:=Store)
  have k := isPolyTime_comp q gridP
  have d := isPolyTime_comp q dimP
  have dk := isPolyTime_comp (isPolyTime_pair (isPolyTime_comp d isPolyTime_natToInt) k) isPolyTime_divIntRat
  have divisor := LPRounding.times (LPRounding.times (isPolyTime_const 64) (LPRounding.plus d (isPolyTime_const 1))) (LPRounding.plus d (isPolyTime_const 2))
  have e : IsPolyTime (fun p : StepArg => stepSize (dimQ p.1)) := by
    simpa only [stepSize,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,Int.cast_one] using
      isPolyTime_comp (isPolyTime_pair (isPolyTime_const (1:ℤ)) divisor) isPolyTime_divIntRat
  have g := sumQ (isPolyTime_const 1) e
  have meshC {A : Type} [BitstringEncoding A] {k : A → ℕ} {v : A → ℚ} (hk : IsPolyTime k) (hv : IsPolyTime v) :=
    isPolyTime_comp (isPolyTime_pair hk hv) meshP
  have a := sndP (isPolyTime_snd (α:=RawInput) (β:=Store))
  have ent := getP (0:ℚ) (left (getP ([]:List ℚ) (left a) isPolyTime_snd)) isPolyTime_snd
  have matrix := tabP q (tabP (left q) (sumQ (meshC (left (left k)) (prodQ (left (left (prodQ g g))) ent))
    (cellP (left isPolyTime_snd) isPolyTime_snd (left (left dk)))))
  simpa only [roundedList,sq,Int.cast_natCast] using isPolyTime_pair
    (isPolyTime_mapCtx (fstP (isPolyTime_snd (α:=RawInput) (β:=Store))) (meshC (left k) isPolyTime_snd)) matrix
theorem updateP : IsPolyTime update := by
  have a := fstP (getP (([],0):LPRounding.Row) hitsP (isPolyTime_const 0))
  have raw := isPolyTime_comp (isPolyTime_pair isPolyTime_snd a) Machine.runP
  change IsPolyTime (fun x => update x)
  simpa only [update,decide_eq_true_eq] using ifP (eqP (lenP hitsP) (isPolyTime_const 0)) isPolyTime_snd
    (isPolyTime_comp (isPolyTime_pair isPolyTime_fst raw) roundedP)
end EllipsoidCut.Solver

/- Exact correspondence of list states and the mathematical rounded solver. -/
namespace EllipsoidCut.Solver
open Matrix BigOperators Grid Precision EllipsoidCut.Order
open BoundedMachine (get)
private theorem tab_eq (q : RawInput) {X : Type} (f : ℕ → X) :
    tab q f = List.ofFn (fun i : Fin (dimQ q) => f i.val) := FlowMachine.range_map f
def encodeRow {n} (r : Row n) : LPRounding.Row := (List.ofFn r.1,r.2)
def constraints (q : RawInput) := augment (dimQ q) q.1.2 q.2.2
private theorem axis_eq {n} (i j : Fin n) : axis i j = cell i.val j.val 1 := by
  by_cases h : i=j
  · simp [axis,cell,h]
  · simp [axis,Pi.single_eq_of_ne (Ne.symm h),cell,Fin.val_ne_of_ne h]
theorem lists_eq (q : RawInput) : lists q = (constraints q).map encodeRow := by
  have pos (i : Fin (dimQ q)) : (fun j : Fin (dimQ q) => cell i.val j.val 1) = axis i :=
    funext fun j => (axis_eq i j).symm
  have neg (i : Fin (dimQ q)) : (fun j : Fin (dimQ q) => cell i.val j.val (-1)) = -axis i := by
    funext j
    rw [Pi.neg_apply,axis_eq]
    by_cases h : i.val=j.val <;> simp [cell,h]
  simp only [constraints,augment,lists,List.map_append,List.map_map,List.map_ofFn,Function.comp_def,
    encodeRow,tab_eq,pos,neg]
  rfl
theorem init_eq (q : RawInput) : init q = pack (start (dimQ q) q.2.2) := by
  simp only [init,pack,start,Machine.rows,tab_eq]
  congr 2
  funext i
  apply congrArg List.ofFn
  funext j
  by_cases h : i=j
  · simp [cell,h]
  · simp [cell,h,Fin.val_ne_of_ne h]
private theorem dot_eq {n} (a b : Vec n) : Machine.dot (List.ofFn a) (List.ofFn b) = a ⬝ᵥ b := by
  simp [Machine.dot,BudgetPadding.total_eq,dotProduct,BoundedMachine.get]
private theorem filter_eq {X Y : Type} (xs : List X) (enc : X → Y) (a : Y → Bool) (b : X → Bool)
    (eqn : ∀ x, a (enc x)=b x) : (xs.map enc).filter a = (xs.filter b).map enc := by
  induction xs with
  | nil => rfl
  | cons h t ih => cases hb : b h <;> simp [eqn,hb,ih]
theorem hits_eq (q : RawInput) (s : State (dimQ q)) :
    hits (q,pack s) = (violated (constraints q) s.1).map encodeRow := by
  rw [hits,lists_eq,violated]
  apply filter_eq
  intro r
  simp only [encodeRow,pack,dot_eq]
theorem rounded_eq (q : RawInput) (c : Vec (dimQ q)) (A : Shape (dimQ q)) :
    roundedList q (pack (c,A)) = pack (center q.2.1 c,store q.2.1 A) := by
  simp only [roundedList,tab_eq,pack,Machine.rows,List.map_ofFn,Function.comp_def,
    store,expanded,gridQ,cell]
  congr 2
  funext i
  apply congrArg List.ofFn
  funext j
  simp [rounded,BoundedMachine.get,i.isLt,j.isLt,Fin.ext_iff]
theorem update_eq (q : RawInput) (s : State (dimQ q)) :
    update (q,pack s) = pack (step (constraints q) q.2.1 s) := by
  rw [update,hits_eq,step]
  cases eqn : violated (constraints q) s.1 with
  | nil => rfl
  | cons r tail =>
    simp only [List.map_cons,List.length_cons,Nat.add_one_ne_zero,ite_false]
    change roundedList q (Machine.run (Machine.input s.1 s.2 r.1)) = _
    rw [Machine.run_eq]
    exact rounded_eq q (rawCenter s.2 s.1 r.1) (raw s.2 r.1)
end EllipsoidCut.Solver

/- The bounded full-dimensional feasibility premise of the board's LP
reduction. The polynomial-time machine clips each update to the realizable
workspace on every input. The promise proves that clipping preserves every
state used for correctness. -/
namespace EllipsoidCut.Solver
open ComplexityTheory BitstringEncoding PolyTimeLib PolyTimeRatLib BoundedMachine
open Precision
def tickList (q : RawInput) := List.replicate (countQ q) true
def advance (p : StepArg × Bool) := update p.1
def compute (q : RawInput) : List ℚ := if dimQ q=0 then [] else
  (boundedFold init advance padQ q (tickList q)).1
theorem computeP : IsPolyTime compute := by
  have a : IsPolyTime advance := isPolyTime_comp (f:=Prod.fst) (g:=update) (isPolyTime_fst (α:=StepArg) (β:=Bool)) updateP
  have h := boundedFold_poly (step:=advance) (init:=init) (budget:=padQ) initP a padP
  have folded : IsPolyTime (fun q : RawInput => boundedFold init advance padQ q (tickList q)) :=
    isPolyTime_comp (isPolyTime_pair isPolyTime_id countU) h
  change IsPolyTime (fun x => compute x)
  simpa only [compute,decide_eq_true_eq] using ifP (eqP dimP (isPolyTime_const 0))
    (isPolyTime_const ([]:List ℚ)) (fstP folded)

private theorem prefix_eq (q : RawInput) (xs : List Bool) :
    xs.foldl (fun s b => advance ((q,s),b)) (init q) =
    pack (stage (constraints q) q.2.1 q.2.2 xs.length) := by
  induction xs using List.reverseRecOn with
  | nil => exact init_eq q
  | append_singleton l b ih =>
    simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,List.length_append,List.length_cons,List.length_nil]
    rw [ih,stage_succ]
    exact update_eq q _
theorem compute_eq (q : RawInput) (promised : Promised q) :
    compute q = answerAt (dimQ q) q.1.2 q.2.1 q.2.2 (countQ q) := by
  by_cases z : dimQ q=0
  · rw [compute,ite_eq_left z]
    symm
    apply List.eq_nil_of_length_eq_zero
    simpa only [answerAt,List.length_ofFn] using z
  · have hn : 0<dimQ q := Nat.pos_of_ne_zero z
    obtain ⟨hd,hr,o,box,promise⟩ := promised
    have agree := boundedFold_eq (init:=init) (step:=advance) (budget:=padQ) q (tickList q) (by
      intro pre tail b eqn
      have len := congrArg List.length eqn
      simp only [tickList,List.length_append,List.length_cons,List.length_replicate] at len
      have bound : pre.length+1 ≤ countQ q := by omega
      rw [prefix_eq]
      change size1 (update (q,_)) ≤ _
      rw [update_eq,←stage_succ]
      have fits := state_bits hn hd hr box promise bound
      have pad := list_length_le_bitEncode_length (padQ q)
      simp only [padQ,List.length_replicate] at pad
      exact Nat.add_le_add_right (fits.trans pad) 1)
    rw [compute,ite_eq_right z,agree,prefix_eq]
    simp only [tickList,List.length_replicate]
    rfl

theorem full_dimensional : OMA.R_Arxiv_2610_08796_exists_isPolyTime_bayesNash_R3_H1_R1.H2 :=
  leaf_of_machine compute computeP countQ (fun q => clock_le_stop (dimQ q) q.2.2 q.2.1) compute_eq

end EllipsoidCut.Solver

theorem OMA.solution : OMA.R_Arxiv_2610_08796_exists_isPolyTime_bayesNash_R3_H1_R1.H2 :=
  EllipsoidCut.Solver.full_dimensional

end Ellipsoid
