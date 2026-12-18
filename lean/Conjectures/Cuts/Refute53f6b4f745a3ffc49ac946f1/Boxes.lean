import Conjectures.Cuts.Refute53f6b4f745a3ffc49ac946f1.Interpolation

/-!
A vertex carries the integer weights, both choices of sign, and a
bound for the test. A cell checks the margin left after interpolation
in all coordinates. The subdivision checks that cells and regions
excluded by the hypotheses cover the full domain.
-/

noncomputable section
namespace MaxTerm513
open Filter Finset
open scoped Topology

open Packed Box

def baseD : ℕ := 1024
def allD : ℕ := baseD^64

structure Scheme where
  A : Grid
  U : Taper
  n : ℕ
  expo : ℕ → ℕ → Point
  pin : ℕ → ℕ

def signPair (i : ℕ) (s : Bool) : ℤ := if i = 1 ∨ s = true then 1 else -1
def axisPhase (ν : ℂ) (i : ℕ) := if i = 1 then (1:ℂ) else ν

theorem phase_eq (ν : ℂ) (i : ℕ) :
    axisPhase ν i = blend ν (fun s => (signPair i s:ℂ)) := by
  by_cases h : i = 1 <;> simp [axisPhase,h,blend,partA,partB,signPair] <;> ring

namespace Scheme
variable (S : Scheme)

def valid :=
  S.U.validated S.A &&
  decide (S.A.K+1 ≤ S.U.M ∧ S.U.M+S.A.K+1 < S.A.N ∧
    S.A.N/2 = S.A.N/32*16 ∧ S.A.d ≤ 3) &&
  every (fun k => every (fun c => decide (total (S.expo k c) S.n ≤ 64)) S.A.cols) 3

def Sound := S.valid = true ∧ S.A.Ready

def factor (k c : ℕ) :=
  S.A.N*2^34*100000*S.U.gam (c % S.A.m)*baseD^(64-total (S.expo k c) S.n)

def price (r : Record) (s : Bool) :=
  170911*allD*S.U.size*total (fun k => S.A.sumFees r k s) 3

def score (X : Box.Vector) (ν : ℂ) (u : ℕ → ℂ) (r : Record) :=
  (∑ c ∈ range S.A.cols, ∑ k ∈ range 3,
    (S.factor k c:ℝ) * (value (S.expo k c) X S.n *
      weigh ν (u c) (fun s => S.A.raw r s k c))) -
  share ν (fun s => S.price r s)

def radial (z : Box.Vector) (k c : ℕ) := value (S.expo k c) z S.n

def Pinned (ν : ℂ) (u : ℕ → ℂ) :=
  ∀ c < S.A.cols, ‖u c‖ ≤ 1 ∧ (S.pin c ≠ 0 → u c = axisPhase ν (S.pin c))

def Samples (z : Box.Vector) (F : ℕ → ℕ → ℤ → ℂ) (u : ℕ → ℂ) :=
  ∀ k < 3, Fits (S.A.h/5) c₀ (F k 0) (F k 1) (F k 2) ∧
    ∀ c < S.A.cols, S.A.entry (F k) c = S.radial z k c * u c

def enlarge (z : Box.Vector) (i : ℕ) := baseD*z i

theorem value_scale (e : Point) (z : Box.Vector) (n : ℕ) :
    value e (enlarge z) n = (baseD:ℝ)^total e n * value e z n := by
  induction n with
  | zero => simp [total,value]
  | succ n ih =>
    simp only [value,prod_range_succ,total,pow_add] at ih ⊢
    rw [ih,enlarge,mul_pow]
    ring

theorem scale_eq (k c : ℕ) (h : total (S.expo k c) S.n ≤ 64) (z : Box.Vector) :
    (S.factor k c:ℝ) * value (S.expo k c) (enlarge z) S.n =
    (100000*(allD:ℝ)) * (S.A.N*(2:ℝ)^34) * S.U.gam (c % S.A.m) * S.radial z k c := by
  rw [value_scale,factor,radial,allD]
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  have he : (baseD:ℝ)^(64-total (S.expo k c) S.n) * (baseD:ℝ)^total (S.expo k c) S.n =
      (baseD:ℝ)^64 := by rw [← pow_add,Nat.sub_add_cancel h]
  rw [← he]
  ring

theorem score_term (k c : ℕ) (h : total (S.expo k c) S.n ≤ 64) (z : Box.Vector)
    (ν u : ℂ) (r : Record) {W : Window}
    (hw : ∀ i < S.A.m, (S.U.gam i:ℝ) = S.U.size*W.corr (S.A.freq i)) :
    (S.factor k c:ℝ) * (value (S.expo k c) (enlarge z) S.n *
      weigh ν u (fun s => S.A.raw r s k c)) =
    (100000*(allD:ℝ)*S.U.size) * (S.A.N*(2:ℝ)^34) *
      weigh ν (S.radial z k c * u) (S.A.coeff W r k c) := by
  have hh : (fun s => (S.A.scaled S.U r k c s:ℝ)) =
      fun s => (S.U.size:ℝ)*S.A.coeff W r k c s := funext fun s => S.A.scaled_eq r s k c hw
  have he := congrArg (weigh ν u) hh
  simp only [Grid.scaled,Int.cast_mul,Int.cast_natCast,weigh_mul] at he
  rw [← mul_assoc,S.scale_eq k c h,weigh_factor]
  linear_combination (100000*(allD:ℝ)*(S.A.N*(2:ℝ)^34)*S.radial z k c) * he

theorem score_nonpos (hs : S.Sound) {z : Box.Vector} {ν : ℂ} (hν : ‖ν‖ = 1)
    {F : ℕ → ℕ → ℤ → ℂ} {u : ℕ → ℂ} (hf : S.Samples z F u) {r : Record}
    (hr : S.A.check r = true) : S.score (enlarge z) ν u r ≤ 0 := by
  obtain ⟨hv,ha⟩ := hs
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at hv
  obtain ⟨⟨hu,hm,hn,hb,hd⟩,he⟩ := hv
  obtain ⟨_,W,hc,hw⟩ := S.U.valid hu hm hn
  let D : ℝ := 100000*(allD:ℝ)*S.U.size
  have h (k : ℕ) (hk : k ∈ range 3) :
      ∑ c ∈ range S.A.cols, (S.factor k c:ℝ) * (value (S.expo k c) (enlarge z) S.n *
        weigh ν (u c) (fun s => S.A.raw r s k c)) ≤
      D * (c₀ * share ν (S.A.volume r k)) := by
    have hk' := mem_range.mp hk
    obtain ⟨hfit,hx⟩ := hf k hk'
    have h1 := S.A.dual (by norm_num [c₀]) hν hc ha (by omega) hb hd hfit hr hk'
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (show 0 ≤ D by unfold D; positivity))
    rw [← mul_assoc,mul_sum]
    apply le_of_eq
    refine sum_congr rfl fun c hc' => ?_
    have h2 := every_use (every_use he k hk') c (mem_range.mp hc')
    rw [decide_eq_true_eq] at h2
    rw [hx c (mem_range.mp hc')]
    exact S.score_term k c h2 z ν (u c) r hw
  rw [score,sub_nonpos,sum_comm]
  refine (sum_le_sum h).trans_eq ?_
  simp only [← mul_sum,share_sum]
  have hp (s : Bool) : (S.price r s:ℝ) =
      D * (c₀ * ∑ k ∈ range 3, S.A.volume r k s) := by
    simp only [price,total_eq,Nat.cast_mul,Nat.cast_sum,Grid.sumFees_eq,Nat.cast_ofNat,c₀,D]
    ring
  simp only [share,hp]
  ring

end Scheme
end MaxTerm513
end

noncomputable section
namespace MaxTerm513
open Filter Finset
open scoped Topology

open Packed Box
open scoped ComplexConjugate

theorem weigh_le {ν u : ℂ} (hν : ‖ν‖ = 1) (hu : ‖u‖ ≤ 1) {T : Bool → ℝ}
    {M : ℝ} (hm : 0 ≤ M) (h : ∀ s, |T s| ≤ M) : |weigh ν u T| ≤ M := by
  have h1 := (weigh_bound hν hu T).trans
    (share_mono ν (y := fun _ => M^2) (fun i =>
      (sq_le_sq.mpr ((h i).trans (le_abs_self M)))))
  rw [share_const hν] at h1
  nlinarith only [h1,hm]

def maxAbs (f : Bool → ℤ) := max (f true).natAbs (f false).natAbs

theorem maxAbs_le (f : Bool → ℤ) (s : Bool) : |(f s:ℝ)| ≤ (maxAbs f:ℝ) := by
  rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
  exact Nat.cast_le.mpr (by cases s; exact le_max_right _ _; exact le_max_left _ _)

structure Quote where
  loc : ℕ
  r : Record
  margin : ℕ

def Quote.pt (q : Quote) (i : ℕ) := readWord 12 q.loc i

namespace Scheme
variable (S : Scheme)

def collapse (r : Record) (X : Point) (c : ℕ) (s : Bool) :=
  signedSum (fun k => ((S.factor k c * whole (S.expo k c) X S.n : ℕ):ℤ) * S.A.raw r s k c) 3

def floorTerm (r : Record) (X : Point) (c : ℕ) (s : Bool) :=
  let f := S.collapse r X c
  if S.pin c = 0 then -(maxAbs f:ℤ) else f s * signPair (S.pin c) s

def net (q : Quote) (s : Bool) :=
  signedSum (fun c => S.floorTerm q.r q.pt c s) S.A.cols - S.price q.r s

def credit (q : Quote) := q.margin * (S.A.N*2^17*100000*S.U.size*allD)

def audit (q : Quote) := S.A.check q.r &&
  decide ((S.credit q:ℤ) ≤ S.net q true) && decide ((S.credit q:ℤ) ≤ S.net q false)

structure Verified (S : Scheme) where
  q : Quote
  proof : S.audit q = true

theorem collapse_eq (r : Record) (X : Point) (c : ℕ) (ν u : ℂ) :
    weigh ν u (fun s => S.collapse r X c s) =
    ∑ k ∈ range 3, (S.factor k c:ℝ) * (value (S.expo k c) (Box.lift X) S.n *
      weigh ν u (fun s => S.A.raw r s k c)) := by
  simp only [collapse,signedSum_eq,Int.cast_sum,Int.cast_mul,Int.cast_natCast,Nat.cast_mul,
    whole_value,weigh_sum,weigh_mul,mul_assoc]

theorem floor_le {ν u : ℂ} (hν : ‖ν‖ = 1) (hu : ‖u‖ ≤ 1) (r : Record)
    (X : Point) (c : ℕ) (hp : S.pin c ≠ 0 → u = axisPhase ν (S.pin c)) :
    share ν (fun s => S.floorTerm r X c s) ≤ weigh ν u (fun s => S.collapse r X c s) := by
  by_cases he : S.pin c = 0
  · simp only [floorTerm,he,↓reduceIte,Int.cast_neg,Int.cast_natCast,share_const hν]
    exact (abs_le.mp (weigh_le hν hu (Nat.cast_nonneg _) (maxAbs_le _))).1
  simp only [floorTerm,he,↓reduceIte,Int.cast_mul,hp he,phase_eq]
  exact (weigh_anchor hν _ (fun s => (signPair (S.pin c) s:ℝ))).ge

theorem verified_check (r : S.Verified) : S.A.check r.q.r = true := by
  have h := r.proof
  simp only [audit,Bool.and_eq_true] at h
  exact h.1.1

theorem verified_lower {ν : ℂ} {u : ℕ → ℂ} (hν : ‖ν‖ = 1) (hp : S.Pinned ν u)
    (r : S.Verified) :
    (S.credit r.q:ℝ) ≤ S.score (Box.lift r.q.pt) ν u r.q.r := by
  have h := r.proof
  simp only [audit,Bool.and_eq_true,decide_eq_true_eq] at h
  have hh (s : Bool) : (S.credit r.q:ℝ) ≤ S.net r.q s := by
    cases s
    · exact_mod_cast h.2
    · exact_mod_cast h.1.2
  have h1 := share_mono ν hh
  rw [share_const hν] at h1
  refine h1.trans ?_
  have he :
      share ν (fun s => (S.net r.q s:ℝ)) =
        ∑ c ∈ range S.A.cols, share ν (fun s => (S.floorTerm r.q.r r.q.pt c s:ℝ)) -
          share ν (fun s => S.price r.q.r s) := by
    simp only [net,signedSum_eq,Int.cast_sub,Int.cast_sum,Int.cast_natCast,share,mul_sub,
      mul_sum,sum_add_distrib]
    ring
  rw [he,score]
  exact sub_le_sub (sum_le_sum (fun c hc => by
    obtain ⟨hu,hc'⟩ := hp c (mem_range.mp hc)
    rw [← collapse_eq]
    exact S.floor_le hν hu _ _ _ hc')) (le_refl _)

end Scheme
end MaxTerm513
end

noncomputable section
namespace MaxTerm513
open Filter Finset
open scoped Topology

open Packed Box

def peak (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => max (peak f n) (f n)

theorem peak_le (f : ℕ → ℕ) {i n : ℕ} (h : i < n) : f i ≤ peak f n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [peak]
    rcases (show i = n ∨ i < n by omega) with rfl|hl
    · exact le_max_right _ _
    · exact (ih hl).trans (le_max_left _ _)

def deltaBound (e L H : Point) (M : ℕ) (D : Point) : ℕ → ℕ
  | 0 => 0
  | i+1 =>
    let v := deltaBound e L H M D i
    let d := e i
    if d = 0 then v else
    (H i)^d * v + whole e H i * charge d (L i) (H i) M (D i)

theorem deltaBound_eq (e L H : Point) (M : ℕ) (D : Point) (n : ℕ) :
    deltaBound e L H M D n = Box.error e L H M D n := by
  induction n with
  | zero => rfl
  | succ i ih =>
    rw [deltaBound,Box.error]
    by_cases h : e i = 0
    · simp [h,charge,ih]
    simp [h,ih]

namespace Scheme
variable (S : Scheme)

def rawAt (t : ℕ → S.Verified) (k c v : ℕ) (s : Bool) := S.A.raw (t v).q.r s k c

def height (t : ℕ → S.Verified) (k c : ℕ) :=
  peak (fun v => maxAbs (S.rawAt t k c v)) (2^S.n)

def jump (t : ℕ → S.Verified) (k c i : ℕ) :=
  peak (fun v => if v.testBit i then 0 else
      maxAbs (fun s => S.rawAt t k c (shift i v) s - S.rawAt t k c v s)) (2^S.n)

def variation (L H : Point) (t : ℕ → S.Verified) (k c : ℕ) :=
  deltaBound (S.expo k c) L H (S.height t k c) (S.jump t k c) S.n

def loss (L H : Point) (t : ℕ → S.Verified) :=
  total (fun c => total (fun k => S.factor k c * S.variation L H t k c) 3) S.A.cols

def cell (L H : Point) (t : ℕ → S.Verified) :=
  every (fun v => every (fun i => decide ((t v).q.pt i = pick L H v i)) S.n &&
    decide (S.loss L H t < 8*S.credit (t v).q)) (2^S.n)

theorem jump_bound (t : ℕ → S.Verified) (k c i : ℕ) (hi : i < S.n)
    (v : ℕ) (hv : v < 2^S.n) (s : Bool) :
    |(S.rawAt t k c (shift i v) s:ℝ) - S.rawAt t k c v s| ≤ (S.jump t k c i:ℝ) := by
  have hh (u : ℕ) (hu : u < 2^S.n) (he : u.testBit i = false) :
      |(S.rawAt t k c (shift i u) s:ℝ) - S.rawAt t k c u s| ≤ (S.jump t k c i:ℝ) := by
    have h := peak_le (fun v => if v.testBit i then 0 else
      maxAbs (fun s => S.rawAt t k c (shift i v) s - S.rawAt t k c v s)) hu
    have heq : (if u.testBit i then 0 else
      maxAbs (fun s => S.rawAt t k c (shift i u) s - S.rawAt t k c u s)) =
      maxAbs (fun s => S.rawAt t k c (shift i u) s - S.rawAt t k c u s) := by simp [he]
    rw [heq] at h
    rw [← Int.cast_sub]
    exact (maxAbs_le (fun s => S.rawAt t k c (shift i u) s - S.rawAt t k c u s) s).trans
      (Nat.cast_le.mpr h)
  cases hb : v.testBit i with
  | false => exact hh v hv hb
  | true =>
    have ht : shift i v < 2^S.n := Nat.xor_lt_two_pow hv
      (pow_lt_pow_right₀ (by decide : 1 < (2:ℕ)) hi)
    have h := hh (shift i v) ht (by simp [shift,Nat.testBit_xor,hb])
    have he : shift i (shift i v) = v := by simp [shift]
    rwa [he,abs_sub_comm] at h

theorem interpolate_one {L H : Point} (t : ℕ → S.Verified) {ν u : ℂ} (hν : ‖ν‖ = 1)
    (hu : ‖u‖ ≤ 1) {p : Box.Vector} (hp : UnitVec p S.n)
    (h : ∀ i < S.n, L i ≤ H i) (k c : ℕ) :
    8*(mean p S.n (fun v =>
      (S.factor k c:ℝ)*(value (S.expo k c) (Box.lift (pick L H v)) S.n *
        weigh ν u (fun s => S.rawAt t k c v s))) -
      mean p S.n (fun v => (S.factor k c:ℝ)*(value (S.expo k c) (axis p L H) S.n *
        weigh ν u (fun s => S.rawAt t k c v s)))) ≤
      (S.factor k c:ℝ)*S.variation L H t k c := by
  let f v := weigh ν u (fun s => S.rawAt t k c v s)
  have hm (v : ℕ) (hv : v < 2^S.n) : |f v| ≤ (S.height t k c:ℝ) := by
    refine weigh_le hν hu (Nat.cast_nonneg _) fun s => ?_
    exact (maxAbs_le _ s).trans (Nat.cast_le.mpr (peak_le (fun v => maxAbs (S.rawAt t k c v)) hv))
  have hd (i : ℕ) (hi : i < S.n) (v : ℕ) (hv : v < 2^S.n) :
      |f (shift i v)-f v| ≤ (S.jump t k c i:ℝ) := by
    unfold f
    rw [← weigh_sub]
    exact weigh_le hν hu (Nat.cast_nonneg _) (S.jump_bound t k c i hi v hv)
  have he := interpolate hp h (S.expo k c) hm hd
  unfold sampled at he
  simp only [whole_value,f] at he
  rw [variation,deltaBound_eq,mean_mul,mean_mul,mean_mul,← mul_sub,mul_left_comm]
  exact mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)

theorem interpolate_all {L H : Point} (t : ℕ → S.Verified) {ν : ℂ} {u : ℕ → ℂ}
    (hν : ‖ν‖ = 1) (hu : S.Pinned ν u) {p : Box.Vector} (hp : UnitVec p S.n)
    (h : ∀ i < S.n, L i ≤ H i) :
    8*(mean p S.n (fun v => S.score (Box.lift (pick L H v)) ν u (t v).q.r) -
      mean p S.n (fun v => S.score (axis p L H) ν u (t v).q.r)) ≤ S.loss L H t := by
  unfold score loss
  rw [mean_sub,mean_sub,sub_sub_sub_cancel_right]
  simp only [mean_sum,← sum_sub_distrib,mul_sum,total_eq,Nat.cast_sum,Nat.cast_mul]
  refine sum_le_sum fun c hc => sum_le_sum fun k _ => ?_
  exact S.interpolate_one t hν (hu c (mem_range.mp hc)).1 hp h k c

theorem exclude (hs : S.Sound) {z : Box.Vector} {ν : ℂ} (hν : ‖ν‖ = 1)
    {F : ℕ → ℕ → ℤ → ℂ} {u : ℕ → ℂ} (hf : S.Samples z F u) (hu : S.Pinned ν u)
    {L H : Point} (t : ℕ → S.Verified) (ha : S.cell L H t = true)
    {p : Box.Vector} (hp : UnitVec p S.n) (h : ∀ i < S.n, L i ≤ H i)
    (he : ∀ i < S.n, axis p L H i = enlarge z i) : False := by
  have same (X Y : Box.Vector) (hh : ∀ i < S.n, X i = Y i) (r : Record) :
      S.score X ν u r = S.score Y ν u r := by
    have heq (e : Point) : value e X S.n = value e Y S.n :=
      prod_congr rfl fun i hi => by rw [hh i (mem_range.mp hi)]
    simp only [score,heq]
  have h1 (v : ℕ) (_ : v < 2^S.n) : S.score (axis p L H) ν u (t v).q.r ≤ 0 := by
    rw [same _ _ he]
    exact S.score_nonpos hs hν hf (S.verified_check _)
  have h2 (v : ℕ) (hv : v < 2^S.n) :
      (S.loss L H t:ℝ)/8 < S.score (Box.lift (pick L H v)) ν u (t v).q.r := by
    have hh := every_use ha v hv
    rw [Bool.and_eq_true,decide_eq_true_eq] at hh
    have hx (i : ℕ) (hi : i < S.n) :
        Box.lift (pick L H v) i = Box.lift (t v).q.pt i := by
      have hr := every_use hh.1 i hi
      rw [decide_eq_true_eq] at hr
      rw [Box.lift,Box.lift,hr]
    rw [same _ _ hx]
    refine lt_of_lt_of_le ?_ (S.verified_lower hν hu _)
    rw [div_lt_iff₀ (by norm_num : (0:ℝ) < 8),mul_comm]
    exact_mod_cast hh.2
  have h3 := mean_strict hp h2
  have h4 := mean_le hp h1
  rw [mean_const] at h4
  linarith only [h3,h4,S.interpolate_all t hν hu hp h]

end Scheme
end MaxTerm513
end

noncomputable section
namespace MaxTerm513
open Filter Finset
open scoped Topology

open Box Packed

def linePin (j₀ : ℕ) (n₀ : ℤ) (j : ℕ) (n : ℤ) : ℕ :=
  if (j = 0 ∧ (n = 0 ∨ n = 1)) ∨ (j = 1 ∧ n = 0) then 1
  else if j = j₀ ∧ n = n₀ then (if j₀ = 2 then 1 else 2) else 0

def degrees (a b : ℕ) : Point := fun i => if i = 0 then a else b
def multi (a b t g : ℕ) : Point :=
  fun i => if i = 0 then a else if i = 1 then b else if i = 2 then t else g

def position (h r j : ℕ) (n : ℤ) :=
  (h:ℤ)*n + (if j = 0 then 0 else if j = 1 then -(r:ℤ) else 2*h)

def rows (h : ℕ) (k : ℕ) (w : ℤ) :=
  degrees (if k = 0 then w.toNat else (-w).toNat)
    (if k = 2 then ((h:ℤ)-w).toNat else (w-h).toNat)

def joint (k j : ℕ) (n : ℤ) : Point :=
  if j = 0 then
    let a := if k = 0 then n.toNat else (-n).toNat
    let b := if k = 2 then (1-n).toNat else (n-1).toNat
    multi (2*a) b a b
  else if n ≤ 0 then
    if k = 0 then multi 0 0 0 0
    else if k = 1 then multi (1-2*n).toNat 0 (-n).toNat 0
    else multi (1-2*n).toNat (1-n).toNat (-n).toNat (2-n).toNat
  else if n = 1 then
    if k = 0 then multi 1 0 1 0
    else if k = 1 then multi 0 0 0 0
    else multi 0 0 0 1
  else if k = 0 then multi (2*n-1).toNat (n-1).toNat n.toNat (n-2).toNat
  else if k = 1 then multi 0 (n-1).toNat 0 (n-2).toNat
  else multi 0 0 0 0

def model (A : Grid) (U : Taper) (d : ℕ) (E : ℕ → ℕ → ℤ → Point)
    (j₀ : ℕ) (n₀ : ℤ) : Scheme where
  A := A
  U := U
  n := d
  expo k c := E k (c / A.m) (A.freq (c % A.m))
  pin c := linePin j₀ n₀ (c / A.m) (A.freq (c % A.m))

def regular (A : Grid) (U : Taper) (h r j₀ : ℕ) (n₀ : ℤ) :=
  model A U 2 (fun k j n => rows h k (position h r j n)) j₀ n₀

def jointly (A : Grid) (U : Taper) := model A U 4 joint 1 2

def coords (a b : ℕ) := degrees a b

def squareData {α : Type} (a b c d : α) (v : ℕ) : α :=
  if v < 2 then if v = 0 then a else b else if v = 2 then c else d

def cubeData {α : Type} (a b c d : ℕ → α) (v : ℕ) : α :=
  squareData a b c d (v/4) (v % 4)

end MaxTerm513
end

noncomputable section
namespace MaxTerm513.Box
open Filter Finset
open scoped Topology

def Contains (L H : Point) (n : ℕ) (z : Vector) :=
  ∀ i < n, (L i:ℝ) ≤ Scheme.enlarge z i ∧ Scheme.enlarge z i ≤ (H i:ℝ) ∧
    (H i < baseD → Scheme.enlarge z i < (H i:ℝ))

def startP : Point := fun _ => 0
def endP : Point := fun _ => baseD
def cutAt (L H : Point) (j : ℕ) := (L j+H j)/2
def cutP (V : Point) (j a : ℕ) : Point := fun i => if i = j then a else V i

theorem start_mem {n : ℕ} {z : Vector} (h : UnitVec z n) : Contains startP endP n z := by
  intro i hi
  obtain ⟨hl,hh⟩ := h i hi
  simp only [startP,endP,Scheme.enlarge,Nat.cast_zero,lt_self_iff_false,false_implies,and_true]
  exact ⟨mul_nonneg (Nat.cast_nonneg _) hl, mul_le_of_le_one_right (Nat.cast_nonneg _) hh⟩

theorem Contains.split {L H : Point} {n : ℕ} {z : Vector} (h : Contains L H n z)
    (j a : ℕ) : Contains L (cutP H j a) n z ∨ Contains (cutP L j a) H n z := by
  by_cases hh : Scheme.enlarge z j < (a:ℝ)
  · left
    intro i hi
    by_cases he : i = j
    · subst i
      simp only [cutP,↓reduceIte]
      exact ⟨(h j hi).1,hh.le,fun _ => hh⟩
    simpa only [cutP,he,↓reduceIte] using h i hi
  right
  intro i hi
  by_cases he : i = j
  · subst i
    simp only [cutP,↓reduceIte]
    exact ⟨le_of_not_gt hh,(h j hi).2⟩
  simpa only [cutP,he,↓reduceIte] using h i hi

theorem Contains.lerp {L H : Point} {n : ℕ} {z : Vector} (h : Contains L H n z) :
    (∀ i < n, L i ≤ H i) ∧
    ∃ p : Vector, UnitVec p n ∧ ∀ i < n, axis p L H i = Scheme.enlarge z i := by
  refine ⟨fun i hi => Nat.cast_le.mp ((h i hi).1.trans (h i hi).2.1),?_⟩
  let p i := (Scheme.enlarge z i-L i)/(H i-L i : ℝ)
  have hh (i : ℕ) (hi : i < n) :
      0 ≤ p i ∧ p i ≤ 1 ∧ axis p L H i = Scheme.enlarge z i := by
    obtain ⟨h1,h2,_⟩ := h i hi
    rcases (h1.trans h2).eq_or_lt with he|hlt
    · have he' := le_antisymm h1 (h2.trans he.ge)
      simp [axis,mix,p,← he,← he']
    have hu : (0:ℝ) < H i-L i := sub_pos.mpr hlt
    refine ⟨div_nonneg (sub_nonneg.mpr h1) hu.le,
      (div_le_one hu).mpr (by linarith),?_⟩
    have he : p i*((H i:ℝ)-L i) = Scheme.enlarge z i-L i := div_mul_cancel₀ _ hu.ne'
    unfold axis mix
    linarith only [he]
  exact ⟨p,fun i hi => ⟨(hh i hi).1,(hh i hi).2.1⟩,fun i hi => (hh i hi).2.2⟩

structure Domain where
  a : ℕ
  b : ℕ
  ordered : Bool
  linked : Bool

def Link (z : Vector) := z 1 < z 3 ∧ (z 2 ≤ z 0 ∨ z 3^2 ≤ z 1) ∧
  (z 0 ≤ z 2 ∨ z 1 ≤ z 3^2)

def Domain.Allows (B : Domain) (z : Vector) :=
  z 0^B.a + z 1^B.b ≤ c₀^2-2 ∧ (B.ordered = true → z 0 ≤ z 1) ∧
    (B.linked = true → Link z)

def Domain.light (B : Domain) (L : Point) :=
  decide (9215*baseD^(B.a+B.b) <
    10000*(L 0^B.a*baseD^B.b + L 1^B.b*baseD^B.a))

def Domain.before (B : Domain) (L H : Point) :=
  B.ordered && decide (H 1 ≤ L 0 ∧ H 1 < baseD)

def Domain.far (B : Domain) (L H : Point) :=
  B.linked && decide (H 3 ≤ L 1 ∨ (H 0 < L 2 ∧ baseD*H 1 < L 3^2) ∨
    (H 2 < L 0 ∧ H 3^2 < baseD*L 1))

def Domain.omit (B : Domain) (n : ℕ) (L H : Point) :=
  decide (2 ≤ n) && (B.light L || B.before L H || (decide (4 ≤ n) && B.far L H))

theorem Domain.impossible {B : Domain} {z : Vector} (hz : B.Allows z) {L : Point}
    (h0 : (L 0:ℝ) ≤ Scheme.enlarge z 0) (h1 : (L 1:ℝ) ≤ Scheme.enlarge z 1)
    (h : B.light L = true) : False := by
  rw [light,decide_eq_true_eq] at h
  have hh : (9215:ℝ)*baseD^(B.a+B.b) <
      10000*((L 0:ℝ)^B.a*baseD^B.b + (L 1:ℝ)^B.b*baseD^B.a) := by exact_mod_cast h
  have hd : 0 < (baseD:ℝ) := by norm_num [baseD]
  have hu := add_le_add
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) h0 B.a)
      (pow_nonneg hd.le B.b))
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) h1 B.b)
      (pow_nonneg hd.le B.a))
  have hv : z 0^B.a + z 1^B.b ≤ 9215/10000 := hz.1.trans (by norm_num [c₀])
  have he := hh.trans_le (mul_le_mul_of_nonneg_left hu (by norm_num))
  simp only [Scheme.enlarge,mul_pow,pow_add] at he
  linarith only [he,mul_le_mul_of_nonneg_right hv (mul_nonneg
    (pow_nonneg hd.le B.a) (pow_nonneg hd.le B.b))]

theorem Domain.no_far {B : Domain} {z : Vector} (hz : B.Allows z)
    {L H : Point} {n : ℕ} (hm : Contains L H n z) (hn : 4 ≤ n)
    (h : B.far L H = true) : False := by
  simp only [far,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨hg,ht,hu⟩ := hz.2.2 h.1
  have hd : (0:ℝ) < baseD := by norm_num [baseD]
  have hh (i : ℕ) (hi : i < 4) := hm i (by omega)
  have cmp {i j : ℕ} (hi : i < 4) (hj : j < 4) (ha : H i < L j) : z i < z j :=
    lt_of_mul_lt_mul_left (((hh i hi).2.1.trans_lt (Nat.cast_lt.mpr ha)).trans_le
      (hh j hj).1) hd.le
  rcases h.2 with ha|⟨ha,hb⟩|⟨ha,hb⟩
  · have hle := ((hh 3 (by decide)).2.1.trans (Nat.cast_le.mpr ha)).trans (hh 1 (by decide)).1
    exact hg.not_ge (le_of_mul_le_mul_left hle hd)
  · have hle := ht.resolve_left (cmp (by decide) (by decide) ha).not_ge
    have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) (hh 3 (by decide)).1 2
    have hgt : (baseD:ℝ)*H 1 < (L 3:ℝ)^2 := by exact_mod_cast hb
    rw [Scheme.enlarge,mul_pow] at hsq
    exact hgt.not_ge (hsq.trans ((mul_le_mul_of_nonneg_left hle (sq_nonneg _)).trans
      (by rw [sq,mul_assoc]; exact mul_le_mul_of_nonneg_left (hh 1 (by decide)).2.1 hd.le)))
  · have hle := hu.resolve_left (cmp (by decide) (by decide) ha).not_ge
    have hsq := pow_le_pow_left₀ ((Nat.cast_nonneg _).trans (hh 3 (by decide)).1)
      (hh 3 (by decide)).2.1 2
    have hgt : (H 3:ℝ)^2 < (baseD:ℝ)*L 1 := by exact_mod_cast hb
    rw [Scheme.enlarge,mul_pow] at hsq
    exact hgt.not_ge ((mul_le_mul_of_nonneg_left (hh 1 (by decide)).1 hd.le).trans
      (by rw [Scheme.enlarge,← mul_assoc,← sq]; exact
        (mul_le_mul_of_nonneg_left hle (sq_nonneg _)).trans hsq))

theorem Domain.retain {B : Domain} {z : Vector} (hz : B.Allows z)
    {L H : Point} {n : ℕ} (hm : Contains L H n z) (h : B.omit n L H = true) : False := by
  simp only [Domain.omit,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
  rcases h with ⟨hn,(hl|ho)|⟨ha,hf⟩⟩
  · exact impossible hz (hm 0 (by omega)).1 (hm 1 (by omega)).1 hl
  · simp only [before,Bool.and_eq_true,decide_eq_true_eq] at ho
    have he := (hm 1 (by omega)).2.2 ho.2.2
    have hf := ((he.trans_le (Nat.cast_le.mpr ho.2.1)).trans_le (hm 0 (by omega)).1)
    exact hf.not_ge (mul_le_mul_of_nonneg_left (hz.2.1 ho.1) (Nat.cast_nonneg _))
  exact no_far hz hm ha hf

end MaxTerm513.Box
end

noncomputable section
namespace MaxTerm513
open Filter Finset
open scoped Topology

open Box

inductive Subdivision (S : Scheme) where
  | discard
  | fork (j : ℕ) (a b : Subdivision S)
  | box (L H : Point) (t : ℕ → S.Verified) (h : S.cell L H t = true)

namespace Subdivision
variable {S : Scheme} (B : Domain)

def covers : Subdivision S → Point → Point → Bool
  | discard, L, H => B.omit S.n L H
  | fork j a b, L, H =>
    let m := cutAt L H j
    covers a L (cutP H j m) && covers b (cutP L j m) H
  | box L' H' _ _, L, H =>
    every (fun i => decide (L' i = L i ∧ H' i = H i)) S.n

theorem blocked (hs : S.Sound) {z : Box.Vector} (hz : B.Allows z)
    {ν : ℂ} (hν : ‖ν‖ = 1) {F : ℕ → ℕ → ℤ → ℂ} {u : ℕ → ℂ}
    (hf : S.Samples z F u) (hu : S.Pinned ν u) (T : Subdivision S)
    {L H : Point} (hm : Contains L H S.n z) (ht : T.covers B L H = true) : False := by
  induction T generalizing L H with
  | discard => exact Domain.retain hz hm ht
  | fork j a b h1 h2 =>
    simp only [covers,Bool.and_eq_true] at ht
    rcases hm.split j (cutAt L H j) with he|he
    · exact h1 he ht.1
    exact h2 he ht.2
  | box L' H' t h =>
    rw [covers] at ht
    have hm' : Contains L' H' S.n z := by
      intro i hi
      have he := every_use ht i hi
      rw [decide_eq_true_eq] at he
      rw [he.1,he.2]
      exact hm i hi
    obtain ⟨h1,p,hp,he⟩ := hm'.lerp
    exact S.exclude hs hν hf hu t h hp h1 he

end Subdivision

def Scheme.RuledOut (S : Scheme) (B : Domain) :=
  ∀ {z : Box.Vector}, UnitVec z S.n → B.Allows z →
    ∀ {ν : ℂ}, ‖ν‖ = 1 → ∀ {F : ℕ → ℕ → ℤ → ℂ} {u : ℕ → ℂ},
    S.Samples z F u → S.Pinned ν u → False

theorem proveDomain {S : Scheme} {B : Domain} (hs : S.Sound) (T : Subdivision S)
    (h : T.covers B startP endP = true) : S.RuledOut B := by
  intro z h1 h2 ν h3 F u h4 h5
  exact T.blocked B hs h2 h3 h4 h5 (start_mem h1) h

def domainS : Domain := ⟨2,2,true,false⟩
def domainD : Domain := ⟨2,2,false,false⟩
def domainT : Domain := ⟨4,6,false,false⟩
def domainO : Domain := ⟨2,4,false,false⟩
def domainJR : Domain := ⟨2,2,false,true⟩

end MaxTerm513
end
