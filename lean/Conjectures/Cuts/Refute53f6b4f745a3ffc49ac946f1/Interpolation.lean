import Conjectures.Cuts.Refute53f6b4f745a3ffc49ac946f1.Duality
import Conjectures.Cuts.Refute53f6b4f745a3ffc49ac946f1.UnitCircle

/-!
At each vertex, average a finite test over roots of unity. This
reads selected coefficients without aliasing. For intermediate radii
we interpolate the tests. The chord estimate bounds the second-order
error of each radial monomial on an interval.
-/

noncomputable section
namespace MaxTerm513
open Filter Finset
open scoped Topology

open scoped ComplexConjugate

theorem Window.moment (W : Window) (v : ℤ → ℂ) {N : ℕ} {w : ℂ} (hN : 0 < N)
    (hw : IsPrimitiveRoot w N) (a : ℤ) (ha : a ∈ W.span)
    (hd : ∀ i ∈ W.span, (i-a).natAbs < N) :
    ∑ l ∈ range N, W.view v (w^l)*conj ((w^l)^a) =
      (N:ℂ)*(W.corr a*v a) := by
  have he (i : ℤ) (hi : i ∈ W.span) :
      ∑ l ∈ range N, (W.corr i:ℂ) * (w^l)^i * v i * conj ((w^l)^a) =
        if i = a then (N:ℂ)*(W.corr a*v a) else 0 := by
    have hu (l : ℕ) : ‖w^l‖ = 1 := by rw [norm_pow,hw.norm'_eq_one hN.ne',one_pow]
    have term (l : ℕ) :
        (W.corr i:ℂ) * (w^l)^i * v i * conj ((w^l)^a) =
          (W.corr i*v i)*((w^l)^(i-a)) := by
      rw [map_zpow₀,unit_conj (hu l),inv_zpow,zpow_sub₀ (unit_ne (hu l))]
      ring
    have h := avg_char hw hN (hd i hi)
    rw [avg,div_eq_iff (by exact_mod_cast hN.ne' : (N:ℂ) ≠ 0)] at h
    simp only [term,← mul_sum,h,sub_eq_zero]
    split
    · subst i; ring
    · ring
  simp only [view,sum_mul]
  rw [sum_comm,sum_congr rfl he]
  simp [ha]

theorem sum_mirror {N : ℕ} (hN : 0 < N) (f : ℕ → ℝ) :
    ∑ l ∈ range N, f (if l = 0 then 0 else N-l) = ∑ l ∈ range N, f l := by
  let b (l : ℕ) := if l = 0 then 0 else N-l
  have hmem (l : ℕ) (hl : l ∈ range N) : b l ∈ range N := by
    rw [mem_range] at *
    unfold b
    split <;> omega
  have hi (l : ℕ) (hl : l ∈ range N) : b (b l) = l := by
    rw [mem_range] at hl
    unfold b
    split_ifs <;> omega
  exact sum_bij' (fun l _ => b l) (fun l _ => b l) hmem hmem hi hi (by intros; rfl)

theorem sum_half {N : ℕ} (hN : 0 < N) (f g : ℕ → ℝ)
    (h : ∀ l ≤ N/2, f l + f (if l = 0 then 0 else N-l) ≤ 2 * g l) :
    ∑ l ∈ range N, f l ≤ ∑ l ∈ range N, g (min l (N-l)) := by
  have he (l : ℕ) (hl : l ∈ range N) :
      f l + f (if l = 0 then 0 else N-l) ≤ 2*g (min l (N-l)) := by
    rw [mem_range] at hl
    by_cases ha : l ≤ N/2
    · rw [min_eq_left (by omega)]
      exact h l ha
    rw [min_eq_right (by omega),ite_eq_right (by omega),add_comm]
    have hb := h (N-l) (by omega)
    rwa [ite_eq_right (by omega),show N-(N-l)=l by omega] at hb
  have ht := sum_le_sum he
  rw [sum_add_distrib,sum_mirror hN,← mul_sum] at ht
  linarith only [ht]

namespace Packed.Grid
variable (A : Grid)

def freq (i : ℕ) := (i:ℤ)-A.K

def exactWave (x : Record) (k : ℕ) (z : ℂ) (s : Bool) (j : ℕ) : ℂ :=
  ∑ i ∈ range A.m, (A.amp x s k j i:ℂ) * ((2:ℂ)^34*z^(A.freq i))

def tol : ℝ := (A.m:ℝ)*((2:ℝ)^24*2)

theorem amp_bound (x : Record) (s : Bool) (k j i : ℕ) : |A.amp x s k j i| ≤ 2^24 := by
  have hn : A.readAmp x s k j i < 2^25 := by
    unfold readAmp
    split
    · exact readWord_lt _ _ _
    · decide
  have hl : (A.readAmp x s k j i:ℝ) < (2:ℝ)^25 := by exact_mod_cast hn
  unfold amp
  exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) (A.readAmp x s k j i)],by linarith⟩

theorem precision (x : Record) (s : Bool) (k j l : ℕ) {z : ℂ}
    (h : ∀ i < A.m, ‖A.trig i l - (2:ℂ)^34*z^(A.freq i)‖ ≤ 2) :
    ‖A.exactWave x k z s j - A.wave x k l s j‖ ≤ A.tol := by
  rw [norm_sub_rev,wave,exactWave,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  rw [show A.tol = ∑ _i ∈ range A.m, (2:ℝ)^24*2 by rw [sum_const,card_range,nsmul_eq_mul,tol]]
  refine sum_le_sum fun i hi => ?_
  rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul (A.amp_bound _ _ _ _ _) (h i (mem_range.mp hi)) (norm_nonneg _) (by positivity)

theorem exact_conj (x : Record) (s : Bool) (k j : ℕ) (z : ℂ) :
    A.exactWave x k (conj z) s j = conj (A.exactWave x k z s j) := by
  simp [exactWave,map_zpow₀,map_ofNat]

def volume (x : Record) (k : ℕ) (s : Bool) :=
  ∑ l ∈ range A.N, (A.price x s k (min l (A.N-l)) + 6*A.tol)

def pay (W : Window) (F : ℕ → ℤ → ℂ) (ν : ℂ) (x : Record) (k : ℕ) (z : ℂ) :=
  channelPair (W.view (F 0) z) (W.view (F 1) z) (W.view (F 2) z) ν
    (A.exactWave x k z)

theorem pay_le {C : ℝ} (hC : 0 ≤ C) {ν : ℂ} (hν : ‖ν‖ = 1)
    (W : Window) {F : ℕ → ℤ → ℂ} (hf : Fits (A.h/5) C (F 0) (F 1) (F 2))
    {x : Record} (hc : A.check x = true) (hN : 0 < A.N)
    (hs : A.N / 2 = A.N / 32 * 16) {k : ℕ} (hk : k < 3) {w : ℂ}
    (hw : IsPrimitiveRoot w A.N) (ht : ∀ i < A.m, ∀ l ≤ A.N/2,
    ‖A.trig i l - (2:ℂ)^34*(w^l)^(A.freq i)‖ ≤ 2) :
    ∑ l ∈ range A.N, A.pay W F ν x k (w^l) ≤ C*share ν (A.volume x k) := by
  have he (l : ℕ) (hl : l ≤ A.N/2) :
      w ^ (if l = 0 then 0 else A.N-l) = conj (w^l) := by
    split
    · subst l; simp
    have hu : ‖w^l‖ = 1 := by rw [norm_pow,hw.norm'_eq_one hN.ne',one_pow]
    rw [unit_conj hu]
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_add,show A.N-l+l=A.N by omega,hw.pow_eq_one]
  have hu (z : ℂ) (hz : ‖z‖ = 1) := hf W z hz
  unfold volume
  rw [← share_sum ν _ (fun l s => A.price x s k (min l (A.N-l)) + 6*A.tol),mul_sum]
  refine sum_half hN (fun l => A.pay W F ν x k (w^l))
    (fun l => C*share ν (fun s => A.price x s k l + 6*A.tol)) ?_
  intro l hl
  have hz : ‖w^l‖ = 1 := by rw [norm_pow,hw.norm'_eq_one hN.ne',one_pow]
  have hh (s : Bool) (j : ℕ) := A.precision x s k j l (z := w^l) (fun i hi => ht i hi l hl)
  rw [he l hl,← mul_assoc,show share ν (fun s => A.price x s k l + 6*A.tol) =
    share ν (fun s => A.price x s k l) + 6*A.tol by
      simp only [share]; linear_combination 6*A.tol * (part_sum hν)]
  refine Prices.stable hν hC (A.check_ok hs hc hk hl) (hu _ hz)
    (hu _ (by rw [RCLike.norm_conj,hz])) hh ?_
  intro s j
  rw [exact_conj,← map_sub,RCLike.norm_conj]
  exact hh s j

end Packed.Grid
end MaxTerm513
end

noncomputable section
namespace MaxTerm513
open Filter Finset
open scoped Topology

open scoped ComplexConjugate

def weigh (ν u : ℂ) (T : Bool → ℝ) := (u*conj (blend ν (fun s => T s))).re

theorem weigh_mul (ν u : ℂ) (T : Bool → ℝ) (a : ℝ) :
    weigh ν u (fun s => a*T s) = a*weigh ν u T := by
  unfold weigh
  rw [← Complex.re_ofReal_mul]
  congr 1
  simp only [blend,Complex.ofReal_mul,map_add,map_mul,Complex.conj_ofReal]
  ring

theorem weigh_factor (ν u : ℂ) (T : Bool → ℝ) (a : ℝ) :
    weigh ν (a*u) T = a*weigh ν u T := by
  rw [weigh,mul_assoc,Complex.re_ofReal_mul,weigh]

theorem weigh_sum (ν u : ℂ) {ι : Type} (I : Finset ι) (T : ι → Bool → ℝ) :
    weigh ν u (fun s => ∑ i ∈ I, T i s) = ∑ i ∈ I, weigh ν u (T i) := by
  simp only [weigh,blend,Complex.ofReal_sum,mul_sum,← sum_add_distrib,map_sum,Complex.re_sum]

theorem weigh_sub (ν u : ℂ) (T U : Bool → ℝ) :
    weigh ν u (fun s => T s-U s) = weigh ν u T-weigh ν u U := by
  simp only [weigh,blend,Complex.ofReal_sub,mul_sub,sub_add_sub_comm,map_sub,Complex.sub_re]

theorem weigh_bound {ν u : ℂ} (hν : ‖ν‖ = 1) (hu : ‖u‖ ≤ 1) (T : Bool → ℝ) :
    |weigh ν u T|^2 ≤ share ν (fun s => (T s)^2) := by
  rw [← blend_real hν]
  apply pow_le_pow_left₀ (abs_nonneg _)
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul,RCLike.norm_conj]
  exact mul_le_of_le_one_left (norm_nonneg _) hu

theorem weigh_anchor {ν : ℂ} (hν : ‖ν‖ = 1) (T U : Bool → ℝ) :
    weigh ν (blend ν (fun s => U s)) T = share ν (fun s => T s * U s) := by
  have e := congrArg Complex.re (blend_mul hν (fun s => (T s:ℂ)) (fun s => (U s:ℂ)))
  have he (x : Bool → ℝ) : connect (fun s => (x s:ℂ)) = (fun s => (x s:ℂ)) := by
    funext s; simp [connect]
  simp only [he,Complex.add_re,Complex.conj_re,Complex.conj_ofReal,
    Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.re_ofNat,
    Complex.im_ofNat] at e
  rw [weigh,mul_comm]
  simp only [share,Complex.mul_re,Complex.conj_re]
  linarith only [e]

theorem sum_flat (f : ℕ → ℕ → ℝ) (d m : ℕ) (hm : 0 < m) :
    ∑ c ∈ range (m*d), f (c/m) (c % m) = ∑ j ∈ range d, ∑ i ∈ range m, f j i := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.mul_succ,sum_range_add,ih,sum_range_succ]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    simp [Nat.mul_add_div hm,Nat.div_eq_of_lt (mem_range.mp hi),
      Nat.mod_eq_of_lt (mem_range.mp hi)]

namespace Packed.Grid
variable (A : Grid)

def Covered (W : Window) :=
  ∀ i < A.m, A.freq i ∈ W.span ∧ ∀ b ∈ W.span, (b-A.freq i).natAbs < A.N

def cols := A.m*A.d

def entry (F : ℕ → ℤ → ℂ) (c : ℕ) := F (c / A.m) (A.freq (c % A.m))

def coeff (W : Window) (x : Record) (k c : ℕ) (s : Bool) :=
  W.corr (A.freq (c % A.m)) * A.amp x s k (c / A.m) (c % A.m)

theorem eval_wave (x : Record) (ν : ℂ) (k j : ℕ) (z : ℂ) :
    blend ν (fun s => A.exactWave x k z s j) =
      ∑ i ∈ range A.m, blend ν (fun s => A.amp x s k j i) * ((2:ℂ)^34*z^(A.freq i)) := by
  simp only [blend,exactWave,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  ring

theorem pay_component {W : Window} (hc : A.Covered W) {w : ℂ} (hN : 0 < A.N)
    (hw : IsPrimitiveRoot w A.N) (x : Record) (ν : ℂ) (k j : ℕ) (F : ℕ → ℤ → ℂ) :
    ∑ l ∈ range A.N, (W.view (F j) (w^l) *
        conj (blend ν (fun s => A.exactWave x k (w^l) s j))).re =
    A.N*(2:ℝ)^34 * ∑ i ∈ range A.m, weigh ν (F j (A.freq i))
      (fun s => W.corr (A.freq i) * A.amp x s k j i) := by
  simp only [eval_wave,map_sum,mul_sum,Complex.re_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  obtain ⟨hm,hd⟩ := hc i (mem_range.mp hi)
  have h := W.moment (F j) hN hw (A.freq i) hm hd
  let t := blend ν (fun s => A.amp x s k j i)
  have he (l : ℕ) :
      W.view (F j) (w^l) * conj (blend ν (fun s => A.amp x s k j i) * ((2:ℂ)^34*(w^l)^(A.freq i))) =
        (conj t * (2:ℂ)^34) * (W.view (F j) (w^l)*conj ((w^l)^(A.freq i))) := by
    dsimp [t]
    rw [map_mul,map_mul,map_pow,map_ofNat]
    ring
  rw [← Complex.re_sum]
  simp only [he,← mul_sum,h]
  rw [weigh_mul]
  unfold weigh
  rw [← Complex.re_ofReal_mul,← Complex.re_ofReal_mul]
  apply congrArg Complex.re
  push_cast
  dsimp [t]
  ring

theorem exact_pay {W : Window} (hc : A.Covered W) {w : ℂ} (hN : 0 < A.N)
    (hw : IsPrimitiveRoot w A.N) (hd : A.d ≤ 3) (x : Record) (ν : ℂ)
    (k : ℕ) (F : ℕ → ℤ → ℂ) :
    ∑ l ∈ range A.N, A.pay W F ν x k (w^l) =
    A.N*(2:ℝ)^34 * ∑ c ∈ range A.cols, weigh ν (A.entry F c) (A.coeff W x k c) := by
  let f (j i : ℕ) := weigh ν (F j (A.freq i))
      (fun s => W.corr (A.freq i) * A.amp x s k j i)
  have hh : ∑ j ∈ range A.d, ∑ i ∈ range A.m, f j i =
      ∑ j ∈ range 3, ∑ i ∈ range A.m, f j i := by
    refine sum_subset (range_mono hd) ?_
    intro j _ hj
    simp only [mem_range] at hj
    refine sum_eq_zero fun i _ => ?_
    norm_num [f,amp,readAmp,hj,weigh,blend]
  have he : ∑ c ∈ range A.cols, weigh ν (A.entry F c) (A.coeff W x k c) =
      ∑ j ∈ range A.d, ∑ i ∈ range A.m, f j i :=
    sum_flat f A.d A.m (by unfold m; omega)
  rw [he,hh,mul_sum]
  have hp (j : ℕ) := (A.pay_component hc hN hw x ν k j F).symm
  simp only [f,hp,← sum_comm (s := range A.N) (t := range 3)]
  refine sum_congr rfl fun l _ => ?_
  simp only [pay,channelPair,pair,Complex.add_re,sum_range_succ,sum_range_zero,zero_add]

theorem dual {C : ℝ} (hC : 0 ≤ C) {ν : ℂ} (hν : ‖ν‖ = 1)
    {W : Window} (hc : A.Covered W) (ha : A.Ready)
    (hN : 0 < A.N) (hs : A.N / 2 = A.N / 32 * 16) (hd : A.d ≤ 3)
    {F : ℕ → ℤ → ℂ} (hf : Fits (A.h/5) C (F 0) (F 1) (F 2))
    {x : Record} (hx : A.check x = true) {k : ℕ} (hk : k < 3) :
    A.N*(2:ℝ)^34 * ∑ c ∈ range A.cols, weigh ν (A.entry F c) (A.coeff W x k c) ≤
    C*share ν (A.volume x k) := by
  obtain ⟨w,hw,ht⟩ := ha
  rw [← A.exact_pay hc hN hw hd]
  exact A.pay_le hC hν W hf hx hN hs hk hw ht

end Packed.Grid
end MaxTerm513
end

noncomputable section
namespace MaxTerm513
open Filter Finset
open scoped Topology

def total (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => total f n + f n

def signedSum (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => signedSum f n + f n

theorem total_eq (f : ℕ → ℕ) (n : ℕ) :
    total f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total,ih,sum_range_succ]

theorem signedSum_eq (f : ℕ → ℤ) (n : ℕ) :
    signedSum f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [signedSum]
  | succ n ih => rw [signedSum,ih,sum_range_succ]

structure Taper where
  M : ℕ
  values : ℕ
  size : ℕ
  weights : ℕ

namespace Taper
open Packed
variable (U : Taper)

def sample (j : ℕ) := readWord 21 U.values j
def auto (n : ℤ) := total (fun j =>
  let k := n+j
  if 0 ≤ k ∧ k < (U.M:ℤ) then U.sample k.toNat * U.sample j else 0) U.M
def gam (i : ℕ) := readWord 52 U.weights i
def base := (range U.M).image (fun j : ℕ => (j:ℤ))
def value (j : ℤ) := (U.sample j.toNat : ℝ)

theorem mem (j : ℤ) : j ∈ U.base ↔ 0 ≤ j ∧ j < (U.M:ℤ) := by
  simp only [base,mem_image,mem_range]
  exact ⟨by rintro ⟨i,h,rfl⟩; omega, fun h => ⟨j.toNat,by omega,by omega⟩⟩

theorem auto_eq (n : ℤ) :
    (U.auto n:ℝ) = ∑ j ∈ U.base,
      if n+j ∈ U.base then U.value (n+j)*U.value j else 0 := by
  rw [auto,total_eq,base,sum_image (by
    intro i _ j _ h
    exact Int.ofNat_inj.mp h),Nat.cast_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← base]
  simp [value,U.mem]

theorem energy_eq : (U.auto 0:ℝ) = ∑ j ∈ U.base, U.value j ^ 2 := by
  rw [auto_eq]
  refine sum_congr rfl fun j hj => ?_
  simp [hj,sq]

def frame (h : 0 < U.auto 0) : Window where
  base := U.base
  u := U.value
  pos := by rw [← energy_eq]; exact_mod_cast h
  span := Icc (-(U.M:ℤ)) (U.M:ℤ)
  diff := by
    intro i hi j hj
    rw [U.mem] at hi hj
    rw [mem_Icc]
    omega

def validated (A : Grid) :=
  decide (0 < U.size ∧ U.size = U.auto 0) &&
    every (fun i => decide (U.gam i = U.auto (A.freq i))) A.m

theorem valid {A : Grid} (h : U.validated A = true) (hm : A.K+1 ≤ U.M)
    (hn : U.M+A.K+1 < A.N) :
    0 < U.size ∧ ∃ W : Window, A.Covered W ∧
      ∀ i < A.m, (U.gam i:ℝ) = U.size*W.corr (A.freq i) := by
  simp only [validated,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hp,he⟩,hc⟩ := h
  have hs : 0 < U.auto 0 := he ▸ hp
  let W := U.frame hs
  refine ⟨hp,W,?_,?_⟩
  · intro i hi
    change A.freq i ∈ Icc (-(U.M:ℤ)) (U.M:ℤ) ∧ ∀ b ∈ Icc (-(U.M:ℤ)) (U.M:ℤ), _
    simp only [mem_Icc,Grid.freq]
    rw [Grid.m] at hi
    exact ⟨by omega,by intros; omega⟩
  · intro i hi
    have hg := every_use hc i hi
    rw [decide_eq_true_eq] at hg
    have heq : W.energy = (U.size:ℝ) := by rw [he,U.energy_eq]; rfl
    rw [hg,U.auto_eq,Window.corr,heq,mul_div_cancel₀ _ (by exact_mod_cast hp.ne' : (U.size:ℝ) ≠ 0)]
    rfl

end Taper

namespace Packed.Grid
variable (A : Grid)

def raw (x : Record) (s : Bool) (k c : ℕ) :=
  (A.readAmp x s k (c/A.m) (c % A.m):ℤ) - 2^24

def scaled (U : Taper) (x : Record) (k c : ℕ) (s : Bool) : ℤ :=
  U.gam (c % A.m) * A.raw x s k c

def sumFees (x : Record) (k : ℕ) (s : Bool) :=
  total (fun l => 2^38 * readWord 23 x.fee (A.address s k + min l (A.N-l))
    + 6*(A.m*(2^24*2))) A.N

theorem sumFees_eq (x : Record) (k : ℕ) (s : Bool) :
    (A.sumFees x k s:ℝ) = A.volume x k s := by
  norm_num [sumFees,total_eq,volume,price,tol]

theorem scaled_eq (x : Record) (s : Bool) (k c : ℕ) {W : Window} {U : Taper}
    (hw : ∀ i < A.m, (U.gam i:ℝ) = U.size*W.corr (A.freq i)) :
    (A.scaled U x k c s : ℝ) = U.size*A.coeff W x k c s := by
  have hl : c % A.m < A.m := Nat.mod_lt _ (by unfold m; omega)
  rw [scaled,Int.cast_mul,Int.cast_natCast,hw _ hl,raw,coeff,amp]
  push_cast
  ring

end Packed.Grid
end MaxTerm513
end

noncomputable section
namespace MaxTerm513.Box
open Filter Finset
open scoped Topology

def mix (p a b : ℝ) := (1-p)*a+p*b

theorem mix_mono {p a b c d : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (ha : a ≤ c) (hb : b ≤ d) : mix p a b ≤ mix p c d := by
  exact add_le_add (mul_le_mul_of_nonneg_left ha (by linarith only [hp']))
      (mul_le_mul_of_nonneg_left hb hp)

theorem mix_self (p a : ℝ) : mix p a a = a := by unfold mix; ring

theorem mix_mem {p a b : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hab : a ≤ b) :
    a ≤ mix p a b ∧ mix p a b ≤ b := by
  exact ⟨by simpa only [mix_self] using mix_mono hp hp' (le_refl a) hab,
    by simpa only [mix_self] using mix_mono hp hp' hab (le_refl b)⟩

theorem mix_bound {p a b M : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (ha : |a| ≤ M) (hb : |b| ≤ M) : |mix p a b| ≤ M := by
  rw [abs_le] at *
  exact ⟨by simpa only [mix_self] using mix_mono hp hp' ha.1 hb.1,
    by simpa only [mix_self] using mix_mono hp hp' ha.2 hb.2⟩

theorem pow_diff {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (n : ℕ) :
    b^n-a^n ≤ n*b^(n-1)*(b-a) := by
  have hb := ha.trans hab
  induction n with
  | zero => norm_num
  | succ n ih =>
    have h1 := mul_le_mul_of_nonneg_left ih ha
    have h2 : a * ((n:ℝ)*b^(n-1)*(b-a)) ≤ n*b^n*(b-a) := by
      cases n with
      | zero => norm_num
      | succ n =>
        rw [Nat.succ_sub_one,pow_succ]
        have hw := sub_nonneg.mpr hab
        exact (show a * ((↑n.succ:ℝ)*b^n*(b-a)) ≤ b * ((↑n.succ:ℝ)*b^n*(b-a)) from
          mul_le_mul_of_nonneg_right hab (by positivity)).trans_eq (by ring)
    rw [Nat.succ_sub_one,pow_succ,pow_succ,Nat.cast_succ]
    linarith only [h1,h2]

theorem chord {p a b : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (ha : 0 ≤ a) (hab : a ≤ b)
    (n : ℕ) : 0 ≤ mix p (a^n) (b^n) - (mix p a b)^n ∧
    8*(mix p (a^n) (b^n) - (mix p a b)^n) ≤
      (n:ℝ)*(n-1:ℕ)*b^(n-2)*(b-a)^2 := by
  have hb := ha.trans hab
  obtain ⟨hl,hh⟩ := mix_mem hp hp' hab
  have hx := ha.trans hl
  have hw := sub_nonneg.mpr hab
  have ht : 0 ≤ p*(1-p) := mul_nonneg hp (by linarith)
  induction n with
  | zero => norm_num [mix_self]
  | succ n ih =>
    have id : mix p (a^(n+1)) (b^(n+1)) - mix p a b ^ (n+1) =
        mix p a b * (mix p (a^n) (b^n) - mix p a b ^ n) +
          p*(1-p)*(b^n-a^n)*(b-a) := by
      unfold mix
      ring
    rw [id]
    have hba : 0 ≤ b^n-a^n := sub_nonneg.mpr (pow_le_pow_left₀ ha hab n)
    refine ⟨add_nonneg (mul_nonneg hx ih.1) (by positivity),?_⟩
    have h1 := mul_le_mul hh ih.2 (mul_nonneg (by norm_num) ih.1) hb
    have h2 : 8*(p*(1-p)*(b^n-a^n)*(b-a)) ≤ 2*(n:ℝ)*b^(n-1)*(b-a)^2 := by
      have h := mul_le_mul (show 8*(p*(1-p)) ≤ 2 by nlinarith [sq_nonneg (2*p-1)])
        (pow_diff ha hab n) hba (by norm_num)
      linarith only [mul_le_mul_of_nonneg_right h hw]
    have h3 : b * ((n:ℝ)*(n-1:ℕ)*b^(n-2)*(b-a)^2) + 2*(n:ℝ)*b^(n-1)*(b-a)^2 =
        ((n+1:ℕ):ℝ)*(n+1-1:ℕ)*b^(n+1-2)*(b-a)^2 := by
      cases n with
      | zero => norm_num
      | succ n =>
        cases n with
        | zero => norm_num
        | succ n =>
          simp only [Nat.succ_sub_succ_eq_sub,Nat.sub_zero,Nat.cast_succ]
          ring
    rw [← h3]
    linarith only [h1,h2]

def penalty (n : ℕ) (a b M D : ℝ) :=
  (n:ℝ)*(n-1:ℕ)*b^(n-2)*(b-a)^2*M + 2*(n:ℝ)*b^(n-1)*(b-a)*D

theorem chord_weight {p a b : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (ha : 0 ≤ a) (hab : a ≤ b)
    {x y M D : ℝ} (hm : |mix p x y| ≤ M) (hd : |y-x| ≤ D) (n : ℕ) :
    8*(mix p (a^n*x) (b^n*y) - (mix p a b)^n * mix p x y) ≤ penalty n a b M D := by
  have hb := ha.trans hab
  have ht : 0 ≤ p*(1-p) := mul_nonneg hp (by linarith)
  have hba : 0 ≤ b^n-a^n := sub_nonneg.mpr (pow_le_pow_left₀ ha hab n)
  have hx := (le_abs_self _).trans hm
  have hy := (le_abs_self _).trans hd
  obtain ⟨hl,hu⟩ := chord hp hp' ha hab n
  have h1 := (mul_le_mul_of_nonneg_left hx (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) hl)).trans
    (mul_le_mul_of_nonneg_right hu ((abs_nonneg _).trans hm))
  have h2 := mul_le_mul (show 8*(p*(1-p)) ≤ 2 by nlinarith [sq_nonneg (2*p-1)])
    (pow_diff ha hab n) hba (by norm_num)
  have h3 := mul_le_mul_of_nonneg_left hy (mul_nonneg ht hba)
  have h4 := mul_le_mul_of_nonneg_right h2 ((abs_nonneg _).trans hd)
  unfold penalty
  unfold mix at *
  linarith only [h1,h3,h4]

end MaxTerm513.Box
end

noncomputable section
namespace MaxTerm513.Box
open Filter Finset
open scoped Topology

abbrev Point := ℕ → ℕ
abbrev Vector := ℕ → ℝ

def pick (L H : Point) (v i : ℕ) := if v.testBit i then H i else L i
def shift (i v : ℕ) := v ^^^ 2^i

theorem small {n v : ℕ} (h : v < 2^n) : v < 2^(n+1) := by
  rw [pow_succ]
  omega

theorem shifted {n v : ℕ} (h : v < 2^n) : shift n v < 2^(n+1) :=
  Nat.xor_lt_two_pow (small h) (by rw [pow_succ]; have : 0 < 2^n := (by positivity); omega)

theorem pick_shift (L H : Point) {n i : ℕ} (hi : i < n) (v : ℕ) :
    pick L H (shift n v) i = pick L H v i := by
  simp [pick,shift,Nat.testBit_xor,hi.ne']

theorem pick_last (L H : Point) {n v : ℕ} (hv : v < 2^n) :
    pick L H v n = L n ∧ pick L H (shift n v) n = H n := by
  simp [pick,shift,Nat.testBit_xor,Nat.testBit_lt_two_pow hv]

theorem shifts (i j v : ℕ) : shift i (shift j v) = shift j (shift i v) := by
  simp only [shift,Nat.xor_assoc]
  rw [Nat.xor_comm (2^j)]

def mean (p : Vector) : ℕ → Vector → ℝ
  | 0, f => f 0
  | n+1, f => mix (p n) (mean p n f) (mean p n (fun v => f (shift n v)))

def UnitVec (p : Vector) (n : ℕ) := ∀ i < n, 0 ≤ p i ∧ p i ≤ 1

theorem UnitVec.prev {p : Vector} {n : ℕ} (h : UnitVec p (n+1)) : UnitVec p n :=
  fun i hi => h i (by omega)

theorem mean_le {p f g : Vector} {n : ℕ} (hp : UnitVec p n) (h : ∀ v < 2^n, f v ≤ g v) :
    mean p n f ≤ mean p n g := by
  induction n generalizing f g with
  | zero => exact h 0 (by decide)
  | succ n ih =>
    obtain ⟨hl,hu⟩ := hp n (by omega)
    rw [mean,mean]
    exact mix_mono hl hu (ih hp.prev (fun v hv => h v (small hv)))
      (ih hp.prev (fun v hv => h _ (shifted hv)))

theorem mean_eq {p f g : Vector} {n : ℕ} (hp : UnitVec p n) (h : ∀ v < 2^n, f v = g v) :
    mean p n f = mean p n g :=
  le_antisymm (mean_le hp (fun v hv => (h v hv).le)) (mean_le hp (fun v hv => (h v hv).ge))

theorem mean_const (p : Vector) (a : ℝ) (n : ℕ) : mean p n (fun _ => a) = a := by
  induction n with
  | zero => rfl
  | succ n ih => rw [mean,ih,mix_self]

theorem mean_strict {p f : Vector} {n : ℕ} (hp : UnitVec p n) {a : ℝ}
    (h : ∀ v < 2^n, a < f v) : a < mean p n f := by
  induction n generalizing f with
  | zero => exact h 0 (by decide)
  | succ n ih =>
    obtain ⟨hl,hu⟩ := hp n (by omega)
    have h1 := ih (f := f) hp.prev (fun v hv => h v (small hv))
    have h2 := ih (f := fun v => f (shift n v)) hp.prev (fun v hv => h _ (shifted hv))
    rw [mean]
    have h3 := mix_mono hl hu (min_le_left (mean p n f)
      (mean p n (fun v => f (shift n v)))) (min_le_right (mean p n f) (mean p n (fun v => f (shift n v))))
    rw [mix_self] at h3
    exact (lt_min h1 h2).trans_le h3

theorem mean_bound {p f : Vector} {n : ℕ} (hp : UnitVec p n) {a : ℝ}
    (h : ∀ v < 2^n, |f v| ≤ a) : |mean p n f| ≤ a := by
  have h1 := mean_le (f := fun _ => -a) hp (fun v hv => (abs_le.mp (h v hv)).1)
  have h2 := mean_le (g := fun _ => a) hp (fun v hv => (abs_le.mp (h v hv)).2)
  rw [mean_const] at h1 h2
  exact abs_le.mpr ⟨h1,h2⟩

theorem mean_sub (p f g : Vector) (n : ℕ) :
    mean p n (fun v => f v - g v) = mean p n f - mean p n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [mean,ih,ih,mean,mean]
    unfold mix
    ring

theorem mean_mul (p f : Vector) (n : ℕ) (a : ℝ) :
    mean p n (fun v => a * f v) = a * mean p n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [mean,ih,ih,mean]
    unfold mix
    ring

theorem mean_sum {ι : Type} (p : Vector) (I : Finset ι) (f : ℕ → ι → ℝ) (n : ℕ) :
    mean p n (fun v => ∑ i ∈ I, f v i) = ∑ i ∈ I, mean p n (fun v => f v i) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [mean,ih,ih]
    simp only [mean,mix,mul_sum,sum_add_distrib]

def value (e : Point) (x : Vector) (n : ℕ) := ∏ i ∈ range n, x i ^ e i

def whole (e X : Point) : ℕ → ℕ
  | 0 => 1
  | n+1 => whole e X n * (X n ^ e n)

def lift (X : Point) (j : ℕ) := (X j:ℝ)

theorem whole_value (e X : Point) (n : ℕ) : (whole e X n:ℝ) = value e (lift X) n := by
  induction n with
  | zero => simp [whole,value]
  | succ n ih =>
    rw [whole,Nat.cast_mul,Nat.cast_pow,ih,value,value,prod_range_succ]
    rfl

def axis (p : Vector) (L H : Point) (j : ℕ) := mix (p j) (L j) (H j)

theorem value_range {p : Vector} {L H : Point} {n : ℕ} (hp : UnitVec p n)
    (h : ∀ i < n, L i ≤ H i) (e : Point) :
    0 ≤ value e (axis p L H) n ∧ value e (axis p L H) n ≤ whole e H n := by
  rw [whole_value]
  have hh (i : ℕ) (hi : i ∈ range n) : 0 ≤ axis p L H i ∧ axis p L H i ≤ lift H i := by
    have hi' := mem_range.mp hi
    have h1 := mix_mem (hp i hi').1 (hp i hi').2 (Nat.cast_le (α := ℝ) |>.mpr (h i hi'))
    exact ⟨(Nat.cast_nonneg _).trans h1.1,h1.2⟩
  exact ⟨prod_nonneg (fun i hi => pow_nonneg (hh i hi).1 _),
    Finset.prod_le_prod₀ (fun i hi => pow_nonneg (hh i hi).1 _) (fun i hi =>
      pow_le_pow_left₀ (hh i hi).1 (hh i hi).2 _)⟩

end MaxTerm513.Box
end

noncomputable section
namespace MaxTerm513.Box
open Filter Finset
open scoped Topology

def charge (n a b M D : ℕ) :=
  n*(n-1)*b^(n-2)*(b-a)^2*M + 2*n*b^(n-1)*(b-a)*D

def error (e L H : Point) (M : ℕ) (D : Point) : ℕ → ℕ
  | 0 => 0
  | i+1 => (H i)^(e i) * error e L H M D i +
    whole e H i * charge (e i) (L i) (H i) M (D i)

theorem charge_eq (n a b M D : ℕ) (ha : a ≤ b) :
    (charge n a b M D:ℝ) = penalty n a b M D := by
  simp only [charge,penalty,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_sub ha,Nat.cast_ofNat]

theorem chord_step {p a b x y X Y M D r R E : ℝ} {n : ℕ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (ha : 0 ≤ a) (hab : a ≤ b)
    (hm : |mix p x y| ≤ M) (hd : |y-x| ≤ D)
    (h0 : 0 ≤ r) (hr : r ≤ R) (he : 0 ≤ E)
    (hX : 8*(X-r*x) ≤ E) (hY : 8*(Y-r*y) ≤ E) :
    8*(mix p (a^n*X) (b^n*Y) - r*(mix p a b)^n * mix p x y) ≤
      b^n * E + R * penalty n a b M D := by
  have h1 := chord_weight hp hp' ha hab hm hd n
  have hb := ha.trans hab
  have hpen : 0 ≤ penalty n a b M D := by
    have hM := (abs_nonneg _).trans hm
    have hD := (abs_nonneg _).trans hd
    have hw := sub_nonneg.mpr hab
    unfold penalty
    positivity
  have h2 := (mul_le_mul_of_nonneg_left h1 h0).trans (mul_le_mul_of_nonneg_right hr hpen)
  have hx := (mul_le_mul_of_nonneg_left hX (pow_nonneg ha n)).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hab n) he)
  have hy := mul_le_mul_of_nonneg_left hY (pow_nonneg hb n)
  have h3 := mix_mono hp hp' hx hy
  rw [mix_self] at h3
  unfold mix at *
  linarith only [h2,h3]

def sampled (e L H : Point) (n : ℕ) (f : Vector) (v : ℕ) :=
  (whole e (pick L H v) n:ℝ)*f v

theorem sampled_succ (e L H : Point) (n : ℕ) (f : Vector) {v : ℕ} (hv : v < 2^n) :
    sampled e L H (n+1) f v = (L n:ℝ)^(e n) * sampled e L H n f v ∧
    sampled e L H (n+1) f (shift n v) =
      (H n:ℝ)^(e n) * sampled e L H n (fun u => f (shift n u)) v := by
  have he : (whole e (pick L H (shift n v)) n:ℝ) = whole e (pick L H v) n := by
    rw [whole_value,whole_value]
    refine prod_congr rfl fun i hi => ?_
    simp only [lift,pick_shift L H (mem_range.mp hi)]
  obtain ⟨h1,h2⟩ := pick_last L H hv
  simp only [sampled,whole,h1,h2,Nat.cast_mul,Nat.cast_pow,he]
  constructor <;> ring

theorem sampled_mean (e L H : Point) (p : Vector) {n : ℕ} (hp : UnitVec p n) (f : Vector) :
    mean p (n+1) (sampled e L H (n+1) f) =
      mix (p n) ((L n:ℝ)^(e n)*mean p n (sampled e L H n f))
        ((H n:ℝ)^(e n)*mean p n (sampled e L H n (fun u => f (shift n u)))) := by
  rw [mean,← mean_mul,← mean_mul]
  exact congrArg₂ (mix (p n)) (mean_eq hp fun _ hv => (sampled_succ e L H n f hv).1)
    (mean_eq hp fun _ hv => (sampled_succ e L H n f hv).2)

theorem interpolate {p f : Vector} {L H D : Point} {n M : ℕ}
    (hp : UnitVec p n) (h : ∀ i < n, L i ≤ H i) (e : Point)
    (hm : ∀ v < 2^n, |f v| ≤ M) (hd : ∀ i < n, ∀ v < 2^n, |f (shift i v)-f v| ≤ D i) :
    8*(mean p n (sampled e L H n f) - value e (axis p L H) n * mean p n f) ≤
      error e L H M D n := by
  induction n generalizing f with
  | zero => simp [mean,sampled,value,whole,error]
  | succ n ih =>
    have hprev : ∀ i < n, L i ≤ H i := fun i hi => h i (by omega)
    have h1 := ih (f := f) hp.prev hprev (fun v hv => hm v (small hv))
      (fun i hi v hv => hd i (by omega) v (small hv))
    have h2 := ih (f := fun u => f (shift n u)) hp.prev hprev
      (fun v hv => hm _ (shifted hv))
      (fun i hi v hv => by
        rw [shifts n i]
        exact hd i (by omega) _ (shifted hv))
    have hdiff := mean_bound (f := fun v => f (shift n v)-f v) hp.prev
      (fun v hv => hd n (by omega) v (small hv))
    rw [mean_sub] at hdiff
    obtain ⟨h0,hr⟩ := value_range hp.prev hprev e
    obtain ⟨hl,hu⟩ := hp n (by omega)
    have ha := h n (by omega)
    rw [sampled_mean e L H p hp.prev,show value e (axis p L H) (n+1) =
      value e (axis p L H) n * (axis p L H n)^(e n) by rw [value,value,prod_range_succ],
      error,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,charge_eq _ _ _ _ _ ha]
    exact chord_step hl hu (Nat.cast_nonneg _) (Nat.cast_le.mpr ha)
      (mean_bound hp hm) hdiff h0 hr (Nat.cast_nonneg _) h1 h2

end MaxTerm513.Box
end
