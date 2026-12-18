import Conjectures.Cuts.Refute53f6b4f745a3ffc49ac946f1.Extrema
import Conjectures.Cuts.Refute53f6b4f745a3ffc49ac946f1.Duality

/-!
Repeated complex square roots produce primitive roots of unity.
An integer recurrence certifies the uniform accuracy of the tables
used in the finite tests.
-/

noncomputable section
namespace MaxTerm513
open Filter Finset
open scoped Topology

open scoped ComplexConjugate

theorem half_primitive {n : ℕ} (he : 2 ∣ n) {z w : ℂ}
    (hz : IsPrimitiveRoot z n) (hw : w^2 = z) : IsPrimitiveRoot w (2*n) := by
  refine ⟨by rw [pow_mul,hw,hz.pow_eq_one],?_⟩
  intro l hl
  have h1 : n ∣ l := (hz.pow_eq_one_iff_dvd l).mp
    (by rw [← hw,← pow_mul,mul_comm,pow_mul,hl,one_pow])
  obtain ⟨m,rfl⟩ := he.trans h1
  rw [pow_mul,hw] at hl
  exact mul_dvd_mul_left _ ((hz.pow_eq_one_iff_dvd m).mp hl)

theorem near_root {z : ℂ} (hz : ‖z‖ = 1) (t : ℂ) :
    ∃ w : ℂ, w^2 = z ∧ ‖w-t‖ ≤ ‖z-t^2‖ := by
  let q := Complex.exp (Complex.log z/2)
  have hq : q^2 = z := by
    unfold q
    rw [sq,← Complex.exp_add,add_halves,Complex.exp_log (unit_ne hz)]
  have h : ‖q‖ = 1 := by
    have h' := congrArg norm hq
    rw [norm_pow,hz] at h'
    nlinarith [norm_nonneg q]
  have hh : 2 ≤ ‖q-t‖+‖q+t‖ := by
    calc
      2 = ‖(q-t)+(q+t)‖ := by rw [show (q-t)+(q+t)=2*q by ring,norm_mul,h]; norm_num
      _ ≤ _ := norm_add_le _ _
  have hu : ‖z-t^2‖ = ‖q-t‖ * ‖q+t‖ := by
    rw [← hq, sq_sub_sq, norm_mul,mul_comm]
  rcases le_total 1 ‖q+t‖ with hc|hc
  · exact ⟨q,hq,by rw [hu]; exact le_mul_of_one_le_right (norm_nonneg _) hc⟩
  · refine ⟨-q,by rw [neg_sq,hq],?_⟩
    rw [show -q-t = -(q+t) by ring,norm_neg,hu]
    exact le_mul_of_one_le_left (norm_nonneg _) (by linarith)

def liftC (x y : ℤ) : ℂ := ⟨x, y⟩

theorem norm_from_coord (z : ℂ) {s : ℝ} (hs : 0 ≤ s)
    (h : z.re*z.re + z.im*z.im ≤ s*s) : ‖z‖ ≤ s := by
  apply le_of_sq_le_sq _ hs
  rwa [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,pow_two]

def accuracy : ℕ := 2^56

theorem accuracy_pos : 0 < (accuracy:ℝ) := by unfold accuracy; positivity

def Near (N : ℕ) (x y : ℤ) (e : ℕ) :=
  ∃ w : ℂ, IsPrimitiveRoot w N ∧ ‖(accuracy:ℂ)*w-liftC x y‖ ≤ e

theorem near_two : Near 2 (-(accuracy:ℤ)) 0 0 := by
  have h : IsPrimitiveRoot (-1:ℂ) 2 := by
    refine ⟨by norm_num, fun k hk => ?_⟩
    rcases Nat.even_or_odd k with h|h
    · exact even_iff_two_dvd.mp h
    · rw [h.neg_one_pow] at hk
      norm_num at hk
  refine ⟨-1,h,?_⟩
  have hh : liftC (-(accuracy:ℤ)) 0 = -(accuracy:ℂ) := by
    apply Complex.ext <;> simp [liftC]
  rw [hh]
  simp

def closeSquare (x y u v : ℤ) : Bool :=
  let d := (accuracy : ℤ)
  let p := u*u-v*v-d*x
  let q := u*v+v*u-d*y
  decide (p*p+q*q ≤ 16*d*d)

theorem closeSquare_iff (x y u v : ℤ) :
    closeSquare x y u v ↔
    (u*u-v*v-(accuracy:ℤ)*x)^2+(u*v+v*u-(accuracy:ℤ)*y)^2 ≤
      16*(accuracy:ℤ)*(accuracy:ℤ) := by simp [closeSquare,pow_two]

theorem Near.step {N e : ℕ} {x y : ℤ} (h : Near N x y e)
    (hn : 0 < N) (he : 2 ∣ N) (u v : ℤ) (hc : closeSquare x y u v) :
    Near (2*N) u v (e+4) := by
  obtain ⟨z,hz,hq⟩ := h
  have hD := accuracy_pos
  have hd : (accuracy:ℂ) ≠ 0 := by exact_mod_cast (show accuracy ≠ 0 by unfold accuracy; decide)
  have hp : ‖(accuracy:ℂ)*liftC x y - (liftC u v)^2‖ ≤ 4*(accuracy:ℝ) := by
    apply norm_from_coord _ (by positivity)
    simp only [liftC,sq,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
      Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero,add_zero]
    have ha : ((u:ℝ)*u-v*v-accuracy*x)^2+((u:ℝ)*v+v*u-accuracy*y)^2 ≤
        16*(accuracy:ℝ)*accuracy := by exact_mod_cast (closeSquare_iff _ _ _ _).mp hc
    linarith only [ha]
  obtain ⟨w,hw,hwt⟩ := near_root (hz.norm'_eq_one hn.ne') (liftC u v / accuracy)
  refine ⟨w,half_primitive he hz hw,?_⟩
  have ha : ‖liftC x y - (accuracy:ℂ)*(liftC u v / accuracy)^2‖ ≤ 4 := by
    apply le_of_mul_le_mul_left _ hD
    have hu : (accuracy:ℝ) = ‖(accuracy:ℂ)‖ := by simp
    rw [hu, ← norm_mul, show (accuracy:ℂ)*(liftC x y-accuracy*(liftC u v/accuracy)^2) =
      accuracy*liftC x y - liftC u v ^ 2 by field_simp]
    simpa [mul_comm] using hp
  rw [show (accuracy:ℂ)*w-liftC u v=accuracy*(w-liftC u v/accuracy) by field_simp,
    norm_mul, Nat.cast_add, Nat.cast_ofNat]
  refine (mul_le_mul_of_nonneg_left hwt (norm_nonneg _)).trans ?_
  rw [← norm_mul,mul_sub]
  rw [← dist_eq_norm] at hq ha ⊢
  exact (dist_triangle _ (liftC x y) _).trans (add_le_add hq ha)

end MaxTerm513
end

noncomputable section
namespace MaxTerm513
open Filter Finset
open scoped Topology

/-- A finite check over the integers below a prescribed size. -/
def every (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => every p n && p n

theorem every_use {n : ℕ} {p : ℕ → Bool} (h : every p n = true) (i : ℕ) (hi : i < n) :
    p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [every,Bool.and_eq_true] at h
    rcases (show i=n ∨ i<n by omega) with rfl|hlt
    · exact h.2
    · exact ih h.1 hlt

structure CircleTable where
  re : ℕ → ℤ
  im : ℕ → ℤ

namespace CircleTable
variable (U : CircleTable)

def val (i : ℕ) := liftC (U.re i) (U.im i)

def step (j : ℕ) : Bool :=
  let d := (accuracy:ℤ)
  let x := U.re 1 * U.re j - U.im 1 * U.im j - d*U.re (j+1)
  let y := U.re 1 * U.im j + U.im 1 * U.re j - d*U.im (j+1)
  decide (x*x + y*y ≤ 16*d*d) &&
    decide (U.re j*U.re j + U.im j*U.im j ≤ 4*d*d)

def start : Bool := decide (U.re 0 = (accuracy:ℤ)) && decide (U.im 0 = 0)

theorem initial (h : U.start = true) : U.val 0 = (accuracy:ℂ) := by
  simp only [start,Bool.and_eq_true,decide_eq_true_eq] at h
  apply Complex.ext <;> simp [val,liftC,h.1,h.2]

theorem step_norm {j : ℕ} (h : U.step j = true) :
    ‖U.val 1 * U.val j - accuracy * U.val (j+1)‖ ≤ 4 * (accuracy:ℝ) ∧
    ‖U.val j‖ ≤ 2 * (accuracy:ℝ) := by
  have hd := accuracy_pos
  simp only [step,Bool.and_eq_true,decide_eq_true_eq] at h
  constructor
  · apply norm_from_coord _ (by positivity)
    simp only [val,liftC,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
      Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero,add_zero]
    rw [show 4*(accuracy:ℝ)*(4*accuracy)=16*accuracy*accuracy by ring]
    exact_mod_cast h.1
  · apply norm_from_coord _ (by positivity)
    simp only [val,liftC]
    rw [show 2*(accuracy:ℝ)*(2*accuracy)=4*accuracy*accuracy by ring]
    exact_mod_cast h.2

theorem from_base_estimate {e : ℝ} (he : 0 ≤ e) {N : ℕ} (hN : 0 < N) {w : ℂ} (hw : IsPrimitiveRoot w N)
    (h : ‖(accuracy:ℂ)*w-U.val 1‖ ≤ e)
    (h0 : U.start = true) (hs : every U.step N = true) (j : ℕ) (hj : j ≤ N) :
    ‖(accuracy:ℂ)*w^j-U.val j‖ ≤ (4+2*e) * (j:ℝ) := by
  have hu := hw.norm'_eq_one hN.ne'
  have hd := accuracy_pos
  induction j with
  | zero => simp [U.initial h0]
  | succ j ih =>
    obtain ⟨h1,h2⟩ := U.step_norm (every_use hs j hj)
    specialize ih (by omega)
    let d := (accuracy:ℂ)
    have hD : ‖d‖ = (accuracy:ℝ) := by simp [d]
    apply le_of_mul_le_mul_left _ hd
    rw [← hD,← norm_mul]
    calc
      _ = ‖(d*w)*(d*w^j - U.val j)+(d*w-U.val 1)*U.val j+
          (U.val 1*U.val j-d*U.val (j+1))‖ := by
        dsimp [d]
        congr 1
        ring
      _ ≤ (‖d*w‖*‖d*w^j-U.val j‖+‖d*w-U.val 1‖*‖U.val j‖) +
          ‖U.val 1*U.val j-d*U.val (j+1)‖ := by
        rw [← norm_mul,← norm_mul]
        exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      _ ≤ ((accuracy:ℝ)*((4+2*e)*(j:ℝ))+e*(2*accuracy)) + 4*accuracy := by
        rw [norm_mul,hu,mul_one]
        refine add_le_add (add_le_add ?_ ?_) h1
        · rw [hD]
          exact mul_le_mul_of_nonneg_left ih hd.le
        · exact mul_le_mul h h2 (norm_nonneg _) he
      _ = _ := by rw [hD,Nat.cast_succ]; ring

theorem from_base {N : ℕ} (hN : 0 < N) {w : ℂ} (hw : IsPrimitiveRoot w N)
    (h : ‖(accuracy:ℂ)*w-U.val 1‖ ≤ 24)
    (h0 : U.start = true) (hs : every U.step N = true) (j : ℕ) (hj : j ≤ N) :
    ‖(accuracy:ℂ)*w^j-U.val j‖ ≤ 52 * (j:ℝ) := by
  convert U.from_base_estimate (by norm_num) hN hw h h0 hs j hj using 1
  ring

end CircleTable
end MaxTerm513
end

noncomputable section
namespace MaxTerm513
open Filter Finset
open scoped Topology

open Packed

def remN (n : ℕ) (j : ℤ) : ℕ := (j % (n:ℤ)).toNat

theorem remN_lt {n : ℕ} (hn : 0 < n) (j : ℤ) : remN n j < n := by
  have h := Int.emod_lt_of_pos j (show 0 < (n:ℤ) by omega)
  unfold remN
  omega

theorem pow_remN {n : ℕ} (hn : 0 < n) {w : ℂ} (hw : IsPrimitiveRoot w n) (j : ℤ) :
    w ^ remN n j = w ^ j := by
  have hu := unit_ne (hw.norm'_eq_one hn.ne')
  have hn' : (n:ℤ) ≠ 0 := by omega
  calc
    _ = w ^ (j % (n:ℤ)) := by
      rw [remN,← zpow_natCast,Int.toNat_of_nonneg (Int.emod_nonneg _ hn')]
    _ = w ^ (j % (n:ℤ) + n * (j/n)) := by
      rw [zpow_add₀ hu,zpow_mul,zpow_natCast,hw.pow_eq_one,one_zpow,mul_one]
    _ = _ := by rw [Int.emod_add_mul_ediv]

namespace Packed.Grid
variable (A : Grid)

def angleIdx (i l : ℕ) := remN A.N ((l:ℤ)*((i:ℤ)-A.K))

def spot (U : CircleTable) (i l : ℕ) :=
  let j := A.angleIdx i l
  let a := (readWord 36 (A.tab i).re l:ℤ) - 2^35
  let b := (readWord 36 (A.tab i).im l:ℤ) - 2^35
  let r := a*2^22 - U.re j
  let s := b*2^22 - U.im j
  decide (r*r + s*s ≤ (2:ℤ)^44)

def tested (U : CircleTable) := every (fun i => every (A.spot U i) A.half) A.m

def Ready : Prop :=
  ∃ w : ℂ, IsPrimitiveRoot w A.N ∧ ∀ i < A.m, ∀ l ≤ A.N/2,
    ‖A.trig i l - (2:ℂ)^34*(w^l)^((i:ℤ)-A.K)‖ ≤ 2

theorem coord {U : CircleTable} {i l : ℕ} (hs : A.spot U i l = true) :
    ‖(2:ℂ)^22*A.trig i l - U.val (A.angleIdx i l)‖ ≤ (2:ℝ)^22 := by
  apply norm_from_coord _ (by positivity)
  have hr : (2:ℂ)^22 = ((2^22:ℝ):ℂ) := by norm_num
  rw [hr]
  simp only [CircleTable.val,liftC,trig,cosine,sine,Complex.sub_re,Complex.sub_im,
    Complex.mul_re, Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero]
  rw [mul_comm ((2:ℝ)^22),mul_comm ((2:ℝ)^22)
    ((readWord 36 (A.tab i).im l:ℝ)-2^35),show (2:ℝ)^22*2^22 = 2^44 by ring]
  simp only [spot,decide_eq_true_eq] at hs
  exact_mod_cast hs

theorem ready {U : CircleTable} (hn : 0 < A.N) (hn' : A.N ≤ 128)
    (h0 : U.start = true) (hs : every U.step A.N = true)
    (hu : Near A.N (U.re 1) (U.im 1) 24) (ht : A.tested U = true) :
    A.Ready := by
  obtain ⟨w,hw,h⟩ := hu
  refine ⟨w,hw,fun i hi l hl => ?_⟩
  have hu : ‖(accuracy:ℂ)*w-U.val 1‖ ≤ 24 := by simpa [CircleTable.val] using h
  let j := A.angleIdx i l
  have hj : j < A.N := remN_lt hn _
  have h1 := A.coord (every_use (every_use ht i hi) l
    (show l < A.half from Nat.lt_succ_of_le hl))
  have h2 := U.from_base hn hw hu h0 hs j hj.le
  have hh : w ^ j = (w^l)^((i:ℤ)-A.K) := by
    rw [show j = remN A.N ((l:ℤ)*(i-A.K:ℤ)) from rfl,pow_remN hn hw,zpow_mul,zpow_natCast]
  rw [← hh]
  apply le_of_mul_le_mul_left _ (by norm_num : 0 < (2:ℝ)^22)
  rw [show (2:ℝ)^22 = ‖(2:ℂ)^22‖ by rw [norm_pow]; norm_num,← norm_mul,
    mul_sub,← mul_assoc,← pow_add,show (2:ℂ)^(22+34)=(accuracy:ℂ) by norm_num [accuracy]]
  rw [norm_sub_rev] at h2
  rw [← dist_eq_norm] at h1 h2 ⊢
  refine (dist_triangle _ (U.val j) _).trans ((add_le_add h1 h2).trans ?_)
  have hj' : (j:ℝ) ≤ 128 := by exact_mod_cast hj.le.trans hn'
  rw [norm_pow]
  norm_num
  linarith

end Packed.Grid
end MaxTerm513
end

namespace MaxTerm513
open Packed

theorem dyad4 : Near 4 (0) (72057594037927936) 4 :=
  near_two.step (by decide) (by decide) (0) (72057594037927936) (by decide +kernel)

theorem dyad8 : Near 8 (50952413380206181) (50952413380206181) 8 :=
  dyad4.step (by decide) (by decide) (50952413380206181) (50952413380206181) (by decide +kernel)

theorem dyad16 : Near 16 (66572536293648945) (27575247414404491) 12 :=
  dyad8.step (by decide) (by decide) (66572536293648945) (27575247414404491) (by decide +kernel)

theorem dyad32 : Near 32 (70673027573671297) (14057739224566805) 16 :=
  dyad16.step (by decide) (by decide) (70673027573671297) (14057739224566805) (by decide +kernel)

def ring32 : CircleTable :=
  ⟨fun i => (readWord 58 0x300000000000000bec52f9feeb9606ec835e79946a31b536cc521d43462b504f333f9de65a38e76735cd190e61f78a9abaa58b8c7c5c1e34d3056000000000000007383a3e1cb2cfad9e087565455a755c71898ca32e6f54afb0ccc06219b4ac933ade2bcba1137ca1866b95cf413ad06011469fd00000000000000413ad06011469fd137ca1866b95cf4ac933ade2bcba14afb0ccc06219b5c71898ca32e6f59e087565455a757383a3e1cb2cfae000000000000008c7c5c1e34d305661f78a9abaa58ba38e76735cd190eb504f333f9de65b536cc521d43462ec835e79946a31bec52f9feeb960700000000000000 i:ℤ)-2^57,
   fun i => (readWord 58 0x2000000000000007383a3e1cb2cfad9e087565455a755c71898ca32e6f54afb0ccc06219b4ac933ade2bcba1137ca1866b95cf413ad06011469fd00000000000000413ad06011469fd137ca1866b95cf4ac933ade2bcba14afb0ccc06219b5c71898ca32e6f59e087565455a757383a3e1cb2cfae000000000000008c7c5c1e34d305661f78a9abaa58ba38e76735cd190eb504f333f9de65b536cc521d43462ec835e79946a31bec52f9feeb960700000000000000bec52f9feeb9606ec835e79946a31b536cc521d43462b504f333f9de65a38e76735cd190e61f78a9abaa58b8c7c5c1e34d305600000000000000 i:ℤ)-2^57⟩

theorem ring32_start : ring32.start = true := by decide +kernel

set_option maxHeartbeats 1000000 in
theorem ring32_steps : every ring32.step 32 = true := by decide +kernel

theorem ring32_near : Near 32 (ring32.re 1) (ring32.im 1) 24 := by
  rw [show ring32.re 1 = 70673027573671297 by decide +kernel, show ring32.im 1 = 14057739224566805 by decide +kernel]
  obtain ⟨w,hw,h⟩ := dyad32
  exact ⟨w,hw,h.trans (by norm_num)⟩

theorem dyad64 : Near 64 (71710617027291437) (7062879306626092) 20 :=
  dyad32.step (by decide) (by decide) (71710617027291437) (7062879306626092) (by decide +kernel)

def ring64 : CircleTable :=
  ⟨fun i => (readWord 58 0x300000000000000bfb11b47a24a4b6fb14be7fbae581bd3e82ad8c5bb4eec835e79946a31b87165e3017b61ed4db3148750d18b17900d62a2e81ab504f333f9de65a899e64a123bac68e39d9cd7346439e2b5d3806f63b261f78a9abaa58b9294062ed59f05e31f17078d34c158645e9af0a6d0b20000000000000079ba1650f592f51ce0e8f872cb3eb6d6bf9d12a60fa59e087565455a7561d4a2c7f909c5171c626328cb9bd576619b5edc453d4afb0ccc06219b4e86ff29d5d17e92b24ceb78af2e8478e9a1cfe849e5137ca1866b95cf42c17d5273a44b504eb4180451a7f404ee4b85db5b4d00000000000000404ee4b85db5b4d04eb4180451a7f42c17d5273a44b5137ca1866b95cf478e9a1cfe849e52b24ceb78af2e84e86ff29d5d17e94afb0ccc06219b576619b5edc453d71c626328cb9bd61d4a2c7f909c519e087565455a756d6bf9d12a60fa5ce0e8f872cb3eb79ba1650f592f52000000000000008645e9af0a6d0b231f17078d34c159294062ed59f05e61f78a9abaa58b9e2b5d3806f63b28e39d9cd734643a899e64a123bac6b504f333f9de65b17900d62a2e81ad4db3148750d18b87165e3017b61eec835e79946a31bd3e82ad8c5bb4efb14be7fbae581bfb11b47a24a4b700000000000000 i:ℤ)-2^57,
   fun i => (readWord 58 0x20000000000000079ba1650f592f51ce0e8f872cb3eb6d6bf9d12a60fa59e087565455a7561d4a2c7f909c5171c626328cb9bd576619b5edc453d4afb0ccc06219b4e86ff29d5d17e92b24ceb78af2e8478e9a1cfe849e5137ca1866b95cf42c17d5273a44b504eb4180451a7f404ee4b85db5b4d00000000000000404ee4b85db5b4d04eb4180451a7f42c17d5273a44b5137ca1866b95cf478e9a1cfe849e52b24ceb78af2e84e86ff29d5d17e94afb0ccc06219b576619b5edc453d71c626328cb9bd61d4a2c7f909c519e087565455a756d6bf9d12a60fa5ce0e8f872cb3eb79ba1650f592f52000000000000008645e9af0a6d0b231f17078d34c159294062ed59f05e61f78a9abaa58b9e2b5d3806f63b28e39d9cd734643a899e64a123bac6b504f333f9de65b17900d62a2e81ad4db3148750d18b87165e3017b61eec835e79946a31bd3e82ad8c5bb4efb14be7fbae581bfb11b47a24a4b700000000000000bfb11b47a24a4b6fb14be7fbae581bd3e82ad8c5bb4eec835e79946a31b87165e3017b61ed4db3148750d18b17900d62a2e81ab504f333f9de65a899e64a123bac68e39d9cd7346439e2b5d3806f63b261f78a9abaa58b9294062ed59f05e31f17078d34c158645e9af0a6d0b200000000000000 i:ℤ)-2^57⟩

theorem ring64_start : ring64.start = true := by decide +kernel

set_option maxHeartbeats 1000000 in
theorem ring64_steps : every ring64.step 64 = true := by decide +kernel

theorem ring64_near : Near 64 (ring64.re 1) (ring64.im 1) 24 := by
  rw [show ring64.re 1 = 71710617027291437 by decide +kernel, show ring64.im 1 = 7062879306626092 by decide +kernel]
  obtain ⟨w,hw,h⟩ := dyad64
  exact ⟨w,hw,h.trans (by norm_num)⟩

theorem dyad128 : Near 128 (71970797510159343) (3535698557070346) 24 :=
  dyad64.step (by decide) (by decide) (71970797510159343) (3535698557070346) (by decide +kernel)

def ring128 : CircleTable :=
  ⟨fun i => (readWord 58 0x300000000000000bfec43c6f2dafbefec46d1e89292dbf4eaafe114a2d6fb14be7fbae581be14fdf72461ae6f4fa0ab6316ed3bc424209ed0dc9aec835e79946a31b9daf5e8798ee62e1c5978c05ed87b6e5068a32dc7b6d4db3148750d18b367c08fe70e81ac5e40358a8ba06af6bbe44d55f5deb504f333f9de65aafad26919d93f6a267992848eeb1a61feff9c2e069e8e39d9cd734643a0e70f3245ffdb678ad74e01bd8ec9b5d1009e15cc0661f78a9abaa58b958f9a75ab1fdd24a5018bb567c178f8cfcbd90af8d631f17078d34c158964083747309d21917a6bc29b42c8323ecbe21bb02a000000000000007cdc1341de44fd9e6e85943d64bd4769bf7c8b8cf631ce0e8f872cb3eb707303426f5072db5afe744a983e96a70658a54e02319e087565455a7564a2eff61ea33fd87528b1fe427145f18f0cdba0024d71c626328cb9bd59e010063d1f9655d9866d7b7114f55052d96e626c0d4afb0ccc06219b509441bb2aa0a253a1bfca75745fa4c983f7018f17e92b24ceb78af2e8491af975cd2384d1e3a6873fa127946250a1786711a1137ca1866b95cf43bdbdf612f23690b05f549ce912d41eb0208db9e51d04eb4180451a7f40b15501eeb5d2d013b92e176d6d34013bc390d25045000000000000004013bc390d25045013b92e176d6d340b15501eeb5d2d04eb4180451a7f41eb0208db9e51d0b05f549ce912d43bdbdf612f2369137ca1866b95cf46250a1786711a11e3a6873fa1279491af975cd2384d2b24ceb78af2e84c983f7018f17e93a1bfca75745fa509441bb2aa0a254afb0ccc06219b55052d96e626c0d5d9866d7b7114f59e010063d1f96571c626328cb9bd5f18f0cdba0024d87528b1fe4271464a2eff61ea33fd9e087565455a756a70658a54e0231b5afe744a983e9707303426f5072dce0e8f872cb3eb769bf7c8b8cf631e6e85943d64bd47cdc1341de44fda000000000000008323ecbe21bb02a1917a6bc29b42c8964083747309d231f17078d34c158f8cfcbd90af8d64a5018bb567c17958f9a75ab1fdd261f78a9abaa58b9b5d1009e15cc0678ad74e01bd8eca0e70f3245ffdb68e39d9cd734643a61feff9c2e069ea267992848eeb1aafad26919d93f6b504f333f9de65af6bbe44d55f5dec5e40358a8ba06b367c08fe70e81ad4db3148750d18b6e5068a32dc7b6e1c5978c05ed87b9daf5e8798ee62ec835e79946a31bc424209ed0dc9af4fa0ab6316ed3be14fdf72461ae6fb14be7fbae581bf4eaafe114a2d6fec46d1e89292dbfec43c6f2dafbf00000000000000 i:ℤ)-2^57,
   fun i => (readWord 58 0x2000000000000007cdc1341de44fd9e6e85943d64bd4769bf7c8b8cf631ce0e8f872cb3eb707303426f5072db5afe744a983e96a70658a54e02319e087565455a7564a2eff61ea33fd87528b1fe427145f18f0cdba0024d71c626328cb9bd59e010063d1f9655d9866d7b7114f55052d96e626c0d4afb0ccc06219b509441bb2aa0a253a1bfca75745fa4c983f7018f17e92b24ceb78af2e8491af975cd2384d1e3a6873fa127946250a1786711a1137ca1866b95cf43bdbdf612f23690b05f549ce912d41eb0208db9e51d04eb4180451a7f40b15501eeb5d2d013b92e176d6d34013bc390d25045000000000000004013bc390d25045013b92e176d6d340b15501eeb5d2d04eb4180451a7f41eb0208db9e51d0b05f549ce912d43bdbdf612f2369137ca1866b95cf46250a1786711a11e3a6873fa1279491af975cd2384d2b24ceb78af2e84c983f7018f17e93a1bfca75745fa509441bb2aa0a254afb0ccc06219b55052d96e626c0d5d9866d7b7114f59e010063d1f96571c626328cb9bd5f18f0cdba0024d87528b1fe4271464a2eff61ea33fd9e087565455a756a70658a54e0231b5afe744a983e9707303426f5072dce0e8f872cb3eb769bf7c8b8cf631e6e85943d64bd47cdc1341de44fda000000000000008323ecbe21bb02a1917a6bc29b42c8964083747309d231f17078d34c158f8cfcbd90af8d64a5018bb567c17958f9a75ab1fdd261f78a9abaa58b9b5d1009e15cc0678ad74e01bd8eca0e70f3245ffdb68e39d9cd734643a61feff9c2e069ea267992848eeb1aafad26919d93f6b504f333f9de65af6bbe44d55f5dec5e40358a8ba06b367c08fe70e81ad4db3148750d18b6e5068a32dc7b6e1c5978c05ed87b9daf5e8798ee62ec835e79946a31bc424209ed0dc9af4fa0ab6316ed3be14fdf72461ae6fb14be7fbae581bf4eaafe114a2d6fec46d1e89292dbfec43c6f2dafbf00000000000000bfec43c6f2dafbefec46d1e89292dbf4eaafe114a2d6fb14be7fbae581be14fdf72461ae6f4fa0ab6316ed3bc424209ed0dc9aec835e79946a31b9daf5e8798ee62e1c5978c05ed87b6e5068a32dc7b6d4db3148750d18b367c08fe70e81ac5e40358a8ba06af6bbe44d55f5deb504f333f9de65aafad26919d93f6a267992848eeb1a61feff9c2e069e8e39d9cd734643a0e70f3245ffdb678ad74e01bd8ec9b5d1009e15cc0661f78a9abaa58b958f9a75ab1fdd24a5018bb567c178f8cfcbd90af8d631f17078d34c158964083747309d21917a6bc29b42c8323ecbe21bb02a00000000000000 i:ℤ)-2^57⟩

theorem ring128_start : ring128.start = true := by decide +kernel

set_option maxHeartbeats 1000000 in
theorem ring128_steps : every ring128.step 128 = true := by decide +kernel

theorem ring128_near : Near 128 (ring128.re 1) (ring128.im 1) 24 := by
  rw [show ring128.re 1 = 71970797510159343 by decide +kernel, show ring128.im 1 = 3535698557070346 by decide +kernel]
  obtain ⟨w,hw,h⟩ := dyad128
  exact ⟨w,hw,h.trans (by norm_num)⟩

end MaxTerm513
