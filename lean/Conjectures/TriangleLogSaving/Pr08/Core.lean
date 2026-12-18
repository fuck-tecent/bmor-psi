import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Equiv.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Perfect
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace BuyiPr08

namespace LastColumns
noncomputable section
open Finset Filter Topology
open scoped Classical

def f (j : ℕ) : ℝ := 1 - (1/2:ℝ)^(j+1)
def P (j : ℕ) : ℝ := ∏ i ∈ range j, f i

theorem Pstep (j : ℕ) : P (j+1) = P j * f j := prod_range_succ _ _
theorem Pzero : P 0 = 1 := by simp [P]

end
end LastColumns

namespace PrimeMatrix
noncomputable section
open Finset Filter Topology LastColumns
open scoped Classical

def power (j : ℕ) : ℝ := (1/2:ℝ)^j
theorem power_nonneg (j : ℕ) : 0 ≤ power j := by unfold power; positivity
theorem power_le (j : ℕ) : power j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
theorem power_succ (j : ℕ) : power (j+1) = power j * (1/2) := pow_succ _ _
theorem power_limit : Tendsto power atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

end
end PrimeMatrix

namespace PrimeMatrix.BalanceLaw
noncomputable section
open Finset Filter Topology LastColumns
open scoped Classical

theorem f_pos (j : ℕ) : 0 < f j := by
  change 0 < 1 - power (j+1)
  rw [power_succ]
  linarith [power_le j]

end
end PrimeMatrix.BalanceLaw

namespace PrimeMatrix.Community
noncomputable section
open Finset Filter Topology LastColumns
open scoped Classical

def rows (n : ℕ) := (Finset.range n).filter fun q =>
  n < 2*q ∧ Nat.Prime q ∧ Odd q ∧ Nat.Prime (n-q) ∧ Odd (n-q)

def sample (X : ℕ) := (Finset.Icc 2 X).filter fun n => Even n ∧ (rows n).Nonempty

def bit (q j : ℕ) :=
  if ∃ x : ℕ, x < q ∧ (x*x) % q = (Nat.nth Nat.Prime j) % q then (0:ℕ) else 1

end
end PrimeMatrix.Community

namespace PrimeMatrix.Community
noncomputable section
open Finset Filter Topology LastColumns
open scoped Classical

def w : ℕ → ℕ → ℝ
  | 0, _ => 1
  | j+1, d => (1 - power d) * w j (d-1) + power d / 2 * w j d

theorem power_bounds (d : ℕ) : 0 ≤ power d ∧ power d ≤ 1 :=
  ⟨by unfold power; positivity,pow_le_one₀ (by norm_num) (by norm_num)⟩

theorem w_bounds (j d : ℕ) : 0 ≤ w j d ∧ w j d ≤ 1 := by
  induction j generalizing d with
  | zero => simp [w]
  | succ j ih =>
    have hp := (power_bounds d).1
    have hq := sub_nonneg.mpr (power_bounds d).2
    have hd : 0 ≤ power d / 2 := by positivity
    rw [w]
    exact ⟨add_nonneg (mul_nonneg hq (ih _).1) (mul_nonneg hd (ih _).1),
      by linarith [mul_le_of_le_one_right hq (ih (d-1)).2,
        mul_le_of_le_one_right hd (ih d).2]⟩

theorem w_close {k l : ℕ} (h : k ≤ l) :
    |w l l - w k k| ≤ power k - power l := by
  induction l, h using Nat.le_induction with
  | base => simp
  | succ l _ ih =>
    have hp : power l = 2 * power (l+1) := by unfold power; rw [pow_succ]; ring
    have hb := (power_bounds (l+1)).1
    have ht := mul_le_of_le_one_right hb (w_bounds l l).2
    have hu := mul_le_of_le_one_right hb (w_bounds l (l+1)).2
    have hv := mul_nonneg hb (w_bounds l l).1
    have hw := mul_nonneg hb (w_bounds l (l+1)).1
    rw [w,Nat.add_sub_cancel,abs_le]
    rw [abs_le] at ih
    constructor <;> linarith

end
end PrimeMatrix.Community

/-! The rectangular rank formula and its two incoming transitions. -/
namespace PrimeMatrix.Community
noncomputable section
open Finset LastColumns

def rect (j t h : ℕ) : ℝ :=
  power (h*(j+h)) * P (j+t) * P t / (P h * P (j+h) * P (t-h))

theorem posP (j : ℕ) : 0 < P j := 
  Finset.prod_pos (fun i _ => BalanceLaw.f_pos i)

theorem power_sum (a b : ℕ) : power (a+b) = power a * power b := pow_add _ _ _

theorem add_pivot (j t h : ℕ) (ht : h ≤ t) :
    rect (j+1) t h * f (j+h) * f t =
      rect j (t+1) h * power h * f (t-h) := by
  unfold rect
  rw [show j+1+t=j+(t+1) by omega,show j+1+h=j+h+1 by omega,
      show t+1-h=t-h+1 by omega, Nat.mul_add h (j+h) 1, Nat.mul_one,
      power_sum, Pstep (j+h), Pstep t, Pstep (t-h)]
  have hf := (BalanceLaw.f_pos (j+h)).ne'
  have hg := (BalanceLaw.f_pos (t-h)).ne'
  have h1 := (posP h).ne'
  have h2 := (posP (j+h)).ne'
  have h3 := (posP (t-h)).ne'
  field_simp

theorem repeat_pivot (j t h : ℕ) :
    rect (j+1) t h * power (j+1+h) * f t =
      rect j (t+1) (h+1) * f h := by
  unfold rect
  rw [show j+1+t=j+(t+1) by omega,show j+1+h=j+(h+1) by omega,
      Nat.add_sub_add_right, Nat.add_mul h 1 (j+(h+1)), Nat.one_mul,
      power_sum (h*(j+(h+1))) (j+(h+1)), Pstep h, Pstep t]
  have hf := (BalanceLaw.f_pos h).ne'
  have h1 := (posP h).ne'
  have h2 := (posP (j+(h+1))).ne'
  have h3 := (posP (t-h)).ne'
  field_simp

theorem rect_left (j t : ℕ) :
    rect j (t+1) 0 = rect (j+1) t 0 * f (j+0) := by
  apply mul_right_cancel₀ (BalanceLaw.f_pos t).ne'
  rw [add_pivot _ _ _ (Nat.zero_le _)]
  simp [power]

theorem rect_right (j t : ℕ) :
    rect j (t+1) (t+1) = rect (j+1) t t * power (j+1+t) := by
  apply mul_right_cancel₀ (BalanceLaw.f_pos t).ne'
  rw [repeat_pivot]

theorem rect_mid (j t h : ℕ) (ht : h < t) :
    rect j (t+1) (h+1) = rect (j+1) t (h+1) * f (j+(h+1)) +
      rect (j+1) t h * power (j+1+h) := by
  apply mul_right_cancel₀ (BalanceLaw.f_pos t).ne'
  rw [add_mul,add_pivot j t _ ht,repeat_pivot]
  have ht' : f t = power (h+1) * f (t-(h+1)) + f h := by
    change 1-power (t+1) = power (h+1) * (1-power (t-(h+1)+1)) + (1-power (h+1))
    have hp : power (t+1) = power (h+1)*power (t-(h+1)+1) := by
      rw [← power_sum,show h+1+(t-(h+1)+1)=t+1 by omega]
    rw [hp]
    ring
  rw [ht']
  ring

end
end PrimeMatrix.Community
/-! Identify the recursion with random-label recovery and separate the
zero label from the fixed-nonzero reference quantity in PR01. -/
namespace PrimeMatrix.Community
noncomputable section
open Finset Filter Topology LastColumns

def mix (j t : ℕ) (u : ℕ → ℝ) := ∑ h ∈ range (t+1), rect j t h * u h

theorem slide (a b c : ℕ → ℝ) (t : ℕ) (h0 : a 0 = b 0)
    (ht : a (t+1) = c t) (hm : ∀ h < t, a (h+1) = b (h+1) + c h) :
    ∑ i ∈ range (t+1+1), a i = ∑ i ∈ range (t+1), (b i + c i) := by
  have hs : ∑ i ∈ range t, a (i+1) = ∑ i ∈ range t, (b (i+1) + c i) :=
    sum_congr rfl fun i hi => hm _ (mem_range.mp hi)
  rw [sum_range_succ a,sum_range_succ' a,hs,h0,ht,sum_add_distrib,
    sum_add_distrib,sum_range_succ' b,sum_range_succ c]
  ring

theorem mix_next (j t : ℕ) (u : ℕ → ℝ) :
    mix j (t+1) u = mix (j+1) t (fun h => f (j+h) * u h + power (j+1+h) * u (h+1)) := by
  unfold mix
  simp_rw [mul_add,← mul_assoc]
  apply slide (fun h => rect j (t+1) h * u h)
    (fun h => rect (j+1) t h * f (j+h) * u h)
    (fun h => rect (j+1) t h * power (j+1+h) * u (h+1))
  · rw [rect_left]
  · rw [rect_right]
  · intro h ht
    rw [rect_mid _ _ _ ht,add_mul]

theorem mix_zero (j : ℕ) (u : ℕ → ℝ) : mix j 0 u = u 0 := by
  simp [mix,rect,power,Pzero,(posP j).ne']

theorem norm_mix (j t : ℕ) : mix j t (fun _ => 1) = 1 := by
  induction t generalizing j with
  | zero => rw [mix_zero]
  | succ t ih =>
    rw [mix_next,← ih (j+1)]
    congr 1
    funext h
    rw [show j+1+h=j+h+1 by omega]
    simp [f,power,ih]

theorem weighted_mix (j t : ℕ) :
    mix j t (fun h => power h * w j (j+h)) = w (j+t) (j+t) := by
  induction t generalizing j with
  | zero => rw [mix_zero]; simp [power]
  | succ t ih =>
    rw [mix_next,show j+(t+1)=j+1+t by omega,← ih (j+1)]
    congr 1
    funext h
    rw [w.eq_2,show j+(h+1)=j+1+h by omega,show j+1+h-1=j+h by omega,
      show j+1+h=j+h+1 by omega,power_succ h]
    change (1-power (j+h+1)) * _ + _ = _
    ring

theorem diagonal_mix (k : ℕ) : mix 0 k power = w k k := by
  simpa [w] using weighted_mix 0 k

def refRate (k : ℕ) : ℝ := ∑ h ∈ range (k+1),
  (P k)^2 / ((2:ℝ)^(h*h)*(P h)^2*P (k-h)) *
  (((2:ℝ)^(k-h)-1)/((2:ℝ)^k-1))

theorem square_mass (k h : ℕ) :
    (P k)^2 / ((2:ℝ)^(h*h)*(P h)^2*P (k-h)) = rect 0 k h := by
  simp only [rect,zero_add,power,div_pow,one_pow]
  ring

theorem label_factor {k h : ℕ} (hh : h ≤ k) :
    ((2:ℝ)^(k-h)-1)/((2:ℝ)^k-1) = (power h-power k)/(1-power k) := by
  have hu : (2:ℝ)^k = 2^h*2^(k-h) := by rw [← pow_add,Nat.add_sub_of_le hh]
  have hn : (2:ℝ)^k ≠ 0 := by positivity
  rw [← div_div_div_cancel_right₀ hn]
  rw [sub_div _ _ ((2:ℝ)^k),sub_div ((2:ℝ)^k) 1 _,div_self hn]
  have hp : (2:ℝ)^(k-h)/2^k = power h := by
    rw [hu,power,div_pow,one_pow]
    field_simp
  rw [hp,show (1:ℝ)/2^k = power k by simp [power]]

theorem fixed_label (k : ℕ) : refRate k = (w k k - power k) / (1 - power k) := by
  calc
    _ = ∑ h ∈ range (k+1), rect 0 k h * ((power h-power k)/(1-power k)) := by
      apply sum_congr rfl
      intro h hh
      rw [square_mass,label_factor (Nat.le_of_lt_succ (mem_range.mp hh))]
    _ = (mix 0 k power - mix 0 k (fun _ => 1) * power k) / (1 - power k) := by
      unfold mix
      simp only [div_eq_mul_inv,← mul_assoc,mul_sub,mul_one,sum_mul,sum_sub_distrib,sub_mul]
    _ = _ := by rw [norm_mix,diagonal_mix,one_mul]

end
end PrimeMatrix.Community
namespace PrimeMatrix.Community
noncomputable section
open Finset Filter Topology LastColumns
open scoped Classical

theorem label_error {k : ℕ} (hk : 1 ≤ k) :
    |w k k - refRate k| ≤ 2 * power k := by
  have hp : power k ≤ 1/2 := by
    obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le hk
    rw [hl,add_comm,power_succ]
    linarith [power_le l]
  have hu : 0 < 1 - power k := by linarith
  have hh : w k k - refRate k = (power k * (1-w k k))/(1-power k) := by
    rw [fixed_label]
    field_simp
    ring
  have hv := power_nonneg k
  have hw := sub_nonneg.mpr (w_bounds k k).2
  rw [hh,abs_of_nonneg (by positivity),div_le_iff₀ hu]
  nlinarith [mul_nonneg hv (w_bounds k k).1]

end
end PrimeMatrix.Community

namespace PrimeMatrix.Community
noncomputable section
open Finset Filter Topology LastColumns
open scoped Classical

def PR08 : Prop :=
  open scoped Classical in
  let rows := fun n : ℕ => (Finset.range n).filter fun q =>
    n < 2*q ∧ Nat.Prime q ∧ Odd q ∧ Nat.Prime (n-q) ∧ Odd (n-q)
  let sample := fun X : ℕ => (Finset.Icc 2 X).filter fun n => Even n ∧ (rows n).Nonempty
  let bit := fun q j : ℕ =>
    if ∃ x : ℕ, x < q ∧ (x*x) % q = (Nat.nth Nat.Prime j) % q then (0:ℕ) else 1
  let P := fun k : ℕ => ∏ i ∈ Finset.range k, (1 - 1/(2:ℝ)^(i+1))
  let R := fun k : ℕ => ∑ h ∈ Finset.range (k+1),
    (P k)^2 / ((2:ℝ)^(h*h)*(P h)^2*P (k-h)) *
    (((2:ℝ)^(k-h)-1)/((2:ℝ)^k-1))
  let prob := fun (n k : ℕ) (D : Fin k → Fin k → Bool) (u : Fin k → Bool) =>
   let m := (rows n).card
   let draws := (Finset.univ : Finset ((Fin k → Fin n) × (Fin k → Fin m))).filter fun t =>
    Function.Injective t.1 ∧ Function.Injective t.2 ∧ ∀ i, (t.1 i).val ∈ rows n
   let wins := draws.filter fun t => ∃ V : Finset (Fin k), ∀ j,
    (∑ i ∈ V, (bit (t.1 i).val (t.2 j).val + (D i j).toNat)) % 2 = (u j).toNat
   (wins.card:ℝ)/(draws.card:ℝ)
  ∀ η : ℝ, 0 < η → η < 1/2 → ∀ f : ℕ → ℕ, (∀ n, 1 ≤ f n) →
   (∀ b : ℕ, ∃ t : ℕ, ∀ n : ℕ, t ≤ n → b ≤ f n) →
   (∃ t : ℕ, ∀ n : ℕ, t ≤ n → (f n:ℝ) ≤ (n:ℝ)^((1:ℝ)/2-η)) →
   ∀ δ : ℝ, 0 < δ →
  ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, 8 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
  let S := sample X
  let bad := S.filter fun n =>
   let k := f n
   (rows n).card < k ∨ ∃ (D : Fin k → Fin k → Bool) (u : Fin k → Bool),
    (∃ j, u j = true) ∧ δ < |prob n k D u - R k|
  (bad.card:ℝ) < ε*S.card
-- End of PR08.

def drawProb (n k : ℕ) (D : Fin k → Fin k → Bool) (u : Fin k → Bool) : ℝ :=
  let m := (rows n).card
  let draws := (univ : Finset ((Fin k → Fin n) × (Fin k → Fin m))).filter fun t =>
    Function.Injective t.1 ∧ Function.Injective t.2 ∧ ∀ i, (t.1 i).val ∈ rows n
  let wins := draws.filter fun t => ∃ V : Finset (Fin k), ∀ j,
    (∑ i ∈ V, (bit (t.1 i).val (t.2 j).val + (D i j).toNat)) % 2 = (u j).toNat
  (wins.card:ℝ)/(draws.card:ℝ)

def thick (c : ℝ) (n : ℕ) := c*n/(Real.log n)^2 ≤ ((rows n).card:ℝ)

def AlmostThick (c : ℝ) : Prop :=
  ∀ B : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ X in atTop,
    (((sample X).filter fun n => n < B ∨ ¬thick c n).card:ℝ) < ε * (sample X).card

end
end PrimeMatrix.Community

namespace PrimeMatrix.Community
noncomputable section
open Finset Filter Topology LastColumns
open scoped Classical

def goodSizes (η δ : ℝ) (n : ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → (k:ℝ) ≤ (n:ℝ)^((1:ℝ)/2-η) →
    k ≤ (rows n).card ∧ ∀ (D : Fin k → Fin k → Bool) (u : Fin k → Bool),
      (∃ j, u j = true) → |drawProb n k D u - refRate k| ≤ δ

end
end PrimeMatrix.Community

namespace PrimeMatrix.Community
noncomputable section
open Finset Filter Topology LastColumns
open scoped Classical

def SizeDensity : Prop :=
  ∀ η : ℝ, 0 < η → η < 1/2 → ∀ δ : ℝ, 0 < δ → ∀ B : ℕ, ∀ ε : ℝ, 0 < ε →
    ∀ᶠ X in atTop, (((sample X).filter fun n => n < B ∨ ¬goodSizes η δ n).card:ℝ)
      < ε * (sample X).card

end
end PrimeMatrix.Community

namespace PrimeMatrix.Community
noncomputable section
open Finset Filter Topology LastColumns
open scoped Classical

theorem pr08_of_simultaneous (h : SizeDensity) : PR08 := by
  intro η hp hhalf f hf _ hsmall δ hd ε he
  obtain ⟨B,hB⟩ := hsmall
  obtain ⟨A,hA⟩ := eventually_atTop.mp (h η hp hhalf δ hd B ε he)
  refine ⟨max 8 A,le_max_left _ _,fun X hx => ?_⟩
  apply lt_of_le_of_lt _ (hA X ((le_max_right _ _).trans hx))
  apply Nat.cast_le.mpr
  apply card_le_card
  intro n hn
  obtain ⟨hs,hbad⟩ := mem_filter.mp hn
  refine mem_filter.mpr ⟨hs,?_⟩
  by_cases hb : n < B
  · exact Or.inl hb
  right
  intro hg
  obtain ⟨hm,hw⟩ := hg (f n) (hf n) (hB n (le_of_not_gt hb))
  rcases hbad with hlt|⟨D,u,hu,hdet⟩
  · exact (not_lt.mpr hm) hlt
  · apply not_lt.mpr (hw D u hu)
    dsimp only [refRate,P,LastColumns.f,drawProb,rows,bit]
    simp only [div_pow,one_pow]
    exact hdet

end
end PrimeMatrix.Community

namespace PrimeMatrix.Community.SieveMoment
noncomputable section
open Finset
open scoped Classical

def oddSqf (N : ℕ) : Finset ℕ := by
  letI := Classical.propDecidable
  exact (Finset.Icc 1 N).filter (fun n => Odd n ∧ Squarefree n)

def HB : Prop :=
  ∀ ε : ℝ, 0 < ε →
      ∃ C > 0, ∀ M N : ℕ, 1 ≤ M → 1 ≤ N → ∀ a b : ℕ → ℂ,
        ‖∑ m ∈ oddSqf M, ∑ n ∈ oddSqf N, a m * b n * (jacobiSym (m : ℤ) n : ℂ)‖ ≤
          C * (((M : ℝ) * (N : ℝ)) ^ ε) * (Real.sqrt (M : ℝ) + Real.sqrt (N : ℝ)) *
            Real.sqrt (∑ m ∈ oddSqf M, ‖a m‖ ^ 2) * Real.sqrt (∑ n ∈ oddSqf N, ‖b n‖ ^ 2)
-- End of HB.

def jac (m n : ℕ) : ℝ := jacobiSym (m:ℤ) n

def energy (S : Finset ℕ) (v : ℕ → ℝ) := ∑ i ∈ S, (v i)^2
def act (T : Finset ℕ) (A : ℕ → ℕ → ℝ) (v : ℕ → ℝ) (i : ℕ) :=
  ∑ j ∈ T, v j * A i j

def Bound (S T : Finset ℕ) (A : ℕ → ℕ → ℝ) (B : ℝ) : Prop :=
  ∀ u v : ℕ → ℝ, |∑ i ∈ S, ∑ j ∈ T, u i * v j * A i j| ≤
    B * Real.sqrt (energy S u) * Real.sqrt (energy T v)

def factor (C ε : ℝ) (M N : ℕ) : ℝ :=
  C * (((M:ℝ) * (N:ℝ)) ^ ε) * (Real.sqrt M + Real.sqrt N)

theorem both (h : HB) {ε : ℝ} (he : 0 < ε) :
    ∃ C > 0, ∀ M N : ℕ, 1 ≤ M → 1 ≤ N →
      Bound (oddSqf M) (oddSqf N) jac (factor C ε M N) ∧
      Bound (oddSqf N) (oddSqf M) (fun j i => jac i j) (factor C ε M N) := by
  obtain ⟨C,hC,H⟩ := h ε he
  refine ⟨C,hC,fun M N hm hn => ?_⟩
  have hb : Bound (oddSqf M) (oddSqf N) jac (factor C ε M N) := by
    intro u v
    have ha := H M N hm hn (fun i => (u i:ℂ)) (fun j => (v j:ℂ))
    have eq : (∑ i ∈ oddSqf M, ∑ j ∈ oddSqf N,
        (u i:ℂ) * (v j:ℂ) * (jacobiSym (i:ℤ) j : ℂ)) =
        ((∑ i ∈ oddSqf M, ∑ j ∈ oddSqf N, u i * v j * jac i j : ℝ):ℂ) := by
      simp only [jac,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_intCast]
    rw [eq] at ha
    simpa only [Complex.norm_real,Real.norm_eq_abs,sq_abs,energy,factor] using ha
  refine ⟨hb,fun u v => ?_⟩
  rw [sum_comm,mul_right_comm]
  simpa only [mul_comm (u _) (v _)] using hb v u

theorem square {S T : Finset ℕ} {A : ℕ → ℕ → ℝ} {B : ℝ}
    (h : Bound S T A B) (v : ℕ → ℝ) :
    energy S (act T A v) ≤ B^2 * energy T v := by
  let u := act T A v
  have hu : 0 ≤ energy S u := by unfold energy; positivity
  have hv : 0 ≤ energy T v := by unfold energy; positivity
  have eq : (∑ i ∈ S, ∑ j ∈ T, u i * v j * A i j) = energy S u := by
    refine sum_congr rfl fun i _ => ?_
    simp only [mul_assoc,← mul_sum]
    exact (sq (u i)).symm
  have ht := h u v
  rw [eq,abs_of_nonneg hu] at ht
  rcases hu.eq_or_lt with h0|hpos
  · change energy S u ≤ _
    rw [← h0]
    positivity
  · have hp := pow_le_pow_left₀ hu ht 2
    rw [mul_pow,mul_pow,Real.sq_sqrt hu,Real.sq_sqrt hv] at hp
    apply le_of_mul_le_mul_right _ hpos
    change energy S u * energy S u ≤ B^2 * energy T v * energy S u
    linarith

end
end PrimeMatrix.Community.SieveMoment


namespace PrimeMatrix
noncomputable def prime (j : ℕ) := Nat.nth Nat.Prime j
end PrimeMatrix
namespace PrimeExtension
noncomputable def symbol (q p : ℕ) := jacobiSym (p : ℤ) q
end PrimeExtension

namespace FirstSign
open PrimeExtension PrimeMatrix PrimeMatrix.Community
open scoped Classical
theorem symbol_bit {q : ℕ} (hp : q.Prime) (j : ℕ) (h : prime j ≠ q) :
    symbol q (prime j) = (-1:ℤ)^(bit q j) := by
  let : Fact q.Prime := ⟨hp⟩
  have hu : (prime j : ZMod q) ≠ 0 := by
    rw [ne_eq,ZMod.natCast_eq_zero_iff,prime,(Nat.prime_nth_prime j).dvd_iff_eq hp.ne_one]
    exact h
  have he : (∃ x : ℕ, x < q ∧ x*x % q = prime j % q) ↔ IsSquare (prime j : ZMod q) := by
    constructor
    · rintro ⟨x,_,hx⟩
      exact ⟨(x:ZMod q), by rw [← Nat.cast_mul]; exact
        (ZMod.natCast_eq_natCast_iff' _ _ q).mpr hx.symm⟩
    · rintro ⟨x,hx⟩
      refine ⟨x.val,x.val_lt,(ZMod.natCast_eq_natCast_iff' _ _ q).mp ?_⟩
      rw [Nat.cast_mul,ZMod.natCast_zmod_val,hx]
  have h0 : Even (bit q j) ↔ IsSquare (prime j : ZMod q) := by
    unfold bit
    change Even (if (∃ x : ℕ, x < q ∧ x*x % q = prime j % q) then (0:ℕ) else 1) ↔ _
    by_cases hv : IsSquare (prime j : ZMod q) <;> simp [he,hv]
  rw [symbol,← jacobiSym.legendreSym.to_jacobiSym]
  by_cases he : Even (bit q j)
  · rw [he.neg_one_pow]
    exact (legendreSym.eq_one_iff' q hu).mpr (h0.mp he)
  rw [(Nat.not_even_iff_odd.mp he).neg_one_pow]
  exact (legendreSym.eq_neg_one_iff' q).mpr (mt h0.mpr he)

end FirstSign

/-! A left-kernel sign test. The left kernel is abstracted as a finite additive
group. The character takes a relation to its product of Legendre signs. -/
namespace SignTest
noncomputable section
open Finset
open scoped Classical

variable {G : Type} [AddCommGroup G] [Fintype G]

def success (χ : G → ℝ) : ℝ := if ∀ t, χ t = 1 then 0 else 1

theorem orthogonal (χ : G → ℝ) (hm : ∀ x y, χ (x+y) = χ x * χ y)
    (h : ¬ ∀ x, χ x = 1) : ∑ x, χ x = 0 := by
  obtain ⟨a,ha⟩ := not_forall.mp h
  have he : χ a * (∑ x, χ x) = ∑ x, χ x := by
    rw [mul_sum]
    calc
      _ = ∑ x, χ ((Equiv.addLeft a) x) := by
        apply sum_congr rfl
        intro x _
        exact (hm a x).symm
      _ = _ := Equiv.sum_comp _ _
  have h0 : (χ a - 1) * (∑ x, χ x) = 0 := by rw [sub_mul,one_mul,he,sub_self]
  exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr ha)

/-- The contribution to the one-step error, scaled by the size of the left kernel. -/
theorem scaled_error (j : ℕ) (hc : Fintype.card G = 2^j) (χ : G → ℝ)
    (h0 : χ 0 = 1) (hm : ∀ x y, χ (x+y) = χ x * χ y) :
    (2:ℝ)^j * success χ - ((2:ℝ)^j-1) = -(∑ x ∈ univ.erase 0, χ x) := by
  have h := sum_erase_add univ χ (mem_univ 0)
  rw [h0] at h
  unfold success
  split
  next hχ =>
    have s : (∑ x, χ x) = (2:ℝ)^j := by simp [hχ,hc]
    linarith
  next hχ => linarith [orthogonal χ hm hχ]

/-- Averaged parity biases control the subspace test with no multiplicative
loss after normalization by the kernel size. The indexing set I need not
consist of independent trials. -/
theorem bias_bound {I : Type} (s : Finset I) (j : ℕ)
    (hc : Fintype.card G = 2^j) (χ : I → G → ℝ)
    (h0 : ∀ i ∈ s, χ i 0 = 1)
    (hm : ∀ i ∈ s, ∀ x y, χ i (x+y) = χ i x * χ i y)
    (b : ℝ) (hb : 0 ≤ b)
    (ht : ∀ x : G, x ≠ 0 → |∑ i ∈ s, χ i x| ≤ b) :
    |∑ i ∈ s, ((2:ℝ)^j * success (χ i) - ((2:ℝ)^j-1))| ≤ (2:ℝ)^j * b := by
  have he :
      (∑ i ∈ s, ((2:ℝ)^j * success (χ i) - ((2:ℝ)^j-1))) =
        ∑ i ∈ s, -(∑ x ∈ univ.erase 0, χ i x) := by
    apply sum_congr rfl
    intro i hi
    exact scaled_error j hc (χ i) (h0 i hi) (hm i hi)
  rw [he,sum_neg_distrib,abs_neg,sum_comm]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _x ∈ (univ : Finset G).erase 0, b := by
      apply sum_le_sum
      intro x hx
      exact ht x (mem_erase.mp hx).1
    _ ≤ (2:ℝ)^j * b := by
      rw [sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ hb
      have hcard : ((univ : Finset G).erase 0).card ≤ 2^j := by
        rw [← hc, ← card_univ]
        exact card_erase_le
      exact_mod_cast hcard
end
end SignTest

/-! A finite comparison on a tree of conditional column draws.
Branch tests need only hold at reachable nodes.  The two tests may depend
on the whole history.  No independence of the individual bits is assumed. -/
namespace PrimeMatrix.Community.Walk
open Finset
noncomputable section
open scoped Classical

def ideal (θ φ : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, d => φ d
  | j+1, d => (1 - power d) * ideal θ φ j (d-1) +
      power d * θ (j+1) * ideal θ φ j d

def UnitRange (f : ℕ → ℝ) : Prop := ∀ i, 0 ≤ f i ∧ f i ≤ 1

theorem ideal_bounds {θ φ : ℕ → ℝ} (ht : UnitRange θ) (hf : UnitRange φ)
    (j d : ℕ) : 0 ≤ ideal θ φ j d ∧ ideal θ φ j d ≤ 1 := by
  induction j generalizing d with
  | zero => exact hf _
  | succ j ih =>
    have hp := (power_bounds d).1
    have hq := sub_nonneg.mpr (power_bounds d).2
    have h := mul_nonneg hp (ht (j+1)).1
    rw [ideal]
    exact ⟨add_nonneg (mul_nonneg hq (ih _).1) (mul_nonneg h (ih _).1),
      by linarith [mul_le_of_le_one_right hq (ih (d-1)).2,
        mul_le_of_le_one_right h (ih d).2, mul_le_of_le_one_right hp (ht (j+1)).2]⟩

theorem special (j d : ℕ) :
    ideal (fun _ => 1/2) (fun _ => 1) j d = w j d := by
  induction j generalizing d with
  | zero => rfl
  | succ j ih => rw [ideal,w,ih,ih]; ring

variable {α : Type*}

def av (s : Finset α) (f : α → ℝ) : ℝ := (∑ x ∈ s, f x) / s.card

theorem av_diff {s : Finset α} (hs : s.Nonempty) {f g : α → ℝ} {b : ℝ}
    (h : ∀ x ∈ s, |f x - g x| ≤ b) : |av s f - av s g| ≤ b := by
  have hp : (0:ℝ) < s.card := by exact_mod_cast card_pos.mpr hs
  rw [av,av,← sub_div,← sum_sub_distrib,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum h).trans ?_)
  simp [mul_comm]

structure Tests (α : Type*) where
  dep : List α → α → Prop
  keep : List α → α → Prop

def branch (t : Tests α) (h : List α) (x : α) (a b : ℝ) : ℝ :=
  if t.dep h x then (if t.keep h x then b else 0) else a

def D (t : Tests α) (h : List α) (x : α) : ℝ := if t.dep h x then 1 else 0
def B (t : Tests α) (h : List α) (x : α) : ℝ :=
  if t.dep h x ∧ t.keep h x then 1 else 0

theorem split_av {s : Finset α} (hs : s.Nonempty) (t : Tests α) (h : List α) (a b : ℝ) :
    av s (fun x => branch t h x a b) = (1-av s (D t h))*a + av s (B t h)*b := by
  have hp : (0:ℝ) < s.card := by exact_mod_cast card_pos.mpr hs
  have eq (x : α) : branch t h x a b = (1 - D t h x)*a + B t h x*b := by
    by_cases hd : t.dep h x <;> by_cases hb : t.keep h x <;> simp [D,B,branch,hd,hb]
  simp only [av,eq,sum_add_distrib,← sum_mul,sum_sub_distrib,sum_const,nsmul_eq_mul]
  field_simp

def actual (s : Finset α) (t : Tests α) (φ : ℕ → ℝ) :
    ℕ → ℕ → List α → ℝ
  | 0, d, _ => φ d
  | j+1, d, h => av s fun x => branch t h x
      (actual s t φ j (d-1) (x::h)) (actual s t φ j d (x::h))

def calibrated (s : Finset α) (t : Tests α) (θ : ℕ → ℝ) (δ : ℝ) :
    ℕ → ℕ → List α → Prop
  | 0, _, _ => True
  | j+1, d, h => |av s (D t h) - power d| ≤ δ ∧
      |av s (B t h) - power d*θ (j+1)| ≤ δ ∧
      ∀ x ∈ s, (¬t.dep h x → calibrated s t θ δ j (d-1) (x::h)) ∧
        (t.dep h x → t.keep h x → calibrated s t θ δ j d (x::h))

theorem comparison {s : Finset α} (hs : s.Nonempty) (t : Tests α) {θ φ : ℕ → ℝ}
    (ht : UnitRange θ) (hf : UnitRange φ) {δ : ℝ} (he : 0 ≤ δ)
    {j d : ℕ} {h : List α} (hc : calibrated s t θ δ j d h) :
    |actual s t φ j d h - ideal θ φ j d| ≤ 2 * j * δ := by
  induction j generalizing d h with
  | zero => simp [ideal,actual]
  | succ j ih =>
    rw [calibrated] at hc
    obtain ⟨hd,hb,hx⟩ := hc
    rw [actual,ideal]
    apply (abs_sub_le _ (av s (fun x => branch t h x
      (ideal θ φ j (d-1)) (ideal θ φ j d))) _).trans
    have hr : 2 * ((j+1:ℕ):ℝ) * δ = 2 * j * δ + (δ+δ) := by push_cast; ring
    rw [hr]
    apply add_le_add
    · apply av_diff hs
      intro x hxs
      by_cases hh : t.dep h x
      · by_cases hk : t.keep h x
        · simp only [branch,ite_eq_left hh,ite_eq_left hk]
          exact ih ((hx x hxs).2 hh hk)
        · simp only [branch,ite_eq_left hh,ite_eq_right hk,sub_self,abs_zero]
          positivity
      · simp only [branch,ite_eq_right hh]
        exact ih ((hx x hxs).1 hh)
    · rw [split_av hs]
      have ha := ideal_bounds ht hf j (d-1)
      have hz := ideal_bounds ht hf j d
      have heq : (1-av s (D t h))*ideal θ φ j (d-1) + av s (B t h)*ideal θ φ j d -
          ((1-power d)*ideal θ φ j (d-1) + power d*θ (j+1)*ideal θ φ j d) =
          (av s (B t h)-power d*θ (j+1))*ideal θ φ j d -
          (av s (D t h)-power d)*ideal θ φ j (d-1) := by ring
      rw [heq]
      apply (abs_sub _ _).trans
      rw [abs_mul,abs_mul,abs_of_nonneg ha.1,abs_of_nonneg hz.1]
      exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) hz.2).trans hb)
        ((mul_le_of_le_one_right (abs_nonneg _) ha.2).trans hd)

end
end PrimeMatrix.Community.Walk

/-! Transfer from character means to affine tests.  The group G indexes
the linear tests in a system. A violation makes the character nontrivial. -/
namespace PrimeMatrix.Community.Walk
open Finset
noncomputable section
open scoped Classical
variable {α G : Type} [AddCommGroup G] [Fintype G]

theorem coset_error {s : Finset α} (hs : s.Nonempty)
    (χ : α → G → ℝ) (event : α → ℝ) (hm : ∀ x ∈ s, ∀ u v, χ x (u+v) = χ x u * χ x v)
    (hz : ∀ x ∈ s, χ x 0 = 1)
    (he : ∀ x ∈ s, event x = if ∀ u, χ x u = 1 then 1 else 0)
    {δ : ℝ} (hn : 0 ≤ δ) (hb : ∀ u : G, u ≠ 0 → |av s (fun x => χ x u)| ≤ δ) :
    |av s event - 1 / (Fintype.card G:ℝ)| ≤ δ := by
  have hp : (0:ℝ) < s.card := by exact_mod_cast card_pos.mpr hs
  have hg : (0:ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have eq (x : α) (hx : x ∈ s) : event x * (Fintype.card G:ℝ) = ∑ u, χ x u := by
    rw [he x hx]
    by_cases h : ∀ u, χ x u = 1
    · simp [h]
    · rw [ite_eq_right h,zero_mul,SignTest.orthogonal _ (hm x hx) h]
  have heq : av s event = av univ (fun u => av s fun x => χ x u) := by
    unfold av
    simp only [card_univ,div_eq_mul_inv,← sum_mul]
    rw [sum_comm,mul_right_comm (∑ _ ∈ s, _) _ _]
    congr 1
    rw [sum_mul]
    apply sum_congr rfl
    intro x hx
    rw [← eq x hx,mul_inv_cancel_right₀ hg.ne']
  have hzero : av (univ : Finset G) (fun u => if u = 0 then 1 else 0) =
      1/(Fintype.card G:ℝ) := by simp [av]
  rw [heq,← hzero]
  apply av_diff univ_nonempty
  intro u _
  by_cases hu : u = 0
  · subst u
    have hsum : (∑ x ∈ s, χ x 0) = ∑ _x ∈ s, (1:ℝ) := sum_congr rfl hz
    simpa [av,hsum,hp.ne'] using hn
  · simpa [hu] using hb u hu

/-- Two independently specified character certificates give the two tests
required in the column walk. Empty events have a separate zero case. -/
def Certified (s : Finset α) (e : α → ℝ) (p δ : ℝ) : Prop :=
  (p = 0 ∧ ∀ x ∈ s, e x = 0) ∨
    ∃ (H : Type) (_ : AddCommGroup H) (_ : Fintype H) (χ : α → H → ℝ),
      p = 1/(Fintype.card H:ℝ) ∧
      (∀ x ∈ s, ∀ u v, χ x (u+v) = χ x u * χ x v) ∧
      (∀ x ∈ s, χ x 0 = 1) ∧
      (∀ x ∈ s, e x = if ∀ u, χ x u = 1 then 1 else 0) ∧
      ∀ u : H, u ≠ 0 → |av s (fun x => χ x u)| ≤ δ

theorem certified_error {s : Finset α} (hs : s.Nonempty) {e : α → ℝ} {p δ : ℝ}
    (hn : 0 ≤ δ) (h : Certified s e p δ) : |av s e - p| ≤ δ := by
  rcases h with ⟨rfl,h⟩|⟨H,inst,ft,χ,rfl,hm,hz,he,hb⟩
  · simpa [av,sum_eq_zero h] using hn
  · exact coset_error hs χ e hm hz he hn hb

def witnesses (s : Finset α) (t : Tests α) (θ : ℕ → ℝ) (δ : ℝ) :
    ℕ → ℕ → List α → Prop
  | 0, _, _ => True
  | j+1, d, h => Certified s (D t h) (power d) δ ∧
      Certified s (B t h) (power d*θ (j+1)) δ ∧
      ∀ x ∈ s, (¬t.dep h x → witnesses s t θ δ j (d-1) (x::h)) ∧
        (t.dep h x → t.keep h x → witnesses s t θ δ j d (x::h))

theorem from_characters {s : Finset α} (hs : s.Nonempty) {t : Tests α} {θ φ : ℕ → ℝ}
    (ht : UnitRange θ) (hf : UnitRange φ) {δ : ℝ} (hn : 0 ≤ δ)
    {j d : ℕ} {h : List α} (hw : witnesses s t θ δ j d h) :
    |actual s t φ j d h - ideal θ φ j d| ≤ 2 * j * δ := by
  apply comparison hs t ht hf hn
  induction j generalizing d h with
  | zero => trivial
  | succ j ih =>
    rw [witnesses] at hw
    rw [calibrated]
    exact ⟨certified_error hs hn hw.1,certified_error hs hn hw.2.1,
      fun x hx => ⟨fun h1 => ih ((hw.2.2 x hx).1 h1),
        fun h1 h2 => ih ((hw.2.2 x hx).2 h1 h2)⟩⟩

end
end PrimeMatrix.Community.Walk

/-! A Walsh bias bound for any nonzero linear form gives a certificate
for every translate of every subspace, with no loss in its codimension. -/
namespace PrimeMatrix.Community.Walk
open Finset Module
noncomputable section
open scoped Classical
abbrev F := ZMod 2
variable {V α : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]

def sign (x : F) : ℝ := if x = 0 then 1 else -1
theorem sign_one (x : F) : sign x = 1 ↔ x = 0 := by by_cases h : x = 0 <;> norm_num [sign,h]
theorem sign_add (x y : F) : sign (x+y) = sign x * sign y := by
  have h : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases h x with rfl|rfl <;> rcases h y with rfl|rfl <;>
    simp only [show (1:F)+1 = 0 by decide,add_zero,zero_add] <;> norm_num [sign]

def Bias (s : Finset α) (col : α → V) (δ : ℝ) : Prop :=
  ∀ l : Dual F V, l ≠ 0 → |av s (fun x => sign (l (col x)))| ≤ δ

omit [FiniteDimensional F V] in
theorem bias_translate {s : Finset α} {col : α → V} {δ : ℝ}
    (hb : Bias s col δ) (v : V) : Bias s (fun x => col x + v) δ := by
  intro l hl
  have ha : |sign (l v)| = 1 := by unfold sign; split <;> norm_num
  simp only [map_add,sign_add,av,← sum_mul,mul_div_right_comm _ (sign (l v)),
    abs_mul,ha,mul_one]
  exact hb l hl

def cod (W : Submodule F V) := finrank F V - finrank F W

theorem affine_cert {s : Finset α} {col : α → V} {δ : ℝ}
    (hb : Bias s col δ) (W : Submodule F V) (v : V) (e : α → ℝ)
    (he : ∀ x ∈ s, e x = if col x - v ∈ W then 1 else 0) :
    Certified s e (power (cod W)) δ := by
  let H := W.dualAnnihilator
  let : Finite H := Module.finite_of_finite F
  let : Fintype H := Fintype.ofFinite H
  right
  refine ⟨↥H,inferInstance,inferInstance,
    (fun x l => sign (l.val (col x - v))),?_,?_,?_,?_,?_⟩
  · have hh : finrank F H = cod W := by
      have h := Subspace.finrank_add_finrank_dualAnnihilator_eq W
      unfold cod
      dsimp [H]
      omega
    rw [Module.card_eq_pow_finrank (K:=F),hh,ZMod.card,Nat.cast_pow,power,div_pow,one_pow]
    norm_num
  · intro x _ a b
    exact sign_add _ _
  · intro x _
    change sign (0:F) = 1
    exact (sign_one _).2 rfl
  · intro x hx
    have hi : (∀ l : H, sign (l.val (col x-v)) = 1) ↔ col x-v ∈ W := by
      rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
      simp only [sign_one]
      exact ⟨fun h l hl => h ⟨l,hl⟩,fun h l => h l.val l.property⟩
    simp only [he x hx,hi]
  · intro l hl
    have hh : l.val ≠ 0 := fun h => hl (Subtype.ext h)
    simpa only [sub_eq_add_neg] using bias_translate hb (-v) l.val hh

end
end PrimeMatrix.Community.Walk

/-! Joint recovery at a live initial segment. S is the span of previously read
columns. g sends each such column to its prescribed tuple of label bits.
An extension witnesses that all these labels are still recoverable. -/
namespace PrimeMatrix.Community.Walk
open Finset Module
noncomputable section
open scoped Classical
variable {V W α : Type} [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] {S : Submodule F V}

def Can (g : S →ₗ[F] W) (b : W) (c : V) : Prop :=
  ∃ T : V →ₗ[F] W, T.comp S.subtype = g ∧ T c = b

theorem free_step (g : S →ₗ[F] W) (b : W) {c : V} (hc : c ∉ S) : Can g b c :=
  g.exists_extend_of_notMem hc b

theorem on_span (g : S →ₗ[F] W) (b : W) (c : V) :
    (c ∈ S ∧ Can g b c) ↔ ∃ x : S, x.val = c ∧ g x = b := by
  constructor
  · rintro ⟨hc,T,ht,hb⟩
    refine ⟨⟨c,hc⟩,rfl,?_⟩
    rw [← ht]
    exact hb
  · rintro ⟨x,rfl,rfl⟩
    obtain ⟨T,ht⟩ := g.exists_extend
    exact ⟨x.property,T,ht,LinearMap.congr_fun ht x⟩

def slice (g : S →ₗ[F] W) : Submodule F V := g.ker.map S.subtype

theorem keep_coset (g : S →ₗ[F] W) (v : S) (c : V) :
    (c ∈ S ∧ Can g (g v) c) ↔ c - v.val ∈ slice g := by
  rw [on_span,slice,Submodule.mem_map]
  constructor
  · rintro ⟨x,rfl,hx⟩
    exact ⟨x-v,LinearMap.mem_ker.mpr (by rw [map_sub,hx,sub_self]),rfl⟩
  · rintro ⟨x,hx,h⟩
    refine ⟨x+v,?_,?_⟩
    · change S.subtype x + v.val = c
      rw [h,sub_add_cancel]
    · rw [map_add,LinearMap.mem_ker.mp hx,zero_add]

variable [FiniteDimensional F V]

theorem slice_cod (g : S →ₗ[F] W) : cod (slice g) = cod S + finrank F g.range := by
  have h := (Submodule.equivMapOfInjective S.subtype S.subtype_injective g.ker).finrank_eq
  have h1 := g.finrank_range_add_finrank_ker
  have h2 := S.finrank_le
  unfold cod slice
  omega

theorem free_cod {c : V} (hc : c ∉ S) :
    cod (S ⊔ Submodule.span F {c}) = cod S - 1 := by
  unfold cod
  rw [Submodule.finrank_sup_span_singleton hc]
  omega

def factor (g : S →ₗ[F] W) (b : W) : ℝ :=
  if b ∈ g.range then power (finrank F g.range) else 0

omit [FiniteDimensional F V] in
theorem factor_bounds (g : S →ₗ[F] W) (b : W) : 0 ≤ factor g b ∧ factor g b ≤ 1 := by
  unfold factor
  split
  · exact power_bounds _
  · norm_num

theorem column_certificates {s : Finset α} {col : α → V} {δ : ℝ}
    (hb : Bias s col δ) (g : S →ₗ[F] W) (b : W) (mask : V) :
    Certified s (fun x => if col x + mask ∈ S then 1 else 0) (power (cod S)) δ ∧
    Certified s (fun x => if col x + mask ∈ S ∧ Can g b (col x + mask) then 1 else 0)
      (power (cod S) * factor g b) δ := by
  have hu := bias_translate hb mask
  constructor
  · exact affine_cert hu S 0 _ (fun _ _ => by simp)
  · by_cases h : b ∈ g.range
    · obtain ⟨v,rfl⟩ := LinearMap.mem_range.mp h
      rw [factor,ite_eq_left h,← power_sum,← slice_cod]
      exact affine_cert hu (slice g) v _ (fun x _ => by simp only [keep_coset])
    · left
      refine ⟨by simp [factor,h],fun x _ => ?_⟩
      apply ite_eq_right
      intro hw
      obtain ⟨y,_,hy⟩ := (on_span _ _ _).mp hw
      exact h (LinearMap.mem_range.mpr ⟨y,hy⟩)

end
end PrimeMatrix.Community.Walk

/-! The complete state of an affine recovery problem is the set of
linear maps satisfying all exposed equations and the column span. -/
namespace PrimeMatrix.Community.Walk
open Finset Module
noncomputable section
open scoped Classical
variable {V W : Type} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {S : Submodule F V}

def lifts (g : S →ₗ[F] W) : Set (V →ₗ[F] W) := {T | T.comp S.subtype = g}
def requireAt (A : Set (V →ₗ[F] W)) (c : V) (b : W) := {T | T ∈ A ∧ T c = b}
def grow (S : Submodule F V) (c : V) := S ⊔ Submodule.span F {c}

theorem lifts_live (g : S →ₗ[F] W) : (lifts g).Nonempty := g.exists_extend
theorem killed (g : S →ₗ[F] W) {b : W} {c : V} (h : ¬ Can g b c) :
    requireAt (lifts g) c b = ∅ :=
  Set.eq_empty_of_forall_notMem fun T ht => h ⟨T,ht⟩

theorem grow_eq {c : V} (h : c ∈ S) : grow S c = S :=
  sup_eq_left.mpr (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr h))

theorem next_live (g : S →ₗ[F] W) {b : W} {c : V} (h : Can g b c) :
    ∃ g' : grow S c →ₗ[F] W, requireAt (lifts g) c b = lifts g' ∧
      g'.range = grow g.range b := by
  obtain ⟨T,ht,rfl⟩ := h
  let R := grow S c
  have hm : S ≤ R := le_sup_left
  have hc : c ∈ R := (le_sup_right : Submodule.span F {c} ≤ R)
    (Submodule.subset_span (Set.mem_singleton c))
  subst g
  refine ⟨T.comp R.subtype,?_,?_⟩
  · ext A
    change (A.comp S.subtype = T.comp S.subtype ∧ A c = T c) ↔ A.comp R.subtype = T.comp R.subtype
    constructor
    · rintro ⟨ha,hb⟩
      apply LinearMap.ext
      intro v
      obtain ⟨w,hw,y,hy,he⟩ := Submodule.mem_sup.mp v.property
      obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hy
      change A v.val = T v.val
      have hw' : A w = T w := LinearMap.congr_fun ha ⟨w,hw⟩
      rw [← he,map_add,map_add,map_smul,map_smul,hw',hb]
    · intro ha
      exact ⟨LinearMap.ext fun w => LinearMap.congr_fun ha ⟨w.val,hm w.property⟩,
        LinearMap.congr_fun ha ⟨c,hc⟩⟩
  · apply le_antisymm
    · rintro y ⟨v,rfl⟩
      obtain ⟨w,hw,z,hz,he⟩ := Submodule.mem_sup.mp v.property
      obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hz
      change T v.val ∈ _
      rw [← he,map_add,map_smul]
      exact Submodule.mem_sup.mpr ⟨_,⟨⟨w,hw⟩,rfl⟩,_,Submodule.mem_span_singleton.mpr ⟨a,rfl⟩,rfl⟩
    · apply sup_le
      · rintro y ⟨v,rfl⟩
        exact ⟨⟨v.val,hm v.property⟩,rfl⟩
      · apply Submodule.span_le.mpr
        exact Set.singleton_subset_iff.mpr ⟨⟨c,hc⟩,rfl⟩

variable {α : Type}

/-- The sample at each step is uniform in s. The newest column at step j
is C j x. With zero steps left we test feasibility and the final corank. -/
def play (s : Finset α) (C : ℕ → α → V) (b : ℕ → W) (φ : ℕ → ℝ) :
    ℕ → Submodule F V → Set (V →ₗ[F] W) → ℝ
  | 0, S, A => if A.Nonempty then φ (cod S) else 0
  | j+1, S, A => av s fun x => play s C b φ j (grow S (C (j+1) x))
      (requireAt A (C (j+1) x) (b (j+1)))

theorem play_empty (s : Finset α) (C : ℕ → α → V) (b : ℕ → W) (φ : ℕ → ℝ)
    (j : ℕ) (S : Submodule F V) : play s C b φ j S ∅ = 0 := by
  induction j generalizing S with
  | zero => simp [play]
  | succ j ih =>
    have he (c : V) (y : W) : requireAt ∅ c y = ∅ := by ext; simp [requireAt]
    simp [play,he,ih,av]

end
end PrimeMatrix.Community.Walk

/-! A joint recovery theorem for arbitrary label systems and final
rank tests. Only the Walsh bounds on individual column distributions
are inputs. The schedule of label spans is deterministic. -/
namespace PrimeMatrix.Community.Walk
open Finset Module
noncomputable section
open scoped Classical
variable {V W α : Type} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]

def schedule (R : ℕ → Submodule F W) (b : ℕ → W) (j : ℕ) : ℝ :=
  if b j ∈ R j then power (finrank F (R j)) else 0

theorem schedule_bounds (R : ℕ → Submodule F W) (b : ℕ → W) :
    UnitRange (schedule R b) := by
  intro j
  unfold schedule
  split
  · exact power_bounds _
  · norm_num

variable [FiniteDimensional F V]

theorem joint_comparison {s : Finset α} (hs : s.Nonempty) {δ : ℝ} (he : 0 ≤ δ)
    (C : ℕ → α → V) (b : ℕ → W) (R : ℕ → Submodule F W) {φ : ℕ → ℝ}
    (hf : UnitRange φ) {j : ℕ} (hb : ∀ i < j, Bias s (C (i+1)) δ)
    (hr : ∀ i < j, R i = grow (R (i+1)) (b (i+1)))
    {S : Submodule F V} (g : S →ₗ[F] W) (hg : g.range = R j) :
    |play s C b φ j S (lifts g) - ideal (schedule R b) φ j (cod S)| ≤ 2 * j * δ := by
  induction j generalizing S with
  | zero => simp [play,ideal,lifts_live]
  | succ j ih =>
    let θ := schedule R b
    let t : Tests α := ⟨fun _ x => C (j+1) x ∈ S, fun _ x => Can g (b (j+1)) (C (j+1) x)⟩
    let a := ideal θ φ j (cod S-1)
    let z := ideal θ φ j (cod S)
    have ht := schedule_bounds R b
    have ha : 0 ≤ a ∧ a ≤ 1 := ideal_bounds ht hf j (cod S-1)
    have hz : 0 ≤ z ∧ z ≤ 1 := ideal_bounds ht hf j (cod S)
    have ht' : factor g (b (j+1)) = θ (j+1) := by
      exact congrArg (fun p : Submodule F W => if b (j+1) ∈ p then power (finrank F p) else 0) hg
    have hc := column_certificates (hb j (Nat.lt_succ_self j)) g (b (j+1)) 0
    simp only [add_zero,ht'] at hc
    have hd : |av s (D t []) - power (cod S)| ≤ δ := certified_error hs he hc.1
    have hk : |av s (B t []) - power (cod S)*θ (j+1)| ≤ δ := certified_error hs he hc.2
    have recStep (x : α) (hx : Can g (b (j+1)) (C (j+1) x)) :
        |play s C b φ j (grow S (C (j+1) x))
          (requireAt (lifts g) (C (j+1) x) (b (j+1))) -
            ideal θ φ j (cod (grow S (C (j+1) x)))| ≤ 2 * j * δ := by
      obtain ⟨g',hl,hg'⟩ := next_live g hx
      rw [hl]
      exact ih (fun i hi => hb i (by omega)) (fun i hi => hr i (by omega))
        g' (by rw [hg',hg,hr j (Nat.lt_succ_self j)])
    rw [play,ideal]
    apply (abs_sub_le _ (av s (fun x => branch t [] x a z)) _).trans
    rw [show 2 * ((j+1:ℕ):ℝ) * δ = 2*j*δ + (δ+δ) by push_cast; ring]
    apply add_le_add
    · apply av_diff hs
      intro x _
      by_cases hh : C (j+1) x ∈ S
      · by_cases h1 : Can g (b (j+1)) (C (j+1) x)
        · have h2 := recStep x h1
          simp only [branch,t,hh,h1,ite_true]
          rwa [show z = ideal θ φ j (cod (grow S (C (j+1) x))) by rw [grow_eq hh]]
        · simp only [branch,t,hh,h1,killed g h1,play_empty,ite_true,ite_false,sub_self,abs_zero]
          positivity
      · have h2 := recStep x (free_step g _ hh)
        simp only [branch,t,hh,ite_false]
        rw [show a = ideal θ φ j (cod (grow S (C (j+1) x))) from
          congrArg (ideal θ φ j) (free_cod hh).symm]
        exact h2
    · rw [split_av hs]
      change |(1-av s (D t []))*a + av s (B t [])*z -
        ((1-power (cod S))*a + power (cod S)*θ (j+1)*z)| ≤ δ+δ
      rw [show (1-av s (D t []))*a + av s (B t [])*z -
          ((1-power (cod S))*a + power (cod S)*θ (j+1)*z) =
          (av s (B t [])-power (cod S)*θ (j+1))*z -
          (av s (D t [])-power (cod S))*a by ring]
      apply (abs_sub _ _).trans
      rw [abs_mul,abs_mul,abs_of_nonneg ha.1,abs_of_nonneg hz.1]
      exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) hz.2).trans hk)
        ((mul_le_of_le_one_right (abs_nonneg _) ha.2).trans hd)

end
end PrimeMatrix.Community.Walk


/- PrimeMatrix.Pr8Symmetric -/
/-! Signed elementary symmetric sums. No repeated-prime tuples are used. -/
namespace Subtable
noncomputable section
open Finset
open scoped Classical
variable {α : Type} {Q : Finset α} {f : α → ℝ}

def E (Q : Finset α) (f : α → ℝ) (r : ℕ) :=
  ∑ S ∈ Q.powersetCard r, ∏ p ∈ S, f p

theorem edge (Q : Finset α) (r : ℕ) (g : Finset α → α → ℝ) :
    (∑ S ∈ Q.powersetCard r, ∑ p ∈ Q \ S, g S p) =
      ∑ T ∈ Q.powersetCard (r+1), ∑ p ∈ T, g (T.erase p) p := by
  rw [sum_sigma',sum_sigma']
  refine sum_bij' (fun a _ => ⟨insert a.2 a.1,a.2⟩) (fun b _ => ⟨b.1.erase b.2,b.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨S,p⟩ h
    obtain ⟨hs,hp⟩ := mem_sigma.mp h
    obtain ⟨hi,hj⟩ := mem_powersetCard.mp hs
    obtain ⟨hk,hl⟩ := mem_sdiff.mp hp
    exact mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨insert_subset hk hi,
      (card_insert_of_notMem hl).trans (congrArg Nat.succ hj)⟩,mem_insert_self _ _⟩
  · rintro ⟨T,p⟩ h
    obtain ⟨hs,hp⟩ := mem_sigma.mp h
    obtain ⟨hi,hj⟩ := mem_powersetCard.mp hs
    exact mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨(erase_subset _ _).trans hi,by
      rw [card_erase_of_mem hp,hj,Nat.add_sub_cancel]⟩,
      mem_sdiff.mpr ⟨hi hp,notMem_erase _ _⟩⟩
  · rintro ⟨S,p⟩ h
    have hh : p ∉ S := (mem_sdiff.mp (mem_sigma.mp h).2).2
    simp [hh]
  · rintro ⟨T,p⟩ h
    have hh : p ∈ T := (mem_sigma.mp h).2
    simp [hh]
  rintro ⟨S,p⟩ h
  have hh : p ∉ S := (mem_sdiff.mp (mem_sigma.mp h).2).2
  simp [hh]

theorem add_outside (Q : Finset α) (f : α → ℝ) (r : ℕ) :
    (∑ S ∈ Q.powersetCard r, ∑ p ∈ Q \ S, f p * ∏ a ∈ S, f a) =
      (r+1:ℝ) * E Q f (r+1) := by
  rw [edge Q r (fun S p => f p * ∏ a ∈ S, f a),E,mul_sum]
  refine sum_congr rfl fun T ht => ?_
  rw [sum_congr rfl (fun p hp => mul_prod_erase _ f hp),sum_const,nsmul_eq_mul,
    (mem_powersetCard.mp ht).2,Nat.cast_add,Nat.cast_one]

theorem add_inside (hf : ∀ p ∈ Q, (f p)^2 = 1) (r : ℕ) :
    (∑ T ∈ Q.powersetCard (r+1), ∑ p ∈ T, f p * ∏ a ∈ T, f a) =
      ((Q.card-r:ℕ):ℝ) * E Q f r := by
  let g (S : Finset α) (_p : α) := ∏ a ∈ S, f a
  calc
    _ = ∑ T ∈ Q.powersetCard (r+1), ∑ p ∈ T, g (T.erase p) p := by
      refine sum_congr rfl fun T ht => sum_congr rfl fun p hp => ?_
      have h := hf p ((mem_powersetCard.mp ht).1 hp)
      rw [← mul_prod_erase T f hp,← mul_assoc,← sq,h,one_mul]
    _ = _ := by
      rw [← edge Q r g,E,mul_sum]
      refine sum_congr rfl fun S hs => ?_
      obtain ⟨hi,hj⟩ := mem_powersetCard.mp hs
      simp [g,card_sdiff_of_subset hi,hj]

theorem rec_signed (hf : ∀ p ∈ Q, (f p)^2 = 1) (r : ℕ) :
    (∑ p ∈ Q, f p) * E Q f (r+1) =
      (r+2:ℝ) * E Q f (r+2) + ((Q.card-r:ℕ):ℝ) * E Q f r := by
  rw [← add_inside hf r,show (r+2:ℝ)=((r+1:ℕ):ℝ)+1 by push_cast;ring,
    ← add_outside Q f (r+1),← sum_add_distrib,E,mul_sum]
  refine sum_congr rfl fun T ht => ?_
  rw [sum_mul]
  exact (sum_sdiff (mem_powersetCard.mp ht).1).symm

theorem E_zero (Q : Finset α) (f : α → ℝ) : E Q f 0 = 1 := by simp [E]

theorem E_one (Q : Finset α) (f : α → ℝ) : E Q f 1 = ∑ p ∈ Q, f p := by
  simpa [E_zero] using (add_outside Q f 0).symm

theorem growth {b : ℝ} (hb : 0 < b) (hf : ∀ p ∈ Q, (f p)^2 = 1)
    (hz : 2*b ≤ |∑ p ∈ Q, f p|) (r : ℕ) (hs : (r:ℝ)*Q.card ≤ b^2) :
    b * |E Q f r| ≤ (r+1:ℝ) * |E Q f (r+1)| := by
  induction r with
  | zero => rw [E_zero,E_one,abs_one]; push_cast; linarith
  | succ r ih =>
    have hle := ih ((mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.le_succ r) : (r:ℝ) ≤ ↑(r+1:ℕ)) (Nat.cast_nonneg Q.card)).trans hs)
    have hq : (((Q.card-r:ℕ):ℝ)) * |E Q f r| ≤ b * |E Q f (r+1)| := by
      apply le_of_mul_le_mul_left _ hb
      calc
        _ = ((Q.card-r:ℕ):ℝ) * (b * |E Q f r|) := by ring
        _ ≤ ((Q.card-r:ℕ):ℝ) * ((r+1:ℝ) * |E Q f (r+1)|) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
        _ ≤ _ := by
          rw [← mul_assoc,← mul_assoc]
          apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
          rw [mul_comm,← sq]
          push_cast at hs
          exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.sub_le _ _))
            (by positivity : (0:ℝ) ≤ r+1)).trans hs
    have hu := mul_le_mul_of_nonneg_right hz (abs_nonneg (E Q f (r+1)))
    rw [← abs_mul,rec_signed hf] at hu
    have hv := hu.trans (abs_add_le _ _)
    simp only [abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ r+2),
      abs_of_nonneg (by positivity : (0:ℝ) ≤ ((Q.card-r:ℕ):ℝ))] at hv
    push_cast
    linarith

theorem amplify {b : ℝ} (hb : 0 < b) (hf : ∀ p ∈ Q, (f p)^2 = 1)
    (hz : 2*b ≤ |∑ p ∈ Q, f p|) (s : ℕ) (hs : (s:ℝ)*Q.card ≤ b^2) :
    b^s ≤ (s.factorial:ℝ)*|E Q f s| := by
  induction s with
  | zero => simp [E_zero]
  | succ s ih =>
    have h : (s:ℝ)*Q.card ≤ b^2 := (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.le_succ s) : (s:ℝ) ≤ ↑(s+1:ℕ)) (Nat.cast_nonneg Q.card)).trans hs
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ']
    exact (mul_le_mul_of_nonneg_left (ih h) hb.le).trans (by
      rw [← mul_assoc,mul_comm b, mul_assoc,mul_comm ((s:ℝ)+1),mul_assoc]
      exact mul_le_mul_of_nonneg_left (growth hb hf hz s h) (by positivity))

end
end Subtable


/- PrimeMatrix.Pr8Jacobi -/
/-! Apply the quadratic sieve only to products of distinct odd primes. -/
namespace Subtable
noncomputable section
open Finset PrimeMatrix.Community.SieveMoment
open scoped Classical
abbrev Table := ℕ → ℕ → ℝ
def tr (A : Table) : Table := fun i j => A j i
def code (I : Finset ℕ) := ∏ p ∈ I, p
def valid (n : ℕ) (Q : Finset ℕ) := ∀ q ∈ Q, Nat.Prime q ∧ Odd q ∧ q ≤ n
def signs (A : Table) (Q P : Finset ℕ) := ∀ q ∈ Q, ∀ p ∈ P, (A q p)^2 = 1
def cols (A : Table) (I : Finset ℕ) (p : ℕ) := ∏ q ∈ I, A q p
def multiplicative (A : Table) (Q P : Finset ℕ) := ∀ I ⊆ Q, ∀ J ⊆ P,
  (∏ p ∈ J, cols A I p) = A (code I) (code J)
def layer (A : Table) (Q P : Finset ℕ) (r : ℕ) :=
  ∑ I ∈ Q.powersetCard r, (E P (cols A I) r)^2

variable {n r : ℕ} {Q P : Finset ℕ} {A : Table}

theorem odd_code {I : Finset ℕ} (h : ∀ p ∈ I, Odd p) : Odd (code I) := by
  unfold code
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a I ha ih =>
    rw [prod_insert ha]
    exact (h a (mem_insert_self _ _)).mul (ih fun p hp => h p (mem_insert_of_mem hp))

theorem maps (h : valid n Q) :
    Set.MapsTo code (Q.powersetCard r) (oddSqf (n^r)) := by
  intro I hi
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hi
  have hd : (code I).primeFactors = I := Nat.primeFactors_prod fun p hp => (h p (hs hp)).1
  have hu := Nat.squarefree_prod_primeFactors (code I)
  rw [hd] at hu
  let _ := Classical.propDecidable
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨?_,?_⟩,odd_code (fun p hp => (h p (hs hp)).2.1),hu⟩
  · exact prod_pos (fun p hp => (h p (hs hp)).1.pos)
  · calc
      code I ≤ ∏ _i ∈ I, n := prod_le_prod (fun p hp => (h p (hs hp)).2.2)
      _ = _ := by rw [prod_const,hc]

theorem inject (h : valid n Q) : Set.InjOn code (Q.powersetCard r) := by
  intro I hi J hj e
  have eq (K : Finset ℕ) (hk : K ∈ Q.powersetCard r) : (code K).primeFactors = K :=
    Nat.primeFactors_prod fun p hp => (h p ((mem_powersetCard.mp hk).1 hp)).1
  exact (eq I hi).symm.trans ((congrArg Nat.primeFactors e).trans (eq J hj))

theorem jac_signs (h : valid n Q) (g : valid n P) (d : Disjoint Q P) : signs jac Q P := by
  intro q hq p hp
  have hh := (Nat.coprime_primes (h q hq).1 (g p hp).1).mpr
    (fun he => (disjoint_left.mp d hq) (he.symm ▸ hp))
  have he : Int.gcd (q:ℤ) p = 1 := by simpa [Int.gcd] using hh.gcd_eq_one
  unfold jac
  exact_mod_cast jacobiSym.sq_one he

theorem tr_signs (h : signs A Q P) : signs (tr A) P Q :=
  fun p hp q hq => h q hq p hp

theorem jac_num (I : Finset ℕ) (j : ℕ) : (∏ i ∈ I, jac i j) = jac (code I) j := by
  unfold code jac
  induction I using Finset.induction_on with
  | empty => simp [jacobiSym.one_left]
  | @insert a I ha ih =>
    rw [prod_insert ha,prod_insert ha,ih,Nat.cast_mul,jacobiSym.mul_left,Int.cast_mul]

theorem jac_den (i : ℕ) (J : Finset ℕ) (h : ∀ p ∈ J, p ≠ 0) :
    (∏ j ∈ J, jac i j) = jac i (code J) := by
  unfold code jac
  induction J using Finset.induction_on with
  | empty => simp [jacobiSym.one_right]
  | @insert a J ha ih =>
    have hj : ∀ p ∈ J, p ≠ 0 := fun p hp => h p (mem_insert_of_mem hp)
    have ht : ∏ p ∈ J, p ≠ 0 := prod_ne_zero_iff.mpr hj
    rw [prod_insert ha,prod_insert ha,ih hj,jacobiSym.mul_right' _ (h a (mem_insert_self _ _)) ht,
      Int.cast_mul]

theorem jac_mult (g : valid n P) : multiplicative jac Q P := by
  intro I _ J hj
  simp only [cols,jac_num]
  exact jac_den _ J fun p hp => (g p (hj hp)).1.ne_zero

theorem tr_mult (h : multiplicative A Q P) : multiplicative (tr A) P Q := by
  intro I hi J hj
  unfold cols tr
  rw [prod_comm]
  exact h J hj I hi

theorem layer_bound (h : valid n Q) (g : valid n P) (hm : multiplicative A Q P)
    {B : ℝ} (hb : Bound (oddSqf (n^r)) (oddSqf (n^r)) A B) :
    layer A Q P r ≤ B^2 * (P.card.choose r : ℝ) := by
  let K := (P.powersetCard r).image code
  let W := oddSqf (n^r)
  let v := fun x => if x ∈ K then (1:ℝ) else 0
  have hk : K ⊆ W := by
    intro x hx
    obtain ⟨I,hI,rfl⟩ := mem_image.mp hx
    exact maps g hI
  have he : energy W v = (P.card.choose r : ℝ) := by
    have hv (x : ℕ) : (v x)^2 = if x ∈ K then (1:ℝ) else 0 := by
      unfold v
      split <;> norm_num
    simp only [energy,hv,sum_ite_mem,inter_eq_right.mpr hk,sum_const,nsmul_eq_mul,mul_one]
    rw [show K.card = _ from card_image_of_injOn (inject g),card_powersetCard]
  have hid (I : Finset ℕ) (hi : I ∈ Q.powersetCard r) :
      E P (cols A I) r = act W A v (code I) := by
    simp only [act,v,ite_mul,one_mul,zero_mul,sum_ite_mem,inter_eq_right.mpr hk,K,
      sum_image (inject g)]
    exact sum_congr rfl fun J hJ => hm I (mem_powersetCard.mp hi).1 J (mem_powersetCard.mp hJ).1
  have hu := square hb v
  rw [he] at hu
  refine le_trans ?_ hu
  have hs : (Q.powersetCard r).image code ⊆ W := by
    intro x hx
    obtain ⟨I,hI,rfl⟩ := mem_image.mp hx
    exact maps h hI
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=fun z => (act W A v z)^2) hs
    (fun _ _ _ => sq_nonneg _))
  rw [sum_image (inject h)]
  exact le_of_eq (sum_congr rfl fun I hi => congrArg (fun x : ℝ => x^2) (hid I hi))

end
end Subtable


/- PrimeMatrix.Pr8Cover -/
/-! The exact containment factor for sampling a subset without replacement. -/
namespace Subtable
noncomputable section
open Finset
open scoped Classical
variable {M N k s : ℕ}

theorem choose_ratio (hk : k ≤ M) (hs : s ≤ k) :
    k.choose s * M^s ≤ M.choose s * k^s := by
  induction s with
  | zero => simp
  | succ s ih =>
    have ha : (k - s)*M ≤ (M - s)*k := by
      rw [Nat.sub_mul,Nat.sub_mul,mul_comm M k]
      exact Nat.sub_le_sub_left (Nat.mul_le_mul_left s hk) _
    apply le_of_mul_le_mul_right _ (show 0 < s+1 by omega)
    calc
      _ = k.choose s * M^s * ((k-s)*M) := by
        calc
          _ = (k.choose (s+1) * (s+1)) * (M^s*M) := by ring
          _ = _ := by rw [Nat.choose_succ_right_eq]; ring
      _ ≤ M.choose s * k^s * ((M-s)*k) := Nat.mul_le_mul (ih (by omega)) ha
      _ = _ := by
        have := Nat.choose_succ_right_eq M s
        calc
          _ = (M.choose s * (M-s)) * (k^s*k) := by ring
          _ = _ := by rw [← this]; ring

theorem host_ratio (hk : k ≤ M) (hs : s ≤ k) :
    (M-s).choose (k-s) * M^s ≤ M.choose k * k^s := by
  apply le_of_mul_le_mul_left _ (Nat.choose_pos (hs.trans hk))
  rw [← mul_assoc,← Nat.choose_mul hs,mul_assoc]
  exact (Nat.mul_le_mul_left _ (choose_ratio hk hs)).trans_eq (by ring)

theorem host_count {I Q : Finset ℕ} (hi : I ∈ Q.powersetCard s) :
    ((Q.powersetCard k).filter fun K => I ⊆ K).card ≤ (Q.card-s).choose (k-s) := by
  obtain ⟨hi,hc⟩ := mem_powersetCard.mp hi
  rw [← hc,← card_sdiff_of_subset hi,← card_powersetCard]
  apply card_le_card_of_injOn (fun K => K \ I)
  · intro K hK
    obtain ⟨hKm,hki⟩ := mem_filter.mp hK
    obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hKm
    exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff hsub (Subset.refl _),
      by rw [card_sdiff_of_subset hki,hcard]⟩
  · intro K hK L hL he
    exact (sdiff_union_of_subset (mem_filter.mp hK).2).symm.trans
      ((congrArg (fun T => T ∪ I) he).trans (sdiff_union_of_subset (mem_filter.mp hL).2))

theorem nested (Q : Finset ℕ) (k s : ℕ) (g : Finset ℕ → ℝ) (hg : ∀ I, 0 ≤ g I) :
    (∑ K ∈ Q.powersetCard k, ∑ I ∈ K.powersetCard s, g I) ≤
      (((Q.card-s).choose (k-s) : ℕ) : ℝ) * ∑ I ∈ Q.powersetCard s, g I := by
  have aux (K : Finset ℕ) (hk : K ∈ Q.powersetCard k) :
      (∑ I ∈ K.powersetCard s, g I) =
        ∑ I ∈ Q.powersetCard s, if I ⊆ K then g I else 0 := by
    rw [← sum_filter]
    apply sum_congr _ (fun _ _ => rfl)
    ext I
    simp only [mem_filter, mem_powersetCard]
    exact ⟨fun h => ⟨⟨h.1.trans (mem_powersetCard.mp hk).1,h.2⟩,h.1⟩,fun h => ⟨h.2,h.1.2⟩⟩
  rw [sum_congr rfl aux,sum_comm,mul_sum]
  apply sum_le_sum
  intro I hi
  rw [← sum_filter, sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (host_count hi)) (hg I)

theorem fac_choose (N : ℕ) (hs : s ≤ k) :
    (s.factorial:ℝ)^2 * (N.choose s:ℝ) ≤ (k:ℝ)^s * (N:ℝ)^s := by
  have hu := Nat.descFactorial_le_pow N s
  rw [Nat.descFactorial_eq_factorial_mul_choose] at hu
  have hv := (Nat.factorial_le_pow s).trans (Nat.pow_le_pow_left hs s)
  rw [sq,mul_assoc]
  exact_mod_cast Nat.mul_le_mul hv hu

end
end Subtable


/- PrimeMatrix.Pr8Peak -/
/-! An envelope for all nonconstant Walsh coefficients of a subtable at once. -/
namespace Subtable
noncomputable section
open Finset
open scoped Classical
variable {Q P K I : Finset ℕ} {A : Table} {s k : ℕ} {b : ℝ}

def weight (P : Finset ℕ) (A : Table) (b : ℝ) (s : ℕ) (I : Finset ℕ) :=
  (s.factorial:ℝ)^2 * (E P (cols A I) s)^2 / b^(2*s)

def total (P : Finset ℕ) (A : Table) (b : ℝ) (k : ℕ) (K : Finset ℕ) :=
  ∑ s ∈ Icc 1 k, ∑ I ∈ K.powersetCard s, weight P A b s I

def raw (P : Finset ℕ) (A : Table) (I : Finset ℕ) :=
  if I.Nonempty then |∑ p ∈ P, cols A I p| else 0

def peak (P : Finset ℕ) (A : Table) (K : Finset ℕ) :=
  K.powerset.sup' (powerset_nonempty _) (raw P A) / P.card

def avgPeak (Q P : Finset ℕ) (A : Table) (k : ℕ) :=
  (∑ K ∈ Q.powersetCard k, peak P A K) / (Q.card.choose k:ℝ)

theorem peak_ge (hi : I ⊆ K) (hne : I.Nonempty) :
    |∑ p ∈ P, cols A I p| / P.card ≤ peak P A K := by
  have h := le_sup' (raw P A) (mem_powerset.mpr hi)
  rw [raw, ite_eq_left hne] at h
  exact div_le_div_of_nonneg_right h (by positivity)

theorem peak_nn : 0 ≤ peak P A K := by
  have h := le_sup' (raw P A) (mem_powerset.mpr (empty_subset K))
  simp only [raw,Finset.not_nonempty_empty,ite_false] at h
  exact div_nonneg h (by positivity)

theorem avgPeak_nn : 0 ≤ avgPeak Q P A k :=
  div_nonneg (sum_nonneg fun _ _ => peak_nn) (by positivity)

theorem weight_nn (hb : 0 < b) (s : ℕ) (I : Finset ℕ) : 0 ≤ weight P A b s I := by
  unfold weight
  positivity

theorem amplify_weight (hb : 0 < b) (hf : ∀ p ∈ P, (cols A I p)^2 = 1)
    (hs : 1 ≤ s) (hmin : (s:ℝ)*P.card ≤ b^2)
    (hu : 2*b ≤ |∑ p ∈ P, cols A I p|) :
    |∑ p ∈ P, cols A I p| ≤ 2*b * weight P A b s I := by
  let z := |∑ p ∈ P, cols A I p| / 2
  have hz : b ≤ z := by unfold z; linarith
  have hp := hb.trans_le hz
  have hv := amplify hp hf (by unfold z; linarith) s
    (hmin.trans (pow_le_pow_left₀ hb.le hz 2))
  have hw := pow_le_pow_left₀ (by positivity) hv 2
  rw [mul_pow,sq_abs,← pow_mul,mul_comm s 2] at hw
  have hc : z*b^(2*s) ≤ b*(z^(2*s)) := by
    obtain ⟨d,hd⟩ : ∃ d, 2*s = d+1 := ⟨2*s-1,by omega⟩
    rw [hd,pow_succ,pow_succ z]
    calc
      _ = b*(z*b^d) := by ring
      _ ≤ b*(z*z^d) := by gcongr
      _ = _ := by ring
  unfold weight
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  calc
    _ = 2*(z*b^(2*s)) := by unfold z; ring
    _ ≤ 2*(b*(z^(2*s))) := by gcongr
    _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hw (by positivity)

theorem local_peak (hb : 0 < b) (hs : (k:ℝ)*P.card ≤ b^2)
    (ha : signs A Q P) (hk : K ∈ Q.powersetCard k) :
    peak P A K ≤ (2*b/P.card) * (1 + total P A b k K) := by
  obtain ⟨hK,hc⟩ := mem_powersetCard.mp hk
  obtain ⟨J,hJ,hj⟩ := exists_mem_eq_sup' (powerset_nonempty K) (raw P A)
  have hsub := mem_powerset.mp hJ
  have ht : 0 ≤ total P A b k K :=
    sum_nonneg fun s _ => sum_nonneg fun I _ => weight_nn hb s I
  have hz : 2*b ≤ 2*b * (1 + total P A b k K) := by nlinarith
  unfold peak
  rw [hj,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  by_cases h : J.Nonempty
  · rw [raw,ite_eq_left h]
    by_cases hu : 2*b ≤ |∑ p ∈ P, cols A J p|
    · have hs' : J.card ≤ k := (card_le_card hsub).trans_eq hc
      have hmin := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs' : (J.card:ℝ) ≤ k)
        (Nat.cast_nonneg P.card)).trans hs
      have hf : ∀ p ∈ P, (cols A J p)^2 = 1 := by
        intro p hp
        unfold cols
        rw [← prod_pow]
        exact prod_eq_one fun q hq => ha q (hK (hsub hq)) p hp
      have hw : weight P A b J.card J ≤ total P A b k K := by
        refine le_trans (single_le_sum (fun I _ => weight_nn (P:=P) (A:=A) hb J.card I)
          (mem_powersetCard.mpr ⟨hsub,rfl⟩)) ?_
        exact single_le_sum (f:=fun s => ∑ I ∈ K.powersetCard s, weight P A b s I)
          (fun s _ => sum_nonneg fun I _ => weight_nn hb s I)
          (mem_Icc.mpr ⟨card_pos.mpr h,hs'⟩)
      exact (amplify_weight hb hf (card_pos.mpr h) hmin hu).trans
        (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    · exact (le_of_not_ge hu).trans hz
  · rw [raw,ite_eq_right h]
    exact le_trans (by positivity) hz

end
end Subtable


/- PrimeMatrix.Pr8Mean -/
/-! Geometric summation, uniform in the size of every allowed subtable. -/
namespace Subtable
noncomputable section
open Finset
open scoped Classical
variable {Q P : Finset ℕ} {A : Table} {k s : ℕ} {C X b : ℝ}

def Layers (Q P : Finset ℕ) (A : Table) (C X : ℝ) : Prop :=
  ∀ s : ℕ, layer A Q P s ≤ C * X^s * (P.card.choose s:ℝ)

theorem one_level (hm : 0 < Q.card) (hk : k ≤ Q.card) (hs : s ≤ k)
    (hb : 0 < b) (hc : 0 ≤ C) (hx : 0 ≤ X) (hl : Layers Q P A C X)
    (hr : 2*k^2*X*P.card ≤ (Q.card:ℝ)*b^2) :
    (∑ K ∈ Q.powersetCard k, ∑ I ∈ K.powersetCard s, weight P A b s I) ≤
      (Q.card.choose k:ℝ) * C * (1/2:ℝ)^s := by
  let m : ℝ := Q.card
  let n : ℝ := P.card
  let H : ℝ := (Q.card-s).choose (k-s)
  let J : ℝ := Q.card.choose k
  have hp : 0 < m := by unfold m; positivity
  have hh : 0 ≤ H := by unfold H; positivity
  have hj : 0 ≤ J := by unfold J; positivity
  have hn : 0 ≤ n := by unfold n; positivity
  have hR : H*m^s ≤ J*(k:ℝ)^s := by unfold H m J; exact_mod_cast host_ratio hk hs
  have hu : (∑ I ∈ Q.powersetCard s, weight P A b s I) =
      (s.factorial:ℝ)^2 * layer A Q P s / b^(2*s) := by
    simp only [weight,layer,← sum_div,← mul_sum]
  have hd : (k:ℝ)^2*X*n ≤ 1/2*m*b^2 := by unfold m n; linarith
  apply le_trans (nested Q k s _ (fun I => weight_nn hb s I))
  rw [hu,← mul_div_assoc,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (pow_pos hp s)
  calc
    _ = (H*m^s) * ((s.factorial:ℝ)^2 * layer A Q P s) := by unfold H; ring
    _ ≤ (J*k^s) * ((s.factorial:ℝ)^2 * (C * X^s * (P.card.choose s:ℝ))) := by
      have hu' : 0 ≤ layer A Q P s := sum_nonneg fun _ _ => sq_nonneg _
      exact mul_le_mul hR (mul_le_mul_of_nonneg_left (hl s) (by positivity)) (by positivity)
        (by positivity)
    _ = (J*k^s*C*X^s) * ((s.factorial:ℝ)^2 * (P.card.choose s:ℝ)) := by ring
    _ ≤ (J*k^s*C*X^s) * ((k:ℝ)^s * n^s) :=
      mul_le_mul_of_nonneg_left (fac_choose _ hs) (by positivity)
    _ = (J*C) * ((k:ℝ)^2*X*n)^s := by simp only [mul_pow,← pow_mul]; ring
    _ ≤ (J*C) * (1/2*m*b^2)^s := by gcongr
    _ = _ := by unfold J; simp only [mul_pow,← pow_mul]; ring

theorem halves (k : ℕ) : ∑ i ∈ Icc 1 k, (1/2:ℝ)^i ≤ 1 := by
  suffices h : ∑ i ∈ Icc 1 k, (1/2:ℝ)^i + (1/2:ℝ)^k = 1 from
    le_trans (le_add_of_nonneg_right (by positivity)) h.le
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ k+1),pow_succ]
    linarith

theorem mean_bound (hm : 0 < Q.card) (hk : k ≤ Q.card) (hb : 0 < b)
    (hc : 0 ≤ C) (hx : 0 ≤ X) (hl : Layers Q P A C X) (ha : signs A Q P)
    (ht : (k:ℝ)*P.card ≤ b^2) (hr : 2*k^2*X*P.card ≤ (Q.card:ℝ)*b^2) :
    avgPeak Q P A k ≤ (2*b/P.card)*(1+C) := by
  have hp : 0 < (Q.card.choose k:ℝ) := by exact_mod_cast Nat.choose_pos hk
  have hv : ∑ K ∈ Q.powersetCard k, total P A b k K ≤ (Q.card.choose k:ℝ)*C := by
    unfold total
    rw [sum_comm]
    calc
      _ ≤ ∑ i ∈ Icc 1 k, (Q.card.choose k:ℝ)*C * (1/2:ℝ)^i :=
        sum_le_sum fun i hi => one_level hm hk (mem_Icc.mp hi).2 hb hc hx hl hr
      _ ≤ _ := by rw [← mul_sum]; exact mul_le_of_le_one_right (by positivity) (halves _)
  rw [avgPeak,div_le_iff₀ hp]
  calc
    _ ≤ ∑ K ∈ Q.powersetCard k, (2*b/P.card) * (1 + total P A b k K) :=
      sum_le_sum fun _ hK => local_peak hb ht ha hK
    _ = (2*b/P.card)*((Q.card.choose k:ℝ) + ∑ K ∈ Q.powersetCard k, total P A b k K) := by
      rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,card_powersetCard]
    _ ≤ (2*b/P.card)*((Q.card.choose k:ℝ) + (Q.card.choose k:ℝ)*C) := by gcongr
    _ = _ := by ring

theorem balanced (hk : 1 ≤ k) (hkm : k ≤ Q.card)
    (hn : P.card ≤ 2*Q.card) (hx : (Q.card:ℝ) ≤ X)
    (hc : 0 ≤ C) (hl : Layers Q P A C X) (ha : signs A Q P) :
    avgPeak Q P A k ≤ (4 * (1+C) * k * Real.sqrt X) / P.card := by
  have hm : 0 < Q.card := hk.trans hkm
  have hz : 0 < X := lt_of_lt_of_le (by positivity) hx
  have hkn : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have hn' : (P.card:ℝ) ≤ 2 * Q.card := by exact_mod_cast hn
  let b := 2 * (k:ℝ) * Real.sqrt X
  have hb : 0 < b := by unfold b; positivity
  have he : b^2 = 4 * (k:ℝ)^2 * X := by
    unfold b
    rw [mul_pow,Real.sq_sqrt hz.le]
    ring
  have ht : (k:ℝ)*P.card ≤ b^2 := by
    rw [he]
    calc
      _ ≤ (k:ℝ)*(2*X) := by gcongr; linarith
      _ ≤ _ := by nlinarith [mul_nonneg (show 0 ≤ (k:ℝ)^2-k by nlinarith) hz.le]
  have hr : 2*k^2*X*P.card ≤ (Q.card:ℝ)*b^2 := by
    rw [he]
    calc
      _ ≤ 2*(k:ℝ)^2*X*(2*Q.card) := by gcongr
      _ = _ := by ring
  exact (mean_bound hm hkm hb hc hz.le hl ha ht hr).trans_eq (by unfold b; ring)

end
end Subtable


/- PrimeMatrix.Pr8Actual -/
/-! Specialization to the actual odd columns of the frozen PR08 table. -/
namespace Subtable
noncomputable section
open Finset PrimeMatrix PrimeMatrix.Community PrimeMatrix.Community.SieveMoment
open scoped Classical

def pool (n : ℕ) := (Ico 1 (rows n).card).image prime

theorem prime_mono : StrictMono prime :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

theorem size_pool (n : ℕ) : (pool n).card = (rows n).card-1 := by
  rw [pool,card_image_of_injective _ prime_mono.injective,Nat.card_Ico]

theorem below {n q j : ℕ} (hq : q ∈ rows n) (hj : j < (rows n).card) : prime j < q := by
  have hq' := (mem_filter.mp hq).2.1
  apply Nat.nth_lt_of_lt_count
  rw [Nat.count_eq_card_filter_range]
  apply lt_of_lt_of_le hj
  apply card_le_card_of_injOn (fun t => n-t)
  · intro t ht
    obtain ⟨_,h,_,_,hp,_⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨mem_range.mpr (show n-t < q by omega),hp⟩
  · intro t ht r hr he
    have ht' := mem_range.mp (mem_filter.mp ht).1
    have hr' := mem_range.mp (mem_filter.mp hr).1
    change n-t = n-r at he
    omega

theorem valid_rows (n : ℕ) : valid n (rows n) := by
  intro q hq
  obtain ⟨h0,_,hp,ho,_⟩ := mem_filter.mp hq
  exact ⟨hp,ho,(mem_range.mp h0).le⟩

theorem valid_pool (n : ℕ) : valid n (pool n) := by
  intro p hp
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hp
  obtain ⟨hl,hu⟩ := mem_Ico.mp hj
  obtain ⟨q,hq⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hu)
  have hd : 2 < prime j := Nat.nth_prime_zero_eq_two ▸ prime_mono (show 0 < j from hl)
  exact ⟨Nat.prime_nth_prime _,(Nat.prime_nth_prime j).odd_of_ne_two hd.ne',
    (below hq hu).le.trans (valid_rows n q hq).2.2⟩

theorem separated (n : ℕ) : Disjoint (rows n) (pool n) := by
  apply disjoint_left.mpr
  intro p hp h
  obtain ⟨j,hj,rfl⟩ := mem_image.mp h
  exact lt_irrefl _ (below hp (mem_Ico.mp hj).2)

theorem bit_eq {n q j : ℕ} (hq : q ∈ rows n) (hj : j < (rows n).card) :
    tr jac q (prime j) = (-1:ℝ) ^ (bit q j) := by
  have h := FirstSign.symbol_bit (valid_rows n q hq).1 j (below hq hj).ne
  unfold PrimeExtension.symbol at h
  unfold tr jac
  exact_mod_cast h

def scale (n : ℕ) (ε : ℝ) : ℝ := (n:ℝ) * ((n:ℝ)^ε)^4

theorem sq_factor (C ε : ℝ) (n r : ℕ) :
    (factor C ε (n^r) (n^r))^2 = 4*C^2 * (scale n ε)^r := by
  have h : ((n:ℝ)^r)^ε = ((n:ℝ)^ε)^r := by
    rw [← Real.rpow_natCast_mul (by positivity),← Real.rpow_mul_natCast (by positivity),
      mul_comm (r:ℝ) ε]
  simp only [SieveMoment.factor,scale,Nat.cast_pow,Real.mul_rpow (by positivity : 0 ≤ (n:ℝ)^r)
    (by positivity : 0 ≤ (n:ℝ)^r),h,← two_mul,mul_pow,Real.sq_sqrt (by positivity : 0 ≤ (n:ℝ)^r)]
  ring

theorem actual_layers (H : HB) {ε : ℝ} (he : 0 < ε) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
    Layers (rows n) (pool n) (tr jac) C (scale n ε) ∧
    Layers (pool n) (rows n) jac C (scale n ε) := by
  obtain ⟨C,hC,h⟩ := both H he
  refine ⟨4*C^2,by positivity,fun n hn => ?_⟩
  have hp (s : ℕ) : 1 ≤ n^s := Nat.one_le_pow _ _ hn
  constructor
  · intro s
    have ht := layer_bound (r:=s) (valid_rows n) (valid_pool n) (tr_mult (jac_mult (valid_rows n)))
      (h _ _ (hp s) (hp s)).2
    rw [sq_factor] at ht
    exact ht
  · intro s
    have ht := layer_bound (r:=s) (valid_pool n) (valid_rows n) (jac_mult (valid_rows n))
      (h _ _ (hp s) (hp s)).1
    rw [sq_factor] at ht
    exact ht

def front (n k : ℕ) := avgPeak (rows n) (pool n) (tr jac) k
def back (n k : ℕ) := avgPeak (pool n) (rows n) jac k

theorem actual_means (H : HB) {ε : ℝ} (he : 0 < ε) :
    ∃ C > 0, ∀ n k : ℕ, 1 ≤ n → 1 ≤ k → k ≤ (pool n).card →
      front n k ≤ C * k * Real.sqrt (scale n ε) / (pool n).card ∧
      back n k ≤ C * k * Real.sqrt (scale n ε) / (rows n).card := by
  obtain ⟨C,hC,h⟩ := actual_layers H he
  refine ⟨4*(1+C),by positivity,fun n k hn hk hkm => ?_⟩
  have hmn := size_pool n
  have hcard : (rows n).card ≤ n :=
    (card_le_card (filter_subset _ _)).trans_eq (card_range _)
  have hX : (n:ℝ) ≤ scale n ε :=
    le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ (Real.one_le_rpow (by exact_mod_cast hn) he.le))
  have ha := jac_signs (valid_pool n) (valid_rows n) (separated n).symm
  have hx : ((rows n).card:ℝ) ≤ scale n ε := (Nat.cast_le.mpr hcard).trans hX
  have hy : ((pool n).card:ℝ) ≤ scale n ε := (Nat.cast_le.mpr (by omega : (pool n).card ≤ n)).trans hX
  exact ⟨balanced hk (by omega) (by omega) hx hC.le (h n hn).1 (tr_signs ha),
    balanced hk hkm (by omega) hy hC.le (h n hn).2 ha⟩

end
end Subtable


/- PrimeMatrix.Pr8Product -/
/-! Uniform integration over finite products. -/
namespace Subtable
noncomputable section
open Finset PrimeMatrix.Community.Walk
open scoped Classical
variable {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι]
def mu (f : α → ℝ) := av univ f
def ind (p : Prop) : ℝ := if p then 1 else 0
theorem ind_nn (p : Prop) : 0 ≤ ind p := by unfold ind; split <;> norm_num
theorem ind_le (p : Prop) : ind p ≤ 1 := by unfold ind; split <;> norm_num
theorem ind_mono {p q : Prop} (h : p → q) : ind p ≤ ind q := by
  by_cases hp : p
  · simp [ind,hp,h hp]
  · simpa [ind,hp] using ind_nn q
theorem ind_yes {p : Prop} (h : p) : ind p = 1 := ite_eq_left h
theorem ind_no {p : Prop} (h : ¬p) : ind p = 0 := ite_eq_right h
theorem mu_eq (f : α → ℝ) : mu f = (∑ x, f x) / (Fintype.card α : ℝ) := by
  rw [mu,av,card_univ]
theorem mu_mono {f g : α → ℝ} (h : ∀ x, f x ≤ g x) : mu f ≤ mu g :=
  div_le_div_of_nonneg_right (sum_le_sum fun x _ => h x) (by positivity)
theorem mu_congr {f g : α → ℝ} (h : ∀ x, f x = g x) : mu f = mu g := congrArg mu (funext h)
theorem mu_nn {f : α → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ mu f :=
  div_nonneg (sum_nonneg fun x _ => h x) (by positivity)
theorem mu_const [Nonempty α] (b : ℝ) : mu (fun _ : α => b) = b := by
  have h : (Fintype.card α:ℝ) ≠ 0 := by positivity
  rw [mu_eq,sum_const,card_univ,nsmul_eq_mul,mul_comm,mul_div_cancel_right₀ _ h]
theorem mu_le [Nonempty α] {f : α → ℝ} {a : ℝ} (h : ∀ x, f x ≤ a) : mu f ≤ a :=
  (mu_mono h).trans_eq (mu_const _)
theorem mu_add (f g : α → ℝ) : mu (fun x => f x + g x) = mu f + mu g := by
  rw [mu_eq,mu_eq,mu_eq,sum_add_distrib,add_div]
theorem mu_mul (a : ℝ) (f : α → ℝ) : mu (fun x => a * f x) = a * mu f := by
  rw [mu_eq,mu_eq,← mul_sum,mul_div_assoc]
theorem mu_abs [Nonempty α] {f g : α → ℝ} {a : ℝ} (h : ∀ x, |f x - a| ≤ g x) :
    |mu f - a| ≤ mu g := by
  conv_lhs => rhs; rw [← mu_const (α:=α) a]
  rw [mu_eq,mu_eq,mu_eq,← sub_div,← sum_sub_distrib,abs_div,abs_of_nonneg (Nat.cast_nonneg (Fintype.card α) : (0:ℝ) ≤ _)]
  exact div_le_div_of_nonneg_right ((abs_sum_le_sum_abs ..).trans
    (sum_le_sum fun x _ => h x)) (by positivity)
theorem mu_sum {τ : Type} (s : Finset τ) (f : α → τ → ℝ) :
    mu (fun x => ∑ i ∈ s, f x i) = ∑ i ∈ s, mu (fun x => f x i) := by
  simp only [mu_eq,← sum_div]
  rw [sum_comm]
theorem mu_pair (f : α × β → ℝ) :
    mu f = mu (fun x => mu (fun y => f (x,y))) := by
  simp only [mu_eq,Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,← sum_div,div_div]
  rw [mul_comm]
theorem mu_swap (f : α → β → ℝ) :
    mu (fun x => mu (f x)) = mu (fun y => mu (fun x => f x y)) := by
  simp only [mu_eq,← sum_div,div_div]
  rw [sum_comm,mul_comm]
theorem mu_prod [DecidableEq ι] (f : ι → α → ℝ) :
    mu (fun x : ι → α => ∏ i, f i (x i)) = ∏ i, mu (f i) := by
  simp only [mu_eq,← Fintype.prod_sum f,Fintype.card_fun,Nat.cast_pow,prod_div_distrib,
    prod_const,card_univ]
theorem mu_part [Nonempty α] [DecidableEq ι] (J : Finset ι) (f : ι → α → ℝ) :
    mu (fun x : ι → α => ∏ i ∈ J, f i (x i)) = ∏ i ∈ J, mu (f i) := by
  have h := mu_prod (fun i a => if i ∈ J then f i a else 1)
  have he (i : ι) : mu (fun a => if i ∈ J then f i a else 1) =
      if i ∈ J then mu (f i) else 1 := by
    by_cases hi : i ∈ J <;> simp [hi,mu_const]
  simp only [he,← prod_filter,filter_mem_eq_inter,univ_inter] at h
  exact h
theorem mu_equiv (e : α ≃ β) (f : β → ℝ) : mu (fun a => f (e a)) = mu f := by
  rw [mu_eq,mu_eq,e.sum_comp,Fintype.card_congr e]

theorem refresh [Nonempty α] [DecidableEq ι] (i : ι) (f : (ι → α) → ℝ) :
    mu f = mu (fun x => mu (fun a => f (Function.update x i a))) := by
  let u : ((ι → α) × α) → ((ι → α) × α) :=
    fun z => (Function.update z.1 i z.2,z.1 i)
  have hu : Function.Involutive u := by
    rintro ⟨x,a⟩
    simp [u]
  have h := mu_equiv (Function.Involutive.toPerm u hu) (fun z => f z.1)
  rw [mu_pair,mu_pair] at h
  simp only [mu_const] at h
  exact h.symm

end
end Subtable


/- PrimeMatrix.Pr8Walsh -/
/-! The analytic peak controls all F₂-linear tests, in either direction. -/
namespace Subtable
noncomputable section
open Finset Module PrimeMatrix PrimeMatrix.Community PrimeMatrix.Community.Walk
open scoped Classical
abbrev Vec (k : ℕ) := Fin k → F
abbrev Tuple (k : ℕ) (Q : Finset ℕ) := Fin k → ↥Q
variable {k : ℕ} {Q P : Finset ℕ} {A : Table}

theorem binary (a : F) : a = 0 ∨ a = 1 := by
  revert a
  decide

theorem as_subset (l : Dual F (Vec k)) :
    ∃ I : Finset (Fin k), ∀ v : Vec k, l v = ∑ i ∈ I, v i := by
  let b := Pi.basisFun F (Fin k)
  refine ⟨univ.filter fun i => l (b i) = 1,fun v => ?_⟩
  have h := congrArg l (b.sum_repr v)
  rw [map_sum] at h
  rw [← h,sum_filter]
  apply sum_congr rfl
  intro i _
  rw [map_smul,smul_eq_mul,show b.repr v i = v i from Pi.basisFun_repr ..]
  rcases binary (l (b i)) with hi|hi <;> simp [hi]

def checkSum (I : Finset (Fin k)) : Dual F (Vec k) where
  toFun v := ∑ i ∈ I, v i
  map_add' _ _ := sum_add_distrib
  map_smul' _ _ := by simp [mul_sum]

theorem check_ne {I : Finset (Fin k)} (hi : I.Nonempty) : checkSum I ≠ 0 := by
  obtain ⟨i,hi⟩ := hi
  intro e
  have h := LinearMap.congr_fun e (Pi.single i 1)
  change ∑ j ∈ I, (Pi.single i (1:F) : Vec k) j = 0 at h
  simp [Pi.single_apply,hi] at h

theorem sign_sum {ι : Type} (I : Finset ι) (v : ι → F) :
    sign (∑ i ∈ I, v i) = ∏ i ∈ I, sign (v i) := by
  induction I using Finset.induction_on with
  | empty => simp [sign]
  | @insert a I ha ih => rw [sum_insert ha,prod_insert ha,sign_add,ih]

def cell (A : Table) (q p : ℕ) : F := if A q p = 1 then 0 else 1
def stream (A : Table) (x : Tuple k Q) (p : ↥P) : Vec k :=
  fun i => cell A (x i) p
def keys (x : Tuple k Q) := univ.image (fun i => (x i).val)
def error (P : Finset ℕ) (A : Table) (x : Tuple k Q) :=
  if Function.Injective x then peak P A (keys x) else 1

theorem err_nn (x : Tuple k Q) : 0 ≤ error P A x := by
  unfold error
  split
  · exact peak_nn
  · norm_num

theorem cell_val {q p : ℕ} (h : (A q p)^2 = 1) : sign (cell A q p) = A q p := by
  rcases sq_eq_one_iff.mp h with he|he <;> norm_num [cell,sign,he]

theorem cell_bit {n q j : ℕ} (hq : q ∈ rows n) (hj : j < (rows n).card) :
    cell (tr SieveMoment.jac) q (prime j) = (bit q j:F) := by
  rw [cell,bit_eq hq hj]
  unfold bit
  split <;> norm_num

theorem walsh (ha : signs A Q P) (x : Tuple k Q) :
    Bias (univ : Finset ↥P) (stream A x) (error P A x) := by
  intro l hl
  unfold error
  split
  next hx =>
    obtain ⟨I,he⟩ := as_subset l
    have hi : I.Nonempty := by
      by_contra! h
      exact hl (LinearMap.ext fun v => by rw [he,h,sum_empty]; rfl)
    let a := fun i => (x i).val
    have hai : Function.Injective a := fun _ _ h => hx (Subtype.ext h)
    have hv (p : ↥P) : sign (l (stream A x p)) = cols A (I.image a) p := by
      rw [he,sign_sum,cols,prod_image hai.injOn]
      exact prod_congr rfl fun i _ => cell_val (ha _ (x i).property _ p.property)
    simp only [av,hv,card_univ,Fintype.card_coe,abs_div,
      abs_of_nonneg (Nat.cast_nonneg P.card : (0:ℝ) ≤ _)]
    have hs : (∑ p : ↥P, cols A (I.image a) p) = ∑ p ∈ P, cols A (I.image a) p :=
      sum_attach P _
    rw [hs]
    exact peak_ge (image_mono a (subset_univ I)) (hi.image _)
  next =>
    rw [av,abs_div,abs_of_nonneg (Nat.cast_nonneg (univ : Finset ↥P).card : (0:ℝ) ≤ _)]
    apply div_le_one_of_le₀ _ (by positivity)
    refine le_trans (abs_sum_le_sum_abs ..) ?_
    have hz (z : F) : |sign z| = 1 := by unfold sign; split <;> norm_num
    simp [hz]

end
end Subtable


/- PrimeMatrix.Pr8Relation -/
/-! A given nonempty relation. One estimate averages columns and one averages rows. -/
namespace Subtable
noncomputable section
open Finset Module PrimeMatrix PrimeMatrix.Community PrimeMatrix.Community.Walk
open scoped Classical
variable {k : ℕ} {Q P : Finset ℕ} {A : Table} {α : Type} [Fintype α] [Nonempty α]

theorem sum_bias {c : α → Vec k} {d : ℝ} (hc : Bias univ c d)
    (D : Fin k → Vec k) (J : Finset (Fin k)) :
    Bias univ (fun y : Fin k → α => ∑ j ∈ J, (c (y j) + D j)) (d^J.card) := by
  intro l hl
  change |mu (fun y : Fin k → α => sign (l (∑ j ∈ J, (c (y j) + D j))))| ≤ _
  simp only [map_sum,sign_sum]
  rw [mu_part J (fun j a => sign (l (c a + D j))),Finset.abs_prod,← prod_const]
  exact prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun j _ => bias_translate hc (D j) l hl)

theorem point {c : α → Vec k} {d : ℝ} (hd : 0 ≤ d) (hc : Bias univ c d) :
    mu (fun a => ind (c a = 0)) ≤ power k + d := by
  have he := affine_cert hc ⊥ 0 (fun a => ind (c a = 0)) (by intros; simp [ind])
  have h := certified_error univ_nonempty hd he
  have hz : cod (⊥ : Submodule F (Vec k)) = k := by simp [cod,Vec]
  rw [hz] at h
  have hu := (abs_le.mp h).2
  unfold mu
  linarith

theorem scalar {c : α → Vec k} {d : ℝ} (hc : Bias univ c d)
    (v : Vec k) {J : Finset (Fin k)} (hj : J.Nonempty) :
    mu (fun a => ind (∑ j ∈ J, (c a + v) j = 0)) ≤ (1+d)/2 := by
  have hu := (abs_le.mp (bias_translate hc v (checkSum J) (check_ne hj))).2
  change mu (fun a => sign (∑ j ∈ J, (c a + v) j)) ≤ d at hu
  have he (z : F) : 2*ind (z = 0) = 1 + sign z := by
    rcases binary z with rfl|rfl <;> norm_num [ind,sign]
  have hh : 2*mu (fun a => ind (∑ j ∈ J, (c a + v) j = 0)) =
      1 + mu (fun a => sign (∑ j ∈ J, (c a + v) j)) := by
    rw [← mu_mul]
    simp only [he,mu_add,mu_const]
  linarith

def column (A : Table) (D : Fin k → Vec k) (x : Tuple k Q) (y : Tuple k P) (j : Fin k) :=
  stream A x (y j) + D j
def relates (A : Table) (D : Fin k → Vec k) (J : Finset (Fin k)) (x : Tuple k Q) (y : Tuple k P) :=
  ∑ j ∈ J, column A D x y j = 0

theorem by_col [Nonempty ↥P] (ha : signs A Q P) (D : Fin k → Vec k)
    (J : Finset (Fin k)) (x : Tuple k Q) :
    mu (fun y : Tuple k P => ind (relates A D J x y)) ≤ power k + error P A x ^ J.card :=
  point (by exact pow_nonneg (err_nn _) _) (sum_bias (walsh ha x) D J)

theorem by_row [Nonempty ↥Q] (ha : signs A Q P) (D : Fin k → Vec k)
    {J : Finset (Fin k)} (hj : J.Nonempty) (y : Tuple k P) :
    mu (fun x : Tuple k Q => ind (relates A D J x y)) ≤ ((1+error Q (tr A) y)/2)^k := by
  let f := fun (i : Fin k) (q : ↥Q) =>
    ind (∑ j ∈ J, (stream (tr A) y q + (fun t => D t i)) j = 0)
  have hx (x : Tuple k Q) : ind (relates A D J x y) = ∏ i, f i (x i) := by
    have hv : relates A D J x y ↔ ∀ i, (∑ j ∈ J, (stream (tr A) y (x i) + (fun t => D t i)) j) = 0 := by
      unfold relates
      simp only [funext_iff,Finset.sum_apply,Pi.zero_apply]
      rfl
    rw [hv]
    by_cases h : ∀ i, (∑ j ∈ J, (stream (tr A) y (x i) + (fun t => D t i)) j) = 0
    · rw [ind_yes h,prod_eq_one (fun i _ => ind_yes (h i) : ∀ i ∈ univ, f i (x i) = 1)]
    · rw [ind_no h]
      push Not at h
      obtain ⟨i,hi⟩ := h
      exact (prod_eq_zero (mem_univ i) (show f i (x i) = 0 from ind_no hi)).symm
  simp only [hx]
  rw [mu_prod f]
  have e (a : ℝ) : a^k = ∏ _i : Fin k, a := by simp
  rw [e]
  exact prod_le_prod₀ (fun _ _ => mu_nn (fun _ => ind_nn _))
    (fun i _ => scalar (walsh (tr_signs ha) y) (fun t => D t i) hj)

end
end Subtable


/- PrimeMatrix.Pr8Intersect -/
/-! Geometric interpolation of two different conditional counts. -/
namespace Subtable
noncomputable section
open Finset PrimeMatrix PrimeMatrix.Community PrimeMatrix.Community.Walk
open scoped Classical
variable {k L : ℕ} {Q P : Finset ℕ} {A : Table}

theorem combine {z : ℝ} {s : ℕ} (h : z ≤ power k + (1/256:ℝ)^s)
    (g : z ≤ (257/512:ℝ)^k) :
    z ≤ power k + (1/4:ℝ)^s * (2/3:ℝ)^k := by
  have hk := power_nonneg k
  by_cases hz : z ≤ power k
  · exact hz.trans (le_add_of_nonneg_right (by positivity))
  rw [← sub_le_iff_le_add']
  have ht : 0 ≤ z-power k := by linarith
  have hu : z-power k ≤ (257/512:ℝ)^k := by linarith
  have hv : z-power k ≤ (1/256:ℝ)^s := by linarith
  apply le_of_pow_le_pow_left₀ (n:=4) (by decide) (by positivity)
  calc
    _ = (z-power k)*(z-power k)^3 := by ring
    _ ≤ (1/256:ℝ)^s * ((257/512:ℝ)^k)^3 := by gcongr
    _ = ((1/4:ℝ)^4)^s * ((257/512:ℝ)^3)^k := by
      rw [show (1/256:ℝ) = (1/4)^4 by norm_num,← pow_mul ((257:ℝ)/512),mul_comm k 3,pow_mul _ 3 k]
    _ ≤ ((1/4:ℝ)^4)^s * ((2/3:ℝ)^4)^k := by gcongr; norm_num
    _ = _ := by simp only [mul_pow,← pow_mul]; ring

def clean (A : Table) (x : Tuple k Q) (y : Tuple k P) :=
  error P A x ≤ 1/256 ∧ error Q (tr A) y ≤ 1/256
def hit (A : Table) (D : Fin k → Vec k) (J : Finset (Fin k))
    (x : Tuple k Q) (y : Tuple k P) :=
  ind (clean A x y ∧ J.Nonempty ∧ relates A D J x y)
def fails (A : Table) (D : Fin k → Vec k) (T : Finset (Fin k))
    (x : Tuple k Q) (y : Tuple k P) :=
  ∃ J ∈ T.powerset, J.Nonempty ∧ relates A D J x y

variable [Nonempty ↥Q] [Nonempty ↥P]
theorem hit_bound (ha : signs A Q P) (D : Fin k → Vec k) (J : Finset (Fin k)) :
    mu (fun x : Tuple k Q => mu (fun y : Tuple k P => hit A D J x y)) ≤
      power k + (1/4:ℝ)^J.card * (2/3:ℝ)^k := by
  apply combine
  · apply mu_le
    intro x
    by_cases h : error P A x ≤ 1/256
    · refine (mu_mono (fun y => ind_mono (fun hz => hz.2.2 :
        clean A x y ∧ J.Nonempty ∧ relates A D J x y → relates A D J x y))).trans ?_
      exact (by_col ha D J x).trans (add_le_add le_rfl (pow_le_pow_left₀ (err_nn x) h _))
    · exact mu_le fun y => by
        rw [hit,ind_no (fun hz => h hz.1.1)]
        exact add_nonneg (power_nonneg _) (by positivity)
  · rw [mu_swap]
    apply mu_le
    intro y
    by_cases h : J.Nonempty ∧ error Q (tr A) y ≤ 1/256
    · refine (mu_mono (fun x => ind_mono (fun hz => hz.2.2 :
        clean A x y ∧ J.Nonempty ∧ relates A D J x y → relates A D J x y))).trans ?_
      exact (by_row ha D h.1 y).trans (pow_le_pow_left₀
        (by have := err_nn (P:=Q) (A:=tr A) y; positivity) (by linarith [h.2]) _)
    · exact mu_le fun x => by rw [hit,ind_no (fun hz => h ⟨hz.2.1,hz.1.2⟩)]; positivity

omit [Nonempty ↥Q] [Nonempty ↥P] in
theorem majorize (D : Fin k → Vec k) (T : Finset (Fin k)) (x : Tuple k Q) (y : Tuple k P) :
    ind (fails A D T x y) ≤ 256 * error P A x + 256 * error Q (tr A) y +
    ∑ J ∈ T.powerset, hit A D J x y := by
  have hx := err_nn (A:=A) (P:=P) x
  have hy := err_nn (A:=tr A) (P:=Q) y
  have ht : 0 ≤ ∑ J ∈ T.powerset, hit A D J x y := sum_nonneg fun _ _ => ind_nn _
  by_cases hh : clean A x y
  · by_cases h : fails A D T x y
    · obtain ⟨J,hJ,hne,hj⟩ := h
      have hu := single_le_sum (f:=fun I => hit A D I x y) (fun _ _ => ind_nn _) hJ
      rw [hit,ind_yes ⟨hh,hne,hj⟩] at hu
      exact (ind_le _).trans (by linarith)
    · rw [ind_no h]; linarith
  · apply (ind_le _).trans
    unfold clean at hh
    by_contra h
    exact hh ⟨by linarith,by linarith⟩

def cost (Q P : Finset ℕ) (A : Table) (k : ℕ) := mu (fun x : Tuple k Q => error P A x)

theorem prefix_bound (ha : signs A Q P) (D : Fin k → Vec k) (T : Finset (Fin k))
    (ht : T.card + L = k) :
    mu (fun x : Tuple k Q => mu (fun y : Tuple k P => ind (fails A D T x y))) ≤
      256*cost Q P A k + 256*cost P Q (tr A) k + (power L + (5/6:ℝ)^k) := by
  have hs : (∑ J ∈ T.powerset, (power k + (1/4:ℝ)^J.card * (2/3:ℝ)^k)) ≤
      power L + (5/6:ℝ)^k := by
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_powerset,Nat.cast_pow,Nat.cast_ofNat,
      ← sum_mul]
    have h : (∑ J ∈ T.powerset, (1/4:ℝ)^J.card) = (5/4:ℝ)^T.card := by
      simpa only [one_pow,mul_one,show (1/4:ℝ)+1 = 5/4 by norm_num] using
        sum_pow_mul_eq_add_pow (1/4:ℝ) 1 T
    rw [h]
    apply add_le_add
    · have hv (s : ℕ) : (2:ℝ)^s * power (s+L) = power L := by
        unfold power
        rw [pow_add,← mul_assoc,← mul_pow,show (2:ℝ)*(1/2)=1 by norm_num,one_pow,one_mul]
      have hh := hv T.card
      rw [ht] at hh
      exact hh.le
    · refine (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 5/4)
        (show T.card ≤ k by omega)) (by positivity : 0 ≤ (2/3:ℝ)^k)).trans_eq ?_
      rw [← mul_pow]; norm_num
  refine le_trans (mu_mono fun x => mu_mono fun y => majorize D T x y) ?_
  simp only [mu_add,mu_const,mu_sum,mu_mul]
  apply add_le_add le_rfl
  exact (sum_le_sum fun J _ => hit_bound ha D J).trans hs

end
end Subtable

end BuyiPr08
