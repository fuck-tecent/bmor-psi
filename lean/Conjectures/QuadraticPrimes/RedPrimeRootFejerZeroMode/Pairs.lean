import Conjectures.QuadraticPrimes.RedPrimeRootFejerZeroMode.Kernel
import Conjectures.QuadraticPrimes.RedPrimeRootFejerZeroMode.Roots

noncomputable section
namespace QuadraticFejer
open Finset
open scoped ComplexConjugate

def Z (p h : ℕ) := (Real.log p:ℂ) * ∑ r ∈ roots p, e ((h:ℝ)*r/p)
def T (ps : Finset ℕ) (h : ℕ) := ∑ p ∈ ps, Z p h

def pairs (ps : Finset ℕ) (f : ℝ → ℝ) : ℝ :=
  ∑ p ∈ ps, ∑ q ∈ ps, Real.log p * Real.log q *
    ∑ r ∈ roots p, ∑ s ∈ roots q, f ((r:ℝ)/p-(s:ℝ)/q)

def mode (h : ℕ) (x : ℝ) := (e ((h:ℝ)*x)).re

lemma term (p q h : ℕ) :
    Z p h * conj (Z q h) = ((Real.log p : ℂ)*(Real.log q : ℂ)) *
      ∑ r ∈ roots p, ∑ s ∈ roots q, e ((h:ℝ)*((r:ℝ)/p-(s:ℝ)/q)) := by
  unfold Z
  rw [map_mul,Complex.conj_ofReal,map_sum,mul_mul_mul_comm]
  congr 1
  rw [sum_mul]
  apply sum_congr rfl
  intro r _
  rw [mul_sum]
  apply sum_congr rfl
  intro s _
  rw [← e_neg,← e_add,mul_sub,sub_eq_add_neg,← mul_div_assoc,← mul_div_assoc]

lemma spectral (ps : Finset ℕ) (h : ℕ) : ‖T ps h‖^2 = pairs ps (mode h) := by
  have he : ‖T ps h‖^2 = (T ps h * conj (T ps h)).re := by
    rw [Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  rw [he,T,map_sum,sum_mul,pairs,Complex.re_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [mul_sum,Complex.re_sum]
  refine sum_congr rfl fun q _ => ?_
  rw [term,← Complex.ofReal_mul,Complex.re_ofReal_mul]
  simp only [Complex.re_sum,mode]

lemma pairs_add (ps : Finset ℕ) (f g : ℝ → ℝ) :
    pairs ps (fun x => f x + g x) = pairs ps f + pairs ps g := by
  simp only [pairs,sum_add_distrib,mul_add]

lemma pairs_mul (ps : Finset ℕ) (c : ℝ) (f : ℝ → ℝ) :
    pairs ps (fun x => c * f x) = c * pairs ps f := by
  unfold pairs
  simp only [← mul_sum]
  simp_rw [mul_left_comm _ c]
  simp only [← mul_sum]

lemma pairs_sum (ps s : Finset ℕ) (f : ℕ → ℝ → ℝ) :
    pairs ps (fun x => ∑ h ∈ s, f h x) = ∑ h ∈ s, pairs ps (f h) := by
  induction s using Finset.induction_on with
  | empty => simp [pairs]
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    rw [pairs_add,ih]

theorem identity (H : ℕ) (ps : Finset ℕ) :
    ‖T ps 0‖^2 + 2*(∑ h ∈ Icc 1 H, (1-(h:ℝ)/(H+1))*‖T ps h‖^2) = pairs ps (K H) := by
  have h0 : mode 0 = fun _ => 1 := by funext x; simp [mode]
  have he : K H = fun x => mode 0 x + 2*(∑ h ∈ Icc 1 H, (1-(h:ℝ)/(H+1))*mode h x) := by
    rw [h0]
    funext x
    exact kernel H x
  rw [he,pairs_add,pairs_mul,pairs_sum ps _ (fun h x => (1-(h:ℝ)/(H+1))*mode h x)]
  simp_rw [spectral,pairs_mul]

end QuadraticFejer
