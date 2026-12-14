import Conjectures.Goldbach.Ogp12FactorWeighted.FwALine
import Conjectures.Goldbach.Ogp12FactorWeighted.FwPMask

/- Adapted from LineAverage in Conjectures.Goldbach.Ogp12FiWeighted,
   based on OurGoldbachProofs/fouvry-iwaniec-bv-and-artin, Apache-2.0. -/
namespace Conjectures.Goldbach.Ogp12FactorWeighted_aux

open Conjectures.Goldbach.Ogp12FiWeighted_aux
open Finset Filter
open PDisp (Point M D)
noncomputable section

lemma fwRad_red (q : ℕ) (z : Point) : PDisp.N (PDisp.red q z) = (rad z : ZMod q) := by
  rw [PDisp.red_N, show PDisp.N z = (rad z : ℤ) from (rad_int z).symm, Int.cast_natCast]

lemma fwM_eq (q c : ℕ) (z w : Point) :
    M q c z w = if rad w * rad z % q = c % q then 1 else 0 := by
  rw [M, fwRad_red, fwRad_red, mul_comm, ← Nat.cast_mul]
  simp only [ZMod.natCast_eq_natCast_iff, Nat.ModEq]

lemma fwMask_eq (q c : ℕ) (w : Point) (f : Point → ℂ) (z : Point) :
    mask q c w f z = M q c z w * f z := by
  rw [mask, fwM_eq]
  split <;> simp

def fwFibre (Q : Finset ℕ) (R : ℕ → ℕ) (r : ℕ) :=
  (Q.filter (fun q => R q = r)).image (fun q => q / r)

def fwScalar (S : Finset ℕ) (r : ℕ) (η : ℕ → ℂ) : ℂ :=
  ∑ s ∈ S, η (r*s) * (s : ℂ)⁻¹

def fwU (S : Finset ℕ) (r c : ℕ) (η : ℕ → ℂ) (w z : Point) : ℂ :=
  ∑ s ∈ S, η (r*s) * D s c z w

def fwRest (S : Finset ℕ) (r c : ℕ) (η : ℕ → ℂ) (w : Point) (f : Point → ℂ) (z : Point) :=
  mask r c w f z * fwU S r c η w z

lemma fwGrouped_split {X α : ℝ} {Q : Finset ℕ} {c : ℕ} {η : ℕ → ℂ}
    {R : Point → ℕ → ℕ} {r : ℕ} {w : Point}
    (hR : ∀ q ∈ Q, R w q = r → r ∣ q ∧ r.Coprime (q / r)) :
    fwGrouped X α Q c η R r w = fun z =>
      fwScalar (fwFibre Q (R w) r) r η * mask r c w (fwAmplitude X α w) z +
      fwRest (fwFibre Q (R w) r) r c η w (fwAmplitude X α w) z := by
  funext z
  let L := Q.filter (fun q => R w q = r)
  have hd (q : ℕ) (hq : q ∈ L) : r * (q / r) = q :=
    Nat.mul_div_cancel' (hR q (mem_filter.mp hq).1 (mem_filter.mp hq).2).1
  have hi : Set.InjOn (fun q => q / r) (L : Set ℕ) := by
    intro q hq q' hq' he
    exact (hd q hq).symm.trans ((congrArg (r * ·) he).trans (hd q' hq'))
  rw [fwGrouped, fwScalar, fwRest, fwU, fwFibre, sum_image hi, sum_image hi, sum_mul, mul_sum,
    ← sum_add_distrib]
  refine sum_congr rfl fun q hq => ?_
  have hc := (hR q (mem_filter.mp hq).1 (mem_filter.mp hq).2).2
  have hm := PDisp.M_crt hc c z w
  rw [hd q hq] at hm
  rw [hd q hq, fwMask_eq, fwMask_eq, hm, D]
  ring

lemma fwGrouped_direct (X α : ℝ) (Q : Finset ℕ) (c : ℕ) (η : ℕ → ℂ) (r : ℕ) (w : Point) :
    fwGrouped X α Q c η (fun _ q => q) r w = fun z =>
      (if r ∈ Q then η r else 0) * mask r c w (fwAmplitude X α w) z := by
  funext z
  simp [fwGrouped, sum_filter, ite_mul]

lemma fwEnergy_scale (q : ℕ) (w : Point) (p : ℤ → ℂ) (b : ℂ) (f : Point → ℂ) :
    fwEnergy q w p (fun z => b * f z) = ‖b‖ ^ 2 * fwEnergy q w p f := by
  have he (z : Point) : fwAverage q w p (fun z => b * f z) z = b * fwAverage q w p f z := by
    rw [fwAverage, fwAverage, ← tsum_mul_left]
    exact tsum_congr fun k => mul_left_comm _ _ _
  unfold fwEnergy
  simp_rw [he, norm_mul, mul_pow, tsum_mul_left]

lemma fwAverage_add {q : ℕ} {w : Point} {p : ℤ → ℂ} (hp : (Function.support p).Finite)
    (f g : Point → ℂ) (z : Point) :
    fwAverage q w p (fun t => f t + g t) z = fwAverage q w p f z + fwAverage q w p g z := by
  have hs (f : Point → ℂ) : Summable fun k => p k * f (shift q w k z) := by
    exact summable_of_ne_finset_zero (s := hp.toFinset) fun k hk =>
      mul_eq_zero_of_left (not_ne_iff.mp fun h => hk (hp.mem_toFinset.mpr h)) _
  unfold fwAverage
  simp_rw [mul_add]
  exact (hs f).tsum_add (hs g)

lemma fwEnergy_add {X : ℝ} {q c : ℕ} {w : Point} {p : ℤ → ℂ} (hx : 1 ≤ X)
    (hq : 1 ≤ q) (hw : 0 < rad w) (hp : Kernel X q w p) {f g : Point → ℂ}
    (hf : FwSupport X q c w f) (hg : FwSupport X q c w g) :
    fwEnergy q w p (fun t => f t + g t) ≤ 2 * fwEnergy q w p f + 2 * fwEnergy q w p g := by
  have hfg : FwSupport X q c w (fun t => f t + g t) := by
    intro z hz
    by_cases h : f z = 0
    · exact hg z (by simpa [h] using hz)
    · exact hf z h
  unfold fwEnergy
  have h₁ := (fwAverage_summable hx hq c hw hf hp).mul_left 2
  have h₂ := (fwAverage_summable hx hq c hw hg hp).mul_left 2
  rw [← tsum_mul_left, ← tsum_mul_left, ← h₁.tsum_add h₂]
  refine (fwAverage_summable hx hq c hw hfg hp).tsum_le_tsum (fun z => ?_) (h₁.add h₂)
  rw [fwAverage_add hp.1]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
  nlinarith [sq_nonneg (‖fwAverage q w p f z‖ - ‖fwAverage q w p g z‖)]

end
end Conjectures.Goldbach.Ogp12FactorWeighted_aux
