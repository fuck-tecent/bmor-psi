import Conjectures.Goldbach.Ogp12FactorWeighted.FwASplit
import Conjectures.Goldbach.Ogp12FactorWeighted.FwAExpand
import Conjectures.Goldbach.Ogp12FactorWeighted.FwPCorr

namespace Conjectures.Goldbach.Ogp12FactorWeighted_aux

open Conjectures.Goldbach.Ogp12FiWeighted_aux
open Finset
open PDisp (Point M D T Rough)
noncomputable section

lemma fwTurn_inj : Function.Injective turn := by
  intro x y h
  simpa [turn, Prod.ext_iff, and_comm] using h

lemma fwTurn_mem {B : ℝ} {w : Point} (hw : w ∈ fwBox B) : turn w ∈ fwBox B := by
  simpa [fwBox_mem, turn, and_comm] using hw

lemma fwTurn_M (q c : ℕ) (z w : Point) : M q c z (turn w) = M q c z w := by
  rw [M, M, PDisp.red_N q (turn w), PDisp.red_N q w]
  simp [PDisp.N, turn, add_comm]

lemma fwStep_eq {I : Finset ℤ} {p : ℤ → ℂ} (hp : ∀ k ∉ I, p k = 0) (r a : ℕ)
    (S : Finset ℕ) (η : ℕ → ℂ) (f : Point → ℂ) (w z : Point) :
    fwAverage r w p (fwRest S r a η w f) z = fwStep I S r a p η f z (turn w) := by
  rw [fwAverage, tsum_eq_sum (s := I) (fun k hk => by rw [hp k hk, zero_mul]), fwStep]
  refine sum_congr rfl fun k _ => ?_
  rw [fwRest, fwU, fwMask_eq, mul_sum, mul_sum]
  refine sum_congr rfl fun s _ => ?_
  simp only [shift, fwTerm, D, fwTurn_M]
  ring

lemma fwDisp_cover {A B : ℝ} (hb : 1 ≤ B) (ha : B ≤ A) (r a : ℕ)
    (S : Finset ℕ) {I : Finset ℤ} {p : ℤ → ℂ} (hp : ∀ k ∉ I, p k = 0)
    (η : ℕ → ℂ) (hk : ∀ k ∈ I, |(k:ℝ)| * r * B ≤ A) (f : Point → ℂ)
    (hf : ∀ z ∉ fwBox A, f z = 0) {W : Finset Point} (hw : W ⊆ fwBox B) :
    B ^ 2 * (∑ w ∈ W, fwEnergy r w p (fwRest S r a η w f)) ≤
    ∑ v ∈ fwBox (4*B), (fwTriangle B v : ℝ) *
      ∑ z ∈ fwBox (5*A), ‖fwStep I S r a p η f z v‖ ^ 2 := by
  let F := fun v => ∑ z ∈ fwBox (5*A), ‖fwStep I S r a p η f z v‖ ^ 2
  have hF (v) : 0 ≤ F v := sum_nonneg fun _ _ => sq_nonneg _
  have ht : W.image turn ⊆ fwBox (4*B) := by
    intro v hv
    obtain ⟨w, h, rfl⟩ := mem_image.mp hv
    exact fwBox_mono (by linarith : B ≤ 4*B) (fwTurn_mem (hw h))
  have he (w : Point) (h : w ∈ W) : fwEnergy r w p (fwRest S r a η w f) = F (turn w) := by
    unfold fwEnergy F
    simp_rw [fwStep_eq hp]
    refine tsum_eq_sum (fun z hz => ?_)
    rw [fwStep_zero (hb.trans ha) r a I S p η hk f hf (fwTurn_mem (hw h)) hz]
    simp
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg ht (fun v _ _ =>
    mul_nonneg (Nat.cast_nonneg _) (hF v)))
  rw [sum_image fwTurn_inj.injOn, mul_sum]
  refine sum_le_sum fun w h => ?_
  rw [he w h]
  exact mul_le_mul_of_nonneg_right (fwTriangle_low hb (fwTurn_mem (hw h))) (hF _)

theorem fwDisp_bound {r a N : ℕ} [NeZero r] {A B C P G K H : ℝ}
    (hb : PDisp.CircleBound) (hi : PDisp.Inter) (hc : 0 ≤ C) (hs : PDisp.Spec C)
    (hN : 1 ≤ N) (hP : 1 ≤ P) (hG : 1 ≤ G) (hK : 0 < K) (hH : 0 ≤ H)
    (har : a.Coprime r) {S : Finset ℕ} (hS : S ⊆ Icc 1 N)
    (has : ∀ s ∈ S, a.Coprime s) (hrs : ∀ s ∈ S, r.Coprime s)
    (hsf : ∀ s ∈ S, Squarefree s) (hr : ∀ s ∈ S, Rough P s) (hg : ∀ s ∈ S, T s ≤ G)
    (hb' : 1 ≤ B) (ha : B ≤ A) (hm : ((r*N*N:ℕ):ℝ) ≤ B) (hh' : 4*H*r*B ≤ 4*A)
    (f : Point → ℂ) (hf : ∀ z, ‖f z‖ ≤ 1) (hf' : ∀ z ∉ fwBox A, f z = 0)
    (p : ℤ → ℂ) (hp : (Function.support p).Finite) (hp' : (∑' k, ‖p k‖) ≤ 1)
    (hk : ∀ k, p k ≠ 0 → ‖p k‖ ≤ 1/K) (hh : ∀ k, p k ≠ 0 → |(k:ℝ)| ≤ H)
    (η : ℕ → ℂ) (hη : ∀ q, ‖η q‖ ≤ 1)
    {W : Finset Point} (hw : W ⊆ fwBox B) :
    (∑ w ∈ W, fwEnergy r w p (fwRest S r a η w f)) ≤
      10000000 * T r ^ 3 * G ^ 6 * A ^ 2 * B ^ 2 / (r:ℝ) *
        ((C*P^(-(1:ℝ)/8)) * (1+Real.log N)^2 +
        (1+Real.log N)^3 * (1/K + 100 * (H/K) * G / P)) := by
  let I := hp.toFinset
  have hp0 : ∀ k ∉ I, p k = 0 := fun k h => not_ne_iff.mp fun hn => h (hp.mem_toFinset.mpr hn)
  have hp1 : ∀ k ∈ I, p k ≠ 0 := fun _ h => hp.mem_toFinset.mp h
  have hb0 : 0 < B := by linarith
  have hs' : ∀ k ∈ I, |(k:ℝ)| * r * B ≤ A := by
    intro k h
    refine le_trans (b := H*r*B) ?_ (by linarith)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hh k (hp1 k h))
      (Nat.cast_nonneg _)) hb0.le
  rw [tsum_eq_sum (s := I) (fun k h => by rw [hp0 k h, norm_zero])] at hp'
  have he := fwCorr_sum hb hi hc hs hN hP hG hK hH har hS has hrs hsf hr hg hb' ha hm hh'
    f hf hf' p hp' (fun k h => hk k (hp1 k h)) (fun k h => hh k (hp1 k h))
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < B ^ 2)).mp
  refine (fwDisp_cover hb' ha r a S hp0 η hs' f hf' hw).trans ?_
  refine (fwStep_bound r a I S p η hη hs' f hf').trans (he.trans_eq ?_)
  unfold fwScale
  ring

end
end Conjectures.Goldbach.Ogp12FactorWeighted_aux
