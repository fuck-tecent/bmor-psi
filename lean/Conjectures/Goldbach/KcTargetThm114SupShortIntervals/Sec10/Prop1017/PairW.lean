import Mathlib
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Prop1017.PairGen
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Weighted.TransferW.Defs
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Weighted.MinBadW

/-! Proposition 10.17, Step 8 (interpolation, weighted): Lemma 5.6 for the weighted pairing
`pairAw` with the good states `goodExt` of Step 5, in terms of the weighted moment `T_RW` of
Step 6 (`KcSec10.W.TR`).  Specialisation of `pairGen_le` (PairGen.lean).  Owner KTf. -/

noncomputable section

open scoped BigOperators
open Finset

namespace KcSec10.P1017

open KcThm26 KcThm26.MinRed KcSec10.W KcSec10.W.TR

open Classical in
lemma H_min_symm (P : PrmW) (hψ : ∀ u, P.ψ (-u) = P.ψ u) (t : ℤ) (a b : ℕ) :
    H_min P (-t) b a = star (H_min P t a b) := by
  unfold H_min
  exact H_min_conj_symm (H := P.H) (Y := P.Y) (ψ := P.ψ) (m_arc := m_arc P) hψ t a b

open Classical in
lemma K_Tw_herm (P : PrmW) (hψ : ∀ u, P.ψ (-u) = P.ψ u) (u u' : (ℕ × ℕ) × ℕ) :
    K_Tw P u' u = star (K_Tw P u u') := by
  unfold K_Tw
  simp only
  set d := Nat.gcd u.2 u'.2
  have hd_symm : Nat.gcd u'.2 u.2 = d := Nat.gcd_comm u'.2 u.2
  set detv : ℤ := (u.1.1 : ℤ) * (u'.1.2 : ℤ) - (u.1.2 : ℤ) * (u'.1.1 : ℤ)
  have hdet_symm : (u'.1.1 : ℤ) * (u.1.2 : ℤ) - (u'.1.2 : ℤ) * (u.1.1 : ℤ) = -detv := by
    simp only [detv]; ring
  simp only [hd_symm, hdet_symm]
  by_cases hcond : u.2 / d ∈ A_Y P ∧ u'.2 / d ∈ A_Y P ∧ P.D ≤ d ∧ d < 2 * P.D ∧ (d : ℤ) ∣ detv
  · have hneg_dvd : (d : ℤ) ∣ (-detv) := dvd_neg.mpr hcond.2.2.2.2
    rw [if_pos ⟨hcond.2.1, hcond.1, hcond.2.2.1, hcond.2.2.2.1, hneg_dvd⟩, if_pos hcond]
    have hd0 : (d : ℤ) ≠ 0 := by have := hcond.2.2.1; have := P.D; omega
    have hdiv_neg : (-detv) / (d : ℤ) = -(detv / (d : ℤ)) := by
      rcases hcond.2.2.2.2 with ⟨w, hw⟩
      rw [hw, show -((d : ℤ) * w) = (d : ℤ) * (-w) by ring,
        Int.mul_ediv_cancel_left _ hd0, Int.mul_ediv_cancel_left _ hd0]
    rw [hdiv_neg, H_min_symm P hψ (detv / (d : ℤ)) (u'.2 / d) (u.2 / d)]
    rw [(cellTW P.U P.T).symm (u'.2 / d) (u.2 / d)]
    simp only [star_mul', star_div₀, star_pow, Complex.star_def, Complex.conj_ofReal]
    ring
  · have hcond' : ¬ (u'.2 / d ∈ A_Y P ∧ u.2 / d ∈ A_Y P ∧ P.D ≤ d ∧ d < 2 * P.D ∧
        (d : ℤ) ∣ (-detv)) := by
      intro hc; exact hcond ⟨hc.2.1, hc.1, hc.2.2.1, hc.2.2.2.1, dvd_neg.mp hc.2.2.2.2⟩
    rw [if_neg hcond', if_neg hcond, star_zero]

open Classical in
lemma K_Aw_herm (P : PrmW) (hψ : ∀ u, P.ψ (-u) = P.ψ u) (g : ℕ) (u u' : (ℕ × ℕ) × ℕ) :
    K_Aw P g u' u = star (K_Aw P g u u') := by
  unfold K_Aw
  by_cases hg : (goodState P u.2 (r_fib P g u.1) ∧ P.ext u.2 (r2_fib P g u.1)) ∧
      (goodState P u'.2 (r_fib P g u'.1) ∧ P.ext u'.2 (r2_fib P g u'.1))
  · rw [if_pos hg, if_pos ⟨hg.2, hg.1⟩]
    exact K_Tw_herm P hψ u u'
  · rw [if_neg hg, if_neg (fun h => hg ⟨h.2, h.1⟩), star_zero]

open Classical in
lemma goodState_iff (P : PrmW) (hg₁ : P.g₁ = 1 / 5) (hg₂ : P.g₂ = 7 / 10) (c : ℕ) (r : ℝ) :
    GoodState P.H P.k P.lam ((1 : ℝ) / 5) (-(7 : ℝ) / 10) P.Y P.D c r ↔ goodState P c r := by
  have h7 : -(7 : ℝ) / 10 = -P.g₂ := by rw [hg₂]; ring
  rw [h7, show ((1 : ℝ) / 5) = P.g₁ by rw [hg₁]]
  unfold GoodState goodState
  simp only [ChowlaMT.distInt, A_Y, P_i, V_i]
  have hset : ∀ U : Finset (Fin P.k), (Finset.Icc 1 P.H).filter (isProdOn P U) =
      (Finset.Icc 1 P.H).filter (fun n => ∃ f : Fin P.k → ℕ,
        (∀ i ∈ U, f i ∈ markSet P.H P.k P.lam i) ∧ n = ∏ i ∈ U, f i) := fun U => by
    ext x; simp only [Finset.mem_filter]; exact Iff.rfl
  simp only [hset]
  constructor <;> (rintro ⟨h1, h2⟩; refine ⟨h1, fun I hI => ?_⟩; convert h2 I hI using 3 <;>
    exact Iff.rfl)

open Classical in
lemma K_Aw_eq (P : PrmW) (hg₁ : P.g₁ = 1 / 5) (hg₂ : P.g₂ = 7 / 10) (g : ℕ)
    (u u' : (ℕ × ℕ) × ℕ) :
    (if goodExt P.H P.k P.lam P.Y P.D P.ext g u ∧ goodExt P.H P.k P.lam P.Y P.D P.ext g u' then
        KTw P.H P.k P.lam P.η P.ψ P.A₀ (JJ P) P.Y P.D (cellTW P.U P.T) u u' else 0) =
      K_Aw P g u u' := by
  unfold K_Aw goodExt
  rw [goodState_iff P hg₁ hg₂, goodState_iff P hg₁ hg₂, K_Tw_eq_defs]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd h1 h2
  · exact absurd h2 h1
  · rfl

open Classical in
/-- **Lemma 5.6, weighted** (Step 8 of Proposition 10.17): the pairing with the good states of
Step 5 is bounded through the weighted moment `T_RW` of Step 6. -/
theorem pairAw_le (P : PrmW) (hg₁ : P.g₁ = 1 / 5) (hg₂ : P.g₂ = 7 / 10)
    (hψ : ∀ u, P.ψ (-u) = P.ψ u) {x₁ x₂ y₁ y₂ : ℕ} {ζ C_β S : ℝ}
    (hH : 4 ≤ P.H) (hk : 1 ≤ P.k) (hCβ : 0 < C_β)
    (hdisj : ∀ i j : Fin P.k, i ≠ j → Disjoint (markSet P.H P.k P.lam i) (markSet P.H P.k P.lam j))
    (hlam : 0 < P.lam 1) (hle : ∀ i : Fin P.k, P.lam 1 ≤ P.lam ((i : ℕ) + 1))
    (hM : 1 ≤ P.M) (hN₀ : 1 ≤ P.N₀) (hMN : P.M * P.N₀ ≤ P.H) (hY1 : 1 ≤ P.Y) (hD1 : 1 ≤ P.D)
    (hz : ∀ i : Fin P.k, ∀ p ∈ markSet P.H P.k P.lam i,
      (p : ℝ) < Real.exp ((Real.log (P.H : ℝ)) ^ ζ))
    (hV_pos : 0 < Vmass P.H P.k P.lam)
    {α β : ℕ → ℂ} (hα : ∀ m, ‖α m‖ ≤ (Real.log (P.H : ℝ)) ^ (C_β / 2))
    (hβ : ∀ n, ‖β n‖ ≤ (Real.log (P.H : ℝ)) ^ (C_β / 2))
    (I_M : Finset ℕ) (hI_M : I_M = (Finset.Ioc x₁ x₂).filter (fun m =>
      (m = 1 ∨ Real.exp (Real.log (P.H : ℝ) ^ ζ) < (m.minFac : ℝ)) ∧ Nat.Coprime m P.H))
    (hS : (∑ g ∈ Finset.range P.H, kappaJ P.H P.k P.lam (JJ P) *
      ∑ u ∈ SFiber P.H P.k P.lam (JJ P) P.M P.N₀ P.Y P.D g,
        ‖fD I_M (Finset.Ioc y₁ y₂) α β u‖ ^ 2) ≤ S) :
    ‖pairAw P.H P.k P.lam P.η P.ψ P.A₀ (JJ P) P.M P.N₀ P.Y P.D I_M (Finset.Ioc y₁ y₂) α β
        (cellTW P.U P.T) (goodExt P.H P.k P.lam P.Y P.D P.ext)‖ ≤
      (1040 * (P.D : ℝ) * (P.Y : ℝ) * Real.log (P.H : ℝ) ^ (2 * C_β)) ^
          (1 / (2 * (RR P : ℝ))) *
        S ^ (1 - 1 / (2 * (RR P : ℝ))) * ‖T_RW P‖ ^ (1 / (2 * (RR P : ℝ))) := by
  subst hI_M
  have key := pairGen_le (J := JJ P) (m_exp := ⌊(P.ϱ * Real.log (Lg P) / Real.log 2)⌋₊)
    (M₁ := x₁) (M₂ := x₂) (N₁ := y₁) (N₂ := y₂) (Y := P.Y) (D := P.D) (S := S)
    hH hk hCβ hdisj hlam hle hM hN₀ hMN hY1 hD1 hz hV_pos hα hβ (K_Aw P) (K_Aw_herm P hψ) hS
  have hpair : pairAw P.H P.k P.lam P.η P.ψ P.A₀ (JJ P) P.M P.N₀ P.Y P.D
      ((Finset.Ioc x₁ x₂).filter (fun m =>
        (m = 1 ∨ Real.exp (Real.log (P.H : ℝ) ^ ζ) < (m.minFac : ℝ)) ∧ Nat.Coprime m P.H))
      (Finset.Ioc y₁ y₂) α β (cellTW P.U P.T) (goodExt P.H P.k P.lam P.Y P.D P.ext) =
      ∑ g ∈ Finset.range P.H, (kappaJ P.H P.k P.lam (JJ P) : ℂ) *
        ∑ u ∈ SFiber P.H P.k P.lam (JJ P) P.M P.N₀ P.Y P.D g,
          ∑ u' ∈ SFiber P.H P.k P.lam (JJ P) P.M P.N₀ P.Y P.D g,
            star (fD ((Finset.Ioc x₁ x₂).filter (fun m =>
              (m = 1 ∨ Real.exp (Real.log (P.H : ℝ) ^ ζ) < (m.minFac : ℝ)) ∧ Nat.Coprime m P.H))
              (Finset.Ioc y₁ y₂) α β u) * K_Aw P g u u' *
            fD ((Finset.Ioc x₁ x₂).filter (fun m =>
              (m = 1 ∨ Real.exp (Real.log (P.H : ℝ) ^ ζ) < (m.minFac : ℝ)) ∧ Nat.Coprime m P.H))
              (Finset.Ioc y₁ y₂) α β u' := by
    unfold pairAw
    refine Finset.sum_congr rfl fun g _ =>
      congrArg (fun t => (kappaJ P.H P.k P.lam (JJ P) : ℂ) * t) ?_
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun u' _ => ?_
    rw [K_Aw_eq P hg₁ hg₂]
  rw [hpair]
  refine le_of_le_of_eq (le_of_eq_of_le ?_ key) ?_
  · rfl
  · rfl

end KcSec10.P1017
