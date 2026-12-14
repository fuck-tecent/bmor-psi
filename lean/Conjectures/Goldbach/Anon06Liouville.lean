import Mathlib
import Main
import Conjectures.Goldbach.Anon06Mobius

/- Adapted from quietsmile, Anon06Mobius, commit 0f7dc6687, Apache-2.0.
   Use the full Liouville sign in the typical sum. The exceptional set
   and the fourth divisor moment are independent of this choice. -/

open Finset Filter ChowlaPoolTypeI DeltaMean ASingle ASingle.Atypical ArithmeticFunction
open DeltaTransfer
open scoped Classical
noncomputable section
namespace ShiftedDeltaSign

def signC (n : ℕ) : ℂ := (liouville n : ℤ)

lemma sign_le (n : ℕ) : ‖signC n‖ ≤ 1 := by
  by_cases hn : n = 0
  · simp [signC, hn]
  · simp [signC, liouville_apply hn, norm_pow]

lemma sign_eq {n : ℕ} (hn : 0 < n) :
    (-1:ℝ)^n.primeFactorsList.length = (liouville n : ℝ) := by
  rw [liouville_apply hn.ne', cardFactors_apply]
  simp

lemma real_le (n : ℕ) : |(liouville n : ℝ)| ≤ 1 := by
  by_cases hn : n = 0
  · simp [hn]
  · simp [liouville_apply hn, abs_pow]

def SignEstimate (P : PoolPredicate) : Prop :=
  ∀ {η : ℝ}, 0 < η → η < 1 → ∃ k : ℕ, 1 ≤ k ∧
  ∀ᶠ H : ℕ in atTop, ∀ X h : ℕ, 1 + X + h ≤ H → 1 ≤ h → h ∣ H →
    (h : ℝ) ≤ Real.log H →
    Cancellation ((Icc 1 X).filter (P η H k)) (fun n => signC (n+h))
      (2 * ((H:ℝ)/(Real.log H)^26))

theorem sign_bridge :
    SignEstimate ASingle.Typical := by
  intro η he he'
  obtain ⟨k,k',hk,_,hh⟩ := Ogp.progress he he' (show (0:ℝ) < 1 by norm_num) (show (0:ℝ) < 26 by norm_num)
  refine ⟨k,hk,?_⟩
  have hb : Ogp.Bdd signC := by
    refine ⟨sign_le, by simp [signC, liouville_apply_one], ?_⟩
    intro a b hab
    simp [signC, liouville_apply_mul]
  filter_upwards [hh,Ogp.shift_below he he' (show (0:ℝ) < 1 by norm_num)] with H hprog hbelow
  intro X h hsize hh hd hl f h1 h2 h3
  have hlog : (h:ℝ) ≤ Real.log H ^ (1:ℝ) := by simpa using hl
  have hu := Ogp.factors hb (fun p hpr _ => by simp [signC,liouville_apply hpr.ne_zero, cardFactors_apply_prime hpr]) (hbelow h hh hd hlog).1
  have hv := (hprog 1 X 1 0 h le_rfl hsize hh hd hlog le_rfl
    ((Nat.cast_le.mpr hh).trans hlog) signC f hu ⟨h1,h2,h3⟩).1
  have heq : Ico 1 (1+X) = Icc 1 X := by ext n; simp; omega
  simpa [heq,Nat.mod_one,Real.rpow_ofNat] using hv

lemma sign_result {X h : ℕ} {R K : ℝ} {s : Finset ℕ} (hd : PrimeBound) (hx : 1 ≤ X)
    (hs : s ⊆ Icc 1 X) (hR : 0 ≤ R) (hK : 0 < K)
    (hc : Cancellation s (fun n => signC (n+h)) R) :
    |∑ n ∈ s, W n * (liouville (n+h) : ℝ)| ≤
      K^3 * R + (X:ℝ) * (1+Real.log X)^15 / K^2 := by
  have hm : (∑ n ∈ s, (d n:ℝ)^4) ≤ (X:ℝ) * (1+Real.log X)^15 :=
    (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans (moment hx)
  rw [← Real.norm_eq_abs,← Complex.norm_real, Complex.ofReal_sum]
  simp only [Complex.ofReal_mul,Complex.ofReal_intCast]
  exact (transfer (fun n hn => (mem_Icc.mp (hs hn)).1) (fun n => sign_le (n+h))
    hR hK hc _ (complex_le hd) (by simp [W,tau_one]) weight_mul).trans
      (add_le_add_right (div_le_div_of_nonneg_right hm (sq_nonneg _)) _)

lemma sign_split {X H h : ℕ} {P : ℕ → Prop} {ε C : ℝ}
    (hd : PrimeBound) (hx : 1 ≤ X) (hxH : X ≤ H) (hl : 1 ≤ Real.log H)
    (he : 0 < ε)
    (hc : Cancellation ((Icc 1 X).filter P) (fun n => signC (n+h)) (2*((H:ℝ)/(Real.log H)^26)))
    (ha : ∑ n ∈ (Icc 1 H).filter (fun n => ¬ P n), W n ≤ C * H * Real.log H ^ (-1/2+ε)) :
    |∑ n ∈ Icc 1 X, W n * (liouville (n+h) : ℝ)| ≤
      (32770 + C) * H * Real.log H ^ (-1/2+ε) := by
  have hx1 : (1:ℝ) ≤ X := by exact_mod_cast hx
  have hx2 : (X:ℝ) ≤ H := by exact_mod_cast hxH
  have hl' : 0 < Real.log H := by linarith
  rw [← sum_filter_add_sum_filter_not _ P, add_mul,add_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (sign_result hd hx (filter_subset _ _) (by positivity) (show 0 < (Real.log H)^8 by positivity) hc).trans ?_
    refine (budget (Nat.cast_nonneg _) hx2 hl hx1 (Real.log_le_log (by linarith) hx2)).trans ?_
    rw [div_eq_mul_inv,← Real.rpow_neg_one]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hl (by linarith)) (by positivity)
  · refine (abs_sum_le_sum_abs _ _).trans (le_trans (sum_le_sum (g := W) ?_) (le_trans ?_ ha))
    · intro n _
      rw [abs_mul,abs_of_nonneg (nonneg n)]
      exact mul_le_of_le_one_right (nonneg n) (real_le (n+h))
    · exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (Icc_subset_Icc le_rfl hxH))
        (fun n _ _ => nonneg n)

end ShiftedDeltaSign
end

open ShiftedDeltaSign

theorem Conjectures.Goldbach.Anon06Liouville : (by
  classical
  exact
    let τ := fun n : ℕ => (∏ j ∈ Finset.Icc 1 n, (1 - (Polynomial.X : Polynomial ℤ)^j)^24).coeff (n-1)
    let a := fun n : ℕ => (τ n : ℝ) / (n : ℝ) ^ (11/2 : ℝ)
    let l := fun n : ℕ => (-1 : ℝ)^n.primeFactorsList.length
    ∀ h : ℕ, 0 < h → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ X : ℕ, N ≤ X → |∑ n ∈ Finset.Icc 1 X, (a n)^2 * l (n+h)| ≤ C * X * Real.log X ^ (-1/2+ε)) := by
  intro τ a l h hh ε he
  have hd : PrimeBound := DTauPack.allPrimes
  have ha : Exceptional ASingle.Typical :=
    DeltaTransfer.from_lower hd DeltaTransfer.mertens_upper DeltaHeight.lower
  have ht : SignEstimate ASingle.Typical := sign_bridge
  have hs (n : ℕ) : l (n+h) = (liouville (n+h) : ℝ) := sign_eq (by omega)
  simp_rw [hs]
  change ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
    |∑ n ∈ Icc 1 X, W n * (liouville (n+h) : ℝ)| ≤ C * X * Real.log X ^ (-1/2+ε)
  by_cases hl : 1/2 ≤ ε
  · obtain ⟨C,hC,H⟩ := DeltaMean.mean
    have hu : Tendsto (fun X : ℕ => Real.log (X:ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hu.eventually_ge_atTop 1)
    refine ⟨C,hC,N,fun X hX => ?_⟩
    rw [show Icc 1 X = Ioc 0 X by ext n; simp; omega]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := W) ?_).trans ((H X).trans ?_))
    · intro n _
      rw [abs_mul, abs_of_nonneg (nonneg n)]
      exact mul_le_of_le_one_right (nonneg n) (real_le (n+h))
    · exact le_mul_of_one_le_right (by positivity) (Real.one_le_rpow (hN X hX) (by linarith))
  obtain ⟨η,hη,hη',hm⟩ := ha ε he (lt_of_not_ge hl)
  obtain ⟨k,hk,hg⟩ := ht hη hη'
  obtain ⟨C,hC,hb⟩ := hm k hk
  have lim : Tendsto (fun X : ℕ => Real.log (X:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((hg.and hb).and ((lim.eventually_ge_atTop h).and
    (eventually_ge_atTop 1)))
  refine ⟨(32770+C)*(3*h),by positivity,N,fun X hx => ?_⟩
  let H := h * (X+2)
  have hx1 := (hN X hx).2.2
  have hxH : X ≤ H := by unfold H; nlinarith
  have hsize : 1 + X + h ≤ H := by unfold H; nlinarith
  have hmax : (H:ℝ) ≤ 3*h*(X:ℝ) := by
    exact_mod_cast (show H ≤ 3*h*X by unfold H; nlinarith)
  obtain ⟨⟨htyp,hbad⟩,hlog,_⟩ := hN H (hx.trans hxH)
  have hlog' : 1 ≤ Real.log X := le_trans (by exact_mod_cast hh : (1:ℝ) ≤ h) (hN X hx).2.1
  have hcmp := Real.log_le_log (Nat.cast_pos.mpr hx1) (Nat.cast_le.mpr hxH)
  have main := sign_split hd hx1 hxH (hlog'.trans hcmp) he
    (htyp X h hsize hh (dvd_mul_right h _) hlog) hbad
  refine main.trans ?_
  rw [mul_assoc (32770+C) (3*h)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hmax (by positivity))
    (Real.rpow_le_rpow_of_nonpos (by linarith) hcmp (by linarith)) (by positivity) (by positivity)
