import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.RobertMaximalWindow
import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.RobertDualBoxes

/-! Freezing the variable sextic phase inside the maximal moment on each
cross-scale rectangle in Part I, §6. -/
namespace RivatSargos2001
open Finset MeasureTheory
open LeanLab.BakerHarmanPintz1997.PortedVanDerCorput (eK eK_norm eK_add)
noncomputable section

private theorem rs_masked_prefix (S : Finset ℕ) (u : ℕ → ℂ) (q : ℕ) :
    ∑ n ∈ range q, (if n ∈ S then u n else 0) = rsPrefix S u q := by
  rw [← sum_filter]
  unfold rsPrefix
  congr 1
  ext n
  simp [and_comm]

theorem rs_sextic_prefix {S : Finset ℕ} (u : ℕ → ℂ) {q Q : ℕ} (hq : q < Q)
    (r P : ℝ) (hp : ∀ k < Q, ‖rsPrefix S u k‖ ≤ P) :
    ‖rsPrefix S (fun n => eK (r*(n:ℝ)^6)*u n) q‖ ≤
      (1+2*Real.pi*|r| *(Q:ℝ)^6)*P := by
  let W := fun n : ℕ => eK (r*(n:ℝ)^6)
  let U := fun n : ℕ => if n ∈ S then u n else 0
  have hP : 0 ≤ P := (norm_nonneg _).trans (hp 0 (by omega))
  have he (n : ℕ) : (∑ i ∈ range n, W i*U i) = rsPrefix S (fun i => W i*u i) n := by
    rw [← rs_masked_prefix]
    apply sum_congr rfl
    intro i _
    dsimp [U]
    split_ifs <;> simp
  cases q with
  | zero => simp [rsPrefix]; positivity
  | succ k =>
    have hab := rs_prefix_abel k W U P (fun j hj => by
      rw [show (∑ i ∈ range j, U i) = rsPrefix S u j from rs_masked_prefix S u j]
      exact hp j (by omega))
    have hd (j : ℕ) : ‖W (j+1)-W j‖ ≤
        (2*Real.pi*|r|)*(((j+1:ℕ):ℝ)^6-(j:ℝ)^6) := by
      have hinc : (j:ℝ)^6 ≤ ((j+1:ℕ):ℝ)^6 := pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.le_succ j) _
      apply (rs_eK_lipschitz _ _).trans
      rw [← mul_sub,abs_mul,abs_of_nonneg (sub_nonneg.mpr hinc)]
      exact le_of_eq (by ring)
    have hv : ∑ j ∈ range k, ‖W (j+1)-W j‖ ≤ (2*Real.pi*|r|)*(Q:ℝ)^6 := by
      calc
        _ ≤ _ := sum_le_sum fun j _ => hd j
        _ = (2*Real.pi*|r|)*(k:ℝ)^6 := by
          rw [← mul_sum, Finset.sum_range_sub (fun j : ℕ => (j:ℝ)^6) k]
          simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
          (by exact_mod_cast (show k ≤ Q by omega)) _) (by positivity)
    rw [← he]
    apply hab.trans
    rw [show ‖W k‖=1 from eK_norm _]
    exact mul_le_mul_of_nonneg_right (add_le_add_right hv 1) hP

def rsTwistedMax (S : Finset ℕ) (a : ℕ → ℂ) (K : ℕ) (r : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :=
  rsMaxSixth S (fun n => eK (r p*(n:ℝ)^6)*a n) K p

theorem rs_twisted_pointwise (S : Finset ℕ) (a : ℕ → ℂ) (K : ℕ) (r : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    rsTwistedMax S a K r p ≤
      (1+2*Real.pi*|r p| *((2^K:ℕ):ℝ)^6)^6 * rsMaxSixth S a K p := by
  let u := rsWave a p
  let H := range (2^K)
  have hH : H.Nonempty := nonempty_range_iff.mpr (by positivity)
  obtain ⟨q,hq,hmax⟩ := Finset.exists_mem_eq_sup' hH (fun k => ‖rsPrefix S u k‖)
  have hp (k : ℕ) (hk : k < 2^K) : ‖rsPrefix S u k‖ ≤ ‖rsPrefix S u q‖ := by
    rw [← hmax]
    exact le_sup' (fun k => ‖rsPrefix S u k‖) (mem_range.mpr hk)
  unfold rsTwistedMax rsMaxSixth
  apply Finset.sup'_le hH
  intro k hk
  have h := rs_sextic_prefix (S := S) u (mem_range.mp hk) (r p) _ hp
  have he : rsPrefix S (rsWave (fun n => eK (r p*(n:ℝ)^6)*a n) p) k =
      rsPrefix S (fun n => eK (r p*(n:ℝ)^6)*u n) k := by
    apply sum_congr rfl
    intro n _
    dsimp [u,rsWave]; ring
  rw [he]
  refine (pow_le_pow_left₀ (norm_nonneg _) h 6).trans ?_
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact le_sup' (fun k => ‖rsPrefix S u k‖^6) hq

private theorem rs_twisted_continuous (S : Finset ℕ) (a : ℕ → ℂ) (K : ℕ)
    {r : ℝ × ℝ → ℝ} (hr : Continuous r) : Continuous (rsTwistedMax S a K r) := by
  unfold rsTwistedMax rsMaxSixth
  apply Continuous.finset_sup'_apply
  intro q _
  unfold rsPrefix rsWave typeIPhase eK
  fun_prop

/-- The parameter-dependent sextic coefficient may vary all across a
rectangle, provided the product of its magnitude with the sixth power of
the frequency cutoff is at most B. -/
theorem rs_twisted_local_sixth (S : Finset ℕ) (a : ℕ → ℂ) (ha : ∀ n ∈ S, ‖a n‖ ≤ 1)
    (K : ℕ) {L B : ℝ} (hL : 0 < L) (hB : 0 ≤ B) (t : ℝ) (r : ℝ × ℝ → ℝ)
    (hr : Continuous r) (hb : ∀ y ∈ Set.Icc t (t+2*L), ∀ x ∈ Set.Icc (0:ℝ) 1,
      |r (y,x)| *((2^K:ℕ):ℝ)^6 ≤ B) :
    (∫ y : ℝ in t..t+2*L, ∫ x : ℝ in 0..1, rsTwistedMax S a K r (y,x)) ≤
      (1+2*Real.pi*B)^6*(8*(K:ℝ)^6*(∫ y : ℝ in -L..L, rsProfile S (fun _ => 1) y)) := by
  let C := (1+2*Real.pi*B)^6
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have ht := rs_twisted_continuous S a K hr
  have hm := rs_max_sixth_continuous S a K
  have hct : Continuous (fun y => ∫ x : ℝ in 0..1, rsTwistedMax S a K r (y,x)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun y x => rsTwistedMax S a K r (y,x)) ht _ _
  have hcm : Continuous (fun y => ∫ x : ℝ in 0..1, rsMaxSixth S a K (y,x)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun y x => rsMaxSixth S a K (y,x)) hm _ _
  have hpt (y x : ℝ) (hy : y ∈ Set.Icc t (t+2*L)) (hx : x ∈ Set.Icc (0:ℝ) 1) :
      rsTwistedMax S a K r (y,x) ≤ C*rsMaxSixth S a K (y,x) := by
    apply (rs_twisted_pointwise S a K r (y,x)).trans
    have hnon : 0 ≤ rsMaxSixth S a K (y,x) :=
      (show 0 ≤ ‖rsPrefix S (rsWave a (y,x)) 0‖^6 by positivity).trans
        (le_sup' (fun q => ‖rsPrefix S (rsWave a (y,x)) q‖^6) (mem_range.mpr (by positivity)))
    apply mul_le_mul_of_nonneg_right _ hnon
    apply pow_le_pow_left₀ (by positivity)
    have hh := mul_le_mul_of_nonneg_left (hb y hy x hx) (show 0 ≤ 2*Real.pi by positivity)
    linarith only [hh]
  calc
    _ ≤ ∫ y : ℝ in t..t+2*L, C*(∫ x : ℝ in 0..1, rsMaxSixth S a K (y,x)) := by
      apply intervalIntegral.integral_mono_on (by linarith) (hct.intervalIntegrable _ _)
        ((continuous_const.mul hcm).intervalIntegrable _ _)
      intro y hy
      change _ ≤ C*(∫ x : ℝ in 0..1, rsMaxSixth S a K (y,x))
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_mono_on (by norm_num)
        ((ht.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
        ((continuous_const.mul (hm.comp (continuous_const.prodMk continuous_id))).intervalIntegrable _ _)
      exact fun x hx => hpt y x hy hx
    _ = C*(∫ y : ℝ in t..t+2*L, ∫ x : ℝ in 0..1, rsMaxSixth S a K (y,x)) :=
      intervalIntegral.integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (rs_local_max_sixth S a ha K hL t) hC

end
end RivatSargos2001

/-! The actual variable sextic coefficient on a cross-scale rectangle in
Robert–Sargos, Part I, §6. -/
namespace RivatSargos2001
open Finset MeasureTheory
open LeanLab.BakerHarmanPintz1997.PortedVanDerCorput (eK eK_norm eK_add)
noncomputable section

def rsCrossMax (S : Finset ℕ) (K : ℕ) (x y : ℝ) : ℝ :=
  (range (2^K)).sup' (nonempty_range_iff.mpr (by positivity)) (fun q =>
    ‖rsPrefix S (fun n => eK (x*(n:ℝ)^2+y*(n:ℝ)^4+4*y^2/x*(n:ℝ)^6)) q‖^6)

/-- The sixth moment of the exact transformed polynomial on a unit-by-2M⁻³
rectangle is controlled by the centered unweighted moment on the same scale.
The maximum over endpoints is inside both integrals. -/
theorem rs_cross_rectangle (S : Finset ℕ) (K : ℕ) {Δ M A c d : ℝ} (hΔ : 0 < Δ)
    (hΔ1 : Δ ≤ 1/2) (hM : 0 < M) (hK : ((2^K:ℕ):ℝ) ≤ A*M)
    (hc : 1/(8*Δ) ≤ c) (hd : |d| ≤ 1/(2*Δ*M^3)) :
    (∫ y : ℝ in d-1/M^3..d+1/M^3, ∫ u : ℝ in 0..1, rsCrossMax S K (c+u) y) ≤
      (1+2*Real.pi*(384*A^6))^6*(8*(K:ℝ)^6*
        (∫ y : ℝ in -(1/M^3)..1/M^3, rsProfile S (fun _ => 1) y)) := by
  let L := 1/M^3
  have hL : 0 < L := by dsimp [L]; positivity
  have hc0 : 0 < c := (by positivity : 0 < 1/(8*Δ)).trans_le hc
  let r := fun p : ℝ × ℝ => 4*p.1^2/(c+max 0 p.2)-4*d^2/c
  let a := fun n : ℕ => eK (c*(n:ℝ)^2+4*d^2/c*(n:ℝ)^6)
  have hr : Continuous r := by
    have hmax : Continuous (fun p : ℝ × ℝ => max (0:ℝ) p.2) := continuous_const.max continuous_snd
    have hden : ∀ p : ℝ × ℝ, c+max 0 p.2 ≠ 0 := fun p => (add_pos_of_pos_of_nonneg hc0 (le_max_left _ _)).ne'
    exact ((continuous_const.mul (continuous_fst.pow 2)).div (continuous_const.add hmax) hden).sub continuous_const
  have ha : ∀ n ∈ S, ‖a n‖ ≤ 1 := fun n _ => (eK_norm _).le
  have hb (y : ℝ) (hy : y ∈ Set.Icc (d-L) (d-L+2*L)) (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1) :
      |r (y,u)| *((2^K:ℕ):ℝ)^6 ≤ 384*A^6 := by
    have hyd : |y-d| ≤ L := abs_le.mpr ⟨by linarith [hy.1],by linarith [hy.2]⟩
    have hyabs : |y| ≤ 1/(Δ*M^3) := by
      have hsum := abs_add_le (y-d) d
      rw [sub_add_cancel] at hsum
      have hh : 1/(2*Δ*M^3)+L ≤ 1/(Δ*M^3) := by
        dsimp [L]
        apply (mul_le_mul_iff_of_pos_right (show 0 < 2*Δ*M^3 by positivity)).mp
        field_simp
        linarith
      linarith only [hsum,hd,hyd,hh]
    have hd' : |d| ≤ 1/(Δ*M^3) := hd.trans (one_div_le_one_div_of_le (by positivity) (by nlinarith [mul_pos hΔ (pow_pos hM 3)]))
    have hcoef := rs_box_sixth_freezing hΔ hM (hc.trans (by linarith [hu.1] : c ≤ c+u)) hc hyabs hd'
      (show |c+u-c| ≤ 1 by rw [add_sub_cancel_left,abs_of_nonneg hu.1]; exact hu.2)
      (hyd.trans (by dsimp [L]; exact div_le_div_of_nonneg_right (by norm_num) (by positivity)))
    have hpow := pow_le_pow_left₀ (show 0 ≤ ((2^K:ℕ):ℝ) by positivity) hK 6
    dsimp [r]
    rw [max_eq_right hu.1]
    have hp := mul_le_mul hcoef hpow (by positivity) (by positivity)
    apply hp.trans_eq
    rw [mul_pow]
    field_simp
  have ht := rs_twisted_local_sixth S a ha K hL (show 0 ≤ 384*A^6 by positivity) (d-L) r hr hb
  have he (y u : ℝ) (hu : u ∈ Set.uIcc 0 1) : rsCrossMax S K (c+u) y = rsTwistedMax S a K r (y,u) := by
    have hu0 : 0 ≤ u := (Set.uIcc_of_le (by norm_num : (0:ℝ)≤1) ▸ hu).1
    unfold rsCrossMax rsTwistedMax rsMaxSixth
    congr 1
    funext q
    congr 2
    apply sum_congr rfl
    intro n _
    dsimp [rsWave,r,a]
    rw [max_eq_right hu0]
    change eK _ = eK _ * eK _ * eK _
    rw [← eK_add,← eK_add]
    congr 1
    ring
  change (∫ y : ℝ in d-L..d+L, ∫ u : ℝ in 0..1, rsCrossMax S K (c+u) y) ≤ _
  rw [show d+L=d-L+2*L by ring]
  apply le_trans (le_of_eq (intervalIntegral.integral_congr (fun y _ => intervalIntegral.integral_congr (he y))))
  exact ht

end
end RivatSargos2001
