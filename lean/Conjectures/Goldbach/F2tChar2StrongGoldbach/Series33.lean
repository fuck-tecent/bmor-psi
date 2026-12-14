import Conjectures.Goldbach.F2tChar2StrongGoldbach.Part27b2CSplitAndRegimesFq
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Part29bTDualSubBoxAndCRTFq
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series04
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series07
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series10
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series14
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series22
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series25
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series27
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series31
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series32

-- Adapted for this bundle from SuperPolyChar2.Part39cWitnessFibre. See entry for licenses and changes.
section Part39cWitnessFibre
namespace SuperPolyChar2.Part39c

open Polynomial Finset
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27a2A GoldbachF2tExp2CorrAux.Part27a2B
open GoldbachF2tExp2CorrAux.Part27a3A GoldbachF2tExp2CorrAux.Part27b1A GoldbachF2tExp2CorrAux.Part27b1
open GoldbachF2tExp2CorrAux.Part27b2A GoldbachF2tExp2CorrAux.Part27b2C GoldbachF2tExp2CorrAux.Part27b2D
open GoldbachF2tExp2CorrAux.Part29c1
open SuperPolyChar2.Part32a SuperPolyChar2.Part32b SuperPolyChar2.Part32c
open SuperPolyChar2.Part32d
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

noncomputable local instance (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    Fintype (degreeLT F n) := fintypeDegreeLTK F n

set_option maxHeartbeats 4000000 in
theorem not_rough_of_marker {F : Type*} [Field F] {D P : F[X]} {W y : ℕ}
    (hD : D ≠ 0) (hPm : P.Monic) (hPi : Irreducible P) (hPD : P ∣ D)
    (hlo : W < P.natDegree) (hhi : P.natDegree < y) :
    ¬ isRoughEventK W y D := by
  intro ⟨A, hAm, hAD, hAW, hrough⟩
  have hprod : A * (D /ₘ A) = D := by
    have he := Polynomial.modByMonic_add_div D A
    rwa [(Polynomial.modByMonic_eq_zero_iff_dvd hAm).mpr hAD, zero_add] at he
  have hq0 : D /ₘ A ≠ 0 := fun hz => hD (by rw [← hprod, hz, mul_zero])
  have hp : Prime P := UniqueFactorizationMonoid.irreducible_iff_prime.mp hPi
  have hPA : ¬ P ∣ A := fun hd => (not_le_of_gt hlo)
    ((Polynomial.natDegree_le_of_dvd hd hAm.ne_zero).trans hAW)
  have hpq := (hp.dvd_or_dvd (hprod.symm ▸ hPD)).resolve_left hPA
  exact (not_le_of_gt hhi) (hrough P ((mem_irredSuppK_iff hq0).mpr ⟨hPm, hPi, hpq⟩))

set_option maxHeartbeats 4000000 in
theorem conductor_weight_invariant {k n m : ℕ} (π : K[X])
    (hdeg : π.natDegree + 2 * m ≤ n + 1) (h : Fin k → K[X])
    (W : (Fin k → K[X]) → ℝ) (x v : degreeLT K n) (hv : v ∈ axisSubgroupK π hdeg) :
    W (fun i => axisD π ((monicOfDegLT (K := K) n (x + v)).1 + h i)) =
      W (fun i => axisD π ((monicOfDegLT (K := K) n x).1 + h i)) := by
  obtain ⟨z, rfl⟩ := hv
  apply congrArg W
  funext i
  rw [monicOfDegLT_add]
  change axisD π ((monicOfDegLT (K := K) n x).1 + π * z.1 ^ 2 + h i) = _
  rw [add_right_comm, axisD_add_pi_mul_sq]

set_option maxHeartbeats 4000000 in
theorem no_cross_empty {k n J H : ℕ} {π : K[X]} (hπm : π.Monic) (hπi : Irreducible π)
    (h : Fin k → K[X]) (hinj : Function.Injective h) (hh : ∀ i, (h i).natDegree ≤ H)
    (hH : H < π.natDegree) (hJ : π.natDegree + H ≤ J) (x : degreeLT K n) :
    ¬ hasCrossCollK (j := 0) π h J [] rfl x := by
  rintro ⟨r, s, hne, P, _, _, hPJ, hPr, hPs⟩
  have hi : r.2 ≠ s.2 := fun he => hne (Prod.ext (Subsingleton.elim _ _) he)
  simp only [bitShiftSum, List.length_nil, Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hPr hPs
  let g := h r.2 + h s.2
  have hg : g ≠ 0 := fun hz => hi (hinj (add_eq_zero_iff_eq_polyK.mp hz))
  have hgH : g.natDegree ≤ H := (Polynomial.natDegree_add_le _ _).trans (max_le (hh _) (hh _))
  have hg0 : axisD π g ≠ 0 := by
    intro hz
    have hs := axis_frob_identity π g
    rw [hz] at hs
    have he : π * g = (axisE π g) ^ 2 := by simpa using hs
    have hp : Prime π := UniqueFactorizationMonoid.irreducible_iff_prime.mp hπi
    obtain ⟨z, hZ⟩ := hp.dvd_of_dvd_pow ⟨g, he.symm⟩
    have hdiv : π ∣ g := ⟨z^2, mul_left_cancel₀ hπm.ne_zero (by rw [he, hZ]; ring)⟩
    exact (not_le_of_gt hH) ((Polynomial.natDegree_le_of_dvd hdiv hg).trans hgH)
  have hPg : P ∣ axisD π g := by
    have he : axisD π g = axisD π ((monicOfDegLT (K := K) n x).1 + h r.2) +
        axisD π ((monicOfDegLT (K := K) n x).1 + h s.2) := by
      rw [← axisD_add]
      congr 1
      dsimp [g]
      rw [show (monicOfDegLT (K := K) n x).1 + h r.2 + ((monicOfDegLT (K := K) n x).1 + h s.2) =
        ((monicOfDegLT (K := K) n x).1 + (monicOfDegLT (K := K) n x).1) + (h r.2 + h s.2) by ring,
        (add_self_polyK), zero_add]
    rw [he]
    exact dvd_add hPr hPs
  exact (not_le_of_gt hPJ) ((Polynomial.natDegree_le_of_dvd hPg hg0).trans
    ((axisD_natDegree_le (le_refl π.natDegree) hgH).trans hJ))

set_option maxHeartbeats 4000000 in
noncomputable def fibreMean {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (S : AddSubgroup G) (f : G → ℝ) (x : G) : ℝ :=
  (1 / (subgroupCard S : ℝ)) * ∑ v ∈ univ.filter (· ∈ S), f (x + v)

set_option maxHeartbeats 4000000 in
theorem sum_weighted_fibreMean {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (S : AddSubgroup G) (f W : G → ℝ)
    (hinv : ∀ x v, v ∈ S → W (x + v) = W x) :
    (∑ x, W x * fibreMean S f x) = ∑ x, W x * f x := by
  classical
  have hs : (0 : ℝ) < (subgroupCard S : ℝ) := by exact_mod_cast subgroupCard_pos S
  unfold fibreMean
  calc
    _ = (1 / (subgroupCard S : ℝ)) *
        ∑ x, ∑ v ∈ univ.filter (· ∈ S), W x * f (x + v) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [← Finset.mul_sum]; ring
    _ = (1 / (subgroupCard S : ℝ)) *
        ∑ v ∈ univ.filter (· ∈ S), ∑ x, W (x + v) * f (x + v) := by
          rw [Finset.sum_comm]; congr 1
          exact Finset.sum_congr rfl (fun v hv => Finset.sum_congr rfl
            (fun x _ => by rw [hinv x v (Finset.mem_filter.mp hv).2]))
    _ = _ := by
      simp_rw [show ∀ v : G, (∑ x, W (x + v) * f (x + v)) = ∑ x, W x * f x from
        fun v => Equiv.sum_comp (Equiv.addRight v) (fun x => W x * f x)]
      rw [Finset.sum_const, nsmul_eq_mul]
      change (1 / (subgroupCard S : ℝ)) * ((subgroupCard S : ℝ) * _) = _
      rw [← mul_assoc, one_div_mul_cancel hs.ne', one_mul]

set_option maxHeartbeats 4000000 in
theorem abs_fibreMean_le_one {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (S : AddSubgroup G) (f : G → ℝ) (hf : ∀ x, |f x| ≤ 1) (x : G) :
    |fibreMean S f x| ≤ 1 := by
  have hs : (0 : ℝ) < (subgroupCard S : ℝ) := by exact_mod_cast subgroupCard_pos S
  unfold fibreMean
  rw [abs_mul, abs_of_pos (one_div_pos.mpr hs)]
  calc _ ≤ (1 / (subgroupCard S : ℝ)) * ∑ _v ∈ univ.filter (· ∈ S), (1 : ℝ) :=
        mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum (fun _ _ => hf _))) (by positivity)
    _ = 1 := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]; exact one_div_mul_cancel hs.ne'

structure FibreBudget (K : Type*) [Fintype K] (k n r d m H J D W y a e : ℕ) : Prop where
  k_pos : 1 ≤ k
  odd : n + r = 2*d + 1
  split : d + m = n
  m_large : 48 ≤ m
  J_pos : 1 ≤ J
  r_le : r ≤ J
  remainder : (m+1)/2 + H + D + 1 ≤ m
  slack : 2*d + 6*J < 3*m
  quarter : J ≤ m/4
  cofactor : r+J ≤ W
  y_le : y ≤ m/2 - J
  y_hi : y ≤ m-J
  bad_modulus : r + k*(H+D) ≤ m/2
  packing : 2*k*d < (4*k+1)*(m-J+1)
  d_le : d ≤ 2*m
  threshold : vdcExpThreshold (4*k) a ≤ e
  gap : 16*(3*(4*k)+3) ≤ J
  J_err : (qK K : ℝ)^(-(J : ℤ)) ≤ (m : ℝ)^(-(e : ℤ))
  R_err : (qK K : ℝ)^(-((m-2*(r+k*(H+D)) : ℕ) : ℤ)) ≤ (m : ℝ)^(-(e : ℤ))
  box_err : (qK K : ℝ)^(-((m/16 : ℕ) : ℤ)) ≤ (m : ℝ)^(-(e : ℤ))

set_option maxHeartbeats 4000000 in
theorem tail_union_le {k n : ℕ} (U V : Fin k → K[X] → Prop) (s t : ℝ)
    (hu : ∀ i, probMonicDegK K n (U i) ≤ s) (hv : ∀ i, probMonicDegK K n (V i) ≤ t) :
    probMonicDegK K n (fun F => ∃ i, U i F ∨ V i F) ≤ k*(s+t) := by
  classical
  let I (P : Prop) : ℝ := if P then 1 else 0
  have hI (P : Prop) : 0 ≤ I P := by simp only [I]; split_ifs <;> norm_num
  have hpt (F : K[X]) : I (∃ i, U i F ∨ V i F) ≤ ∑ i, (I (U i F) + I (V i F)) := by
    by_cases he : ∃ i, U i F ∨ V i F
    · obtain ⟨i,hi⟩ := he
      have h1 : I (∃ j, U j F ∨ V j F) ≤ I (U i F) + I (V i F) := by
        simp only [I]; split_ifs <;> simp_all
      exact h1.trans (Finset.single_le_sum (f := fun j => I (U j F) + I (V j F))
        (fun j _ => add_nonneg (hI _) (hI _)) (Finset.mem_univ i))
    · rw [show I (∃ i, U i F ∨ V i F) = 0 from ite_eq_right he]
      exact Finset.sum_nonneg (fun _ _ => add_nonneg (hI _) (hI _))
  have hprob : probMonicDegK K n (fun F => ∃ i, U i F ∨ V i F) ≤
      ∑ i, (probMonicDegK K n (U i) + probMonicDegK K n (V i)) := by
    simp_rw [probMonicDegK_eq_avg_degLT, ← add_div, ← Finset.sum_add_distrib]
    rw [← Finset.sum_div]
    rw [Finset.sum_comm (s := (univ : Finset (Fin k)))]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun x _ => hpt _)) (by positivity)
  refine hprob.trans ((Finset.sum_le_sum (fun i _ => add_le_add (hu i) (hv i))).trans_eq ?_)
  simp [nsmul_eq_mul, mul_add]

set_option maxHeartbeats 4000000 in
theorem weighted_corr_single_axis_le {k n r d m H J D W y a e Hmax : ℕ}
    (b : FibreBudget K k n r d m H J D W y a e)
    (π : K[X]) (hπm : π.Monic) (hπi : Irreducible π) (hπd : π.natDegree = r)
    (h : Fin k → K[X]) (hinj : Function.Injective h) (hh : ∀ i, (h i).natDegree ≤ Hmax)
    (hhlt : ∀ i, (h i).natDegree < n) (hH : Hmax < r) (hJ : r + Hmax ≤ J)
    (weight : (Fin k → K[X]) → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hw : ∀ F : MonicDegK K n, |weight (fun i => axisD π (F.1 + h i))| ≤ M)
    (hwit : ∀ F : MonicDegK K n, weight (fun i => axisD π (F.1 + h i)) ≠ 0 →
      ∀ i, ∃ P : K[X], P.Monic ∧ Irreducible P ∧ P ∣ axisD π (F.1 + h i) ∧
        W < P.natDegree ∧ P.natDegree < y) :
    |(∑ x : degreeLT K n,
      weight (fun i => axisD π ((monicOfDegLT (K := K) n x).1 + h i)) * corrIntegrandK h n x) /
      (Fintype.card (degreeLT K n) : ℝ)| ≤
      M * (vdcPowConst (4*k) 1 (2*k) / (m : ℝ)^a +
        k * (12*(qK K : ℝ)^(-(H : ℝ)/2) +
          (qK K : ℝ)^(-(D : ℝ)/(J : ℝ))*Real.exp ((J : ℝ)*(qK K : ℝ)))) := by
  classical
  have hdeg : π.natDegree + 2*m ≤ n+1 := by have := b.odd; have := b.split; omega
  let S := axisSubgroupK π hdeg
  let f := corrIntegrandK h n
  let w := fun x : degreeLT K n => weight (fun i => axisD π ((monicOfDegLT (K := K) n x).1 + h i))
  let U := fun (i : Fin k) (F : K[X]) => H < (sqfullPartK (axisD π (F+h i))).natDegree
  let V := fun (i : Fin k) (F : K[X]) => D < (j0SmoothSqfK J (axisD π (F+h i))).natDegree
  let Bad := fun F => ∃ i, U i F ∨ V i F
  let err := vdcPowConst (4*k) 1 (2*k) / (m : ℝ)^a
  have herr : 0 ≤ err := by
    unfold err vdcPowConst vdcTailConst vdcWalshConst; positivity
  have hG : 0 < (Fintype.card (degreeLT K n) : ℝ) := by exact_mod_cast Fintype.card_pos
  have htail := tail_union_le (n := n) U V _ _
    (fun i => prob_axisD_sqfull_tail hπm hπi hπd b.odd b.split (hhlt i))
    (fun i => prob_axisD_smooth_tail b.J_pos hπm hπi hπd b.odd b.split (hhlt i))
  have hpt (x : degreeLT K n) : |w x * fibreMean S f x| ≤
      M * (err + (if Bad (monicOfDegLT (K := K) n x).1 then (1 : ℝ) else 0)) := by
    let F := monicOfDegLT (K := K) n x
    rw [abs_mul]
    by_cases hbad : Bad F.1
    · rw [ite_eq_left hbad]
      exact (mul_le_mul (hw F) (abs_fibreMean_le_one S f (abs_corrIntegrandK_le_one h n) x)
        (abs_nonneg _) hM).trans (mul_le_mul_of_nonneg_left (by linarith) hM)
    rw [ite_eq_right hbad, add_zero]
    by_cases hw0 : w x = 0
    · rw [hw0, abs_zero, zero_mul]; exact mul_nonneg hM herr
    have hgood : ¬ isAxisBadK π h H J D W y F.1 := by
      rintro ⟨i, hs | hs | hr⟩
      · exact hbad ⟨i, Or.inl hs⟩
      · exact hbad ⟨i, Or.inr hs⟩
      · obtain ⟨P, hPm, hPi, hpD, hlo, hhi⟩ := hwit F hw0 i
        obtain ⟨hm, hd⟩ := monic_add_shift_of_lt F.2.1 F.2.2 (hhlt i)
        have hpd : (π * (F.1 + h i)).natDegree = 2*d + 1 := by
          rw [Polynomial.natDegree_mul hπm.ne_zero hm.ne_zero, hπd, hd]
          have := b.odd
          omega
        exact not_rough_of_marker (axisD_monic_and_deg_of_odd_prod hπm hm hpd).1.ne_zero
          hPm hPi hpD hlo hhi hr
    have hloc := good_fibre_avg_le_genLam (j := 0) b.k_pos b.odd b.split b.m_large b.J_pos b.r_le
      b.remainder b.slack b.quarter b.cofactor b.y_le b.y_hi
      (by simpa using b.bad_modulus) (by simpa using b.packing) b.d_le
      (by simpa using b.threshold) (by simpa using b.gap) b.J_err
      (by simpa using b.R_err) b.box_err π hπm hπi hπd h hhlt [] rfl x
      (fun _ _ => by simpa [bitShiftSum, F] using hgood)
      (no_cross_empty hπm hπi h hinj hh (hπd ▸ hH) (hπd ▸ hJ) x)
    exact mul_le_mul (hw F) (by simpa [S,f,fibreMean,err,deltaListR] using hloc)
      (abs_nonneg _) hM
  change |(∑ x, w x * f x) / _| ≤ _
  rw [← sum_weighted_fibreMean S f w (conductor_weight_invariant π hdeg h weight),
    abs_div, abs_of_pos hG]
  have hraw := ((Finset.abs_sum_le_sum_abs _ (univ : Finset (degreeLT K n))).trans
    (Finset.sum_le_sum (fun x _ => hpt x)))
  refine (div_le_div_of_nonneg_right hraw hG.le).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [show M * ((Fintype.card (degreeLT K n) : ℝ) * err +
      (∑ x : degreeLT K n, if Bad (monicOfDegLT (K := K) n x).1 then (1 : ℝ) else 0)) /
      (Fintype.card (degreeLT K n) : ℝ) = M*(err + probMonicDegK K n Bad) by
        rw [probMonicDegK_eq_avg_degLT]
        rw [mul_div_assoc, add_div, mul_div_cancel_left₀ _ hG.ne']
        congr!]
  exact mul_le_mul_of_nonneg_left (add_le_add (le_refl err) htail) hM

set_option maxHeartbeats 4000000 in
theorem weighted_corr_witnessCount_le {k n r d m H J D W y a e Hmax : ℕ}
    (b : FibreBudget K k n r d m H J D W y a e)
    (π : K[X]) (hπm : π.Monic) (hπi : Irreducible π) (hπd : π.natDegree = r)
    (h : Fin k → K[X]) (hinj : Function.Injective h) (hh : ∀ i, (h i).natDegree ≤ Hmax)
    (hhlt : ∀ i, (h i).natDegree < n) (hH : Hmax < r) (hJ : r + Hmax ≤ J)
    (tuples : Finset (Fin k → K[X])) (M : ℝ) (hM : 0 ≤ M)
    (hmark : ∀ P ∈ tuples, ∀ i, (P i).Monic ∧ Irreducible (P i) ∧
      W < (P i).natDegree ∧ (P i).natDegree < y)
    (hw : ∀ F : MonicDegK K n, |Part39b.witnessCount tuples π h F.1| ≤ M) :
    |Part39a.wAvg (fun x : degreeLT K n =>
      Part39b.witnessCount tuples π h ((monicOfDegLT (K := K) n x).1) * corrIntegrandK h n x)| ≤
      M * (vdcPowConst (4*k) 1 (2*k) / (m : ℝ)^a +
        k * (12*(qK K : ℝ)^(-(H : ℝ)/2) +
          (qK K : ℝ)^(-(D : ℝ)/(J : ℝ))*Real.exp ((J : ℝ)*(qK K : ℝ)))) := by
  classical
  let weight := fun Z : Fin k → K[X] => ∑ P ∈ tuples, if ∀ i, P i ∣ Z i then (1 : ℝ) else 0
  apply weighted_corr_single_axis_le b π hπm hπi hπd h hinj hh hhlt hH hJ weight M hM hw
  intro F hn i
  by_contra hnone
  apply hn
  apply Finset.sum_eq_zero
  intro P hP
  apply ite_eq_right
  intro hall
  have hm := hmark P hP i
  exact hnone ⟨P i, hm.1, hm.2.1, hall i, hm.2.2⟩

end SuperPolyChar2.Part39c

end Part39cWitnessFibre

-- Adapted for this bundle from SuperPolyChar2.Part41dMarkedBins. See entry for licenses and changes.
section Part41dMarkedBins
namespace SuperPolyChar2.Part41d

open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open scoped Classical

variable {K : Type*} [Field K]

set_option maxHeartbeats 4000000 in
theorem row_bin_budget {D P : K[X]} (hD : D ≠ 0) (hp : P ∈ irredSuppK D) :
    (∑ Q ∈ (irredSuppK D).erase P, Q.natDegree) + P.natDegree ≤ D.natDegree := by
  classical
  rw [Finset.sum_erase_add _ _ hp]
  have hdvd : (∏ Q ∈ irredSuppK D, Q) ∣ D := by
    refine Finset.prod_dvd_of_coprime ?_ (fun Q hQ => ((mem_irredSuppK_iff hD).mp hQ).2.2)
    intro a ha b hb hab
    exact (irreducible_of_mem_irredSuppK ha).coprime_iff_not_dvd.mpr (fun hd =>
      hab (monic_prime_dvd_prime_eq (monic_of_mem_irredSuppK ha) (monic_of_mem_irredSuppK hb)
        (prime_of_mem_irredSuppK ha) (prime_of_mem_irredSuppK hb) hd))
  have h := Polynomial.natDegree_le_of_dvd hdvd hD
  rwa [Polynomial.natDegree_prod_of_monic _ _ (fun Q hQ => monic_of_mem_irredSuppK hQ)] at h

set_option maxHeartbeats 4000000 in
theorem marked_bin_cover {k T d : ℕ} (i₀ : Fin k) (D P : Fin k → K[X])
    (hD : ∀ i, D i ≠ 0) (hdeg : ∀ i, (D i).natDegree ≤ d)
    (hp : ∀ i, P i ∈ irredSuppK (D i)) (ht : ∀ i, (P i).natDegree = T)
    (htot : k*T ≤ d) (hdist : Function.Injective P)
    (hunique : ∀ i, i ≠ i₀ → P i₀ ∉ irredSuppK (D i)) :
    ∃ bins : Fin (k+1) → Finset K[X],
      (∀ j, P i₀ ∉ bins j) ∧
      (∀ j, ∑ Q ∈ bins j, Q.natDegree ≤ d-T) ∧
      (∀ i Q, Q ∈ irredSuppK (D i) → Q ≠ P i₀ → ∃ j, Q ∈ bins j) := by
  classical
  let row (i : Fin k) := (irredSuppK (D i)).erase (P i)
  let others := (Finset.univ.erase i₀).image P
  let bins : Fin (k+1) → Finset K[X] := fun j => Fin.lastCases (motive := fun _ => Finset K[X]) others row j
  refine ⟨bins, ?_, ?_, ?_⟩
  · intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp [bins, others, Finset.mem_image, hdist.eq_iff]
    · by_cases he : i = i₀
      · subst i
        simp [bins,row]
      · simpa [bins,row] using (show P i₀ ∉ row i from fun hm => hunique i he (Finset.mem_of_mem_erase hm))
  · intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [bins, Fin.lastCases_last]
      calc
        _ = ∑ i ∈ Finset.univ.erase i₀, (P i).natDegree := Finset.sum_image (fun _ _ _ _ h => hdist h)
        _ = (k-1)*T := by simp [ht, Finset.card_erase_of_mem]
        _ ≤ d-T := by
          have hk : 0 < k := Nat.pos_of_ne_zero (fun hz => by have := i₀.isLt; omega)
          have he : (k-1)*T + T = k*T := by
            conv_rhs => rw [show k = (k-1)+1 by omega, Nat.add_mul, one_mul]
          omega
    · simp only [bins, Fin.lastCases_castSucc]
      have h := row_bin_budget (hD i) (hp i)
      rw [ht] at h
      dsimp [row]
      have := hdeg i
      omega
  · intro i Q hQ hn
    by_cases he : Q = P i
    · subst Q
      exact ⟨Fin.last k, by simpa [bins,others] using
        (Finset.mem_image.mpr ⟨i, Finset.mem_erase.mpr ⟨fun h => hn (congrArg P h), Finset.mem_univ i⟩, rfl⟩ :
          P i ∈ others)⟩
    · exact ⟨i.castSucc, by simpa [bins,row] using ⟨he,hQ⟩⟩

set_option maxHeartbeats 4000000 in
theorem disjoint_refinement {t : ℕ} (bins : Fin t → Finset K[X]) :
    ∃ owned : Fin t → Finset K[X], (∀ i, owned i ⊆ bins i) ∧
      Pairwise (fun i j => Disjoint (owned i) (owned j)) ∧
      (∀ p, (∃ i, p ∈ bins i) ↔ ∃ i, p ∈ owned i) := by
  classical
  let owned := fun i => (bins i).filter (fun p => ∀ j, j < i → p ∉ bins j)
  refine ⟨owned, fun i => Finset.filter_subset _ _, ?_, ?_⟩
  · intro i j hij
    rw [Finset.disjoint_left]
    intro p hi hj
    obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hi
    obtain ⟨h₃,h₄⟩ := Finset.mem_filter.mp hj
    rcases lt_or_gt_of_ne hij with h | h
    · exact h₄ i h h₁
    · exact h₂ j h h₃
  · intro p
    constructor
    · rintro ⟨i, hi⟩
      let owners := Finset.univ.filter (fun j => p ∈ bins j)
      have hex : owners.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
      let j := owners.min' hex
      have hj : j ∈ owners := Finset.min'_mem _ _
      refine ⟨j, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).2, ?_⟩⟩
      intro a ha hap
      exact (not_le_of_gt ha) (Finset.min'_le _ a (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hap⟩))
    · rintro ⟨i,hi⟩
      exact ⟨i,(Finset.mem_filter.mp hi).1⟩

structure LinearMargins (k bins : ℕ) (T r H δ : ℝ) : Prop where
  target_pos : 0 < T
  axis_pos : 0 < r
  squarefull_pos : 0 < H
  saving_pos : 0 < δ
  crt : 2*k*T < 1/2
  axis_shorter : r < T
  simple_marker : H < T
  surjective_box : 2*T < (1-r)/2-2*k*H
  witness_tail : δ < r/2
  squarefull_tail : δ < H/2
  dependent_steps : δ*8^bins < T-r-2*k*H
  cubic : δ*8^bins < T/2

set_option maxHeartbeats 4000000 in
theorem explicit_margins_one :
    LinearMargins 1 1 (205/1000) (37/1000) (27/1000) (1/80) := by
  constructor <;> norm_num

set_option maxHeartbeats 4000000 in
theorem explicit_margins_two :
    LinearMargins 2 3 (1/9) (1/45) (1/162) (977/10000000) := by
  constructor <;> norm_num

set_option maxHeartbeats 4000000 in
theorem explicit_margins_three :
    LinearMargins 3 4 (1/13) (1/65) (1/351) (872/100000000) := by
  constructor <;> norm_num

set_option maxHeartbeats 4000000 in
theorem explicit_margins_four :
    LinearMargins 4 5 (1/17) (1/85) (1/612) (848/1000000000) := by
  constructor <;> norm_num

end SuperPolyChar2.Part41d

end Part41dMarkedBins

-- Adapted for this bundle from SuperPolyChar2.Part46fSignedReduction. See entry for licenses and changes.
section Part46fSignedReduction
namespace SuperPolyChar2.Part46f

open Finset Polynomial SuperPolyChar2.Part46a SuperPolyChar2.Part46d
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open scoped Classical

variable {K : Type*} [Field K] [Fintype K]
noncomputable local instance localFinite33x0 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


set_option maxHeartbeats 4000000 in
noncomputable def monics (K : Type*) [Field K] [Fintype K] (n : ℕ) : Finset K[X] :=
  (univ : Finset (MonicDegK K n)).image Subtype.val

set_option maxHeartbeats 4000000 in
private theorem mem_monics {n : ℕ} {F : K[X]} : F ∈ monics K n ↔ F.Monic ∧ F.natDegree = n := by
  classical
  simp [monics, MonicDegK]

set_option maxHeartbeats 4000000 in
noncomputable def fullTriprimes (K : Type*) [Field K] [Fintype K] (n z y : ℕ) : Finset K[X] :=
  (monics K n).filter (FullTriple z y)

set_option maxHeartbeats 4000000 in
noncomputable def sieveSum (f : K[X] → ℤ) (h : K[X]) (n z y : ℕ) : ℤ :=
  ∑ F ∈ monics K n, weight z y F * f (F+h)

set_option maxHeartbeats 4000000 in
private theorem filter_strip (n y : ℕ) :
    (monics K n).filter (Strip y) = stripPolynomials K n y := by
  ext F
  simp only [mem_filter, mem_monics, mem_stripPolynomials, and_assoc]

set_option maxHeartbeats 4000000 in
theorem signed_prime_reduction (f : K[X] → ℤ) (h : K[X]) {n z y : ℕ}
    (hz : z ≤ y) (hy : y < n) (hn : n < 3*(y+1)) :
    (∑ P ∈ monicIrredFinsetK K n, f (P+h)) =
      sieveSum f h n z y + 2 * ∑ F ∈ fullTriprimes K n z y, f (F+h) -
      (∑ F ∈ stripPolynomials K n y, f (F+h)) +
      ∑ F ∈ monics K n, (remainder z y F : ℤ) * f (F+h) := by
  classical
  have he : (monics K n).filter Irreducible = monicIrredFinsetK K n := rfl
  rw [← he, ← filter_strip, fullTriprimes, sieveSum, sum_filter, sum_filter, sum_filter,
    mul_sum, ← sum_add_distrib, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro F hF
  have hdeg := (mem_monics.mp hF).2
  rw [buchstab_pointwise hz (hdeg ▸ hy) (hdeg ▸ hn)]
  split_ifs <;> ring

set_option maxHeartbeats 4000000 in
theorem signed_reduction_error (f : K[X] → ℤ) (hf : ∀ F, |f F| ≤ 1) (h : K[X])
    {n z y : ℕ} (hz : z ≤ y) (hy : y < n) (hn : n < 3*(y+1)) :
    |(∑ P ∈ monicIrredFinsetK K n, f (P+h)) -
      (sieveSum f h n z y + 2 * ∑ F ∈ fullTriprimes K n z y, f (F+h))| ≤
      ((stripPolynomials K n y).card : ℤ) + ∑ F ∈ monics K n, (remainder z y F : ℤ) := by
  rw [signed_prime_reduction f h hz hy hn]
  let S := ∑ F ∈ stripPolynomials K n y, f (F+h)
  let R := ∑ F ∈ monics K n, (remainder z y F : ℤ) * f (F+h)
  have hstrip : |S| ≤ ((stripPolynomials K n y).card : ℤ) :=
    (abs_sum_le_sum_abs ..).trans ((sum_le_sum (fun F _ => hf (F+h))).trans_eq (by simp))
  have hrem : |R| ≤ ∑ F ∈ monics K n, (remainder z y F : ℤ) := by
    apply (abs_sum_le_sum_abs ..).trans (sum_le_sum ?_)
    intro F _
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    simpa using mul_le_mul_of_nonneg_left (hf (F+h)) (Nat.cast_nonneg (remainder z y F))
  change |(_ - S + R) - _| ≤ _
  have hab : |R-S| ≤ |R| + |S| := abs_sub _ _
  have heq : ∀ x : ℤ, x - S + R - x = R-S := by intro x; ring
  rw [heq]
  linarith

set_option maxHeartbeats 4000000 in
theorem mobius_liouville_reduction [CharP K 2] (h : K[X]) {n z y : ℕ}
    (hz : z ≤ y) (hy : y < n) (hn : n < 3*(y+1)) :
    ∀ f ∈ ([muK, SuperPolyChar2.Part34.lamK] : List (K[X] → ℤ)),
      |(∑ P ∈ monicIrredFinsetK K n, f (P+h)) -
        (sieveSum f h n z y + 2 * ∑ F ∈ fullTriprimes K n z y, f (F+h))| ≤
        ((stripPolynomials K n y).card : ℤ) + ∑ F ∈ monics K n, (remainder z y F : ℤ) := by
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl
  · exact signed_reduction_error _ abs_muK_le_one h hz hy hn
  · exact signed_reduction_error _ SuperPolyChar2.Part34.abs_lamK_le_one h hz hy hn

end SuperPolyChar2.Part46f

end Part46fSignedReduction

-- Adapted for this bundle from SuperPolyChar2.Part46h1MarkedSwap. See entry for licenses and changes.
section Part46h1MarkedSwap
namespace SuperPolyChar2.Part46h1
open Polynomial Finset UniqueFactorizationMonoid
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A Part46a Part46f
open scoped Classical
variable {K : Type*} [Field K] [Fintype K]
variable {V : Type*} [AddCommMonoid V]

set_option maxHeartbeats 4000000 in
theorem mem_monic_layer {n : ℕ} {F : K[X]} :
    F ∈ monics K n ↔ F.Monic ∧ F.natDegree=n := by classical simp [monics, MonicDegK]

set_option maxHeartbeats 4000000 in
private theorem marked_layer {P : K[X]} (hp : P.Monic) {k n : ℕ} (dk : P.natDegree=k)
    (hkn : k≤ n) (φ : K[X] → V) :
    (∑ F ∈ monics K n, if P∣F then φ (F/P) else 0) =
      ∑ a ∈ monics K (n-k), φ a := by
  classical
  rw [← sum_filter]
  symm
  refine sum_bij (fun a _ => P*a) ?_ ?_ ?_ ?_
  · intro a ha
    obtain ⟨hm,hd⟩ := mem_monic_layer.mp ha
    exact mem_filter.mpr ⟨mem_monic_layer.mpr ⟨hp.mul hm,by rw [hp.natDegree_mul hm,dk,hd];omega⟩,
      dvd_mul_right ..⟩
  · intro _ _ _ _ he
    exact mul_left_cancel₀ hp.ne_zero he
  · intro F hF
    obtain ⟨hF',a,he⟩ := mem_filter.mp hF
    obtain ⟨hm,hd⟩ := mem_monic_layer.mp hF'
    rw [he,Monic,leadingCoeff_mul,hp,one_mul] at hm
    have ham : a.Monic := hm
    rw [he,hp.natDegree_mul ham,dk] at hd
    exact ⟨a,mem_monic_layer.mpr ⟨ham,by omega⟩,he.symm⟩
  · intro a _
    rw [mul_div_cancel_left₀ a hp.ne_zero]

set_option maxHeartbeats 4000000 in
theorem marked_swap (φ : K[X] → K[X] → V) {lo hi n : ℕ} (hhi : hi≤ n) :
    (∑ F ∈ monics K n, ∑ P ∈ band lo hi F, φ P (F/P)) =
      ∑ k ∈ Icc lo hi, ∑ P ∈ monicIrredFinsetK K k, ∑ a ∈ monics K (n-k), φ P a := by
  classical
  have split (F : K[X]) (hF : F ∈ monics K n) :
      (∑ P ∈ band lo hi F, φ P (F/P)) =
        ∑ k ∈ Icc lo hi, ∑ P ∈ monicIrredFinsetK K k,
          if P∣F then φ P (F/P) else 0 := by
    have nz := (mem_monic_layer.mp hF).1.ne_zero
    rw [← sum_fiberwise_of_maps_to (s:=band lo hi F) (t:=Icc lo hi)
      (g:=Polynomial.natDegree) (fun P hP => mem_Icc.mpr (mem_filter.mp hP).2) (fun P => φ P (F/P))]
    apply sum_congr rfl
    intro k hk
    rw [← sum_filter]
    apply sum_congr _ fun _ _ => rfl
    ext P
    simp only [mem_filter,band, Multiset.mem_toFinset,Polynomial.mem_normalizedFactors_iff nz,
      mem_monicIrredFinsetK_iff]
    obtain ⟨hlo,hhi'⟩ := mem_Icc.mp hk
    aesop
  rw [sum_congr rfl split, sum_comm]
  apply sum_congr rfl
  intro k hk
  rw [sum_comm]
  apply sum_congr rfl
  intro P hP
  obtain ⟨hm,_,dk⟩ := mem_monicIrredFinsetK_iff.mp hP
  exact marked_layer hm dk ((mem_Icc.mp hk).2.trans hhi) _

end SuperPolyChar2.Part46h1

end Part46h1MarkedSwap

-- Adapted for this bundle from SuperPolyChar2.Part47eArithmeticInputs. See entry for licenses and changes.
section Part47eArithmeticInputs
namespace SuperPolyChar2.Part47e

open Polynomial Finset Filter GoldbachF2tExp2CorrAux.Part27a1
open Part36b1b Part46f Part47a
open scoped Classical Topology

variable {K : Type*} [Field K] [Fintype K]
noncomputable local instance localFinite33x1 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i
noncomputable local instance localFinite33x2 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i


set_option maxHeartbeats 4000000 in
noncomputable def typeIRowCap (K : Type*) [Fintype K] (C : ℝ) (n : ℕ) : ℝ :=
  (qK K : ℝ) ^ ((n:ℝ)/2 + C*n*Real.log (Real.log n)/Real.log n)

set_option maxHeartbeats 4000000 in
def SingleProgressionTypeI (K : Type*) [Field K] [Fintype K] : Prop :=
  ∀ h : K[X], h ≠ 0 → ∃ C : ℝ, 0< C ∧ ∀ᶠ n : ℕ in atTop,
    ∀ m : K[X], m.Monic → 2*m.natDegree ≤ n →
    ∀ f : K[X] → ℤ, (f = muK ∨ f = lambdaK) →
      |(progressionSum n m h f : ℝ)| ≤ typeIRowCap K C n

set_option maxHeartbeats 4000000 in
noncomputable def residueUnitCount (m : K[X]) : ℕ :=
  ((univ : Finset (degreeLT K m.natDegree)).filter (fun a => IsCoprime a.val m)).card

set_option maxHeartbeats 4000000 in
def PrimePolynomialAP (K : Type*) [Field K] [Fintype K] : Prop :=
  ∃ C : ℝ, 0< C ∧ ∀ n : ℕ, 0< n → ∀ m a : K[X], m.Monic → m.natDegree ≤ n →
    IsCoprime a m →
      |(((monicIrredFinsetK K n).filter (fun p => m ∣ p-a)).card : ℝ) -
        (Iq K n : ℝ) / residueUnitCount m| ≤
          C*(m.natDegree+1)*(qK K : ℝ)^((n:ℝ)/2)/n

structure Weil1948TypeIAndAP (K : Type*) [Field K] [Fintype K] : Prop where
  typeI : SingleProgressionTypeI K
  primeAP : PrimePolynomialAP K

set_option maxHeartbeats 4000000 in
private noncomputable def shiftLayer {n : ℕ} (h : K[X]) (hh : h.natDegree < n) :
    MonicDegK K n ≃ MonicDegK K n where
  toFun F := ⟨F.1+h, by
    have lt : h.degree < F.1.degree := degree_lt_degree (by rw [F.2.2]; exact hh)
    exact ⟨F.2.1.add_of_left lt,(natDegree_add_eq_left_of_degree_lt lt).trans F.2.2⟩⟩
  invFun F := ⟨F.1+ -h, by
    have lt : (-h).degree < F.1.degree := by
      rw [degree_neg]; exact degree_lt_degree (by rw [F.2.2]; exact hh)
    exact ⟨F.2.1.add_of_left lt,(natDegree_add_eq_left_of_degree_lt lt).trans F.2.2⟩⟩
  left_inv F := Subtype.ext (by change F.1+h+ -h=F.1; ring)
  right_inv F := Subtype.ext (by change F.1+ -h+h=F.1; ring)

set_option maxHeartbeats 4000000 in
theorem shifted_divisor_row (f : K[X] → ℤ) (m h : K[X]) {n : ℕ} (hh : h.natDegree < n) :
    (∑ F ∈ monics K n, if m ∣ F then f (F+h) else 0) = progressionSum n m h f := by
  classical
  let v (F : MonicDegK K n) := if m ∣ F.1-h then f F.1 else 0
  have e := (shiftLayer h hh).sum_comp v
  calc
    _ = ∑ F : MonicDegK K n, v ((shiftLayer h hh) F) := by
      rw [monics,Finset.sum_image (fun _ _ _ _ he => Subtype.ext he)]
      simp [v,shiftLayer]
    _ = ∑ F : MonicDegK K n, v F := e
    _ = _ := by
      unfold v progressionSum
      rw [←Finset.sum_filter]
      exact Finset.sum_subtype _ (p := fun F : MonicDegK K n => m ∣ F.1-h)
        (fun _ => by simp) (fun F : MonicDegK K n => f F.1)

set_option maxHeartbeats 4000000 in
theorem small_moduli_count (D : ℕ) : ((monicDegLeFinsetK K D).card : ℝ) ≤ 2*(qK K:ℝ)^D := by
  have h : (monicDegLeFinsetK K D).card ≤ ∑ k ∈ range (D+1), qK K^k := by
    unfold monicDegLeFinsetK
    apply Finset.card_biUnion_le.trans
    apply Finset.sum_le_sum
    intro k _
    rw [Finset.card_image_of_injective _ Subtype.val_injective,card_univ,card_monicDegK]
  have hq : 2 ≤ (qK K:ℝ) := by exact_mod_cast (Fintype.one_lt_card : 2 ≤ Fintype.card K)
  calc _ ≤ ∑ k ∈ range (D+1), (qK K:ℝ)^k := by exact_mod_cast h
       _ = ((qK K:ℝ)^(D+1)-1)/((qK K:ℝ)-1) := geom_sum_eq (by linarith) _
       _ ≤ _ := by
         apply (div_le_iff₀ (by linarith)).mpr
         rw [pow_succ]
         nlinarith [mul_nonneg (sub_nonneg.mpr hq) (pow_nonneg (by linarith : 0≤(qK K:ℝ)) D)]

omit [Fintype K] in

set_option maxHeartbeats 4000000 in
theorem marked_dvd_iff {P d F : K[X]} (hp : P.Monic) :
    P*d ∣ F ↔ P ∣ F ∧ d ∣ F /ₘ P := by
  constructor
  · rintro ⟨u,rfl⟩
    rw [mul_assoc,Polynomial.mul_divByMonic_cancel_left _ hp]
    exact ⟨dvd_mul_right _ _,dvd_mul_right _ _⟩
  · rintro ⟨⟨u,rfl⟩,hu⟩
    rw [Polynomial.mul_divByMonic_cancel_left _ hp] at hu
    exact mul_dvd_mul_left P hu

variable {ι : Type*}

set_option maxHeartbeats 4000000 in
noncomputable def divisorWeight (S : Finset ι) (m : ι → K[X]) (w : ι → ℝ) (F : K[X]) : ℝ :=
  ∑ i ∈ S, if m i ∣ F then w i else 0

set_option maxHeartbeats 4000000 in
theorem sum_divisor_weight (f : K[X] → ℤ) (h : K[X]) {n : ℕ} (hh : h.natDegree < n)
    (S : Finset ι) (m : ι → K[X]) (w : ι → ℝ) :
    (∑ F ∈ monics K n, divisorWeight S m w F * f (F+h)) =
      ∑ i ∈ S, w i * (progressionSum n (m i) h f : ℝ) := by
  classical
  simp_rw [divisorWeight,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [←shifted_divisor_row f (m i) h hh,Int.cast_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro F _
  by_cases hd : m i ∣ F <;> simp [hd]

set_option maxHeartbeats 4000000 in
theorem sum_marked_divisor_weight (f : K[X] → ℤ) (h : K[X]) {n : ℕ} (hh : h.natDegree < n)
    (T : Finset K[X]) (hm : ∀ P ∈ T, P.Monic)
    (S : Finset ι) (m : ι → K[X]) (w : K[X] → ι → ℝ) :
    (∑ F ∈ monics K n, (∑ P ∈ T, if P ∣ F then divisorWeight S m (w P) (F /ₘ P) else 0) *
      f (F+h)) = ∑ P ∈ T, ∑ i ∈ S, w P i * (progressionSum n (P*m i) h f : ℝ) := by
  classical
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro P hP
  rw [←sum_divisor_weight f h hh S (fun i => P*m i) (w P)]
  apply Finset.sum_congr rfl
  intro F _
  congr 1
  unfold divisorWeight
  by_cases hd : P ∣ F
  · simp only [marked_dvd_iff (hm P hP),hd,true_and,ite_true]
  · simp only [marked_dvd_iff (hm P hP),hd,false_and,ite_false,Finset.sum_const_zero]

set_option maxHeartbeats 4000000 in
theorem count_monic_indices {D : ℕ} (S : Finset ι) (m : ι → K[X])
    (hinj : Set.InjOn m S) (hm : ∀ i ∈ S, (m i).Monic ∧ (m i).natDegree ≤ D) :
    (S.card : ℝ) ≤ 2*(qK K:ℝ)^D := by
  classical
  have hsub : S.image m ⊆ monicDegLeFinsetK K D := by
    intro d hd
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hd
    exact mem_monicDegLeFinsetK.mpr (hm i hi)
  have h := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj] at h
  exact (by exact_mod_cast h : (S.card : ℝ) ≤ _).trans (small_moduli_count D)

set_option maxHeartbeats 4000000 in
theorem typeI_rows_absolute (f : K[X] → ℤ) (h : K[X]) {n D : ℕ}
    (S : Finset ι) (m : ι → K[X]) (hinj : Set.InjOn m S)
    (hm : ∀ i ∈ S, (m i).Monic ∧ (m i).natDegree ≤ D) {L : ℝ} (hL : 0 ≤ L)
    (hrow : ∀ M : K[X], M.Monic → M.natDegree ≤ D → |(progressionSum n M h f : ℝ)| ≤ L) :
    (∑ i ∈ S, |(progressionSum n (m i) h f : ℝ)|) ≤ 2*(qK K:ℝ)^D*L := by
  calc _ ≤ ∑ _i ∈ S, L := sum_le_sum (fun i hi => hrow _ (hm i hi).1 (hm i hi).2)
       _ = S.card*L := by simp [nsmul_eq_mul]
       _ ≤ _ := mul_le_mul_of_nonneg_right (count_monic_indices S m hinj hm) hL

set_option maxHeartbeats 4000000 in
theorem typeI_marked_rows_absolute (f : K[X] → ℤ) (h : K[X]) {n D y : ℕ}
    (T : Finset K[X]) (hT : ∀ P ∈ T, P.Monic ∧ P.natDegree ≤ y)
    (S : Finset ι) (m : ι → K[X]) (hinj : Set.InjOn m S)
    (hm : ∀ i ∈ S, (m i).Monic ∧ (m i).natDegree ≤ D) {L : ℝ} (hL : 0 ≤ L)
    (hrow : ∀ M : K[X], M.Monic → M.natDegree ≤ D+y → |(progressionSum n M h f : ℝ)| ≤ L) :
    (∑ P ∈ T, ∑ i ∈ S, |(progressionSum n (P*m i) h f : ℝ)|) ≤ 4*(qK K:ℝ)^(D+y)*L := by
  have each (P : K[X]) (hP : P ∈ T) :
      (∑ i ∈ S, |(progressionSum n (P*m i) h f : ℝ)|) ≤ 2*(qK K:ℝ)^D*L := by
    calc _ ≤ ∑ _i ∈ S, L := by
           apply sum_le_sum
           intro i hi
           apply hrow _ ((hT _ hP).1.mul (hm _ hi).1)
           rw [(hT _ hP).1.natDegree_mul (hm _ hi).1]
           have := (hT _ hP).2; have := (hm _ hi).2; omega
         _ = S.card*L := by simp [nsmul_eq_mul]
         _ ≤ _ := mul_le_mul_of_nonneg_right (count_monic_indices S m hinj hm) hL
  calc _ ≤ ∑ _P ∈ T, 2*(qK K:ℝ)^D*L := sum_le_sum each
       _ = T.card*(2*(qK K:ℝ)^D*L) := by simp [nsmul_eq_mul]
       _ ≤ (2*(qK K:ℝ)^y)*(2*(qK K:ℝ)^D*L) :=
         mul_le_mul_of_nonneg_right (count_monic_indices T id (Set.injOn_id _) hT) (by positivity)
       _ = _ := by rw [pow_add]; ring

end SuperPolyChar2.Part47e

end Part47eArithmeticInputs

-- Adapted for this bundle from SuperPolyChar2.Part46l5ResidueCounts. See entry for licenses and changes.
section Part46l5ResidueCounts
namespace SuperPolyChar2.Part46l5

open Finset Polynomial GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open Part32a Part33a Part47e
open scoped Classical
variable {K : Type*} [Field K]

set_option maxHeartbeats 4000000 in
theorem unit_mk_iff (M a : K[X]) : IsUnit (AdjoinRoot.mk M a) ↔ IsCoprime a M := by
  rw [isUnit_iff_exists_inv]
  constructor
  · rintro ⟨u,hu⟩
    obtain ⟨b,rfl⟩ := AdjoinRoot.mk_surjective u
    have eq : AdjoinRoot.mk M (a*b) = AdjoinRoot.mk M 1 := by simpa using hu
    obtain ⟨z,hz⟩ := AdjoinRoot.mk_eq_mk.mp eq
    exact ⟨b,-z, by linear_combination hz⟩
  · rintro ⟨b,z,hz⟩
    refine ⟨AdjoinRoot.mk M b,?_⟩
    have eq := congrArg (AdjoinRoot.mk M) hz
    simpa [mul_comm] using eq

set_option maxHeartbeats 4000000 in
private theorem same_mk {M : K[X]} (a : K[X]) :
    AdjoinRoot.mk M (a %ₘ M) = AdjoinRoot.mk M a :=
  AdjoinRoot.mk_eq_mk.mpr (by simpa only [←neg_sub a (a %ₘM),dvd_neg] using dvd_sub_modByMonic_K a M)

set_option maxHeartbeats 4000000 in
private noncomputable def representatives {M : K[X]} (hm : M.Monic) :
    degreeLT K M.natDegree ≃ AdjoinRoot M := Equiv.ofBijective (fun a => AdjoinRoot.mk M a.1) (by
  constructor
  · intro a b he
    apply Subtype.ext
    simpa only [AdjoinRoot.modByMonicHom_mk,modByMonic_eq_self_of_mem_degreeLTK hm a.2,
      modByMonic_eq_self_of_mem_degreeLTK hm b.2] using congrArg (AdjoinRoot.modByMonicHom hm) he
  · intro z
    obtain ⟨a,rfl⟩ := AdjoinRoot.mk_surjective z
    exact ⟨⟨a %ₘM, modByMonic_mem_degreeLTK hm a⟩, same_mk a⟩)

set_option maxHeartbeats 4000000 in
private noncomputable def unitsSubtype (R : Type*) [Monoid R] : Rˣ ≃ {x : R // IsUnit x} where
  toFun u := ⟨u,u.isUnit⟩
  invFun x := x.2.unit
  left_inv u := Units.ext u.isUnit.unit_spec
  right_inv x := Subtype.ext x.2.unit_spec

variable [Fintype K]
noncomputable local instance localFinite33x3 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i


set_option maxHeartbeats 4000000 in
theorem residue_unit_count_eq_card_units {M : K[X]} (hm : M.Monic) :
    residueUnitCount M = Nat.card (AdjoinRoot M)ˣ := by
  classical
  let e := Equiv.subtypeEquiv (representatives hm)
    (fun a : degreeLT K M.natDegree => (unit_mk_iff M a.1).symm)
  rw [residueUnitCount,←Fintype.card_subtype,←Nat.card_eq_fintype_card]
  exact Nat.card_congr (e.trans (unitsSubtype (AdjoinRoot M)).symm)

set_option maxHeartbeats 4000000 in
theorem residue_unit_mul {A B : K[X]} (ha : A.Monic) (hb : B.Monic) (hab : IsCoprime A B) :
    residueUnitCount (A*B) = residueUnitCount A * residueUnitCount B := by
  classical
  let c := crtEquivDegreeLTK ha hb hab
  have congr (a m : K[X]) : IsCoprime a m ↔ IsCoprime (a %ₘm) m := by
    rw [←unit_mk_iff, ←unit_mk_iff, same_mk]
  have iff' (u : degreeLT K (A*B).natDegree) :
      IsCoprime u.1 (A*B) ↔ IsCoprime (c u).1.1 A ∧ IsCoprime (c u).2.1 B :=
    IsCoprime.mul_right_iff.trans (and_congr (congr _ _) (congr _ _))
  let equiv := (Equiv.subtypeEquiv c iff').trans
    (Equiv.subtypeProdEquivProd (p:=fun x : degreeLT K A.natDegree => IsCoprime x.1 A)
      (q:=fun y : degreeLT K B.natDegree => IsCoprime y.1 B))
  have H := Fintype.card_congr equiv
  simpa only [Fintype.card_prod, Fintype.card_subtype, residueUnitCount] using H

set_option maxHeartbeats 4000000 in
theorem residue_unit_prime_square {P : K[X]} (hm : P.Monic) (hi : Irreducible P) :
    residueUnitCount (P^2) = qK K^P.natDegree * (qK K^P.natDegree-1) := by
  classical
  let d := P.natDegree
  let N := (P^2).natDegree
  have dn : N=2*d := by dsimp [N,d];rw [natDegree_pow]
  have cop (a : degreeLT K N) : IsCoprime a.1 (P^2) ↔ ¬P∣a.1 := by
    rw [IsCoprime.pow_right_iff (by decide : 0<2),isCoprime_comm]
    exact hi.coprime_iff_not_dvd
  have split := Finset.card_filter_add_card_filter_not (s:=univ) (fun a : degreeLT K N => P∣a.1)
  have powcount := card_degreeLTK_ap_dvd (K:=K) (N:=N) (Q:=1) (C:=0) hm isCoprime_one_left
    (by omega : d≤ N)
  simp only [one_mul,add_zero] at powcount
  rw [show N-P.natDegree=d by change N-d=d; omega] at powcount
  have pp : (univ.filter (fun a : degreeLT K N => IsCoprime a.1 (P^2))) =
      univ.filter (fun a => ¬P∣a.1) := by ext a; simp only [mem_filter,mem_univ,true_and,cop]
  change (univ.filter (fun a : degreeLT K N => IsCoprime a.1 (P^2))).card = _
  rw [pp]
  have total : (univ : Finset (degreeLT K N)).card = qK K^d*qK K^d := by
    rw [card_univ,card_degreeLTK,dn,two_mul,pow_add]
  rw [powcount,total] at split
  rw [Nat.mul_sub_one]; change _ = qK K ^ d*qK K ^ d-qK K^d; omega

set_option maxHeartbeats 4000000 in
theorem residue_unit_count_squares (S : Finset K[X])
    (pr : ∀ p∈ S, p.Monic ∧ Irreducible p) :
    residueUnitCount (∏ p∈ S, p^2) =
      ∏ p∈ S, (qK K^p.natDegree)*(qK K^p.natDegree-1) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [prod_empty,prod_empty,residueUnitCount]
    rw [Finset.filter_true_of_mem (fun _ _ => isCoprime_one_right),card_univ,card_degreeLTK,natDegree_one,pow_zero]
  | @insert p S hnot ih =>
    have hP := pr p (mem_insert_self ..)
    have hS : ∀ q∈ S, q.Monic ∧ Irreducible q := fun q hq => pr q (mem_insert_of_mem hq)
    have cop : IsCoprime (p^2) (∏ q∈ S,q^2) := IsCoprime.prod_right (fun q hq =>
      IsCoprime.pow_right (IsCoprime.pow_left (hP.2.coprime_iff_not_dvd.mpr (by
        intro hdv
        have he := monic_prime_dvd_prime_eq hP.1 (hS q hq).1 hP.2.prime (hS q hq).2.prime hdv
        exact hnot (he ▸ hq)))))
    rw [prod_insert hnot, prod_insert hnot, residue_unit_mul (hP.1.pow 2)
      (monic_prod_of_monic _ _ (fun q hq => (hS q hq).1.pow 2)) cop,
      residue_unit_prime_square hP.1 hP.2, ih hS]

set_option maxHeartbeats 4000000 in
theorem adjoin_units_card_squares (S : Finset K[X]) (pr : ∀ p∈ S,p.Monic ∧ Irreducible p) :
    Nat.card (AdjoinRoot (∏ p∈ S,p^2))ˣ =
      ∏ p∈ S, (qK K^p.natDegree)*(qK K^p.natDegree-1) := by
  rw [←residue_unit_count_eq_card_units (monic_prod_of_monic S _ (fun p hp => (pr p hp).1.pow 2))]
  exact residue_unit_count_squares S pr

end SuperPolyChar2.Part46l5

end Part46l5ResidueCounts

-- Adapted for this bundle from SuperPolyChar2.Part63PrincipalRayCount. See entry for licenses and changes.
section Part63PrincipalRayCount
namespace SuperPolyChar2.Part63

open Polynomial Finset UniqueFactorizationMonoid
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A GoldbachF2tExp2CorrAux.Part27b2CS
open GoldbachF2tExp2CorrAux.Part29b Part36b1b
open scoped Classical
noncomputable local instance localFinite33x4 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


variable {K : Type*} [Field K] [Fintype K] {R : K[X]}

omit [Fintype K] in
set_option maxHeartbeats 4000000 in
private theorem supp_product {F : K[X]} (hm : F.Monic) (hs : Squarefree F) :
    (∏ P ∈ irredSuppK F,P)=F := by
  classical
  have nd := (squarefree_iff_nodup_normalizedFactors hm.ne_zero).mp hs
  rw [irredSuppK,←Multiset.toFinset_eq nd]
  simpa [Finset.prod] using prod_normalizedFactors_monic hm

set_option maxHeartbeats 4000000 in
private theorem monic_divisor_mobius {F : K[X]} (hm : F.Monic) :
    ∑ D ∈ monicDivisorsK F, muK D = if F=1 then 1 else 0 := by
  classical
  let S := irredSuppK F
  let prodP := fun U : Finset K[X] => ∏ p ∈ U,p
  have stats {U : Finset K[X]} (hu : U ⊆ S) :
      (prodP U).Monic ∧ Squarefree (prodP U) ∧ irredSuppK (prodP U)=U ∧ prodP U ∣ F := by
    have hmon (p) (hp:p∈ U) := monic_of_mem_irredSuppK (hu hp)
    have hprime (p) (hp:p∈ U) := prime_of_mem_irredSuppK (hu hp)
    exact ⟨monic_prod_of_monic U id hmon, squarefree_of_monic_prod_primes_K U hmon hprime,
      irredSuppK_prod_monic_primes U (fun p h => ⟨hmon p h,hprime p h⟩),
      (prod_monic_primes_dvd_iff_K hmon hprime F).mpr (fun p h =>
        ((mem_irredSuppK_iff hm.ne_zero).mp (hu h)).2.2)⟩
  have setEq : (monicDivisorsK F).filter Squarefree = S.powerset.image prodP := by
    ext D
    constructor
    · intro hd
      obtain ⟨hd,hs⟩ := mem_filter.mp hd
      obtain ⟨hD,hDF⟩ := (mem_monicDivisorsK hm.ne_zero).mp hd
      refine mem_image.mpr ⟨irredSuppK D,mem_powerset.mpr ?_, supp_product hD hs⟩
      intro p hp
      obtain ⟨pm,pi,pd⟩ := (mem_irredSuppK_iff hD.ne_zero).mp hp
      exact (mem_irredSuppK_iff hm.ne_zero).mpr ⟨pm,pi,pd.trans hDF⟩
    · intro hi
      obtain ⟨U,hU,rfl⟩ := mem_image.mp hi
      obtain ⟨hmU,hs,_,hD⟩ := stats (mem_powerset.mp hU)
      exact mem_filter.mpr ⟨(mem_monicDivisorsK hm.ne_zero).mpr ⟨hmU,hD⟩,hs⟩
  have inj : Set.InjOn prodP S.powerset := by
    intro U hU V hV eq
    exact (stats (mem_powerset.mp hU)).2.2.1.symm.trans
      ((congrArg irredSuppK eq).trans (stats (mem_powerset.mp hV)).2.2.1)
  have supp0 : S=∅ ↔ F=1 := by
    constructor
    · intro e
      have empty : normalizedFactors F = 0 := by
        apply Multiset.eq_zero_of_forall_notMem
        intro p hp
        have h : p∈ S := Multiset.mem_toFinset.mpr hp
        simp [e] at h
      simpa [empty] using (prod_normalizedFactors_monic hm).symm
    · rintro rfl
      simp [S,irredSuppK]
  simp only [muK,←sum_filter]
  rw [setEq,sum_image inj]
  calc
    (∑ U ∈ S.powerset, (-1:ℤ)^(normalizedFactors (prodP U)).card) =
        ∑ U ∈ S.powerset, (-1:ℤ)^U.card := by
      apply sum_congr rfl
      intro U hU
      obtain ⟨mU,sU,e,_⟩ := stats (mem_powerset.mp hU)
      have nd := (squarefree_iff_nodup_normalizedFactors mU.ne_zero).mp sU
      have count := congrArg Finset.card e
      change (normalizedFactors (prodP U)).toFinset.card=U.card at count
      rw [Multiset.toFinset_card_of_nodup nd] at count
      rw [count]
    _ = _ := by simp only [Finset.sum_powerset_neg_one_pow_card,supp0]

set_option maxHeartbeats 4000000 in
theorem principal_unit_expansion (hR : R.Monic) (P : K[X]) :
    (if IsUnit (AdjoinRoot.mk R P) then (1 : ℝ) else 0) =
      ∑ D ∈ monicDivisorsK R, if D ∣ P then (muK D : ℝ) else 0 := by
  have hne : P ≠ 0 ∨ R ≠ 0 := Or.inr hR.ne_zero
  have hG := monicGcdK_monic P R
  have hL := monicGcdK_dvd_left hne
  have hU := monicGcdK_dvd_right hne
  have he : (monicDivisorsK R).filter (fun D => D ∣ P) =
      monicDivisorsK (monicGcdK P R) := by
    ext D
    rw [mem_filter, mem_monicDivisorsK hR.ne_zero, mem_monicDivisorsK hG.ne_zero]
    exact ⟨fun h => ⟨h.1.1, dvd_monicGcdK hne h.2 h.1.2⟩,
      fun h => ⟨⟨h.1, h.2.trans hU⟩, h.2.trans hL⟩⟩
  have hc : IsCoprime P R ↔ monicGcdK P R = 1 := by
    constructor
    · exact fun h => hG.eq_one_of_isUnit (h.isUnit_of_dvd' hL hU)
    intro h
    have hd := dvd_monicGcdK hne (EuclideanDomain.gcd_dvd_left P R)
      (EuclideanDomain.gcd_dvd_right P R)
    rw [h, EuclideanDomain.gcd_eq_gcd_ab] at hd
    obtain ⟨z,hz⟩ := hd
    exact ⟨EuclideanDomain.gcdA P R * z, EuclideanDomain.gcdB P R * z,
      by rw [hz]; ring⟩
  rw [← sum_filter, he, ← Int.cast_sum, monic_divisor_mobius hG]
  simp [Part46l5.unit_mk_iff, hc]

set_option maxHeartbeats 4000000 in
private theorem principal_q_one (K : Type*) [Field K] [Fintype K] : 1 ≤ (qK K : ℝ) := by
  exact_mod_cast (Fintype.card_pos : 0 < Fintype.card K)

set_option maxHeartbeats 4000000 in
theorem principal_residual_truncation (hR : R.Monic) (w : ℕ) :
    (Fintype.card (ResidualMonic R w) : ℝ) = (qK K : ℝ)^w *
      ∑ D ∈ monicDivisorsK R,
        if D.natDegree ≤ w then (muK D : ℝ) / (qK K : ℝ)^D.natDegree else 0 := by
  have hq : 0 < (qK K : ℝ) := zero_lt_one.trans_le (principal_q_one K)
  calc
    _ = ∑ P : MonicDegK K w,
        if IsUnit (AdjoinRoot.mk R P.val) then (1 : ℝ) else 0 := by
      unfold ResidualMonic
      rw [Fintype.card_subtype, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    _ = _ := by
      simp_rw [principal_unit_expansion hR]
      rw [sum_comm, mul_sum]
      apply sum_congr rfl
      intro D hD
      have hm := ((mem_monicDivisorsK hR.ne_zero).mp hD).1
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      change ((dvdFinsetK K w D).card : ℝ) * (muK D : ℝ) = _
      rw [card_monicDegK_dvd w hm]
      split_ifs with hd
      · rw [Nat.cast_pow, pow_sub₀ _ (ne_of_gt hq) hd]
        ring
      · simp

set_option maxHeartbeats 4000000 in
theorem principal_residual_degree (hR : R.Monic) :
    Fintype.card (ResidualMonic R R.natDegree) = Nat.card (AdjoinRoot R)ˣ := by
  let f (P : ResidualMonic R R.natDegree) : (AdjoinRoot R)ˣ := P.property.unit
  rw [← Nat.card_eq_fintype_card]
  apply Nat.card_congr (Equiv.ofBijective f _)
  constructor
  · intro P Q he
    apply Subtype.ext
    apply Subtype.ext
    have heq : AdjoinRoot.mk R P.val.val = AdjoinRoot.mk R Q.val.val :=
      congrArg Units.val he
    have hd := AdjoinRoot.mk_eq_mk.mp heq
    have hdP := P.val.property
    have hdQ := Q.val.property
    by_contra hne
    have hlt := degree_sub_lt_left
      (show P.val.val.degree = Q.val.val.degree by
        rw [degree_eq_natDegree hdP.1.ne_zero, degree_eq_natDegree hdQ.1.ne_zero,
          hdP.2, hdQ.2]) hdP.1.ne_zero (hdP.1.trans hdQ.1.symm)
    rw [degree_eq_natDegree hdP.1.ne_zero, hdP.2, ← natDegree_lt_iff_degree_lt
      (sub_ne_zero.mpr hne)] at hlt
    exact hlt.not_ge (natDegree_le_of_dvd hd (sub_ne_zero.mpr hne))
  · intro u
    obtain ⟨P,hP⟩ := AdjoinRoot.mk_surjective (u : AdjoinRoot R)
    have hlt := degree_modByMonic_lt P hR
    let x : MonicDegK K R.natDegree := ⟨R + (P %ₘ R), hR.add_of_left hlt,
      natDegree_add_eq_left_of_degree_lt hlt⟩
    have hx : AdjoinRoot.mk R x.val = (u : AdjoinRoot R) := by
      change AdjoinRoot.mk R (R + P %ₘ R) = _
      rw [map_add, AdjoinRoot.mk_self, zero_add, ← hP]
      exact AdjoinRoot.mk_eq_mk.mpr (dvd_modByMonic_sub P R)
    exact ⟨⟨x, hx.symm ▸ u.isUnit⟩, Units.ext hx⟩

set_option maxHeartbeats 4000000 in
theorem principal_residual_density (hR : R.Monic) :
    (∑ D ∈ monicDivisorsK R, (muK D : ℝ) / (qK K : ℝ)^D.natDegree) =
      (Nat.card (AdjoinRoot R)ˣ : ℝ) / (qK K : ℝ)^R.natDegree := by
  have hq : 0 < (qK K : ℝ) := zero_lt_one.trans_le (principal_q_one K)
  apply (eq_div_iff (pow_ne_zero _ hq.ne')).mpr
  rw [mul_comm, ← principal_residual_degree hR, principal_residual_truncation hR]
  congr 1
  apply sum_congr rfl
  intro D hD
  rw [ite_eq_left (natDegree_le_of_dvd ((mem_monicDivisorsK hR.ne_zero).mp hD).2 hR.ne_zero)]

set_option maxHeartbeats 4000000 in
theorem principal_residual_late_bound (hR : R.Monic) (w : ℕ) :
    (qK K : ℝ) * |(Fintype.card (ResidualMonic R w) : ℝ) -
        (qK K : ℝ)^w * ((Nat.card (AdjoinRoot R)ˣ : ℝ) / (qK K : ℝ)^R.natDegree)| ≤
      (((monicDivisorsK R).filter (fun D => w < D.natDegree)).card : ℝ) := by
  have hq := principal_q_one K
  have hq' : 0 < (qK K : ℝ) := zero_lt_one.trans_le hq
  rw [← principal_residual_density hR, principal_residual_truncation hR, ← mul_sub,
    ← sum_sub_distrib, abs_mul, abs_of_pos (pow_pos hq' _), ← mul_assoc, ← pow_succ']
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (pow_pos hq' _).le).trans ?_
  rw [mul_sum, ← sum_boole]
  apply sum_le_sum
  intro D _
  by_cases h : D.natDegree ≤ w
  · rw [ite_eq_left h, sub_self, abs_zero, mul_zero, ite_eq_right (not_lt.mpr h)]
  · have ht := lt_of_not_ge h
    rw [ite_eq_right h, zero_sub, abs_neg, abs_div, abs_of_pos (pow_pos hq' _),
      ite_eq_left ht, ← mul_div_assoc, div_le_iff₀ (pow_pos hq' _), one_mul]
    have hu : |(muK D : ℝ)| ≤ 1 := by exact_mod_cast abs_muK_le_one D
    exact (mul_le_of_le_one_right (pow_pos hq' _).le hu).trans
      (pow_le_pow_right₀ hq ht)

set_option maxHeartbeats 4000000 in
theorem principal_residual_error (hR : R.Monic) (w : ℕ) :
    |(Fintype.card (ResidualMonic R w) : ℝ) -
        (qK K : ℝ)^w * ((Nat.card (AdjoinRoot R)ˣ : ℝ) / (qK K : ℝ)^R.natDegree)| ≤
      ((monicDivisorsK R).card : ℝ) := by
  apply (le_mul_of_one_le_left (abs_nonneg _) (principal_q_one K)).trans
  apply (principal_residual_late_bound hR w).trans
  exact_mod_cast card_filter_le _ _

set_option maxHeartbeats 4000000 in
theorem principal_ray_value (R : K[X]) (w δ : ℕ) :
    residualSum w (1 : RayChar (ResidualRay R δ)) =
      (Fintype.card (ResidualMonic R w) : ℂ) := by
  simp [residualSum, charVal]

set_option maxHeartbeats 4000000 in
theorem principal_ray_card (hR : R.Monic) (δ : ℕ) [Fintype (ResidualRay R δ)] :
    (Fintype.card (ResidualRay R δ) : ℝ) =
      (qK K : ℝ)^(R.natDegree + δ) *
        ((Nat.card (AdjoinRoot R)ˣ : ℝ) / (qK K : ℝ)^R.natDegree) := by
  have he := residual_complete_formula hR (w := R.natDegree + δ) le_rfl
    (1 : RayChar (ResidualRay R δ))
  rw [principal_ray_value, Nat.add_sub_cancel, Nat.sub_self, pow_zero, Nat.cast_one,
    one_mul, ite_eq_left rfl, Nat.cast_inj] at he
  rw [← he, principal_residual_truncation hR, ← principal_residual_density hR]
  congr 1
  apply sum_congr rfl
  intro D hD
  exact ite_eq_left ((natDegree_le_of_dvd ((mem_monicDivisorsK hR.ne_zero).mp hD).2
    hR.ne_zero).trans (Nat.le_add_right _ _))

set_option maxHeartbeats 4000000 in
theorem principal_ray_normalized (hR : R.Monic) (w δ m t : ℕ)
    [Fintype (ResidualRay R δ)] (A : ℂ) (hdeg : t + w = m + (R.natDegree + δ)) :
    ‖A * residualSum w (1 : RayChar (ResidualRay R δ)) /
        ((qK K : ℂ)^m * Fintype.card (ResidualRay R δ)) - A / (qK K : ℂ)^t‖ ≤
      ‖A‖ * ((monicDivisorsK R).card : ℝ) /
        ((qK K : ℝ)^m * Fintype.card (ResidualRay R δ)) := by
  let B := (qK K : ℝ)^w * ((Nat.card (AdjoinRoot R)ˣ : ℝ) / (qK K : ℝ)^R.natDegree)
  have he : (qK K : ℂ)^m * Fintype.card (ResidualRay R δ) =
      (qK K : ℂ)^t * (B : ℂ) := by
    have hr : (qK K : ℝ)^m * Fintype.card (ResidualRay R δ) =
        (qK K : ℝ)^t * B := by
      unfold B
      rw [principal_ray_card hR, ← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add, hdeg]
    exact_mod_cast congrArg Complex.ofReal hr
  have hp : (qK K : ℂ) ≠ 0 := by
    exact_mod_cast (show qK K ≠ 0 from Fintype.card_pos.ne')
  have hc : (Fintype.card (ResidualRay R δ) : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_pos.ne'
  have hb : (B : ℂ) ≠ 0 := (mul_ne_zero_iff.mp (he ▸ mul_ne_zero (pow_ne_zero m hp) hc)).2
  have hmain : A / (qK K : ℂ)^t =
      A * (B : ℂ) / ((qK K : ℂ)^m * Fintype.card (ResidualRay R δ)) := by
    rw [he, mul_div_mul_right _ _ hb]
  rw [hmain, ← sub_div, ← mul_sub, principal_ray_value, norm_div, norm_mul, norm_mul,
    norm_pow, Complex.norm_natCast, Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact principal_residual_error hR w

end SuperPolyChar2.Part63

end Part63PrincipalRayCount

-- Adapted for this bundle from SuperPolyChar2.Part48eTotientCofactors. See entry for licenses and changes.
section Part48eTotientCofactors
namespace SuperPolyChar2.Part48e

open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open Part33a Part36b1a Part46l5 Part47e
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance localFinite33x5 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i
noncomputable local instance localFinite33x6 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


omit [CharP K 2] in

set_option maxHeartbeats 4000000 in
theorem totient_prime_power {P : K[X]} (hm : P.Monic) (hi : Irreducible P) {e : ℕ}
    (he : 0< e) : residueUnitCount (P^e) = qK K^(e*P.natDegree) -
      qK K^(e*P.natDegree-P.natDegree) := by
  classical
  let N := (P^e).natDegree
  have deg : N=e*P.natDegree := hm.natDegree_pow _
  have fit : P.natDegree≤ N := deg ▸ Nat.le_mul_of_pos_left _ he
  have cop (a : degreeLT K N) : IsCoprime a.1 (P^e) ↔ ¬P∣a.1 := by
    rw [IsCoprime.pow_right_iff he,isCoprime_comm]
    exact hi.coprime_iff_not_dvd
  have split := card_filter_add_card_filter_not (s:=univ) (fun a : degreeLT K N => P∣a.1)
  have count := card_degreeLTK_ap_dvd (K:=K) (N:=N) (Q:=1) (C:=0) hm isCoprime_one_left fit
  simp only [one_mul,add_zero] at count
  have eq : univ.filter (fun a : degreeLT K N => IsCoprime a.1 (P^e)) =
      univ.filter (fun a : degreeLT K N => ¬P∣a.1) := by
    ext a; simp only [mem_filter, mem_univ, true_and, cop]
  change (univ.filter (fun a : degreeLT K N => IsCoprime a.1 (P^e))).card = _
  rw [eq]
  rw [count,card_univ,card_degreeLTK] at split
  have e := Nat.eq_sub_of_add_eq' split
  simpa only [deg] using e

set_option maxHeartbeats 4000000 in
private theorem prime_factor_cost {P : K[X]} (hm : P.Monic) (hi : Irreducible P) {e : ℕ}
    (he : 0< e) :
    (qK K:ℝ)^(P^e).natDegree ≤ (residueUnitCount (P^e):ℝ) *
      (1+(qK K:ℝ)^(-(P.natDegree:ℤ)))^2 := by
  have q2 := qK_cast_ge_two (K:=K)
  have q1 : 1 ≤ (qK K:ℝ) := by linarith
  let d := P.natDegree
  have pos : 0< d := hi.natDegree_pos
  have fit : d≤ e*d := Nat.le_mul_of_pos_left _ he
  have hq : 2 ≤ (qK K:ℝ)^d := q2.trans ((le_of_eq (pow_one _).symm).trans
    (pow_le_pow_right₀ q1 (show 1≤ d from pos)))
  have natq : 1 ≤ qK K := Fintype.card_pos
  have mon := Nat.pow_le_pow_right (n:=qK K) (by omega : 0< qK K) (show e*d-d≤ e*d by omega)
  have deg : (P^e).natDegree=e*d := hm.natDegree_pow e
  rw [deg,totient_prime_power hm hi he,Nat.cast_sub mon,Nat.cast_pow,Nat.cast_pow,zpow_neg,zpow_natCast]
  change (qK K:ℝ)^(e*d) ≤ ((qK K:ℝ)^(e*d)-(qK K:ℝ)^(e*d-d)) *
    (1+((qK K:ℝ)^d)⁻¹)^2
  have pop : (qK K:ℝ)^(e*d) = (qK K:ℝ)^(e*d-d)*(qK K:ℝ)^d := by
    rw [←pow_add, Nat.sub_add_cancel fit]
  rw [pop, ←mul_sub_one]
  have base (x : ℝ) (hx : 2≤ x) : x ≤ (x-1)*(1+x⁻¹)^2 := by
    have hp : 0< x := by linarith
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ x by linarith)]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (base _ hq) (by positivity)

set_option maxHeartbeats 4000000 in
private theorem product_cost (S : Finset K[X]) (e : K[X]→ℕ)
    (pr : ∀ P∈ S,P.Monic ∧ Irreducible P ∧ 0< e P) :
    (qK K:ℝ)^(∏ P ∈ S,P^(e P)).natDegree ≤
      (residueUnitCount (∏ P ∈ S,P^(e P)) : ℝ) *
        ∏ P ∈ S,(1+(qK K:ℝ)^(-(P.natDegree:ℤ)))^2 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [prod_empty,natDegree_one,pow_zero,mul_one]
    rw [residueUnitCount,filter_true_of_mem (fun _ _ => isCoprime_one_right),card_univ,
      card_degreeLTK,natDegree_one,pow_zero,Nat.cast_one]
  | @insert P S hnot ih =>
    obtain ⟨pm,pi,pe⟩ := pr P (mem_insert_self ..)
    have old q (hq : q∈ S) := pr q (mem_insert_of_mem hq)
    have cop : IsCoprime (P^e P) (∏ q∈ S,q^e q) := IsCoprime.prod_right (fun q hq =>
      IsCoprime.pow_right (IsCoprime.pow_left (pi.coprime_iff_not_dvd.mpr (by
        intro dv
        exact hnot ((monic_prime_dvd_prime_eq pm (old q hq).1 pi.prime (old q hq).2.1.prime dv) ▸ hq)))))
    have hm := monic_prod_of_monic S (fun q => q^e q) (fun q hq => (old q hq).1.pow _)
    rw [prod_insert hnot,prod_insert hnot,(pm.pow _).natDegree_mul hm,pow_add,
      residue_unit_mul (pm.pow _) hm cop,Nat.cast_mul]
    have hp := prime_factor_cost pm pi pe
    have hs := ih old
    calc _ ≤ ((residueUnitCount (P^e P):ℝ)*(1+(qK K:ℝ)^(-(P.natDegree:ℤ)))^2) *
                ((residueUnitCount (∏ q∈ S,q^e q):ℝ)*∏ q∈ S,(1+(qK K:ℝ)^(-(q.natDegree:ℤ)))^2) :=
               mul_le_mul hp hs (by positivity) (by positivity)
         _ = _ := by ring

set_option maxHeartbeats 4000000 in
theorem normalized_totient_cost {b : K[X]} (hm : b.Monic) :
    (qK K:ℝ)^b.natDegree ≤ (residueUnitCount b:ℝ)*(fBadModK b)^2 := by
  have H := product_cost (K:=K) (irredSuppK b) (multK b) (fun _ hp =>
    ⟨monic_of_mem_irredSuppK hp,irreducible_of_mem_irredSuppK hp,multK_pos_of_mem_irredSuppK hp⟩)
  rwa [←monic_eq_prod_irredSuppK hm,prod_pow] at H

set_option maxHeartbeats 4000000 in
theorem reciprocal_totient_layer (L : ℕ) :
    (∑ b : MonicDegK K L, ((residueUnitCount b.1:ℝ))⁻¹) ≤ Real.exp 3 := by
  have hq := pow_pos (qK_cast_pos (K:=K)) L
  have H := avg_fBadModK_sq_le (K:=K) L
  calc _ ≤ ∑ b : MonicDegK K L,(1/(qK K:ℝ)^L)*(fBadModK b.1)^2 := by
          apply sum_le_sum
          intro b _
          have hb := normalized_totient_cost b.2.1
          rw [b.2.2] at hb
          have pos : 0 < (residueUnitCount b.1:ℝ) := by
            by_contra! hc
            have := Nat.cast_nonneg (α:=ℝ) (residueUnitCount b.1)
            have hz := le_antisymm hc this
            rw [hz,zero_mul] at hb
            linarith
          rw [←one_div,div_mul_eq_mul_div,one_mul,div_le_div_iff₀ pos hq,one_mul,mul_comm]
          exact hb
       _ ≤ _ := by rw [←mul_sum];exact H

set_option maxHeartbeats 4000000 in
theorem totient_pos {b : K[X]} (hm : b.Monic) : 0 < (residueUnitCount b : ℝ) := by
  have h := normalized_totient_cost hm
  by_contra! hz
  rw [le_antisymm hz (Nat.cast_nonneg _),zero_mul] at h
  exact (not_le_of_gt (pow_pos (qK_cast_pos (K:=K)) _)) h

set_option maxHeartbeats 4000000 in
theorem restricted_totient_layer (L : ℕ) (S : Finset (MonicDegK K L)) :
    (∑ b ∈ S, ((residueUnitCount b.1:ℝ))⁻¹) ≤ Real.exp 3 := by
  classical
  apply le_trans _ (reciprocal_totient_layer (K:=K) L)
  apply sum_le_sum_of_subset_of_nonneg (subset_univ S)
  intro _ _ _
  positivity

set_option maxHeartbeats 4000000 in
theorem conductor_weight_layer {c : K[X]} (hc : c.Monic) (L : ℕ)
    (S : Finset (MonicDegK K L)) (hu : ∀ b∈ S, IsCoprime c b.1) :
    (∑ b ∈ S,(residueUnitCount c:ℝ)/(residueUnitCount (c*b.1):ℝ)) ≤ Real.exp 3 := by
  classical
  have eq (b : MonicDegK K L) (hb : b∈ S) :
      (residueUnitCount c:ℝ)/(residueUnitCount (c*b.1):ℝ) =
        ((residueUnitCount b.1:ℝ))⁻¹ := by
    rw [residue_unit_mul hc b.2.1 (hu b hb),Nat.cast_mul]
    field_simp [(totient_pos hc).ne',(totient_pos b.2.1).ne']
  rw [sum_congr rfl eq]
  exact restricted_totient_layer L S

set_option maxHeartbeats 4000000 in
theorem prime_multiple_error {D n : ℕ} (hD : 0< D) (hn : D≤ n)
    (v : K[X]→MonicDegK K n→ℂ) (hv : ∀ P F, ‖v P F‖≤1) :
    (∑ P ∈ monicIrredFinsetK K D,
      ‖∑ F : MonicDegK K n, if P∣F.1 then v P F else 0‖ / (residueUnitCount P:ℝ)) ≤
        (2/(D:ℝ))*(qK K:ℝ)^(n-D) := by
  classical
  let q := (qK K : ℝ)
  have hq := qK_cast_ge_two (K:=K)
  have hq2 : 2≤ q^D := hq.trans ((le_of_eq (pow_one _).symm).trans
    (pow_le_pow_right₀ (by dsimp [q];linarith : 1≤ q) hD))
  have oneP (P : K[X]) (hP : P ∈ monicIrredFinsetK K D) :
      ‖∑ F : MonicDegK K n, if P∣F.1 then v P F else 0‖ / (residueUnitCount P:ℝ) ≤
      (q^(n-D)) * (2/q^D) := by
    obtain ⟨pm,pd,pi⟩ := mem_monicIrredFinsetK.mp hP
    have normcap : ‖∑ F : MonicDegK K n, if P∣F.1 then v P F else 0‖ ≤ q^(n-D) := by
      rw [←sum_filter]
      apply (norm_sum_le ..).trans
      calc _ ≤ ∑ _F ∈ univ.filter (fun F : MonicDegK K n => P∣F.1), (1:ℝ) :=
                 sum_le_sum fun F _ => hv P F
           _ = _ := by simp [card_monicDegK_dvd pm (pd ▸ hn),pd,q]
    have prime := totient_prime_power (K:=K) pm pi (e:=1) (by decide)
    simp only [pow_one,one_mul,pd,Nat.sub_self,pow_zero] at prime
    have pos : 0< q^D := by dsimp [q];positivity
    have cnt : (residueUnitCount P:ℝ)=q^D-1 := by
      rw [prime,Nat.cast_sub (by exact Nat.pow_pos (Fintype.card_pos (α:=K)))]
      simp [q]
    rw [cnt]
    apply (div_le_div_of_nonneg_right normcap (by linarith)).trans
    rw [div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_left _ (by dsimp [q]; positivity)
    rw [←one_div,div_le_div_iff₀ (by linarith) pos]
    linarith
  apply (sum_le_sum oneP).trans
  simp only [sum_const,nsmul_eq_mul]
  have upper : (D:ℝ)*((monicIrredFinsetK K D).card:ℝ)≤ q^D := by
    change (D:ℝ)*(Iq K D:ℝ)≤(qK K:ℝ)^D
    exact_mod_cast Iq_upper_bound (K:=K) hD
  have pos : 0 < q^D := by dsimp [q]; positivity
  have dd : 0 < (D:ℝ) := by exact_mod_cast hD
  change _ ≤ (2/(D:ℝ))*q^(n-D)
  calc _ = (((monicIrredFinsetK K D).card:ℝ)*(2/q^D))*q^(n-D) := by ring
       _ ≤ _ := by
         apply mul_le_mul_of_nonneg_right _ (by dsimp [q]; positivity)
         rw [mul_div_assoc',div_le_div_iff₀ pos dd]
         nlinarith only [upper]

set_option maxHeartbeats 4000000 in
private theorem fixed_conductor_error_of_layer {C : ℝ}
    (layer : ∀ (L : ℕ) (S : Finset (MonicDegK K L)), (∑ b ∈ S,(residueUnitCount b.1:ℝ)⁻¹) ≤ C) {D n L : ℕ} (hD : 0< D) (hn : D≤ n)
    {c : K[X]} (hc : c.Monic) (S : Finset (MonicDegK K L))
    (hu : ∀ b∈ S, IsCoprime c b.1) (v : MonicDegK K L→K[X]→MonicDegK K n→ℂ)
    (hv : ∀ b P F, ‖v b P F‖≤1) :
    (∑ b∈ S,(residueUnitCount c:ℝ)/(residueUnitCount (c*b.1):ℝ) *
      ∑ P∈ monicIrredFinsetK K D,
        ‖∑ F : MonicDegK K n, if P∣F.1 then v b P F else 0‖/(residueUnitCount P:ℝ)) ≤
        C * ((2/(D:ℝ))*(qK K:ℝ)^(n-D)) := by
  set cap := (2/(D:ℝ))*(qK K:ℝ)^(n-D)
  calc _ ≤ ∑ b∈ S,(residueUnitCount c:ℝ)/(residueUnitCount (c*b.1):ℝ)*cap := by
          apply sum_le_sum
          intro b _
          apply mul_le_mul_of_nonneg_left (prime_multiple_error hD hn (v b) (hv b))
          positivity
       _ ≤ _ := by
         rw [←sum_mul]
         have weight (b : MonicDegK K L) (hb : b∈ S) :
             (residueUnitCount c:ℝ)/(residueUnitCount (c*b.1):ℝ) = (residueUnitCount b.1:ℝ)⁻¹ := by
           rw [residue_unit_mul hc b.2.1 (hu b hb),Nat.cast_mul]
           field_simp [(totient_pos hc).ne',(totient_pos b.2.1).ne']
         rw [sum_congr rfl weight]
         exact mul_le_mul_of_nonneg_right (layer L S) (by dsimp [cap];positivity)

set_option maxHeartbeats 4000000 in
theorem p1_conductor_error_of_layer {C : ℝ} (hC : 0 ≤ C)
    (layer : ∀ (L : ℕ) (S : Finset (MonicDegK K L)), (∑ b ∈ S,(residueUnitCount b.1:ℝ)⁻¹) ≤ C) {D n k R Δ : ℕ} (hD : 0< D) (hn : D≤ n) (hgap : R+Δ≤ D)
    (S : ∀ r : ℕ, MonicDegK K r → Finset (MonicDegK K (k-r)))
    (hu : ∀ r c b, b∈ S r c → IsCoprime c.1 b.1)
    (v : ∀ r : ℕ, MonicDegK K r → MonicDegK K (k-r) → K[X] → MonicDegK K n → ℂ)
    (hv : ∀ r c b P F, ‖v r c b P F‖≤1) :
    (∑ r ∈ range (R+1), ∑ c : MonicDegK K r, ∑ b ∈ S r c,
      (residueUnitCount c.1:ℝ)/(residueUnitCount (c.1*b.1):ℝ) *
      ∑ P ∈ monicIrredFinsetK K D,
       ‖∑ F : MonicDegK K n, if P∣F.1 then v r c b P F else 0‖/(residueUnitCount P:ℝ)) ≤
      (4*C/(D:ℝ)) * (qK K:ℝ)^(n-Δ) := by
  classical
  let q := (qK K:ℝ)
  have q2 : 2≤ q := qK_cast_ge_two (K:=K)
  have q1 : 1< q := by linarith
  set cap := C*((2/(D:ℝ))*q^(n-D))
  have geom : (∑ r∈ range (R+1),q^r) ≤ 2*q^R := by
    rw [geom_sum_eq (by linarith : q≠1),div_le_iff₀ (by linarith : 0< q-1),pow_succ]
    nlinarith [mul_nonneg (sub_nonneg.mpr q2) (pow_nonneg (by linarith : 0≤ q) R)]
  calc _ ≤ ∑ r∈ range (R+1),∑ _c : MonicDegK K r,cap :=
           sum_le_sum fun r _ => sum_le_sum fun c _ =>
             fixed_conductor_error_of_layer layer hD hn c.2.1 (S r c) (hu r c) (v r c) (hv r c)
       _ = (∑ r∈ range (R+1),q^r)*cap := by
         simp only [sum_const,card_univ,card_monicDegK,nsmul_eq_mul,Nat.cast_pow]
         exact (sum_mul ..).symm
       _ ≤ (2*q^R)*cap := mul_le_mul_of_nonneg_right geom (by dsimp [cap,q];positivity)
       _ = (4*C/(D:ℝ))*q^(R+(n-D)) := by rw [pow_add];dsimp only [cap];ring
       _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ q1.le (by omega)) (by positivity)

set_option maxHeartbeats 4000000 in
theorem p1_conductor_error {D n k R Δ : ℕ} (hD : 0< D) (hn : D≤ n) (hgap : R+Δ≤ D)
    (S : ∀ r : ℕ, MonicDegK K r → Finset (MonicDegK K (k-r)))
    (hu : ∀ r c b, b∈ S r c → IsCoprime c.1 b.1)
    (v : ∀ r : ℕ, MonicDegK K r → MonicDegK K (k-r) → K[X] → MonicDegK K n → ℂ)
    (hv : ∀ r c b P F, ‖v r c b P F‖≤1) :
    (∑ r ∈ range (R+1), ∑ c : MonicDegK K r, ∑ b ∈ S r c,
      (residueUnitCount c.1:ℝ)/(residueUnitCount (c.1*b.1):ℝ) *
      ∑ P ∈ monicIrredFinsetK K D,
       ‖∑ F : MonicDegK K n, if P∣F.1 then v r c b P F else 0‖/(residueUnitCount P:ℝ)) ≤
      (4*Real.exp 3/(D:ℝ)) * (qK K:ℝ)^(n-Δ) := by
  exact p1_conductor_error_of_layer (by positivity) restricted_totient_layer hD hn hgap S hu v hv

set_option maxHeartbeats 4000000 in
theorem prime_totient_layer {D : ℕ} (hD : 0< D) :
    (∑ P ∈ monicIrredFinsetK K D, ((residueUnitCount P:ℝ))⁻¹) ≤ 2/(D:ℝ) := by
  classical
  have H := prime_multiple_error (K:=K) hD (n:=D) le_rfl (fun _ _ => (1:ℂ)) (by simp)
  have inner {P : K[X]} (hP : P ∈ monicIrredFinsetK K D) :
      (∑ F : MonicDegK K D, if P∣F.1 then (1:ℂ) else 0) = 1 := by
    rw [sum_boole]
    obtain ⟨hm,deg,_⟩ := mem_monicIrredFinsetK.mp hP
    rw [card_monicDegK_dvd hm deg.le,deg,Nat.sub_self,pow_zero,Nat.cast_one]
  rw [sum_congr rfl (fun P hP => by rw [inner hP,norm_one,one_div]),Nat.sub_self,pow_zero,mul_one] at H
  exact H

end SuperPolyChar2.Part48e

end Part48eTotientCofactors

