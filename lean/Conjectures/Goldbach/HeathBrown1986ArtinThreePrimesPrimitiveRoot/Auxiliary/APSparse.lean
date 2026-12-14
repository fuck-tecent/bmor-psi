import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Auxiliary.APDefs

/-!
Adapted from gfhdhytghd, HeathBrownArtinFixedBaseLimsup/APSparse.lean,
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/cafcb575bf3b60dc26f013841b6a3de2c7675ec9
SPDX-License-Identifier: Apache-2.0
Modified by Tazocin for this proof. Module paths and local namespaces
are separated so this supporting sieve can be checked from source.
-/

/-!
# Sparse exceptional sets in the progression

Adapted from logtrusoul's Dyadic2kLitHighModulusGhClosure, Parts 007–009,
revision ff8607e35d06ec684a7780f05b7d294d93a72f90 (Apache-2.0).
In the progression n = 53 modulo 120, the first kernel term only sees
divisors of n − 1. Extend this shift to n = 1 by sending it to H so that
it remains injective with positive values on the summation interval.
-/

noncomputable section
namespace HBFixedSieve
open ArithmeticFunction Finset Filter Goldbach.Dyadic2k.HighModulus

open private Goldbach.Dyadic2k.HighModulus.r3_absMass_divisorPower_totient_sum
  Goldbach.Dyadic2k.HighModulus.r3_sparse_moment Goldbach.Dyadic2k.HighModulus.r3_dom
  from Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part007
open private Goldbach.Dyadic2k.HighModulus.r3_limit_aux
  from Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part008

private def apShift (H n : ℕ) := if n = 1 then H else n - 1

private theorem ap_kernel_bound {H n : ℕ} (hn : n < H) {S : Finset ℕ}
    (hs : S ⊆ Ioc 0 H) {c : ℕ → ℝ} {J : ℕ}
    (hc : ∀ r ∈ S, |c r| ≤ (J+1:ℝ) * (r.divisors.card : ℝ)^J) :
    |∑ r ∈ S, c r * apKernel H r n| ≤
      (J+1:ℝ) * ((((apShift H n).divisors.card:ℝ) ^ (J+1)) + (1+Real.log H)^(2*2^J)) := by
  by_cases h : n % 120 = 53
  case neg =>
    have hl := Real.log_nonneg (by exact_mod_cast (show 1 ≤ H by omega) : (1 : ℝ) ≤ H)
    simp only [apKernel, h, false_and, ↓reduceIte, mul_zero, sum_const_zero, abs_zero]
    positivity
  have hn1 : 1 < n := by omega
  rw [apShift, show (if n = 1 then H else n-1) = n-1 by split <;> omega]
  let f (r : ℕ) : ℝ := (r.divisors.card : ℝ)^J
  let U := S.filter fun r => n % r = 1 % r
  have hU : U ⊆ (n-1).divisors := by
    intro r hr
    exact Nat.mem_divisors.mpr ⟨(Nat.modEq_iff_dvd' hn1.le).mp (mem_filter.mp hr).2.symm, by omega⟩
  have ha : ∑ r ∈ U, f r ≤ ((n-1).divisors.card : ℝ)^(J+1) := by
    calc
      _ ≤ ∑ _ ∈ (n-1).divisors, ((n-1).divisors.card : ℝ)^J := by
        apply (sum_le_sum_of_subset_of_nonneg hU (f := f) (fun _ _ _ => by unfold f; positivity)).trans
        refine sum_le_sum fun r hr => pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ _
        exact_mod_cast card_le_card (Nat.divisors_subset_of_dvd (by omega : n - 1 ≠ 0)
          (Nat.dvd_of_mem_divisors hr))
      _ = _ := by rw [sum_const, nsmul_eq_mul, pow_succ', mul_comm]
  have hb : ∑ r ∈ S, f r / (r.totient:ℝ) ≤ (1+Real.log H)^(2*2^J) :=
    (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by unfold f; positivity)).trans
      (Goldbach.Dyadic2k.HighModulus.r3_absMass_divisorPower_totient_sum (by omega) J)
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ r ∈ S, (J+1:ℝ) * ((if n % r = 1 % r then f r else 0) + f r / r.totient) := by
      refine sum_le_sum fun r hr => ?_
      rw [abs_mul]
      have ht : |apKernel H r n| ≤
          (if n % r = 1 % r then (1:ℝ) else 0) + (r.totient:ℝ)⁻¹ := by
        have hak : |apKernel H r n| ≤ |hbKernel 1 r n| := by
          unfold apKernel
          split
          · exact le_rfl
          · exact abs_zero.le.trans (abs_nonneg _)
        apply hak.trans
        unfold hbKernel
        apply (abs_sub _ _).trans
        split_ifs <;> simp [abs_of_nonneg, inv_nonneg]
      apply (mul_le_mul (hc r hr) ht (abs_nonneg _) (by positivity)).trans_eq
      dsimp only [f]
      rw [mul_assoc, mul_add, mul_ite, mul_one, mul_zero, div_eq_mul_inv]
    _ ≤ _ := by
      rw [← mul_sum, sum_add_distrib, ← sum_filter]
      exact mul_le_mul_of_nonneg_left (add_le_add ha hb) (by positivity)

theorem ap_sparse_finite {H : ℕ} (hH : 0 < H) {S V : Finset ℕ}
    (hs : S ⊆ Ioc 0 H) (hv : V ⊆ Ico 1 H) {c f : ℕ → ℝ} {J b : ℕ} {M : ℝ}
    (hc : ∀ r ∈ S, |c r| ≤ (J+1:ℝ)*(r.divisors.card : ℝ)^J)
    (hM : 0 ≤ M) (hf : ∀ n ∈ V, |f n| ≤ M*(n.divisors.card:ℝ)^b) :
    |weightedError S c (fun r => ∑ n ∈ V, f n * apKernel H r n)| ≤
      4*(J+1:ℝ)*M*Real.sqrt ((V.card:ℝ)*H)*(1+Real.log H)^r3Loss J b := by
  let Z := 1 + Real.log H
  let N := b+(J+1)
  let B := 2*2^J
  let F (n : ℕ) : ℝ := (n.divisors.card:ℝ)^N
  have hz : 1 ≤ Z := le_add_of_nonneg_right (Real.log_nonneg (by exact_mod_cast hH))
  have hz₀ := zero_lt_one.trans_le hz
  have hv' (n : ℕ) (hn : n ∈ V) : 1 ≤ n ∧ n < H := mem_Ico.mp (hv hn)
  have hi : Set.InjOn (apShift H) V := by
    intro n hn m hm he
    have := hv' n hn
    have := hv' m hm
    dsimp only [apShift] at he
    split_ifs at he <;> omega
  have hu := Goldbach.Dyadic2k.HighModulus.r3_sparse_moment hH V id (Set.injOn_id _) (fun n hn => by
    obtain ⟨h,h'⟩ := hv' n hn; exact mem_Ioc.mpr ⟨h,h'.le⟩) N
  have hw := Goldbach.Dyadic2k.HighModulus.r3_sparse_moment hH V (apShift H) hi (fun n hn => by
    obtain ⟨h,h'⟩ := hv' n hn
    unfold apShift
    split <;> exact mem_Ioc.mpr ⟨by omega, by omega⟩) N
  have he : weightedError S c (fun r => ∑ n ∈ V, f n * apKernel H r n) =
      ∑ n ∈ V, f n * ∑ r ∈ S, c r * apKernel H r n := by
    simp only [weightedError,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun n _ => sum_congr rfl fun r _ => by ring
  rw [he]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ n ∈ V, 2*(J+1:ℝ)*M*Z^B*(F n+F (apShift H n)) := by
      refine sum_le_sum fun n hn => ?_
      obtain ⟨h,h'⟩ := hv' n hn
      rw [abs_mul]
      apply (mul_le_mul (hf _ hn) (ap_kernel_bound h' hs hc) (abs_nonneg _) (by positivity)).trans
      have hn0 : 0 < apShift H n := by unfold apShift; split <;> omega
      have hh := Goldbach.Dyadic2k.HighModulus.r3_dom (r3_tau_one h) (r3_tau_one hn0)
        (one_le_pow₀ hz (n := B)) b (J+1)
      change M*(_^b)*((J+1:ℝ)*(_^(J+1) + Z^B)) ≤ _
      dsimp only [F,N]
      linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ M*(J+1:ℝ) by positivity)]
    _ ≤ 2*(J+1:ℝ)*M*Z^B * (Real.sqrt ((V.card:ℝ)*H)*Z^(2^(N*2)) +
          Real.sqrt ((V.card:ℝ)*H)*Z^(2^(N*2))) := by
      rw [← mul_sum, sum_add_distrib]
      exact mul_le_mul_of_nonneg_left (add_le_add hu hw) (by positivity)
    _ = _ := by unfold r3Loss; rw [pow_add]; dsimp only [Z,B,N]; ring

theorem ap_sparse_saving (J b : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ H : ℕ in atTop, ∀ (S V : Finset ℕ) (c f : ℕ → ℝ),
      S ⊆ Ioc 0 H → V ⊆ Ico 1 H →
      (∀ r ∈ S, |c r| ≤ (J+1:ℝ)*(r.divisors.card : ℝ)^J) →
      (∀ n ∈ V, |f n| ≤ (2*Real.log H)*(n.divisors.card:ℝ)^b) →
      (V.card:ℝ) ≤ 4*(H:ℝ)/(Real.log H)^r3Power J b →
      |weightedError S c (fun r => ∑ n ∈ V, f n * apKernel H r n)| ≤
        ε * ((H:ℝ)/Real.log H) := by
  have ht := Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)
  filter_upwards [eventually_gt_atTop 0, ht.eventually_ge_atTop 1,
    ht.eventually_ge_atTop (16*(J+1:ℝ)*2^r3Loss J b / ε)] with H hH h1 h2 S V c f hs hv hc hf hcard
  have hl : 1 ≤ Real.log H := h1
  exact (ap_sparse_finite hH hs hv hc (by have := zero_lt_one.trans_le hl; positivity) hf).trans
    (Goldbach.Dyadic2k.HighModulus.r3_limit_aux (by positivity) hl (by positivity) he J (r3Loss J b) hcard h2)

theorem ap_eventually_transfer (J b : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ H : ℕ in atTop, ∀ (S : Finset ℕ) (c : ℕ → ℝ)
      (A B : ArithmeticFunction ℝ) (f : ℕ → ℝ),
      S ⊆ Ioc 0 H → (∀ r ∈ S, |c r| ≤ (J+1:ℝ)*(r.divisors.card : ℝ)^J) →
      r3Near H (Real.log H) b A B → r3Valid H (r3Power J b) b B f →
      |weightedError S c (fun r => apCentered H r A) - weightedError S c (apSum H f)| ≤
        ε * ((H:ℝ)/Real.log H) := by
  classical
  let P := r3Power J b
  filter_upwards [ap_sparse_saving J b he, r3_drop_card P] with H h hdrop S c A B f hs hc hn hf
  obtain ⟨hfb,E,hE,hgood⟩ := hf
  let I := (Ico 1 H).filter Odd
  let V := I.filter (fun n => A n ≠ f n)
  have hvi : V ⊆ Ico 1 H := (filter_subset _ _).trans (filter_subset _ _)
  have hv : V ⊆ r3Drop H P ∪ E := by
    intro n ha
    obtain ⟨hi,hne⟩ := mem_filter.mp ha
    by_cases he' : n ∈ E
    · exact mem_union_right _ he'
    refine mem_union_left _ (mem_filter.mpr ⟨hi,fun hcore => hne ?_⟩)
    obtain ⟨hi,ho⟩ := mem_filter.mp hi
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp hi
    exact ((hn.2 n (mem_Ioc.mpr ⟨h₁,h₂.le⟩)).2.2 hcore.2.2).trans
      (hgood n hi ho hcore he').symm
  have hcard : (V.card:ℝ) ≤ 4*(H:ℝ) / (Real.log H)^P := by
    have hh : (V.card:ℝ) ≤ ((r3Drop H P).card:ℝ) + E.card := by
      exact_mod_cast (card_le_card hv).trans (card_union_le _ _)
    exact hh.trans ((add_le_add hdrop hE).trans_eq (by unfold P; ring))
  let g (n : ℕ) := A n - f n
  have hg (n : ℕ) (ha : n ∈ V) : |g n| ≤ (2*Real.log H)*(n.divisors.card:ℝ)^b := by
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp (hvi ha)
    exact (abs_sub _ _).trans ((add_le_add (hn.2 n (mem_Ioc.mpr ⟨h₁,h₂.le⟩)).1
      (hfb n (hvi ha))).trans_eq (by ring))
  have hw : weightedError S c (fun r => apCentered H r A) - weightedError S c (apSum H f) =
      weightedError S c (fun r => ∑ n ∈ V, g n * apKernel H r n) := by
    unfold weightedError
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun r _ => ?_
    dsimp only [apCentered,apSum]
    rw [← mul_sub, ← sum_sub_distrib]
    congr 1
    simp only [← sub_mul]
    exact (sum_subset (show V ⊆ I from filter_subset _ _) (fun n hi hv' => by
      have he' : A n = f n := by by_contra hne; exact hv' (mem_filter.mpr ⟨hi,hne⟩)
      simp [he'])).symm
  rw [hw]
  exact h S V c g hs hvi hc hg hcard

theorem ap_of_reduced {b : ℕ} {A B : ℕ → ArithmeticFunction ℝ}
    (hn : ∀ {H : ℕ}, 0 < H → r3Near H (Real.log H) b (A H) (B H))
    (h : APReduced b B) : APSaving (fun H r => apCentered H r (A H)) := by
  intro hg J ε he
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [h hg J _ (half_pos he),ht.eventually (ap_eventually_transfer J b (half_pos he))]
    with k hk htr c hc
  obtain ⟨f,hf,hw⟩ := hk
  have h₁ := htr _ c _ _ f (r3_moduli_le k) (fun r hr => hc.1 r ((hb_modulus_ranges k).2.2 hr))
    (hn (by positivity)) hf
  have h₂ := hw c hc.2
  have hsum := (abs_sub_le (weightedError (highModuliAbove (49999/100000) k) c
    (fun r => apCentered (2^k) r (A (2^k))))
    (weightedError (highModuliAbove (49999/100000) k) c (apSum (2^k) f)) 0)
  rw [sub_zero,sub_zero] at hsum
  exact hsum.trans ((add_le_add h₁ h₂).trans_eq (by unfold scale; ring))

end HBFixedSieve
