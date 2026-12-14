import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Auxiliary.FixedErrors
import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part019

/-!
Adapted from gfhdhytghd, HeathBrownArtinFixedBaseLimsup/FixedMixed.lean,
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/cafcb575bf3b60dc26f013841b6a3de2c7675ec9
SPDX-License-Identifier: Apache-2.0
Modified by Tazocin for this proof. Module paths and local namespaces
are separated so this supporting sieve can be checked from source.
-/

/-!
Adapted from logtrusoul's Dyadic2kLitHighModulusGhClosure, Parts 018–019,
ff8607e35d06ec684a7780f05b7d294d93a72f90 (Apache-2.0).
-/
noncomputable section
namespace HBFixedSieve
open Goldbach.Dyadic2k.HighModulus Finset Filter

/-- Coprimality to 30 already forces the oddness in the dyadic band. -/
private theorem artin_mix_band {Q : ℕ} (h : (artinBand Q).Nonempty) :
    artinBand Q = (Ico Q (2*Q)).filter (fun q => q.Coprime 30) := by
  have h' : (r4Band Q).Nonempty := h.mono (filter_subset _ _)
  rw [artinBand,r5_band_eq h']
  ext q
  rw [mem_filter,mem_filter,mem_filter]
  refine ⟨fun hq => ⟨hq.1.1,hq.2.symm⟩,?_⟩
  intro hq
  have ho : Odd q := Nat.coprime_two_right.mp
    (Nat.Coprime.of_dvd_right (by decide : 2 ∣ 30) hq.2)
  exact ⟨⟨hq.1,ho⟩,hq.2.symm⟩

def artinMixMask (M d e : ℕ) (A : ℕ → ℝ) (q : ℕ) (x y : ℕ × ℕ) :=
  if A x.1 = 0 then 0 else r5MaskMix 1 M x.1 d x.2 (30*e*y.1) q

private theorem artin_ite_sum (p : Prop) [Decidable p] (V : Finset (ℕ × ℕ)) (f : ℕ × ℕ → ℂ) :
    (if p then ∑ x ∈ V, f x else 0) = ∑ x ∈ V, if p then f x else 0 := by
  split <;> simp_all

theorem artin_mix_enlarge (H M N R q d e : ℕ) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) :
    (if q.Coprime 30 then
      r5Pairs H N R q d e A ell (fun x _ => r5Mixed 1 M (q*d) x) else 0) =
    r5Pairs H N R 1 d e A ell (artinMixMask M d e A q) := by
  let V := r4ZeroCoords H N R 1 d e
  have hV : r4ZeroCoords H N R q d e =
      V.filter (fun x => q.Coprime e ∧ q.Coprime x.1) := by
    ext x
    simp only [V,r4ZeroCoords,mem_filter,one_mul,Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_right,
      Nat.coprime_comm (n := x.1) (m := q)]
    tauto
  unfold r5Pairs
  rw [hV]
  simp only [sum_filter]
  simp only [artin_ite_sum]
  refine sum_congr rfl fun x hxV => ?_
  refine sum_congr rfl fun y _ => ?_
  have hh : q.Coprime (30*e*y.1) ∧ (q*d*x.2).Coprime x.1 ↔
      (q.Coprime 30 ∧ q.Coprime e ∧ q.Coprime x.1 ∧ q.Coprime y.1) ∧ (d*x.2).Coprime x.1 := by
    simp only [Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_right]
    tauto
  have hx : (d*x.2).Coprime x.1 := by
    have ht := (mem_filter.mp (show x ∈ V from hxV)).2.2.2
    rw [one_mul] at ht
    exact ht.symm
  unfold artinMixMask r5MaskMix
  by_cases ha : A x.1 = 0
  · simp [ha,r4ZeroTerm]
  · rw [ite_eq_right ha]
    by_cases h : q.Coprime (30*e*y.1) ∧ (q*d*x.2).Coprime x.1
    · obtain ⟨ho,he,hn,hb⟩ := (hh.mp h).1
      rw [ite_eq_left ho,ite_eq_left ⟨he,hn⟩,ite_eq_left ⟨he,hb⟩,ite_eq_left h]
    · rw [ite_eq_right h,mul_zero,ite_self]
      split
      · rename_i ho
        split
        · rename_i hn
          exact ite_eq_right (fun hb => h (hh.mpr ⟨⟨ho,hn.1,hn.2,hb.2⟩,hx⟩))
        · rfl
      · rfl

def artinMixFull (M Q d e : ℕ) (A : ℕ → ℝ) (x y : ℕ × ℕ) :=
  ∑ q ∈ Ico Q (2*Q), artinMixMask M d e A q x y

theorem artin_mix_pairs (H M N Q R d e : ℕ) (h : (artinBand Q).Nonempty) (A : ℕ → ℝ)
    (ell : ℕ → ℕ → ℂ) :
    (∑ q ∈ artinBand Q, r5Pairs H N R q d e A ell (fun x _ => r5Mixed 1 M (q*d) x)) =
    r5Pairs H N R 1 d e A ell (artinMixFull M Q d e A) := by
  rw [artin_mix_band h,sum_filter]
  simp_rw [artin_mix_enlarge]
  unfold r5Pairs artinMixFull
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => ?_
  split <;> simp [mul_sum]

theorem artin_mix_sum (H M N Q D R : ℕ) (h : (artinBand Q).Nonempty) (A : ℕ → ℝ)
    (ell : ℕ → ℕ → ℂ) :
    artinMixedCost H M N Q D R A ell =
    ∑ d ∈ artinDs H D, ∑ e ∈ r4Aux H N,
      (r5Pairs H N R 1 d e A ell (artinMixFull M Q d e A)).re := by
  unfold artinMixedCost HBFixedSieve.r5Sum
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [← artin_mix_pairs H M N Q R d e h A ell,Complex.re_sum]
  refine sum_congr rfl fun q _ => ?_
  split
  · rfl
  · rename_i hn
    rw [r5_pairs_aux_zero hn,Complex.zero_re]


/-- The fixed shift reduces the seminorm controlling the moving sum. -/
private theorem artin_profile_le {H M n : ℕ} (hH : 1 ≤ H) :
    r5C r5Fourier ((1:ℕ)/((M:ℝ)*n)) ≤ r5C r5Fourier ((H:ℝ)/((M:ℝ)*n)) := by
  unfold r5C
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) (apply_nonneg _ _))
  rw [abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hH) (by positivity)

private theorem artin_mix_mask_bound {H P M N Q D R d e : ℕ} {A B : ℕ → ℝ}
    {x y : ℕ × ℕ} {U : ℝ}
    (hp : R4Physical H P M N B A) (h : R5MixScale H M N Q D R U) (hH : 30 ≤ H)
    (hd : d ∈ r4Ds H D) (he : e ∈ r4Aux H N)
    (hx : x ∈ r4ZeroCoords H N R 1 d e) (hy : y ∈ r4ZeroCoords H N R 1 d e) :
    ‖∑ q ∈ Ico Q (2*Q), r5MaskMix 1 M x.1 d x.2 (30*e*y.1) q‖ ≤
      (M:ℝ)/((Q:ℝ)*(D:ℝ)^2*U) := by
  have hm := hp.short.trans hp.order
  have hm₀ : 0 < M := by omega
  have hmH := (Nat.le_mul_of_pos_right M h.bd.hN).trans hp.upper
  obtain ⟨hn,hr⟩ := mem_product.mp (mem_filter.mp hx).1
  have hn₀ := h.bd.hN.trans (mem_Ioc.mp hn).1
  have hd₀ := (mem_filter.mp (mem_filter.mp hd).1).2.1.pos
  have he₀ := r4_aux_pos he
  have heH := ((r4_zero_aux_mem he).2.trans h.aux).trans
    ((show N ≤ 2*N by omega).trans h.bd.hNH)
  have hyv := (mem_product.mp (mem_filter.mp hy).1).1
  have hvH := (mem_Ioc.mp hyv).2.trans h.bd.hNH
  have hv₀ := h.bd.hN.trans (mem_Ioc.mp hyv).1
  have ha₀ : 0 < 30*e*y.1 := by positivity
  have haH : 30*e*y.1 ≤ H^3 := (Nat.mul_le_mul (Nat.mul_le_mul hH heH) hvH).trans_eq (by ring)
  have hU : 0 < U := lt_of_lt_of_le (by norm_num : (0:ℝ) < 8) h.big
  have hq := h.qhigh.trans (mem_Ioc.mp hn).1.le
  refine (r5_mix_partial_bound (H := 1) hm₀ hn₀ h.bd.hQ (r4_zero_r_range hr).1 hd₀
    (by simp) (fun _ _ => by simp) ha₀ hq 8000
    (fun _ hq => h.x_bound hm₀ hd hr hq) (pow_pos hU 10)
    (show U^10 * U^610 ≤ U^620 by rw [← pow_add])).trans ?_
  refine (add_le_add (r5_mix_tail_num H M N Q D R x.2 U h hm₀ hmH hr)
    (le_trans ?_ (r5_mix_freq_num H M N Q D R x.1 d (30*e*y.1) U h hm₀ hmH hn hd ha₀ haH))).trans_eq (add_halves _)
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun t _ => ?_) (by positivity)
  have hw := r5_weil_nn x.1 t
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (artin_profile_le (by omega : 1 ≤ H)) (by norm_num))
      (sq_nonneg _)) (by unfold r5Prefix; positivity)

private def ArtinMixInput : Prop :=
  ∀ P : ℕ, ∀ᶠ k : ℕ in atTop, let H : ℕ := 2^k
    ∀ (M N : ℕ) (B A : ℕ → ℝ), R4Physical H P M N B A →
    ∀ Q D R : ℕ, R4Scale H (r4X H N) Q D R →
    ∀ d ∈ r4Ds H D, ∀ e ∈ r4Aux H N, ∀ x ∈ r4ZeroCoords H N R 1 d e,
    ∀ y ∈ r4ZeroCoords H N R 1 d e,
      ‖artinMixFull M Q d e A x y‖ ≤ (M:ℝ)/((Q:ℝ)*(D:ℝ)^2*(H:ℝ)^(1/10000:ℝ))

private theorem artin_mix_input : ArtinMixInput := by
  intro P
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [ht.eventually (r5_mix_scale P),ht.eventually_ge_atTop 30]
    with k hh hH H M N B A hp Q D R hq d hd e he x hx y hy
  by_cases ha : A x.1 = 0
  · simp only [artinMixFull,artinMixMask,ite_eq_left ha,sum_const_zero,norm_zero]
    positivity
  · simp only [artinMixFull,artinMixMask,ite_eq_right ha]
    exact artin_mix_mask_bound hp (hh M N Q D R B A hp hq) hH hd he hx hy

private theorem artin_mix_total {H P J M N Q D R : ℕ} {A B : ℕ → ℝ} {ell : ℕ → ℕ → ℂ}
    (hp : R4Physical H P M N B A) (hℓ : R4Lambda J D R H ell)
    (h : R5BadScale H N Q D R 0) (hEN : 2*r4ZeroE H N ≤ N)
    {C : ℝ} (hC : 0 ≤ C) (hf : ∀ d ∈ r4Ds H D, ∀ e ∈ r4Aux H N,
      ∀ x ∈ r4ZeroCoords H N R 1 d e, ∀ y ∈ r4ZeroCoords H N R 1 d e,
      ‖artinMixFull M Q d e A x y‖ ≤ C) :
    artinMixedCost H M N Q D R A ell ≤ C*D*N^2*(Real.log H)^r5MixPow J := by
  have hL := Real.log_natCast_nonneg H
  rcases (artinBand Q).eq_empty_or_nonempty with hq|hq
  · simp only [artinMixedCost,HBFixedSieve.r5Sum,hq,sum_empty]
    positivity
  rw [artin_mix_sum _ _ _ _ _ _ hq]
  let G (e : ℕ) := ∑ u ∈ range e, r5RowMass N A e u ^ 2
  let c := (Real.log H)^(2+2*r4ZeroLoss J)
  have hc : 0 ≤ c := by unfold c; positivity
  have hg (e : ℕ) : 0 ≤ G e := sum_nonneg fun _ _ => sq_nonneg _
  refine le_trans (b := C * (c * ∑ d ∈ r4Ds H D, (d.divisors.card:ℝ)^(2*J)) *
      (∑ e ∈ r4Aux H N, G e)) ?_ ?_
  · rw [mul_sum (a := c),mul_sum (a := C),sum_mul]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (filter_subset (Nat.Coprime 30) (r4Ds H D))
      (fun d _ _ => mul_nonneg (by positivity) (sum_nonneg fun e _ => hg e)))
    refine sum_le_sum fun d hd => ?_
    have hd := (mem_filter.mp hd).1
    rw [mul_sum]
    refine sum_le_sum fun e he => ?_
    exact (Complex.re_le_norm _).trans
      ((r5_pairs_le (r4_aux_pos he) H N R 1 d A ell _ hC (hf d hd e he)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (r5_lambda_l1_sq hℓ h.hR h.hRH hd h.hL) hC) (hg e)))
  · have hH : 0 < H := by have := h.hH; omega
    refine (mul_le_mul (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (h.d_moment J) hc) hC)
      (r5_aux_row_energy hp hH h.hL hEN) (sum_nonneg fun _ _ => hg _)
      (by positivity)).trans_eq ?_
    unfold c r5MixPow
    rw [pow_add (Real.log H) ((2+2*r4ZeroLoss J)+r4EnergyPow J) 530,
      pow_add (Real.log H) (2+2*r4ZeroLoss J) (r4EnergyPow J)]
    ring

theorem artin_mixed_bound : FixedBound artinMixedCost := by
  intro J P a
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hn := (tendsto_natCast_atTop_atTop (R := ℝ)).comp ht
  filter_upwards [artin_mix_input P,ht.eventually (r5_bad_scale 0),ht.eventually r5_energy_ranges,
    hn.eventually (abl_eventually_logPower_mul_le_rpow (r5MixPow J+a)
      (C := 1) (η := 1/10000) (by norm_num) (by norm_num))]
      with k hf hb hr hl H M N B A hp Q D R hs _ ell hℓ
  have h₀ : R5BadScale H N Q D R 0 := hb P M N Q D R B A hp hs
  have hEN := (hr P M N Q D R B A hp hs).1
  have hQ := hs.qpos
  have hD := hs.dpos
  have hL : 0 < Real.log H := zero_lt_two.trans_le h₀.hL
  change 1 * (Real.log H)^(r5MixPow J+a) ≤ (H:ℝ)^(1/10000:ℝ) at hl
  rw [one_mul,pow_add] at hl
  refine (artin_mix_total hp hℓ h₀ hEN (by positivity) (hf M N B A hp Q D R hs)).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity)
      (by positivity) (mul_le_mul_of_nonneg_left hl (by positivity))) (Nat.cast_nonneg _))
      (sq_nonneg _)) (by positivity)).trans_eq ?_
  unfold r4V0
  field_simp

end HBFixedSieve
