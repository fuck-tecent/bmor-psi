import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Auxiliary.FixedZeroVar

/-!
Adapted from gfhdhytghd, HeathBrownArtinFixedBaseLimsup/FixedZero.lean,
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/cafcb575bf3b60dc26f013841b6a3de2c7675ec9
SPDX-License-Identifier: Apache-2.0
Modified by Tazocin for this proof. Module paths and local namespaces
are separated so this supporting sieve can be checked from source.
-/

/-!
# The zero term for a residue class modulo 120

Adapted from logtrusoul's Dyadic2kLitHighModulusGhClosure, Part012
at ff8607e35d06ec684a7780f05b7d294d93a72f90 (Apache-2.0).

Use the original mean square estimate on moduli enlarged by a factor of
120. This costs half of the available power saving in the scale condition
and requires no change in the logarithmic budget.
-/

noncomputable section
namespace HBFixedSieve
open Finset Filter Goldbach.Dyadic2k.HighModulus

private theorem bdh_enlarged {Y H N B A r : ℕ} {a : ℕ → ℂ}
    (hy : 0 < Y) (hYN : ((Y*120:ℕ):ℝ) * (H:ℝ)^(1/2000000:ℝ) ≤ N)
    (hr : 0 < r) (hrH : r ≤ H)
    (hb : R4BDHAt H N 8 B A (1/2000000) a) :
    (∑ b ∈ Icc Y (8*Y), (b.divisors.card:ℝ)^B *
      hbClassVar (b*120) (Ioc N (2*N)) (hbMasked r a)) ≤
        (N:ℝ)^2/(Real.log H)^A := by
  let S := Icc (Y*120) (8*(Y*120))
  refine le_trans ?_ (hb (Y*120) r (by positivity) hYN hr hrH S (fun _ h => mem_Icc.mp h))
  refine sum_le_sum_of_injOn (fun b => b*120)
    (fun _ _ _ _ h => Nat.mul_right_cancel (by decide : 0 < 120) h) ?_ ?_ ?_
  · intro b h
    obtain ⟨c, hc, rfl⟩ := mem_image.mp h
    obtain ⟨hc₁, hc₂⟩ := mem_Icc.mp hc
    exact mem_Icc.mpr ⟨Nat.mul_le_mul_right 120 hc₁,
      (Nat.mul_le_mul_right 120 hc₂).trans_eq (Nat.mul_assoc _ _ _)⟩
  · intro b h
    have hpos : 0 < b := hy.trans_le (mem_Icc.mp h).1
    have hd := Nat.divisors_subset_of_dvd (show b*120 ≠ 0 by positivity) (Nat.dvd_mul_right b 120)
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast card_le_card hd) _)
      (r4_hb_variance_nonneg _ _ _)
  · exact fun _ _ _ => mul_nonneg (by positivity) (r4_hb_variance_nonneg _ _ _)

private def zeroTags (H N Q D : ℕ) :=
  artinBand Q ×ˢ artinDs H D ×ˢ r4Aux H N

private theorem zeroTags_sub (H N Q D : ℕ) :
    zeroTags H N Q D ⊆ r4ZeroTags H N Q D := by
  intro w hw
  obtain ⟨hq, hde⟩ := mem_product.mp hw
  obtain ⟨hd, he⟩ := mem_product.mp hde
  exact mem_product.mpr ⟨(mem_filter.mp hq).1, mem_product.mpr ⟨(mem_filter.mp hd).1, he⟩⟩

private theorem zeroTags_coprime {H N Q D : ℕ} (hE : 120 ≤ r4E H)
    {w : ℕ × ℕ × ℕ} (hw : w ∈ zeroTags H N Q D) :
    Nat.Coprime (ablTripleModulus w) 120 := by
  obtain ⟨hq, hde⟩ := mem_product.mp hw
  obtain ⟨hd, he⟩ := mem_product.mp hde
  have hqd : Nat.Coprime 30 (w.1 * w.2.1) :=
    (mem_filter.mp hq).2.mul_right (mem_filter.mp hd).2
  have hqd' := Nat.Coprime.of_dvd_left (by decide : 120 ∣ 30^3) (hqd.pow_left 3)
  apply hqd'.symm.mul_left
  unfold r4Aux at he
  split at he
  · rw [mem_singleton] at he
    rw [he]
    exact Nat.coprime_one_left _
  · obtain ⟨he, hp⟩ := mem_filter.mp he
    have hlt := lt_of_le_of_lt hE (mem_Ioc.mp he).1
    exact hp.coprime_iff_not_dvd.mpr fun h => hlt.not_ge (Nat.le_of_dvd (by decide) h)

private theorem zero_unweighted {J A H N Q D R j : ℕ} {ell : ℕ → ℕ → ℂ} {F : ℕ → ℝ}
    (hℓ : R4Lambda J D R H ell) (hr : 0 < R) (hrH : 2*R ≤ H)
    (hy : 0 < Q*D*r4ZeroE H N) (hE : 120 ≤ r4E H)
    (hYN : ((Q*D*r4ZeroE H N*120:ℕ):ℝ)*(H:ℝ)^(1/2000000:ℝ) ≤ N)
    (hb : R4BDHAt H N 8 (2*J+2) (r4ZeroBudget J A) (1/2000000) (fun n => (F n : ℂ)))
    (hj : j < 120) (hjc : Nat.Coprime j 120) :
    (∑ w ∈ zeroTags H N Q D, hbClassVar (ablTripleModulus w) (Ioc N (2*N))
      (r4ZeroU H R ell (fun n => (onClass j F n : ℂ)) w.1 w.2.1 w.2.2)) ≤
      4*(1+Real.log H)^r4ZeroLoss J * ((N:ℝ)^2/(Real.log H)^r4ZeroBudget J A) := by
  let a := fun n => (onClass j F n : ℂ)
  let T := zeroTags H N Q D
  let V := r4Rs H R
  let C := 2*(1+Real.log H)^r4ZeroLoss J/R
  let f (r b : ℕ) := hbClassVar (b*120) (Ioc N (2*N)) (hbMasked r (fun n => (F n : ℂ)))
  let W (w : ℕ × ℕ × ℕ) := (w.2.1.divisors.card:ℝ)^(2*J)
  let Z := (N:ℝ)^2/(Real.log H)^r4ZeroBudget J A
  have hL := Real.log_natCast_nonneg H
  have hZ : 0 ≤ Z := by unfold Z; positivity
  have hC : 0 ≤ C := by unfold C; positivity
  have hsub : T ⊆ r4ZeroTags H N Q D := zeroTags_sub H N Q D
  have h₁ (w : ℕ × ℕ × ℕ) (hw : w ∈ T) :
      hbClassVar (ablTripleModulus w) (Ioc N (2*N)) (r4ZeroU H R ell a w.1 w.2.1 w.2.2) ≤
      C * ∑ r ∈ V, W w*f r (ablTripleModulus w) := by
    have hd := (mem_product.mp (mem_product.mp (hsub hw)).2).1
    have h₀ : 0 < w.1*w.2.1*w.2.2 := hy.trans_le (r4_zero_band (hsub hw)).1
    refine (r4_zero_cauchy (H := H) (R := R) h₀ _ ell a).trans ?_
    rw [← mul_sum,← mul_assoc]
    refine mul_le_mul (r4_lambda_mass hℓ hr hrH hd) ?_
      (sum_nonneg fun _ _ => r4_hb_variance_nonneg _ _ _) (by unfold W; positivity)
    exact sum_le_sum fun r _ => masked_variance_onClass h₀ (zeroTags_coprime hE hw) hj hjc _ r F
  have h₂ (r : ℕ) (hr' : r ∈ V) : (∑ w ∈ T, W w*f r (ablTripleModulus w)) ≤ Z := by
    obtain ⟨hp,_,hR⟩ := r4_zero_r_range hr'
    refine (r4_zero_representations hy T (K := 8) (fun _ h => r4_zero_band (hsub h))
      (2*J) (f r) (fun _ => r4_hb_variance_nonneg _ _ _)).trans ?_
    exact bdh_enlarged hy hYN hp (hR.trans hrH) hb
  have hc : (V.card:ℝ) ≤ 2*(R:ℝ) := by
    have hk := card_le_card (r4_zero_r_sub H R)
    rw [Nat.card_Ioc,Nat.sub_zero] at hk
    exact_mod_cast hk
  refine (sum_le_sum h₁).trans ?_
  rw [← mul_sum,sum_comm]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum h₂) hC).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc hZ) hC).trans_eq ?_
  change 2*(1+Real.log H)^r4ZeroLoss J/R*(2*R*Z) = 4*(1+Real.log H)^r4ZeroLoss J*Z
  field_simp
  ring

private theorem zero_sum_finite {J A H N Q D R j : ℕ} {ell : ℕ → ℕ → ℂ} {F : ℕ → ℝ}
    (hL : 2 ≤ Real.log H) (hq : 0 < Q) (hd : 0 < D)
    (hℓ : R4Lambda J D R H ell) (hr : 0 < R) (hrH : 2*R ≤ H)
    (hE : 120 ≤ r4E H) (hYN : ((Q*D*r4ZeroE H N*120:ℕ):ℝ)*(H:ℝ)^(1/2000000:ℝ) ≤ N)
    (hb : R4BDHAt H N 8 (2*J+2) (r4ZeroBudget J A) (1/2000000) (fun n => (F n : ℂ)))
    (hj : j < 120) (hjc : Nat.Coprime j 120) :
    artinZeroSum H N Q D R ell (fun n => (onClass j F n : ℂ)) ≤ (N:ℝ)^2 / ((Q:ℝ)*D*(Real.log H)^A) := by
  let a := fun n => (onClass j F n : ℂ)
  let Z (q d e : ℕ) := hbClassVar (q*d*e) (Ioc N (2*N)) (r4ZeroU H R ell a q d e)
  have hZ (q d e : ℕ) : 0 ≤ Z q d e := r4_hb_variance_nonneg _ _ _
  have hH : 0 < H := by omega
  have he := r4_zero_e_pos hH N
  have hu := zero_unweighted hℓ hr hrH (by positivity) hE hYN hb hj hjc
  have hp : 0 < Real.log H := by linarith
  have hv : artinZeroSum H N Q D R ell a ≤
      (∑ w ∈ zeroTags H N Q D, Z w.1 w.2.1 w.2.2)/((Q:ℝ)*D) := by
    simp only [zeroTags,sum_product,sum_div,artinZeroSum,HBFixedSieve.r5Sum]
    refine sum_le_sum fun q hq' => sum_le_sum fun d hd' => ?_
    have hq₁ := (mem_Ico.mp (mem_filter.mp (mem_filter.mp hq').1).1).1
    have hd₁ := (mem_Ico.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp hd').1).1).1).1
    have hqd : (Q:ℝ)*D ≤ (q:ℝ)*d := by exact_mod_cast Nat.mul_le_mul hq₁ hd₁
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (filter_subset (fun e => (q*d).Coprime e) (r4Aux H N))
      (fun e _ _ => div_nonneg (hZ q d e) (by positivity)))
    exact sum_le_sum fun e _ => div_le_div_of_nonneg_left (hZ _ _ _) (by positivity) hqd
  refine hv.trans ((div_le_div_of_nonneg_right hu (by positivity)).trans ?_)
  have hL₂ : 1+Real.log H ≤ (Real.log H)^2 := by nlinarith
  have h₁ : 4*(1+Real.log H)^r4ZeroLoss J ≤ (Real.log H)^(3+2*r4ZeroLoss J) := by
    rw [pow_add,pow_mul (Real.log H)]
    exact mul_le_mul (by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hL 3])
      (pow_le_pow_left₀ (by positivity) hL₂ _) (by positivity) (by positivity)
  refine (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right h₁ (by positivity)) (by positivity)).trans_eq ?_
  rw [r4ZeroBudget, Nat.add_assoc A 3, pow_add (Real.log H) A]
  field_simp

theorem artin_zero_sum :
    ∀ᶠ H : ℕ in atTop, ∀ (J A P M N Q D R : ℕ) (B F : ℕ → ℝ),
      R4Physical H P M N B F → R4Scale H (r4X H N) Q D R →
      ∀ ell : ℕ → ℕ → ℂ, R4Lambda J D R H ell →
      R4BDHAt H N 8 (2*J+2) (r4ZeroBudget J A) (1/2000000) (fun n => (F n : ℂ)) →
      ∀ j : ℕ, j < 120 → Nat.Coprime j 120 →
      artinZeroSum H N Q D R ell (fun n => (onClass j F n : ℂ)) ≤
        (N:ℝ)^2 / ((Q:ℝ)*D*(Real.log H)^A) := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have hmargin := (tendsto_rpow_atTop (show (0:ℝ) < 1/2000000 by norm_num)).comp ht
  filter_upwards [r4_zero_scales, (Real.tendsto_log_atTop.comp ht).eventually_ge_atTop 2,
    r4_E_large.eventually_ge_atTop 120, hmargin.eventually_ge_atTop 120,
    ht.eventually_gt_atTop 0] with H hs hl hE hu hH J A P M N Q D R B F hp hx ell hℓ hb j hj hjc
  have hn := hp.short
  obtain ⟨hy,hr⟩ := hs N Q D R (by omega) hp.exponent hx
  refine zero_sum_finite hl hx.qpos hx.dpos hℓ hx.rpos hr hE ?_ hb hj hjc
  change (120:ℝ) ≤ (H:ℝ)^(1/2000000:ℝ) at hu
  change (0:ℝ) < (H:ℝ) at hH
  refine le_trans ?_ hy
  rw [Nat.cast_mul, Nat.cast_ofNat, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  refine (mul_le_mul_of_nonneg_right hu (by positivity)).trans_eq ?_
  rw [← Real.rpow_add hH]
  norm_num

end HBFixedSieve
