import Mathlib
import Conjectures.Cuts.Refuteb0c9f28357eaf37b88334106
import Conjectures.Goldbach.KcOmegaMertensSmooth.MertensB
import Conjectures.Goldbach.KcOmegaSatheShift.Spec
import Conjectures.Goldbach.KcOmegaSatheShift.TailTyp
import Conjectures.Goldbach.PostgrhRudnevIncidenceAndSumProduct.FordPrimeWindows
import Conjectures.Goldbach.KcOmegaSatheShift.Prop118TypeIGrh
import Conjectures.Goldbach.KcOmegaSatheShift.Prop118

/-!
# Large prime divisors of shifted primes

The Goldfeld estimates in the Erdős 456 development control prime moduli up to
the square root of the endpoint. For the interval from the square root to
the power 677/1000, we use the marked progression estimate of
Karalis–Cleveland, Proposition 11.8. Clipping its cofactor weight forces a
prime divisor above the power 3/4. A harmonic mass bound for the surviving
cofactors supplies a positive proportion of such shifted primes. Subtracting
their contribution and the small-prime contribution bounds the middle interval.
The final logarithmic-weight argument follows Baker and Harman, section 7.
-/

namespace FouvryCofactors

noncomputable section

open Finset Filter KcSatheShift
open scoped Classical

private def chain (k : ℕ) := (range k).image (fun j : ℕ => 3 * j + 1)

private theorem chain_mem {k B : ℕ} (hB : 3 * k ≤ B) : chain k ∈ chains k B := by
  apply mem_filter.mpr
  refine ⟨mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
  · intro j hj
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
    have := mem_range.mp hi
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  · unfold chain
    rw [card_image_of_injective _ (by intro i j h; change 3 * i + 1 = 3 * j + 1 at h; omega), card_range]
  · intro i hi j hj hij
    obtain ⟨a, _, rfl⟩ := mem_image.mp hi
    obtain ⟨b, _, rfl⟩ := mem_image.mp hj
    omega

private theorem chain_exclusions (k B : ℕ) : ZJ B (chain k) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro n hn
  obtain ⟨hI, hall, j, hj, hnj⟩ := mem_filter.mp hn
  have hn1 := (mem_Icc.mp hI).1
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
  have hik := mem_range.mp hi
  let a := (n - 1) / 3
  have ha : a < k := by dsimp [a]; omega
  have hentry : 3 * a + 1 ∈ chain k := mem_image.mpr ⟨a, mem_range.mpr ha, rfl⟩
  have h := hall _ hentry
  dsimp [a] at h
  omega

private def harmonicSum (D : ℕ) : ℝ := ∑ m ∈ Icc 1 D, (1 : ℝ) / m

private theorem harmonic_multiples (D r : ℕ) (hr : 0 < r) :
    ∑ m ∈ (Icc 1 D).filter (fun m => r ∣ m), (1 : ℝ) / m ≤ (1 / r : ℝ) * harmonicSum D := by
  let S := (Icc 1 D).filter (fun m => r ∣ m)
  let T := S.image (fun m => m / r)
  have hinj : Set.InjOn (fun m => m / r) (S : Set ℕ) := by
    intro a ha b hb hab
    have ha' := Nat.div_mul_cancel (mem_filter.mp ha).2
    have hb' := Nat.div_mul_cancel (mem_filter.mp hb).2
    exact ha'.symm.trans ((congrArg (fun x => x * r) hab).trans hb')
  have hsub : T ⊆ Icc 1 D := by
    intro n hn
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hn
    obtain ⟨hI, hd⟩ := mem_filter.mp hm
    obtain ⟨hm1, hmD⟩ := mem_Icc.mp hI
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hm1 hd) hr, (Nat.div_le_self ..).trans hmD⟩
  calc
    _ = ∑ m ∈ S, (1 / r : ℝ) * (1 / ((m / r : ℕ) : ℝ)) := by
      apply sum_congr rfl
      intro m hm
      have heq : ((m / r : ℕ) : ℝ) * (r : ℝ) = (m : ℝ) := by
        exact_mod_cast Nat.div_mul_cancel (mem_filter.mp hm).2
      rw [← heq]
      ring
    _ = (1 / r : ℝ) * ∑ n ∈ T, (1 : ℝ) / n := by
      rw [mul_sum, sum_image hinj]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)) (by positivity)

private def hits (R : Finset ℕ) (d : ℕ) : ℕ := (R.filter (fun q => q ∣ d)).card

private theorem average_hits (D : ℕ) (R : Finset ℕ) (hR : ∀ q ∈ R, 0 < q) :
    ∑ m ∈ Icc 1 D, (hits R m : ℝ) / m ≤
      (∑ q ∈ R, (1 : ℝ) / q) * harmonicSum D := by
  calc
    _ = ∑ m ∈ Icc 1 D, ∑ q ∈ R, if q ∣ m then (1 : ℝ) / m else 0 := by
      apply sum_congr rfl
      intro m _
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      simp only [hits, div_eq_mul_inv, one_mul]
    _ = ∑ q ∈ R, ∑ m ∈ (Icc 1 D).filter (fun m => q ∣ m), (1 : ℝ) / m := by
      rw [sum_comm]
      simp only [sum_filter]
    _ ≤ ∑ q ∈ R, (1 / q : ℝ) * harmonicSum D :=
      sum_le_sum fun q hq => harmonic_multiples D q (hR q hq)
    _ = _ := (sum_mul ..).symm

private theorem harmonic_few_hits (D H : ℕ) {R : Finset ℕ} (hR : ∀ q ∈ R, 0 < q)
    (hH : 2 * (∑ q ∈ R, (1 : ℝ) / q) ≤ H) (hpos : 0 < H) :
    harmonicSum D / 2 ≤ ∑ m ∈ (Icc 1 D).filter (fun m => hits R m ≤ H), (1 : ℝ) / m := by
  let S := Icc 1 D
  let bad := S.filter (fun m => ¬ hits R m ≤ H)
  have hsum : (H : ℝ) * ∑ m ∈ bad, (1 : ℝ) / m ≤ ∑ m ∈ S, (hits R m : ℝ) / m := by
    rw [mul_sum]
    refine (sum_le_sum (g := fun m : ℕ => (hits R m : ℝ) / m) ?_).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => by positivity))
    intro m hm
    have hi : H ≤ hits R m := Nat.le_of_lt (lt_of_not_ge (mem_filter.mp hm).2)
    simpa only [div_eq_mul_inv, one_mul] using
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi : (H : ℝ) ≤ hits R m)
        (inv_nonneg.mpr (Nat.cast_nonneg m) : (0 : ℝ) ≤ (m : ℝ)⁻¹)
  have htotal : 0 ≤ harmonicSum D := by unfold harmonicSum; positivity
  have hupper := (hsum.trans (average_hits D R hR)).trans
    (mul_le_mul_of_nonneg_right (show ∑ q ∈ R, (1 : ℝ) / q ≤ H / 2 by linarith) htotal)
  have hHpos : (0 : ℝ) < H := by exact_mod_cast hpos
  have hbad : ∑ m ∈ bad, (1 : ℝ) / m ≤ harmonicSum D / 2 :=
    (le_of_mul_le_mul_left (by linarith only [hupper] :
      (H : ℝ) * (∑ m ∈ bad, (1 : ℝ) / m) ≤ H * (harmonicSum D / 2)) hHpos)
  have heq := sum_filter_add_sum_filter_not S (fun m => hits R m ≤ H) (fun m : ℕ => (1 : ℝ) / m)
  change _ + (∑ m ∈ bad, (1 : ℝ) / m) = harmonicSum D at heq
  linarith

private theorem mark_disjoint {L : ℝ} (hL : 0 ≤ L) {i j : ℕ} (hij : i ≠ j) :
    Disjoint (markP L 1 i) (markP L 1 j) := by
  apply disjoint_left.mpr
  intro p hi hj
  obtain ⟨_, _, hli, hui, _⟩ := mem_filter.mp hi
  obtain ⟨_, _, hlj, huj, _⟩ := mem_filter.mp hj
  have hmono (m n : ℕ) (h : m ≤ n) :
      Real.exp (((2 : ℕ) ^ m : ℝ) * L) ≤ Real.exp (((2 : ℕ) ^ n : ℝ) * L) := by
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_right _ hL
    exact_mod_cast pow_le_pow_right₀ (by norm_num : 1 ≤ (2 : ℕ)) h
  rcases lt_or_gt_of_ne hij with h | h
  · exact (not_lt_of_ge (hui.trans (hmono i (j-1) (by omega)))) hlj
  · exact (not_lt_of_ge (huj.trans (hmono j (i-1) (by omega)))) hli

private theorem mark_mass :
    ∀ᶠ X : ℕ in atTop, ∀ i : ℕ, 1 ≤ i →
      Real.log 2 / 2 ≤ ∑ p ∈ markP (lam0Of X) 1 i, (1 : ℝ) / p ∧
      ∑ p ∈ markP (lam0Of X) 1 i, (1 : ℝ) / p ≤ 2 * Real.log 2 := by
  have hlog : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have herror : Tendsto Mertens.E₂p atTop (nhds 0) := (Asymptotics.isLittleO_one_iff ℝ).mp Mertens.E₂p.bound'
  obtain ⟨U, hU⟩ := (Metric.tendsto_atTop.mp herror) (Real.log 2 / 4) (by positivity)
  have hscale : Tendsto (fun X : ℕ => lam0Of X) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : 0 < (1 / 10 : ℝ))).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [hscale.eventually (eventually_ge_atTop 1),
    (Real.tendsto_exp_atTop.comp hscale).eventually (eventually_ge_atTop U)] with X hL hu
  intro i hi
  let a : ℝ := ((2 : ℕ) ^ (i - 1) : ℝ) * lam0Of X
  have ha : 0 < a := mul_pos (by positivity) (by linarith)
  have hs : lam0Of X ≤ a := le_mul_of_one_le_left (by linarith)
    (by exact_mod_cast Nat.one_le_two_pow (n := i - 1))
  have hlow : U ≤ Real.exp a := hu.trans (Real.exp_le_exp.mpr hs)
  have hhigh : Real.exp a ≤ Real.exp (2 * a) := Real.exp_le_exp.mpr (by linarith)
  have e₁ := hU (Real.exp a) hlow
  have e₂ := hU (Real.exp (2 * a)) (hlow.trans hhigh)
  rw [Real.dist_eq, sub_zero, abs_lt] at e₁ e₂
  have hpow : (((2 : ℕ) ^ i : ℝ) * lam0Of X) = 2 * a := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    simp only [a, Nat.succ_sub_one, pow_succ, Nat.cast_ofNat]
    ring
  have hset : markP (lam0Of X) 1 i =
      (range (⌊Real.exp (2 * a)⌋₊ + 1)).filter
        (fun p : ℕ => p.Prime ∧ Real.exp a < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp (2 * a)) := by
    ext p
    simp only [markP, hpow, mem_filter]
    constructor
    · rintro ⟨h, hp, l, u, _⟩; exact ⟨h, hp, l, u⟩
    · rintro ⟨h, hp, l, u⟩
      exact ⟨h, hp, l, u, fun hd => hp.not_dvd_one ((Int.natCast_dvd.mp hd) : p ∣ (1 : ℤ).natAbs)⟩
  rw [hset, ← KcSatheShift.Tail.sum_inv_primes_Ioc (Real.exp a) (Real.exp (2 * a)) (Real.exp_pos _).le hhigh,
    Mertens.sum_prime_div_eq, Mertens.sum_prime_div_eq, Real.log_exp, Real.log_exp,
    Real.log_mul (by norm_num) ha.ne']
  constructor <;> linarith

private theorem mass_of_products {L : ℝ} {J : Finset ℕ} (hL : 0 ≤ L) :
    ∑ a ∈ AJ L 1 J, (1 : ℝ) / a = ∏ i : J, ∑ p ∈ markP L 1 i, (1 : ℝ) / p := by
  let F := Fintype.piFinset (fun i : J => markP L 1 i)
  have hinj : Set.InjOn (fun f : J → ℕ => ∏ i, f i) (F : Set (J → ℕ)) := by
    intro f hf g hg h
    funext j
    have hf' := Fintype.mem_piFinset.mp hf
    have hg' := Fintype.mem_piFinset.mp hg
    have hp : (f j).Prime := (mem_filter.mp (hf' j)).2.1
    change (∏ i, f i) = ∏ i, g i at h
    have hd : f j ∣ ∏ i, g i := by rw [← h]; exact Finset.dvd_prod_of_mem f (mem_univ j)
    obtain ⟨i, _, hdiv⟩ := (hp.prime.dvd_finsetProd_iff g).mp hd
    have hfg := (Nat.prime_dvd_prime_iff_eq hp (mem_filter.mp (hg' i)).2.1).mp hdiv
    have hji : j = i := by
      by_contra hn
      exact disjoint_left.mp (mark_disjoint hL (fun he => hn (Subtype.ext he)))
        (hf' j) (hfg ▸ hg' i)
    subst i
    exact hfg
  unfold AJ
  rw [sum_image hinj, prod_univ_sum]
  apply sum_congr rfl
  intro f _
  simp only [Nat.cast_prod, one_div, prod_inv_distrib]

private def scale (X : ℕ) : ℝ := (X : ℝ) ^ (1 / 16 : ℝ)

private theorem scale_pow (X n : ℕ) : scale X ^ n = (X : ℝ) ^ ((n : ℝ) / 16) := by
  unfold scale
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg X)]
  congr 1
  ring

private theorem pplus_le {n : ℕ} (hn : 1 ≤ n) : Pplus n ≤ n := by
  unfold Pplus
  split
  · exact Nat.le_of_dvd hn (Nat.dvd_of_mem_primeFactors (max'_mem ..))
  · exact hn

private theorem lower_piLam :
    ∃ R : ℝ, 2 ≤ R ∧ ∀ (X e : ℕ), 4 ≤ X → 1 ≤ e →
      (R ≤ X / (4 * (e : ℝ))) → ((e : ℝ) ≤ X / (4 * (e : ℝ))) →
      ((X : ℝ) ^ (1 / 8 : ℝ) ≤ X / (4 * (e : ℝ))) →
      (X : ℝ) / ((e : ℝ) * (8 * Real.log X)) ≤ (piLam (1 / 8) (1 / 4) 1 X e : ℝ) := by
  obtain ⟨R, hR, hford⟩ := Conjectures.Goldbach.Ford.eventually_dyadic_primes_lower
  refine ⟨R, hR, ?_⟩
  intro X e hX he hy he' hpw
  let y := (X : ℝ) / (4 * (e : ℝ))
  have hx : (4 : ℝ) ≤ X := by exact_mod_cast hX
  have he1 : (1 : ℝ) ≤ e := by exact_mod_cast he
  have he0 : (0 : ℝ) < e := by linarith
  have hypos : 0 < y := div_pos (by linarith) (by positivity)
  have hlog : 0 < Real.log (X : ℝ) := Real.log_pos (by linarith)
  have heq : y * (4 * (e : ℝ)) = X := div_mul_cancel₀ _ (by positivity)
  have h2y : 2 * y ≤ X := by nlinarith [mul_nonneg hypos.le (sub_nonneg.mpr he1)]
  have hcard : (Conjectures.Goldbach.Ford.dyadicPrimes y).card ≤ piLam (1 / 8) (1 / 4) 1 X e := by
    apply card_le_card
    intro q hq
    obtain ⟨hqp, hl, hu⟩ := (Conjectures.Goldbach.Ford.mem_dyadicPrimes hypos.le).mp hq
    have hqX : q ≤ X := by exact_mod_cast hu.trans h2y
    have hmul₁ := mul_le_mul_of_nonneg_left hl.le he0.le
    have hmul₂ := mul_le_mul_of_nonneg_left hu he0.le
    apply mem_filter.mpr
    refine ⟨mem_range.mpr (by omega), hqp, ?_, ?_, hpw.trans_lt hl, ?_⟩
    · push_cast; nlinarith
    · push_cast; nlinarith
    · exact (pplus_le he).trans (by exact_mod_cast (le_trans he' hl.le))
  have hcount := hford y hy
  have hupper := mul_le_mul (Nat.cast_le.mpr hcard : ((Conjectures.Goldbach.Ford.dyadicPrimes y).card : ℝ) ≤ _)
    (Real.log_le_log (by positivity) h2y)
    (Real.log_nonneg (by have : 2 ≤ y := hR.trans hy; linarith)) (Nat.cast_nonneg _)
  have hmain := hcount.trans hupper
  apply (div_le_iff₀ (mul_pos he0 (by positivity))).mpr
  calc
    (X : ℝ) = (8 * (e : ℝ)) * (y / 2) := by linarith only [heq]
    _ ≤ _ := mul_le_mul_of_nonneg_left hmain (by positivity : 0 ≤ 8 * (e : ℝ))
    _ = _ := by ring

private theorem small_cofactor_size {X e : ℕ} (hZ : 4 ≤ scale X)
    (he : (e : ℝ) ≤ 2 * scale X ^ 2) :
    4 * (e : ℝ) * scale X ^ 12 ≤ X ∧ (e : ℝ) ≤ scale X ^ 12 := by
  let z := scale X
  have hz : 4 ≤ z := hZ
  have hz0 : 0 ≤ z := by linarith
  have hz2 : 8 ≤ z ^ 2 := by nlinarith [sq_nonneg (z - 4)]
  have hz10 : 2 ≤ z ^ 10 := by
    have h' : z ≤ z ^ 10 := by simpa only [pow_one] using
      (pow_le_pow_right₀ (by linarith : 1 ≤ z) (show 1 ≤ 10 by decide))
    linarith
  have hx : z ^ 16 = X := by rw [show z ^ 16 = _ from scale_pow X 16]; norm_num
  constructor
  · calc
      _ ≤ 4 * (2 * z ^ 2) * z ^ 12 := by gcongr
      _ = 8 * z ^ 14 := by ring
      _ ≤ z ^ 2 * z ^ 14 := mul_le_mul_of_nonneg_right hz2 (by positivity)
      _ = z ^ 16 := by ring
      _ = _ := hx
  · calc
      _ ≤ 2 * z ^ 2 := he
      _ ≤ z ^ 10 * z ^ 2 := mul_le_mul_of_nonneg_right hz10 (by positivity)
      _ = _ := by change _ = z ^ 12; ring

private theorem chain_card (k : ℕ) : (chain k).card = k :=
  (mem_powersetCard.mp (mem_filter.mp (chain_mem (k := k) (B := 3 * k) le_rfl)).1).2

private theorem chain_index {k j : ℕ} (hj : j ∈ chain k) : 1 ≤ j ∧ j ≤ 3 * k :=
  mem_Icc.mp ((chains_sub (chain_mem (k := k) (B := 3 * k) le_rfl)).1 hj)

private def allMarks (X k : ℕ) : Finset ℕ := (chain k).biUnion (markP (lam0Of X) 1)

private theorem mark_prime {X k q : ℕ} (hq : q ∈ allMarks X k) : q.Prime := by
  obtain ⟨j, _, hj⟩ := mem_biUnion.mp hq
  exact ((mem_markP _ _ _ _).mp hj).1

private theorem cofactor_mark_le {X k j m : ℕ} (hj : j ∈ chain k) :
    omegaI (lam0Of X) 1 j (2 * m) ≤ hits (allMarks X k) m + 1 := by
  unfold omegaI
  refine (card_le_card (t := insert 2 ((allMarks X k).filter (fun q => q ∣ m))) ?_).trans
    (card_insert_le ..)
  intro p hp
  obtain ⟨_, hpr, hlo, hhi, hcop, hdvd⟩ := mem_filter.mp hp
  rcases hpr.dvd_mul.mp hdvd with h2 | hm
  · exact mem_insert.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hpr Nat.prime_two).mp h2))
  · exact mem_insert.mpr (Or.inr (mem_filter.mpr
      ⟨mem_biUnion.mpr ⟨j, hj, (mem_markP _ _ _ _).mpr ⟨hpr, hlo, hhi, hcop⟩⟩, hm⟩))

private theorem g_lower {X k m H : ℕ} (hm : hits (allMarks X k) m ≤ H) :
    (1 / ((H : ℝ) + 2)) ^ k ≤ gJ (lam0Of X) 1 (BOf X) (chain k) (2 * m) := by
  unfold gJ
  rw [chain_exclusions, prod_empty, one_mul]
  have hc : (1 / ((H : ℝ) + 2)) ^ k = ∏ _j ∈ chain k, (1 / ((H : ℝ) + 2)) := by
    rw [prod_const, chain_card]
  rw [hc]
  apply Finset.prod_le_prod₀
  · intro _ _; positivity
  · intro j hj
    apply one_div_le_one_div_of_le (by positivity)
    have h := cofactor_mark_le (X := X) (m := m) hj
    exact_mod_cast (show omegaI (lam0Of X) 1 j (2 * m) + 1 ≤ H + 2 by omega)

private theorem all_mass_bounds (k : ℕ) :
    ∀ᶠ X : ℕ in atTop,
      (Real.log 2 / 2) ^ k ≤ ∑ a ∈ AJ (lam0Of X) 1 (chain k), (1 : ℝ) / a ∧
      ∑ p ∈ allMarks X k, (1 : ℝ) / p ≤ 2 * (k : ℝ) := by
  have hscale : Tendsto (fun X : ℕ => lam0Of X) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : 0 < (1 / 10 : ℝ))).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [mark_mass, hscale.eventually (eventually_ge_atTop 0)] with X hmass hL
  constructor
  · have hc : (Real.log 2 / 2) ^ k = ∏ _j : chain k, (Real.log 2 / 2) := by
      rw [prod_const, card_univ, Fintype.card_coe, chain_card]
    rw [mass_of_products hL, hc]
    apply Finset.prod_le_prod₀
    · intro _ _; positivity
    · intro j _; exact (hmass j (chain_index j.prop).1).1
  · unfold allMarks
    rw [sum_biUnion fun i _ j _ h => mark_disjoint hL h]
    calc
      _ ≤ ∑ _j ∈ chain k, (2 : ℝ) := sum_le_sum fun j hj =>
        (hmass j (chain_index hj).1).2.trans (by linarith [Real.log_two_lt_d9])
      _ = _ := by rw [sum_const, chain_card, nsmul_eq_mul, mul_comm]

private theorem marked_sizes (k : ℕ) : ∀ᶠ X : ℕ in atTop,
    ∀ a ∈ AJ (lam0Of X) 1 (chain k), (a : ℝ) ≤ scale X := by
  let C : ℝ := (k : ℝ) * (2 : ℝ) ^ (3*k)
  have hscale : Tendsto (fun X : ℕ => lam0Of X) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : 0 < (1 / 10 : ℝ))).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop 2, hscale.eventually (eventually_ge_atTop (max 1 (16 * C)))]
    with X hX hL
  intro a ha
  obtain ⟨f, hf, rfl⟩ := mem_image.mp ha
  have hx : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hl : 1 ≤ lam0Of X := (le_max_left ..).trans hL
  have hC : 16 * C ≤ lam0Of X := (le_max_right ..).trans hL
  have hpow : lam0Of X ^ 10 = Real.log X := by
    unfold lam0Of
    rw [← Real.rpow_mul_natCast (Real.log_nonneg hx)]
    norm_num
  have hL10 : lam0Of X ^ 2 ≤ lam0Of X ^ 10 :=
    pow_le_pow_right₀ hl (by decide)
  have hbound : C * lam0Of X ≤ Real.log X * (1 / 16) := by
    nlinarith [mul_le_mul_of_nonneg_right hC (by linarith : 0 ≤ lam0Of X)]
  have hprod : ∀ j : chain k, (f j : ℝ) ≤ Real.exp ((2 : ℝ) ^ (3*k) * lam0Of X) := by
    intro j
    have h := ((mem_markP _ _ _ _).mp (Fintype.mem_piFinset.mp hf j)).2.2.1
    refine h.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ (by linarith)))
    push_cast
    exact pow_le_pow_right₀ (by norm_num) (chain_index j.prop).2
  push_cast
  calc
    _ ≤ ∏ _j : chain k, Real.exp ((2 : ℝ) ^ (3*k) * lam0Of X) :=
      Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun j _ => hprod j)
    _ = Real.exp (C * lam0Of X) := by
      rw [prod_const, card_univ, Fintype.card_coe, chain_card, ← Real.exp_nat_mul]
      dsimp [C]; congr 1; ring
    _ ≤ _ := by
      rw [scale, Real.rpow_def_of_pos (by linarith : 0 < (X : ℝ))]
      exact Real.exp_le_exp.mpr hbound

private def clipped (X k d : ℕ) : ℝ :=
  if d ≤ 2 * ⌊scale X⌋₊ then gJ (lam0Of X) 1 (BOf X) (chain k) d else 0

private theorem clipped_bounds (X k d : ℕ) : 0 ≤ clipped X k d ∧
    clipped X k d ≤ gJ (lam0Of X) 1 (BOf X) (chain k) d := by
  unfold clipped
  by_cases h : d ≤ 2 * ⌊scale X⌋₊
  · rw [ite_eq_left h]; exact ⟨gJ_nonneg .., le_rfl⟩
  · rw [ite_eq_right h]; exact ⟨le_rfl, gJ_nonneg ..⟩

private def marked (X k n : ℕ) : ℝ :=
  ∑ a ∈ (AJ (lam0Of X) 1 (chain k)).filter (fun a => a ∣ n),
    cLam (1 / 8) X (clipped X k) (n / a)

private theorem marked_le_one {X k n : ℕ} (hk : 1 ≤ k) (hB : 3*k ≤ BOf X)
    (hn : 1 ≤ n) (hL : 1 ≤ lam0Of X) (hx : 1 ≤ (X : ℝ) ^ (1 / 8 : ℝ))
    (hmarks : MarksBelow (1/8) (lam0Of X) X (BOf X)) : marked X k n ≤ 1 := by
  let J := chain k
  let L := lam0Of X
  let B := BOf X
  have hJ : J ∈ chains k B := chain_mem hB
  have hh (m : ℕ) : cLam (1/8) X (clipped X k) m ≤ gJ L 1 B J m := by
    unfold cLam
    split_ifs with hq
    · have hmem := Pplus_mem m _ hx hq
      obtain ⟨hp, hd, hm⟩ := Nat.mem_primeFactors.mp hmem
      have hdpos : m / Pplus m ≠ 0 :=
        (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hd) hp.pos).ne'
      have heq := gJ_mul L 1 B k J hJ (m / Pplus m) (Pplus m) hp
        (fun i hi hi' => (hmarks i hi hi').trans hq) hdpos
      rw [Nat.div_mul_cancel hd] at heq
      rw [heq]
      exact (clipped_bounds ..).2
    · exact gJ_nonneg ..
  let term (J' : Finset ℕ) : ℝ :=
    ∑ a ∈ (AJ L 1 J').filter (fun a => a ∣ n), gJ L 1 B J' (n / a)
  have hcp := ((Conjectures.Goldbach.KcOmegaChainPattern 1 L B k (by norm_num) hL hk
    (by dsimp [B]; omega)) n hn).2.2.2
  calc
    marked X k n ≤ term J := sum_le_sum (fun a _ => hh (n / a))
    _ ≤ ∑ J' ∈ chains k B, term J' := single_le_sum
      (f := term) (fun J' _ => sum_nonneg (fun a _ => gJ_nonneg ..)) hJ
    _ ≤ 1 := hcp

private def hasWitness (X : ℕ) (t : ℝ) (p : ℕ) : Prop :=
  ∃ q : ℕ, q.Prime ∧ q ∣ p - 1 ∧ (X : ℝ) ^ t < (q : ℝ)

private theorem marked_support {X k p : ℕ} (hp : p ∈ primesI (1 / 4) X)
    (hZ : 8 ≤ scale X)
    (hA : ∀ a ∈ AJ (lam0Of X) 1 (chain k), (a : ℝ) ≤ scale X)
    (h : marked X k (p - 1) ≠ 0) : hasWitness X (3 / 4) p := by
  obtain ⟨a, ha, hterm⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨haA, had⟩ := mem_filter.mp ha
  let m := (p - 1) / a
  let q := Pplus m
  let d := m / q
  change (if (X : ℝ) ^ (1 / 8 : ℝ) < (q : ℝ) then clipped X k d else 0) ≠ 0 at hterm
  have hx1 : (1 : ℝ) ≤ X := by
    obtain ⟨hX, hprime, _⟩ := mem_filter.mp hp
    have hpx := mem_range.mp hX
    have := hprime.two_le
    exact_mod_cast (show 1 ≤ X by omega)
  have hcut : (X : ℝ) ^ (1 / 8 : ℝ) < (q : ℝ) := by
    by_contra hnot
    exact hterm (ite_eq_right hnot)
  have hsel : clipped X k d ≠ 0 := by
    simpa only [ite_eq_left hcut] using hterm
  have hdD : d ≤ 2 * ⌊scale X⌋₊ := by
    by_contra hnot
    exact hsel (ite_eq_right hnot)
  have hq := Pplus_mem m _ (Real.one_le_rpow hx1 (by norm_num : 0 ≤ (1/8:ℝ))) hcut
  obtain ⟨hqp, hqd, _⟩ := Nat.mem_primeFactors.mp hq
  have hprod : (a * d) * q = p - 1 := by
    rw [mul_assoc, Nat.div_mul_cancel hqd, Nat.mul_div_cancel' had]
  have hqdiv : q ∣ p - 1 := hprod ▸ dvd_mul_left q (a*d)
  refine ⟨q, hqp, hqdiv, ?_⟩
  obtain ⟨_, hprime, hpcentral⟩ := mem_filter.mp hp
  have hz0 : 0 ≤ scale X := by linarith
  have hd' : (d : ℝ) ≤ 2 * scale X :=
    (by exact_mod_cast hdD : (d : ℝ) ≤ 2 * (⌊scale X⌋₊ : ℝ)).trans
      (mul_le_mul_of_nonneg_left (Nat.floor_le hz0) (by norm_num))
  have he : ((a * d : ℕ) : ℝ) ≤ 2 * scale X ^ 2 := by
    push_cast
    exact (mul_le_mul (hA a haA) hd' (Nat.cast_nonneg _) hz0).trans_eq (by ring)
  have hp1 : 1 ≤ p := hprime.one_le
  have hshift : (a * d : ℕ) * (q : ℝ) = (p : ℝ) - 1 := by
    rw [← Nat.cast_mul, hprod, Nat.cast_sub hp1, Nat.cast_one]
  have hxpow : scale X ^ 16 = X := by rw [scale_pow]; norm_num
  have hlarge : 8 * ((a*d : ℕ) : ℝ) * scale X ^ 12 < X := by
    calc
      _ ≤ 8 * (2 * scale X ^ 2) * scale X ^ 12 := by gcongr
      _ = 16 * scale X ^ 14 := by ring
      _ < scale X ^ 2 * scale X ^ 14 := mul_lt_mul_of_pos_right (by nlinarith [sq_nonneg (scale X-8)]) (by positivity)
      _ = _ := by rw [← hxpow]; ring
  have hx8 : (8 : ℝ) ≤ X := by
    rw [← hxpow]
    exact hZ.trans (by simpa only [pow_one] using pow_le_pow_right₀ (by linarith : 1 ≤ scale X) (by decide : 1 ≤ 16))
  have hqbig : scale X ^ 12 < (q : ℝ) := by
    by_contra! hbad
    have hb := mul_le_mul_of_nonneg_left hbad (Nat.cast_nonneg (a * d) : (0 : ℝ) ≤ (a*d : ℕ))
    linarith only [hlarge, hshift, hb, hpcentral, hx8]
  calc
    (X : ℝ) ^ (3/4:ℝ) = scale X ^ 12 := by rw [scale_pow]; norm_num
    _ < _ := hqbig

private theorem scale_tendsto : Tendsto scale atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : 0 < (1 / 16 : ℝ))).comp tendsto_natCast_atTop_atTop

private theorem piLam_small : ∀ᶠ X : ℕ in atTop, ∀ e : ℕ, 1 ≤ e → (e : ℝ) ≤ 2 * scale X ^ 2 →
    (X : ℝ) / ((e : ℝ) * (8 * Real.log X)) ≤ (piLam (1 / 8) (1 / 4) 1 X e : ℝ) := by
  obtain ⟨R, _, hR⟩ := lower_piLam
  filter_upwards [eventually_ge_atTop 4, scale_tendsto.eventually (eventually_ge_atTop (max 8 R))]
    with X hX hZ
  intro e he hei
  have hz : 8 ≤ scale X := (le_max_left ..).trans hZ
  have hsize := small_cofactor_size (by linarith : 4 ≤ scale X) hei
  have heR : (0 : ℝ) < e := by exact_mod_cast he
  have hquot : scale X ^ 12 ≤ X / (4 * (e : ℝ)) :=
    (le_div_iff₀ (by positivity)).mpr (by linarith only [hsize.1])
  apply hR X e hX he
  · refine ((le_max_right ..).trans hZ).trans ((le_trans ?_ hquot) : scale X ≤ _)
    simpa only [pow_one] using pow_le_pow_right₀ (by linarith : 1 ≤ scale X) (by decide : 1 ≤ 12)
  · exact hsize.2.trans hquot
  · have hf : scale X ^ 2 = (X : ℝ) ^ (1/8 : ℝ) := by rw [scale_pow]; norm_num
    rw [← hf]
    exact (pow_le_pow_right₀ (by linarith : 1 ≤ scale X) (by decide : 2 ≤ 12)).trans hquot

private theorem singular_bounds (e : ℕ) : 0 ≤ Sbe 1 e ∧ (Even e → Sb 1 ≤ Sbe 1 e) := by
  have hfactor : 1 ≤ rhoFn e := by
    apply one_le_prod₀
    intro p hp
    have hp' : (2 : ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2
    rw [le_div_iff₀ (by linarith)]; linarith
  have hs := Sb_pos 1
  have hl : Sb 1 ≤ Sb 1 * rhoFn e := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hfactor hs.le
  constructor
  · unfold Sbe
    split_ifs
    · exact hs.le.trans hl
    · exact le_rfl
  · rintro ⟨m, hm⟩
    have hcop : Nat.Coprime e (1 : ℤ).natAbs := by simp
    have hev : Even ((1 : ℤ) * e) := ⟨(m : ℤ), by rw [hm]; push_cast; ring⟩
    rw [Sbe, ite_eq_left ⟨hcop, hev⟩]
    exact hl

private def good (X k H : ℕ) : Finset ℕ :=
  (Icc 1 ⌊scale X⌋₊).filter (fun m => hits (allMarks X k) m ≤ H)

private theorem good_mass {X k H : ℕ} (hpos : 0 < X) (hH : 0 < H)
    (hmark : 2 * (∑ p ∈ allMarks X k, (1 : ℝ) / p) ≤ H) :
    Real.log X / 32 ≤ ∑ m ∈ good X k H, (1 : ℝ) / m := by
  have hx : (0 : ℝ) < X := by exact_mod_cast hpos
  have hz : 0 ≤ scale X := Real.rpow_nonneg hx.le _
  have hf : Real.log (scale X) ≤ harmonicSum ⌊scale X⌋₊ := by
    simpa only [harmonicSum, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv,
      Rat.cast_natCast, one_div] using log_le_harmonic_floor (scale X) hz
  have hlog : Real.log (scale X) = (1/16 : ℝ) * Real.log X := Real.log_rpow hx _
  have hhalf := harmonic_few_hits ⌊scale X⌋₊ H
    (R := allMarks X k) (fun q hq => (mark_prime hq).pos) hmark hH
  change harmonicSum ⌊scale X⌋₊ / 2 ≤ _ at hhalf
  exact (show Real.log X / 32 ≤ harmonicSum ⌊scale X⌋₊ / 2 by linarith).trans hhalf

private theorem rhs_lower {X k H : ℕ} (hX : 4 ≤ X) (hz : 8 ≤ scale X)
    (hA : ∀ a ∈ AJ (lam0Of X) 1 (chain k), (a : ℝ) ≤ scale X)
    (hcounts : ∀ e : ℕ, 1 ≤ e → (e : ℝ) ≤ 2 * scale X ^ 2 →
      (X : ℝ) / ((e : ℝ) * (8 * Real.log X)) ≤ (piLam (1/8) (1/4) 1 X e : ℝ)) :
    ((1 / ((H : ℝ)+2)) ^ k * Sb 1 * X / (16 * Real.log X)) *
      (∑ a ∈ AJ (lam0Of X) 1 (chain k), (1 : ℝ) / a) *
      (∑ m ∈ good X k H, (1 : ℝ) / m) ≤
      rhs118 (1/8) (1/4) 1 X (AJ (lam0Of X) 1 (chain k)) (clipped X k) := by
  let A := AJ (lam0Of X) 1 (chain k)
  let G := good X k H
  let W : ℝ := (1 / ((H : ℝ)+2)) ^ k
  let K : ℝ := W * Sb 1 * X / (16 * Real.log X)
  let term (a d : ℕ) : ℝ :=
    clipped X k d * Sbe 1 (a*d) * (piLam (1/8) (1/4) 1 X (a*d) : ℝ)
  have hzpos : 0 ≤ scale X := by linarith
  have hx : (1 : ℝ) < X := by exact_mod_cast (show 1 < X by omega)
  have hlog := Real.log_pos hx
  have hD : 2 * ⌊scale X⌋₊ ≤ X := by
    have hxpow : scale X ^ 16 = X := by rw [scale_pow]; norm_num
    have hpow : scale X ^ 2 ≤ scale X ^ 16 := pow_le_pow_right₀ (by linarith) (by decide)
    have hi := Nat.floor_le hzpos
    exact_mod_cast (show 2 * (⌊scale X⌋₊ : ℝ) ≤ X by nlinarith [sq_nonneg (scale X - 2)] )
  have hpoint (a : ℕ) (ha : a ∈ A) (m : ℕ) (hm : m ∈ G) :
      K * (1 / (a : ℝ)) * (1 / (m : ℝ)) ≤ term a (2*m) := by
    obtain ⟨hI, hh⟩ := mem_filter.mp hm
    obtain ⟨hm1, hmD⟩ := mem_Icc.mp hI
    have ha1 := AJ_pos ha
    have he : 1 ≤ a * (2*m) := Nat.mul_pos ha1 (by omega)
    have hmz : (m : ℝ) ≤ scale X :=
      (by exact_mod_cast hmD : (m : ℝ) ≤ ⌊scale X⌋₊).trans (Nat.floor_le hzpos)
    have hes : ((a * (2*m) : ℕ) : ℝ) ≤ 2 * scale X ^ 2 := by
      push_cast
      calc
        _ ≤ scale X * (2 * scale X) := by gcongr; exact hA a ha
        _ = _ := by ring
    have hclip : W ≤ clipped X k (2*m) := by
      rw [clipped, ite_eq_left (Nat.mul_le_mul_left 2 hmD)]; exact g_lower hh
    have hs : Sb 1 ≤ Sbe 1 (a * (2*m)) :=
      (singular_bounds _).2 ⟨a*m, by ring⟩
    have hnn : 0 ≤ W * Sb 1 := mul_nonneg (by dsimp [W]; positivity) (Sb_nonneg 1)
    calc
      _ = (W * Sb 1) * ((X : ℝ) / (((a * (2*m) : ℕ) : ℝ) * (8 * Real.log X))) := by
        dsimp [K]; push_cast; ring
      _ ≤ _ := mul_le_mul (mul_le_mul hclip hs (Sb_nonneg 1) (clipped_bounds ..).1)
        (hcounts _ he hes) (by positivity) (mul_nonneg (clipped_bounds ..).1 (singular_bounds _).1)
  have hsub : G.image (fun m => 2*m) ⊆ Icc 1 (X + (1 : ℤ).natAbs) := by
    intro d hd
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hd
    have hmI := mem_Icc.mp (mem_filter.mp hm).1
    exact mem_Icc.mpr ⟨by omega,
      (Nat.mul_le_mul_left 2 hmI.2).trans (hD.trans (Nat.le_add_right ..))⟩
  have hsum (a : ℕ) (ha : a ∈ A) : ∑ m ∈ G, K * (1/(a : ℝ)) * (1/(m : ℝ)) ≤
      ∑ d ∈ Icc 1 (X + (1 : ℤ).natAbs), term a d := by
    refine (sum_le_sum (hpoint a ha)).trans ?_
    calc
      _ = ∑ d ∈ G.image (fun m => 2*m), term a d := by
        rw [sum_image]; intro m _ n _ h; dsimp only at h; omega
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ =>
        mul_nonneg (mul_nonneg (clipped_bounds ..).1 (singular_bounds _).1) (Nat.cast_nonneg _))
  calc
    _ = ∑ a ∈ A, ∑ m ∈ G, K * (1 / (a : ℝ)) * (1 / (m : ℝ)) := by
      simp only [← mul_sum, ← sum_mul]; rfl
    _ ≤ _ := sum_le_sum hsum

def largeSet (X : ℕ) : Finset ℕ :=
  (Icc 2 X).filter (fun p => p.Prime ∧ ∃ q : ℕ, q.Prime ∧ q ∣ p - 1 ∧ (X : ℝ) ^ (3 / 4 : ℝ) < (q : ℝ))

private theorem lhs_upper {k X : ℕ} (hk : 1 ≤ k) (hB : 3*k ≤ BOf X)
    (hZ : 8 ≤ scale X) (hL : 1 ≤ lam0Of X)
    (hx : 1 ≤ (X : ℝ) ^ (1/8:ℝ)) (hxR : 1 ≤ (X : ℝ))
    (hmarks : MarksBelow (1/8) (lam0Of X) X (BOf X))
    (hA : ∀ a ∈ AJ (lam0Of X) 1 (chain k), (a : ℝ) ≤ scale X) :
    lhs118 (1/8) (1/4) 1 X (AJ (lam0Of X) 1 (chain k)) (clipped X k) ≤
      ((largeSet X).card : ℝ) * Real.log X := by
  let P := primesI (1/4) X
  have hshift (p : ℕ) (hp : p ∈ P) : shiftNat 1 p = p - 1 := by
    have h1 := (mem_filter.mp hp).2.1.one_le
    unfold shiftNat
    rw [show (p : ℤ) - 1 = ((p-1 : ℕ) : ℤ) by omega, Int.natAbs_natCast]
  have hsub : P.filter (hasWitness X (3/4)) ⊆ largeSet X := by
    intro p hp
    obtain ⟨hm, hw⟩ := mem_filter.mp hp
    obtain ⟨hR, hpr, _⟩ := mem_filter.mp hm
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hpr.two_le, Nat.lt_succ_iff.mp (mem_range.mp hR)⟩, hpr, hw⟩
  calc
    _ = ∑ p ∈ P, Real.log (p : ℝ) * marked X k (p-1) :=
      sum_congr rfl (fun p hp => by rw [← hshift p hp]; rfl)
    _ ≤ ∑ p ∈ P, if hasWitness X (3/4) p then Real.log X else 0 := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hR, hpr, _⟩ := mem_filter.mp hp
      by_cases hw : hasWitness X (3/4) p
      · rw [ite_eq_left hw]
        have hpos := Real.log_nonneg (by exact_mod_cast hpr.one_le : 1 ≤ (p : ℝ))
        have hn : 1 ≤ p - 1 := by have := hpr.two_le; omega
        calc
          _ ≤ Real.log (p : ℝ) * 1 := mul_le_mul_of_nonneg_left
            (marked_le_one hk hB hn hL hx hmarks) hpos
          _ ≤ _ := by
            rw [mul_one]
            exact Real.log_le_log (by exact_mod_cast hpr.pos)
              (by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hR))
      · have hzero : marked X k (p-1) = 0 := by
          by_contra hne
          exact hw (marked_support hp hZ hA hne)
        rw [ite_eq_right hw, hzero, mul_zero]
    _ = ((P.filter (hasWitness X (3/4))).card : ℝ) * Real.log X := by
      rw [← sum_filter, sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hsub)) (Real.log_nonneg hxR)

theorem densityOfMarkedProgressions (hprop : Prop118Stmt) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop, c * ((X : ℝ) / Real.log X) ≤ ((largeSet X).card : ℝ) := by
  obtain ⟨k, hk, hap⟩ := hprop 1 (by norm_num)
  obtain ⟨C, hC, X₀, hcomp⟩ := hap 1 (by norm_num) (1/4) (by norm_num) (by norm_num)
    (1/8) (by norm_num) le_rfl
  let H := 4*k+1
  let w : ℝ := (1 / ((H : ℝ)+2)) ^ k
  let mass : ℝ := (Real.log 2 / 2) ^ k
  let K := w * Sb 1 * mass / 512
  have hw : 0 < w := by dsimp [w]; positivity
  have hm : 0 < mass := pow_pos (by positivity) _
  have hK : 0 < K := div_pos (mul_pos (mul_pos hw (Sb_pos 1)) hm) (by norm_num)
  refine ⟨K/2, by positivity, ?_⟩
  obtain ⟨Xb, hxb⟩ := KcSatheShift.Tail.Vblk_tp_lower 1 (by norm_num) k hk
  have hlogtop := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 4, eventually_ge_atTop Xb, eventually_ge_atTop X₀,
    hlogtop.eventually (eventually_ge_atTop (max 81 (2*C/K))),
    scale_tendsto.eventually (eventually_ge_atTop 8), all_mass_bounds k, marked_sizes k, piLam_small]
    with X hX hXb hX₀ hL hZ hmasses hsize hpi
  have hx : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hx1 : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hlog : 0 < Real.log (X : ℝ) := lt_of_lt_of_le (by norm_num : (0:ℝ)<81) ((le_max_left ..).trans hL)
  have hlog81 : 81 ≤ Real.log (X : ℝ) := (le_max_left ..).trans hL
  obtain ⟨hL0, hkB, _⟩ := hxb X hXb
  have hB : 3 * k ≤ BOf X := by omega
  have hcoeff : ∀ d, |clipped X k d| ≤ 1 := fun d => by
    rw [abs_of_nonneg (clipped_bounds ..).1]
    exact (clipped_bounds ..).2.trans (gJ_le_one ..)
  have hAP := hcomp X hX₀ (chain k) (chain_mem hB) (clipped X k) hcoeff (fun _ _ => by simp)
  have hmcut : MarksBelow (1/8) (lam0Of X) X (BOf X) := marks_below _ _ (by linarith) hx
    (small_pow5 _ _ (by norm_num) (by linarith) (by norm_num; linarith))
  have hupper := lhs_upper hk hB hZ (by linarith) (Real.one_le_rpow hx1 (by norm_num)) hx1 hmcut hsize
  have hgood := good_mass (X := X) (k := k) (H := H) (by omega) (by dsimp [H]; omega)
    (by dsimp [H]; push_cast; linarith only [hmasses.2])
  have hrhs := rhs_lower (H := H) hX hZ hsize hpi
  let KX := w * Sb 1 * X / (16 * Real.log X)
  have hKX : 0 ≤ KX := div_nonneg (mul_nonneg (mul_nonneg hw.le (Sb_nonneg 1)) hx.le)
    (mul_nonneg (by norm_num) hlog.le)
  have hmain : K * X ≤ rhs118 (1/8) (1/4) 1 X (AJ (lam0Of X) 1 (chain k)) (clipped X k) := by
    calc
      K * X = (KX * mass) * (Real.log X / 32) := by
        dsimp [K, KX]; field_simp; ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hmasses.1 hKX) hgood
        (by positivity) (mul_nonneg hKX (le_trans hm.le hmasses.1))
      _ ≤ _ := hrhs
  have hthreshold : 2*C/K ≤ Real.log (X : ℝ) := (le_max_right ..).trans hL
  have hErr : C * X * Real.log (X : ℝ) ^ (-(1 : ℝ)) ≤ K/2 * X := by
    rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_le_iff₀ hlog]
    have Hbound := (div_le_iff₀ hK).mp hthreshold
    nlinarith only [mul_le_mul_of_nonneg_right Hbound hx.le]
  have hdiff := (abs_le.mp hAP).1
  rw [mul_div_assoc', div_le_iff₀ hlog]
  linarith only [hmain, hErr, hdiff, hupper]

end
end FouvryCofactors

namespace FouvryShifted

open Finset

private def primesTo (X : ℕ) : Finset ℕ := (Icc 2 X).filter Nat.Prime

private def HasLargeFactor (θ : ℝ) (p : ℕ) : Prop :=
  ∃ q : ℕ, q.Prime ∧ q ∣ (p - 1) ∧ (p : ℝ) ^ θ < (q : ℝ)

private noncomputable def witnesses (X : ℕ) (θ : ℝ) : Finset ℕ := by
  classical
  exact (primesTo X).filter (HasLargeFactor θ)

private noncomputable def smallWeight (X : ℕ) (θ : ℝ) (p : ℕ) : ℝ :=
  ∑ d ∈ (p - 1).divisors.filter (fun d => (d.minFac : ℝ) ≤ (X : ℝ) ^ θ),
    ArithmeticFunction.vonMangoldt d

private noncomputable def largeWeight (X : ℕ) (θ : ℝ) (p : ℕ) : ℝ :=
  ∑ d ∈ (p - 1).divisors.filter (fun d => (X : ℝ) ^ θ < (d.minFac : ℝ)),
    ArithmeticFunction.vonMangoldt d

private theorem split_shifted_log (X p : ℕ) (θ : ℝ) :
    smallWeight X θ p + largeWeight X θ p = Real.log ((p - 1 : ℕ) : ℝ) := by
  classical
  unfold smallWeight largeWeight
  rw [← ArithmeticFunction.vonMangoldt_sum]
  simpa only [not_le] using
    (sum_filter_add_sum_filter_not (p - 1).divisors
      (fun d : ℕ => (d.minFac : ℝ) ≤ (X : ℝ) ^ θ) (fun d => ArithmeticFunction.vonMangoldt d))

private theorem largeWeight_eq_zero {X p : ℕ} {θ : ℝ} (hpX : p ≤ X) (hθ : 0 ≤ θ)
    (h : ¬ HasLargeFactor θ p) : largeWeight X θ p = 0 := by
  classical
  unfold largeWeight
  apply sum_eq_zero
  intro d hd
  rcases mem_filter.mp hd with ⟨hddiv, hdlarge⟩
  by_cases h1 : d = 1
  · simpa only [h1] using ArithmeticFunction.vonMangoldt_apply_one
  · exfalso
    refine h ⟨d.minFac, Nat.minFac_prime h1,
      (Nat.minFac_dvd d).trans (Nat.mem_divisors.mp hddiv).1, ?_⟩
    exact lt_of_le_of_lt (Real.rpow_le_rpow (Nat.cast_nonneg p) (by exact_mod_cast hpX) hθ) hdlarge

private theorem largeWeight_le_log {X p : ℕ} (θ : ℝ) (hp : p.Prime) (hpX : p ≤ X) :
    largeWeight X θ p ≤ Real.log X := by
  have hp2 := hp.two_le
  calc
    largeWeight X θ p ≤ ∑ d ∈ (p - 1).divisors, ArithmeticFunction.vonMangoldt d :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    _ = Real.log ((p - 1 : ℕ) : ℝ) := ArithmeticFunction.vonMangoldt_sum
    _ ≤ Real.log X := Real.log_le_log
      (by exact_mod_cast (show 0 < p - 1 by omega))
      (by exact_mod_cast (show p - 1 ≤ X by omega))

private theorem total_largeWeight_le (X : ℕ) {θ : ℝ} (hθ : 0 ≤ θ) :
    ∑ p ∈ primesTo X, largeWeight X θ p ≤ ((witnesses X θ).card : ℝ) * Real.log X := by
  classical
  calc
    _ ≤ ∑ p ∈ primesTo X, (if HasLargeFactor θ p then Real.log (X : ℝ) else 0) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hpI, hpPrime⟩ := mem_filter.mp hp
      have hpX := (mem_Icc.mp hpI).2
      by_cases h : HasLargeFactor θ p
      · rw [ite_eq_left h]
        exact largeWeight_le_log θ hpPrime hpX
      · rw [ite_eq_right h, largeWeight_eq_zero hpX hθ h]
    _ = _ := by
      rw [← sum_filter]
      simp [witnesses]

private theorem count_of_log_gap {X : ℕ} {θ δ : ℝ} (hX : 3 ≤ X) (hθ : 0 ≤ θ)
    (hgap : δ * (X : ℝ) + ∑ p ∈ primesTo X, smallWeight X θ p ≤
      ∑ p ∈ primesTo X, Real.log ((p - 1 : ℕ) : ℝ)) :
    δ * ((X : ℝ) / Real.log X) ≤ ((witnesses X θ).card : ℝ) := by
  have hsplit : (∑ p ∈ primesTo X, smallWeight X θ p) + (∑ p ∈ primesTo X, largeWeight X θ p) =
      ∑ p ∈ primesTo X, Real.log ((p - 1 : ℕ) : ℝ) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun p _ => split_shifted_log X p θ)
  have hlog : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  rw [← mul_div_assoc, div_le_iff₀ hlog]
  have h := total_largeWeight_le X hθ
  linarith

private theorem increment_nonneg {p : ℕ} (hp : 2 ≤ p) :
    0 ≤ Real.log (p : ℝ) - Real.log ((p - 1 : ℕ) : ℝ) := by
  apply sub_nonneg.mpr
  exact Real.log_le_log (by exact_mod_cast (show 0 < p - 1 by omega))
    (by exact_mod_cast (Nat.sub_le p 1))

private theorem sum_log_increments (X : ℕ) :
    ∑ n ∈ Icc 2 X, (Real.log (n : ℝ) - Real.log ((n - 1 : ℕ) : ℝ)) = Real.log X := by
  induction X with
  | zero => norm_num
  | succ X ih =>
    cases X with
    | zero => norm_num
    | succ n =>
      rw [sum_Icc_succ_top (by omega), ih]
      simp

private theorem shifted_log_bounds (X : ℕ) :
    Chebyshev.theta X - Real.log X ≤ ∑ p ∈ primesTo X, Real.log ((p - 1 : ℕ) : ℝ) ∧
    ∑ p ∈ primesTo X, Real.log ((p - 1 : ℕ) : ℝ) ≤ Chebyshev.theta X := by
  rw [Chebyshev.theta_eq_sum_primesLE_log, Nat.primesLE_eq_filter_Icc_two]
  change (∑ p ∈ primesTo X, Real.log p) - Real.log X ≤ _ ∧ _ ≤ ∑ p ∈ primesTo X, Real.log p
  constructor
  · have h : (∑ p ∈ primesTo X, (Real.log (p : ℝ) - Real.log ((p - 1 : ℕ) : ℝ))) ≤
        ∑ n ∈ Icc 2 X, (Real.log (n : ℝ) - Real.log ((n - 1 : ℕ) : ℝ)) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun n hn _ => increment_nonneg (mem_Icc.mp hn).1)
    rw [sum_sub_distrib, sum_log_increments] at h
    linarith
  · apply sum_le_sum
    intro p hp
    exact sub_nonneg.mp (increment_nonneg (mem_Icc.mp (mem_filter.mp hp).1).1)

private theorem tendsto_shifted_log_div :
    Filter.Tendsto (fun X : ℕ => (∑ p ∈ primesTo X, Real.log ((p - 1 : ℕ) : ℝ)) / X)
      Filter.atTop (nhds 1) := by
  have ht : Filter.Tendsto (fun X : ℕ => Chebyshev.theta X / X) Filter.atTop (nhds 1) :=
    Chebyshev.tendsto_theta_div_atTop.comp tendsto_natCast_atTop_atTop
  have hl : Filter.Tendsto (fun X : ℕ => Real.log (X : ℝ) / X) Filter.atTop (nhds 0) := by
    have h := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero
    simpa only [Real.rpow_one, Function.comp_def] using h.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  have hlower := ht.sub hl
  rw [sub_zero] at hlower
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlower ht
  · intro X
    change Chebyshev.theta X / X - Real.log (X : ℝ) / X ≤ _
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (shifted_log_bounds X).1 (Nat.cast_nonneg X)
  · intro X
    exact div_le_div_of_nonneg_right (shifted_log_bounds X).2 (Nat.cast_nonneg X)

private noncomputable def progressionWeight (X : ℕ) (θ : ℝ) : ℝ :=
  ∑ d ∈ (Icc 1 X).filter (fun d => (d.minFac : ℝ) ≤ (X : ℝ) ^ θ),
    ArithmeticFunction.vonMangoldt d *
      (((primesTo X).filter (fun p => Nat.mod p d = Nat.mod 1 d)).card : ℝ)

private theorem sum_smallWeight_eq_progressionWeight (X : ℕ) (θ : ℝ) :
    ∑ p ∈ primesTo X, smallWeight X θ p = progressionWeight X θ := by
  classical
  let D := (Icc 1 X).filter (fun d => (d.minFac : ℝ) ≤ (X : ℝ) ^ θ)
  have perPrime (p : ℕ) (hp : p ∈ primesTo X) :
      smallWeight X θ p = ∑ d ∈ D, if d ∣ (p - 1) then ArithmeticFunction.vonMangoldt d else 0 := by
    obtain ⟨hpI, hpPrime⟩ := mem_filter.mp hp
    have hp2 := hpPrime.two_le
    have hpX := (mem_Icc.mp hpI).2
    have hpPos : 0 < p - 1 := by omega
    rw [← sum_filter]
    unfold smallWeight
    apply sum_congr _ (fun _ _ => rfl)
    ext d
    simp only [D, mem_filter, Nat.mem_divisors, mem_Icc]
    constructor
    · rintro ⟨⟨hd, _⟩, hsmall⟩
      exact ⟨⟨⟨Nat.pos_of_dvd_of_pos hd hpPos, (Nat.le_of_dvd hpPos hd).trans (by omega)⟩,
        hsmall⟩, hd⟩
    · rintro ⟨⟨_, hsmall⟩, hd⟩
      exact ⟨⟨hd, hpPos.ne'⟩, hsmall⟩
  calc
    _ = ∑ p ∈ primesTo X, ∑ d ∈ D, if d ∣ (p - 1) then ArithmeticFunction.vonMangoldt d else 0 :=
      sum_congr rfl perPrime
    _ = ∑ d ∈ D, ∑ p ∈ primesTo X, if d ∣ (p - 1) then ArithmeticFunction.vonMangoldt d else 0 :=
      sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro d _
      have hs : (primesTo X).filter (fun p => d ∣ (p - 1)) =
          (primesTo X).filter (fun p => Nat.mod p d = Nat.mod 1 d) := by
        apply filter_congr
        intro p hp
        have h1 : 1 ≤ p := (mem_filter.mp hp).2.one_le
        exact (Nat.modEq_iff_dvd' h1).symm.trans eq_comm
      rw [← sum_filter, hs, sum_const, nsmul_eq_mul, mul_comm]

private theorem of_progression_bound {θ b : ℝ} (hθ : 0 ≤ θ) (hb : b < 1)
    (hmain : ∀ᶠ X : ℕ in Filter.atTop, progressionWeight X θ ≤ b * X) :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, 3 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
      c * ((X : ℝ) / Real.log X) ≤ ((witnesses X θ).card : ℝ) := by
  let c := (1 - b) / 2
  have hc : 0 < c := by dsimp [c]; linarith
  have hlow := tendsto_shifted_log_div.eventually_const_lt (show (1 + b) / 2 < 1 by linarith)
  have he : ∀ᶠ X : ℕ in Filter.atTop, 3 ≤ X ∧
      c * ((X : ℝ) / Real.log X) ≤ ((witnesses X θ).card : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 3, hlow, hmain] with X hX htotal hsmall
    refine ⟨hX, count_of_log_gap hX hθ ?_⟩
    have hpos : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
    have hmass := (lt_div_iff₀ hpos).mp htotal
    rw [sum_smallWeight_eq_progressionWeight]
    dsimp [c]
    linarith
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp he
  exact ⟨c, hc, N, (hN N le_rfl).1, fun X hX => (hN X hX).2⟩

private def residuePrimes (X d : ℕ) : Finset ℕ :=
  (primesTo X).filter (fun p => Nat.mod p d = Nat.mod 1 d)

private theorem card_residuePrimes_le (X d : ℕ) :
    (residuePrimes X d).card ≤ X / d := by
  rw [← Nat.card_multiples']
  apply card_le_card_of_injOn (fun p : ℕ => p - 1)
  · intro p hp
    obtain ⟨hmem, hmod⟩ := mem_filter.mp hp
    obtain ⟨hpI, hpPrime⟩ := mem_filter.mp hmem
    have h2 := hpPrime.two_le
    have hX := (mem_Icc.mp hpI).2
    refine mem_filter.mpr ⟨mem_range.mpr (by change p - 1 < X.succ; omega),
      (by change p - 1 ≠ 0; omega), ?_⟩
    exact (Nat.modEq_iff_dvd' hpPrime.one_le).mp hmod.symm
  · intro p hp r hr heq
    have hp2 := (mem_filter.mp (mem_filter.mp hp).1).2.two_le
    have hr2 := (mem_filter.mp (mem_filter.mp hr).1).2.two_le
    change p - 1 = r - 1 at heq
    omega

private theorem tendsto_primesTo_log_div :
    Filter.Tendsto (fun X : ℕ => ((primesTo X).card : ℝ) * Real.log X / X) Filter.atTop (nhds 1) := by
  have h := (Nat.tendsto_card_prime_modEq_mul_log_div_atTop (q := 1) (a := 0) (by decide)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  simpa [Function.comp_def, primesTo, ← Nat.primesLE_eq_filter_Icc_two,
    ← Nat.primesLE_eq_filter_Ioc_zero, Nat.modEq_one] using h

private theorem tendsto_primesTo_div :
    Filter.Tendsto (fun X : ℕ => ((primesTo X).card : ℝ) / X) Filter.atTop (nhds 0) := by
  have hprod := tendsto_primesTo_log_div
  have hlog := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).inv_tendsto_atTop
  have hp := hprod.mul hlog
  rw [mul_zero] at hp
  apply hp.congr'
  filter_upwards [Filter.eventually_gt_atTop 1] with X hX
  have hl := (Real.log_pos (by exact_mod_cast hX : (1 : ℝ) < X)).ne'
  change _ * (Real.log (X : ℝ))⁻¹ = _
  field_simp

private noncomputable def higherPowerWeight (d : ℕ) : ℝ :=
  if d.Prime then 0 else ArithmeticFunction.vonMangoldt d

private theorem higherPowerWeight_nonneg (d : ℕ) : 0 ≤ higherPowerWeight d := by
  unfold higherPowerWeight
  split_ifs <;> simp [ArithmeticFunction.vonMangoldt_nonneg]

private theorem summable_higherPowerWeight :
    Summable (fun d : ℕ => higherPowerWeight d / d) := by
  have h := ArithmeticFunction.vonMangoldt.summable_residueClass_non_primes_div (0 : ZMod 1)
  have hres (n : ℕ) : ArithmeticFunction.vonMangoldt.residueClass (0 : ZMod 1) n =
      ArithmeticFunction.vonMangoldt n := Set.indicator_of_mem
        (show n ∈ {k : ℕ | (k : ZMod 1) = 0} from Subsingleton.elim _ _) _
  simpa only [higherPowerWeight, hres] using h

private noncomputable def higherPowerTerm (X d : ℕ) : ℝ :=
  higherPowerWeight d * (((residuePrimes X d).card : ℝ) / X)

private theorem higherPowerTerm_nonneg (X d : ℕ) : 0 ≤ higherPowerTerm X d :=
  mul_nonneg (higherPowerWeight_nonneg _) (by positivity)

private theorem higherPowerTerm_le (X d : ℕ) :
    higherPowerTerm X d ≤ higherPowerWeight d / d := by
  rcases d.eq_zero_or_pos with rfl | hd
  · simp [higherPowerTerm, higherPowerWeight]
  rcases X.eq_zero_or_pos with rfl | hX
  · simpa [higherPowerTerm] using div_nonneg (higherPowerWeight_nonneg d) (Nat.cast_nonneg d)
  have hnat : (residuePrimes X d).card * d ≤ X :=
    (Nat.mul_le_mul_right d (card_residuePrimes_le X d)).trans (Nat.div_mul_le_self X d)
  have hreal : ((residuePrimes X d).card : ℝ) * d ≤ X := by exact_mod_cast hnat
  have hratio : ((residuePrimes X d).card : ℝ) / X ≤ 1 / (d : ℝ) := by
    apply (div_le_div_iff₀ (by exact_mod_cast hX : (0 : ℝ) < X)
      (by exact_mod_cast hd : (0 : ℝ) < d)).mpr
    simpa using hreal
  simpa [higherPowerTerm, div_eq_mul_inv] using
    mul_le_mul_of_nonneg_left hratio (higherPowerWeight_nonneg d)

private theorem tendsto_higherPowerTerm (d : ℕ) :
    Filter.Tendsto (fun X : ℕ => higherPowerTerm X d) Filter.atTop (nhds 0) := by
  have hres : Filter.Tendsto (fun X : ℕ => ((residuePrimes X d).card : ℝ) / X)
      Filter.atTop (nhds 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tendsto_primesTo_div
    · intro X
      positivity
    · intro X
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg X)
      exact_mod_cast card_le_card (filter_subset _ (primesTo X))
  simpa [higherPowerTerm] using hres.const_mul (higherPowerWeight d)

private theorem tendsto_higherPowerError :
    Filter.Tendsto (fun X : ℕ => ∑' d, higherPowerTerm X d) Filter.atTop (nhds 0) := by
  have hdom : ∀ᶠ X : ℕ in Filter.atTop, ∀ d : ℕ, ‖higherPowerTerm X d‖ ≤ higherPowerWeight d / d :=
    Filter.Eventually.of_forall fun X d => by
      rw [Real.norm_eq_abs, abs_of_nonneg (higherPowerTerm_nonneg _ _)]
      exact higherPowerTerm_le X d
  simpa using tendsto_tsum_of_dominated_convergence summable_higherPowerWeight
    (g := fun _ => (0 : ℝ)) tendsto_higherPowerTerm hdom

private noncomputable def primeProgressionWeight (X : ℕ) (θ : ℝ) : ℝ :=
  ∑ q ∈ (primesTo X).filter (fun q : ℕ => (q : ℝ) ≤ (X : ℝ) ^ θ),
    Real.log q * ((residuePrimes X q).card : ℝ)

private theorem progressionWeight_div_le (X : ℕ) (θ : ℝ) :
    progressionWeight X θ / X ≤ primeProgressionWeight X θ / X + ∑' d, higherPowerTerm X d := by
  classical
  let D := (Icc 1 X).filter (fun d : ℕ => (d.minFac : ℝ) ≤ (X : ℝ) ^ θ)
  let weight := fun d : ℕ => ArithmeticFunction.vonMangoldt d * ((residuePrimes X d).card : ℝ)
  have hset : D.filter Nat.Prime = (primesTo X).filter (fun q : ℕ => (q : ℝ) ≤ (X : ℝ) ^ θ) := by
    ext d
    simp only [D, primesTo, mem_filter, mem_Icc]
    constructor
    · rintro ⟨⟨⟨_, hdX⟩, hdY⟩, hprime⟩
      exact ⟨⟨⟨hprime.two_le, hdX⟩, hprime⟩, hprime.minFac_eq ▸ hdY⟩
    · rintro ⟨⟨⟨_, hdX⟩, hprime⟩, hdY⟩
      exact ⟨⟨⟨hprime.one_le, hdX⟩, hprime.minFac_eq.symm ▸ hdY⟩, hprime⟩
  have hpr : ∑ d ∈ D.filter Nat.Prime, weight d = primeProgressionWeight X θ := by
    unfold primeProgressionWeight
    rw [← hset]
    apply sum_congr rfl
    intro d hd
    simp only [weight, ArithmeticFunction.vonMangoldt_apply_prime (mem_filter.mp hd).2]
  have hsplit : progressionWeight X θ = primeProgressionWeight X θ +
      ∑ d ∈ D.filter (fun d => ¬ d.Prime), weight d := by
    rw [← hpr, sum_filter_add_sum_filter_not]
    rfl
  rw [hsplit, add_div]
  apply add_le_add_right
  rw [sum_div]
  calc
    _ = ∑ d ∈ D.filter (fun d => ¬ d.Prime), higherPowerTerm X d := by
      apply sum_congr rfl
      intro d hd
      simp only [weight, higherPowerTerm, higherPowerWeight, ite_eq_right (mem_filter.mp hd).2,
        mul_div_assoc]
    _ ≤ ∑' d, higherPowerTerm X d := by
      have hs := Summable.of_nonneg_of_le (higherPowerTerm_nonneg X)
        (higherPowerTerm_le X) summable_higherPowerWeight
      exact hs.sum_le_tsum _ (fun d _ => higherPowerTerm_nonneg X d)

private theorem of_prime_progression_bound {θ b : ℝ} (hθ : 0 ≤ θ) (hb : b < 1)
    (hmain : ∀ᶠ X : ℕ in Filter.atTop, primeProgressionWeight X θ ≤ b * X) :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, 3 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
      c * ((X : ℝ) / Real.log X) ≤ ((witnesses X θ).card : ℝ) := by
  apply of_progression_bound hθ (b := (b + 1) / 2) (by linarith)
  have herr := tendsto_higherPowerError.eventually_lt_const (show 0 < (1 - b) / 2 by linarith)
  filter_upwards [Filter.eventually_gt_atTop 0, hmain, herr] with X hX hprime he
  have hx : (0 : ℝ) < X := by exact_mod_cast hX
  have hp := (div_le_iff₀ hx).mpr hprime
  have htotal := progressionWeight_div_le X θ
  apply (div_le_iff₀ hx).mp
  linarith

private noncomputable def primeBand (X : ℕ) (s t : ℝ) : Finset ℕ := by
  classical
  exact (primesTo X).filter (fun q : ℕ => (X : ℝ) ^ s < (q : ℝ) ∧ (q : ℝ) ≤ (X : ℝ) ^ t)

private noncomputable def bandWeight (X : ℕ) (s t : ℝ) : ℝ :=
  ∑ q ∈ primeBand X s t, Real.log q * ((residuePrimes X q).card : ℝ)

private noncomputable abbrev middleWeight (X : ℕ) (θ : ℝ) : ℝ :=
  bandWeight X (1 / 2) θ

private theorem prime_divisor_log_le {Q : Finset ℕ} (hQ : ∀ q ∈ Q, Nat.Prime q)
    {p : ℕ} (hp : Nat.Prime p) :
    (∑ q ∈ Q, if Nat.mod p q = Nat.mod 1 q then Real.log (q : ℝ) else 0) ≤
      Real.log ((p - 1 : ℕ) : ℝ) := by
  rw [← sum_filter, ← ArithmeticFunction.vonMangoldt_sum]
  let S := Q.filter (fun q => Nat.mod p q = Nat.mod 1 q)
  calc
    _ = ∑ q ∈ S, ArithmeticFunction.vonMangoldt q := by
      apply sum_congr rfl
      intro q hq
      exact (ArithmeticFunction.vonMangoldt_apply_prime (hQ q (mem_filter.mp hq).1)).symm
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
      intro q hq
      have hp2 := hp.two_le
      exact Nat.mem_divisors.mpr
        ⟨(Nat.modEq_iff_dvd' hp.one_le).mp (mem_filter.mp hq).2.symm, by omega⟩

private theorem prime_moduli_weight_le_theta (T : ℕ) {Q : Finset ℕ}
    (hQ : ∀ q ∈ Q, Nat.Prime q) :
    ∑ q ∈ Q, Real.log q * ((residuePrimes T q).card : ℝ) ≤ Chebyshev.theta T := by
  calc
    _ = ∑ q ∈ Q, ∑ p ∈ primesTo T,
        if Nat.mod p q = Nat.mod 1 q then Real.log (q : ℝ) else 0 := by
      apply sum_congr rfl
      intro q _
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
      rfl
    _ = ∑ p ∈ primesTo T, ∑ q ∈ Q,
        if Nat.mod p q = Nat.mod 1 q then Real.log (q : ℝ) else 0 := sum_comm
    _ ≤ ∑ p ∈ primesTo T, Real.log ((p - 1 : ℕ) : ℝ) :=
      sum_le_sum fun p hp => prime_divisor_log_le hQ (mem_filter.mp hp).2
    _ ≤ _ := (shifted_log_bounds T).2

private noncomputable def progressionMangoldt (X q : ℕ) : ℝ :=
  ∑ n ∈ (Icc 1 X).filter (fun n => Nat.mod n q = Nat.mod 1 q), ArithmeticFunction.vonMangoldt n

private theorem residuePrimes_card_split {X T : ℕ} (hT : 2 ≤ T) (hTX : T ≤ X) (q : ℕ) :
    ((residuePrimes X q).card : ℝ) ≤
      ((residuePrimes T q).card : ℝ) + progressionMangoldt X q / Real.log T := by
  let P := residuePrimes X q
  let late := P.filter (fun p => ¬ p ≤ T)
  have hearly : P.filter (fun p => p ≤ T) = residuePrimes T q := by
    ext p
    simp only [P, residuePrimes, primesTo, mem_filter, mem_Icc]
    constructor
    · rintro ⟨⟨⟨⟨h2, _⟩, hp⟩, hmod⟩, ht⟩
      exact ⟨⟨⟨h2, ht⟩, hp⟩, hmod⟩
    · rintro ⟨⟨⟨h2, ht⟩, hp⟩, hmod⟩
      exact ⟨⟨⟨⟨h2, ht.trans hTX⟩, hp⟩, hmod⟩, ht⟩
  have hcard : (residuePrimes T q).card + late.card = P.card := by
    rw [← hearly]
    exact card_filter_add_card_filter_not (s := P) (fun p => p ≤ T)
  have hlog : 0 < Real.log (T : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < T by omega))
  have hl : (late.card : ℝ) * Real.log T ≤ progressionMangoldt X q := by
    calc
      _ = ∑ _p ∈ late, Real.log (T : ℝ) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ late, ArithmeticFunction.vonMangoldt p := by
        apply sum_le_sum
        intro p hp
        obtain ⟨hr, ht⟩ := mem_filter.mp hp
        have hpprime := (mem_filter.mp (mem_filter.mp hr).1).2
        rw [ArithmeticFunction.vonMangoldt_apply_prime hpprime]
        exact Real.log_le_log (by exact_mod_cast (show 0 < T by omega))
          (by exact_mod_cast (show T ≤ p by omega))
      _ ≤ _ := by
        apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
        intro p hp
        obtain ⟨hmem, hmod⟩ := mem_filter.mp (mem_filter.mp hp).1
        obtain ⟨hI, hprime⟩ := mem_filter.mp hmem
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hprime.one_le, (mem_Icc.mp hI).2⟩, hmod⟩
  have hcast : ((residuePrimes T q).card : ℝ) + (late.card : ℝ) = (P.card : ℝ) := by
    exact_mod_cast hcard
  change (P.card : ℝ) ≤ _
  linarith [(le_div_iff₀ hlog).mpr hl]

private theorem prime_moduli_weight_le_progressionMangoldt {X T : ℕ} (hT : 2 ≤ T) (hTX : T ≤ X)
    {Q : Finset ℕ} (hQ : ∀ q ∈ Q, Nat.Prime q) :
    ∑ q ∈ Q, Real.log q * ((residuePrimes X q).card : ℝ) ≤
      Chebyshev.theta T + (∑ q ∈ Q, Real.log q * progressionMangoldt X q) / Real.log T := by
  calc
    _ ≤ ∑ q ∈ Q, Real.log q * (((residuePrimes T q).card : ℝ) +
        progressionMangoldt X q / Real.log T) := by
      apply sum_le_sum
      intro q hq
      exact mul_le_mul_of_nonneg_left (residuePrimes_card_split hT hTX q)
        (Real.log_nonneg (by exact_mod_cast (hQ q hq).one_le))
    _ = (∑ q ∈ Q, Real.log q * ((residuePrimes T q).card : ℝ)) +
        (∑ q ∈ Q, Real.log q * progressionMangoldt X q) / Real.log T := by
      simp only [mul_add, sum_add_distrib, sum_div, mul_div_assoc]
    _ ≤ _ := add_le_add_left (prime_moduli_weight_le_theta T hQ) _

/-- A finite form of the small-modulus reduction, keeping the same sum of absolute
    progression discrepancies as in Bombieri–Vinogradov. -/
private theorem weighted_small_moduli_bound {X T U : ℕ} (hT : 2 ≤ T) (hTX : T ≤ X)
    (hU : 2 ≤ U) {Q : Finset ℕ} (hQ : Q ⊆ primesTo U) :
    ∑ q ∈ Q, Real.log q * ((residuePrimes X q).card : ℝ) ≤ Chebyshev.theta T +
      ((X : ℝ) * (∑ q ∈ Q, Real.log q / (q.totient : ℝ)) +
       Real.log U * ∑ q ∈ Icc 1 U, |progressionMangoldt X q - (X : ℝ) / q.totient|) /
        Real.log T := by
  let err := fun q : ℕ => |progressionMangoldt X q - (X : ℝ) / q.totient|
  have hpr (q : ℕ) (hq : q ∈ Q) := (mem_filter.mp (hQ hq)).2
  have hsum : (∑ q ∈ Q, err q) ≤ ∑ q ∈ Icc 1 U, err q := by
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => abs_nonneg _)
    intro q hq
    exact mem_Icc.mpr ⟨(hpr q hq).one_le, (mem_Icc.mp (mem_filter.mp (hQ hq)).1).2⟩
  apply (prime_moduli_weight_le_progressionMangoldt hT hTX hpr).trans
  apply add_le_add_right
  apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by exact_mod_cast (show 1 ≤ T by omega)))
  calc
    _ ≤ ∑ q ∈ Q, ((X : ℝ) * (Real.log q / (q.totient : ℝ)) + Real.log U * err q) := by
      apply sum_le_sum
      intro q hq
      have hl : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast (hpr q hq).one_le)
      have hlog := Real.log_le_log (by exact_mod_cast (hpr q hq).pos : (0 : ℝ) < q)
        (by exact_mod_cast (mem_Icc.mp (mem_filter.mp (hQ hq)).1).2 : (q : ℝ) ≤ U)
      have hd : progressionMangoldt X q ≤ (X : ℝ) / q.totient + err q := by
        dsimp [err]
        linarith [le_abs_self (progressionMangoldt X q - (X : ℝ) / q.totient)]
      calc
        _ ≤ Real.log q * ((X : ℝ) / q.totient + err q) := mul_le_mul_of_nonneg_left hd hl
        _ = (X : ℝ) * (Real.log q / (q.totient : ℝ)) + Real.log q * err q := by ring
        _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_right hlog (abs_nonneg _)) _
    _ = (X : ℝ) * (∑ q ∈ Q, Real.log q / (q.totient : ℝ)) +
        Real.log U * (∑ q ∈ Q, err q) := by simp only [sum_add_distrib, mul_sum]
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left hsum
      (Real.log_nonneg (by exact_mod_cast (show 1 ≤ U by omega)))) _

private theorem brun_titchmarsh_weight_bound {X : ℕ} (hX : 2 ≤ X) {t : ℝ} (ht : t < 1)
    {Q : Finset ℕ} (hQ : ∀ q ∈ Q, Nat.Prime q)
    (hcut : ∀ q ∈ Q, (q : ℝ) ≤ (X : ℝ) ^ t)
    (hBT : ∀ q ∈ Q, ((residuePrimes X q).card : ℝ) ≤
      2 * X / ((q.totient : ℝ) * Real.log ((X : ℝ) / q))) :
    ∑ q ∈ Q, Real.log q * ((residuePrimes X q).card : ℝ) ≤
      (2 * X / ((1 - t) * Real.log X)) * ∑ q ∈ Q, Real.log q / (q.totient : ℝ) := by
  have hx : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hL : 0 < (1 - t) * Real.log (X : ℝ) :=
    mul_pos (sub_pos.mpr ht) (Real.log_pos (by exact_mod_cast (show 1 < X by omega)))
  rw [mul_sum]
  apply sum_le_sum
  intro q hq
  have hp := hQ q hq
  have hqpos : 0 < (q : ℝ) := by exact_mod_cast hp.pos
  have hφ : 0 < (q.totient : ℝ) := by exact_mod_cast (Nat.totient_pos.mpr hp.pos)
  have hlq : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_le)
  have hlog : (1 - t) * Real.log X ≤ Real.log ((X : ℝ) / q) := by
    have h := Real.log_le_log hqpos (hcut q hq)
    rw [Real.log_rpow hx] at h
    rw [Real.log_div hx.ne' hqpos.ne']
    linarith
  calc
    _ ≤ Real.log q * (2 * X / ((q.totient : ℝ) * Real.log ((X : ℝ) / q))) :=
      mul_le_mul_of_nonneg_left (hBT q hq) hlq
    _ ≤ Real.log q * (2 * X / ((q.totient : ℝ) * ((1 - t) * Real.log X))) := by
      apply mul_le_mul_of_nonneg_left _ hlq
      exact div_le_div_of_nonneg_left (by positivity) (mul_pos hφ hL)
        (mul_le_mul_of_nonneg_left hlog hφ.le)
    _ = _ := by simp only [div_eq_mul_inv, mul_inv_rev]; ring

private noncomputable def divisorPrimeLogs (Q : Finset ℕ) (p : ℕ) : ℝ :=
  ∑ q ∈ Q, if Nat.mod p q = Nat.mod 1 q then Real.log (q : ℝ) else 0

private theorem modulus_weight_by_prime (X : ℕ) (Q : Finset ℕ) :
    ∑ q ∈ Q, Real.log q * ((residuePrimes X q).card : ℝ) =
      ∑ p ∈ primesTo X, divisorPrimeLogs Q p := by
  unfold divisorPrimeLogs
  rw [sum_comm]
  apply sum_congr rfl
  intro q _
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  rfl

private theorem divisorPrimeLogs_le_two_ranges {X p y : ℕ} (hp : p.Prime)
    {Q : Finset ℕ} (hQ : ∀ q ∈ Q, q.Prime ∧ q ^ 2 ≤ X) :
    divisorPrimeLogs Q p ≤
      (∑ d ∈ (p - 1).divisors.filter (fun d => d ≤ y), ArithmeticFunction.vonMangoldt d) +
        ∑ d ∈ (p - 1).divisors.filter (fun d => y < d ∧ d ^ 2 ≤ X), ArithmeticFunction.vonMangoldt d := by
  let A := (p - 1).divisors.filter (fun d => d ≤ y)
  let B := (p - 1).divisors.filter (fun d => y < d ∧ d ^ 2 ≤ X)
  let S := Q.filter (fun q => Nat.mod p q = Nat.mod 1 q)
  have hsub : S ⊆ A ∪ B := by
    intro q hq
    obtain ⟨hqQ, hmod⟩ := mem_filter.mp hq
    have hdiv := (Nat.modEq_iff_dvd' hp.one_le).mp hmod.symm
    have hp2 := hp.two_le
    have hd : q ∈ (p - 1).divisors := Nat.mem_divisors.mpr ⟨hdiv, by omega⟩
    by_cases h : q ≤ y
    · exact mem_union_left _ (mem_filter.mpr ⟨hd, h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hd, lt_of_not_ge h, (hQ q hqQ).2⟩)
  have hdis : Disjoint A B := disjoint_left.mpr fun q ha hb =>
    (not_lt_of_ge (mem_filter.mp ha).2) (mem_filter.mp hb).2.1
  calc
    divisorPrimeLogs Q p = ∑ q ∈ S, ArithmeticFunction.vonMangoldt q := by
      unfold divisorPrimeLogs
      rw [← sum_filter]
      apply sum_congr rfl
      intro q hq
      exact (ArithmeticFunction.vonMangoldt_apply_prime (hQ q (mem_filter.mp hq).1).1).symm
    _ ≤ ∑ d ∈ A ∪ B, ArithmeticFunction.vonMangoldt d :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    _ = _ := sum_union hdis

/-- Specialize the proved small-modulus and transition estimates of the Erdős 456
    development to the residue class one modulo one. The discarded initial primes
    cost at most the Chebyshev theta function at the lower endpoint. -/
private theorem small_weight_from_goldfeld (X y : ℕ) {η : ℝ} (hη : 0 ≤ η) :
    primeProgressionWeight X (1 / 2) ≤ Real.log 4 * (η * X) +
      Erdos456.apGoldfeldSmallVonMangoldtDivisorWeight 1 X η y +
      Erdos456.apGoldfeldTransitionVonMangoldtDivisorWeight 1 X η y := by
  classical
  let Q := (primesTo X).filter (fun q : ℕ => (q : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ))
  let early := fun p : ℕ => (p : ℝ) ≤ η * X
  have hQ (q : ℕ) (hq : q ∈ Q) : q.Prime ∧ q ^ 2 ≤ X := by
    obtain ⟨hm, hr⟩ := mem_filter.mp hq
    refine ⟨(mem_filter.mp hm).2, ?_⟩
    rw [← Real.sqrt_eq_rpow] at hr
    exact_mod_cast (Real.le_sqrt (Nat.cast_nonneg q) (Nat.cast_nonneg X)).mp hr
  have hinit : (primesTo X).filter early ⊆ primesTo ⌊η * X⌋₊ := by
    intro p hp
    obtain ⟨hm, ht⟩ := mem_filter.mp hp
    obtain ⟨hI, hpr⟩ := mem_filter.mp hm
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hI).1, Nat.le_floor ht⟩, hpr⟩
  have hl : ∑ p ∈ (primesTo X).filter early, divisorPrimeLogs Q p ≤ Real.log 4 * (η * X) := by
    calc
      _ ≤ ∑ p ∈ (primesTo X).filter early, Real.log ((p - 1 : ℕ) : ℝ) := by
        apply sum_le_sum
        intro p hp
        exact prime_divisor_log_le (fun q hq => (hQ q hq).1) (mem_filter.mp (mem_filter.mp hp).1).2
      _ ≤ ∑ p ∈ primesTo ⌊η * X⌋₊, Real.log ((p - 1 : ℕ) : ℝ) := by
        apply sum_le_sum_of_subset_of_nonneg hinit
        intro p hp _
        have hp2 := (mem_filter.mp hp).2.two_le
        exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ p - 1 by omega))
      _ ≤ _ := (shifted_log_bounds _).2
      _ ≤ _ := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.floor_le (mul_nonneg hη (Nat.cast_nonneg X)))
        (Real.log_nonneg (by norm_num))
  have hlate : (primesTo X).filter (fun p => ¬ early p) = Erdos456.apGoldfeldPrimeSet 1 X η := by
    ext p
    simp only [primesTo, early, Erdos456.apGoldfeldPrimeSet, mem_filter, Nat.modEq_one, true_and,
      not_le, and_assoc]
  have hr : (∑ p ∈ Erdos456.apGoldfeldPrimeSet 1 X η, divisorPrimeLogs Q p) ≤
      Erdos456.apGoldfeldSmallVonMangoldtDivisorWeight 1 X η y +
      Erdos456.apGoldfeldTransitionVonMangoldtDivisorWeight 1 X η y := by
    unfold Erdos456.apGoldfeldSmallVonMangoldtDivisorWeight Erdos456.apGoldfeldTransitionVonMangoldtDivisorWeight
    simp only [Nat.div_one, ← sum_add_distrib]
    apply sum_le_sum
    intro p hp
    exact divisorPrimeLogs_le_two_ranges (mem_filter.mp hp).2.1 hQ
  change (∑ q ∈ Q, Real.log q * ((residuePrimes X q).card : ℝ)) ≤ _
  rw [modulus_weight_by_prime, ← sum_filter_add_sum_filter_not (primesTo X) early, hlate]
  linarith

private theorem small_moduli_bound {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in Filter.atTop, primeProgressionWeight X (1 / 2) ≤ (1 / 2 + ε) * X := by
  let η := min (1 / 2 : ℝ) (ε / 8)
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hη1 : η < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hηε : η ≤ ε / 8 := min_le_right _ _
  obtain ⟨y, N, _, hN⟩ := Erdos456.apGoldfeldSmallTransitionBounds_checked 0 η (ε / 4)
    hη hη1 (by positivity)
  filter_upwards [Filter.eventually_ge_atTop N] with X hX
  obtain ⟨_, hs, ht⟩ := hN X 1 hX le_rfl (by norm_num)
  simp only [Nat.totient_one, Nat.cast_one, div_one] at hs ht
  have hlog : Real.log 4 ≤ 3 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
  have hcoeff : 3 * η + ((1 - η) / 2 + ε / 4) + ε / 4 ≤ 1 / 2 + ε := by linarith
  calc
    _ ≤ _ := small_weight_from_goldfeld X (y X) hη.le
    _ ≤ 3 * (η * X) + (((1 - η) / 2 + ε / 4) * X) + (ε / 4) * X := by
      linarith only [mul_le_mul_of_nonneg_right hlog (mul_nonneg hη.le (Nat.cast_nonneg X)), hs, ht]
    _ = (3 * η + ((1 - η) / 2 + ε / 4) + ε / 4) * X := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hcoeff (Nat.cast_nonneg X)

private def PrimeCountInput : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ X q : ℕ, 2 ≤ X → q.Prime → q ≤ X →
    ((primesTo X).card : ℝ) / (q.totient : ℝ) ≤ ((residuePrimes X q).card : ℝ) +
      C * Real.sqrt X * (Real.log X) ^ 2

private def WeightedAPInput : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (k c Y₁ Y₂ : ℕ), 1 ≤ k → Nat.Coprime c k → 1 ≤ Y₁ →
    ∀ (W : ℕ → ℝ) (B : ℝ), 0 ≤ B → (∀ n, Y₁ < n → n ≤ Y₂ → 0 ≤ W n ∧ W n ≤ B) →
    (∀ n, Y₁ < n → n < Y₂ → W (n+1) ≤ W n) →
    |(∑ q ∈ (Ioc Y₁ Y₂).filter (fun q => q.Prime ∧ Nat.mod q k = Nat.mod c k), W q) -
      (1 / (k.totient : ℝ)) * ∑ q ∈ (Ioc Y₁ Y₂).filter Nat.Prime, W q| ≤
      C * B * Real.sqrt (Y₂ : ℝ) * Real.log (2 * (k : ℝ) * ((Y₂ : ℝ) + 2)) ^ 2

private theorem countInput_of_weightedAP (hweighted : WeightedAPInput) : PrimeCountInput := by
  obtain ⟨C, hC, hAP⟩ := hweighted
  refine ⟨16*C, by positivity, ?_⟩
  intro X q hX hp hqX
  have h := hAP q 1 1 X hp.one_le (Nat.coprime_one_left _) le_rfl (fun _ => 1) 1 zero_le_one
    (fun _ _ _ => ⟨zero_le_one, le_rfl⟩) (fun _ _ _ => le_rfl)
  simp only [sum_const, nsmul_eq_mul, mul_one] at h
  have hP : (Ioc 1 X).filter Nat.Prime = primesTo X := by
    ext p
    simp only [primesTo, mem_filter, mem_Icc, mem_Ioc]
    rfl
  have hR : (Ioc 1 X).filter (fun p => p.Prime ∧ Nat.mod p q = Nat.mod 1 q) = residuePrimes X q := by
    ext p
    simp only [residuePrimes, primesTo, mem_filter, mem_Icc, mem_Ioc]
    exact and_assoc.symm
  rw [hP, hR] at h
  have hx : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast hp.one_le
  have hqX' : (q : ℝ) ≤ X := by exact_mod_cast hqX
  have harg : 2*(q:ℝ)*(X+2) ≤ (X:ℝ)^4 := by
    calc
      _ ≤ (2*(X:ℝ)) * (2*(X:ℝ)) :=
        mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
      _ = 4 * (X:ℝ)^2 := by ring
      _ ≤ (X:ℝ)^2 * (X:ℝ)^2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        nlinarith [sq_nonneg ((X:ℝ)-2)]
      _ = _ := by ring
  have harg1 : 1 ≤ 2 * (q : ℝ) * (X + 2) := one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  have hl := Real.log_le_log (lt_of_lt_of_le zero_lt_one harg1) harg
  rw [Real.log_pow] at hl
  have hsq := pow_le_pow_left₀ (Real.log_nonneg harg1) hl 2
  have hcompare := mul_le_mul_of_nonneg_left hsq (mul_nonneg hC.le (Real.sqrt_nonneg (X : ℝ)))
  have habs := (abs_le.mp h).1
  norm_num only [Nat.cast_ofNat] at hcompare
  simp only [div_eq_mul_inv] at habs ⊢
  linarith only [habs, hcompare]

private theorem small_moduli_lower_finite {C : ℝ} (hC : 0 ≤ C) {X : ℕ} (hX : 2 ≤ X)
    {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1 / 2)
    (hAP : ∀ q : ℕ, q.Prime → q ≤ X →
      ((primesTo X).card : ℝ) / (q.totient : ℝ) ≤ ((residuePrimes X q).card : ℝ) +
        C * Real.sqrt X * (Real.log X)^2) :
    ((primesTo X).card : ℝ) * (s * Real.log X - (Real.log 4 + 4)) ≤
      primeProgressionWeight X (1 / 2) +
        C * Real.log 4 * (Real.sqrt X * (X : ℝ) ^ s) * (Real.log X)^2 := by
  classical
  let y := (X : ℝ) ^ s
  let Q := primesTo ⌊y⌋₊
  let N : ℝ := (primesTo X).card
  let E := C * Real.sqrt X * (Real.log X)^2
  have hx : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hxp : (0 : ℝ) < X := lt_of_lt_of_le zero_lt_one hx
  have hy : 1 ≤ y := Real.one_le_rpow hx hs
  have hyX : y ≤ X := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx (show s ≤ 1 by linarith)
  have hsub : Q ⊆ (primesTo X).filter (fun q : ℕ => (q : ℝ) ≤ (X : ℝ) ^ (1/2:ℝ)) := by
    intro q hq
    obtain ⟨hI, hp⟩ := mem_filter.mp hq
    have hqy : (q : ℝ) ≤ y := (Nat.le_floor_iff (zero_le_one.trans hy)).mp (mem_Icc.mp hI).2
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le, by exact_mod_cast hqy.trans hyX⟩, hp⟩,
      hqy.trans (Real.rpow_le_rpow_of_exponent_le hx hs')⟩
  have hset : Q = (Ioc 0 ⌊y⌋₊).filter Nat.Prime :=
    (Nat.primesLE_eq_filter_Icc_two _).symm.trans (Nat.primesLE_eq_filter_Ioc_zero _)
  have hM : s * Real.log X - (Real.log 4 + 4) ≤ ∑ q ∈ Q, Real.log q / (q : ℝ) := by
    have h := (abs_le.mp (Mertens.sum_log_prime_div_eq_log hy)).1
    rw [show Real.log y = s * Real.log X from Real.log_rpow hxp s] at h
    rw [hset]; linarith
  have htheta : ∑ q ∈ Q, Real.log q ≤ Real.log 4 * y := by
    rw [show Q = Nat.primesLE ⌊y⌋₊ from (Nat.primesLE_eq_filter_Icc_two _).symm,
      ← Chebyshev.theta_eq_sum_primesLE]
    exact Chebyshev.theta_le_log4_mul_x (zero_le_one.trans hy)
  have hpt (q : ℕ) (hq : q ∈ Q) : N / (q : ℝ) ≤ ((residuePrimes X q).card : ℝ) + E := by
    have hp := (mem_filter.mp hq).2
    have hqX := (mem_Icc.mp (mem_filter.mp (mem_filter.mp (hsub hq)).1).1).2
    exact (div_le_div_of_nonneg_left (Nat.cast_nonneg _)
      (by exact_mod_cast Nat.totient_pos.mpr hp.pos) (by exact_mod_cast Nat.totient_le q)).trans (hAP q hp hqX)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hE : 0 ≤ E := mul_nonneg (mul_nonneg hC (Real.sqrt_nonneg _)) (sq_nonneg _)
  calc
    _ ≤ N * ∑ q ∈ Q, Real.log q / (q : ℝ) := mul_le_mul_of_nonneg_left hM hN
    _ = ∑ q ∈ Q, Real.log q * (N / (q : ℝ)) := by
      rw [mul_sum]; exact sum_congr rfl (fun _ _ => by ring)
    _ ≤ ∑ q ∈ Q, Real.log q * (((residuePrimes X q).card : ℝ) + E) :=
      sum_le_sum fun q hq => mul_le_mul_of_nonneg_left (hpt q hq) (Real.log_natCast_nonneg q)
    _ = (∑ q ∈ Q, Real.log q * ((residuePrimes X q).card : ℝ)) + (∑ q ∈ Q, Real.log q) * E := by
      simp only [mul_add, sum_add_distrib, sum_mul]
    _ ≤ primeProgressionWeight X (1/2) + (Real.log 4 * y) * E := add_le_add
      (sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ =>
        mul_nonneg (Real.log_natCast_nonneg q) (Nat.cast_nonneg _)))
      (mul_le_mul_of_nonneg_right htheta hE)
    _ = _ := by dsimp only [E, y]; ring

open Filter in
private theorem small_moduli_lower (hcount : PrimeCountInput) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, (1/2 - ε) * X ≤ primeProgressionWeight X (1/2) := by
  obtain ⟨C, hC, hAP⟩ := hcount
  let s : ℝ := 1/2 - min (ε/2) (1/4)
  have hd : 0 < 1/2 - s := by dsimp [s]; linarith [lt_min (half_pos hε) (show (0:ℝ)<1/4 by norm_num)]
  have hs : 0 ≤ s := by dsimp [s]; linarith [min_le_right (ε/2) (1/4:ℝ)]
  have ht : 1/2 - ε < s := by dsimp [s]; linarith [min_le_left (ε/2) (1/4:ℝ)]
  have herr : Tendsto (fun n : ℕ => (Real.log (n : ℝ))^2 / (n : ℝ) ^ (1/2 - s)) atTop (nhds 0) := by
    have h := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) hd).tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa only [Function.comp_def, Real.rpow_two] using h
  have hlim := ((tendsto_primesTo_log_div.const_mul s).sub
    (tendsto_primesTo_div.const_mul (Real.log 4+4))).sub (herr.const_mul (C * Real.log 4))
  simp only [mul_one, mul_zero, sub_zero] at hlim
  filter_upwards [eventually_ge_atTop 2, hlim.eventually_const_lt ht] with X hX hclose
  have hx : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have h := small_moduli_lower_finite hC.le hX hs (by linarith : s ≤ 1/2) (hAP X · hX)
  have hpow : Real.sqrt X * (X : ℝ) ^ s = X / (X : ℝ) ^ (1/2 - s) := by
    apply (eq_div_iff (Real.rpow_pos_of_pos hx _).ne').mpr
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx, ← Real.rpow_add hx,
      show (1/2:ℝ) + s + (1/2-s) = 1 by ring, Real.rpow_one]
  rw [hpow] at h
  field_simp [hx.ne', (Real.rpow_pos_of_pos hx (1/2-s)).ne'] at hclose h
  rw [show (1-2*s)/2 = 1/2-s by ring] at hclose h
  have htsp : 0 < (X : ℝ) ^ (1/2-s) := Real.rpow_pos_of_pos hx _
  apply le_of_mul_le_mul_right (a := (X : ℝ) ^ (1/2-s))
  · nlinarith only [hclose.le, h]
  · exact htsp

private theorem split_primeProgressionWeight {X : ℕ} (hX : 1 ≤ X)
    {s t : ℝ} (hst : s ≤ t) :
    primeProgressionWeight X t = primeProgressionWeight X s + bandWeight X s t := by
  classical
  let Q := (primesTo X).filter (fun q : ℕ => (q : ℝ) ≤ (X : ℝ) ^ t)
  let early := fun q : ℕ => (q : ℝ) ≤ (X : ℝ) ^ s
  have horder : (X : ℝ) ^ s ≤ (X : ℝ) ^ t :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hX) hst
  have hleft : Q.filter early = (primesTo X).filter (fun q : ℕ => (q : ℝ) ≤ (X : ℝ) ^ s) := by
    ext q
    simp only [Q, early, mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans horder⟩, h.2⟩⟩
  have hright : Q.filter (fun q => ¬ early q) = primeBand X s t := by
    ext q
    simp only [Q, early, primeBand, mem_filter, not_le]
    tauto
  unfold primeProgressionWeight bandWeight
  rw [← hleft, ← hright, sum_filter_add_sum_filter_not]

private theorem upper_with_large_set {X : ℕ} (hX : 2 ≤ X) (S : Finset ℕ) (hsub : S ⊆ primesTo X)
    (hw : ∀ p ∈ S, ∃ q : ℕ, q.Prime ∧ q ∣ p - 1 ∧ (X : ℝ) ^ (3/4:ℝ) < (q : ℝ)) :
    primeProgressionWeight X (677/1000) + (S.card : ℝ) * ((3/4:ℝ) * Real.log X) ≤
      Chebyshev.theta X := by
  classical
  let Q := (primesTo X).filter (fun q : ℕ => (q : ℝ) ≤ (X : ℝ) ^ (677/1000:ℝ))
  let L := (3/4:ℝ) * Real.log X
  have hx : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hxpos : (0 : ℝ) < X := lt_of_lt_of_le zero_lt_one hx
  have hQ : ∀ q ∈ Q, q.Prime := fun q hq => (mem_filter.mp (mem_filter.mp hq).1).2
  have hrow (p : ℕ) (hp : p ∈ primesTo X) :
      divisorPrimeLogs Q p + (if p ∈ S then L else 0) ≤ Real.log ((p-1:ℕ) : ℝ) := by
    have hpr : p.Prime := (mem_filter.mp hp).2
    by_cases hpS : p ∈ S
    · rw [ite_eq_left hpS]
      obtain ⟨q, hq, hd, hlarge⟩ := hw p hpS
      have hqQ : q ∉ Q := fun hm => (not_lt_of_ge
        ((mem_filter.mp hm).2.trans (Real.rpow_le_rpow_of_exponent_le hx (by norm_num)))) hlarge
      have hmod : Nat.mod p q = Nat.mod 1 q := ((Nat.modEq_iff_dvd' hpr.one_le).mpr hd).symm
      have hlog := Real.log_le_log (Real.rpow_pos_of_pos hxpos _) hlarge.le
      rw [Real.log_rpow hxpos] at hlog
      have htotal := prime_divisor_log_le (Q := insert q Q) (fun r hr => by
        rcases mem_insert.mp hr with rfl | hr
        · exact hq
        · exact hQ r hr) hpr
      rw [sum_insert hqQ, ite_eq_left hmod] at htotal
      unfold divisorPrimeLogs
      dsimp only [L]
      linarith only [htotal, hlog]
    · rw [ite_eq_right hpS, add_zero]
      exact prime_divisor_log_le hQ hpr
  have hff : (primesTo X).filter (fun p => p ∈ S) = S := by
    ext p
    exact mem_filter.trans ⟨And.right, fun hp => ⟨hsub hp, hp⟩⟩
  calc
    _ = (∑ p ∈ primesTo X, divisorPrimeLogs Q p) + (S.card : ℝ) * L := by
      rw [primeProgressionWeight, modulus_weight_by_prime]
    _ = ∑ p ∈ primesTo X, (divisorPrimeLogs Q p + if p ∈ S then L else 0) := by
      rw [sum_add_distrib, ← sum_filter, hff, sum_const, nsmul_eq_mul]
    _ ≤ _ := (sum_le_sum hrow).trans (shifted_log_bounds X).2

open Filter in
private theorem middle_of_large_factors (hcount : PrimeCountInput) (S : ℕ → Finset ℕ)
    (hsub : ∀ X, S X ⊆ primesTo X)
    (hw : ∀ X p, p ∈ S X → ∃ q : ℕ, q.Prime ∧ q ∣ p - 1 ∧ (X : ℝ) ^ (3/4:ℝ) < (q : ℝ))
    {c : ℝ} (hc : 0 < c)
    (hdensity : ∀ᶠ X : ℕ in atTop, c * ((X : ℝ) / Real.log X) ≤ ((S X).card : ℝ)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ X : ℕ in atTop, middleWeight X (677/1000) ≤ (1/2 - 3*ε) * X := by
  let ε := c/8
  have hε : 0 < ε := by dsimp [ε]; positivity
  refine ⟨ε, hε, ?_⟩
  have hpnt := (Chebyshev.tendsto_theta_div_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_lt_const (show 1 < 1+ε by linarith)
  filter_upwards [eventually_ge_atTop 2, hdensity, small_moduli_lower hcount hε, hpnt]
    with X hX hN hsmall htheta
  have hx : 1 < (X : ℝ) := by exact_mod_cast (show 1 < X by omega)
  have hxpos : (0 : ℝ) < X := by linarith
  have hlog := Real.log_pos hx
  have htop : Chebyshev.theta X < (1+ε) * X := (div_lt_iff₀ hxpos).mp htheta
  have hN' : c * X ≤ ((S X).card : ℝ) * Real.log X := by
    apply (div_le_iff₀ hlog).mp
    simpa only [mul_div_assoc] using hN
  have hsum := upper_with_large_set hX (S X) (hsub X) (hw X)
  rw [split_primeProgressionWeight (by omega : 1 ≤ X) (s := 1/2) (by norm_num)] at hsum
  unfold middleWeight
  dsimp only [ε] at *
  nlinarith only [hN', hsmall, htop.le, hsum, mul_nonneg hc.le hxpos.le]

/-- The middle interval is that of equation (7.1) in Baker and Harman,
    “Shifted primes without large prime factors”, Acta Arith. 83 (1998), 331–361. -/
private theorem of_baker_harman_middle_bound {ε : ℝ} (hε : 0 < ε)
    (hmiddle : ∀ᶠ X : ℕ in Filter.atTop,
      middleWeight X (677 / 1000) ≤ (1 / 2 - 3 * ε) * X) :
    (letI := Classical.propDecidable;
      ∃ θ c : ℝ, (2 : ℝ) / 3 < θ ∧ 0 < c ∧
        ∃ X0 : ℕ, 3 ≤ X0 ∧ ∀ X : ℕ, X0 ≤ X →
          c * ((X : ℝ) / Real.log (X : ℝ)) ≤
            (((Finset.Icc 2 X).filter (fun p : ℕ => Nat.Prime p ∧
              ∃ q : ℕ, Nat.Prime q ∧ q ∣ (p - 1) ∧ ((p : ℝ) ^ θ) < (q : ℝ))).card : ℝ)) := by
  classical
  have htotal : ∀ᶠ X : ℕ in Filter.atTop,
      primeProgressionWeight X (677 / 1000) ≤ (1 - 2 * ε) * X := by
    filter_upwards [Filter.eventually_ge_atTop 1, small_moduli_bound hε, hmiddle] with X hX hl hm
    rw [split_primeProgressionWeight hX (s := 1 / 2) (by norm_num)]
    change bandWeight X (1 / 2) (677 / 1000) ≤ _ at hm
    linarith
  obtain ⟨c, hc, X₀, h₀, hcount⟩ := of_prime_progression_bound
    (by norm_num : (0 : ℝ) ≤ 677 / 1000) (by linarith : 1 - 2 * ε < 1) htotal
  refine ⟨677 / 1000, c, by norm_num, hc, X₀, h₀, ?_⟩
  intro X hX
  apply (hcount X hX).trans
  apply Nat.cast_le.mpr
  apply card_le_card
  intro p hp
  obtain ⟨hmem, hw⟩ := mem_filter.mp hp
  obtain ⟨hI, hprime⟩ := mem_filter.mp hmem
  simp only [mem_filter]
  exact ⟨hI, hprime, hw⟩

private theorem completeWithEstimates (hweighted : WeightedAPInput)
    (hmarked : KcSatheShift.Prop118Stmt) : (letI := Classical.propDecidable;
∃ θ c : ℝ, (2 : ℝ) / 3 < θ ∧ 0 < c ∧
  ∃ X0 : ℕ, 3 ≤ X0 ∧
    ∀ X : ℕ, X0 ≤ X →
      c * ((X : ℝ) / Real.log (X : ℝ)) ≤
        (((Finset.Icc 2 X).filter (fun p : ℕ =>
          Nat.Prime p ∧
          ∃ q : ℕ, Nat.Prime q ∧ q ∣ (p - 1) ∧ ((p : ℝ) ^ θ) < (q : ℝ))).card : ℝ)) := by
  classical
  obtain ⟨c, hc, hd⟩ := FouvryCofactors.densityOfMarkedProgressions hmarked
  have hsub (X : ℕ) : FouvryCofactors.largeSet X ⊆ primesTo X := by
    intro p hp
    obtain ⟨hI, hpr, _⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hI, hpr⟩
  have hw (X p : ℕ) (hp : p ∈ FouvryCofactors.largeSet X) :
      ∃ q : ℕ, q.Prime ∧ q ∣ p - 1 ∧ (X : ℝ) ^ (3 / 4 : ℝ) < (q : ℝ) :=
    (mem_filter.mp hp).2.2
  obtain ⟨ε, hε, hm⟩ := middle_of_large_factors (countInput_of_weightedAP hweighted)
    FouvryCofactors.largeSet hsub hw hc hd
  exact of_baker_harman_middle_bound hε hm

end FouvryShifted

theorem Conjectures.Goldbach.Fouvry1984ShiftedPrimeLargestPrimeFactorTwoThirds : (letI := Classical.propDecidable;
∃ θ c : ℝ, (2 : ℝ) / 3 < θ ∧ 0 < c ∧
  ∃ X0 : ℕ, 3 ≤ X0 ∧
    ∀ X : ℕ, X0 ≤ X →
      c * ((X : ℝ) / Real.log (X : ℝ)) ≤
        (((Finset.Icc 2 X).filter (fun p : ℕ =>
          Nat.Prime p ∧
          ∃ q : ℕ, Nat.Prime q ∧ q ∣ (p - 1) ∧ ((p : ℝ) ^ θ) < (q : ℝ))).card : ℝ)) :=
  FouvryShifted.completeWithEstimates KcSatheShift.grh_primes_ap KcSatheShift.prop118_shift_proof
