import Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.PrimeDistributionChebyshev
import Conjectures.Goldbach.Ogp01Maass.Part5Rankin
import Conjectures.Goldbach.Ms03WeightedBonferroniAndTwoClassApSieve

open Finset Filter
noncomputable section
namespace MaassReduction


lemma hit_range (h : ℤ) (n p : ℕ) : 0 ≤ hit h n p ∧ hit h n p ≤ 1 := by
  unfold hit
  split <;> norm_num

def sievePrice (P : Finset ℕ) (ρ : ℕ → ℝ) (m : ℕ) (A E : ℝ) :=
  A * ((∏ p ∈ P, (1 - ρ p)) +
    ((P.sum ρ) ^ (2*m+1)) / (Nat.factorial (2*m+1) : ℝ)) +
  ∑ k ∈ Icc 0 (2*m), (Nat.choose P.card k : ℝ) * E

-- Weighted form of the layer argument in Ms03WeightedBonferroniAndTwoClassApSieve.
theorem weighted_sieve {P T : Finset ℕ} {W ρ : ℕ → ℝ} {m : ℕ} {A E : ℝ} {h : ℤ}
    (hW : ∀ n ∈ T, 0 ≤ W n) (hA : 0 ≤ A) (hρ : ∀ p ∈ P, 0 ≤ ρ p ∧ ρ p ≤ 1)
    (hAP : ∀ J ⊆ P, J.card ≤ 2*m →
      |(∑ n ∈ T, W n * ∏ p ∈ J, hit h n p) - A * (∏ p ∈ J, ρ p)| ≤ E) :
    ∑ n ∈ T, W n * ∏ p ∈ P, (1 - hit h n p) ≤ sievePrice P ρ m A E := by
  let e := fun (x : ℕ → ℝ) (k : ℕ) => ∑ J ∈ P.powersetCard k, ∏ p ∈ J, x p
  let b := fun x => ∑ k ∈ Icc 0 (2*m), (-1:ℝ)^k * e x k
  have layer (k : ℕ) (hk : k ≤ 2*m) :
      |(∑ n ∈ T, W n * e (hit h n) k) - A * e ρ k| ≤ Nat.choose P.card k * E := by
    simp only [e, Finset.mul_sum]
    rw [sum_comm, ← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _J ∈ P.powersetCard k, E := by
        refine sum_le_sum fun J hJ => hAP J (mem_powersetCard.mp hJ).1 ?_
        exact (mem_powersetCard.mp hJ).2.trans_le hk
      _ = _ := by rw [sum_const, nsmul_eq_mul, card_powersetCard]
  have signed (k : ℕ) (hk : k ≤ 2*m) :
      (∑ n ∈ T, W n * ((-1:ℝ)^k * e (hit h n) k)) ≤
        A * ((-1:ℝ)^k * e ρ k) + Nat.choose P.card k * E := by
    simp only [mul_left_comm _ ((-1:ℝ)^k), ← Finset.mul_sum]
    rw [← sub_le_iff_le_add', ← mul_sub]
    apply (le_abs_self _).trans
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact layer k hk
  have main : b ρ ≤ (∏ p ∈ P, (1 - ρ p)) +
      ((P.sum ρ) ^ (2*m+1)) / (Nat.factorial (2*m+1) : ℝ) := by
    have hb := (MS789.bon P ρ (2*m) hρ).2.2
    exact sub_le_iff_le_add'.mp ((le_abs_self _).trans (hb.1.trans hb.2))
  calc
    _ ≤ ∑ n ∈ T, W n * b (hit h n) := sum_le_sum fun n hn =>
        mul_le_mul_of_nonneg_left (MS789.bon P (hit h n) m (fun p _ => hit_range h n p)).1 (hW n hn)
    _ = ∑ k ∈ Icc 0 (2*m), ∑ n ∈ T, W n * ((-1:ℝ)^k * e (hit h n) k) := by
      unfold b
      simp only [Finset.mul_sum]
      rw [sum_comm]
    _ ≤ ∑ k ∈ Icc 0 (2*m), (A * ((-1:ℝ)^k * e ρ k) + Nat.choose P.card k * E) :=
      sum_le_sum fun k hk => signed k (mem_Icc.mp hk).2
    _ = A * b ρ + ∑ k ∈ Icc 0 (2*m), (Nat.choose P.card k : ℝ) * E := by
      rw [sum_add_distrib, ← Finset.mul_sum]
    _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_left main hA) _

lemma unmarked_upper {X : ℝ} (hX : 0 ≤ X) {a : ℕ → ℂ} {h : ℤ}
    {Q P : Finset ℕ} {W : ℕ → ℝ} (hPQ : P ⊆ Q)
    (hW : ∀ n : ℕ, 0 ≤ W n) (hmajor : ∀ n ∈ Icc 1 ⌊X⌋₊, ‖a n‖^2 ≤ W n) :
    ∑ n ∈ (Icc 1 ⌊X⌋₊).filter (fun n : ℕ => tags Q ((n:ℤ)+h).toNat = 0 ∧ 0 < (n:ℤ)+h), ‖a n‖^2 ≤
      ∑ n ∈ Icc 1 ⌊2*X⌋₊, W n * ∏ p ∈ P, (1 - hit h n p) := by
  let S := (Icc 1 ⌊X⌋₊).filter (fun n : ℕ => tags Q ((n:ℤ)+h).toNat = 0 ∧ 0 < (n:ℤ)+h)
  have hs : S ⊆ Icc 1 ⌊2*X⌋₊ := (filter_subset _ _).trans
    (Icc_subset_Icc le_rfl (Nat.floor_mono (by linarith : X ≤ 2*X)))
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs fun n _ _ =>
    mul_nonneg (hW n) (prod_nonneg fun p _ => sub_nonneg.mpr (hit_range h n p).2))
  refine sum_le_sum fun n hn => ?_
  obtain ⟨hn', ht, hnpos⟩ := mem_filter.mp hn
  have vanish (p : ℕ) (hp : p ∈ P) : ¬ (p:ℤ) ∣ (n:ℤ)+h := by
    intro hd
    have hdiv : p ∣ ((n:ℤ)+h).toNat := by
      rw [← Int.natCast_dvd_natCast, Int.toNat_of_nonneg hnpos.le]
      exact hd
    have hm : p ∈ Q.filter (fun r => r ∣ ((n:ℤ)+h).toNat) := mem_filter.mpr ⟨hPQ hp,hdiv⟩
    exact (Nat.ne_of_gt (card_pos.mpr ⟨p,hm⟩)) ht
  have eq : (∏ p ∈ P, (1 - hit h n p)) = 1 :=
    prod_eq_one (fun p hp => by simp [hit, vanish p hp])
  rw [eq, mul_one]
  exact hmajor n hn'

def sievePrimes (N : ℕ) (X : ℝ) (h : ℤ) :=
  (pool X).filter fun p => ¬ p ∣ N ∧ ¬ (p:ℤ) ∣ h

def sieveOrder (X : ℝ) := ⌈16 * Real.log (Real.log X)⌉₊

def apCost (X D L : ℝ) :=
  L * X^(3/4:ℝ) * (ceilingZ X ^ (2 * sieveOrder X))^D

lemma sieve_modulus {X : ℝ} (hx : 1 < X) {J : Finset ℕ}
    (hP : J ⊆ pool X) (hcard : J.card ≤ 2 * sieveOrder X) :
    ∏ p ∈ J, (p:ℝ) ≤ ceilingZ X ^ (2 * sieveOrder X) := by
  have hz : 1 ≤ ceilingZ X := Real.one_le_exp (div_nonneg (Real.log_pos hx).le (sq_nonneg _))
  refine le_trans ?_ (pow_le_pow_right₀ hz hcard)
  rw [← Finset.prod_const]
  exact prod_le_prod₀ (fun p _ => Nat.cast_nonneg _) (fun p hp => (pool_mem (hP hp)).2.2)

open AnalyticNumberTheory.PrimeDistribution

def reciprocalMass (P : Finset ℕ) := ∑ p ∈ P, (p:ℝ)⁻¹

lemma reciprocal_mono {P Q : Finset ℕ} (h : P ⊆ Q) : reciprocalMass P ≤ reciprocalMass Q :=
  sum_le_sum_of_subset_of_nonneg h (fun p _ _ => by positivity)

lemma pool_mass {X : ℝ} (hx : 1 < X) (hy : 1 ≤ Real.log (Real.log X))
    (hs : Real.log (Real.log X)^2 ≤ Real.log X) :
    let y := Real.log (Real.log X)
    y - 4 * Real.log y - 4 * mertensOneBound ≤ reciprocalMass (pool X) ∧
    reciprocalMass (pool X) ≤ y + meisselMertensConstant + 2 * mertensOneBound := by
  intro y
  have h1 : 1 ≤ y := hy
  have hy0 : 0 < y := by linarith
  have h2 : 1 ≤ y^2 := one_le_pow₀ h1
  have hz : 1 ≤ Real.log X / y^2 := (le_div_iff₀ (by positivity)).mpr (by simpa using hs)
  have hw : 2 ≤ floorW X := by
    change 2 ≤ Real.exp (y^2)
    linarith [Real.add_one_le_exp (y^2)]
  have hz' : 2 ≤ ceilingZ X := by
    change 2 ≤ Real.exp (Real.log X / y^2)
    linarith [Real.add_one_le_exp (Real.log X / y^2)]
  let P := Nat.primesLE ⌊ceilingZ X⌋₊
  let W := Nat.primesLE ⌊floorW X⌋₊
  have eq : pool X = P \ W := by
    apply Finset.ext
    intro p
    rw [Finset.mem_sdiff]
    simp only [pool,P,W,mem_filter,mem_Icc,Nat.mem_primesLE,Nat.le_floor_iff
      (show 0 ≤ floorW X by linarith)]
    constructor
    · rintro ⟨⟨_,h⟩,hp,hl⟩
      exact ⟨⟨h,hp⟩,fun hh => hl.not_ge hh.1⟩
    · rintro ⟨⟨h,hp⟩,hn⟩
      exact ⟨⟨hp.one_le,h⟩,hp,lt_of_not_ge fun hh => hn ⟨hh,hp⟩⟩
  have hmain := abs_mertens_two_sub_le hz'
  have hsmall := abs_mertens_two_sub_le hw
  have hwlog : Real.log (floorW X) = y^2 := Real.log_exp _
  have hzlog : Real.log (ceilingZ X) = Real.log X / y^2 := Real.log_exp _
  rw [hzlog] at hmain
  rw [hwlog] at hsmall
  have hC : 0 ≤ 2 * mertensOneBound := mul_nonneg (by norm_num) mertensOneBound_pos.le
  obtain ⟨hla,hua⟩ := abs_le.mp (hmain.trans (div_le_self hC hz))
  have hwa := (abs_le.mp (hsmall.trans (div_le_self hC h2))).2
  rw [Real.log_div (Real.log_pos hx).ne' (by positivity), Real.log_pow, Nat.cast_ofNat] at hla hua
  rw [Real.log_pow, Nat.cast_ofNat] at hwa
  change -(2*mertensOneBound) ≤ reciprocalMass P - (y-2*Real.log y+meisselMertensConstant) at hla
  change reciprocalMass P - (y-2*Real.log y+meisselMertensConstant) ≤ 2*mertensOneBound at hua
  change reciprocalMass W - (2*Real.log y+meisselMertensConstant) ≤ 2*mertensOneBound at hwa
  have ht : reciprocalMass P ≤ reciprocalMass (pool X) + reciprocalMass W := by
    rw [eq]
    have heq : reciprocalMass P = reciprocalMass (P \ W) + reciprocalMass (P ∩ W) := by
      unfold reciprocalMass
      rw [add_comm,sum_inter_add_sum_sdiff]
    exact heq.le.trans (add_le_add le_rfl (reciprocal_mono inter_subset_right))
  constructor
  · linarith
  · exact (reciprocal_mono (show pool X ⊆ P by rw [eq]; exact sdiff_subset)).trans
      (by linarith [Real.log_nonneg h1])

lemma pool_loss {N : ℕ} {X : ℝ} {h : ℤ} (hN : 0 < N) (hbound : (N:ℝ) ≤ Real.log X)
    (hy : 1 ≤ Real.log (Real.log X)) (hh : 0 < |h|) (hhX : |(h:ℝ)| ≤ X) :
    reciprocalMass (pool X) - 2 ≤ reciprocalMass (sievePrimes N X h) := by
  have hb : 0 < Real.log X := lt_of_lt_of_le (by positivity) hbound
  have hw : Real.log X ≤ floorW X := by
    unfold floorW
    exact (Real.exp_log hb).symm.le.trans (Real.exp_le_exp.mpr (by nlinarith))
  let P := (pool X).filter (· ∣ h.natAbs)
  have hpos : 0 < h.natAbs := Int.natAbs_pos.mpr (abs_pos.mp hh)
  have hc : P.card ≤ Nat.log 2 h.natAbs :=
    tags_bound (fun _ hi => (pool_mem hi).1) (Subset.refl _) (mem_Icc.mpr ⟨hpos,le_rfl⟩)
  have hpow : (2:ℝ)^P.card ≤ X := by
    refine le_trans ?_ (show (h.natAbs:ℝ) ≤ X by simpa using hhX)
    exact_mod_cast (pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) hc).trans
      (Nat.pow_log_le_self 2 hpos.ne')
  have ht := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at ht
  have hm : reciprocalMass P ≤ 2 := by
    refine (sum_le_card_nsmul _ _ ((Real.log X)⁻¹) ?_).trans ?_
    · intro p hp
      simpa only [one_div] using one_div_le_one_div_of_le hb (hw.trans (pool_mem (mem_filter.mp hp).1).2.1.le)
    · rw [nsmul_eq_mul, ← div_eq_mul_inv, div_le_iff₀ hb]
      nlinarith only [ht, Real.log_two_gt_d9, Nat.cast_nonneg (α := ℝ) P.card]
  have heq : sievePrimes N X h = pool X \ P := by
    apply Finset.ext
    intro p
    rw [Finset.mem_sdiff]
    simp only [sievePrimes,P,mem_filter]
    constructor
    · rintro ⟨hi,_,hn⟩
      exact ⟨hi,fun hd => hn (Int.natAbs_dvd_natAbs.mp (by simpa using hd.2))⟩
    · rintro ⟨hi,hn⟩
      have hlt : (N:ℝ) < (p:ℝ) := (hbound.trans hw).trans_lt (pool_mem hi).2.1
      exact ⟨hi,fun hd => hlt.not_ge (Nat.cast_le.mpr (Nat.le_of_dvd hN hd)),
        fun hd => hn ⟨hi,by simpa using Int.natAbs_dvd_natAbs.mpr hd⟩⟩
  rw [heq, reciprocalMass, reciprocalMass, sum_sdiff_eq_sub (show P ⊆ pool X from filter_subset _ _)]
  exact sub_le_sub_left hm _

-- The density comes from the reduced progression, with level and shift primes omitted.
theorem sieve_density {N : ℕ} (hN : 0 < N) {L ε δ : ℝ} (hδ : 0 < δ) (hL : 0 < L) (he : 0 < ε)
    {ρ : ℕ → ℝ}
    (hr : ∀ p : ℕ, p.Prime → ¬p ∣ N → 0 ≤ ρ p ∧ ρ p ≤ 1 ∧
      |ρ p - 1 / (p:ℝ)| ≤ L / (p:ℝ)^(1+δ)) :
    ∀ᶠ X : ℝ in atTop, ∀ h : ℤ, 0 < |h| → |(h:ℝ)| ≤ X →
      (1 - ε) * Real.log (Real.log X) ≤ (sievePrimes N X h).sum ρ ∧
      (sievePrimes N X h).sum ρ ≤ 2 * Real.log (Real.log X) := by
  let v := fun n : ℕ => L / (n:ℝ)^(1+δ)
  let K := ∑' n : ℕ, v n
  have hv : Summable v := by
    simpa only [v,div_eq_mul_inv] using
      (Real.summable_nat_rpow_inv.mpr (by linarith : (1:ℝ) < 1+δ)).mul_left L
  have ht := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  filter_upwards [eventually_gt_atTop (1:ℝ), ht.eventually_ge_atTop 1,
    Real.tendsto_log_atTop.eventually_ge_atTop N,
    ht.eventually_ge_atTop ((4*mertensOneBound + 2 + K)/(ε/2)),
    ht.eventually_ge_atTop (meisselMertensConstant + 2*mertensOneBound + K),
    ht.eventually (Real.isLittleO_log_id_atTop.bound (by positivity : 0 < ε/8)),
    ht.eventually ((Real.tendsto_exp_div_pow_atTop 2).eventually_ge_atTop 1)]
    with X hx hy hb hlo hhi hlog hs h hh hhX
  let y := Real.log (Real.log X)
  change 1 ≤ y at hy
  have hy0 : 0 < y := by linarith
  change 1 ≤ Real.exp y / y^2 at hs
  rw [le_div_iff₀ (by positivity), one_mul, show Real.exp y = Real.log X from
    Real.exp_log (Real.log_pos hx)] at hs
  change (4*mertensOneBound + 2 + K)/(ε/2) ≤ y at hlo
  rw [div_le_iff₀ (by positivity)] at hlo
  change meisselMertensConstant + 2*mertensOneBound + K ≤ y at hhi
  change ‖Real.log y‖ ≤ ε/8 * ‖y‖ at hlog
  rw [Real.norm_of_nonneg (Real.log_nonneg hy),Real.norm_of_nonneg hy0.le] at hlog
  let P := sievePrimes N X h
  have hab : |P.sum ρ - reciprocalMass P| ≤ K := by
    rw [reciprocalMass, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
      (hv.sum_le_tsum P (fun n _ => by unfold v; positivity)))
    refine sum_le_sum fun p hp => ?_
    obtain ⟨hip,hn,_⟩ := mem_filter.mp hp
    simpa only [v,one_div] using (hr p (pool_mem hip).1 hn).2.2
  obtain ⟨hl,hu⟩ := abs_le.mp hab
  obtain ⟨h₁,h₂⟩ := pool_mass hx hy hs
  have h₃ := pool_loss hN hb hy hh hhX
  have h₄ := reciprocal_mono (show P ⊆ pool X from filter_subset _ _)
  change y - 4 * Real.log y - 4 * mertensOneBound ≤ reciprocalMass (pool X) at h₁
  change reciprocalMass (pool X) ≤ y + meisselMertensConstant + 2*mertensOneBound at h₂
  change reciprocalMass (pool X) - 2 ≤ reciprocalMass P at h₃
  change (1-ε)*y ≤ P.sum ρ ∧ P.sum ρ ≤ 2*y
  constructor
  · linarith only [h₁,h₃,hlog,hlo,hl]
  · linarith only [h₂,h₄,hhi,hu]

-- Variant of DeltaShift.factorial_loss with linear mass rather than twice the mass.
lemma sieve_factorial {s y : ℝ} {k : ℕ} (hy : 1 ≤ y) (hs : 0 ≤ s)
    (hu : s ≤ 2*y) (hk : 32*y ≤ (k:ℝ)) :
    s^k / (Nat.factorial k:ℝ) ≤ Real.exp (-y) := by
  have hlow : Real.exp ((k:ℝ)/2) ≤ (2:ℝ)^k := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num), Real.exp_le_exp]
    nlinarith [Real.log_two_gt_d9, Nat.cast_nonneg (α := ℝ) k]
  have h1 := Real.pow_div_factorial_le_exp (2*s) (by positivity) k
  rw [mul_pow, mul_div_assoc] at h1
  refine le_of_mul_le_mul_left ?_ (by positivity : (0:ℝ) < 2^k)
  refine h1.trans (le_trans ?_ (mul_le_mul_of_nonneg_right hlow (Real.exp_pos _).le))
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith

lemma sieve_count_cost {X D L : ℝ} {P : Finset ℕ}
    (hD : 0 < D) (hl : 0 < L) (hx : 1 < X)
    (hy : 1000 * (D+1) ≤ Real.log (Real.log X))
    (hs : Real.log (Real.log X) ^ 2 ≤ Real.log X) (hp : P ⊆ pool X) :
    (∑ k ∈ Icc 0 (2*sieveOrder X), (Nat.choose P.card k : ℝ) * apCost X D L) ≤
      L * X * Real.exp (-Real.log (Real.log X)) := by
  let y := Real.log (Real.log X)
  let b := Real.log X
  let m := 2 * sieveOrder X
  have hX : 0 < X := by linarith
  have hb : 0 < b := Real.log_pos hx
  change 1000 * (D+1) ≤ y at hy
  change y^2 ≤ b at hs
  have hy1 : 1 ≤ y := by linarith
  have hy0 : 0 < y := by linarith
  have hm : (m:ℝ) ≤ 34*y := by
    unfold m sieveOrder
    push_cast
    have hr := Nat.ceil_lt_add_one (by positivity : 0 ≤ 16*y)
    change 2 * (⌈16*y⌉₊:ℝ) ≤ 34*y
    linarith
  have hc : (P.card:ℝ) ≤ ceilingZ X := by
    refine le_trans (Nat.cast_le.mpr (card_le_card (hp.trans (filter_subset _ _)))) ?_
    rw [Nat.card_Icc, Nat.add_sub_cancel]
    exact Nat.floor_le (Real.exp_pos _).le
  have hz : 1 ≤ ceilingZ X := Real.one_le_exp (div_nonneg hb.le (sq_nonneg _))
  have hZ := zero_lt_one.trans_le hz
  have hsum : (∑ k ∈ Icc 0 m, (Nat.choose P.card k : ℝ) * apCost X D L) ≤
      Real.exp m * ((ceilingZ X)^m * apCost X D L) := by
    refine (sum_le_card_nsmul _ _ ((ceilingZ X)^m * apCost X D L) ?_).trans ?_
    · intro k hk
      have hn : 0 ≤ apCost X D L := by unfold apCost; positivity
      refine mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (Nat.choose_le_pow P.card k)).trans ?_) hn
      rw [Nat.cast_pow]
      exact (pow_le_pow_left₀ (by positivity) hc k).trans (pow_le_pow_right₀ hz (mem_Icc.mp hk).2)
    · rw [nsmul_eq_mul, Nat.card_Icc, Nat.sub_zero, Nat.cast_add, Nat.cast_one]
      exact mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (by unfold apCost; positivity)
  refine hsum.trans ?_
  have hm' : ((m:ℝ) * (b / y^2)) * (D+1) ≤ b/10 := by
    calc
      _ = b * ((m:ℝ) * (D+1) / y^2) := by ring
      _ ≤ b * (1/10) := by
        refine mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity : 0 < y^2)).mpr ?_) hb.le
        nlinarith only [mul_le_mul_of_nonneg_left hy hy0.le, mul_le_mul_of_nonneg_right hm
          (show 0 ≤ D+1 by positivity)]
      _ = _ := by ring
  have hxy : 1000*y ≤ b := by nlinarith [show 1000 ≤ y by linarith]
  change Real.exp m * ((Real.exp (b / y^2))^m *
    (L * X^(3/4:ℝ) * ((Real.exp (b / y^2))^m)^D)) ≤ L * X * Real.exp (-y)
  rw [← Real.exp_nat_mul, Real.rpow_def_of_pos hX, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
  have ht : Real.exp ((m:ℝ) + (m:ℝ)*(b/y^2) + b*(3/4) + (m:ℝ)*(b/y^2)*D) ≤
      Real.exp (b + -y) := Real.exp_le_exp.mpr (by linarith only [hm', hm, hxy, hb])
  have h := mul_le_mul_of_nonneg_left ht hl.le
  rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add, show Real.exp b = X from Real.exp_log hX] at h
  unfold b at *
  linarith only [h]

-- At this depth the total AP error has a fixed power saving.
theorem sieve_price_budget {A D L ε : ℝ} (hA : 0 ≤ A) (hD : 0 < D) (hL : 0 < L)
    (he : 0 < ε) : ∀ᶠ X : ℝ in atTop, ∀ (P : Finset ℕ) (ρ : ℕ → ℝ),
      P ⊆ pool X → (∀ p ∈ P, 0 ≤ ρ p ∧ ρ p ≤ 1) →
      (1 - ε/2) * Real.log (Real.log X) ≤ P.sum ρ →
      P.sum ρ ≤ 2 * Real.log (Real.log X) →
      sievePrice P ρ (sieveOrder X) (A*X) (apCost X D L) ≤ X * Real.log X ^ (-1+ε) := by
  have ht := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  filter_upwards [eventually_gt_atTop (1:ℝ), ht.eventually_ge_atTop (1000 * (D+1)),
    ht.eventually_ge_atTop ((2*A+L)/(ε/2)),
    ht.eventually ((Real.tendsto_exp_div_pow_atTop 2).eventually_ge_atTop 1)]
    with X hx hy hc hs P ρ hp hr hl hu
  let y := Real.log (Real.log X)
  have hb := Real.log_pos hx
  have hx0 : 0 < X := by linarith
  change 1000 * (D+1) ≤ y at hy
  change (2*A+L)/(ε/2) ≤ y at hc
  change 1 ≤ Real.exp y / y^2 at hs
  change (1-ε/2)*y ≤ P.sum ρ at hl
  change P.sum ρ ≤ 2*y at hu
  have hy1 : 1 ≤ y := by linarith
  have hy0 : 0 < y := by linarith
  have hs' : y^2 ≤ Real.log X := by
    rw [le_div_iff₀ (by positivity), one_mul, show Real.exp y = Real.log X from Real.exp_log hb] at hs
    exact hs
  have he' : Real.exp (-y) ≤ Real.exp (y*(-1+ε/2)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hprod : (∏ p ∈ P, (1 - ρ p)) ≤ Real.exp (y*(-1+ε/2)) := by
    calc
      _ ≤ ∏ p ∈ P, Real.exp (-ρ p) := by
        refine prod_le_prod₀ (fun p hi => sub_nonneg.mpr (hr p hi).2) ?_
        intro p _
        linarith only [Real.add_one_le_exp (-ρ p)]
      _ = Real.exp (-(P.sum ρ)) := by rw [← Real.exp_sum, sum_neg_distrib]
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  have hfac := sieve_factorial (k := 2*sieveOrder X + 1) hy1
    (sum_nonneg fun p hi => (hr p hi).1) hu (by
      push_cast
      have hceil : 16*y ≤ (sieveOrder X:ℝ) := Nat.le_ceil _
      linarith)
  have hcost := (sieve_count_cost hD hL hx hy hs' hp).trans
    (mul_le_mul_of_nonneg_left he' (by positivity))
  unfold sievePrice
  refine (add_le_add (mul_le_mul_of_nonneg_left (add_le_add hprod (hfac.trans he'))
    (by positivity : 0 ≤ A*X)) hcost).trans ?_
  rw [Real.rpow_def_of_pos hb]
  have hc' : 2*A+L ≤ Real.exp (y*(ε/2)) :=
    (div_le_iff₀ (by positivity : 0 < ε/2) |>.mp hc).trans
      (by linarith only [Real.add_one_le_exp (y*(ε/2))])
  calc
    _ = X * ((2*A+L) * Real.exp (y*(-1+ε/2))) := by ring
    _ ≤ X * (Real.exp (y*(ε/2)) * Real.exp (y*(-1+ε/2))) := by gcongr
    _ = X * Real.exp (y*(-1+ε)) := by rw [← Real.exp_add]; congr 2; ring

theorem sieve_bound (twist : TwistInput) {N : ℕ} {χ : DirichletCharacter ℂ N} {f : ℂ → ℂ} {a : ℕ → ℂ}
    (H : Form χ f a) (hbnd : SeriesBounds a) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ h : ℤ, 0 < |h| → |(h:ℝ)| ≤ X →
    ∑ n ∈ (Icc 1 ⌊X⌋₊).filter (fun n : ℕ => tags (pool X) ((n:ℤ)+h).toNat = 0 ∧ 0 < (n:ℤ)+h),
      ‖a n‖^2 ≤ X * Real.log X ^ (-1+ε) := by
  obtain ⟨A,D,L,δ,ρ,hA,hD,hL,hδ,hr,hap⟩ := rankin twist H hbnd
  filter_upwards [eventually_gt_atTop 1, hap,
    sieve_density H.level hδ hL (show 0 < ε/2 by positivity) hr,
    sieve_price_budget hA hD hL he] with X hx ha hd hb h hh hhX
  have hx0 : 0 < X := zero_lt_one.trans hx
  obtain ⟨W,hw,hm,hAP⟩ := ha
  let P := sievePrimes N X h
  have hP : P ⊆ pool X := filter_subset _ _
  have hp (p : ℕ) (hp : p ∈ P) : p.Prime ∧ ¬p ∣ N ∧ ¬(p:ℤ) ∣ h :=
    ⟨(pool_mem (hP hp)).1,(mem_filter.mp hp).2⟩
  have hr' (p : ℕ) (hi : p ∈ P) : 0 ≤ ρ p ∧ ρ p ≤ 1 := by
    obtain ⟨hl,hu,_⟩ := hr p (hp p hi).1 (hp p hi).2.1
    exact ⟨hl,hu⟩
  obtain ⟨hl,hu⟩ := hd h hh hhX
  refine (unmarked_upper hx0.le hP hw hm).trans (le_trans ?_ (hb P ρ hP hr' hl hu))
  refine weighted_sieve (fun n _ => hw n) (mul_nonneg hA hx0.le) hr' ?_
  intro J hJ hc
  refine (hAP h J (fun p hi => hp p (hJ hi))).trans ?_
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (prod_nonneg fun _ _ => Nat.cast_nonneg _) (sieve_modulus hx (hJ.trans hP) hc)
      hD.le) (by positivity)

end MaassReduction
end

namespace MaassReduction
open AnalyticNumberTheory.PrimeDistribution

-- The indicator of factored numbers lets the Euler product cover any finite subset.
set_option maxHeartbeats 800000 in
lemma harmonic_factored (M : ℕ) (Q : Finset ℕ) :
    (∑ m ∈ unmarked (Icc 1 M) Q, (m:ℝ)⁻¹) ≤
      Real.exp (2 * reciprocalMass (Nat.primesLE M \ Q)) := by
  let P := Nat.primesLE M \ Q
  let invNat : ℕ →* ℝ := {
    toFun := fun n => (n:ℝ)⁻¹
    map_one' := by simp
    map_mul' := by intro m n; simp [mul_comm] }
  have hn {p : ℕ} (hp : p.Prime) : ‖invNat p‖ < 1 := by
    change ‖(p:ℝ)⁻¹‖ < 1
    rw [Real.norm_of_nonneg (by positivity)]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  have h := hasSum_subtype_iff_indicator.mp
    (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
      (f := invNat) (fun {_} => hn) P).2
  have hnon (i : ℕ) : 0 ≤ (Nat.factoredNumbers P).indicator (⇑invNat) i :=
    Set.indicator_nonneg (fun m _ => inv_nonneg.mpr (Nat.cast_nonneg m)) i
  have hS := sum_le_hasSum (unmarked (Icc 1 M) Q) (fun i _ => hnon i) h
  have heq : P.filter Nat.Prime = P :=
    filter_true_of_mem (fun _ hp => (Nat.mem_primesLE.mp (mem_sdiff.mp hp).1).2)
  rw [heq] at hS
  refine le_trans (le_of_eq ?_) (hS.trans ?_)
  · refine sum_congr rfl fun m hm => ?_
    obtain ⟨hm,ht⟩ := mem_filter.mp hm
    have hn : m ∈ Nat.factoredNumbers P := by
      rw [Nat.mem_factoredNumbers']
      intro p hp hd
      refine mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd (mem_Icc.mp hm).1 hd).trans
        (mem_Icc.mp hm).2,hp⟩,?_⟩
      intro hq
      have hh : p ∈ Q.filter (· ∣ m) := mem_filter.mpr ⟨hq,hd⟩
      exact (Nat.ne_of_gt (card_pos.mpr ⟨p,hh⟩)) ht
    rw [Set.indicator_of_mem hn]
    rfl
  · change (∏ p ∈ P, (1 - (p:ℝ)⁻¹)⁻¹) ≤ Real.exp (2 * ∑ p ∈ P, (p:ℝ)⁻¹)
    rw [mul_sum,Real.exp_sum]
    have hhalf (p : ℕ) (hp : p ∈ P) : (p:ℝ)⁻¹ ≤ 1/2 := by
      have hh := (Nat.mem_primesLE.mp (mem_sdiff.mp hp).1).2.two_le
      rw [← one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hh)
    refine prod_le_prod₀ (fun p hp => inv_nonneg.mpr (by linarith [hhalf p hp])) ?_
    intro p hp
    have h := hhalf p hp
    refine le_trans ?_ (Real.add_one_le_exp _)
    rw [inv_le_iff_one_le_mul₀ (by linarith : 0 < 1 - (p:ℝ)⁻¹)]
    nlinarith [show 0 ≤ (p:ℝ)⁻¹ by positivity]

theorem harmonic_unmarked {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ X : ℝ in atTop, (∑ m ∈ unmarked (Icc 1 ⌊2*X⌋₊) (pool X), (m:ℝ)⁻¹) ≤
      Real.log X ^ δ := by
  let K := 1 + meisselMertensConstant + 6 * mertensOneBound
  have ht := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  filter_upwards [eventually_gt_atTop (1:ℝ), ht.eventually_ge_atTop 1,
    Real.tendsto_log_atTop.eventually_ge_atTop 1, ht.eventually_ge_atTop (K/(δ/4)),
    ht.eventually (Real.isLittleO_log_id_atTop.bound (by positivity : 0 < δ/16)),
    ht.eventually ((Real.tendsto_exp_div_pow_atTop 2).eventually_ge_atTop 1)]
    with X hx hy hb hk hlog hs
  let y := Real.log (Real.log X)
  have hX : 0 < X := by linarith
  have hL := Real.log_pos hx
  change 1 ≤ y at hy
  have hy0 : 0 < y := by linarith
  change 1 ≤ Real.exp y / y^2 at hs
  rw [le_div_iff₀ (by positivity), one_mul, show Real.exp y = Real.log X from Real.exp_log hL] at hs
  change K/(δ/4) ≤ y at hk
  rw [div_le_iff₀ (by positivity)] at hk
  change ‖Real.log y‖ ≤ δ/16 * ‖y‖ at hlog
  rw [Real.norm_of_nonneg (Real.log_nonneg hy),Real.norm_of_nonneg hy0.le] at hlog
  have hp : pool X ⊆ Nat.primesLE ⌊2*X⌋₊ := by
    intro p hi
    obtain ⟨hpr,_,hu⟩ := pool_mem hi
    refine Nat.mem_primesLE.mpr ⟨Nat.le_floor (hu.trans ?_),hpr⟩
    have hz : ceilingZ X ≤ X := (Real.exp_le_exp.mpr (div_le_self hL.le
      (show 1 ≤ y^2 from one_le_pow₀ hy))).trans_eq (Real.exp_log hX)
    linarith
  have hll : 1 ≤ Real.log (2*X) := hb.trans (Real.log_le_log hX (by linarith))
  have hupper := (abs_le.mp (abs_mertens_two_sub_le (by linarith : 2 ≤ 2*X))).2.trans
    (div_le_self (mul_nonneg (by norm_num) mertensOneBound_pos.le) hll)
  have hl : Real.log (Real.log (2*X)) ≤ 1 + y := by
    have hu : Real.log (2*X) ≤ 2 * Real.log X := by
      rw [Real.log_mul (by norm_num) hX.ne']
      linarith [Real.log_two_lt_d9]
    refine (Real.log_le_log (by linarith) hu).trans ?_
    rw [Real.log_mul (by norm_num) hL.ne']
    unfold y
    linarith [Real.log_two_lt_d9]
  have hlow : y - 4 * Real.log y - 4 * mertensOneBound ≤ reciprocalMass (pool X) :=
    (pool_mass hx hy hs).1
  refine (harmonic_factored _ _).trans ?_
  rw [Real.rpow_def_of_pos hL,Real.exp_le_exp,reciprocalMass,sum_sdiff_eq_sub hp]
  change 2 * ((_ : ℝ) - reciprocalMass (pool X)) ≤ y * δ
  unfold K at hk
  linarith only [hk, hlog, hupper, hl, hlow]

end MaassReduction
