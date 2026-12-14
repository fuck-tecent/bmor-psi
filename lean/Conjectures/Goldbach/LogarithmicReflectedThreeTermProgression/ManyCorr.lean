import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.Cluster.CorrUnion
import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.Cluster.MonAP

/-! A uniform bound for products of normalized sparse polynomials.
We extend the denominator accounting of FixedCluster.CorrUnion and
FixedCluster.corr4 to a variable number of factors. Denominator one
can now carry any constant of absolute value at most two. -/

namespace ShortAP
open Finset FixedCluster FixedCluster.Corr

namespace Many

variable {ι : Type} [Fintype ι] {D V L U b r : ℕ} {Z d : ι → ℕ}
    {A : ι → Finset ℤ} {C : ℝ}

private theorem many_charge_primes (hk : Fintype.card ι ≤ r) (hC : 1 ≤ C) (d : ι → ℕ) :
    charge C d ≤ 2^r * (C^r) ^ (primes d).card := by
  have h : 0 ≤ C := zero_le_one.trans hC
  calc
    _ ≤ ∏ _i : ι, (2 * C ^ (primes d).card) := by
      refine prod_le_prod₀ (fun _ _ => by positivity) fun i _ => ?_
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hC (card_le_card (primes_sub d i)))
        (by norm_num)
    _ ≤ (2 * C ^ (primes d).card) ^ r := by
      rw [prod_const, card_univ]
      exact pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le (by norm_num)
        (one_le_pow₀ hC)) hk
    _ = _ := by rw [mul_pow, ← pow_mul, mul_comm (primes d).card, pow_mul]

private theorem many_charge_den (hk : Fintype.card ι ≤ r) (hC : 1 ≤ C) (hD : C ≤ D)
    (hd : ∀ i, d i ∈ den D (Z i)) :
    charge C d ≤ 2^r * ∏ i, (d i : ℝ) := by
  have h : 0 ≤ C := zero_le_one.trans hC
  have hc : ∀ i, C ^ (d i).primeFactors.card ≤ (d i : ℝ) := by
    intro i
    rcases den_mem (hd i) with h' | h'
    · simp [h']
    · exact pow_card_le_of_mem_ds h' h hD
  unfold charge
  rw [prod_mul_distrib, prod_const, card_univ]
  have htwo : (2 : ℝ)^Fintype.card ι ≤ 2^r :=
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk)
  exact mul_le_mul htwo (prod_le_prod₀ (fun _ _ => by positivity) fun i _ => hc i)
    (prod_nonneg fun _ _ => by positivity) (by positivity)

private theorem fibre_card {s : Finset (ι → ℕ)} (hk : Fintype.card ι ≤ r)
    (hs : ∀ d ∈ s, ∀ i, d i ∈ den D (Z i)) (P : Finset ℕ) :
    (s.filter (fun d => primes d = P)).card ≤ (2^r) ^ P.card := by
  classical
  let φ : (ι → ℕ) → ι → Finset ℕ := fun d i => (d i).primeFactors
  calc
    _ ≤ (Fintype.piFinset fun _ : ι => P.powerset).card := by
      apply card_le_card_of_injOn φ
      · intro d hd
        obtain ⟨-, he⟩ := mem_filter.mp hd
        exact Fintype.mem_piFinset.mpr fun i => mem_powerset.mpr (he ▸ primes_sub d i)
      · intro a ha b hb e
        funext i
        have h₁ := (den_good (hs a (mem_filter.mp ha).1 i)).2
        have h₂ := (den_good (hs b (mem_filter.mp hb).1 i)).2
        have he : (a i).primeFactors = (b i).primeFactors := congrFun e i
        rw [← Nat.prod_primeFactors_of_squarefree h₁, he,
          Nat.prod_primeFactors_of_squarefree h₂]
    _ ≤ (2 ^ P.card) ^ r := by
      rw [Fintype.card_piFinset, prod_const, card_univ, card_powerset]
      exact Nat.pow_le_pow_right (by positivity) hk
    _ = _ := by rw [← pow_mul, mul_comm P.card, pow_mul]

private theorem factor_le {B : ℝ} (hB : 0 ≤ B) (V : ℕ) {p : ℕ} (hp : p.Prime) :
    1 + B * localBound V p ≤
      1 + 3 * B / ((p : ℝ) - 1)^2 +
        (if p ∣ V then 3 * B / ((p : ℝ) - 1) else 0) := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h : 0 < (p : ℝ) - 1 := by linarith
  unfold localBound
  split
  · have hh : 0 ≤ B / ((p : ℝ) - 1) := by positivity
    simp only [div_eq_mul_inv, ← inv_pow] at hh ⊢
    linarith only [hh]
  · simp only [div_eq_mul_inv, ← inv_pow]
    exact le_of_eq (by ring)

private theorem sum_primes_le (D M V : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    (∑ t ∈ ((Nat.primesLE M).filter (D<·)).powerset.erase ∅,
      ∏ p ∈ t, B * localBound V p) ≤ corrEuler D M V (3 * B) - 1 := by
  let P := (Nat.primesLE M).filter (D<·)
  let g : ℕ → ℝ := fun p => B * localBound V p
  have h : ∅ ∈ P.powerset := mem_powerset.mpr (empty_subset _)
  rw [le_sub_iff_add_le]
  calc
    _ = ∑ t ∈ P.powerset, ∏ p ∈ t, g p := by
      simpa only [prod_empty] using sum_erase_add _ (fun t => ∏ p ∈ t, g p) h
    _ = ∏ p ∈ P, (1 + g p) := (prod_one_add P).symm
    _ ≤ _ := by
      refine prod_le_prod₀ ?_ fun _ hp => factor_le hB V (Nat.prime_of_mem_primesLE
        (mem_filter.mp hp).1)
      intro p hp
      have hh := localBound_nonneg V (Nat.prime_of_mem_primesLE (mem_filter.mp hp).1).two_le
      dsimp [g]
      positivity

private theorem sum_charges {s : Finset (ι → ℕ)} (hk : Fintype.card ι ≤ r)
    (hC : 1 ≤ C) (hZ : ∀ i, 1 ≤ Z i) (hs : ∀ d ∈ s, ∀ i, d i ∈ den D (Z i))
    (hne : ∀ d ∈ s, d ≠ fun _ => 1) (V : ℕ) :
    (∑ d ∈ s, charge C d * ∏ p ∈ primes d, localBound V p) ≤
      2^r * (corrEuler D (∏ i, Z i) V (3 * 2^r * C ^ r) - 1) := by
  have h : 0 ≤ C := zero_le_one.trans hC
  let P := (Nat.primesLE (∏ i, Z i)).filter (D<·)
  have hmap : ∀ d ∈ s, primes d ∈ P.powerset.erase ∅ := fun d hd =>
    mem_erase.mpr ⟨primes_ne (hs d hd) (hne d hd), mem_powerset.mpr (primes_range hZ (hs d hd))⟩
  rw [← sum_fiberwise_of_maps_to hmap]
  rw [mul_assoc 3]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (sum_primes_le D (∏ i, Z i) V (B := 2^r * C^r) (by positivity))
    (by positivity : (0:ℝ) ≤ 2^r))
  rw [mul_sum]
  refine sum_le_sum fun t ht => ?_
  have hsub := mem_powerset.mp (mem_erase.mp ht).2
  have ht' : 0 ≤ ∏ p ∈ t, localBound V p :=
    prod_nonneg fun _ hp => localBound_nonneg V
      (Nat.prime_of_mem_primesLE (mem_filter.mp (hsub hp)).1).two_le
  calc
    _ ≤ ∑ _d ∈ s.filter (fun d => primes d = t),
        2^r * (C ^ r) ^ t.card * ∏ p ∈ t, localBound V p := by
      refine sum_le_sum fun d hd => ?_
      rw [← (mem_filter.mp hd).2]
      exact mul_le_mul_of_nonneg_right (many_charge_primes hk hC d)
        ((mem_filter.mp hd).2.symm ▸ ht')
    _ ≤ (2^r) ^ t.card * (2^r * (C ^ r) ^ t.card * ∏ p ∈ t, localBound V p) := by
      rw [sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast fibre_card hk hs t
    _ = _ := by rw [prod_mul_distrib, prod_const, mul_pow]; ring

private theorem term_bound {F : ι → ℤ → ℝ} (hk : Fintype.card ι ≤ r)
    (hZ : ∀ i, 1 ≤ Z i) (hC : 1 ≤ C) (hD : C ≤ D)
    (hd : ∀ i, d i ∈ den D (Z i))
    (hF : ∀ i, Atomic (d i) (A i) (2 * C ^ (d i).primeFactors.card) (F i))
    (hV : ∀ i j, i ≠ j → ∀ a ∈ A i, ∀ b ∈ A j, (a - b).natAbs ∣ V) :
    let S := (Ioc L U).filter fun n => n % primorial D = b
    let M := ∏ i, Z i
    |∑ n ∈ S, ∏ i, F i n| ≤
      (S.card : ℝ) * (charge C d * ∏ p ∈ primes d, localBound V p) + 2^(r+1) * (M : ℝ)^2 := by
  intro S M
  have hprime : 0 ≤ ∏ p ∈ primes d, localBound V p :=
    prod_nonneg fun _ hp => localBound_nonneg V (primes_ok hp).two_le
  have hm : (∏ i, (d i : ℝ)) ≤ (M : ℝ) := by
    dsimp [M]
    rw [Nat.cast_prod]
    exact prod_le_prod₀ (fun _ _ => by positivity)
      fun i _ => Nat.cast_le.mpr (den_bounds (hZ i) (hd i)).2
  have hc := (many_charge_den hk hC hD hd).trans (mul_le_mul_of_nonneg_left hm (by positivity))
  have hcd : charge C d * (2 * ∏ i, (d i : ℝ)) ≤ 2^(r+1) * (M : ℝ)^2 := by
    calc
      _ ≤ (2^r * (M : ℝ)) * (2 * (M : ℝ)) :=
        mul_le_mul hc (mul_le_mul_of_nonneg_left hm (by norm_num)) (by positivity) (by positivity)
      _ = _ := by rw [pow_succ]; ring
  calc
    _ ≤ charge C d * ((S.card : ℝ) * (∏ p ∈ primes d, localBound V p) +
        2 * ∏ i, (d i : ℝ)) := by
      refine atomic_bound (by positivity) hF ?_
      intro h hh
      refine abs_sum_mon_le (d := d) (h := h) (primorial_pos D)
        (fun i _ => den_good (hd i)) ?_
      intro i _ j _ hij p hi hj hp
      exact (Int.ofNat_dvd_left.mp hp).trans (hV i j hij _ (hh i p hi) _ (hh j p hj))
    _ ≤ _ := by
      rw [mul_add, mul_left_comm (charge C d) (S.card : ℝ)]
      exact add_le_add le_rfl hcd

private theorem remaining_bound {s : Finset (ι → ℕ)} {F : ι → ℕ → ℤ → ℝ}
    (hk : Fintype.card ι ≤ r) (hZ : ∀ i, 1 ≤ Z i) (hC : 1 ≤ C) (hD : C ≤ D)
    (hs : ∀ d ∈ s, ∀ i, d i ∈ den D (Z i)) (hne : ∀ d ∈ s, d ≠ fun _ => 1)
    (hcard : s.card ≤ ∏ i, Z i)
    (hF : ∀ i, ∀ d ∈ den D (Z i), Atomic d (A i) (2 * C ^ d.primeFactors.card) (F i d))
    (hV : ∀ i j, i ≠ j → ∀ a ∈ A i, ∀ b ∈ A j, (a - b).natAbs ∣ V) :
    let S := (Ioc L U).filter fun n => n % primorial D = b
    let M := ∏ i, Z i
    |∑ d ∈ s, ∑ n ∈ S, ∏ i, F i (d i) n| ≤
      (S.card : ℝ) * (2^r * (corrEuler D M V (3 * 2^r * C^r) - 1)) + 2^(r+1) * (M : ℝ)^4 := by
  intro S M
  have hM : (1 : ℝ) ≤ M := by
    exact_mod_cast (one_le_prod fun i _ => hZ i : 1 ≤ ∏ i, Z i)
  calc
    _ ≤ ∑ d ∈ s, ((S.card : ℝ) * (charge C d * ∏ p ∈ primes d, localBound V p) +
        2^(r+1) * (M : ℝ)^2) := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d hd => ?_)
      exact term_bound (L := L) (U := U) (b := b) hk hZ hC hD (hs d hd)
        (fun i => hF i _ (hs d hd i)) hV
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
      refine add_le_add (mul_le_mul_of_nonneg_left (sum_charges hk hC hZ hs hne V)
        (by positivity)) ?_
      calc
        _ ≤ (M : ℝ) * (2^(r+1) * (M : ℝ)^2) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by positivity)
        _ = 2^(r+1) * (M : ℝ)^3 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM (by decide)) (by positivity)


private theorem den_expand_center {D Z : ℕ} {A : Finset ℤ} {C c : ℝ} {f : ℤ → ℝ}
    (hc : |c| ≤ 2) (hf : Poly D Z A C 0 f) :
    ∃ F : ℕ → ℤ → ℝ, (∀ n, F 1 n = c) ∧
      (∀ d ∈ den D Z, Atomic d A (2 * C ^ d.primeFactors.card) (F d)) ∧
      ∀ n : ℤ, f n + (c - 1) = ∑ d ∈ den D Z, F d n := by
  obtain ⟨F, h₁, hF, hsum⟩ := den_expand zero_le_one hf
  refine ⟨fun d n => if d = 1 then c else F d n, fun _ => ite_eq_left rfl, ?_, ?_⟩
  · intro d hd
    by_cases h : d = 1
    · subst d
      refine ⟨Unit, univ, fun _ => c, fun _ _ => 0, ?_, ?_, ?_⟩
      · simp
      · simpa using hc
      · simp [mon]
    · simpa only [ite_eq_right h] using hF d hd
  · intro n
    have ho : 1 ∈ den D Z := mem_insert_self _ _
    have h : F 1 n = 1 := sub_eq_zero.mp (abs_nonpos_iff.mp (h₁ n))
    rw [hsum, ← add_sum_erase _ (fun d => F d n) ho, h,
      ← add_sum_erase _ (fun d => if d = 1 then c else F d n) ho, ite_eq_left rfl]
    rw [add_right_comm (1 : ℝ) _ (c - 1)]
    congr 1
    · ring
    · refine sum_congr rfl fun d hd => ?_
      rw [ite_eq_right (mem_erase.mp hd).1]

theorem corr_nat {f : ι → ℤ → ℝ} {c : ι → ℝ}
    (hk : Fintype.card ι ≤ r) (hZ : ∀ i, 1 ≤ Z i) (hC : 1 ≤ C) (hD : C ≤ D)
    (hc : ∀ i, |c i| ≤ 2) (hP : ∀ i, Poly D (Z i) (A i) C 0 (f i))
    (hV : ∀ i j, i ≠ j → ∀ a ∈ A i, ∀ b ∈ A j, (a - b).natAbs ∣ V) :
    let S := (Ioc L U).filter fun n => n % primorial D = b
    let M := ∏ i, Z i
    |(∑ n ∈ S, ∏ i, (f i n + (c i - 1))) - (S.card : ℝ) * ∏ i, c i| ≤
      (S.card : ℝ) * (2^r * (corrEuler D M V (3 * 2^r * C^r) - 1)) +
        2^(r+1) * (M : ℝ)^4 := by
  classical
  intro S M
  choose F hc' hF hf using fun i => den_expand_center (hc i) (hP i)
  let T := Fintype.piFinset fun i => den D (Z i)
  let o : ι → ℕ := fun _ => 1
  have ho : o ∈ T := Fintype.mem_piFinset.mpr fun _ => mem_insert_self _ _
  have hs : ∀ d ∈ T.erase o, ∀ i, d i ∈ den D (Z i) :=
    fun _ hd => Fintype.mem_piFinset.mp (mem_erase.mp hd).2
  have hne : ∀ d ∈ T.erase o, d ≠ fun _ => 1 := fun _ hd => (mem_erase.mp hd).1
  have hcard : (T.erase o).card ≤ M := by
    refine (card_le_card (erase_subset _ _)).trans ?_
    dsimp [T]
    rw [Fintype.card_piFinset]
    exact prod_le_prod fun i _ => den_card D (hZ i)
  have hprod (n : ℕ) : (∏ i, (f i n + (c i - 1))) = ∑ d ∈ T, ∏ i, F i (d i) n := by
    simp_rw [hf]
    exact prod_univ_sum (fun i => den D (Z i)) (fun i d => F i d n)
  have hr := remaining_bound (L := L) (U := U) (b := b) hk hZ hC hD hs hne hcard hF hV
  have h₀ : (∑ n ∈ S, ∏ i, F i (o i) n) = (S.card : ℝ) * ∏ i, c i := by
    simp only [o, hc', sum_const, nsmul_eq_mul]
  simp_rw [hprod]
  rw [sum_comm, ← add_sum_erase _ _ ho, h₀, add_sub_cancel_left]
  exact hr

end Many

theorem corr32_nat {ι : Type} [Fintype ι] {D V L U b : ℕ}
    {Z : ι → ℕ} {A : ι → Finset ℤ} {f : ι → ℤ → ℝ} {C : ℝ} {c : ι → ℝ}
    (hk : Fintype.card ι ≤ 32) (hZ : ∀ i, 1 ≤ Z i) (hC : 1 ≤ C) (hD : C ≤ D)
    (hc : ∀ i, |c i| ≤ 2) (hP : ∀ i, Poly D (Z i) (A i) C 0 (f i))
    (hV : ∀ i j, i ≠ j → ∀ a ∈ A i, ∀ b ∈ A j, (a - b).natAbs ∣ V) :
    let S := (Ioc L U).filter fun n => n % primorial D = b
    let M := ∏ i, Z i
    |(∑ n ∈ S, ∏ i, (f i n + (c i - 1))) - (S.card : ℝ) * ∏ i, c i| ≤
      (S.card : ℝ) * (2^32 * (corrEuler D M V (3 * 2^32 * C^32) - 1)) + 2^33 * (M : ℝ)^4 :=
  Many.corr_nat hk hZ hC hD hc hP hV

theorem poly_sub_right {D Z : ℕ} {C : ℝ} {ν : ℤ → ℝ}
    (h : Poly D Z {0} C 0 ν) (t : ℤ) : Poly D Z {t} C 0 (fun n => ν (n - t)) := by
  simpa only [image_singleton, sub_zero, zero_sub, neg_zero, neg_sub] using (h.reflect 0).reflect t

theorem poly_sub_left {D Z : ℕ} {C : ℝ} {ν : ℤ → ℝ}
    (h : Poly D Z {0} C 0 ν) (t : ℤ) : Poly D Z {t} C 0 (fun n => ν (t - n)) := by
  simpa only [image_singleton, sub_zero] using h.reflect t


private theorem translated_progression (L U b : ℤ) (w : ℕ) (hb : 0 ≤ b) (hw : 0 < w) :
    let t := (w : ℤ) * L.natAbs
    let T := (Ioc (L+t).toNat (U+t).toNat).filter fun n => n % w = b.toNat
    ((Ioc L U).filter fun n : ℤ => n % (w : ℤ) = b) =
      T.image (fun n : ℕ => (n : ℤ) - t) := by
  intro t T
  have ht : (L.natAbs : ℤ) ≤ t :=
    le_mul_of_one_le_left (by positivity) (by exact_mod_cast hw)
  ext n
  rw [mem_filter, mem_Ioc, mem_image]
  constructor
  · rintro ⟨⟨hL, hU⟩, hn⟩
    refine ⟨(n+t).toNat, mem_filter.mpr ⟨mem_Ioc.mpr (by omega), ?_⟩, by omega⟩
    apply Int.ofNat_inj.mp
    rw [Int.natCast_emod, Int.toNat_of_nonneg (show 0 ≤ n + t by omega),
      Int.toNat_of_nonneg hb]
    exact (Int.add_mul_emod_self_left n w L.natAbs).trans hn
  · rintro ⟨m, hm, rfl⟩
    obtain ⟨hm', hm⟩ := mem_filter.mp hm
    obtain ⟨hl, hu⟩ := mem_Ioc.mp hm'
    refine ⟨by omega, ?_⟩
    dsimp [t]
    rw [Int.sub_mul_emod_self_left, ← Int.natCast_emod, hm, Int.toNat_of_nonneg hb]

theorem corr32 {ι : Type} [Fintype ι] {D V : ℕ} {L U b : ℤ}
    {Z : ι → ℕ} {A : ι → Finset ℤ} {f : ι → ℤ → ℝ} {C : ℝ} {c : ι → ℝ}
    (hk : Fintype.card ι ≤ 32) (hZ : ∀ i, 1 ≤ Z i) (hC : 1 ≤ C) (hD : C ≤ D)
    (hc : ∀ i, |c i| ≤ 2) (hP : ∀ i, Poly D (Z i) (A i) C 0 (f i))
    (hV : ∀ i j, i ≠ j → ∀ a ∈ A i, ∀ b ∈ A j, (a - b).natAbs ∣ V) :
    let S := (Ioc L U).filter fun n : ℤ => n % (primorial D : ℤ) = b
    let M := ∏ i, Z i
    |(∑ n ∈ S, ∏ i, (f i n + (c i - 1))) - (S.card : ℝ) * ∏ i, c i| ≤
      (S.card : ℝ) * (2^32 * (corrEuler D M V (3 * 2^32 * C^32) - 1)) + 2^33 * (M : ℝ)^4 := by
  intro S M
  by_cases hS : S = ∅
  · rw [hS, sum_empty, card_empty, Nat.cast_zero, zero_mul, sub_zero, abs_zero,
      zero_mul, zero_add]
    positivity
  obtain ⟨m, hm⟩ := nonempty_iff_ne_empty.mpr hS
  have hw := primorial_pos D
  have hb : 0 ≤ b := (mem_filter.mp hm).2 ▸
    Int.emod_nonneg m (show (primorial D : ℤ) ≠ 0 by positivity)
  let t := (primorial D : ℤ) * L.natAbs
  let T := (Ioc (L+t).toNat (U+t).toNat).filter fun n => n % primorial D = b.toNat
  have hi : Set.InjOn (fun n : ℕ => (n : ℤ) - t) ↑T := by
    intro m _ n _ h
    dsimp only at h
    omega
  have hST : S = T.image (fun n : ℕ => (n : ℤ) - t) :=
    translated_progression L U b (primorial D) hb hw
  rw [hST, sum_image hi, card_image_iff.mpr hi]
  let A' := fun i => (A i).image (fun a => t + a)
  have hP' (i : ι) : Poly D (Z i) (A' i) C 0 (fun n => f i (n - t)) := by
    simpa only [A', image_image, Function.comp_def, zero_sub, sub_neg_eq_add, neg_sub]
      using ((hP i).reflect 0).reflect t
  refine corr32_nat (D := D) (V := V) (Z := Z) (c := c) (C := C) (A := A')
    (f := fun i n => f i (n - t)) (L := (L+t).toNat) (U := (U+t).toNat) (b := b.toNat)
    hk hZ hC hD hc hP' ?_
  intro i j hij a ha b hb
  obtain ⟨a, ha₀, rfl⟩ := mem_image.mp ha
  obtain ⟨b, hb₀, rfl⟩ := mem_image.mp hb
  simpa only [add_sub_add_left_eq_sub] using hV i j hij a ha₀ b hb₀

end ShortAP
