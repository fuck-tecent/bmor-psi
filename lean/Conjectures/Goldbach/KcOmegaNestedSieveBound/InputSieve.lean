import Conjectures.Goldbach.KcOmegaNestedSieveBound.InputProgressions
import Conjectures.Goldbach.KcOmegaNestedSieveBound.InputDensity

namespace KcNestedSieve

open Filter Finset CaiBuchstabSwitching CaiSieveDirect
open scoped BigOperators Classical Topology

noncomputable section

def inputUpper (b : ℤ) (d X : ℕ) : ℝ :=
  ∑ v ∈ (Icc 1 X).filter (rough (zLower (X : ℝ))), inputWeight b d v

def inputLower (b : ℤ) (d X : ℕ) : ℝ :=
  ∑ v ∈ (Icc 1 X).filter (rough (zLower (X : ℝ))),
    inputWeight b d v * ((v.primeFactors ∩ band (X : ℝ)).card : ℝ)

def inputLayer (b : ℤ) (d X e : ℕ) (z : ℝ) : ℝ :=
  sieveCount ((Icc 1 X).filter (fun v => e ∣ v)) (inputWeight b d) (inputPrimes z)

lemma input_rough_iff {z : ℝ} {v : ℕ} (hv : 0 < v) :
    (∀ p ∈ inputPrimes z, ¬ p ∣ v) ↔ rough z v := by
  constructor
  · intro h p hp
    obtain ⟨hpp, hpd, _⟩ := Nat.mem_primeFactors.mp hp
    exact le_of_not_gt fun hz => h p (mem_inputPrimes.mpr ⟨hpp, hz⟩) hpd
  · intro h p hp hpd
    exact (not_le_of_gt (mem_inputPrimes.mp hp).2)
      (h p (Nat.mem_primeFactors.mpr ⟨(mem_inputPrimes.mp hp).1, hpd, hv.ne'⟩))

lemma inputLayer_eq (b : ℤ) (d X e : ℕ) (z : ℝ) :
    inputLayer b d X e z =
      ∑ v ∈ ((Icc 1 X).filter (rough z)).filter (fun v => e ∣ v), inputWeight b d v := by
  unfold inputLayer sieveCount
  congr 1
  ext v
  simp only [mem_filter]
  constructor
  · rintro ⟨⟨hv, he⟩, hr⟩
    exact ⟨⟨hv, (input_rough_iff ((mem_Icc.mp hv).1)).mp hr⟩, he⟩
  · rintro ⟨⟨hv, hr⟩, he⟩
    exact ⟨⟨hv, he⟩, (input_rough_iff ((mem_Icc.mp hv).1)).mpr hr⟩

lemma inputUpper_eq (b : ℤ) (d X : ℕ) :
    inputUpper b d X = inputLayer b d X 1 (zLower (X : ℝ)) := by
  rw [inputLayer_eq]
  simp [inputUpper]

lemma inputLower_eq (b : ℤ) (d X : ℕ) :
    inputLower b d X = ∑ p ∈ band (X : ℝ), inputLayer b d X p (zLower (X : ℝ)) := by
  let S := (Icc 1 X).filter (rough (zLower (X : ℝ)))
  calc
    inputLower b d X = ∑ v ∈ S, ∑ p ∈ band (X : ℝ),
        if p ∣ v then inputWeight b d v else 0 := by
      refine sum_congr rfl fun v hv => ?_
      have h₁ := (mem_Icc.mp (mem_filter.mp hv).1).1
      have hv₀ : v ≠ 0 := by omega
      have hfilter : v.primeFactors ∩ band (X : ℝ) =
          (band (X : ℝ)).filter (fun p => p ∣ v) := by
        ext p
        simp only [mem_inter, Nat.mem_primeFactors, mem_filter]
        have hp : p ∈ band (X : ℝ) → p.Prime := fun hm => (mem_filter.mp hm).2.1
        tauto
      rw [hfilter, ← sum_filter, sum_const, nsmul_eq_mul]
      ring
    _ = _ := by
      rw [sum_comm]
      simp_rw [inputLayer_eq, ← sum_filter, S]

def inputDivError (b : ℤ) (d X q : ℕ) : ℝ :=
  |(∑ n ∈ (Icc 1 X).filter (fun n => q ∣ n), inputWeight b d n) -
    (if b.natAbs.Coprime (d * q) then (d : ℝ) * (X : ℝ) / ((d * q).totient : ℝ) else 0)|

lemma input_sieveDivMass_error {b : ℤ} {d X e : ℕ} {T : Finset ℕ}
    (hd : 0 < d) (he : 0 < e) (hBe : b.natAbs.Coprime (d * e))
    (hT : ∀ p ∈ T, p.Prime ∧ ¬ p ∣ e) :
    |sieveDivMass ((Icc 1 X).filter (fun n => e ∣ n)) (inputWeight b d) (∏ p ∈ T, p) -
        gProd (inputDensity b.natAbs d) (∏ p ∈ T, p) *
          ((d : ℝ) * (X : ℝ) / ((d * e).totient : ℝ))| =
      inputDivError b d X (e * ∏ p ∈ T, p) := by
  let q := ∏ p ∈ T, p
  have heq : e.Coprime q := Nat.Coprime.prod_right fun p hp =>
    ((hT p hp).1.coprime_iff_not_dvd.mpr (hT p hp).2).symm
  have hs : ((Icc 1 X).filter (fun n => e ∣ n)).filter (fun n => q ∣ n) =
      (Icc 1 X).filter (fun n => e * q ∣ n) := by
    ext n
    simp only [mem_filter]
    exact ⟨fun ⟨⟨hn, hen⟩, hqn⟩ => ⟨hn, heq.mul_dvd_of_dvd_of_dvd hen hqn⟩,
      fun ⟨hn, h⟩ => ⟨⟨hn, (dvd_mul_right e q).trans h⟩, (dvd_mul_left q e).trans h⟩⟩
  unfold sieveDivMass inputDivError
  rw [hs]
  congr 2
  by_cases hc : b.natAbs.Coprime (d * (e * q))
  · have hpr : ∀ p ∈ T, p.Prime ∧ ¬ p ∣ b.natAbs := by
      intro p hp
      refine ⟨(hT p hp).1, fun hb => ?_⟩
      have hpq : p ∣ q := dvd_prod_of_mem id hp
      exact (Nat.Prime.not_coprime_iff_dvd.mpr
        ⟨p, (hT p hp).1, hb, dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hpq e) d⟩) hc
    rw [if_pos hc, gProd, primeFactors_prod_of_prime_sd (fun p hp => (hT p hp).1)]
    have hdens : ∀ p ∈ T, inputDensity b.natAbs d p = inputDensity b.natAbs (d * e) p := by
      intro p hp
      have hn : p ∣ d * e ↔ p ∣ d :=
        ⟨fun h => ((hT p hp).1.dvd_mul.mp h).resolve_right (hT p hp).2, fun h => dvd_mul_of_dvd_left h e⟩
      simp only [inputDensity, hn]
    rw [prod_congr rfl hdens, ← Nat.mul_assoc]
    simp only [div_eq_mul_inv]
    linear_combination (d : ℝ) * (X : ℝ) * inputDensity_prod_eq (Nat.mul_pos hd he) hpr
  · rw [if_neg hc, gProd, primeFactors_prod_of_prime_sd (fun p hp => (hT p hp).1)]
    have hnc : ¬ b.natAbs.Coprime q := fun h => hc (Nat.mul_assoc d e q ▸ hBe.mul_right h)
    have hex : ∃ p ∈ T, p ∣ b.natAbs := by
      by_contra! h
      exact hnc (Nat.Coprime.prod_right fun p hp => ((hT p hp).1.coprime_iff_not_dvd.mpr (h p hp)).symm)
    obtain ⟨p, hp, hpb⟩ := hex
    have hz : (∏ p ∈ T, inputDensity b.natAbs d p) = 0 :=
      prod_eq_zero hp (by simp only [inputDensity, if_pos hpb])
    rw [hz, zero_mul]

lemma input_riRem_bound {b : ℤ} {d X e : ℕ} {Q P : Finset ℕ} {L E : ℝ}
    {W : Finset ℕ → Prop} [DecidablePred W]
    (hdis : Disjoint Q P) (hd : 0 < d) (he : 0 < e)
    (hBe : b.natAbs.Coprime (d * e)) (hE : 0 ≤ E) (hL₀ : 0 ≤ L)
    (hpr : ∀ p ∈ Q ∪ P, p.Prime ∧ ¬ p ∣ e)
    (hW : ∀ T ∈ P.powerset.filter W, (∏ p ∈ T, (p : ℝ)) < L)
    (herr : ∀ q : ℕ, 0 < q → (q : ℝ) ≤
      (e : ℝ) * (∏ p ∈ Q, (p : ℝ)) * L → inputDivError b d X q ≤ E) :
    riRemX ((Icc 1 X).filter (fun v => e ∣ v)) (inputWeight b d)
      (gProd (inputDensity b.natAbs d)) ((d : ℝ) * (X : ℝ) / ((d * e).totient : ℝ)) Q P W ≤
      (2 : ℝ) ^ Q.card * L * E := by
  let A := P.powerset.filter W
  have hcard : (A.card : ℝ) ≤ L := by
    have hmap : Set.InjOn (fun T : Finset ℕ => ∏ p ∈ T, p) A := by
      intro T hT U hU heq
      have hTp : ∀ p ∈ T, p.Prime := fun p hp =>
        (hpr p (mem_union_right Q (mem_powerset.mp (mem_filter.mp hT).1 hp))).1
      have hUp : ∀ p ∈ U, p.Prime := fun p hp =>
        (hpr p (mem_union_right Q (mem_powerset.mp (mem_filter.mp hU).1 hp))).1
      change (∏ p ∈ T, p) = (∏ p ∈ U, p) at heq
      rw [← primeFactors_prod_of_prime_sd hTp, ← primeFactors_prod_of_prime_sd hUp, heq]
    have hs : A.image (fun T : Finset ℕ => ∏ p ∈ T, p) ⊆ range ⌈L⌉₊ := by
      intro n hn
      obtain ⟨T, hT, rfl⟩ := mem_image.mp hn
      exact mem_range.mpr (Nat.lt_ceil.mpr (by simpa only [Nat.cast_prod] using hW T hT))
    have hc : A.card ≤ ⌈L⌉₊ := by rw [← card_image_of_injOn hmap, ← card_range ⌈L⌉₊]; exact card_le_card hs
    by_cases hA : A.Nonempty
    · have hmap' : A.image (fun T : Finset ℕ => ∏ p ∈ T, p) ⊆ Ico 1 ⌈L⌉₊ := by
        intro n hn
        obtain ⟨T, hT, rfl⟩ := mem_image.mp hn
        refine mem_Ico.mpr ⟨prod_pos (fun p hp =>
          (hpr p (mem_union_right Q (mem_powerset.mp (mem_filter.mp hT).1 hp))).1.pos), ?_⟩
        exact mem_range.mp (hs hn)
      have hc' : A.card ≤ ⌈L⌉₊ - 1 := by
        rw [← card_image_of_injOn hmap, ← Nat.card_Ico]
        exact card_le_card hmap'
      obtain ⟨T, hT⟩ := hA
      have hL : 0 < L := (prod_nonneg (fun p _ => Nat.cast_nonneg p)).trans_lt (hW T hT)
      have hceil : 1 ≤ ⌈L⌉₊ := Nat.lt_ceil.mpr (by simpa using hL)
      exact (show (A.card : ℝ) ≤ (⌈L⌉₊ : ℝ) - 1 by
        rw [← Nat.cast_one, ← Nat.cast_sub hceil]
        exact_mod_cast hc').trans (by linarith [Nat.ceil_lt_add_one hL.le])
    · simp [Finset.not_nonempty_iff_eq_empty.mp hA, hL₀]
  unfold riRemX
  calc
    _ ≤ ∑ S ∈ Q.powerset, ∑ T ∈ A, E := by
      refine sum_le_sum fun S hS => sum_le_sum fun T hT => ?_
      have hs := mem_powerset.mp hS
      have ht := mem_powerset.mp (mem_filter.mp hT).1
      have hp : ∀ p ∈ S ∪ T, p.Prime ∧ ¬ p ∣ e :=
        fun p hp => hpr p (union_subset_union hs ht hp)
      rw [input_sieveDivMass_error hd he hBe hp]
      apply herr
      · exact Nat.mul_pos he (prod_pos fun p h => (hp p h).1.pos)
      · push_cast
        rw [prod_union (disjoint_of_subset_left hs (disjoint_of_subset_right ht hdis))]
        have hsub : ∏ p ∈ S, (p : ℝ) ≤ ∏ p ∈ Q, (p : ℝ) :=
          prod_le_prod_of_subset_of_one_le₀ hs (fun p _ => Nat.cast_nonneg p)
            (fun p h _ => by exact_mod_cast (hpr p (mem_union_left P h)).1.one_le)
        calc
          _ ≤ (e : ℝ) * ((∏ p ∈ Q, (p : ℝ)) * L) := by
            gcongr
            exact (hW T hT).le
          _ = _ := by ring
    _ = (2 : ℝ) ^ Q.card * (A.card : ℝ) * E := by
      simp only [sum_const, nsmul_eq_mul, card_powerset, Nat.cast_pow, Nat.cast_ofNat]
      ring
    _ ≤ _ := by gcongr

end
end KcNestedSieve
