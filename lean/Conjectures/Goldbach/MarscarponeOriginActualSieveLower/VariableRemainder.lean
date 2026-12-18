import Conjectures.Goldbach.ChenProgressionsNThirtieth.SieveDirectAux

-- Adapted from the Goldbach community proof Greaves1982WeightedSieveRoughP2Goldbach.
namespace VariableSieve
open Finset Filter MeasureTheory intervalIntegral
open BuchstabSwitching ChenCore BjsBridge ChenMertens SieveDirect
open scoped BigOperators Classical Topology
noncomputable section


def αg : ℝ := 1 / 6

def gKernel (isLower : Bool) (r : ℝ) : ℝ :=
  4 * (if isLower then u_f (r / αg) else u_F (r / αg)) / r

lemma gKernel_continuousOn_Ioi (isLower : Bool) :
    ContinuousOn (gKernel isLower) (Set.Ioi 0) := by
  unfold gKernel
  have hdiv : ContinuousOn (fun r : ℝ => r / αg) (Set.Ioi 0) := continuousOn_id.div_const αg
  have hmaps : Set.MapsTo (fun r : ℝ => r / αg) (Set.Ioi 0) (Set.Ioi 0) :=
    fun r hr => div_pos hr (show 0 < αg by unfold αg; norm_num)
  have hnum : ContinuousOn (fun r : ℝ => 4 * (if isLower then u_f (r / αg) else u_F (r / αg)))
      (Set.Ioi 0) := by
    cases isLower
    · exact continuousOn_const.mul (u_F_continuousOn.comp hdiv hmaps)
    · exact continuousOn_const.mul (u_f_continuousOn.comp hdiv hmaps)
  exact hnum.div continuousOn_id fun r hr => ne_of_gt hr


def scale (N : ℕ) (X : ℝ) := singularFactor N 1 * X / Real.log N

def discrepancy (I : Finset ℕ) (X : ℝ) (m : ℕ) :=
  ((I.filter (fun n => m ∣ n)).card : ℝ) - X / m.totient

def moduli (θg : ℝ) (N : ℕ) := (Icc 1 ⌊(N : ℝ) ^ θg⌋₊).filter (Nat.Coprime N)

def tag (N m : ℕ) := m.primeFactors.filter fun p : ℕ => (N : ℝ) ^ αg ≤ (p : ℝ)

def gRemSum (θg : ℝ) (I : Finset ℕ) (X : ℝ) (N e : ℕ) : ℝ :=
  ∑ m ∈ (moduli θg N).filter (fun m => tag N m = e.primeFactors), |discrepancy I X m|

lemma prod_totient_of_prime_finset {R : Finset ℕ} (hR : ∀ p ∈ R, p.Prime) :
    (∏ p ∈ R, p).totient = ∏ p ∈ R, (p - 1) := by
  induction R using Finset.induction_on with
  | empty => simp
  | insert p s hps ih =>
    have hp := hR p (mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hR q (mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) :=
      Nat.Coprime.prod_right fun q hq => (Nat.coprime_primes hp (hs q hq)).mpr (fun h => hps (h ▸ hq))
    rw [prod_insert hps, prod_insert hps, Nat.totient_mul hcop, Nat.totient_prime hp, ih hs]

lemma gProd_chenG_eq_inv_totient {R : Finset ℕ} (hR : ∀ p ∈ R, p.Prime ∧ 2 < p) :
    gProd chenG (∏ p ∈ R, p) = 1 / (((∏ p ∈ R, p).totient : ℕ) : ℝ) := by
  unfold gProd
  rw [primeFactors_prod_of_prime_sd (fun p hp => (hR p hp).1),
    prod_totient_of_prime_finset (fun p hp => (hR p hp).1), Nat.cast_prod, one_div, ← prod_inv_distrib]
  refine prod_congr rfl fun p hp => by
    have hp2 := (hR p hp).2
    simp only [chenG, hp2, ↓reduceIte, one_div, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]

lemma divmass_bound (I : Finset ℕ) (X : ℝ) {N e : ℕ} {R : Finset ℕ}
    (hN : 4 ≤ N) (he1 : 1 ≤ e) (hNe : Nat.Coprime N e)
    (hR : ∀ p ∈ R, p.Prime ∧ 2 < p ∧ ¬ p ∣ N * 1 ∧ ¬ p ∣ e) :
    let m := ∏ p ∈ R, p
    |sieveDivMass (I.filter (fun n => e ∣ n)) (fun _ => (1 : ℝ)) m -
      gProd chenG m * (X / (e.totient : ℝ))| ≤
      |discrepancy I X (e * m)| := by
  intro m
  have hm_pos : 0 < m := prod_pos fun p hp => (hR p hp).1.pos
  have hcop_em : Nat.Coprime e m :=
    Nat.Coprime.prod_right fun p hp => ((hR p hp).1.coprime_iff_not_dvd.mpr (hR p hp).2.2.2).symm
  have hcop_Nm : Nat.Coprime N m := Nat.Coprime.prod_right fun p hp =>
    ((hR p hp).1.coprime_iff_not_dvd.mpr fun h => (hR p hp).2.2.1 (by simpa using h)).symm
  have hmain_eq : gProd chenG m * (X / (e.totient : ℝ)) =
      X / ((e * m).totient : ℝ) := by
    rw [gProd_chenG_eq_inv_totient (fun p hp => ⟨(hR p hp).1, (hR p hp).2.1⟩),
      Nat.totient_mul hcop_em, Nat.cast_mul]
    ring
  rw [hmain_eq, sieveDivMass_const_one]
  set k := e * m
  have hfilt_em : (I.filter (fun n => e ∣ n)).filter (fun n => m ∣ n) =
      I.filter (fun n => k ∣ n) := by
    ext n; simp only [k, mem_filter]
    exact ⟨fun ⟨⟨hn, hen⟩, hmn⟩ => ⟨hn, hcop_em.mul_dvd_of_dvd_of_dvd hen hmn⟩,
      fun ⟨hn, h⟩ => ⟨⟨hn, dvd_trans (dvd_mul_right e m) h⟩, dvd_trans (dvd_mul_left m e) h⟩⟩
  rw [hfilt_em]
  exact le_rfl

lemma prod_union_injOn {Q P' : Finset ℕ} (hdisj : Disjoint Q P')
    (hprime : ∀ p ∈ Q ∪ P', p.Prime) (W : Finset ℕ → Prop) [DecidablePred W] :
    Set.InjOn (fun ST : Finset ℕ × Finset ℕ => ∏ p ∈ ST.1 ∪ ST.2, p)
      ((Q.powerset ×ˢ P'.powerset.filter W : Finset (Finset ℕ × Finset ℕ)) : Set (Finset ℕ × Finset ℕ)) := by
  rintro ⟨S₁, T₁⟩ h₁ ⟨S₂, T₂⟩ h₂ heq
  rcases mem_product.mp h₁ with ⟨hS₁, hT₁⟩; rcases mem_product.mp h₂ with ⟨hS₂, hT₂⟩
  have hS₁Q := mem_powerset.mp hS₁; have hS₂Q := mem_powerset.mp hS₂
  have hT₁P := mem_powerset.mp (mem_filter.mp hT₁).1; have hT₂P := mem_powerset.mp (mem_filter.mp hT₂).1
  have hun : S₁ ∪ T₁ = S₂ ∪ T₂ := by
    rw [← primeFactors_prod_of_prime_sd (fun p hp => hprime p (union_subset_union hS₁Q hT₁P hp)),
      ← primeFactors_prod_of_prime_sd (fun p hp => hprime p (union_subset_union hS₂Q hT₂P hp))]
    exact congrArg Nat.primeFactors heq
  have hS : S₁ = S₂ := by
    ext p; constructor <;> intro hp
    · rcases mem_union.mp (hun ▸ mem_union_left T₁ hp) with h | h
      · exact h
      · exact absurd (hT₂P h) (disjoint_left.mp hdisj (hS₁Q hp))
    · rcases mem_union.mp (hun.symm ▸ mem_union_left T₂ hp) with h | h
      · exact h
      · exact absurd (hT₁P h) (disjoint_left.mp hdisj (hS₂Q hp))
  have hT : T₁ = T₂ := by
    ext p; constructor <;> intro hp
    · rcases mem_union.mp (hun ▸ mem_union_right S₁ hp) with h | h
      · exact absurd (hT₁P hp) (disjoint_left.mp hdisj (hS₂Q h))
      · exact h
    · rcases mem_union.mp (hun.symm ▸ mem_union_right S₂ hp) with h | h
      · exact absurd (hT₂P hp) (disjoint_left.mp hdisj (hS₁Q h))
      · exact h
  rw [hS, hT]

lemma riRem_le_gRemSum {θg : ℝ} (I : Finset ℕ) (X : ℝ) {N e : ℕ} {u₀ D_sieve : ℝ}
    {Q P' : Finset ℕ} (hdisj : Disjoint Q P') (hQP : Q ∪ P' = siftPrimes N 1 ((N : ℝ) ^ αg))
    (hQ_sub : Q ⊆ smallPrimeSet u₀) (hN : 4 ≤ N) (he1 : 1 ≤ e) (hNe : Nat.Coprime N e)
    (he_sift : ∀ p ∈ siftPrimes N 1 ((N : ℝ) ^ αg), ¬ p ∣ e)
    (he_tag : ∀ p ∈ e.primeFactors, (N : ℝ) ^ αg ≤ (p : ℝ))
    (hD_eq : D_sieve = (N : ℝ) ^ θg / ((e : ℝ) * prodSmallPrimes u₀))
    (W : Finset ℕ → Prop) [DecidablePred W]
    (hW_bound : ∀ S ∈ Q.powerset, ∀ T ∈ P'.powerset.filter W,
      ((∏ p ∈ S ∪ T, p : ℕ) : ℝ) < (∏ q ∈ Q, (q : ℝ)) * D_sieve) :
    riRemX (I.filter (fun n => e ∣ n)) (fun _ => (1 : ℝ)) (gProd chenG)
      (X / (e.totient : ℝ)) Q P' W ≤ gRemSum θg I X N e := by
  have hprime : ∀ p ∈ Q ∪ P', p.Prime := fun p hp => (mem_filter.mp (hQP ▸ hp)).2.1
  have hQ_le : (∏ q ∈ Q, (q : ℝ)) ≤ prodSmallPrimes u₀ :=
    prod_le_prod_of_subset_of_one_le₀ hQ_sub
      (fun q hq => by exact_mod_cast (mem_filter.mp (hQ_sub hq)).2.1.pos.le)
      (fun q hq _ => by exact_mod_cast (mem_filter.mp hq).2.1.one_le)
  have hepos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast (by omega : 0 < e)
  have hD_nn : 0 ≤ D_sieve := by rw [hD_eq]; have := prodSmallPrimes_pos u₀; positivity
  set dom := Q.powerset ×ˢ P'.powerset.filter W
  let key : Finset ℕ × Finset ℕ → ℕ := fun ST => e * ∏ p ∈ ST.1 ∪ ST.2, p
  let cost : ℕ → ℝ := fun m => |discrepancy I X m|
  rw [riRemX, ← sum_product', gRemSum]
  have hle_F : ∑ ST ∈ dom, |sieveDivMass (I.filter (fun n => e ∣ n)) (fun _ => (1 : ℝ))
        (∏ p ∈ ST.1 ∪ ST.2, p) - gProd chenG (∏ p ∈ ST.1 ∪ ST.2, p) * (X / (e.totient : ℝ))| ≤
      ∑ ST ∈ dom, cost (key ST) := sum_le_sum fun ST hST => by
    rcases mem_product.mp hST with ⟨hS, hT⟩
    exact divmass_bound I X hN he1 hNe fun p hp => by
      have hpS : p ∈ siftPrimes N 1 ((N : ℝ) ^ αg) :=
        hQP ▸ union_subset_union (mem_powerset.mp hS) (mem_powerset.mp (mem_filter.mp hT).1) hp
      rcases mem_filter.mp hpS with ⟨_, hpP, hp2, hpnd⟩
      exact ⟨hpP, hp2, hpnd, he_sift p hpS⟩
  have hmaps : ∀ ST ∈ dom, key ST ∈ (moduli θg N).filter (fun m => tag N m = e.primeFactors) := fun ST hST => by
    rcases mem_product.mp hST with ⟨hS, hT⟩
    have hm_pos : 1 ≤ ∏ p ∈ ST.1 ∪ ST.2, p := prod_pos fun p hp =>
      (hprime p (union_subset_union (mem_powerset.mp hS) (mem_powerset.mp (mem_filter.mp hT).1) hp)).pos
    have hm_lt : ((∏ p ∈ ST.1 ∪ ST.2, p : ℕ) : ℝ) < (N : ℝ) ^ θg / (e : ℝ) :=
      calc ((∏ p ∈ ST.1 ∪ ST.2, p : ℕ) : ℝ) < (∏ q ∈ Q, (q : ℝ)) * D_sieve := hW_bound ST.1 hS ST.2 hT
        _ ≤ prodSmallPrimes u₀ * D_sieve := mul_le_mul_of_nonneg_right hQ_le hD_nn
        _ = (N : ℝ) ^ θg / (e : ℝ) := by rw [hD_eq]; field_simp [(prodSmallPrimes_pos u₀).ne', hepos.ne']
    have hem_lt : ((e * ∏ p ∈ ST.1 ∪ ST.2, p : ℕ) : ℝ) < (N : ℝ) ^ θg := by
      rw [Nat.cast_mul, mul_comm]; exact (lt_div_iff₀ hepos).mp hm_lt
    have hpR : ∀ p ∈ ST.1 ∪ ST.2, p ∈ siftPrimes N 1 ((N : ℝ) ^ αg) :=
      fun p hp => hQP ▸ union_subset_union (mem_powerset.mp hS) (mem_powerset.mp (mem_filter.mp hT).1) hp
    have hpP := fun p hp => (mem_filter.mp (hpR p hp)).2.1
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos he1 hm_pos, Nat.le_floor hem_lt.le⟩,
      hNe.mul_right (Nat.Coprime.prod_right fun p hp => ((hpP p hp).coprime_iff_not_dvd.mpr
        fun hd => (mem_filter.mp (hpR p hp)).2.2.2 (by simpa using hd)).symm)⟩, ?_⟩
    unfold tag key
    rw [Nat.primeFactors_mul (by omega : e ≠ 0) (by omega), primeFactors_prod_of_prime_sd hpP]
    ext p
    simp only [mem_filter, mem_union]
    refine ⟨?_, fun hp => ⟨Or.inl hp, he_tag p hp⟩⟩
    rintro ⟨hp|hp, hge⟩
    · exact hp
    · exact absurd hge (not_le.mpr (Nat.lt_ceil.mp (mem_range.mp (mem_filter.mp (hpR p (mem_union.mpr hp))).1)))
  have hinj : Set.InjOn key dom := fun x hx y hy heq =>
    prod_union_injOn hdisj hprime W hx hy (Nat.eq_of_mul_eq_mul_left he1 heq)
  refine hle_F.trans ?_
  rw [← sum_image hinj]
  exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hmaps) fun _ _ _ => abs_nonneg _

end
end VariableSieve
