import Conjectures.Erdos.P1057.Part016

section
namespace Bounty
open scoped Topology BigOperators
section
open scoped BigOperators Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_coordinate_average_commute {I : Type*} [DecidableEq I]
    {X : I → Type*} [∀ i, Fintype (X i)] (μ : ∀ i, X i → ℝ) (i j : I)
    (f : (∀ j, X j) → ℂ) :
    finiteCoordinateAverage μ i (finiteCoordinateAverage μ j f) =
      finiteCoordinateAverage μ j (finiteCoordinateAverage μ i f) := by
  by_cases hij : i = j
  · subst j; rfl
  funext x
  simp only [finite_coordinate_average_update, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro z _
  rw [Function.update_comm hij]
  ring
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def blockSieveUpper {G ι : Type*} (J : Finset G)
    (B : G → Finset ι) (w : ι → ℝ) (h : G → ℕ) : ℝ :=
  ∏ g ∈ J, exclusionTruncation (B g) w (h g + 1)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def blockSieveCorrection {G ι : Type*} (J : Finset G)
    (B : G → Finset ι) (w : ι → ℝ) (h : G → ℕ) : ℝ := by
  classical
  exact ∑ g ∈ J, exclusionElementary (B g) w (h g + 1) *
    ∏ k ∈ J.erase g, exclusionTruncation (B k) w (h k + 1)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def blockSieveLower {G ι : Type*} (J : Finset G)
    (B : G → Finset ι) (w : ι → ℝ) (h : G → ℕ) : ℝ :=
  blockSieveUpper J B w h - blockSieveCorrection J B w h
section
variable
  {G ι : Type*}
  (J : Finset G)
  (B : G → Finset ι)
  (w : ι → ℝ)
  (h : G → ℕ)
  (hw : ∀ g ∈ J, ∀ i ∈ B g, 0 ≤ w i ∧ w i ≤ 1)
  (hh : ∀ g ∈ J, Even (h g))
include G ι J B w h hw hh
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem block_sieve_sandwich  :
    blockSieveLower J B w h ≤ (∏ g ∈ J, ∏ i ∈ B g, (1 - w i)) ∧
      (∏ g ∈ J, ∏ i ∈ B g, (1 - w i)) ≤ blockSieveUpper J B w h := by
  classical
  exact block_product_sandwich J
    (fun g => ∏ i ∈ B g, (1 - w i))
    (fun g => exclusionTruncation (B g) w (h g + 1))
    (fun g => exclusionElementary (B g) w (h g + 1))
    (fun g hg => prod_nonneg (fun i hi => sub_nonneg.mpr (hw g hg i hi).2))
    (fun g hg => (block_sieve_local_bounds (B g) w (hw g hg) (hh g hg)).2.1)
    (fun g hg => (block_sieve_local_bounds (B g) w (hw g hg) (hh g hg)).2.2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem block_sieve_upper_nonneg  : 0 ≤ blockSieveUpper J B w h := by
  exact prod_nonneg (fun g hg =>
    (block_sieve_local_bounds (B g) w (hw g hg) (hh g hg)).1)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem block_sieve_difference_bound  :
    0 ≤ blockSieveUpper J B w h - (∏ g ∈ J, ∏ i ∈ B g, (1 - w i)) ∧
      blockSieveUpper J B w h - (∏ g ∈ J, ∏ i ∈ B g, (1 - w i)) ≤
        blockSieveCorrection J B w h := by
  have hs := block_sieve_sandwich J B w h hw hh
  dsimp only [blockSieveLower] at hs
  constructor <;> linarith [hs.1, hs.2]
end
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem block_sieve_subset_product_level (J : Finset ℕ) (B : ℕ → Finset ℕ)
    (S : Finset ℕ) (h : ℕ) {z : ℝ} (hz : 1 ≤ z)
    (hdisj : (J : Set ℕ).PairwiseDisjoint B)
    (hprime : ∀ j ∈ J, ∀ p ∈ B j, p.Prime)
    (hsize : ∀ j ∈ J, ∀ p ∈ B j, Real.log (p : ℝ) ≤ Real.log z / (2 : ℝ)^j)
    (hs : S ⊆ J.biUnion B)
    (hcard : ∀ j ∈ J, (S ∩ B j).card ≤ (j + 1) * h + 1) :
    Squarefree (∏ p ∈ S, p) ∧ (∏ p ∈ S, (p : ℝ)) ≤ z^(4 * (h : ℝ) + 2) := by
  have hp : ∀ p ∈ S, p.Prime := by
    intro p hpS
    obtain ⟨j, hj, hpB⟩ := mem_biUnion.mp (hs hpS)
    exact hprime j hj p hpB
  constructor
  · refine squarefree_prod_of_pairwise_isCoprime (fun p hpS q hqS hpq => ?_)
      (fun p hpS => (hp p hpS).squarefree)
    simp only [← Nat.coprime_iff_isRelPrime]
    exact (Nat.coprime_primes (hp p hpS) (hp q hqS)).mpr hpq
  · have heq : J.biUnion (fun j => S ∩ B j) = S := by
      ext p
      simp only [mem_biUnion, mem_inter]
      constructor
      · rintro ⟨j, _, hpS, _⟩
        exact hpS
      · intro hpS
        obtain ⟨j, hj, hpB⟩ := mem_biUnion.mp (hs hpS)
        exact ⟨j, hj, hpS, hpB⟩
    have hb := block_sieve_log_product_level J (fun j => S ∩ B j) (fun p => (p : ℝ)) h hz
      (fun i hi j hj hij => (hdisj hi hj hij).mono inter_subset_right inter_subset_right)
      (fun j hj p hpS => Nat.cast_pos.mpr (hprime j hj p (mem_inter.mp hpS).2).pos)
      (fun j hj p hpS => hsize j hj p (mem_inter.mp hpS).2) hcard
    rwa [heq] at hb
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem block_sieve_upper_coefficient_level (J : Finset ℕ) (B : ℕ → Finset ℕ)
    (S : Finset ℕ) (h : ℕ) {z : ℝ} (hz : 1 ≤ z)
    (hdisj : (J : Set ℕ).PairwiseDisjoint B)
    (hprime : ∀ j ∈ J, ∀ p ∈ B j, p.Prime)
    (hsize : ∀ j ∈ J, ∀ p ∈ B j, Real.log (p : ℝ) ≤ Real.log z / (2 : ℝ)^j)
    (hc : blockSieveSubsetUpperCoefficient J B (fun j => (j + 1) * h) S ≠ 0) :
    Squarefree (∏ p ∈ S, p) ∧ (∏ p ∈ S, (p : ℝ)) ≤ z^(4 * (h : ℝ) + 2) := by
  obtain ⟨hs, hupper⟩ := (block_sieve_subset_upper_coefficient_ne_zero_iff _ _ _ _).mp hc
  apply block_sieve_subset_product_level J B S h hz hdisj hprime hsize hs
  intro j hj
  exact (hupper j hj).trans (Nat.le_succ _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem block_sieve_correction_coefficient_level (J : Finset ℕ) (B : ℕ → Finset ℕ)
    (S : Finset ℕ) (h jStar : ℕ) {z : ℝ} (hz : 1 ≤ z)
    (hdisj : (J : Set ℕ).PairwiseDisjoint B)
    (hprime : ∀ j ∈ J, ∀ p ∈ B j, p.Prime)
    (hsize : ∀ j ∈ J, ∀ p ∈ B j, Real.log (p : ℝ) ≤ Real.log z / (2 : ℝ)^j)
    (hc : blockSieveSubsetCorrectionAt J B (fun j => (j + 1) * h) jStar S ≠ 0) :
    Squarefree (∏ p ∈ S, p) ∧ (∏ p ∈ S, (p : ℝ)) ≤ z^(4 * (h : ℝ) + 2) := by
  obtain ⟨hs, hcorr⟩ := (block_sieve_subset_correction_at_ne_zero_iff _ _ _ _ _).mp hc
  apply block_sieve_subset_product_level J B S h hz hdisj hprime hsize hs
  intro j hj
  by_cases heq : j = jStar
  · subst j
    exact hcorr.2.1.le
  · exact (hcorr.2.2 j hj heq).trans (Nat.le_succ _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem block_sieve_lower_coefficient_level (J : Finset ℕ) (B : ℕ → Finset ℕ)
    (S : Finset ℕ) (h : ℕ) {z : ℝ} (hz : 1 ≤ z)
    (hdisj : (J : Set ℕ).PairwiseDisjoint B)
    (hprime : ∀ j ∈ J, ∀ p ∈ B j, p.Prime)
    (hsize : ∀ j ∈ J, ∀ p ∈ B j, Real.log (p : ℝ) ≤ Real.log z / (2 : ℝ)^j)
    (hc : blockSieveSubsetLowerCoefficient J B (fun j => (j + 1) * h) S ≠ 0) :
    Squarefree (∏ p ∈ S, p) ∧ (∏ p ∈ S, (p : ℝ)) ≤ z^(4 * (h : ℝ) + 2) := by
  obtain ⟨hs, hsupport⟩ := (block_sieve_subset_lower_coefficient_ne_zero_iff _ _ _ _).mp hc
  apply block_sieve_subset_product_level J B S h hz hdisj hprime hsize hs
  intro j hj
  rcases hsupport with hupper | ⟨jStar, hcorr, _⟩
  · exact (hupper j hj).trans (Nat.le_succ _)
  · by_cases heq : j = jStar
    · subst j
      exact hcorr.2.1.le
    · exact (hcorr.2.2 j hj heq).trans (Nat.le_succ _)
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def blockSieveModuli (P : Finset ℕ) (D : ℝ) : Finset ℕ :=
  (Icc 1 ⌊D⌋₊).filter (fun d => d ∣ ∏ p ∈ P, p)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem block_sieve_modulus_properties (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (D : ℝ) {d : ℕ} (hd : d ∈ blockSieveModuli P D) :
    0 < d ∧ (d : ℝ) ≤ D ∧ Squarefree d ∧ d ∣ ∏ p ∈ P, p := by
  obtain ⟨hdrange, hdvd⟩ := mem_filter.mp hd
  obtain ⟨hd0, hdD⟩ := mem_Icc.mp hdrange
  have hsq : Squarefree (∏ p ∈ P, p) := by
    refine squarefree_prod_of_pairwise_isCoprime (fun p hp q hq hpq => ?_)
      (fun p hp => (hP p hp).squarefree)
    simp only [← Nat.coprime_iff_isRelPrime]
    exact (Nat.coprime_primes (hP p hp) (hP q hq)).mpr hpq
  exact ⟨hd0, (Nat.le_floor_iff' (Nat.ne_zero_of_lt hd0)).mp hdD,
    hsq.squarefree_of_dvd hdvd, hdvd⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sieve_prime_subset_product_injective (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    Set.InjOn (fun S : Finset ℕ => ∏ p ∈ S, p) P.powerset := by
  intro S hS T hT heq
  have hs : (∏ p ∈ S, p).primeFactors = S := Nat.primeFactors_prod
    (fun p hp => hP p ((mem_powerset.mp hS) hp))
  have ht : (∏ p ∈ T, p).primeFactors = T := Nat.primeFactors_prod
    (fun p hp => hP p ((mem_powerset.mp hT) hp))
  rw [← hs, ← ht]
  exact congrArg Nat.primeFactors heq
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem subset_remainder_le_modulus_sum (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (a : Finset ℕ → ℝ) (r : ℕ → ℝ) (D : ℝ)
    (hlevel : ∀ S ∈ P.powerset, a S ≠ 0 → ((∏ p ∈ S, p : ℕ) : ℝ) ≤ D) :
    (∑ S ∈ P.powerset, if a S = 0 then 0 else |r (∏ p ∈ S, p)|) ≤
      ∑ d ∈ blockSieveModuli P D, |r d| := by
  classical
  let F := P.powerset.filter (fun S => a S ≠ 0)
  have hinj : Set.InjOn (fun S : Finset ℕ => ∏ p ∈ S, p) F :=
    (sieve_prime_subset_product_injective P hP).mono (filter_subset _ _)
  have hsubset : F.image (fun S => ∏ p ∈ S, p) ⊆ blockSieveModuli P D := by
    intro d hd
    obtain ⟨S, hS, rfl⟩ := mem_image.mp hd
    apply mem_filter.mpr
    refine ⟨mem_Icc.mpr ⟨?_, Nat.le_floor (hlevel S (mem_filter.mp hS).1 (mem_filter.mp hS).2)⟩, ?_⟩
    · exact prod_pos (fun p hp => (hP p ((mem_powerset.mp (mem_filter.mp hS).1) hp)).pos)
    · exact prod_dvd_prod_of_subset S P (fun p => p) (mem_powerset.mp (mem_filter.mp hS).1)
  calc
    _ = ∑ S ∈ F, |r (∏ p ∈ S, p)| := by
      rw [sum_filter]
      apply sum_congr rfl
      intro S _
      by_cases hzero : a S = 0 <;> simp [hzero]
    _ = ∑ d ∈ F.image (fun S => ∏ p ∈ S, p), |r d| :=
      (sum_image (f := fun d => |r d|) hinj).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsubset (fun d _ _ => abs_nonneg (r d))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem subset_polynomial_average_error_level {Ω : Type*}
    (P : Finset ℕ) (T : Finset Ω) (a : Finset ℕ → ℝ) (r : ℕ → ℝ)
    (μ : Ω → ℝ) (x : Ω → ℕ → ℝ) (g : ℕ → ℝ) (X D : ℝ)
    (hP : ∀ p ∈ P, p.Prime) (ha : ∀ S ∈ P.powerset, |a S| ≤ 1)
    (hlevel : ∀ S ∈ P.powerset, a S ≠ 0 → ((∏ p ∈ S, p : ℕ) : ℝ) ≤ D)
    (hmoment : ∀ S ∈ P.powerset,
      (∑ t ∈ T, μ t * ∏ p ∈ S, x t p) = X * (∏ p ∈ S, g p) + r (∏ p ∈ S, p)) :
    |(∑ t ∈ T, μ t * subsetPolynomial P a (x t)) - X * subsetPolynomial P a g| ≤
      ∑ d ∈ blockSieveModuli P D, |r d| := by
  exact (subset_polynomial_average_error P T a (fun S => r (∏ p ∈ S, p)) μ x g X ha hmoment).trans
    (subset_remainder_le_modulus_sum P hP a r D hlevel)
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_dyadic_log_band {p z : ℝ} (hp : 1 < p) (hpz : p ≤ z) :
    ∃ j : ℕ, Real.log z / (2 : ℝ)^(j + 1) < Real.log p ∧
      Real.log p ≤ Real.log z / (2 : ℝ)^j := by
  have hlp : 0 < Real.log p := Real.log_pos hp
  have hlpz : Real.log p ≤ Real.log z := Real.log_le_log (by linarith) hpz
  have hx : 1 ≤ Real.log z / Real.log p := (le_div_iff₀ hlp).mpr (by simpa)
  obtain ⟨j, hlo, hhi⟩ := exists_nat_pow_near hx (by norm_num : (1 : ℝ) < 2)
  refine ⟨j, (div_lt_iff₀ (by positivity)).mpr ?_,
    (le_div_iff₀ (by positivity)).mpr ?_⟩
  · simpa only [mul_comm] using (div_lt_iff₀ hlp).mp hhi
  · simpa only [mul_comm] using (le_div_iff₀ hlp).mp hlo
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_dyadic_sieve_blocks_log (P : Finset ℕ) {z : ℝ}
    (hP : ∀ p ∈ P, p.Prime) (hPz : ∀ p ∈ P, (p : ℝ) ≤ z) :
    ∃ (J : Finset ℕ) (B : ℕ → Finset ℕ),
      J.biUnion B = P ∧ (J : Set ℕ).PairwiseDisjoint B ∧
      (∀ j, B j ⊆ P) ∧
      (∀ j ∈ J, ∀ p ∈ B j,
        Real.log z / (2 : ℝ)^(j + 1) < Real.log (p : ℝ) ∧
          Real.log (p : ℝ) ≤ Real.log z / (2 : ℝ)^j) := by
  classical
  have hex : ∀ p : ℕ, ∃ j : ℕ, p ∉ P ∨
      (Real.log z / (2 : ℝ)^(j + 1) < Real.log (p : ℝ) ∧
        Real.log (p : ℝ) ≤ Real.log z / (2 : ℝ)^j) := by
    intro p
    by_cases hp : p ∈ P
    · obtain ⟨j, hj⟩ := exists_dyadic_log_band
        (by exact_mod_cast (hP p hp).one_lt) (hPz p hp)
      exact ⟨j, Or.inr hj⟩
    · exact ⟨0, Or.inl hp⟩
  choose f hf using hex
  refine ⟨P.image f, (fun j => P.filter (fun p => f p = j)), ?_, ?_, ?_, ?_⟩
  · ext p
    constructor
    · intro hp
      obtain ⟨j, _, hp⟩ := mem_biUnion.mp hp
      exact (mem_filter.mp hp).1
    · intro hp
      exact mem_biUnion.mpr ⟨f p, mem_image.mpr ⟨p, hp, rfl⟩,
        mem_filter.mpr ⟨hp, rfl⟩⟩
  · exact Set.pairwiseDisjoint_filter f _ P
  · intro j
    exact filter_subset _ _
  · intro j _ p hp
    obtain ⟨hp, hj⟩ := mem_filter.mp hp
    exact hj ▸ (hf p).resolve_left (fun hnot => hnot hp)
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dyadic_sieve_block_mass (P B : Finset ℕ) (g : ℕ → ℝ) {z C : ℝ}
    (hz : 1 < z) (j : ℕ) (hP : ∀ p ∈ P, p.Prime)
    (hg : ∀ p ∈ P, 0 ≤ g p) (hB : B ⊆ P)
    (hlo : ∀ p ∈ B, Real.log z / (2 : ℝ)^(j + 1) < Real.log (p : ℝ))
    (hhi : ∀ p ∈ B, Real.log (p : ℝ) ≤ Real.log z / (2 : ℝ)^j)
    (hshell : ∀ w : ℝ, 1 < w → (∑ p ∈ P.filter (fun p : ℕ => w < (p : ℝ) ∧ (p : ℝ) ≤ w^2), g p) ≤ C) :
    (∑ p ∈ B, g p) ≤ C := by
  let w := Real.exp (Real.log z / (2 : ℝ)^(j + 1))
  have hw : 1 < w := Real.one_lt_exp_iff.mpr (div_pos (Real.log_pos hz) (by positivity))
  have hsquare : w^2 = Real.exp (Real.log z / (2 : ℝ)^j) := by
    dsimp only [w]
    rw [pow_two, ← Real.exp_add]
    congr 1
    rw [pow_succ]
    field_simp
    ring
  have hsubset : B ⊆ P.filter (fun p : ℕ => w < (p : ℝ) ∧ (p : ℝ) ≤ w^2) := by
    intro p hp
    have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr (hP p (hB hp)).pos
    refine mem_filter.mpr ⟨hB hp, ?_, ?_⟩
    · simpa only [Real.exp_log hp0] using Real.exp_lt_exp.mpr (hlo p hp)
    · rw [hsquare]
      simpa only [Real.exp_log hp0] using Real.exp_le_exp.mpr (hhi p hp)
  exact (sum_le_sum_of_subset_of_nonneg hsubset
    (fun p hp _ => hg p (mem_filter.mp hp).1)).trans (hshell w hw)
end
section
open Finset
section ResiduePath
variable {N J ell n : ℕ} {P : Fin N → Finset ℕ}
  (C : Fin n → Fin N → Finset (Fin J)) (aux : ∀ j, PhysicalAuxLabels P (C j))
  (k : Fin n → ℤ) (L : Fin (n + 1) → PhysicalMarkLists P J ell)
  (a : Fin (n + 1) → ℤ) (σ τ : Fin n → PhysicalPermutations (Fin N) J ell)
  (hstep : ∀ j : Fin n, a j.succ = a j.castSucc +
    k j * (physicalD (C j) (physicalPermuteLabels (σ j) (L j.castSucc)) (aux j) : ℤ))
  (ζ : ∀ p : PhysicalPrime P, ZMod p.2.val)
  (hmarks : ∀ j : Fin (n + 1), ∀ p ∈ physicalMarkedPrimes (L j),
    ζ p = -(a j : ZMod p.2.val))
variable
  (hlist : ∀ j : Fin n, physicalListAdmissible (C j) (aux j)
    (physicalPermuteLabels (σ j) (L j.castSucc))
    (physicalPermuteLabels (τ j) (L j.succ)))
  (hP : ∀ g p, p ∈ P g → Nat.Prime p)
  (hdis : Pairwise (fun g h => Disjoint (P g) (P h)))
  (hk : ∀ j : Fin n, ∀ g s, ¬ ((L j.castSucc g s).val : ℤ) ∣ k j)
  (β : (g : Fin N) → ↥(P g) → ℝ) (η : Fin N → Fin (n + 1) → ℝ)
  (V ρ : Fin N → ℝ) (hV : ∀ g, V g ≠ 0) (cap : ℕ)
variable [∀ g, ∀ p : ↥(P g), NeZero p.val]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalJointCappedVisitKernel (j : ℕ) :
    ((p : PhysicalPrime P) → GhostPhaseState (ZMod p.2.val)) →
    ((p : PhysicalPrime P) → GhostPhaseState (ZMod p.2.val)) → ℝ :=
  ghostPhaseCappedDampedVisit
    (fun p => globalBirthFiniteActivity (physicalGroupBareFiniteActivity L p.1) j p.2)
    (fun _ => 0) (fun p => η p.1 (globalBirthFiniteIndex n j))
    (fun p => β p.1 p.2) (fun p => ρ p.1) cap
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalJointCappedMovingEdgeKernel (j : ℕ) :
    ((p : PhysicalPrime P) → GhostPhaseState (ZMod p.2.val)) →
    ((p : PhysicalPrime P) → GhostPhaseState (ZMod p.2.val)) → ℝ :=
  ghostPhaseCappedDampedMovingEdge
    (fun p => globalBirthFiniteActivity (physicalGroupBareFiniteActivity L p.1) (j + 1) p.2)
    (fun p => globalBirthFiniteActivity (physicalGroupBareFiniteActivity L p.1) j p.2)
    (fun p => physicalResidueAbsoluteHit a p.1 p.2 (j + 1) - physicalResidueAbsoluteHit a p.1 p.2 j)
    (fun p => β p.1 p.2) (fun p => V p.1) (fun p => ρ p.1) (fun p => ρ p.1) cap
end ResiduePath
end
section
open Finset
open scoped Classical
section Joint
variable {N : ℕ} {P : Fin N → Type*} [∀ g, Fintype (P g)]
  [∀ g, DecidableEq (P g)] {R : (g : Fin N) → P g → Type*}
  [∀ g p, AddGroup (R g p)]
  [∀ g p, DecidableEq (R g p)]
  {a b : (g : Fin N) → P g → Bool}
end Joint
end
section
open Finset Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev SharedActiveLabels {G : Type*} (P : G → Type*) {M : G → ℕ}
    (S : ∀ g, Finset (Fin (M g))) := ∀ g, Fin (S g).card → P g
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def productActiveMemorySplit {G : Type*} {P Z : G → Type*} {M : G → ℕ}
    (S : ∀ g, Finset (Fin (M g))) (B : ℕ) :
    ProductBoundedOrderedState P Z M B ≃
      SharedActiveLabels P S × ProductBoundedOrderedState P Z (fun g => (S g)ᶜ.card) B where
  toFun x := (fun g => (activeMemorySplit (S g) B (x g)).1,
    fun g => (activeMemorySplit (S g) B (x g)).2)
  invFun y := fun g => (activeMemorySplit (S g) B).symm (y.1 g, y.2 g)
  left_inv x := by
    funext g
    exact (activeMemorySplit (S g) B).symm_apply_apply (x g)
  right_inv y := by
    apply Prod.ext
    · funext g
      exact congrArg Prod.fst ((activeMemorySplit (S g) B).apply_symm_apply (y.1 g, y.2 g))
    · funext g
      exact congrArg Prod.snd ((activeMemorySplit (S g) B).apply_symm_apply (y.1 g, y.2 g))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def sharedActiveWeight {G : Type*} [Fintype G] {P : G → Type*} {M : G → ℕ}
    (S : ∀ g, Finset (Fin (M g))) (μ : ∀ g, P g → ℝ) (c : SharedActiveLabels P S) : ℝ :=
  ∏ g, ∏ i, μ g (c g i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sharedActiveWeight_nonneg {G : Type*} [Fintype G] {P : G → Type*} {M : G → ℕ}
    (S : ∀ g, Finset (Fin (M g))) (μ : ∀ g, P g → ℝ) (hμ : ∀ g p, 0 ≤ μ g p)
    (c : SharedActiveLabels P S) : 0 ≤ sharedActiveWeight S μ c :=
  prod_nonneg fun g _ => prod_nonneg fun _i _ => hμ g _
section
variable
  {G : Type*}
  [sharedInstance1 : Fintype G]
  {P Z : G → Type*}
  {M : G → ℕ}
  (S : ∀ g, Finset (Fin (M g)))
  (B : ℕ)
include G sharedInstance1 P Z M S B
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem productActiveMemorySplit_weight
    (μ : ∀ g, P g → ℝ) (ν : ∀ g, Z g → ℝ)
    (x : ProductBoundedOrderedState P Z M B) :
    productMemoryWeight μ ν x =
      sharedActiveWeight S μ (productActiveMemorySplit S B x).1 *
        productMemoryWeight μ ν (productActiveMemorySplit S B x).2 := by
  unfold productMemoryWeight sharedActiveWeight
  simp_rw [activeMemorySplit_weight (S _) B]
  exact prod_mul_distrib
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem productActiveMemorySplit_weight_symm
    (μ : ∀ g, P g → ℝ) (ν : ∀ g, Z g → ℝ) (c : SharedActiveLabels P S)
    (y : ProductBoundedOrderedState P Z (fun g => (S g)ᶜ.card) B) :
    productMemoryWeight μ ν ((productActiveMemorySplit S B).symm (c, y)) =
      sharedActiveWeight S μ c * productMemoryWeight μ ν y := by
  rw [productActiveMemorySplit_weight S B μ ν, Equiv.apply_symm_apply]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem productActiveMemorySplit_total_memory
    (x : ProductBoundedOrderedState P Z M B) :
    productTotalMemory (productActiveMemorySplit S B x).2 = productTotalMemory x := by
  apply sum_congr rfl
  intro g _
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem productActiveMemorySplit_total_memory_symm
    (c : SharedActiveLabels P S)
    (y : ProductBoundedOrderedState P Z (fun g => (S g)ᶜ.card) B) :
    productTotalMemory ((productActiveMemorySplit S B).symm (c, y)) = productTotalMemory y := by
  have h := productActiveMemorySplit_total_memory S B ((productActiveMemorySplit S B).symm (c, y))
  simpa only [Equiv.apply_symm_apply] using h.symm
end
section
variable
  {G : Type*}
  [sharedInstance1 : DecidableEq G]
  {P Z : G → Type*}
  {M : G → ℕ}
  (S : ∀ g, Finset (Fin (M g)))
  (B : ℕ)
include G sharedInstance1 P Z M S B
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem productActiveMemorySplit_symm_permute
    (c : SharedActiveLabels P S)
    (y : ProductBoundedOrderedState P Z (fun g => (S g)ᶜ.card) B)
    (g : G) (τ : Equiv.Perm (Fin (y g).2.1.val)) :
    (productActiveMemorySplit S B).symm (c, productMemoryPermuteAt y g τ) =
      productMemoryPermuteAt ((productActiveMemorySplit S B).symm (c, y)) g τ := by
  funext h
  by_cases hh : h = g
  · subst h
    change (activeMemorySplit (S g) B).symm
      (c g, (productMemoryPermuteAt y g τ) g) = _
    simp only [productMemoryPermuteAt, Function.update_self]
    rfl
  · change (activeMemorySplit (S h) B).symm
      (c h, (productMemoryPermuteAt y g τ) h) = _
    simp only [productMemoryPermuteAt, Function.update_of_ne hh]
    rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem productActiveMemorySlice_symmetric
    (f : ProductBoundedOrderedState P Z M B → ℂ) (hf : ProductMemorySymmetric f)
    (c : SharedActiveLabels P S) :
    ProductMemorySymmetric (equivFiberSlice (productActiveMemorySplit S B) f c) := by
  intro y g τ
  unfold equivFiberSlice
  rw [productActiveMemorySplit_symm_permute]
  exact hf ((productActiveMemorySplit S B).symm (c, y)) g τ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem productActiveMemorySplit_permute
    (x : ProductBoundedOrderedState P Z M B)
    (g : G) (τ : Equiv.Perm (Fin (x g).2.1.val)) :
    productActiveMemorySplit S B (productMemoryPermuteAt x g τ) =
      ((productActiveMemorySplit S B x).1,
        productMemoryPermuteAt (productActiveMemorySplit S B x).2 g τ) := by
  apply Prod.ext
  · funext h
    change (activeMemorySplit (S h) B ((productMemoryPermuteAt x g τ) h)).1 = _
    by_cases hh : h = g
    · subst h
      simp only [productMemoryPermuteAt, Function.update_self]
      rfl
    · simp only [productMemoryPermuteAt, Function.update_of_ne hh]
      rfl
  · funext h
    change (activeMemorySplit (S h) B ((productMemoryPermuteAt x g τ) h)).2 = _
    by_cases hh : h = g
    · subst h
      simp only [productMemoryPermuteAt, Function.update_self]
      rfl
    · simp only [productMemoryPermuteAt, Function.update_of_ne hh]
      rfl
end
end
section
open Finset Classical
end
section
open scoped BigOperators Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_weighted_mean_selfadjoint {X : Type*} [Fintype X]
    (μ : X → ℝ) (f g : X → ℂ) :
    (∑ x, (μ x : ℂ) * ((starRingEnd ℂ) (∑ y, (μ y : ℂ) * f y) * g x)) =
      ∑ x, (μ x : ℂ) * ((starRingEnd ℂ) (f x) * ∑ y, (μ y : ℂ) * g y) := by
  calc
    _ = (starRingEnd ℂ) (∑ y, (μ y : ℂ) * f y) * ∑ x, (μ x : ℂ) * g x := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ = _ := by
      rw [map_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      simp only [map_mul, Complex.conj_ofReal, mul_assoc]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_coordinate_average_selfadjoint {I : Type*} [Fintype I] [DecidableEq I]
    {X : I → Type*} [∀ i, Fintype (X i)] (μ : ∀ i, X i → ℝ) (i : I)
    (f g : (∀ j, X j) → ℂ) :
    (∑ x, (finiteProductWeight μ x : ℂ) *
      ((starRingEnd ℂ) (finiteCoordinateAverage μ i f x) * g x)) =
      ∑ x, (finiteProductWeight μ x : ℂ) *
        ((starRingEnd ℂ) (f x) * finiteCoordinateAverage μ i g x) := by
  rw [finite_product_expectation_split μ i, finite_product_expectation_split μ i]
  apply Finset.sum_congr rfl
  intro z _
  congr 1
  simp only [finite_coordinate_average_split]
  exact finite_weighted_mean_selfadjoint (μ i)
    (fun y => f ((Equiv.piSplitAt i X).symm (y, z)))
    (fun y => g ((Equiv.piSplitAt i X).symm (y, z)))
section
variable
  {I : Type*}
  [sharedInstance1 : DecidableEq I]
  {X : I → Type*}
  [sharedInstance3 : ∀ i, Fintype (X i)]
  (μ : ∀ i, X i → ℝ)
  (i : I)
include I sharedInstance1 X sharedInstance3 μ i
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_coordinate_average_sub
    (f g : (∀ j, X j) → ℂ) :
    finiteCoordinateAverage μ i (f - g) = finiteCoordinateAverage μ i f - finiteCoordinateAverage μ i g := by
  funext x
  simp only [finite_coordinate_average_update, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_coordinate_average_complement_zero
    (hmass : ∑ y, μ i y = 1) (f : (∀ j, X j) → ℂ) :
    finiteCoordinateAverage μ i (f - finiteCoordinateAverage μ i f) = 0 := by
  rw [finite_coordinate_average_sub, finite_coordinate_average_idempotent μ i hmass, sub_self]
end
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_subsets_disjoint_blocks_product {G α : Type*} [Fintype G] [DecidableEq α]
    (B : G → Finset α) (F : G → Finset α → ℝ)
    (hdisj : Pairwise (fun g k => Disjoint (B g) (B k))) :
    (∑ S ∈ (univ.biUnion B).powerset, ∏ g, F g (S ∩ B g)) =
      ∏ g, ∑ S ∈ (B g).powerset, F g S := by
  classical
  let Pool := univ.biUnion B
  let forward : Pool.powerset → ∀ g, (B g).powerset := fun S g =>
    ⟨S.val ∩ B g, mem_powerset.mpr inter_subset_right⟩
  let backward : (∀ g, (B g).powerset) → Pool.powerset := fun x =>
    ⟨univ.biUnion (fun g => (x g).val), mem_powerset.mpr (by
      intro p hp
      obtain ⟨g, hg, hpg⟩ := mem_biUnion.mp hp
      exact mem_biUnion.mpr ⟨g, hg, (mem_powerset.mp (x g).property) hpg⟩)⟩
  have hleft : Function.LeftInverse backward forward := by
    intro S
    apply Subtype.ext
    ext p
    change p ∈ univ.biUnion (fun g => S.val ∩ B g) ↔ p ∈ S.val
    constructor
    · intro hp
      obtain ⟨g, _, hpg⟩ := mem_biUnion.mp hp
      exact (mem_inter.mp hpg).1
    · intro hp
      obtain ⟨g, hg, hpg⟩ := mem_biUnion.mp ((mem_powerset.mp S.property) hp)
      exact mem_biUnion.mpr ⟨g, hg, mem_inter.mpr ⟨hp, hpg⟩⟩
  have hright : Function.RightInverse backward forward := by
    intro x
    funext g
    apply Subtype.ext
    ext p
    change p ∈ (univ.biUnion (fun k => (x k).val)) ∩ B g ↔ p ∈ (x g).val
    constructor
    · intro hp
      obtain ⟨hpU, hpB⟩ := mem_inter.mp hp
      obtain ⟨k, _, hpk⟩ := mem_biUnion.mp hpU
      by_cases hkg : k = g
      · subst k
        exact hpk
      · exact (disjoint_left.mp (hdisj hkg) ((mem_powerset.mp (x k).property) hpk) hpB).elim
    · intro hp
      exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨g, mem_univ g, hp⟩,
        (mem_powerset.mp (x g).property) hp⟩
  let e : Pool.powerset ≃ (∀ g, (B g).powerset) :=
    ⟨forward, backward, hleft, hright⟩
  calc
    _ = ∑ S : Pool.powerset, ∏ g, F g (S.val ∩ B g) :=
      (sum_coe_sort Pool.powerset _).symm
    _ = ∑ x : ∀ g, (B g).powerset, ∏ g, F g (x g).val :=
      Fintype.sum_equiv e _ _ (fun _ => rfl)
    _ = ∏ g, ∑ S : (B g).powerset, F g S.val :=
      (Fintype.prod_sum (fun g (S : (B g).powerset) => F g S.val)).symm
    _ = _ := prod_congr rfl (fun g _ => sum_coe_sort (B g).powerset (F g))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_subsets_disjoint_finset_blocks_product {G α : Type*} [DecidableEq α]
    (J : Finset G) (B : G → Finset α) (F : G → Finset α → ℝ)
    (hdisj : (J : Set G).PairwiseDisjoint B) :
    (∑ S ∈ (J.biUnion B).powerset, ∏ g ∈ J, F g (S ∩ B g)) =
      ∏ g ∈ J, ∑ S ∈ (B g).powerset, F g S := by
  classical
  have hd : Pairwise (fun g k : J => Disjoint (B g.val) (B k.val)) := by
    intro g k hne
    exact hdisj g.property k.property (fun he => hne (Subtype.ext he))
  have he : univ.biUnion (fun g : J => B g.val) = J.biUnion B := by
    ext p
    simp only [mem_biUnion, mem_univ, true_and, Subtype.exists, exists_prop]
  have hh := sum_subsets_disjoint_blocks_product (fun g : J => B g.val)
    (fun g : J => F g.val) hd
  rw [he] at hh
  have hp (S : Finset α) : (∏ g : J, F g.val (S ∩ B g.val)) =
      ∏ g ∈ J, F g (S ∩ B g) := prod_coe_sort J (fun g => F g (S ∩ B g))
  simp_rw [hp] at hh
  rw [prod_coe_sort J (fun g => ∑ S ∈ (B g).powerset, F g S)] at hh
  exact hh
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem block_sieve_subset_monomial_factor {G α : Type*} [DecidableEq α]
    (J : Finset G) (B : G → Finset α) (w : α → ℝ) (S : Finset α)
    (hdisj : (J : Set G).PairwiseDisjoint B) (hs : S ⊆ J.biUnion B) :
    (∏ g ∈ J, ∏ p ∈ S ∩ B g, w p) = ∏ p ∈ S, w p := by
  classical
  have he : J.biUnion (fun g => S ∩ B g) = S := by
    ext p
    simp only [mem_biUnion, mem_inter]
    constructor
    · rintro ⟨g, _, hp, _⟩
      exact hp
    · intro hp
      obtain ⟨g, hg, hpg⟩ := mem_biUnion.mp (hs hp)
      exact ⟨g, hg, hp, hpg⟩
  have hd : (J : Set G).PairwiseDisjoint (fun g => S ∩ B g) := by
    intro i hi j hj hij
    exact (hdisj hi hj hij).mono inter_subset_right inter_subset_right
  rw [← prod_biUnion hd, he]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exclusion_truncation_eq_subset_sum {α : Type*} [DecidableEq α]
    (B : Finset α) (w : α → ℝ) (h : ℕ) :
    exclusionTruncation B w (h + 1) =
      ∑ S ∈ B.powerset, if S.card ≤ h then (-1 : ℝ)^S.card * ∏ p ∈ S, w p else 0 := by
  classical
  unfold exclusionTruncation
  simp_rw [exclusionElementary, powersetCard_eq_filter, sum_filter, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  simp [mem_range]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem block_sieve_upper_atom_factor {G α : Type*} [DecidableEq α]
    (J : Finset G) (B : G → Finset α) (w : α → ℝ) (h : G → ℕ) (S : Finset α)
    (hdisj : (J : Set G).PairwiseDisjoint B) (hs : S ⊆ J.biUnion B) :
    blockSieveSubsetUpperCoefficient J B h S * (∏ p ∈ S, w p) =
      ∏ g ∈ J, if (S ∩ B g).card ≤ h g then
        (-1 : ℝ)^((S ∩ B g).card) * (∏ p ∈ S ∩ B g, w p) else 0 := by
  classical
  by_cases hu : blockSieveUpperSupport J h (blockSieveOccupancy B S)
  · have hp : (∏ g ∈ J, if (S ∩ B g).card ≤ h g then
          (-1 : ℝ)^((S ∩ B g).card) * (∏ p ∈ S ∩ B g, w p) else 0) =
        ∏ g ∈ J, (-1 : ℝ)^(blockSieveOccupancy B S g) * (∏ p ∈ S ∩ B g, w p) := by
      apply prod_congr rfl
      intro g hg
      exact if_pos (hu g hg)
    rw [hp, prod_mul_distrib, prod_pow_eq_pow_sum,
      block_sieve_occupancy_sum_eq_card J B S hdisj hs,
      block_sieve_subset_monomial_factor J B w S hdisj hs,
      block_sieve_subset_upper_coefficient_eq J B h S hdisj hs hu]
  · have hz : blockSieveSubsetUpperCoefficient J B h S = 0 := by
      apply not_ne_iff.mp
      exact fun hn => hu ((block_sieve_subset_upper_coefficient_ne_zero_iff J B h S).mp hn).2
    rw [hz, zero_mul]
    symm
    have hbad : ∃ g ∈ J, ¬blockSieveOccupancy B S g ≤ h g := by
      simpa only [blockSieveUpperSupport, not_forall, not_le, exists_prop] using hu
    obtain ⟨g, hg, hng⟩ := hbad
    apply prod_eq_zero hg
    exact if_neg hng
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem block_sieve_upper_expansion {G α : Type*} [DecidableEq α]
    (J : Finset G) (B : G → Finset α) (w : α → ℝ) (h : G → ℕ)
    (hdisj : (J : Set G).PairwiseDisjoint B) :
    blockSieveUpper J B w h =
      ∑ S ∈ (J.biUnion B).powerset, blockSieveSubsetUpperCoefficient J B h S * ∏ p ∈ S, w p := by
  symm
  calc
    _ = ∑ S ∈ (J.biUnion B).powerset, ∏ g ∈ J, if (S ∩ B g).card ≤ h g then
        (-1 : ℝ)^((S ∩ B g).card) * (∏ p ∈ S ∩ B g, w p) else 0 := by
      apply sum_congr rfl
      intro S hS
      exact block_sieve_upper_atom_factor J B w h S hdisj (mem_powerset.mp hS)
    _ = ∏ g ∈ J, ∑ S ∈ (B g).powerset,
        if S.card ≤ h g then (-1 : ℝ)^S.card * (∏ p ∈ S, w p) else 0 :=
      sum_subsets_disjoint_finset_blocks_product J B
        (fun g S => if S.card ≤ h g then (-1 : ℝ)^S.card * (∏ p ∈ S, w p) else 0) hdisj
    _ = _ := prod_congr rfl (fun g _ => (exclusion_truncation_eq_subset_sum (B g) w (h g)).symm)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exclusion_elementary_eq_subset_sum {α : Type*} [DecidableEq α]
    (B : Finset α) (w : α → ℝ) (k : ℕ) :
    exclusionElementary B w k =
      ∑ S ∈ B.powerset, if S.card = k then ∏ p ∈ S, w p else 0 := by
  simp only [exclusionElementary, powersetCard_eq_filter, sum_filter]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem block_sieve_correction_atom_factor {G α : Type*} [DecidableEq G] [DecidableEq α]
    (J : Finset G) (B : G → Finset α) (w : α → ℝ) (h : G → ℕ) (j : G) (S : Finset α)
    (hdisj : (J : Set G).PairwiseDisjoint B) (hj : j ∈ J) (hs : S ⊆ J.biUnion B) :
    blockSieveSubsetCorrectionAt J B h j S * (∏ p ∈ S, w p) =
      ∏ g ∈ J, if g = j then
        (if (S ∩ B g).card = h g + 1 then ∏ p ∈ S ∩ B g, w p else 0)
      else (if (S ∩ B g).card ≤ h g then
        (-1 : ℝ)^((S ∩ B g).card) * (∏ p ∈ S ∩ B g, w p) else 0) := by
  classical
  let n := blockSieveOccupancy B S
  let m : G → ℝ := fun g => ∏ p ∈ S ∩ B g, w p
  have hm : m j * (∏ g ∈ J.erase j, m g) = ∏ p ∈ S, w p := by
    rw [mul_prod_erase J m hj]
    exact block_sieve_subset_monomial_factor J B w S hdisj hs
  change _ = ∏ g ∈ J, if g = j then (if n g = h g + 1 then m g else 0)
    else (if n g ≤ h g then (-1 : ℝ)^(n g) * m g else 0)
  by_cases hc : blockSieveCorrectionSupport J h n j
  · have hcoef : blockSieveSubsetCorrectionAt J B h j S = (-1 : ℝ)^(∑ g ∈ J.erase j, n g) := by
      dsimp only [n] at hc ⊢
      simp only [blockSieveSubsetCorrectionAt, if_pos hs, blockSieveCorrectionAt, if_pos hc]
      congr 1
      apply sum_congr
      · ext g
        simp only [mem_erase]
      · intro g _
        rfl
    rw [hcoef, ← mul_prod_erase J _ hj, if_pos rfl, if_pos hc.2.1]
    have hrest : (∏ g ∈ J.erase j, if g = j then (if n g = h g + 1 then m g else 0)
        else (if n g ≤ h g then (-1 : ℝ)^(n g) * m g else 0)) =
        ∏ g ∈ J.erase j, (-1 : ℝ)^(n g) * m g := by
      apply prod_congr rfl
      intro g hg
      rw [if_neg (mem_erase.mp hg).1, if_pos (hc.2.2 g (mem_erase.mp hg).2 (mem_erase.mp hg).1)]
    rw [hrest, prod_mul_distrib, prod_pow_eq_pow_sum, ← hm]
    ring
  · have hcoef : blockSieveSubsetCorrectionAt J B h j S = 0 := by
      dsimp only [n] at hc
      simp only [blockSieveSubsetCorrectionAt, if_pos hs, blockSieveCorrectionAt, if_neg hc]
    rw [hcoef, zero_mul]
    symm
    by_cases hjc : n j = h j + 1
    · have hex : ∃ g ∈ J, g ≠ j ∧ ¬n g ≤ h g := by
        by_contra hn
        apply hc
        refine ⟨hj, hjc, ?_⟩
        intro g hg hgj
        by_contra hb
        exact hn ⟨g, hg, hgj, hb⟩
      obtain ⟨g, hg, hgj, hbad⟩ := hex
      apply prod_eq_zero hg
      rw [if_neg hgj, if_neg hbad]
    · apply prod_eq_zero hj
      rw [if_pos rfl, if_neg hjc]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem block_sieve_correction_at_expansion {G α : Type*} [DecidableEq G] [DecidableEq α]
    (J : Finset G) (B : G → Finset α) (w : α → ℝ) (h : G → ℕ) (j : G)
    (hdisj : (J : Set G).PairwiseDisjoint B) (hj : j ∈ J) :
    exclusionElementary (B j) w (h j + 1) *
        (∏ g ∈ J.erase j, exclusionTruncation (B g) w (h g + 1)) =
      ∑ S ∈ (J.biUnion B).powerset, blockSieveSubsetCorrectionAt J B h j S * ∏ p ∈ S, w p := by
  classical
  symm
  let F : G → Finset α → ℝ := fun g S => if g = j then
    (if S.card = h g + 1 then ∏ p ∈ S, w p else 0)
    else (if S.card ≤ h g then (-1 : ℝ)^S.card * (∏ p ∈ S, w p) else 0)
  calc
    _ = ∑ S ∈ (J.biUnion B).powerset, ∏ g ∈ J, F g (S ∩ B g) := by
      apply sum_congr rfl
      intro S hS
      exact block_sieve_correction_atom_factor J B w h j S hdisj hj (mem_powerset.mp hS)
    _ = ∏ g ∈ J, ∑ S ∈ (B g).powerset, F g S :=
      sum_subsets_disjoint_finset_blocks_product J B F hdisj
    _ = exclusionElementary (B j) w (h j + 1) *
        (∏ g ∈ J.erase j, exclusionTruncation (B g) w (h g + 1)) := by
      rw [← mul_prod_erase J (fun g => ∑ S ∈ (B g).powerset, F g S) hj]
      apply congrArg₂ (· * ·)
      · simp only [F, if_pos rfl, ← exclusion_elementary_eq_subset_sum]
      · apply prod_congr rfl
        intro g hg
        simp only [F, if_neg (mem_erase.mp hg).1, ← exclusion_truncation_eq_subset_sum]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem block_sieve_lower_expansion {G α : Type*} [DecidableEq α]
    (J : Finset G) (B : G → Finset α) (w : α → ℝ) (h : G → ℕ)
    (hdisj : (J : Set G).PairwiseDisjoint B) :
    blockSieveLower J B w h =
      ∑ S ∈ (J.biUnion B).powerset, blockSieveSubsetLowerCoefficient J B h S * ∏ p ∈ S, w p := by
  classical
  rw [block_sieve_subset_weighted_expansion, blockSieveLower,
    block_sieve_upper_expansion J B w h hdisj]
  apply congrArg₂ (· - ·) rfl
  apply sum_congr rfl
  intro j hj
  exact block_sieve_correction_at_expansion J B w h j hdisj hj
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def blockSieveRelativeTailConstant (C η : ℝ) : ℝ :=
  Real.exp (C / η) * (Real.exp (C * Real.exp 1) / (1 - Real.exp (-1)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def blockSieveModelErrorConstant (C η : ℝ) : ℝ :=
  blockSieveRelativeTailConstant C η * Real.exp (blockSieveRelativeTailConstant C η)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem block_sieve_relative_tail_constant_pos (C η : ℝ) :
    0 < blockSieveRelativeTailConstant C η := by
  unfold blockSieveRelativeTailConstant
  apply mul_pos (Real.exp_pos _) (div_pos (Real.exp_pos _) _)
  exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem block_sieve_model_error_constant_pos (C η : ℝ) :
    0 < blockSieveModelErrorConstant C η :=
  mul_pos (block_sieve_relative_tail_constant_pos C η) (Real.exp_pos _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem block_sieve_relative_sum_bound {ι : Type*} {C η : ℝ}
    (hη : 0 < η) (hC : 0 ≤ C) {h : ℕ} (hh : 1 ≤ h)
    (J : Finset ℕ) (B : ℕ → Finset ι) (w : ι → ℝ)
    (hw : ∀ j ∈ J, ∀ i ∈ B j, 0 ≤ w i ∧ w i ≤ 1 - η)
    (hsum : ∀ j ∈ J, (∑ i ∈ B j, w i) ≤ C) :
    (∑ j ∈ J, exclusionElementary (B j) w ((j + 1)*h + 1) /
      (∏ i ∈ B j, (1 - w i))) ≤
      blockSieveRelativeTailConstant C η * Real.exp (-(h : ℝ)) := by
  calc
    _ ≤ ∑ j ∈ J, Real.exp (C / η) *
        (C^((j + 1)*h + 1) / (((j + 1)*h + 1).factorial : ℝ)) := by
      apply sum_le_sum
      intro j hj
      exact block_sieve_relative_error_bound (B j) w hη hC (hw j hj) (hsum j hj) _
    _ = Real.exp (C / η) * (∑ j ∈ J,
        C^((j + 1)*h + 1) / (((j + 1)*h + 1).factorial : ℝ)) := (mul_sum ..).symm
    _ ≤ Real.exp (C / η) *
        ((Real.exp (C * Real.exp 1) / (1 - Real.exp (-1))) * Real.exp (-(h : ℝ))) :=
      mul_le_mul_of_nonneg_left (block_sieve_factorial_tail_bound hC hh J) (Real.exp_pos _).le
    _ = _ := by unfold blockSieveRelativeTailConstant; ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem block_sieve_model_bounds {ι : Type*} {C η : ℝ}
    (hη : 0 < η) (hC : 0 ≤ C) {h : ℕ} (hh : 1 ≤ h) (heven : Even h)
    (J : Finset ℕ) (B : ℕ → Finset ι) (w : ι → ℝ)
    (hw : ∀ j ∈ J, ∀ i ∈ B j, 0 ≤ w i ∧ w i ≤ 1 - η)
    (hsum : ∀ j ∈ J, (∑ i ∈ B j, w i) ≤ C) :
    let A := ∏ j ∈ J, ∏ i ∈ B j, (1 - w i)
    let cap := fun j => (j + 1)*h
    let err := A * blockSieveModelErrorConstant C η * Real.exp (-(h : ℝ))
    0 ≤ blockSieveCorrection J B w cap ∧
      blockSieveCorrection J B w cap ≤ err ∧
      |blockSieveUpper J B w cap - A| ≤ err ∧
      |blockSieveLower J B w cap - A| ≤ err := by
  classical
  dsimp only
  have hdec : (fun a b : ℕ => Classical.propDecidable (a = b)) =
      instDecidableEqNat := Subsingleton.elim _ _
  let a := fun j => ∏ i ∈ B j, (1 - w i)
  let e := fun j => exclusionElementary (B j) w ((j + 1)*h + 1)
  let u := fun j => exclusionTruncation (B j) w ((j + 1)*h + 1)
  let R := ∑ j ∈ J, e j / a j
  let K₀ := blockSieveRelativeTailConstant C η
  have hcorr_eq : blockSieveCorrection J B w (fun j => (j + 1)*h) =
      ∑ j ∈ J, e j * ∏ k ∈ J.erase j, u k := by
    unfold blockSieveCorrection
    rw [hdec]
  have hw1 : ∀ j ∈ J, ∀ i ∈ B j, 0 ≤ w i ∧ w i ≤ 1 := by
    intro j hj i hi
    exact ⟨(hw j hj i hi).1, by linarith [(hw j hj i hi).2]⟩
  have hc : ∀ j ∈ J, Even ((j + 1)*h) := fun j _ => heven.mul_left (j + 1)
  have ha : ∀ j ∈ J, 0 < a j := by
    intro j hj
    apply prod_pos
    intro i hi
    linarith [(hw j hj i hi).2]
  have hloc : ∀ j ∈ J, 0 ≤ u j ∧ a j ≤ u j ∧ u j - a j ≤ e j := by
    intro j hj
    exact block_sieve_local_bounds (B j) w (hw1 j hj) (hc j hj)
  have he : ∀ j ∈ J, 0 ≤ e j := by
    intro j hj
    linarith [(hloc j hj).2.1, (hloc j hj).2.2]
  have hA : 0 ≤ ∏ j ∈ J, a j := prod_nonneg (fun j hj => (ha j hj).le)
  have hR0 : 0 ≤ R := sum_nonneg (fun j hj => div_nonneg (he j hj) (ha j hj).le)
  have hR : R ≤ K₀ * Real.exp (-(h : ℝ)) :=
    block_sieve_relative_sum_bound hη hC hh J B w hw hsum
  have hdecay : Real.exp (-(h : ℝ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg h))
  have hK₀ : 0 ≤ K₀ := (block_sieve_relative_tail_constant_pos C η).le
  have hRK : R ≤ K₀ := hR.trans (mul_le_of_le_one_right hK₀ hdecay)
  have hRexp : R * Real.exp R ≤
      blockSieveModelErrorConstant C η * Real.exp (-(h : ℝ)) := by
    calc
      _ ≤ (K₀ * Real.exp (-(h : ℝ))) * Real.exp K₀ :=
        mul_le_mul hR (Real.exp_le_exp.mpr hRK) (Real.exp_pos _).le
          (mul_nonneg hK₀ (Real.exp_pos _).le)
      _ = _ := by unfold blockSieveModelErrorConstant; dsimp [K₀]; ring
  have hcorr0 : 0 ≤ blockSieveCorrection J B w (fun j => (j + 1)*h) := by
    have hraw : 0 ≤ ∑ j ∈ J, e j * ∏ k ∈ J.erase j, u k := by
      apply sum_nonneg
      intro j hj
      exact mul_nonneg (he j hj)
        (prod_nonneg (fun k hk => (hloc k (mem_of_mem_erase hk)).1))
    rw [hcorr_eq]
    exact hraw
  have hcorr : blockSieveCorrection J B w (fun j => (j + 1)*h) ≤
      (∏ j ∈ J, a j) * blockSieveModelErrorConstant C η * Real.exp (-(h : ℝ)) := by
    calc
      _ ≤ (∏ j ∈ J, a j) * R * Real.exp R :=
        by
          rw [hcorr_eq]
          exact block_sieve_model_correction_upper J a e u ha he (fun j hj => (hloc j hj).1)
            (fun j hj => by linarith [(hloc j hj).2.2])
      _ = (∏ j ∈ J, a j) * (R * Real.exp R) := by ring
      _ ≤ (∏ j ∈ J, a j) *
          (blockSieveModelErrorConstant C η * Real.exp (-(h : ℝ))) :=
        mul_le_mul_of_nonneg_left hRexp hA
      _ = _ := by ring
  have hs := block_sieve_sandwich J B w (fun j => (j + 1)*h) hw1 hc
  have hd := block_sieve_difference_bound J B w (fun j => (j + 1)*h) hw1 hc
  refine ⟨hcorr0, hcorr, ?_, ?_⟩
  · rw [abs_of_nonneg hd.1]
    exact hd.2.trans hcorr
  · rw [abs_of_nonpos (sub_nonpos.mpr hs.1)]
    dsimp only [blockSieveLower] at *
    change _ ≤ (∏ j ∈ J, a j) * blockSieveModelErrorConstant C η * Real.exp (-(h : ℝ))
    have hsa : (∏ j ∈ J, a j) ≤ blockSieveUpper J B w (fun j => (j + 1)*h) := hs.2
    change -((blockSieveUpper J B w (fun j => (j + 1)*h) -
      blockSieveCorrection J B w (fun j => (j + 1)*h)) - (∏ j ∈ J, a j)) ≤ _
    linarith
end
section
open Finset
section ResiduePath
variable {N J ell n : ℕ} {P : Fin N → Finset ℕ}
  (C : Fin n → Fin N → Finset (Fin J)) (aux : ∀ j, PhysicalAuxLabels P (C j))
  (k : Fin n → ℤ) (L : Fin (n + 1) → PhysicalMarkLists P J ell)
  (a : Fin (n + 1) → ℤ) (σ τ : Fin n → PhysicalPermutations (Fin N) J ell)
  (hstep : ∀ j : Fin n, a j.succ = a j.castSucc +
    k j * (physicalD (C j) (physicalPermuteLabels (σ j) (L j.castSucc)) (aux j) : ℤ))
  (ζ : ∀ p : PhysicalPrime P, ZMod p.2.val)
  (hmarks : ∀ j : Fin (n + 1), ∀ p ∈ physicalMarkedPrimes (L j),
    ζ p = -(a j : ZMod p.2.val))
variable
  (hlist : ∀ j : Fin n, physicalListAdmissible (C j) (aux j)
    (physicalPermuteLabels (σ j) (L j.castSucc))
    (physicalPermuteLabels (τ j) (L j.succ)))
  (hP : ∀ g p, p ∈ P g → Nat.Prime p)
  (hdis : Pairwise (fun g h => Disjoint (P g) (P h)))
  (hk : ∀ j : Fin n, ∀ g s, ¬ ((L j.castSucc g s).val : ℤ) ∣ k j)
  (β : (g : Fin N) → ↥(P g) → ℝ) (η : Fin N → Fin (n + 1) → ℝ)
  (V ρ : Fin N → ℝ) (hV : ∀ g, V g ≠ 0) (cap : ℕ)
variable [∀ g, ∀ p : ↥(P g), NeZero p.val]
end ResiduePath
end
section
open Finset
open scoped Classical
section Joint
variable {N : ℕ} {P : Fin N → Type*} [∀ g, Fintype (P g)]
  [∀ g, DecidableEq (P g)] {R : (g : Fin N) → P g → Type*}
variable [∀ g p, AddGroup (R g p)]
  [∀ g p, DecidableEq (R g p)]
  {a b : (g : Fin N) → P g → Bool}
end Joint
end
section
open Finset Classical
section
variable {G : Type*} [Fintype G] [DecidableEq G]
  {P Z : G → Type*} [∀ g, Fintype (P g)] [∀ g, Fintype (Z g)]
  {M : G → ℕ} (S : ∀ g, Finset (Fin (M g))) (B : ℕ)
  {A : SharedActiveLabels P S → Type*} [∀ c, Fintype (A c)]
end
end
section
open scoped BigOperators Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def finiteCoordinateChoice {I : Type*} [DecidableEq I]
    {X : I → Type*} [∀ i, Fintype (X i)] (μ : ∀ i, X i → ℝ)
    (i : I) (active : Finset I) (f : (∀ j, X j) → ℂ) : (∀ j, X j) → ℂ :=
  if i ∈ active then f - finiteCoordinateAverage μ i f else finiteCoordinateAverage μ i f
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def finiteCoordinateComponent {I : Type*} [DecidableEq I]
    {X : I → Type*} [∀ i, Fintype (X i)] (μ : ∀ i, X i → ℝ)
    (active : Finset I) : List I → ((∀ j, X j) → ℂ) → ((∀ j, X j) → ℂ)
  | [], f => f
  | i :: is, f => finiteCoordinateChoice μ i active (finiteCoordinateComponent μ active is f)
section
variable
  {I : Type*}
  [sharedInstance1 : DecidableEq I]
  {X : I → Type*}
  [sharedInstance3 : ∀ i, Fintype (X i)]
  (μ : ∀ i, X i → ℝ)
include I sharedInstance1 X sharedInstance3 μ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_coordinate_average_zero  (i : I) :
    finiteCoordinateAverage μ i 0 = 0 := by
  funext x
  simp only [finite_coordinate_average_update, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_coordinate_choice_zero  (i : I) (S : Finset I) :
    finiteCoordinateChoice μ i S 0 = 0 := by
  simp only [finiteCoordinateChoice, finite_coordinate_average_zero, sub_self, ite_self]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_coordinate_average_choice
    (i j : I) (S : Finset I) (f : (∀ k, X k) → ℂ) :
    finiteCoordinateAverage μ i (finiteCoordinateChoice μ j S f) =
      finiteCoordinateChoice μ j S (finiteCoordinateAverage μ i f) := by
  by_cases hj : j ∈ S
  · simp only [finiteCoordinateChoice, if_pos hj, finite_coordinate_average_sub]
    rw [finite_coordinate_average_commute μ i j]
  · simp only [finiteCoordinateChoice, if_neg hj]
    exact finite_coordinate_average_commute μ i j f
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_coordinate_component_congr
    (S T : Finset I) (is : List I) (h : ∀ i ∈ is, (i ∈ S ↔ i ∈ T))
    (f : (∀ j, X j) → ℂ) :
    finiteCoordinateComponent μ S is f = finiteCoordinateComponent μ T is f := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [finiteCoordinateComponent]
    rw [ih (fun j hj => h j (List.mem_cons_of_mem _ hj))]
    simp only [finiteCoordinateChoice, h i (List.mem_cons_self)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_coordinate_component_average
    (hmass : ∀ i, ∑ y, μ i y = 1) (S : Finset I) (is : List I) (i : I)
    (hi : i ∈ is) (f : (∀ j, X j) → ℂ) :
    finiteCoordinateAverage μ i (finiteCoordinateComponent μ S is f) =
      if i ∈ S then 0 else finiteCoordinateComponent μ S is f := by
  induction is with
  | nil => simp only [List.not_mem_nil] at hi
  | cons j js ih =>
    by_cases hij : i = j
    · subst j
      by_cases his : i ∈ S
      · simp only [finiteCoordinateComponent, finiteCoordinateChoice, if_pos his]
        exact finite_coordinate_average_complement_zero μ i (hmass i) _
      · simp only [finiteCoordinateComponent, finiteCoordinateChoice, if_neg his]
        exact finite_coordinate_average_idempotent μ i (hmass i) _
    · have hit : i ∈ js := (List.mem_cons.mp hi).resolve_left hij
      rw [finiteCoordinateComponent, finite_coordinate_average_choice, ih hit]
      by_cases his : i ∈ S
      · simp only [if_pos his, finite_coordinate_choice_zero]
      · simp only [if_neg his]
end
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_block_sieve {Ω : Type*} (J : Finset ℕ) (B : ℕ → Finset ℕ)
    (T : Finset Ω) (μ : Ω → ℝ) (x : Ω → ℕ → ℝ) (g r : ℕ → ℝ)
    {z X C η : ℝ} {h : ℕ} (hz : 1 ≤ z) (hX : 0 ≤ X) (hC : 0 ≤ C)
    (hη : 0 < η) (hh : 1 ≤ h) (heven : Even h)
    (hdisj : (J : Set ℕ).PairwiseDisjoint B)
    (hprime : ∀ j ∈ J, ∀ p ∈ B j, p.Prime)
    (hsize : ∀ j ∈ J, ∀ p ∈ B j, Real.log (p : ℝ) ≤ Real.log z / (2 : ℝ)^j)
    (hμ : ∀ t ∈ T, 0 ≤ μ t)
    (hx : ∀ t ∈ T, ∀ p ∈ J.biUnion B, 0 ≤ x t p ∧ x t p ≤ 1)
    (hg : ∀ j ∈ J, ∀ p ∈ B j, 0 ≤ g p ∧ g p ≤ 1 - η)
    (hsum : ∀ j ∈ J, (∑ p ∈ B j, g p) ≤ C)
    (hmoment : ∀ S ∈ (J.biUnion B).powerset,
      (∑ t ∈ T, μ t * ∏ p ∈ S, x t p) = X * (∏ p ∈ S, g p) + r (∏ p ∈ S, p)) :
    |(∑ t ∈ T, μ t * ∏ p ∈ J.biUnion B, (1 - x t p)) -
        X * (∏ p ∈ J.biUnion B, (1 - g p))| ≤
      X * (∏ p ∈ J.biUnion B, (1 - g p)) * blockSieveModelErrorConstant C η *
        Real.exp (-(h : ℝ)) + ∑ d ∈ blockSieveModuli (J.biUnion B) (z^(4 * (h : ℝ) + 2)), |r d| := by
  classical
  let P := J.biUnion B
  let cap := fun j => (j + 1) * h
  let a := blockSieveSubsetUpperCoefficient J B cap
  let b := blockSieveSubsetLowerCoefficient J B cap
  let A := ∏ p ∈ P, (1 - g p)
  let E := A * blockSieveModelErrorConstant C η * Real.exp (-(h : ℝ))
  let D := z^(4 * (h : ℝ) + 2)
  let R := ∑ d ∈ blockSieveModuli P D, |r d|
  have hP : ∀ p ∈ P, p.Prime := by
    intro p hp
    obtain ⟨j, hj, hp⟩ := mem_biUnion.mp hp
    exact hprime j hj p hp
  have haeq (w : ℕ → ℝ) : subsetPolynomial P a w = blockSieveUpper J B w cap :=
    (block_sieve_upper_expansion J B w cap hdisj).symm
  have hbeq (w : ℕ → ℝ) : subsetPolynomial P b w = blockSieveLower J B w cap :=
    (block_sieve_lower_expansion J B w cap hdisj).symm
  have hA : (∏ j ∈ J, ∏ p ∈ B j, (1 - g p)) = A := (prod_biUnion hdisj).symm
  have hmodel := block_sieve_model_bounds hη hC hh heven J B g hg hsum
  dsimp only at hmodel
  rw [hA] at hmodel
  have hma : |subsetPolynomial P a g - A| ≤ E := by rw [haeq]; exact hmodel.2.2.1
  have hmb : |subsetPolynomial P b g - A| ≤ E := by rw [hbeq]; exact hmodel.2.2.2
  have hla : ∀ S ∈ P.powerset, a S ≠ 0 → ((∏ p ∈ S, p : ℕ) : ℝ) ≤ D := by
    intro S _ hS
    simpa only [Nat.cast_prod] using
      (block_sieve_upper_coefficient_level J B S h hz hdisj hprime hsize hS).2
  have hlb : ∀ S ∈ P.powerset, b S ≠ 0 → ((∏ p ∈ S, p : ℕ) : ℝ) ≤ D := by
    intro S _ hS
    simpa only [Nat.cast_prod] using
      (block_sieve_lower_coefficient_level J B S h hz hdisj hprime hsize hS).2
  have herra := subset_polynomial_average_error_level P T a r μ x g X D hP
    (fun S _ => abs_block_sieve_subset_upper_coefficient_le_one J B cap S) hla hmoment
  have herrb := subset_polynomial_average_error_level P T b r μ x g X D hP
    (fun S _ => abs_block_sieve_subset_lower_coefficient_le_one J B cap S) hlb hmoment
  have hpoint : ∀ t ∈ T,
      subsetPolynomial P b (x t) ≤ (∏ p ∈ P, (1 - x t p)) ∧
      (∏ p ∈ P, (1 - x t p)) ≤ subsetPolynomial P a (x t) := by
    intro t ht
    rw [haeq, hbeq]
    have hs := block_sieve_sandwich J B (x t) cap
      (fun j hj p hp => hx t ht p (mem_biUnion.mpr ⟨j, hj, hp⟩))
      (fun j _ => heven.mul_left (j + 1))
    simpa only [P, prod_biUnion hdisj] using hs
  have hfinal := subset_polynomial_sandwich_transfer P T a b μ
    (fun t => ∏ p ∈ P, (1 - x t p)) x g X A E R hμ hX hpoint hma hmb herra herrb
  exact hfinal.trans_eq (by dsimp only [E, A, R, P, D]; ring)
end
section
open Finset
section ResiduePath
variable {N J ell n : ℕ} {P : Fin N → Finset ℕ}
  (C : Fin n → Fin N → Finset (Fin J)) (aux : ∀ j, PhysicalAuxLabels P (C j))
  (k : Fin n → ℤ) (L : Fin (n + 1) → PhysicalMarkLists P J ell)
  (a : Fin (n + 1) → ℤ) (σ τ : Fin n → PhysicalPermutations (Fin N) J ell)
  (hstep : ∀ j : Fin n, a j.succ = a j.castSucc +
    k j * (physicalD (C j) (physicalPermuteLabels (σ j) (L j.castSucc)) (aux j) : ℤ))
  (ζ : ∀ p : PhysicalPrime P, ZMod p.2.val)
  (hmarks : ∀ j : Fin (n + 1), ∀ p ∈ physicalMarkedPrimes (L j),
    ζ p = -(a j : ZMod p.2.val))
variable
  (hlist : ∀ j : Fin n, physicalListAdmissible (C j) (aux j)
    (physicalPermuteLabels (σ j) (L j.castSucc))
    (physicalPermuteLabels (τ j) (L j.succ)))
  (hP : ∀ g p, p ∈ P g → Nat.Prime p)
  (hdis : Pairwise (fun g h => Disjoint (P g) (P h)))
  (hk : ∀ j : Fin n, ∀ g s, ¬ ((L j.castSucc g s).val : ℤ) ∣ k j)
  (β : (g : Fin N) → ↥(P g) → ℝ) (η : Fin N → Fin (n + 1) → ℝ)
  (V ρ : Fin N → ℝ) (hV : ∀ g, V g ≠ 0) (cap : ℕ)
variable [∀ g, ∀ p : ↥(P g), NeZero p.val]
end ResiduePath
end
section
open Finset
open scoped Classical
section Joint
variable {N : ℕ} {P : Fin N → Type*} [∀ g, Fintype (P g)]
  [∀ g, DecidableEq (P g)] {R : (g : Fin N) → P g → Type*}
  [∀ g p, AddGroup (R g p)] [∀ g p, DecidableEq (R g p)]
  {a b : (g : Fin N) → P g → Bool}
end Joint
end
section
open Finset Classical
section
variable {G : Type*} [Fintype G] [DecidableEq G]
  {P : G → Type*} [∀ g, Fintype (P g)]
  (n : ∀ g, P g → ℕ) [∀ g p, NeZero (n g p)]
  {M : G → ℕ} (S : ∀ g, Finset (Fin (M g))) (B : ℕ)
  {A : SharedActiveLabels P S → Type*} [∀ c, Fintype (A c)]
  (ω : ∀ c, A c → ℝ) (Δ D : ∀ c, A c → G → ℤ)
  (μ : ∀ g, P g → ℝ) (ρ : ℝ) (V : G → ℝ)
end
end
section
open scoped BigOperators Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_coordinate_component_sum {I : Type*} [DecidableEq I]
    {X : I → Type*} [∀ i, Fintype (X i)] (μ : ∀ i, X i → ℝ)
    (is : List I) (hnodup : is.Nodup) (f : (∀ j, X j) → ℂ) :
    (∑ S ∈ is.toFinset.powerset, finiteCoordinateComponent μ S is f) = f := by
  induction is with
  | nil => simp [finiteCoordinateComponent]
  | cons i is ih =>
    obtain ⟨hi, hrest⟩ := List.nodup_cons.mp hnodup
    have hi' : i ∉ is.toFinset := by simpa only [List.mem_toFinset] using hi
    rw [List.toFinset_cons, Finset.sum_powerset_insert hi', ← Finset.sum_add_distrib]
    calc
      _ = ∑ S ∈ is.toFinset.powerset, finiteCoordinateComponent μ S is f := by
        apply Finset.sum_congr rfl
        intro S hS
        have his : i ∉ S := fun h => hi' ((Finset.mem_powerset.mp hS) h)
        have hc : finiteCoordinateComponent μ (insert i S) is f =
            finiteCoordinateComponent μ S is f := by
          apply finite_coordinate_component_congr
          intro j hj
          have hji : j ≠ i := by intro he; subst j; exact hi hj
          simp only [Finset.mem_insert, hji, false_or]
        simp only [finiteCoordinateComponent, finiteCoordinateChoice, if_neg his,
          Finset.mem_insert_self, if_true, hc]
        abel
      _ = f := ih hrest
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_coordinate_components_orthogonal {I : Type*} [Fintype I] [DecidableEq I]
    {X : I → Type*} [∀ i, Fintype (X i)] (μ : ∀ i, X i → ℝ)
    (hmass : ∀ i, ∑ y, μ i y = 1) (is : List I) (S T : Finset I)
    (hS : S ⊆ is.toFinset) (hT : T ⊆ is.toFinset) (hST : S ≠ T)
    (f g : (∀ j, X j) → ℂ) :
    (∑ x, (finiteProductWeight μ x : ℂ) *
      ((starRingEnd ℂ) (finiteCoordinateComponent μ S is f x) *
        finiteCoordinateComponent μ T is g x)) = 0 := by
  have hne : ¬ ∀ i, i ∈ S ↔ i ∈ T := fun h => hST (Finset.ext h)
  obtain ⟨i, hi⟩ := not_forall.mp hne
  by_cases his : i ∈ S
  · have hit : i ∉ T := fun ht => hi (iff_of_true his ht)
    have hil : i ∈ is := List.mem_toFinset.mp (hS his)
    have h := finite_coordinate_average_selfadjoint μ i
      (finiteCoordinateComponent μ S is f) (finiteCoordinateComponent μ T is g)
    rw [finite_coordinate_component_average μ hmass S is i hil,
      finite_coordinate_component_average μ hmass T is i hil, if_pos his, if_neg hit] at h
    simpa only [Pi.zero_apply, map_zero, zero_mul, mul_zero, Finset.sum_const_zero] using h.symm
  · have hit : i ∈ T := by
      by_contra ht
      exact hi (iff_of_false his ht)
    have hil : i ∈ is := List.mem_toFinset.mp (hT hit)
    have h := finite_coordinate_average_selfadjoint μ i
      (finiteCoordinateComponent μ S is f) (finiteCoordinateComponent μ T is g)
    rw [finite_coordinate_component_average μ hmass S is i hil,
      finite_coordinate_component_average μ hmass T is i hil, if_neg his, if_pos hit] at h
    simpa only [Pi.zero_apply, map_zero, zero_mul, mul_zero, Finset.sum_const_zero] using h
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_bad_event_indicator_product {α : Type*} [DecidableEq α]
    (S : Finset α) (bad : α → Prop) [DecidablePred bad] :
    (∏ p ∈ S, if bad p then (1 : ℝ) else 0) =
      if ∀ p ∈ S, bad p then 1 else 0 := by
  classical
  by_cases hall : ∀ p ∈ S, bad p
  · rw [if_pos hall]
    exact prod_eq_one (fun p hp => if_pos (hall p hp))
  · rw [if_neg hall]
    push Not at hall
    obtain ⟨p, hp, hbad⟩ := hall
    exact prod_eq_zero hp (if_neg hbad)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_bad_event_avoidance_product {α : Type*} [DecidableEq α]
    (S : Finset α) (bad : α → Prop) [DecidablePred bad] :
    (∏ p ∈ S, ((1 : ℝ) - (if bad p then 1 else 0))) =
      if ∀ p ∈ S, ¬bad p then 1 else 0 := by
  classical
  calc
    _ = ∏ p ∈ S, if ¬bad p then (1 : ℝ) else 0 := by
      apply prod_congr rfl
      intro p _
      by_cases hp : bad p <;> simp [hp]
    _ = _ := finite_bad_event_indicator_product S (fun p => ¬bad p)
section
variable
  {Ω α : Type*}
  [sharedInstance1 : DecidableEq α]
  (T : Finset Ω)
  (μ : Ω → ℝ)
  (S : Finset α)
  (bad : Ω → α → Prop)
  [sharedInstance6 : ∀ t p, Decidable (bad t p)]
include Ω α sharedInstance1 T μ S bad sharedInstance6
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_bad_event_weighted_intersection  :
    (∑ t ∈ T, μ t * ∏ p ∈ S, if bad t p then (1 : ℝ) else 0) =
      ∑ t ∈ T.filter (fun t => ∀ p ∈ S, bad t p), μ t := by
  classical
  simp_rw [finite_bad_event_indicator_product]
  rw [sum_filter]
  apply sum_congr rfl
  intro t _
  split_ifs <;> simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_bad_event_weighted_avoidance  :
    (∑ t ∈ T, μ t * ∏ p ∈ S, ((1 : ℝ) - (if bad t p then 1 else 0))) =
      ∑ t ∈ T.filter (fun t => ∀ p ∈ S, ¬bad t p), μ t := by
  classical
  simp_rw [finite_bad_event_avoidance_product]
  rw [sum_filter]
  apply sum_congr rfl
  intro t _
  split_ifs <;> simp
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_block_sieve_events {Ω : Type*} (J : Finset ℕ) (B : ℕ → Finset ℕ)
    (T : Finset Ω) (μ : Ω → ℝ) (bad : Ω → ℕ → Prop) [∀ t p, Decidable (bad t p)]
    (g r : ℕ → ℝ) {z X C η : ℝ} {h : ℕ}
    (hz : 1 ≤ z) (hX : 0 ≤ X) (hC : 0 ≤ C) (hη : 0 < η)
    (hh : 1 ≤ h) (heven : Even h)
    (hdisj : (J : Set ℕ).PairwiseDisjoint B)
    (hprime : ∀ j ∈ J, ∀ p ∈ B j, p.Prime)
    (hsize : ∀ j ∈ J, ∀ p ∈ B j, Real.log (p : ℝ) ≤ Real.log z / (2 : ℝ)^j)
    (hμ : ∀ t ∈ T, 0 ≤ μ t)
    (hg : ∀ j ∈ J, ∀ p ∈ B j, 0 ≤ g p ∧ g p ≤ 1 - η)
    (hsum : ∀ j ∈ J, (∑ p ∈ B j, g p) ≤ C)
    (hmoment : ∀ S ∈ (J.biUnion B).powerset,
      (∑ t ∈ T.filter (fun t => ∀ p ∈ S, bad t p), μ t) =
        X * (∏ p ∈ S, g p) + r (∏ p ∈ S, p)) :
    |(∑ t ∈ T.filter (fun t => ∀ p ∈ J.biUnion B, ¬bad t p), μ t) -
        X * (∏ p ∈ J.biUnion B, (1 - g p))| ≤
      X * (∏ p ∈ J.biUnion B, (1 - g p)) * blockSieveModelErrorConstant C η *
        Real.exp (-(h : ℝ)) +
          ∑ d ∈ blockSieveModuli (J.biUnion B) (z^(4 * (h : ℝ) + 2)), |r d| := by
  classical
  have h := finite_block_sieve J B T μ (fun t p => if bad t p then 1 else 0) g r
    hz hX hC hη hh heven hdisj hprime hsize hμ
    (fun t _ p _ => by by_cases hp : bad t p <;> simp [hp]) hg hsum (by
      intro S hS
      rw [finite_bad_event_weighted_intersection]
      exact hmoment S hS)
  rw [finite_bad_event_weighted_avoidance] at h
  exact h
end
section
open Finset
open scoped Classical
section Joint
variable {N : ℕ} {P : Fin N → Type*} [∀ g, Fintype (P g)]
  [∀ g, DecidableEq (P g)] {R : (g : Fin N) → P g → Type*}
  [∀ g p, AddGroup (R g p)]
  [∀ g p, DecidableEq (R g p)]
  (a : ℕ → (g : Fin N) → P g → Bool)
  (steps : (i : ℕ) → (g : Fin N) → GlobalBirthRawStep (R := R g) (a i g) (a (i + 1) g))
  (cap : ℕ → ℕ)
end Joint
end
section
open Finset Classical
section
variable {E G : Type*} [Fintype G] [DecidableEq G]
  {P : G → Type*} [∀ g, Fintype (P g)]
  (n : ∀ g, P g → ℕ) [∀ g p, NeZero (n g p)]
  {M : G → ℕ} (S : E → ∀ g, Finset (Fin (M g))) (B : ℕ)
  {A : ∀ e, SharedActiveLabels P (S e) → Type*} [∀ e c, Fintype (A e c)]
  (ω : ∀ e c, A e c → ℝ) (Δ D : ∀ e c, A e c → G → ℤ)
  (μ : ∀ g, P g → ℝ) (ρ : ℝ) (V : G → ℝ)
end
end
section
open scoped BigOperators InnerProductSpace Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_orthogonal_norm_sum_sq {J E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (s : Finset J) (v : J → E)
    (hoff : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → inner ℂ (v i) (v j) = 0) :
    ‖∑ i ∈ s, v i‖ ^ 2 = ∑ i ∈ s, ‖v i‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
  change (inner ℂ (∑ i ∈ s, v i) (∑ i ∈ s, v i)).re = _
  simp only [sum_inner, inner_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.sum_eq_single j]
  · exact (norm_sq_eq_re_inner (𝕜 := ℂ) (v j)).symm
  · intro i hi hij
    rw [hoff i hi j hj hij]
    rfl
  · exact fun h => (h hj).elim
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_measure_vector_sum {J X : Type*} (s : Finset J)
    (μ : X → ℝ) (v : J → X → ℂ) :
    finiteMeasureVector μ (∑ i ∈ s, v i) = ∑ i ∈ s, finiteMeasureVector μ (v i) := by
  apply PiLp.ext
  intro x
  simp only [finite_measure_vector_apply, Finset.sum_apply, WithLp.ofLp_sum, Finset.mul_sum]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_weighted_orthogonal_energy {J X : Type*} [Fintype X]
    (s : Finset J) (μ : X → ℝ) (hμ : ∀ x, 0 ≤ μ x) (v : J → X → ℂ)
    (hoff : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      (∑ x, (μ x : ℂ) * ((starRingEnd ℂ) (v i x) * v j x)) = 0) :
    finiteWeightedEnergy μ (∑ i ∈ s, v i) = ∑ i ∈ s, finiteWeightedEnergy μ (v i) := by
  unfold finiteWeightedEnergy
  rw [← finite_measure_vector_norm_sq μ hμ, finite_measure_vector_sum]
  rw [finite_orthogonal_norm_sum_sq s (fun i => finiteMeasureVector μ (v i))]
  · simp only [finite_measure_vector_norm_sq μ hμ]
  · intro i hi j hj hij
    rw [finite_measure_vector_inner μ hμ]
    simpa only [mul_assoc] using hoff i hi j hj hij
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_coordinate_component_energy_sum {I : Type*} [Fintype I] [DecidableEq I]
    {X : I → Type*} [∀ i, Fintype (X i)] (μ : ∀ i, X i → ℝ)
    (hμ : ∀ i x, 0 ≤ μ i x) (hmass : ∀ i, ∑ y, μ i y = 1)
    (is : List I) (hnodup : is.Nodup) (f : (∀ j, X j) → ℂ) :
    (∑ S ∈ is.toFinset.powerset,
      finiteWeightedEnergy (finiteProductWeight μ) (finiteCoordinateComponent μ S is f)) =
      finiteWeightedEnergy (finiteProductWeight μ) f := by
  have h := finite_weighted_orthogonal_energy is.toFinset.powerset
    (finiteProductWeight μ) (fun x => Finset.prod_nonneg (fun i _ => hμ i (x i)))
    (fun S => finiteCoordinateComponent μ S is f)
    (fun S hS T hT hST => finite_coordinate_components_orthogonal μ hmass is S T
      (Finset.mem_powerset.mp hS) (Finset.mem_powerset.mp hT) hST f f)
  rw [finite_coordinate_component_sum μ is hnodup] at h
  exact h.symm
end
section
open scoped BigOperators Classical
section
variable
  {I : Type*}
  [sharedInstance1 : DecidableEq I]
  {X : I → Type*}
  [sharedInstance3 : ∀ i, Fintype (X i)]
  (μ : ∀ i, X i → ℝ)
include I sharedInstance1 X sharedInstance3 μ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_coordinate_choice_add
    (i : I) (S : Finset I) (f g : (∀ j, X j) → ℂ) :
    finiteCoordinateChoice μ i S (f + g) =
      finiteCoordinateChoice μ i S f + finiteCoordinateChoice μ i S g := by
  by_cases hi : i ∈ S
  · simp only [finiteCoordinateChoice, if_pos hi, finite_coordinate_average_add]
    abel
  · simp only [finiteCoordinateChoice, if_neg hi, finite_coordinate_average_add]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_coordinate_choice_commute
    (i j : I) (S T : Finset I) (f : (∀ k, X k) → ℂ) :
    finiteCoordinateChoice μ i S (finiteCoordinateChoice μ j T f) =
      finiteCoordinateChoice μ j T (finiteCoordinateChoice μ i S f) := by
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ T
  · simp only [finiteCoordinateChoice, if_pos hi, if_pos hj, finite_coordinate_average_sub]
    rw [finite_coordinate_average_commute μ i j]
    abel
  · simp only [finiteCoordinateChoice, if_pos hi, if_neg hj, finite_coordinate_average_sub]
    rw [finite_coordinate_average_commute μ i j]
  · simp only [finiteCoordinateChoice, if_neg hi, if_pos hj, finite_coordinate_average_sub]
    rw [finite_coordinate_average_commute μ i j]
  · simp only [finiteCoordinateChoice, if_neg hi, if_neg hj]
    exact finite_coordinate_average_commute μ i j f
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_coordinate_component_add
    (S : Finset I) (is : List I) (f g : (∀ j, X j) → ℂ) :
    finiteCoordinateComponent μ S is (f + g) =
      finiteCoordinateComponent μ S is f + finiteCoordinateComponent μ S is g := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [finiteCoordinateComponent, ih, finite_coordinate_choice_add]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_coordinate_component_zero
    (S : Finset I) (is : List I) : finiteCoordinateComponent μ S is 0 = 0 := by
  induction is with
  | nil => rfl
  | cons i is ih => simp only [finiteCoordinateComponent, ih, finite_coordinate_choice_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_coordinate_component_perm
    (S : Finset I) {is js : List I} (h : is.Perm js) (f : (∀ j, X j) → ℂ) :
    finiteCoordinateComponent μ S is f = finiteCoordinateComponent μ S js f := by
  induction h with
  | nil => rfl
  | cons i h ih => simp only [finiteCoordinateComponent, ih]
  | swap i j is => exact finite_coordinate_choice_commute μ j i S S _
  | trans h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_coordinate_component_finset_sum {I J : Type*} [DecidableEq I]
    {X : I → Type*} [∀ i, Fintype (X i)] (μ : ∀ i, X i → ℝ)
    (S : Finset I) (is : List I) (s : Finset J) (f : J → (∀ j, X j) → ℂ) :
    finiteCoordinateComponent μ S is (∑ j ∈ s, f j) =
      ∑ j ∈ s, finiteCoordinateComponent μ S is (f j) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, finite_coordinate_component_zero]
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, finite_coordinate_component_add, ih, Finset.sum_insert hj]
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_prime_sieve_events {Ω : Type*} (P : Finset ℕ)
    (T : Finset Ω) (μ : Ω → ℝ) (bad : Ω → ℕ → Prop) [∀ t p, Decidable (bad t p)]
    (g r : ℕ → ℝ) {z X C η : ℝ} {h : ℕ}
    (hz : 1 < z) (hX : 0 ≤ X) (hC : 0 ≤ C) (hη : 0 < η)
    (hh : 1 ≤ h) (heven : Even h) (hP : ∀ p ∈ P, p.Prime)
    (hPz : ∀ p ∈ P, (p : ℝ) ≤ z) (hμ : ∀ t ∈ T, 0 ≤ μ t)
    (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p ≤ 1 - η)
    (hshell : ∀ w : ℝ, 1 < w →
      (∑ p ∈ P.filter (fun p : ℕ => w < (p : ℝ) ∧ (p : ℝ) ≤ w^2), g p) ≤ C)
    (hmoment : ∀ S ∈ P.powerset,
      (∑ t ∈ T.filter (fun t => ∀ p ∈ S, bad t p), μ t) =
        X * (∏ p ∈ S, g p) + r (∏ p ∈ S, p)) :
    |(∑ t ∈ T.filter (fun t => ∀ p ∈ P, ¬bad t p), μ t) -
        X * (∏ p ∈ P, (1 - g p))| ≤
      X * (∏ p ∈ P, (1 - g p)) * blockSieveModelErrorConstant C η *
        Real.exp (-(h : ℝ)) + ∑ d ∈ blockSieveModuli P (z^(4 * (h : ℝ) + 2)), |r d| := by
  obtain ⟨J, B, hunion, hdisj, hsub, hband⟩ := exists_dyadic_sieve_blocks_log P hP hPz
  have hlocal : ∀ j ∈ J, (∑ p ∈ B j, g p) ≤ C := by
    intro j hj
    exact dyadic_sieve_block_mass P (B j) g hz j hP (fun p hp => (hg p hp).1) (hsub j)
      (fun p hp => (hband j hj p hp).1) (fun p hp => (hband j hj p hp).2) hshell
  have hm : ∀ S ∈ (J.biUnion B).powerset,
      (∑ t ∈ T.filter (fun t => ∀ p ∈ S, bad t p), μ t) =
        X * (∏ p ∈ S, g p) + r (∏ p ∈ S, p) := by
    simpa only [hunion] using hmoment
  have hsieve := finite_block_sieve_events J B T μ bad g r hz.le hX hC hη hh heven hdisj
    (fun j _ p hp => hP p (hsub j hp))
    (fun j hj p hp => (hband j hj p hp).2) hμ
    (fun j _ p hp => hg p (hsub j hp)) hlocal hm
  simpa only [hunion] using hsieve
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem block_sieve_correction_expansion {G α : Type*} [DecidableEq α]
    (J : Finset G) (B : G → Finset α) (w : α → ℝ) (h : G → ℕ)
    (hdisj : (J : Set G).PairwiseDisjoint B) :
    blockSieveCorrection J B w h =
      ∑ S ∈ (J.biUnion B).powerset,
        (∑ j ∈ J, blockSieveSubsetCorrectionAt J B h j S) * ∏ p ∈ S, w p := by
  have hid := block_sieve_subset_weighted_expansion J B h (fun S => ∏ p ∈ S, w p)
  rw [← block_sieve_upper_expansion J B w h hdisj,
    ← block_sieve_lower_expansion J B w h hdisj] at hid
  have hc : blockSieveCorrection J B w h =
      ∑ j ∈ J, ∑ S ∈ (J.biUnion B).powerset,
        blockSieveSubsetCorrectionAt J B h j S * ∏ p ∈ S, w p := by
    dsimp only [blockSieveLower] at hid
    linarith
  rw [hc]
  simp_rw [sum_mul]
  exact sum_comm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem block_sieve_correction_sum_coefficient_level (J : Finset ℕ) (B : ℕ → Finset ℕ)
    (S : Finset ℕ) (h : ℕ) {z : ℝ} (hz : 1 ≤ z)
    (hdisj : (J : Set ℕ).PairwiseDisjoint B)
    (hprime : ∀ j ∈ J, ∀ p ∈ B j, p.Prime)
    (hsize : ∀ j ∈ J, ∀ p ∈ B j, Real.log (p : ℝ) ≤ Real.log z / (2 : ℝ)^j)
    (hc : (∑ j ∈ J, blockSieveSubsetCorrectionAt J B (fun k => (k + 1) * h) j S) ≠ 0) :
    Squarefree (∏ p ∈ S, p) ∧ (∏ p ∈ S, (p : ℝ)) ≤ z^(4 * (h : ℝ) + 2) := by
  classical
  have hex : ∃ j ∈ J, blockSieveSubsetCorrectionAt J B (fun k => (k + 1) * h) j S ≠ 0 := by
    by_contra hn
    push Not at hn
    exact hc (sum_eq_zero hn)
  obtain ⟨j, _, hj⟩ := hex
  exact block_sieve_correction_coefficient_level J B S h j hz hdisj hprime hsize hj
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_block_sieve_overcount {Ω : Type*} (J : Finset ℕ) (B : ℕ → Finset ℕ)
    (T : Finset Ω) (μ : Ω → ℝ) (x : Ω → ℕ → ℝ) (g r : ℕ → ℝ)
    {z X C η : ℝ} {h : ℕ} (hz : 1 ≤ z) (hX : 0 ≤ X) (hC : 0 ≤ C)
    (hη : 0 < η) (hh : 1 ≤ h) (heven : Even h)
    (hdisj : (J : Set ℕ).PairwiseDisjoint B)
    (hprime : ∀ j ∈ J, ∀ p ∈ B j, p.Prime)
    (hsize : ∀ j ∈ J, ∀ p ∈ B j, Real.log (p : ℝ) ≤ Real.log z / (2 : ℝ)^j)
    (hμ : ∀ t ∈ T, 0 ≤ μ t)
    (hx : ∀ t ∈ T, ∀ p ∈ J.biUnion B, 0 ≤ x t p ∧ x t p ≤ 1)
    (hg : ∀ j ∈ J, ∀ p ∈ B j, 0 ≤ g p ∧ g p ≤ 1 - η)
    (hsum : ∀ j ∈ J, (∑ p ∈ B j, g p) ≤ C)
    (hmoment : ∀ S ∈ (J.biUnion B).powerset,
      (∑ t ∈ T, μ t * ∏ p ∈ S, x t p) = X * (∏ p ∈ S, g p) + r (∏ p ∈ S, p)) :
    0 ≤ (∑ t ∈ T, μ t * blockSieveUpper J B (x t) (fun j => (j + 1) * h)) -
        (∑ t ∈ T, μ t * ∏ p ∈ J.biUnion B, (1 - x t p)) ∧
      (∑ t ∈ T, μ t * blockSieveUpper J B (x t) (fun j => (j + 1) * h)) -
        (∑ t ∈ T, μ t * ∏ p ∈ J.biUnion B, (1 - x t p)) ≤
        X * (∏ p ∈ J.biUnion B, (1 - g p)) * blockSieveModelErrorConstant C η *
          Real.exp (-(h : ℝ)) +
            ∑ d ∈ blockSieveModuli (J.biUnion B) (z^(4 * (h : ℝ) + 2)), |r d| := by
  classical
  let P := J.biUnion B
  let cap := fun j => (j + 1) * h
  let a := fun S => ∑ j ∈ J, blockSieveSubsetCorrectionAt J B cap j S
  let A := ∏ p ∈ P, (1 - g p)
  let D := z^(4 * (h : ℝ) + 2)
  let R := ∑ d ∈ blockSieveModuli P D, |r d|
  have hP : ∀ p ∈ P, p.Prime := by
    intro p hp
    obtain ⟨j, hj, hp⟩ := mem_biUnion.mp hp
    exact hprime j hj p hp
  have haeq (w : ℕ → ℝ) : subsetPolynomial P a w = blockSieveCorrection J B w cap :=
    (block_sieve_correction_expansion J B w cap hdisj).symm
  have hlevel : ∀ S ∈ P.powerset, a S ≠ 0 → ((∏ p ∈ S, p : ℕ) : ℝ) ≤ D := by
    intro S _ hS
    simpa only [Nat.cast_prod] using
      (block_sieve_correction_sum_coefficient_level J B S h hz hdisj hprime hsize hS).2
  have herr := subset_polynomial_average_error_level P T a r μ x g X D hP
    (fun S _ => abs_block_sieve_subset_correction_sum_le_one J B cap S) hlevel hmoment
  simp_rw [haeq] at herr
  have hmodel := (block_sieve_model_bounds hη hC hh heven J B g hg hsum).2.1
  have hA : (∏ j ∈ J, ∏ p ∈ B j, (1 - g p)) = A := (prod_biUnion hdisj).symm
  rw [hA] at hmodel
  have havg : (∑ t ∈ T, μ t * blockSieveCorrection J B (x t) cap) ≤
      X * A * blockSieveModelErrorConstant C η * Real.exp (-(h : ℝ)) + R := by
    have hm := mul_le_mul_of_nonneg_left hmodel hX
    have he := (abs_le.mp herr).2
    change _ ≤ R at he
    dsimp only [cap] at hm ⊢
    nlinarith
  have hpoint : ∀ t ∈ T,
      0 ≤ blockSieveUpper J B (x t) cap - (∏ p ∈ P, (1 - x t p)) ∧
        blockSieveUpper J B (x t) cap - (∏ p ∈ P, (1 - x t p)) ≤
          blockSieveCorrection J B (x t) cap := by
    intro t ht
    have hd := block_sieve_difference_bound J B (x t) cap
      (fun j hj p hp => hx t ht p (mem_biUnion.mpr ⟨j, hj, hp⟩))
      (fun j _ => heven.mul_left (j + 1))
    simpa only [P, prod_biUnion hdisj] using hd
  have hnonneg : 0 ≤ ∑ t ∈ T, μ t *
      (blockSieveUpper J B (x t) cap - (∏ p ∈ P, (1 - x t p))) :=
    sum_nonneg (fun t ht => mul_nonneg (hμ t ht) (hpoint t ht).1)
  have hupper : (∑ t ∈ T, μ t *
      (blockSieveUpper J B (x t) cap - (∏ p ∈ P, (1 - x t p)))) ≤
        ∑ t ∈ T, μ t * blockSieveCorrection J B (x t) cap :=
    sum_le_sum (fun t ht => mul_le_mul_of_nonneg_left (hpoint t ht).2 (hμ t ht))
  simpa only [mul_sub, sum_sub_distrib] using And.intro hnonneg (hupper.trans havg)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_block_sieve_event_overcount {Ω : Type*} (J : Finset ℕ) (B : ℕ → Finset ℕ)
    (T : Finset Ω) (μ : Ω → ℝ) (bad : Ω → ℕ → Prop) [∀ t p, Decidable (bad t p)]
    (g r : ℕ → ℝ) {z X C η : ℝ} {h : ℕ}
    (hz : 1 ≤ z) (hX : 0 ≤ X) (hC : 0 ≤ C) (hη : 0 < η)
    (hh : 1 ≤ h) (heven : Even h)
    (hdisj : (J : Set ℕ).PairwiseDisjoint B)
    (hprime : ∀ j ∈ J, ∀ p ∈ B j, p.Prime)
    (hsize : ∀ j ∈ J, ∀ p ∈ B j, Real.log (p : ℝ) ≤ Real.log z / (2 : ℝ)^j)
    (hμ : ∀ t ∈ T, 0 ≤ μ t)
    (hg : ∀ j ∈ J, ∀ p ∈ B j, 0 ≤ g p ∧ g p ≤ 1 - η)
    (hsum : ∀ j ∈ J, (∑ p ∈ B j, g p) ≤ C)
    (hmoment : ∀ S ∈ (J.biUnion B).powerset,
      (∑ t ∈ T.filter (fun t => ∀ p ∈ S, bad t p), μ t) =
        X * (∏ p ∈ S, g p) + r (∏ p ∈ S, p)) :
    let M := (∑ t ∈ T, μ t * blockSieveUpper J B
      (fun p => if bad t p then 1 else 0) (fun j => (j + 1) * h)) -
        (∑ t ∈ T.filter (fun t => ∀ p ∈ J.biUnion B, ¬bad t p), μ t)
    0 ≤ M ∧ M ≤
      X * (∏ p ∈ J.biUnion B, (1 - g p)) * blockSieveModelErrorConstant C η *
        Real.exp (-(h : ℝ)) +
          ∑ d ∈ blockSieveModuli (J.biUnion B) (z^(4 * (h : ℝ) + 2)), |r d| := by
  classical
  have hresult := finite_block_sieve_overcount J B T μ
    (fun t p => if bad t p then 1 else 0) g r hz hX hC hη hh heven hdisj hprime hsize hμ
    (fun t _ p _ => by by_cases hp : bad t p <;> simp [hp]) hg hsum (by
      intro S hS
      rw [finite_bad_event_weighted_intersection]
      exact hmoment S hS)
  simpa only [finite_bad_event_weighted_avoidance] using hresult
end
section
open Finset
open scoped Classical
section Joint
variable {N : ℕ} {P : Fin N → Type*} [∀ g, Fintype (P g)]
  [∀ g, DecidableEq (P g)] {R : (g : Fin N) → P g → Type*}
  [∀ g p, AddGroup (R g p)] [∀ g p, DecidableEq (R g p)]
  (a : ℕ → (g : Fin N) → P g → Bool)
  (steps : (i : ℕ) → (g : Fin N) → GlobalBirthRawStep (R := R g) (a i g) (a (i + 1) g))
  (cap : ℕ → ℕ)
end Joint
end
section
open scoped BigOperators Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def finiteCoordinatePatternMatches {I : Type*} [DecidableEq I]
    (A : Finset I) (js : List I) (S : Finset I) : Prop :=
  ∀ i ∈ js, (i ∈ A ↔ i ∈ S)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_coordinate_choice_component {I : Type*} [DecidableEq I]
    {X : I → Type*} [∀ i, Fintype (X i)] (μ : ∀ i, X i → ℝ)
    (hmass : ∀ i, ∑ y, μ i y = 1) (A S : Finset I) (is : List I) (i : I)
    (hi : i ∈ is) (f : (∀ j, X j) → ℂ) :
    finiteCoordinateChoice μ i A (finiteCoordinateComponent μ S is f) =
      if (i ∈ A ↔ i ∈ S) then finiteCoordinateComponent μ S is f else 0 := by
  unfold finiteCoordinateChoice
  rw [finite_coordinate_component_average μ hmass S is i hi]
  by_cases hA : i ∈ A <;> by_cases hS : i ∈ S <;> simp only [hA, hS, if_true,
    if_false, iff_self, true_iff, false_iff, not_true_eq_false, sub_zero, sub_self]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_coordinate_component_retains {I : Type*} [DecidableEq I]
    {X : I → Type*} [∀ i, Fintype (X i)] (μ : ∀ i, X i → ℝ)
    (hmass : ∀ i, ∑ y, μ i y = 1) (A S : Finset I) (is js : List I)
    (hsub : ∀ i ∈ js, i ∈ is) (f : (∀ j, X j) → ℂ) :
    finiteCoordinateComponent μ A js (finiteCoordinateComponent μ S is f) =
      if (∀ i ∈ js, (i ∈ A ↔ i ∈ S)) then finiteCoordinateComponent μ S is f else 0 := by
  induction js with
  | nil => simp only [finiteCoordinateComponent, List.not_mem_nil, false_implies, implies_true, if_true]
  | cons j js ih =>
    rw [finiteCoordinateComponent, ih (fun i hi => hsub i (List.mem_cons_of_mem _ hi))]
    simp only [List.forall_mem_cons]
    by_cases ht : ∀ i ∈ js, (i ∈ A ↔ i ∈ S)
    · rw [if_pos ht, finite_coordinate_choice_component μ hmass A S is j (hsub j (List.mem_cons_self))]
      by_cases hh : (j ∈ A ↔ j ∈ S)
      · rw [if_pos hh, if_pos ⟨hh, ht⟩]
      · rw [if_neg hh, if_neg (fun h => hh h.1)]
    · rw [if_neg ht, finite_coordinate_choice_zero]
      simp only [ht, and_false, if_false]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_coordinate_retained_decomposition {I : Type*} [DecidableEq I]
    {X : I → Type*} [∀ i, Fintype (X i)] (μ : ∀ i, X i → ℝ)
    (hmass : ∀ i, ∑ y, μ i y = 1) (A : Finset I) (is js : List I)
    (hnodup : is.Nodup) (hsub : ∀ i ∈ js, i ∈ is) (f : (∀ j, X j) → ℂ) :
    finiteCoordinateComponent μ A js f =
      ∑ S ∈ is.toFinset.powerset.filter (finiteCoordinatePatternMatches A js),
        finiteCoordinateComponent μ S is f := by
  calc
    _ = finiteCoordinateComponent μ A js
        (∑ S ∈ is.toFinset.powerset, finiteCoordinateComponent μ S is f) := by
      rw [finite_coordinate_component_sum μ is hnodup]
    _ = ∑ S ∈ is.toFinset.powerset,
        if (∀ i ∈ js, (i ∈ A ↔ i ∈ S)) then finiteCoordinateComponent μ S is f else 0 := by
      rw [finite_coordinate_component_finset_sum]
      apply Finset.sum_congr rfl
      intro S _
      exact finite_coordinate_component_retains μ hmass A S is js hsub f
    _ = _ := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro S _
      by_cases h : finiteCoordinatePatternMatches A js S
      · rw [if_pos h, if_pos (show ∀ i ∈ js, (i ∈ A ↔ i ∈ S) from h)]
      · rw [if_neg h, if_neg (show ¬ (∀ i ∈ js, (i ∈ A ↔ i ∈ S)) from h)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_coordinate_retained_energy {I : Type*} [Fintype I] [DecidableEq I]
    {X : I → Type*} [∀ i, Fintype (X i)] (μ : ∀ i, X i → ℝ)
    (hμ : ∀ i x, 0 ≤ μ i x) (hmass : ∀ i, ∑ y, μ i y = 1)
    (A : Finset I) (is js : List I) (hnodup : is.Nodup)
    (hsub : ∀ i ∈ js, i ∈ is) (f : (∀ j, X j) → ℂ) :
    finiteWeightedEnergy (finiteProductWeight μ) (finiteCoordinateComponent μ A js f) =
      ∑ S ∈ is.toFinset.powerset.filter (finiteCoordinatePatternMatches A js),
        finiteWeightedEnergy (finiteProductWeight μ) (finiteCoordinateComponent μ S is f) := by
  rw [finite_coordinate_retained_decomposition μ hmass A is js hnodup hsub]
  refine finite_weighted_orthogonal_energy _ (finiteProductWeight μ)
    (fun x => Finset.prod_nonneg (fun i _ => hμ i (x i))) _ ?_
  intro S hS T hT hST
  exact finite_coordinate_components_orthogonal μ hmass is S T
    (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1)
    (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1) hST f f
end
section
open scoped BigOperators Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def finiteSlotRelabel {I X : Type*} (σ : Equiv.Perm I) : (I → X) ≃ (I → X) where
  toFun x i := x (σ i)
  invFun x i := x (σ.symm i)
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def finiteSlotPermute {I X : Type*} (σ : Equiv.Perm I) (f : (I → X) → ℂ) : (I → X) → ℂ :=
  fun x => f (finiteSlotRelabel σ x)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_slot_relabel_update {I X : Type*} [DecidableEq I]
    (σ : Equiv.Perm I) (x : I → X) (i : I) (y : X) :
    finiteSlotRelabel σ (Function.update x i y) =
      Function.update (finiteSlotRelabel σ x) (σ.symm i) y :=
  Function.update_comp_equiv x σ i y
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_slot_weight_invariant {I X : Type*} [Fintype I]
    (μ : X → ℝ) (σ : Equiv.Perm I) (x : I → X) :
    finiteProductWeight (fun _ : I => μ) (finiteSlotRelabel σ x) =
      finiteProductWeight (fun _ : I => μ) x :=
  Equiv.prod_comp σ (fun i => μ (x i))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_slot_energy_invariant {I X : Type*} [Fintype I] [DecidableEq I] [Fintype X]
    (μ : X → ℝ) (σ : Equiv.Perm I) (f : (I → X) → ℂ) :
    finiteWeightedEnergy (finiteProductWeight (fun _ : I => μ)) (finiteSlotPermute σ f) =
      finiteWeightedEnergy (finiteProductWeight (fun _ : I => μ)) f := by
  unfold finiteWeightedEnergy finiteSlotPermute
  have h := (finiteSlotRelabel (X := X) σ).sum_comp
    (fun x => finiteProductWeight (fun _ : I => μ) x * ‖f x‖ ^ 2)
  simpa only [finite_slot_weight_invariant] using h
section
variable
  {I X : Type*}
  [sharedInstance1 : DecidableEq I]
  [sharedInstance2 : Fintype X]
  (μ : X → ℝ)
  (σ : Equiv.Perm I)
include I X sharedInstance1 sharedInstance2 μ σ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_slot_average_covariant  (i : I) (f : (I → X) → ℂ) :
    finiteCoordinateAverage (fun _ : I => μ) (σ i) (finiteSlotPermute σ f) =
      finiteSlotPermute σ (finiteCoordinateAverage (fun _ : I => μ) i f) := by
  funext x
  simp only [finite_coordinate_average_update, finiteSlotPermute,
    finite_slot_relabel_update, Equiv.symm_apply_apply]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_slot_choice_covariant  (i : I) (S : Finset I) (f : (I → X) → ℂ) :
    finiteCoordinateChoice (fun _ : I => μ) (σ i) (S.map σ.toEmbedding) (finiteSlotPermute σ f) =
      finiteSlotPermute σ (finiteCoordinateChoice (fun _ : I => μ) i S f) := by
  have hm : σ i ∈ S.map σ.toEmbedding ↔ i ∈ S := by simp
  by_cases hi : i ∈ S
  · simp only [finiteCoordinateChoice, hm, if_pos hi, finite_slot_average_covariant]
    rfl
  · simp only [finiteCoordinateChoice, hm, if_neg hi, finite_slot_average_covariant]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_slot_component_covariant  (S : Finset I) (is : List I) (f : (I → X) → ℂ) :
    finiteCoordinateComponent (fun _ : I => μ) (S.map σ.toEmbedding) (is.map σ)
        (finiteSlotPermute σ f) =
      finiteSlotPermute σ (finiteCoordinateComponent (fun _ : I => μ) S is f) := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [List.map_cons, finiteCoordinateComponent, ih]
    exact finite_slot_choice_covariant μ σ i S _
end
end
section
open Finset
open scoped Classical
section ResiduePath
variable {N J ell n : ℕ} {P : Fin N → Finset ℕ}
  (C : Fin n → Fin N → Finset (Fin J)) (aux : ∀ j, PhysicalAuxLabels P (C j))
  (k : Fin n → ℤ) (L : Fin (n + 1) → PhysicalMarkLists P J ell)
  (a : Fin (n + 1) → ℤ) (σ τ : Fin n → PhysicalPermutations (Fin N) J ell)
  (hstep : ∀ j : Fin n, a j.succ = a j.castSucc +
    k j * (physicalD (C j) (physicalPermuteLabels (σ j) (L j.castSucc)) (aux j) : ℤ))
  (ζ : ∀ p : PhysicalPrime P, ZMod p.2.val)
  (hmarks : ∀ j : Fin (n + 1), ∀ p ∈ physicalMarkedPrimes (L j),
    ζ p = -(a j : ZMod p.2.val))
variable
  (hlist : ∀ j : Fin n, physicalListAdmissible (C j) (aux j)
    (physicalPermuteLabels (σ j) (L j.castSucc))
    (physicalPermuteLabels (τ j) (L j.succ)))
  (hP : ∀ g p, p ∈ P g → Nat.Prime p)
  (hdis : Pairwise (fun g h => Disjoint (P g) (P h)))
  (hk : ∀ j : Fin n, ∀ g s, ¬ ((L j.castSucc g s).val : ℤ) ∣ k j)
  (β : (g : Fin N) → ↥(P g) → ℝ) (η : Fin N → Fin (n + 1) → ℝ)
  (V ρ : Fin N → ℝ) (hV : ∀ g, V g ≠ 0) (cap : ℕ)
end ResiduePath
end
section
open scoped BigOperators Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_full_list_map_perm {I : Type*} [DecidableEq I]
    (is : List I) (hnodup : is.Nodup) (hall : ∀ i, i ∈ is) (σ : Equiv.Perm I) :
    (is.map σ).Perm is := by
  apply (List.perm_ext_iff_of_nodup (hnodup.map σ.injective) hnodup).mpr
  intro i
  constructor
  · intro _; exact hall i
  · intro _
    exact List.mem_map.mpr ⟨σ.symm i, hall _, σ.apply_symm_apply i⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_perm_map_finset_of_card_eq {I : Type*} [Fintype I] [DecidableEq I]
    (S T : Finset I) (hcard : S.card = T.card) :
    ∃ σ : Equiv.Perm I, S.map σ.toEmbedding = T := by
  let e : S ≃ T := Finset.equivOfCardEq hcard
  let σ := e.extendSubtype
  refine ⟨σ, Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
    exact e.extendSubtype_mem x hx
  · simpa only [Finset.card_map] using hcard.ge
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_symmetric_component_energy_map {I X : Type*}
    [Fintype I] [DecidableEq I] [Fintype X]
    (μ : X → ℝ) (is : List I) (hnodup : is.Nodup) (hall : ∀ i, i ∈ is)
    (S : Finset I) (σ : Equiv.Perm I) (f : (I → X) → ℂ)
    (hsym : finiteSlotPermute σ f = f) :
    finiteWeightedEnergy (finiteProductWeight (fun _ : I => μ))
        (finiteCoordinateComponent (fun _ : I => μ) (S.map σ.toEmbedding) is f) =
      finiteWeightedEnergy (finiteProductWeight (fun _ : I => μ))
        (finiteCoordinateComponent (fun _ : I => μ) S is f) := by
  have hc := finite_slot_component_covariant μ σ S is f
  rw [hsym, finite_coordinate_component_perm (fun _ : I => μ) _
    (finite_full_list_map_perm is hnodup hall σ)] at hc
  rw [hc, finite_slot_energy_invariant]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_symmetric_component_energy_card {I X : Type*}
    [Fintype I] [DecidableEq I] [Fintype X]
    (μ : X → ℝ) (is : List I) (hnodup : is.Nodup) (hall : ∀ i, i ∈ is)
    (S T : Finset I) (hcard : S.card = T.card) (f : (I → X) → ℂ)
    (hsym : ∀ σ : Equiv.Perm I, finiteSlotPermute σ f = f) :
    finiteWeightedEnergy (finiteProductWeight (fun _ : I => μ))
        (finiteCoordinateComponent (fun _ : I => μ) S is f) =
      finiteWeightedEnergy (finiteProductWeight (fun _ : I => μ))
        (finiteCoordinateComponent (fun _ : I => μ) T is f) := by
  obtain ⟨σ, hσ⟩ := exists_perm_map_finset_of_card_eq S T hcard
  have h := finite_symmetric_component_energy_map μ is hnodup hall S σ f (hsym σ)
  rw [hσ] at h
  exact h.symm
end
section
open scoped BigOperators Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def retainsProbes {I : Type*} [DecidableEq I] (A B S : Finset I) : Prop :=
  A ⊆ S ∧ Disjoint S B
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def retainedSubsets {I : Type*} [DecidableEq I]
    (Ω A B : Finset I) (j : ℕ) : Finset (Finset I) :=
  (Ω.powersetCard j).filter (retainsProbes A B)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem retained_subsets_sdiff {I : Type*} [DecidableEq I]
    (Ω A B : Finset I) (j : ℕ) :
    retainedSubsets Ω A B j = ((Ω \ B).powersetCard j).filter (A ⊆ ·) := by
  ext S
  simp only [retainedSubsets, Finset.mem_filter, Finset.mem_powersetCard, retainsProbes]
  constructor
  · rintro ⟨⟨hS, hj⟩, hA, hB⟩
    exact ⟨⟨fun x hx => Finset.mem_sdiff.mpr ⟨hS hx, fun hb => Finset.disjoint_left.mp hB hx hb⟩, hj⟩, hA⟩
  · rintro ⟨⟨hS, hj⟩, hA⟩
    exact ⟨⟨hS.trans Finset.sdiff_subset, hj⟩, hA,
      Finset.disjoint_left.mpr (fun x hx hb => (Finset.mem_sdiff.mp (hS hx)).2 hb)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem retained_subsets_card {I : Type*} [DecidableEq I]
    (Ω A B : Finset I) (j : ℕ) (hA : A ⊆ Ω) (hB : B ⊆ Ω)
    (hAB : Disjoint A B) (hj : A.card ≤ j) :
    (retainedSubsets Ω A B j).card =
      (Ω.card - A.card - B.card).choose (j - A.card) := by
  have hAs : A ⊆ Ω \ B := fun x hx =>
    Finset.mem_sdiff.mpr ⟨hA hx, fun hb => Finset.disjoint_left.mp hAB hx hb⟩
  rw [retained_subsets_sdiff, Finset.card_filter_powersetCard_subset A (Ω \ B) j hAs hj,
    Finset.card_sdiff_of_subset hB]
  congr 1
  omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem retained_subsets_feasible {I : Type*} [DecidableEq I]
    (Ω A B : Finset I) (j : ℕ) (hB : B ⊆ Ω) (hne : (retainedSubsets Ω A B j).Nonempty) :
    A.card ≤ j ∧ j + B.card ≤ Ω.card := by
  obtain ⟨S, hS⟩ := hne
  obtain ⟨⟨hSΩ, hj⟩, hAS, hSB⟩ := (show (S ⊆ Ω ∧ S.card = j) ∧ A ⊆ S ∧ Disjoint S B from by
    simpa only [retainedSubsets, Finset.mem_filter, Finset.mem_powersetCard, retainsProbes] using hS)
  refine ⟨hj ▸ Finset.card_le_card hAS, ?_⟩
  have hc := Finset.card_le_card (Finset.union_subset hSΩ hB)
  rwa [Finset.card_union_of_disjoint hSB, hj] at hc
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem retained_subsets_card_mul_le {I : Type*} [DecidableEq I]
    (Ω A B : Finset I) (j : ℕ) (hA : A ⊆ Ω) (hB : B ⊆ Ω) (hAB : Disjoint A B) :
    (retainedSubsets Ω A B j).card * A.card ^ B.card ≤
      B.card ^ B.card * (Ω.card).choose j := by
  by_cases hne : (retainedSubsets Ω A B j).Nonempty
  · obtain ⟨hmj, hjM⟩ := retained_subsets_feasible Ω A B j hB hne
    rw [retained_subsets_card Ω A B j hA hB hAB hmj]
    have hp := hoeffding_probe_power_le_choose A.card B.card
    have hv := hoeffding_retained_choose_mul_le Ω.card A.card B.card j hmj hjM
    calc
      _ ≤ (Ω.card - A.card - B.card).choose (j - A.card) *
          (B.card ^ B.card * (A.card + B.card).choose A.card) := Nat.mul_le_mul_left _ hp
      _ = B.card ^ B.card * ((Ω.card - A.card - B.card).choose (j - A.card) *
          (A.card + B.card).choose A.card) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hv
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, zero_mul]
    exact Nat.zero_le _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem retained_subsets_card_le {I : Type*} [DecidableEq I]
    (Ω A B : Finset I) (j : ℕ) (hA : A ⊆ Ω) (hB : B ⊆ Ω)
    (hAB : Disjoint A B) (hm : 0 < A.card) :
    ((retainedSubsets Ω A B j).card : ℝ) ≤
      ((B.card : ℝ) ^ B.card / (A.card : ℝ) ^ B.card) * ((Ω.powersetCard j).card : ℝ) := by
  have hmR : (0 : ℝ) < A.card := by exact_mod_cast hm
  have hc : ((retainedSubsets Ω A B j).card : ℝ) * (A.card : ℝ) ^ B.card ≤
      (B.card : ℝ) ^ B.card * ((Ω.card).choose j : ℝ) := by
    exact_mod_cast retained_subsets_card_mul_le Ω A B j hA hB hAB
  rw [Finset.card_powersetCard, div_mul_eq_mul_div]
  exact (le_div_iff₀ (pow_pos hmR B.card)).mpr hc
end
section
open scoped BigOperators Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_constant_subset_sum_le {J : Type*} (s t : Finset J) (hst : s ⊆ t)
    (e : J → ℝ) (he : ∀ j ∈ t, 0 ≤ e j)
    (hconst : ∀ i ∈ t, ∀ j ∈ t, e i = e j) {θ : ℝ}
    (hcard : (s.card : ℝ) ≤ θ * (t.card : ℝ)) :
    (∑ i ∈ s, e i) ≤ θ * ∑ i ∈ t, e i := by
  by_cases ht : t.Nonempty
  · obtain ⟨j, hj⟩ := ht
    have hs : (∑ i ∈ s, e i) = (s.card : ℝ) * e j := by
      calc
        _ = ∑ _i ∈ s, e j := Finset.sum_congr rfl (fun i hi => hconst i (hst hi) j hj)
        _ = _ := by simp
    have ht' : (∑ i ∈ t, e i) = (t.card : ℝ) * e j := by
      calc
        _ = ∑ _i ∈ t, e j := Finset.sum_congr rfl (fun i hi => hconst i hi j hj)
        _ = _ := by simp
    rw [hs, ht', ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hcard (he j hj)
  · have ht' := Finset.not_nonempty_iff_eq_empty.mp ht
    have hs := Finset.subset_empty.mp (ht' ▸ hst)
    simp only [ht', hs, Finset.sum_empty, mul_zero, le_refl]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_powerset_sum_by_card {I : Type*} (Ω : Finset I) (e : Finset I → ℝ) :
    (∑ S ∈ Ω.powerset, e S) =
      ∑ j ∈ Finset.range (Ω.card + 1), ∑ S ∈ Ω.powersetCard j, e S := by
  have hm : Set.MapsTo (fun S : Finset I => S.card) (↑Ω.powerset) (↑(Finset.range (Ω.card + 1))) := by
    intro S hS
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_card (Finset.mem_powerset.mp hS)))
  rw [← Finset.sum_fiberwise_of_maps_to hm e]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.powersetCard_eq_filter]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_retained_sum_by_card {I : Type*} [DecidableEq I]
    (Ω A B : Finset I) (e : Finset I → ℝ) :
    (∑ S ∈ Ω.powerset.filter (retainsProbes A B), e S) =
      ∑ j ∈ Finset.range (Ω.card + 1), ∑ S ∈ retainedSubsets Ω A B j, e S := by
  have hm : Set.MapsTo (fun S : Finset I => S.card) (↑(Ω.powerset.filter (retainsProbes A B)))
      (↑(Finset.range (Ω.card + 1))) := by
    intro S hS
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_card
      (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1)))
  rw [← Finset.sum_fiberwise_of_maps_to hm e]
  apply Finset.sum_congr rfl
  intro j _
  unfold retainedSubsets
  rw [Finset.powersetCard_eq_filter, Finset.filter_comm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_symmetric_subset_retention_bound {I : Type*} [DecidableEq I]
    (Ω A B : Finset I) (hA : A ⊆ Ω) (hB : B ⊆ Ω) (hAB : Disjoint A B)
    (hm : 0 < A.card) (e : Finset I → ℝ)
    (he : ∀ S ⊆ Ω, 0 ≤ e S)
    (hconst : ∀ S ⊆ Ω, ∀ T ⊆ Ω, S.card = T.card → e S = e T) :
    (∑ S ∈ Ω.powerset.filter (retainsProbes A B), e S) ≤
      ((B.card : ℝ) ^ B.card / (A.card : ℝ) ^ B.card) * ∑ S ∈ Ω.powerset, e S := by
  rw [finite_retained_sum_by_card, finite_powerset_sum_by_card, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  refine finite_constant_subset_sum_le (retainedSubsets Ω A B j) (Ω.powersetCard j)
    (Finset.filter_subset _ _) e ?_ ?_ (retained_subsets_card_le Ω A B j hA hB hAB hm)
  · intro S hS
    exact he S (Finset.mem_powersetCard.mp hS).1
  · intro S hS T hT
    obtain ⟨hSΩ, hSj⟩ := Finset.mem_powersetCard.mp hS
    obtain ⟨hTΩ, hTj⟩ := Finset.mem_powersetCard.mp hT
    exact hconst S hSΩ T hTΩ (hSj.trans hTj.symm)
end
section
open scoped BigOperators Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem coordinate_pattern_matches_probes {I : Type*} [DecidableEq I]
    (A B S : Finset I) (hAB : Disjoint A B) :
    finiteCoordinatePatternMatches A (A ∪ B).toList S ↔ retainsProbes A B S := by
  constructor
  · intro h
    refine ⟨?_, Finset.disjoint_left.mpr ?_⟩
    · intro i hi
      exact (h i (Finset.mem_toList.mpr (Finset.mem_union_left B hi))).mp hi
    · intro i hiS hiB
      have hiA := (h i (Finset.mem_toList.mpr (Finset.mem_union_right A hiB))).mpr hiS
      exact Finset.disjoint_left.mp hAB hiA hiB
  · rintro ⟨hA, hB⟩ i hi
    have hu := Finset.mem_toList.mp hi
    constructor
    · exact fun hiA => hA hiA
    · intro hiS
      rcases Finset.mem_union.mp hu with hiA | hiB
      · exact hiA
      · exact (Finset.disjoint_left.mp hB hiS hiB).elim
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_symmetric_probe_energy {I X : Type*}
    [Fintype I] [DecidableEq I] [Fintype X]
    (μ : X → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hmass : ∑ x, μ x = 1)
    (A B : Finset I) (hAB : Disjoint A B) (hm : 0 < A.card)
    (f : (I → X) → ℂ) (hsym : ∀ σ : Equiv.Perm I, finiteSlotPermute σ f = f) :
    finiteWeightedEnergy (finiteProductWeight (fun _ : I => μ))
      (finiteCoordinateComponent (fun _ : I => μ) A (A ∪ B).toList f) ≤
      ((B.card : ℝ) ^ B.card / (A.card : ℝ) ^ B.card) *
        finiteWeightedEnergy (finiteProductWeight (fun _ : I => μ)) f := by
  let is := (Finset.univ : Finset I).toList
  have hn : is.Nodup := Finset.nodup_toList _
  have hall : ∀ i, i ∈ is := by intro i; simp [is]
  have hset : is.toFinset = Finset.univ := by simp [is]
  let e : Finset I → ℝ := fun S => finiteWeightedEnergy (finiteProductWeight (fun _ : I => μ))
    (finiteCoordinateComponent (fun _ : I => μ) S is f)
  have he : ∀ S ⊆ (Finset.univ : Finset I), 0 ≤ e S := by
    intro S _
    exact Finset.sum_nonneg (fun x _ => mul_nonneg
      (Finset.prod_nonneg (fun i _ => hμ (x i))) (sq_nonneg _))
  have hc : ∀ S ⊆ (Finset.univ : Finset I), ∀ T ⊆ Finset.univ, S.card = T.card → e S = e T := by
    intro S _ T _ hST
    exact finite_symmetric_component_energy_card μ is hn hall S T hST f hsym
  have htotal : (∑ S ∈ (Finset.univ : Finset I).powerset, e S) =
      finiteWeightedEnergy (finiteProductWeight (fun _ : I => μ)) f := by
    simpa only [hset] using finite_coordinate_component_energy_sum (fun _ : I => μ)
      (fun _ x => hμ x) (fun _ => hmass) is hn f
  have hb := finite_symmetric_subset_retention_bound (Finset.univ : Finset I) A B
    (Finset.subset_univ A) (Finset.subset_univ B) hAB hm e he hc
  rw [htotal] at hb
  have hfilter : is.toFinset.powerset.filter (finiteCoordinatePatternMatches A (A ∪ B).toList) =
      (Finset.univ : Finset I).powerset.filter (retainsProbes A B) := by
    rw [hset]
    exact Finset.filter_congr (fun S _ => coordinate_pattern_matches_probes A B S hAB)
  rw [finite_coordinate_retained_energy (fun _ : I => μ) (fun _ x => hμ x)
    (fun _ => hmass) A is (A ∪ B).toList hn (fun i _ => hall i), hfilter]
  exact hb
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem seeded_tuple_sum {P Z : Type*} [Fintype P] [Fintype Z]
    (seed : P → Z) (label : Z → P) (hseed : Function.LeftInverse label seed)
    (w : Z → ℝ) (hw : ∀ z, seed (label z) ≠ z → w z = 0)
    (b : ℕ) (F : (Fin b → Z) → ℂ) :
    (∑ f : Fin b → P, ((∏ j, w (seed (f j)) : ℝ) : ℂ) * F (fun j => seed (f j))) =
      ∑ q : Fin b → Z, ((∏ j, w (q j) : ℝ) : ℂ) * F q := by
  classical
  let e : (Fin b → P) → (Fin b → Z) := fun f j => seed (f j)
  have he : Function.Injective e := by
    intro f g h
    funext j
    exact hseed.injective (congrFun h j)
  apply Fintype.sum_of_injective e he
  · intro q hq
    have h : ¬ ∀ j, seed (label (q j)) = q j := by
      intro hh
      exact hq ⟨fun j => label (q j), funext hh⟩
    obtain ⟨j, hj⟩ := not_forall.mp h
    have hz : (∏ k, w (q k)) = 0 := prod_eq_zero (mem_univ j) (hw _ hj)
    simp only [hz, Complex.ofReal_zero, zero_mul]
  · intro f
    rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_ghost_seed_birth_weight {P : Type*} (n : P → ℕ)
    (β : P → ℝ) (η V ρ : ℝ) (p : P) :
    physicalGhostBirth n (1 - η) ρ V (unrestrictedResidueSeed n p) *
      unrestrictedResidueWeight (fun p => β p / V) (unrestrictedResidueSeed n p) =
      (-η * V / ρ) * (β p / V) := by
  unfold physicalGhostBirth
  split_ifs with h
  · simp only [unrestrictedResidueWeight, unrestrictedResidueSeed]
    ring
  · exact False.elim (h rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_ghost_birth_tuple_sum {P : Type*} [Fintype P]
    (n : P → ℕ) [∀ p, NeZero (n p)] (β : P → ℝ) (η V ρ : ℝ)
    (b : ℕ) (F : (Fin b → UnrestrictedResidueParticle n) → ℂ) :
    (∑ f : Fin b → P, (((-η * V / ρ) ^ b * (∏ j, β (f j) / V) : ℝ) : ℂ) *
      F (fun j => unrestrictedResidueSeed n (f j))) =
    ∑ q : Fin b → UnrestrictedResidueParticle n,
      ((∏ j, physicalGhostBirth n (1 - η) ρ V (q j) *
        unrestrictedResidueWeight (fun p => β p / V) (q j) : ℝ) : ℂ) * F q := by
  have he := seeded_tuple_sum (unrestrictedResidueSeed n) Sigma.fst (fun _ => rfl)
    (fun z => physicalGhostBirth n (1 - η) ρ V z *
      unrestrictedResidueWeight (fun p => β p / V) z) (by
        rintro ⟨p, r⟩ h
        have hr : r ≠ 0 := by
          intro hr
          subst r
          exact h rfl
        unfold physicalGhostBirth
        split_ifs with hz
        · exact False.elim (hr hz)
        · exact zero_mul _) b F
  simpa only [physical_ghost_seed_birth_weight, prod_mul_distrib, prod_const,
    card_univ, Fintype.card_fin] using he
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_ghost_retained_coefficient {P : Type*} (n : P → ℕ)
    {N : ℕ} (old : Fin N → UnrestrictedResidueParticle n)
    (η ρ : ℝ) (T : Finset (Fin N)) :
    (∏ j ∈ univ \ T, physicalGhostRetention n (1 - η) ρ (old j)) =
      ((1 - η) / ρ ^ 2) ^ (globalBirthVisitZeroIndices (fun _ => 0) old \ T).card := by
  classical
  have he (j : Fin N) : physicalGhostRetention n (1 - η) ρ (old j) =
      if j ∈ globalBirthVisitZeroIndices (fun _ => 0) old then (1 - η) / ρ ^ 2 else 1 := by
    unfold physicalGhostRetention
    split_ifs with h1 h2 h2
    · rfl
    · exact False.elim (h2 (mem_filter.mpr ⟨mem_univ _, h1⟩))
    · exact False.elim (h1 (mem_filter.mp h2).2)
    · rfl
  simp_rw [he]
  rw [Finset.prod_ite_mem, prod_const]
  congr 1
  congr 1
  ext j
  simp only [mem_inter, mem_sdiff, mem_univ, true_and]
  exact and_comm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_ghost_terminated_coefficient {P : Type*} (n : P → ℕ)
    {N : ℕ} (old : Fin N → UnrestrictedResidueParticle n)
    (η ρ : ℝ) (T : Finset (Fin N))
    (hT : T ⊆ globalBirthVisitZeroIndices (fun _ => 0) old) :
    (∏ j ∈ T, physicalGhostTermination n (1 - η) ρ (old j)) = (-η / ρ) ^ T.card := by
  classical
  calc
    _ = ∏ _j ∈ T, (-η / ρ) := by
      apply prod_congr rfl
      intro j hj
      have hz := (mem_filter.mp (hT hj)).2
      unfold physicalGhostTermination
      split_ifs with h
      · ring
      · exact False.elim (h hz)
    _ = _ := prod_const _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_ghost_terminated_coefficient_zero {P : Type*} (n : P → ℕ)
    {N : ℕ} (old : Fin N → UnrestrictedResidueParticle n)
    (η ρ : ℝ) (T : Finset (Fin N))
    (hT : ¬ T ⊆ globalBirthVisitZeroIndices (fun _ => 0) old) :
    (∏ j ∈ T, physicalGhostTermination n (1 - η) ρ (old j)) = 0 := by
  classical
  obtain ⟨j, hj, hz⟩ := not_subset.mp hT
  apply prod_eq_zero hj
  have hr : (old j).2 ≠ 0 := by
    simpa only [globalBirthVisitZeroIndices, mem_filter, mem_univ, true_and] using hz
  unfold physicalGhostTermination
  split_ifs with h
  · exact False.elim (hr h)
  · rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_ghost_old_event_coefficient {P : Type*} (n : P → ℕ)
    {N : ℕ} (old : Fin N → UnrestrictedResidueParticle n)
    (η ρ : ℝ) (T : Finset (Fin N))
    (hT : T ⊆ globalBirthVisitZeroIndices (fun _ => 0) old) :
    (∏ j ∈ univ \ T, physicalGhostRetention n (1 - η) ρ (old j)) *
      (∏ j ∈ T, physicalGhostTermination n (1 - η) ρ (old j)) =
    (-η / ρ) ^ T.card * ((1 - η) / ρ ^ 2) ^
      (globalBirthVisitZeroIndices (fun _ => 0) old \ T).card := by
  rw [physical_ghost_retained_coefficient, physical_ghost_terminated_coefficient n old η ρ T hT,
    mul_comm]
end
section
open Finset Classical
section
variable {G : Type*} {P : G → Type*}
  (n : ∀ g, P g → ℕ) {M : G → ℕ}
  (S : ∀ g, Finset (Fin (M g))) (B : ℕ)
  (A : SharedActiveLabels P S → Type*)
  (Δ D : ∀ c, A c → G → ℤ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev FullActiveEdgeEvent
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B) :=
  Σ a : A (productActiveMemorySplit S B x).1,
    UnrestrictedJointEvent n (Δ (productActiveMemorySplit S B x).1 a)
      (D (productActiveMemorySplit S B x).1 a) (fun g => (S g)ᶜ.card) B
      (productActiveMemorySplit S B x).2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def fullActiveEdgeEventTarget
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (e : FullActiveEdgeEvent n S B A Δ D x) :
    ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B :=
  (productActiveMemorySplit S B).symm ((productActiveMemorySplit S B x).1,
    unrestrictedJointEventTarget n (Δ (productActiveMemorySplit S B x).1 e.1)
      (D (productActiveMemorySplit S B x).1 e.1) (fun g => (S g)ᶜ.card) B
      (productActiveMemorySplit S B x).2 e.2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def fullActiveEdgeEventWeight [Fintype G]
    (ω : ∀ c, A c → ℝ) (μ : ∀ g, P g → ℝ) (ρ : ℝ) (V : G → ℝ)
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (e : FullActiveEdgeEvent n S B A Δ D x) : ℝ :=
  ω (productActiveMemorySplit S B x).1 e.1 *
    unrestrictedJointCutoffEventWeight n (Δ (productActiveMemorySplit S B x).1 e.1)
      (D (productActiveMemorySplit S B x).1 e.1) μ ρ V (fun g => (S g)ᶜ.card) B
      (productActiveMemorySplit S B x).2 e.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fullActiveEdgeEventWeight_nonneg [Fintype G]
    (ω : ∀ c, A c → ℝ) (μ : ∀ g, P g → ℝ) (ρ : ℝ) (V : G → ℝ)
    (hω : ∀ c a, 0 ≤ ω c a) (hμ : ∀ g p, 0 ≤ μ g p)
    (hρ : 0 ≤ ρ) (hV : ∀ g, 0 ≤ V g)
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (e : FullActiveEdgeEvent n S B A Δ D x) :
    0 ≤ fullActiveEdgeEventWeight n S B A Δ D ω μ ρ V x e := by
  exact mul_nonneg (hω _ _) (unrestrictedJointCutoffEventWeight_nonneg n _ _ μ V
    hρ hV hμ _ B _ e.2)
end
end
section
open scoped BigOperators Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def finiteSlotSymmetrize {I X : Type*} [Fintype I] [DecidableEq I]
    (f : (I → X) → ℂ) (x : I → X) : ℂ :=
  (Fintype.card (Equiv.Perm I) : ℂ)⁻¹ * ∑ σ : Equiv.Perm I, f (finiteSlotRelabel σ x)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_slot_relabel_mul {I X : Type*} (σ τ : Equiv.Perm I) (x : I → X) :
    finiteSlotRelabel σ (finiteSlotRelabel τ x) = finiteSlotRelabel (τ * σ) x := rfl
section
variable
  {I X : Type*}
  [sharedInstance1 : Fintype I]
  [sharedInstance2 : DecidableEq I]
include I X sharedInstance1 sharedInstance2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_slot_symmetrize_invariant
    (f : (I → X) → ℂ) (τ : Equiv.Perm I) :
    finiteSlotPermute τ (finiteSlotSymmetrize f) = finiteSlotSymmetrize f := by
  funext x
  simp only [finiteSlotPermute, finiteSlotSymmetrize, finite_slot_relabel_mul]
  congr 1
  exact Equiv.sum_comp (Equiv.mulLeft τ) (fun σ => f (finiteSlotRelabel σ x))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_slot_symmetrize_eq_self
    (f : (I → X) → ℂ) (hsym : ∀ σ : Equiv.Perm I, finiteSlotPermute σ f = f) :
    finiteSlotSymmetrize f = f := by
  funext x
  have hv (σ : Equiv.Perm I) : f (finiteSlotRelabel σ x) = f x := congrFun (hsym σ) x
  simp only [finiteSlotSymmetrize, hv, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀, one_mul]
  exact_mod_cast Fintype.card_ne_zero
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_slot_symmetrize_pointwise
    (f : (I → X) → ℂ) (x : I → X) :
    ‖finiteSlotSymmetrize f x‖ ^ 2 ≤
      (Fintype.card (Equiv.Perm I) : ℝ)⁻¹ * ∑ σ : Equiv.Perm I, ‖f (finiteSlotRelabel σ x)‖ ^ 2 := by
  have hc : (0 : ℝ) < Fintype.card (Equiv.Perm I) := by exact_mod_cast Fintype.card_pos
  have hsum := complex_row_weighted_cauchy (Finset.univ : Finset (Equiv.Perm I))
    (fun _ => 1) (fun σ => f (finiteSlotRelabel σ x)) (fun _ => 1) (by intros; norm_num)
  have hs : ‖∑ σ : Equiv.Perm I, f (finiteSlotRelabel σ x)‖ ^ 2 ≤
      (Fintype.card (Equiv.Perm I) : ℝ) * ∑ σ : Equiv.Perm I, ‖f (finiteSlotRelabel σ x)‖ ^ 2 := by
    simpa using hsum
  unfold finiteSlotSymmetrize
  rw [norm_mul, norm_inv, Complex.norm_natCast, mul_pow]
  calc
    _ ≤ ((Fintype.card (Equiv.Perm I) : ℝ)⁻¹) ^ 2 *
        ((Fintype.card (Equiv.Perm I) : ℝ) * ∑ σ : Equiv.Perm I, ‖f (finiteSlotRelabel σ x)‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hs (sq_nonneg _)
    _ = _ := by field_simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_slot_symmetrize_energy  [Fintype X]
    (μ : X → ℝ) (hμ : ∀ x, 0 ≤ μ x) (f : (I → X) → ℂ) :
    finiteWeightedEnergy (finiteProductWeight (fun _ : I => μ)) (finiteSlotSymmetrize f) ≤
      finiteWeightedEnergy (finiteProductWeight (fun _ : I => μ)) f := by
  let w := finiteProductWeight (fun _ : I => μ)
  have hw : ∀ x, 0 ≤ w x := fun x => Finset.prod_nonneg (fun i _ => hμ (x i))
  have hc : (Fintype.card (Equiv.Perm I) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  change (∑ x, w x * ‖finiteSlotSymmetrize f x‖ ^ 2) ≤ ∑ x, w x * ‖f x‖ ^ 2
  calc
    _ ≤ ∑ x, w x * ((Fintype.card (Equiv.Perm I) : ℝ)⁻¹ *
        ∑ σ : Equiv.Perm I, ‖f (finiteSlotRelabel σ x)‖ ^ 2) :=
      Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (finite_slot_symmetrize_pointwise f x) (hw x))
    _ = (Fintype.card (Equiv.Perm I) : ℝ)⁻¹ *
        ∑ σ : Equiv.Perm I, ∑ x, w x * ‖f (finiteSlotRelabel σ x)‖ ^ 2 := by
      rw [Finset.sum_comm]
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro σ _
      ring
    _ = (Fintype.card (Equiv.Perm I) : ℝ)⁻¹ *
        ∑ _σ : Equiv.Perm I, ∑ x, w x * ‖f x‖ ^ 2 := by
      congr 1
      apply Finset.sum_congr rfl
      intro σ _
      exact finite_slot_energy_invariant μ σ f
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_projected_probe_energy  [Fintype X]
    (μ : X → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hmass : ∑ x, μ x = 1)
    (A B : Finset I) (hAB : Disjoint A B) (hm : 0 < A.card) (f : (I → X) → ℂ) :
    finiteWeightedEnergy (finiteProductWeight (fun _ : I => μ))
      (finiteCoordinateComponent (fun _ : I => μ) A (A ∪ B).toList (finiteSlotSymmetrize f)) ≤
      ((B.card : ℝ) ^ B.card / (A.card : ℝ) ^ B.card) *
        finiteWeightedEnergy (finiteProductWeight (fun _ : I => μ)) f := by
  exact (finite_symmetric_probe_energy μ hμ hmass A B hAB hm (finiteSlotSymmetrize f)
    (finite_slot_symmetrize_invariant f)).trans
      (mul_le_mul_of_nonneg_left (finite_slot_symmetrize_energy μ hμ f) (by positivity))
end
end
section
open scoped BigOperators Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_coordinate_lift_preserves_invariance {G : Type*} [DecidableEq G]
    {Y : G → Type*} (g h : G) (hgh : g ≠ h) (r : Y g → Y g)
    (A : (Y h → ℂ) → Y h → ℂ) (f : (∀ j, Y j) → ℂ)
    (hf : ∀ x, f (Function.update x g (r (x g))) = f x) (x : ∀ j, Y j) :
    finiteCoordinateLift h A f (Function.update x g (r (x g))) = finiteCoordinateLift h A f x := by
  rw [finite_coordinate_lift_eq_update, finite_coordinate_lift_eq_update,
    Function.update_of_ne hgh.symm]
  congr 1
  funext y
  rw [Function.update_comm hgh]
  have hy : (Function.update x h y) g = x g := Function.update_of_ne hgh _ _
  simpa only [hy] using hf (Function.update x h y)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_coordinate_compose_preserves_invariance {G : Type*} [DecidableEq G]
    {Y : G → Type*} (g : G) (r : Y g → Y g)
    (A : ∀ h, (Y h → ℂ) → Y h → ℂ) (is : List G) (hg : g ∉ is)
    (f : (∀ j, Y j) → ℂ) (hf : ∀ x, f (Function.update x g (r (x g))) = f x)
    (x : ∀ j, Y j) :
    finiteCoordinateCompose A is f (Function.update x g (r (x g))) = finiteCoordinateCompose A is f x := by
  induction is generalizing x with
  | nil => exact hf x
  | cons h is ih =>
    have hgh : g ≠ h := fun he => hg (List.mem_cons.mpr (Or.inl he))
    have htail : g ∉ is := fun hi => hg (List.mem_cons_of_mem _ hi)
    exact finite_coordinate_lift_preserves_invariance g h hgh r (A h)
      (finiteCoordinateCompose A is f) (fun y => ih htail y) x
end
section
open scoped BigOperators Classical
section
variable
  {I : Type*}
  [sharedInstance1 : Fintype I]
  [sharedInstance2 : DecidableEq I]
  {X : I → Type*}
  [sharedInstance4 : ∀ i, Fintype (X i)]
  (μ : ∀ i, X i → ℝ)
  (hμ : ∀ i x, 0 ≤ μ i x)
  (hmass : ∀ i, ∑ y, μ i y = 1)
include I sharedInstance1 sharedInstance2 X sharedInstance4 μ hμ hmass
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_coordinate_component_energy_le
    (is : List I) (hnodup : is.Nodup) (S : Finset I) (hS : S ⊆ is.toFinset)
    (f : (∀ j, X j) → ℂ) :
    finiteWeightedEnergy (finiteProductWeight μ) (finiteCoordinateComponent μ S is f) ≤
      finiteWeightedEnergy (finiteProductWeight μ) f := by
  have h := Finset.single_le_sum
    (f := fun T => finiteWeightedEnergy (finiteProductWeight μ) (finiteCoordinateComponent μ T is f))
    (s := is.toFinset.powerset)
    (fun T _ => Finset.sum_nonneg (fun x _ => mul_nonneg
      (Finset.prod_nonneg (fun i _ => hμ i (x i))) (sq_nonneg _)))
    (Finset.mem_powerset.mpr hS)
  exact h.trans_eq (finite_coordinate_component_energy_sum μ hμ hmass is hnodup f)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_coordinate_averaging_energy_le
    (s : Finset I) (f : (∀ j, X j) → ℂ) :
    finiteWeightedEnergy (finiteProductWeight μ) (finiteCoordinateComponent μ ∅ s.toList f) ≤
      finiteWeightedEnergy (finiteProductWeight μ) f :=
  finite_coordinate_component_energy_le μ hμ hmass s.toList (Finset.nodup_toList s) ∅
    (Finset.empty_subset _) f
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_tensor_averaging_energy_le {G : Type*} [Fintype G] [DecidableEq G]
    {I X : G → Type*} [∀ g, Fintype (I g)] [∀ g, DecidableEq (I g)] [∀ g, Fintype (X g)]
    (μ : ∀ g, X g → ℝ) (hμ : ∀ g x, 0 ≤ μ g x) (hmass : ∀ g, ∑ x, μ g x = 1)
    (B : ∀ g, Finset (I g)) (s : Finset G) (f : (∀ g, I g → X g) → ℂ) :
    finiteWeightedEnergy (finiteProductWeight (fun g => finiteProductWeight (fun _ : I g => μ g)))
      (finiteCoordinateFinsetAction (fun g v => finiteCoordinateComponent (fun _ : I g => μ g)
        ∅ (B g).toList v) s f) ≤
      finiteWeightedEnergy (finiteProductWeight (fun g => finiteProductWeight (fun _ : I g => μ g))) f := by
  have hlocal (g : G) (v : (I g → X g) → ℂ) :
      finiteWeightedEnergy (finiteProductWeight (fun _ : I g => μ g))
        (finiteCoordinateComponent (fun _ : I g => μ g) ∅ (B g).toList v) ≤
      1 * finiteWeightedEnergy (finiteProductWeight (fun _ : I g => μ g)) v := by
    simpa only [one_mul] using (finite_coordinate_averaging_energy_le
      (fun _ : I g => μ g) (fun _ x => hμ g x) (fun _ => hmass g) (B g) v)
  have h := finite_coordinate_finset_energy_le
    (fun g => finiteProductWeight (fun _ : I g => μ g))
    (fun g x => Finset.prod_nonneg (fun i _ => hμ g (x i)))
    (fun g v => finiteCoordinateComponent (fun _ : I g => μ g) ∅ (B g).toList v)
    (fun _ => (1 : ℝ)) (fun _ => zero_le_one)
    hlocal s f
  simpa only [Finset.prod_const_one, one_mul] using h
end
section
open Finset Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev FullActiveSlotPermutations {G : Type*} (M : G → ℕ) :=
  ∀ g, Equiv.Perm (Fin (M g))
end
end Bounty
end
