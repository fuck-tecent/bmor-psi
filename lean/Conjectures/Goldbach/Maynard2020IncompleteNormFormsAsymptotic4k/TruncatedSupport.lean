import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.EdgePrimeMass
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.ProductLatticeIndex
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.WindowSifting
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.PreSieveMass
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.WeightedLevelResidues

namespace MaynardBadNorm

open Finset NumberField Filter MaynardPrimeSupport MaynardEdgeMass MaynardPureNorm
open MaynardMaximal MaynardCoefficientMinima MaynardProductLattice
open scoped Classical Topology

noncomputable section

variable {K : Type*} [Field K] [NumberField K] {m n θ : ℕ}

def badSubsets (T : Finset (Ideal (𝓞 K))) : Finset (Finset (Ideal (𝓞 K))) :=
  T.powerset.filter fun S => ¬ Squarefree (Ideal.absNorm (∏ P ∈ S, P))

private def group (S : Finset (Ideal (𝓞 K))) (p : ℕ) :=
  S.filter fun P => below P = p

private def groupIdeal (S : Finset (Ideal (𝓞 K))) (p : ℕ) :=
  ∏ P ∈ group S p, P

omit [NumberField K] in
private theorem prod_group (S : Finset (Ideal (𝓞 K))) :
    ∏ p ∈ S.image below, groupIdeal S p = ∏ P ∈ S, P :=
  prod_fiberwise_of_maps_to (fun _ hP => mem_image_of_mem below hP) (fun P => P)

omit [NumberField K] in
private theorem group_nonempty (S : Finset (Ideal (𝓞 K))) {p : ℕ} (h : p ∈ S.image below) :
    (group S p).Nonempty := by
  obtain ⟨P,hP,he⟩ := mem_image.mp h
  exact ⟨P,mem_filter.mpr ⟨hP,he⟩⟩

private theorem group_above (S : Finset (Ideal (𝓞 K))) (hS : ∀ P ∈ S, P.IsPrime)
    (p : ℕ) (P : Ideal (𝓞 K)) (hP : P ∈ group S p) : P ∈ above K p := by
  obtain ⟨hi,hb⟩ := mem_filter.mp hP
  apply (mem_above K).mpr
  rw [←hb]
  exact ⟨hS P hi, Int.liesOver_span_absNorm P⟩

omit [NumberField K] in
private theorem group_ne_zero (S : Finset (Ideal (𝓞 K))) (hS : ∀ P ∈ S, P ≠ ⊥)
    (p : ℕ) : groupIdeal S p ≠ ⊥ :=
  prod_ne_zero_iff.mpr fun P hP => hS P (mem_filter.mp hP).1

private theorem groups_coprime (S : Finset (Ideal (𝓞 K))) (hS : ∀ P ∈ S, P.IsPrime)
    (hprime : ∀ p ∈ S.image below, p.Prime) :
    (↑(S.image below) : Set ℕ).Pairwise
      (fun p q => (groupIdeal S p).absNorm.Coprime (groupIdeal S q).absNorm) := by
  intro p hp q hq hpq
  have hc := (Nat.coprime_primes (hprime p hp) (hprime q hq)).mpr hpq
  rw [groupIdeal,groupIdeal,map_prod,map_prod,Nat.coprime_prod_left_iff]
  intro P hP
  rw [Nat.coprime_prod_right_iff]
  intro Q hQ
  have h₁ := (mem_above K).mp (group_above S hS p P hP)
  have h₂ := (mem_above K).mp (group_above S hS q Q hQ)
  have := h₁.1
  have := h₁.2
  have := h₂.1
  have := h₂.2
  rw [←Ideal.pow_inertiaDeg p P,←Ideal.pow_inertiaDeg q Q]
  exact hc.pow _ _

private theorem exists_bad_group (S : Finset (Ideal (𝓞 K)))
    (hpr : ∀ p ∈ S.image below, p.Prime) (hb : ¬ Squarefree (Ideal.absNorm (∏ P ∈ S, P))) :
    ∃ p ∈ S.image below, 2 ≤ (group S p).card ∨ ∃ P ∈ group S p, P.absNorm ≠ p := by
  by_contra! h
  apply hb
  have hnorm (p : ℕ) (hp : p ∈ S.image below) : (groupIdeal S p).absNorm = p := by
    have hc := (group_nonempty S hp).card_pos
    have hlt := (h p hp).1
    obtain ⟨P,hP⟩ := card_eq_one.mp (show (group S p).card = 1 by omega)
    rw [groupIdeal,hP,prod_singleton]
    exact (h p hp).2 P (by rw [hP]; exact mem_singleton_self _)
  rw [←prod_group S,map_prod,prod_congr rfl hnorm]
  refine squarefree_prod_of_pairwise_isCoprime (fun p hp q hq hpq => ?_)
    (fun p hp => (hpr p hp).prime.squarefree)
  exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hpr p hp) (hpr q hq)).mpr hpq)

private theorem above_card (K : Type*) [Field K] [NumberField K] {p : ℕ} (hp : p.Prime) :
    (above K p).card ≤ Module.finrank ℚ K := by
  let J := Ideal.span {(p:ℤ)}
  let : J.IsPrime := Ideal.isPrime_span_singleton_of_prime (Nat.prime_iff_prime_int.mp hp)
  have hs : (↑(above K p) : Set (Ideal (𝓞 K))) = J.primesOver (𝓞 K) := by
    ext P
    exact mem_above K
  rw [←Set.ncard_coe_finset,hs]
  exact primes_above_card_le K J

private theorem support_fiber_card (T : Finset (Ideal (𝓞 K))) (hT : ∀ P ∈ T, P.IsPrime)
    (B : Finset ℕ) (hpr : ∀ p ∈ B, p.Prime) :
    ((badSubsets T).filter (fun S => S.image below = B)).card ≤
      (2^Module.finrank ℚ K)^B.card := by
  let W := B.biUnion (above K)
  have hW : W.card ≤ Module.finrank ℚ K * B.card := by
    calc
      _ ≤ ∑ p ∈ B, (above K p).card := card_biUnion_le
      _ ≤ ∑ _p ∈ B, Module.finrank ℚ K := sum_le_sum fun p hp => above_card K (hpr p hp)
      _ = _ := by simp [mul_comm]
  have hsub : (badSubsets T).filter (fun S => S.image below = B) ⊆ W.powerset := by
    intro S hS
    obtain ⟨hbad,hs⟩ := mem_filter.mp hS
    have hST : S ⊆ T := mem_powerset.mp (mem_filter.mp hbad).1
    apply mem_powerset.mpr
    intro P hP
    have hp : below P ∈ B := hs ▸ mem_image_of_mem _ hP
    exact mem_biUnion.mpr ⟨below P,hp,(mem_above K).mpr ⟨hT P (hST hP),Int.liesOver_span_absNorm P⟩⟩
  apply (card_le_card hsub).trans
  rw [card_powerset,← pow_mul]
  exact Nat.pow_le_pow_right (by decide) hW


private theorem support_sum (T : Finset (Ideal (𝓞 K))) (hT : ∀ P ∈ T, P.IsPrime)
    (B : Finset ℕ) (hpr : ∀ p ∈ B, p.Prime) (hB : ∀ P ∈ T, below P ∈ B)
    (Y : ℝ) (hY : 0 < Y) (w : Finset (Ideal (𝓞 K)) → ℝ)
    (hw : ∀ S ∈ badSubsets T, w S ≤ 1 / (Y * ∏ p ∈ S.image below, (p:ℝ))) :
    (∑ S ∈ badSubsets T, w S) ≤
      (1/Y) * ∏ p ∈ B, (1 + (2:ℝ)^Module.finrank ℚ K / p) := by
  classical
  let f := fun S : Finset (Ideal (𝓞 K)) => S.image below
  have hf (S) (hS : S ∈ badSubsets T) : f S ∈ B.powerset := by
    apply mem_powerset.mpr
    intro p hp
    obtain ⟨P,hP,he⟩ := mem_image.mp hp
    exact he ▸ hB P ((mem_powerset.mp (mem_filter.mp hS).1) hP)
  rw [← sum_fiberwise_of_maps_to hf w,prod_one_add,Finset.mul_sum]
  apply sum_le_sum
  intro R hR
  have hr (p) (hp : p ∈ R) := hpr p ((mem_powerset.mp hR) hp)
  have hcount : (((badSubsets T).filter fun S => f S = R).card:ℝ) ≤
      ((2:ℝ)^Module.finrank ℚ K)^R.card := by
    exact_mod_cast support_fiber_card T hT R hr
  have hh : 0 < ∏ p ∈ R, (p:ℝ) := prod_pos (fun p h => Nat.cast_pos.mpr (hr p h).pos)
  calc
    _ ≤ ∑ _S ∈ (badSubsets T).filter (fun S => f S = R),
        (1:ℝ)/(Y * ∏ p ∈ R, (p:ℝ)) := by
      apply sum_le_sum
      intro S hS
      obtain ⟨hs,he⟩ := mem_filter.mp hS
      change S.image below = R at he
      rw [←he]
      exact hw S hs
    _ ≤ ((2:ℝ)^Module.finrank ℚ K)^R.card * (1/(Y * ∏ p ∈ R, (p:ℝ))) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcount (by positivity)
    _ = _ := by
      rw [prod_div_distrib,prod_const]
      simp only [div_eq_mul_inv,mul_inv]
      ring

private theorem product_bound (B : Finset ℕ) (n : ℕ) :
    (∏ p ∈ B, (1+(2:ℝ)^n / p)) ≤ Real.exp (2^n * ∑ p ∈ B, 1/(p:ℝ)) := by
  rw [Finset.mul_sum,Real.exp_sum]
  apply prod_le_prod₀ (fun i _ => by positivity)
  intro p _
  rw [mul_one_div,add_comm]
  exact Real.add_one_le_exp _

private theorem band_mertens {τ b : ℝ} (hτ : 0 < τ) (hb : τ < b) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ H : ℕ in atTop,
      (∏ p ∈ ordinaryBand τ b H, (1+(2:ℝ)^n / p)) ≤ C := by
  refine ⟨Real.exp (2^n * (Real.log (b/τ) + 1)), Real.exp_pos _, ?_⟩
  filter_upwards [(ordinary_band_limit hτ hb).eventually_le_const
    (show Real.log (b/τ) < Real.log (b/τ)+1 by linarith)] with H hH
  exact (product_bound _ _).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hH (by positivity)))


theorem extra_prime_factor (hn : 0 < n) (hm : m ≤ n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (hm2 : 2 ≤ m) (S : Finset (Ideal (𝓞 K))) (hS : ∀ P ∈ S, P ≠ ⊥ ∧ P.IsPrime)
    (hgood : ∀ p ∈ S.image below, ¬p ∣ n*θ)
    (hbad : ¬ Squarefree (Ideal.absNorm (∏ P ∈ S, P))) :
    ∃ p ∈ S.image below, p * (∏ q ∈ S.image below, q) ≤
      (coefficientLattice hn hm E (∏ P ∈ S, P)).toAddSubgroup.index := by
  classical
  let R := S.image below
  let L := fun p => (coefficientLattice hn hm E (groupIdeal S p)).toAddSubgroup.index
  have hS₀ (P) (hP : P∈S) := (hS P hP).1
  have hS₁ (P) (hP : P∈S) := (hS P hP).2
  have hprime (p) (hp : p∈R) : p.Prime := by
    obtain ⟨P,hP,rfl⟩ := mem_image.mp hp
    exact below_prime (hS₀ P hP) (hS₁ P hP)
  have hmin (p) (hp : p∈R) : p ≤ L p := by
    let : Fact p.Prime := ⟨hprime p hp⟩
    exact coefficient_index_local_ge_prime hn hm E (by omega) (group S p)
      (group_above S hS₁ p) (group_nonempty S hp)
  have hprod : (coefficientLattice hn hm E (∏ P ∈ S, P)).toAddSubgroup.index = ∏ p ∈ R, L p := by
    rw [←prod_group S]
    exact coefficient_index_prod hn hm E R (groupIdeal S)
      (fun i _ => group_ne_zero S hS₀ i) (groups_coprime S hS₁ hprime)
  obtain ⟨p,hp,hpbad⟩ := exists_bad_group S hprime hbad
  let : Fact p.Prime := ⟨hprime p hp⟩
  have hsq : p^2 ≤ L p :=
    coefficient_index_local_ge_sq hn hm E hm2 (hgood p hp) (group S p)
      (group_above S hS₁ p) hpbad
  refine ⟨p,hp,?_⟩
  rw [hprod,←mul_prod_erase R (fun q => q) hp,←mul_prod_erase R L hp,←mul_assoc,←pow_two]
  exact Nat.mul_le_mul hsq (prod_le_prod fun q hq => hmin q (mem_erase.mp hq).2)

theorem finite_bad_weight (hn : 0 < n) (hm : m ≤ n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (hm2 : 2 ≤ m) (T : Finset (Ideal (𝓞 K))) (B : Finset ℕ) {Y : ℝ} (hY : 0 < Y)
    (hB : ∀ p ∈ B, p.Prime ∧ ¬p ∣ n*θ ∧ Y ≤ p)
    (hT : ∀ P ∈ T, P ≠ ⊥ ∧ P.IsPrime ∧ below P ∈ B) :
    (∑ S ∈ badSubsets T,
      1 / ((coefficientLattice hn hm E (∏ P ∈ S, P)).toAddSubgroup.index:ℝ)) ≤
      1/Y * ∏ p ∈ B, (1 + (2:ℝ)^n / p) := by
  have hd : Module.finrank ℚ K = n := E.toLinearEquiv.finrank_eq.symm.trans (radical_finrank hn θ)
  apply le_trans _ (le_of_eq (congrArg (fun l : ℕ => 1/Y * ∏ p ∈ B, (1+(2:ℝ)^l/p)) hd))
  apply support_sum T (fun P hP => (hT P hP).2.1) B (fun p hp => (hB p hp).1)
    (fun P hP => (hT P hP).2.2) Y hY
  intro S hS
  obtain ⟨hsub,hbad⟩ := mem_filter.mp hS
  have hST := mem_powerset.mp hsub
  have hS' (P) (hP : P∈S) := hT P (hST hP)
  have hbase (p) (hp : p ∈ S.image below) : p ∈ B := by
    obtain ⟨P,hP,rfl⟩ := mem_image.mp hp
    exact (hS' P hP).2.2
  obtain ⟨p,hp,hpI⟩ := extra_prime_factor hn hm E hm2 S
    (fun P hP => ⟨(hS' P hP).1,(hS' P hP).2.1⟩) (fun q hq => (hB q (hbase q hq)).2.1) hbad
  have hpos : 0 < ∏ q ∈ S.image below, (q:ℝ) :=
    prod_pos (fun q hq => Nat.cast_pos.mpr (hB q (hbase q hq)).1.pos)
  apply one_div_le_one_div_of_le (mul_pos hY hpos)
  apply (mul_le_mul_of_nonneg_right (hB p (hbase p hp)).2.2 hpos.le).trans
  rw [←Nat.cast_prod,←Nat.cast_mul]
  exact Nat.cast_le.mpr hpI


theorem bad_weight_saving (hn : 0 < n) (hm : m ≤ n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (hm2 : 2 ≤ m) (hθ : 0 < θ) {τ : ℝ} (hτ : 0 < τ) (b : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ H : ℕ in atTop, ∀ T : Finset (Ideal (𝓞 K)),
      (∀ P ∈ T, P ≠ ⊥ ∧ P.IsPrime ∧ ⌊(H:ℝ)^τ⌋₊ < below P ∧ (below P:ℝ) ≤ (H:ℝ)^b) →
      (∑ S ∈ badSubsets T,
        1 / ((coefficientLattice hn hm E (∏ P ∈ S, P)).toAddSubgroup.index:ℝ)) ≤
          C * (H:ℝ)^(-τ) := by
  let b' := max τ b + 1
  have hτb : τ < b' := lt_of_le_of_lt (le_max_left ..) (lt_add_one _)
  have hbb : b ≤ b' := (le_max_right ..).trans (lt_add_one _).le
  obtain ⟨C,hC,hprod⟩ := band_mertens hτ hτb n
  have ht : Tendsto (fun H : ℕ => (H:ℝ)^τ) atTop atTop :=
    (tendsto_rpow_atTop hτ).comp tendsto_natCast_atTop_atTop
  refine ⟨C,hC,?_⟩
  filter_upwards [hprod,ht.eventually_ge_atTop ((n*θ:ℕ):ℝ),eventually_ge_atTop (1:ℕ)]
    with H hprodH hlarge hH
  intro T hT
  have hHr : (1:ℝ) ≤ H := by exact_mod_cast hH
  have hY := Real.rpow_pos_of_pos (zero_lt_one.trans_le hHr) τ
  let B := ordinaryBand τ b' H
  have hB (p : ℕ) (hp : p∈B) : p.Prime ∧ ¬ p ∣ n*θ ∧ (H:ℝ)^τ ≤ p := by
    have hpr := (Nat.mem_primesLE.mp (mem_sdiff.mp hp).1).2
    have hl := ((mem_ordinaryBand hpr).mp hp).1
    refine ⟨hpr,fun hd => ?_,hl.le⟩
    have hle := Nat.le_of_dvd (Nat.mul_pos hn hθ) hd
    exact (lt_irrefl (p:ℝ)) ((Nat.cast_le.mpr hle).trans_lt (hlarge.trans_lt hl))
  have hsub (P : Ideal (𝓞 K)) (hP : P∈T) : P ≠ ⊥ ∧ P.IsPrime ∧ below P ∈ B := by
    obtain ⟨hp₀,hp₁,hlo,hhi⟩ := hT P hP
    refine ⟨hp₀,hp₁,(mem_ordinaryBand (below_prime hp₀ hp₁)).mpr ⟨?_,?_⟩⟩
    · exact (Nat.floor_lt hY.le).mp hlo
    · exact hhi.trans (Real.rpow_le_rpow_of_exponent_le hHr hbb)
  apply (finite_bad_weight hn hm E hm2 T B hY hB hsub).trans
  apply (mul_le_mul_of_nonneg_left hprodH (by positivity : 0 ≤ 1/(H:ℝ)^τ)).trans
  rw [Real.rpow_neg (Nat.cast_nonneg _),one_div,mul_comm]

end
end MaynardBadNorm

namespace MaynardTruncated

open Finset Filter NumberField MaynardHarman MaynardComparison
open scoped Classical Topology

noncomputable section

variable {K : Type} [Field K] [NumberField K]

def pool (K : Type) [Field K] [NumberField K] (X z : ℕ) (u : ℝ) :
    Finset (Ideal (𝓞 K)) :=
  (CMGold.idealBall K ⌊(X:ℝ)^u⌋₊).filter fun P => P.IsPrime ∧ (primorial z).Coprime P.absNorm

theorem mem_pool {X z : ℕ} {u : ℝ} {P : Ideal (𝓞 K)} :
    P ∈ pool K X z u ↔ P ≠ ⊥ ∧ P.IsPrime ∧
       (P.absNorm:ℝ) ≤ (X:ℝ)^u ∧ (primorial z).Coprime P.absNorm := by
  rw [pool,mem_filter,CMGold.mem_idealBall,Nat.le_floor_iff (by positivity)]
  change (P ≠ ⊥ ∧ _) ∧ _ ↔ _
  tauto

def modulus (S : Finset (Ideal (𝓞 K))) : Ideal (𝓞 K) := ∏ P ∈ S, P

theorem prime_of_pool {X z : ℕ} {u : ℝ} {P : Ideal (𝓞 K)} (hp : P ∈ pool K X z u) :
    Prime P :=
  Ideal.prime_of_isPrime (mem_pool.mp hp).1 (mem_pool.mp hp).2.1

theorem modulus_ne_zero {X z : ℕ} {u : ℝ} {S : Finset (Ideal (𝓞 K))} (hS : S ⊆ pool K X z u) :
    modulus S ≠ ⊥ := prod_ne_zero_iff.mpr fun _ hp => (prime_of_pool (hS hp)).ne_zero

theorem modulus_coprime {X z : ℕ} {u : ℝ} {S : Finset (Ideal (𝓞 K))} (hS : S ⊆ pool K X z u) :
    (primorial z).Coprime (modulus S).absNorm := by
  rw [modulus,map_prod,Nat.coprime_prod_right_iff]
  exact fun _ hp => (mem_pool.mp (hS hp)).2.2.2

theorem modulus_dvd_iff {X z : ℕ} {u : ℝ} {S : Finset (Ideal (𝓞 K))} (hS : S ⊆ pool K X z u)
    (I : Ideal (𝓞 K)) : modulus S ∣ I ↔ ∀ P ∈ S, P ∣ I := by
  exact ⟨fun h _ hp => (dvd_prod_of_mem id hp).trans h,fun h =>
    Finset.prod_primes_dvd I (fun _ hp => prime_of_pool (hS hp)) h⟩

theorem modulus_injective (K : Type) [Field K] [NumberField K] (X z : ℕ) (u : ℝ) :
    Set.InjOn modulus ((pool K X z u).powerset : Set (Finset (Ideal (𝓞 K)))) := by
  have aux (S T : Finset (Ideal (𝓞 K))) (hS : S ⊆ pool K X z u) (hT : T ⊆ pool K X z u)
      (he : modulus S = modulus T) : S ⊆ T := by
    intro P hp
    have hpr := prime_of_pool (hS hp)
    have hd : P ∣ modulus T := (modulus_dvd_iff hS _).mp (dvd_of_eq he) P hp
    obtain ⟨Q,hq,hdiv⟩ := (hpr.dvd_finsetProd_iff id).mp hd
    have heq := associated_iff_eq.mp (hpr.associated_of_dvd (prime_of_pool (hT hq)) hdiv)
    exact heq.symm ▸ hq
  intro S hS T hT h
  exact Subset.antisymm (aux S T (mem_powerset.mp hS) (mem_powerset.mp hT) h)
    (aux T S (mem_powerset.mp hT) (mem_powerset.mp hS) h.symm)

def preSift (W : Finset (Ideal (𝓞 K))) (z : ℕ) (D : Ideal (𝓞 K)) :
    Finset (Ideal (𝓞 K)) :=
  W.filter fun I => (primorial z).Coprime I.absNorm ∧ D ∣ I

def siftTerm (W : Finset (Ideal (𝓞 K))) (z : ℕ) (w : Ideal (𝓞 K) → ℝ)
    (S : Finset (Ideal (𝓞 K))) : ℝ :=
  (-1:ℝ)^S.card * ∑ I ∈ preSift W z (modulus S), w I

theorem pool_empty_iff {X z : ℕ} {u : ℝ} (hX : 1 < (X:ℝ))
    {I : Ideal (𝓞 K)} (hcop : (primorial z).Coprime I.absNorm) :
    ((pool K X z u).filter (fun P => P ∣ I)) = ∅ ↔
      (∀ P : Ideal (𝓞 K), P ≠ ⊥ → P.IsPrime → P ∣ I → u < exponent X P.absNorm) := by
  rw [filter_eq_empty_iff]
  have hx := zero_lt_one.trans hX
  have hlog := Real.log_pos hX
  have eq (P : Ideal (𝓞 K)) (hp : P ≠ ⊥) :
      exponent X P.absNorm ≤ u ↔ (P.absNorm:ℝ) ≤ (X:ℝ)^u := by
    have hp' : 0 < (P.absNorm:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hp))
    rw [exponent, div_le_iff₀ hlog, ← Real.log_le_log_iff hp' (Real.rpow_pos_of_pos hx u), Real.log_rpow hx]
  constructor
  · intro h P hn hp hd
    by_contra! ht
    exact h (mem_pool.mpr ⟨hn,hp,(eq P hn).mp ht,
      Nat.Coprime.of_dvd_right (map_dvd Ideal.absNorm hd) hcop⟩) hd
  · intro h P hP hd
    obtain ⟨hn,hp,hu,_⟩ := mem_pool.mp hP
    exact not_le.mpr (h P hn hp hd) ((eq P hn).mpr hu)

theorem exact_sift (W : Finset (Ideal (𝓞 K))) {X : ℕ} (hX : 1 < (X:ℝ))
    (z : ℕ) (u : ℝ) (w : Ideal (𝓞 K) → ℝ) :
    (∑ I ∈ (siftIdeals W X u).filter (fun I => (primorial z).Coprime I.absNorm), w I) =
      ∑ S ∈ (pool K X z u).powerset, siftTerm W z w S := by
  classical
  let T := pool K X z u
  have hper (I : Ideal (𝓞 K)) (hcop : (primorial z).Coprime I.absNorm) :
      (∑ S ∈ T.powerset, if modulus S ∣ I then (-1:ℝ)^S.card else 0) =
        if (∀ P : Ideal (𝓞 K), P ≠ ⊥ → P.IsPrime → P ∣ I → u < exponent X P.absNorm)
          then 1 else 0 := by
    let A := T.filter fun P => P ∣ I
    have hset : (T.powerset.filter (fun S => modulus S ∣ I)) = A.powerset := by
      ext S
      rw [mem_filter,mem_powerset,mem_powerset]
      constructor
      · rintro ⟨hs,hd⟩ P hp
        exact mem_filter.mpr ⟨hs hp,(modulus_dvd_iff hs I).mp hd P hp⟩
      · intro h
        have hs : S ⊆ T := fun _ hp => (mem_filter.mp (h hp)).1
        exact ⟨hs,(modulus_dvd_iff hs I).mpr fun _ hp => (mem_filter.mp (h hp)).2⟩
    rw [← sum_filter,hset,← pool_empty_iff (u:=u) hX hcop]
    by_cases he : A = ∅
    · rw [ite_eq_left he, he]
      simp
    · rw [ite_eq_right he]
      exact_mod_cast (sum_powerset_neg_one_pow_card_of_nonempty (nonempty_iff_ne_empty.mpr he))
  simp only [siftTerm,preSift,siftIdeals,filter_filter,sum_filter,Finset.mul_sum]
  rw [sum_comm (s:=T.powerset)]
  apply sum_congr rfl
  intro I _
  by_cases hcop : (primorial z).Coprime I.absNorm
  · have h := (congrArg (fun x : ℝ => x*w I) (hper I hcop)).symm
    rw [sum_mul] at h
    refine Eq.trans ?_ (h.trans ?_)
    · split_ifs <;> first | simp only [one_mul,zero_mul]; done | tauto
    · apply sum_congr rfl
      intro S _
      split_ifs <;> first | simp only [mul_zero,zero_mul]; done | tauto
  · simp [hcop]

def smallSets (K : Type) [Field K] [NumberField K] (X z : ℕ) (u B : ℝ) :=
  (pool K X z u).powerset.filter fun S => ((modulus S).absNorm:ℝ) ≤ B

def largeSets (K : Type) [Field K] [NumberField K] (X z : ℕ) (u B : ℝ) :=
  (pool K X z u).powerset.filter fun S => B < ((modulus S).absNorm:ℝ)

theorem separated_sift (W : Finset (Ideal (𝓞 K))) {X : ℕ} (hX : 1 < (X:ℝ))
    (z : ℕ) (u B : ℝ) (w : Ideal (𝓞 K) → ℝ) :
    (∑ I ∈ (siftIdeals W X u).filter (fun I => (primorial z).Coprime I.absNorm), w I) =
      (∑ S ∈ smallSets K X z u B, siftTerm W z w S) +
      (∑ S ∈ largeSets K X z u B, siftTerm W z w S) := by
  rw [exact_sift W hX z u, smallSets, largeSets]
  simpa only [not_le] using (sum_filter_add_sum_filter_not (pool K X z u).powerset
    (fun S => ((modulus S).absNorm:ℝ) ≤ B) (siftTerm W z w)).symm

end
end MaynardTruncated

namespace MaynardTruncated

open Finset NumberField Filter MaynardMaximal MaynardCoefficientMinima MaynardTypeILevel
open MaynardEdgeMass MaynardProductLattice MaynardBadNorm MaynardEdgeDivisibility
open scoped Classical

noncomputable section

variable {K : Type} [Field K] [NumberField K] {n m θ X z : ℕ} {u B b σ τ : ℝ}

def smallModuli (K : Type) [Field K] [NumberField K] (X z : ℕ) (u B : ℝ) :
    Finset (Ideal (𝓞 K)) :=
  (smallSets K X z u B).image modulus

theorem smallModuli_spec {D : Ideal (𝓞 K)} (hD : D ∈ smallModuli K X z u B) :
    D ≠ ⊥ ∧ (primorial z).Coprime D.absNorm ∧ (D.absNorm:ℝ) ≤ B := by
  obtain ⟨S,hS,rfl⟩ := mem_image.mp hD
  obtain ⟨hsub,hbound⟩ := mem_filter.mp hS
  exact ⟨modulus_ne_zero (mem_powerset.mp hsub),modulus_coprime (mem_powerset.mp hsub),hbound⟩

theorem smallModuli_level (hX : 1 ≤ X) (hb : b ≤ (m:ℝ)-σ) :
    smallModuli K X z u ((X:ℝ)^b) ⊆ levelIdeals K m σ X (primorial z) := by
  intro D hD
  obtain ⟨h0,hcop,hN⟩ := smallModuli_spec hD
  apply (mem_levelIdeals K).mpr
  exact ⟨h0,hcop,hN.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hX) hb)⟩

theorem pool_below {P : Ideal (𝓞 K)} (hP : P ∈ pool K X z u) :
    P ≠ ⊥ ∧ P.IsPrime ∧ z < below P ∧ (below P:ℝ) ≤ (X:ℝ)^u := by
  obtain ⟨h0,hpr,hN,hcop⟩ := mem_pool.mp hP
  have hbp := below_prime h0 hpr
  have hd : below P ∣ P.absNorm := Int.absNorm_under_dvd_absNorm P
  have hpos := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr h0)
  refine ⟨h0,hpr,?_,(Nat.cast_le.mpr (Nat.le_of_dvd hpos hd)).trans hN⟩
  by_contra! hh
  exact (Nat.Prime.not_coprime_iff_dvd.mpr
    ⟨below P,hbp,hbp.dvd_primorial_iff.mpr hh,hd⟩) hcop

variable (hn : 0 < n) (hm : m ≤ n) (E : RationalOrder n θ ≃ₐ[ℚ] K)

theorem smallModuli_abs_error (hm0 : 0 < m) (X z : ℕ) (u B : ℝ) :
    (∑ D ∈ smallModuli K X z u B,
      |1 / ((coefficientLattice hn hm E D).toAddSubgroup.index:ℝ) - 1/(D.absNorm:ℝ)|) ≤
    ∑ S ∈ badSubsets (pool K X z u),
      1 / ((coefficientLattice hn hm E (modulus S)).toAddSubgroup.index:ℝ) := by
  classical
  let T := pool K X z u
  let w := fun S : Finset (Ideal (𝓞 K)) =>
    1 / ((coefficientLattice hn hm E (modulus S)).toAddSubgroup.index:ℝ)
  let A := smallSets K X z u B
  have hsub : A ⊆ T.powerset := filter_subset _ _
  have hinj : Set.InjOn modulus (A : Set (Finset (Ideal (𝓞 K)))) :=
    (modulus_injective K X z u).mono hsub
  rw [smallModuli,sum_image hinj]
  have hrow (S) (hS : S ∈ A) :
      |w S - 1 / ((modulus S).absNorm:ℝ)| ≤
        if ¬Squarefree (modulus S).absNorm then w S else 0 := by
    by_cases hs : Squarefree (modulus S).absNorm
    · simp [w,hs,coefficient_index_squarefree hn hm E hm0 _ hs]
    have hne := modulus_ne_zero (mem_powerset.mp (hsub hS))
    have hi := coefficient_index_pos hn hm E hne
    have hq := Nat.le_of_dvd (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hne))
      (coefficient_index_dvd_norm hn hm E (modulus S))
    have hle : 1 / ((modulus S).absNorm:ℝ) ≤ w S :=
      one_div_le_one_div_of_le (Nat.cast_pos.mpr hi) (Nat.cast_le.mpr hq)
    rw [ite_eq_left hs,abs_of_nonneg (sub_nonneg.mpr hle)]
    exact sub_le_self _ (by positivity)
  apply (sum_le_sum hrow).trans
  rw [← sum_filter]
  apply sum_le_sum_of_subset_of_nonneg
  · intro S hS
    exact mem_filter.mpr ⟨hsub (mem_filter.mp hS).1,(mem_filter.mp hS).2⟩
  · intro S _ _
    exact one_div_nonneg.mpr (Nat.cast_nonneg _)

theorem smallModuli_mass_error (hm2 : 2 ≤ m) (hθ : 0 < θ) (hτ : 0 < τ) (u : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ H : ℕ in atTop, ∀ B : ℝ,
      (∑ D ∈ smallModuli K H ⌊(H:ℝ)^τ⌋₊ u B,
        |1 / ((coefficientLattice hn hm E D).toAddSubgroup.index:ℝ) - 1/(D.absNorm:ℝ)|) ≤
          C * (H:ℝ)^(-τ) := by
  obtain ⟨C,hC,h⟩ := bad_weight_saving hn hm E hm2 hθ hτ u
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with H hH
  intro B
  apply (smallModuli_abs_error hn hm E (by omega) H _ u B).trans
  exact hH _ (fun _ hP => pool_below hP)

theorem smallModuli_mass (hm2 : 2 ≤ m) (hθ : 0 < θ) :
    ∃ A : ℝ, 0 < A ∧ ∀ τ b u : ℝ, 0 < τ → τ ≤ b →
      ∀ᶠ H : ℕ in atTop, mass hn hm E (smallModuli K H ⌊(H:ℝ)^τ⌋₊ u ((H:ℝ)^b)) ≤ A*(1+b/τ) := by
  obtain ⟨A,hA,h⟩ := MaynardPreSieve.reciprocal_mass K
  refine ⟨A+1,by positivity,fun τ b u hτ hb => ?_⟩
  obtain ⟨C,_,herr⟩ := smallModuli_mass_error hn hm E hm2 hθ hτ u
  have ht : Tendsto (fun H : ℕ => (H:ℝ)^τ) atTop atTop :=
    (tendsto_rpow_atTop hτ).comp tendsto_natCast_atTop_atTop
  filter_upwards [herr,ht.eventually_ge_atTop 2,ht.eventually_ge_atTop C,eventually_gt_atTop (1:ℕ)]
    with H hE h2 hC hH
  let S := smallModuli K H ⌊(H:ℝ)^τ⌋₊ u ((H:ℝ)^b)
  have hw := h (H:ℝ) τ b (by exact_mod_cast hH) hτ hb h2 S (fun D hD => by
    obtain ⟨h0,hc,hb'⟩ := smallModuli_spec hD
    exact ⟨h0,hb',hc⟩)
  have hle : C*(H:ℝ)^(-τ) ≤ 1 := by
    rw [Real.rpow_neg (Nat.cast_nonneg _),←div_eq_mul_inv]
    exact (div_le_one (by linarith : 0 < (H:ℝ)^τ)).mpr hC
  have hdiff : mass hn hm E S - (∑ D ∈ S, 1/(D.absNorm:ℝ)) ≤ 1 := by
    rw [mass,←sum_sub_distrib]
    exact (le_abs_self _).trans ((abs_sum_le_sum_abs ..).trans ((hE _).trans hle))
  have hb' : 0 ≤ b/τ := div_nonneg (hτ.le.trans hb) hτ.le
  change mass hn hm E S ≤ _
  linarith only [hb',hdiff,hw]

end
end MaynardTruncated

namespace MaynardTruncated

open Finset NumberField MaynardHarman MaynardComparison MaynardPreSieve UniqueFactorizationMonoid
open scoped Classical

noncomputable section

variable {K : Type} [Field K] [NumberField K]

theorem crossing_subset {ι : Type*} (S : Finset ι) (f : ι → ℝ) {B Y : ℝ}
    (hB : 1 ≤ B) (hpos : ∀ i ∈ S, 0 ≤ f i) (hY : ∀ i ∈ S, f i ≤ Y)
    (hprod : B < ∏ i ∈ S, f i) :
    ∃ T ⊆ S, B < ∏ i ∈ T, f i ∧ ∏ i ∈ T, f i ≤ B*Y := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [prod_empty, not_lt.mpr hB] at hprod
  | @insert i S hi ih =>
    have hs : S ⊆ insert i S := subset_insert ..
    by_cases h : B < ∏ j ∈ S, f j
    · obtain ⟨T,ht,h₁,h₂⟩ := ih (fun j hj => hpos j (hs hj)) (fun j hj => hY j (hs hj)) h
      exact ⟨T,ht.trans hs,h₁,h₂⟩
    refine ⟨insert i S,Subset.rfl,hprod,?_⟩
    rw [prod_insert hi,mul_comm]
    exact mul_le_mul (le_of_not_gt h) (hY i (mem_insert_self ..))
      (hpos i (mem_insert_self ..)) (zero_le_one.trans hB)

def largeCoefficient (X z : ℕ) (u B : ℝ) (I : Ideal (𝓞 K)) : ℝ :=
  if (primorial z).Coprime I.absNorm then
    ∑ S ∈ (largeSets K X z u B).filter (fun S => modulus S ∣ I), (-1:ℝ)^S.card
  else 0

theorem weighted_large_sum (W : Finset (Ideal (𝓞 K))) (X z : ℕ) (u B : ℝ)
    (w : Ideal (𝓞 K) → ℝ) :
    (∑ S ∈ largeSets K X z u B, siftTerm W z w S) =
      ∑ I ∈ W, largeCoefficient X z u B I * w I := by
  classical
  simp only [siftTerm,preSift,sum_filter,Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun I _ => ?_
  by_cases hc : (primorial z).Coprime I.absNorm
  · rw [largeCoefficient,ite_eq_left hc,sum_filter,sum_mul]
    apply sum_congr rfl
    intro S _
    by_cases hd : modulus S ∣ I
    · rw [ite_eq_left ⟨hc,hd⟩,ite_eq_left hd]
    · rw [ite_eq_right (fun h => hd h.2),ite_eq_right hd,mul_zero,zero_mul]
  · simp [largeCoefficient,hc]

theorem large_support {n k X z : ℕ} {ε : ℝ} (hε : buffer n ε)
    (hx : 1 < (X:ℝ)) {I : Ideal (𝓞 K)}
    (hw : largeCoefficient X z (lowerCut n k ε) ((X:ℝ)^((k:ℝ)+2*ε)) I ≠ 0) :
    (primorial z).Coprime I.absNorm ∧
      ∃ D : Ideal (𝓞 K), D ∣ I ∧ (X:ℝ)^((k:ℝ)+2*ε) < D.absNorm ∧
        (D.absNorm:ℝ) ≤ (X:ℝ)^((n:ℝ)-2*k-2*ε) := by
  classical
  let B := (X:ℝ)^((k:ℝ)+2*ε)
  have hc : (primorial z).Coprime I.absNorm := by
    by_contra hh
    exact hw (ite_eq_right hh)
  refine ⟨hc,?_⟩
  rw [largeCoefficient,ite_eq_left hc] at hw
  obtain ⟨S,hS,_⟩ := exists_ne_zero_of_sum_ne_zero hw
  obtain ⟨hS,hd⟩ := mem_filter.mp hS
  obtain ⟨hsub,hlarge⟩ := mem_filter.mp hS
  have hs := mem_powerset.mp hsub
  have hB : 1 ≤ B := Real.one_le_rpow hx.le (by linarith [hε.1,Nat.cast_nonneg (α:=ℝ) k])
  rw [modulus,map_prod,Nat.cast_prod] at hlarge
  obtain ⟨T,ht,h₁,h₂⟩ := crossing_subset S (fun P => (P.absNorm:ℝ)) hB
    (fun _ _ => Nat.cast_nonneg _) (fun _ h => (mem_pool.mp (hs h)).2.2.1) hlarge
  have hd' : modulus T ∣ I := (modulus_dvd_iff (ht.trans hs) I).mpr
    (fun _ h => (modulus_dvd_iff hs I).mp hd _ (ht h))
  refine ⟨modulus T,hd',?_,?_⟩
  · rwa [modulus,map_prod,Nat.cast_prod]
  · rw [modulus,map_prod,Nat.cast_prod]
    refine h₂.trans_eq ?_
    unfold B lowerCut
    rw [← Real.rpow_add (zero_lt_one.trans hx)]
    congr 1
    ring

theorem large_abs_le {X z : ℕ} {u B : ℝ} {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) :
    |largeCoefficient X z u B I| ≤ (2:ℝ)^(normalizedFactors I).card := by
  classical
  rw [largeCoefficient]
  split
  · let T := (largeSets K X z u B).filter (fun S => modulus S ∣ I)
    have hs : T ⊆ (normalizedFactors I).toFinset.powerset := by
      intro S hS
      obtain ⟨hS,hd⟩ := mem_filter.mp hS
      have hp := mem_powerset.mp (mem_filter.mp hS).1
      exact mem_powerset.mpr fun P h => Multiset.mem_toFinset.mpr
        ((mem_normalizedFactors_iff hI).mpr ⟨prime_of_pool (hp h),(modulus_dvd_iff hp I).mp hd P h⟩)
    calc
      _ ≤ ∑ S ∈ T, |(-1:ℝ)^S.card| := abs_sum_le_sum_abs ..
      _ = (T.card:ℝ) := by simp
      _ ≤ _ := by
        have h := card_le_card hs
        rw [card_powerset] at h
        exact_mod_cast h.trans (Nat.pow_le_pow_right (by decide : 0<2) (Multiset.toFinset_card_le _))
  · rw [abs_zero]; positivity

theorem factors_card_bound (K : Type) [Field K] [NumberField K] {n X : ℕ} {τ a c : ℝ}
    (hx : 1 < (X:ℝ)) (hτ : 0<τ) (ha : 0<a) (hac : a<c) (hc : c ≤ X)
    {I : Ideal (𝓞 K)} (hi : I ∈ window K n a c X)
    (hcop : (primorial ⌊(X:ℝ)^τ⌋₊).Coprime I.absNorm) :
    (normalizedFactors I).card ≤ ⌊((n:ℝ)+1)/τ⌋₊ := by
  have h0 : I ≠ ⊥ := (CMGold.mem_idealBall.mp (mem_sdiff.mp hi).1).1
  have hlog := Real.log_pos hx
  have hsum := ideal_exponents_sum (X:ℝ) h0
  have hbound : exponent X I.absNorm ≤ (n:ℝ)+1 := by
    have hu := ((mem_window K n ha.le (ha.trans hac).le X I).mp hi).2
    have hpos : 0 < (I.absNorm:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr h0))
    have hpow := hu.trans (mul_le_mul_of_nonneg_right hc (pow_nonneg (zero_lt_one.trans hx).le n))
    rw [exponent,div_le_iff₀ hlog]
    refine (Real.log_le_log hpos hpow).trans_eq ?_
    rw [Real.log_mul (zero_lt_one.trans hx).ne' (pow_pos (zero_lt_one.trans hx) n).ne', Real.log_pow]
    ring
  have hall : ∀ x ∈ (idealNormFactors I).map (exponent X), τ ≤ x := by
    intro x h
    obtain ⟨d,hd,rfl⟩ := Multiset.mem_map.mp h
    obtain ⟨P,hP,hpr,hdiv,rfl⟩ := (mem_idealNormFactors h0).mp hd
    have hgt := rough_of_norm_coprime K (by positivity) hcop (Ideal.prime_of_isPrime hP hpr) hdiv
    have hl := Real.log_le_log (Real.rpow_pos_of_pos (zero_lt_one.trans hx) τ) hgt.le
    rw [Real.log_rpow (zero_lt_one.trans hx)] at hl
    exact (le_div_iff₀ hlog).mpr hl
  have hcard := (Multiset.card_nsmul_le_sum hall).trans (hsum.trans_le hbound)
  simp only [nsmul_eq_mul,idealNormFactors,Multiset.card_map] at hcard
  exact Nat.le_floor ((le_div_iff₀ hτ).mpr hcard)

end
end MaynardTruncated
