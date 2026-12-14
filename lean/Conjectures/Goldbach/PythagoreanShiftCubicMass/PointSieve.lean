import Conjectures.Goldbach.KcShiftThm115RTupleAverage.SelbergNormalizer
import Conjectures.Goldbach.KcShiftThm115RTupleAverage.TupleDiscriminant
import Conjectures.Goldbach.CentralSieveUpper

/-!
# The interval sieve for a product of shifted linear forms

Adapted from the Apache-2.0 licensed Goldbach Proofs repository, revision
b7a38dcd7963b0841cdf18d5c0752a1ca729963d, under
Conjectures.Goldbach.KcShiftThm115RTupleAverage.
The residue lemmas are from SelbergResidues.lean, and the upper bound
is from TupleSelberg.lean. This variant works directly with reduced roots
modulo a prime and omits the general Brun and progression estimates.
The auxiliary declarations live in a separate namespace.
-/

open Finset KcShiftTuple

namespace ShiftCube.PointSieve

def sieveValue {r : ℕ} (N : ℤ) (a : Fin r → ℕ) {R : Type*} [CommRing R] (x : R) : R :=
  x * ∏ i, ((a i : R) * x + N)

noncomputable def sieveRootCount {r : ℕ} (N : ℤ) (a : Fin r → ℕ) (d : ℕ) : ℕ :=
  Nat.card {x : ZMod d // sieveValue N a x = 0}

private theorem root_set_card {r d : ℕ} [NeZero d] (N : ℤ) (a : Fin r → ℕ) :
    (univ.filter (fun x : ZMod d => sieveValue N a x = 0)).card = sieveRootCount N a d := by
  classical
  simp [sieveRootCount, Nat.card_eq_fintype_card, Fintype.card_subtype]

private theorem map_sieve {r : ℕ} (N : ℤ) (a : Fin r → ℕ) {R S : Type*}
    [CommRing R] [CommRing S] (f : R →+* S) (x : R) :
    f (sieveValue N a x) = sieveValue N a (f x) := by simp [sieveValue]

private theorem sieve_count_mul {r m n : ℕ} (N : ℤ) (a : Fin r → ℕ) (h : m.Coprime n) :
    sieveRootCount N a (m*n) = sieveRootCount N a m * sieveRootCount N a n := by
  let e := ZMod.chineseRemainder h
  have he (x : ZMod (m*n)) : e (sieveValue N a x) = sieveValue N a (e x) := by
    simp [sieveValue]
  have hfst (x : ZMod m × ZMod n) : (sieveValue N a x).1 = sieveValue N a x.1 := by
    exact map_sieve N a (RingHom.fst (ZMod m) (ZMod n)) x
  have hsnd (x : ZMod m × ZMod n) : (sieveValue N a x).2 = sieveValue N a x.2 := by
    exact map_sieve N a (RingHom.snd (ZMod m) (ZMod n)) x
  let rep : {x : ZMod (m*n) // sieveValue N a x = 0} ≃
      {x : ZMod m // sieveValue N a x = 0} × {x : ZMod n // sieveValue N a x = 0} :=
    (Equiv.subtypeEquiv e.toEquiv (fun x => by
      change sieveValue N a x = 0 ↔ sieveValue N a (e x).1 = 0 ∧ sieveValue N a (e x).2 = 0
      rw [← e.injective.eq_iff, map_zero, he, Prod.ext_iff, hfst, hsnd]; rfl)).trans
      Equiv.subtypeProdEquivProd
  exact (Nat.card_congr rep).trans (Nat.card_prod _ _)

theorem sieve_count_prime {r p : ℕ} (N : ℤ) (a : Fin r → ℕ) (hp : p.Prime) :
    sieveRootCount N a p = (roots N a p).card + 1 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let S := (roots N a p).image (fun u : ℕ => (u : ZMod p))
  have hmem (u : ℕ) (hu : u < p) : u ∈ roots N a p ↔ (u : ZMod p) ≠ 0 ∧
      (∏ i, ((a i : ZMod p)*(u : ZMod p)+N)) = 0 := by
    simp only [roots, mem_filter, mem_range, hu, true_and]
    rw [← ZMod.isUnit_iff_coprime, isUnit_iff_ne_zero, ← Int.dvd_iff_emod_eq_zero,
      ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rfl
  have hlt {u : ℕ} (h : u ∈ roots N a p) : u < p := by
    simp only [roots, mem_filter, mem_range] at h; exact h.1
  have hroot (x : ZMod p) : x ∈ S ↔ x ≠ 0 ∧ (∏ i, ((a i : ZMod p)*x+N)) = 0 := by
    constructor
    · rintro hx
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
      exact (hmem _ (hlt hu)).mp hu
    · intro hx
      refine mem_image.mpr ⟨x.val,(hmem _ x.val_lt).mpr ?_,ZMod.natCast_zmod_val x⟩
      simpa using hx
  have hz : (0 : ZMod p) ∉ S := fun h => ((hroot _).mp h).1 rfl
  rw [← root_set_card]
  have hset : univ.filter (fun x : ZMod p => sieveValue N a x = 0) = insert 0 S := by
    ext x
    simp only [mem_filter,mem_univ,true_and,mem_insert,hroot,sieveValue,mul_eq_zero]
    tauto
  rw [hset,card_insert_of_notMem hz]
  congr 1
  apply card_image_iff.mpr
  intro u hu v hv h
  have hval := congrArg ZMod.val h
  rwa [ZMod.val_natCast_of_lt (hlt hu),
    ZMod.val_natCast_of_lt (hlt hv)] at hval

theorem sieve_count_squarefree {r d : ℕ} (N : ℤ) (a : Fin r → ℕ) (hd : Squarefree d) :
    sieveRootCount N a d = ∏ p ∈ d.primeFactors, ((roots N a p).card + 1) := by
  have h (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
      sieveRootCount N a (∏ p ∈ s, p) = ∏ p ∈ s, ((roots N a p).card + 1) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [prod_empty]
      rw [← root_set_card]
      rw [filter_true_of_mem (fun x _ => Subsingleton.elim _ _)]
      simp
    | @insert p s hps ih =>
      have hpr := hs p (mem_insert_self p s)
      have hrest := fun q (hq : q ∈ s) => hs q (mem_insert_of_mem hq)
      have hcop := Nat.Coprime.prod_right (fun q (hq : q ∈ s) =>
        (Nat.coprime_primes hpr (hrest q hq)).mpr (fun h => hps (h ▸ hq)))
      rw [prod_insert hps,prod_insert hps,sieve_count_mul N a hcop,sieve_count_prime N a hpr,ih hrest]
  simpa only [Nat.prod_primeFactors_of_squarefree hd] using
    h d.primeFactors (fun _ hp => Nat.prime_of_mem_primeFactors hp)

set_option maxHeartbeats 1000000 in
/-- The congruence counting error on any integer interval for the polynomial
q times the product of all shifted forms is at most one per root. -/
theorem tuple_interval_remainder {r d : ℕ} [NeZero d] (N : ℤ) (a : Fin r → ℕ) (l X : ℕ) :
    |(((Ico l (l+X)).filter (fun n : ℕ => d ∣ (sieveValue N a (n : ℤ)).natAbs)).card : ℝ) -
      (X : ℝ) * sieveRootCount N a d / d| ≤ sieveRootCount N a d := by
  classical
  have hd (n : ℕ) : d ∣ (sieveValue N a (n : ℤ)).natAbs ↔ sieveValue N a (n : ZMod d) = 0 := by
    rw [← Int.ofNat_dvd_left, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [sieveValue]
  have h := OAI.Problem337.zmod_predicate_Ico_discrepancy d (fun x : ZMod d => sieveValue N a x = 0) l X
  rw [root_set_card N a] at h
  simpa only [hd] using h

open BuchstabSwitching OAI.Problem337

/-- A Selberg upper sieve on the actual integer cofactors, valid for any
set of good primes. The elementary progression errors cost at most ξ^8. -/
theorem tuple_selberg {r : ℕ} (N : ℤ) (a : Fin r → ℕ) (l X : ℕ)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ r+1 < p ∧ ¬p ∣ tupleDiscriminant N a)
    {ξ : ℕ} (hξ : 1 < ξ) (hm : 2 * ∑ p ∈ P, (((r : ℝ)+1)/p) * Real.log p ≤ Real.log ξ) :
    (((Ico l (l+X)).filter fun n : ℕ => ∀ p ∈ P, ¬p ∣ (sieveValue N a (n : ℤ)).natAbs).card : ℝ) ≤
      2 * X * (∏ p ∈ P, (1-((r : ℝ)+1)/p)) + (ξ : ℝ)^8 := by
  classical
  let V := Ico l (l+X)
  let f := fun n : ℕ => (sieveValue N a (n : ℤ)).natAbs
  let I := V.image f
  let W := PrimePairSieve.fiberWeight V f
  let g := fun p : ℕ => ((r : ℝ)+1)/p
  have hpr (p : ℕ) (hp : p ∈ P) := (hP p hp).1
  have hg (p : ℕ) (hp : p ∈ P) : 0 < g p ∧ g p < 1 := by
    have hpos : 0 < (p : ℝ) := by exact_mod_cast (hpr _ hp).pos
    exact ⟨div_pos (by positivity) hpos,(div_lt_one hpos).mpr (by exact_mod_cast (hP _ hp).2.1)⟩
  have hmass : sieveMass I W = X := by
    have h := PrimePairSieve.sum_fiberWeight_indicator V f (fun _ => True)
    simpa [sieveMass,I,W,V] using h
  have hc : sieveCount I W P = ((V.filter (fun n => ∀ p ∈ P, ¬p ∣ f n)).card : ℝ) := by
    simpa only [sieveCount,sum_filter] using PrimePairSieve.sum_fiberWeight_indicator V f
      (fun n => ∀ p ∈ P, ¬p ∣ n)
  have hS := selberg_optimal_upper_bound I P W g ξ hpr hg
    (fun n _ => PrimePairSieve.fiberWeight_nonneg _ _ n) hξ.le
  rw [hmass,hc] at hS
  have hden := selberg_normalizer_lower hpr g hg hξ hm
  let Z := ∏ p ∈ P, (1-g p)
  have hZ : 0 < Z := prod_pos (fun p hp => sub_pos.mpr (hg p hp).2)
  rw [prod_inv_distrib] at hden
  change Z⁻¹ ≤ 2 * selbergJ g P ξ at hden
  have hj : 0 < selbergJ g P ξ := zero_lt_one.trans_le (selbergJ_pos hpr hg hξ.le)
  have hmain : (X : ℝ) / selbergJ g P ξ ≤ 2*X*Z := by
    have h := (inv_le_iff_one_le_mul₀ hZ).mp hden
    rw [div_le_iff₀ hj]
    nlinarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg X)]
  have hrem (d : ℕ) (hd : d ∈ D_xi P (ξ^2)) : |sieveRem I W (gProd g) d| ≤ d := by
    have ds := squarefree_of_mem_D_xi hpr hd
    have : NeZero d := ⟨ds.ne_zero⟩
    have hs := primeFactors_subset_of_mem_D_xi hpr hd
    have heq : gProd g d = (sieveRootCount N a d : ℝ) / d := by
      rw [sieve_count_squarefree N a ds,Nat.cast_prod]
      unfold gProd
      rw [show (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) by rw [← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree ds],
        ← prod_div_distrib]
      apply prod_congr rfl
      intro p hp
      rw [roots_off_discriminant (hpr p (hs hp)) N a (hP p (hs hp)).2.2,Nat.cast_add_one]
    have hdv : sieveDivMass I W d = ((V.filter (fun n => d ∣ f n)).card : ℝ) := by
      simpa only [sieveDivMass,sum_filter] using PrimePairSieve.sum_fiberWeight_indicator V f (fun n => d ∣ n)
    rw [sieveRem,hmass,hdv,heq]
    have hb := tuple_interval_remainder (d := d) N a l X
    have hn : sieveRootCount N a d ≤ d := by
      dsimp [sieveRootCount]
      exact (Nat.card_le_card_of_injective _ Subtype.val_injective).trans_eq (Nat.card_zmod _)
    convert hb.trans (by exact_mod_cast hn : (sieveRootCount N a d : ℝ) ≤ d) using 2
    ring
  have hweight (d : ℕ) (hd : d ∈ D_xi P (ξ^2)) : (3 : ℝ)^d.primeFactors.card ≤ (d : ℝ)^2 := by
    have hs := squarefree_of_mem_D_xi hpr hd
    conv_rhs => rw [← Nat.prod_primeFactors_of_squarefree hs]
    push_cast
    rw [← prod_pow]
    calc (3 : ℝ)^d.primeFactors.card = ∏ _p ∈ d.primeFactors, (3 : ℝ) := (prod_const _).symm
         _ ≤ _ := prod_le_prod₀ (by intros; positivity) (fun p h => by
                    have hp : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors h).two_le
                    nlinarith)
  have hsub : D_xi P (ξ^2) ⊆ Icc 1 (ξ^2) := fun d hd => mem_Icc.mpr
    ⟨pos_of_mem_D_xi hpr hd, (mem_D_xi_iff P _ d).mp hd |>.2⟩
  have herr : (∑ d ∈ D_xi P (ξ^2), (3 : ℝ)^d.primeFactors.card * |sieveRem I W (gProd g) d|) ≤ (ξ : ℝ)^8 := calc
    _ ≤ ∑ _d ∈ D_xi P (ξ^2), ((ξ : ℝ)^2)^3 := by
      apply sum_le_sum
      intro d hd
      have hb : (d : ℝ) ≤ (ξ : ℝ)^2 := by exact_mod_cast (mem_Icc.mp (hsub hd)).2
      calc _ ≤ (d : ℝ)^2 * d := mul_le_mul (hweight d hd) (hrem d hd) (abs_nonneg _) (by positivity)
           _ = (d : ℝ)^3 := by ring
           _ ≤ _ := pow_le_pow_left₀ (by positivity) hb _
    _ ≤ ((ξ : ℝ)^2)*(((ξ : ℝ)^2)^3) := by
      rw [sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have hc' := card_le_card hsub
      simpa using (show ((D_xi P (ξ^2)).card : ℝ) ≤ ((Icc 1 (ξ^2)).card : ℝ) by exact_mod_cast hc')
    _ = _ := by ring
  exact hS.trans (add_le_add hmain herr)

end ShiftCube.PointSieve
