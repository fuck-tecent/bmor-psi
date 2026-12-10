import Conjectures.Goldbach.KcShiftThm115RTupleAverage.Brun
import Conjectures.Goldbach.KcShiftThm115RTupleAverage.TupleDiscriminant
import Conjectures.Goldbach.CentralSieveUpper

open Finset

namespace KcShiftTuple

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
    rw [← Nat.mod_eq_of_lt hu (a := u)] 
    rw [mem_roots_mod hp.pos]
    simp only [Nat.mod_eq_of_lt hu]
    rw [← ZMod.isUnit_iff_coprime, isUnit_iff_ne_zero, ← Int.ofNat_dvd_left,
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

end KcShiftTuple
