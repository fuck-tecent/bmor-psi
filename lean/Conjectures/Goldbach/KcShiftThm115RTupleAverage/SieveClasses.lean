import Conjectures.Goldbach.KcShiftThm115RTupleAverage.LocalRoots

open Finset

namespace KcShiftTuple

private def polynomialValue {r : ℕ} (N : ℤ) (a : Fin r → ℕ) {R : Type*} [CommRing R] (x : R) : R :=
  ∏ i, ((a i : R) * x + N)

private theorem map_polynomialValue {r : ℕ} (N : ℤ) (a : Fin r → ℕ)
    {R T : Type*} [CommRing R] [CommRing T] (f : R →+* T) (x : R) :
    f (polynomialValue N a x) = polynomialValue N a (f x) := by
  simp [polynomialValue]

private def RootClass {r : ℕ} (N : ℤ) (a : Fin r → ℕ) (d : ℕ) :=
  {x : ZMod d // IsUnit x ∧ polynomialValue N a x = 0}

private def crt {r m n : ℕ} (N : ℤ) (a : Fin r → ℕ) (hmn : m.Coprime n) :
    RootClass N a (m * n) ≃ RootClass N a m × RootClass N a n := by
  let e := ZMod.chineseRemainder hmn
  apply (Equiv.subtypeEquiv e.toEquiv ?_).trans Equiv.subtypeProdEquivProd
  intro x
  change IsUnit x ∧ polynomialValue N a x = 0 ↔
    (IsUnit (e x).1 ∧ polynomialValue N a (e x).1 = 0) ∧
    (IsUnit (e x).2 ∧ polynomialValue N a (e x).2 = 0)
  have hunit : IsUnit x ↔ IsUnit (e x).1 ∧ IsUnit (e x).2 := by
    rw [← Prod.isUnit_iff]
    exact ⟨fun h => h.map e.toMonoidHom, fun h => by simpa using h.map e.symm.toMonoidHom⟩
  have he : polynomialValue N a x = 0 ↔
      polynomialValue N a (e x).1 = 0 ∧ polynomialValue N a (e x).2 = 0 := by
    rw [← e.injective.eq_iff, map_zero]
    have hpoly : e (polynomialValue N a x) = polynomialValue N a (e x) :=
      map_polynomialValue N a e.toRingHom x
    rw [hpoly]
    have hf := map_polynomialValue N a (RingHom.fst (ZMod m) (ZMod n)) (e x)
    have hs := map_polynomialValue N a (RingHom.snd (ZMod m) (ZMod n)) (e x)
    change (polynomialValue N a (e x)).1 = _ at hf
    change (polynomialValue N a (e x)).2 = _ at hs
    rw [Prod.ext_iff, hf, hs]
    rfl
  tauto

private theorem card_classes {r d : ℕ} (N : ℤ) (a : Fin r → ℕ) [NeZero d] :
    Nat.card (RootClass N a d) = (roots N a d).card := by
  classical
  have memRoots (n : ℕ) : n ∈ roots N a d ↔ n < d ∧ Nat.Coprime n d ∧
      (∏ i : Fin r, ((a i : ℤ) * (n : ℤ) + N)) % (d : ℤ) = 0 := by
    simp [roots]
  let rep : RootClass N a d ≃ ↥(roots N a d) :=
    { toFun := fun x => ⟨x.1.val, by
        refine (memRoots _).mpr ⟨x.1.val_lt, ?_, ?_⟩
        · apply (ZMod.isUnit_iff_coprime _ _).mp
          rw [ZMod.natCast_zmod_val]
          exact x.2.1
        · apply Int.emod_eq_zero_of_dvd
          apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
          push_cast
          simpa only [ZMod.natCast_zmod_val, polynomialValue] using x.2.2⟩
      invFun := fun u => ⟨(u.1 : ZMod d), by
        obtain ⟨_, hc, hmod⟩ := (memRoots _).mp u.2
        refine ⟨(ZMod.isUnit_iff_coprime _ _).mpr hc, ?_⟩
        have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mpr (Int.dvd_of_emod_eq_zero hmod)
        push_cast at h
        exact h⟩
      left_inv := fun x => Subtype.ext (ZMod.natCast_zmod_val _)
      right_inv := fun u => Subtype.ext (ZMod.val_natCast_of_lt ((memRoots _).mp u.2).1) }
  rw [Nat.card_congr rep, Nat.card_eq_fintype_card, Fintype.card_coe]

/-- The number of reduced root classes is multiplicative on coprime moduli. -/
theorem card_roots_mul {r m n : ℕ} (N : ℤ) (a : Fin r → ℕ) (hm : m ≠ 0)
    (hn : n ≠ 0) (hmn : m.Coprime n) :
    (roots N a (m * n)).card = (roots N a m).card * (roots N a n).card := by
  have : NeZero m := ⟨hm⟩
  have : NeZero n := ⟨hn⟩
  rw [← card_classes, Nat.card_congr (crt N a hmn), Nat.card_prod, card_classes, card_classes]

/-- The squarefree sieve modulus in Lemma 15.2 has exactly the product of the
local reduced root counts. -/
theorem card_roots_squarefree {r d : ℕ} (N : ℤ) (a : Fin r → ℕ) (hd : Squarefree d) :
    (roots N a d).card = ∏ p ∈ d.primeFactors, (roots N a p).card := by
  classical
  have hprod (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
      (roots N a (∏ p ∈ s, p)).card = ∏ p ∈ s, (roots N a p).card := by
    induction s using Finset.induction_on with
    | empty => simp [roots]
    | @insert p s hps ih =>
      have hp := hs p (mem_insert_self p s)
      have hsp : ∀ q ∈ s, q.Prime := fun q h => hs q (mem_insert_of_mem h)
      have hcop := Nat.Coprime.prod_right (fun q (hq : q ∈ s) =>
        (Nat.coprime_primes hp (hsp q hq)).mpr (fun he => hps (he ▸ hq)))
      rw [prod_insert hps, prod_insert hps, card_roots_mul N a hp.ne_zero
        (Finset.prod_ne_zero_iff.mpr fun q h => (hsp q h).ne_zero) hcop, ih hsp]
  simpa only [Nat.prod_primeFactors_of_squarefree hd] using
    hprod d.primeFactors (fun _ h => Nat.prime_of_mem_primeFactors h)

end KcShiftTuple
