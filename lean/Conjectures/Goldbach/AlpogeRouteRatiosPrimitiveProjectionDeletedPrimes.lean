import Mathlib
open Finset
open scoped Classical

namespace DeletedPrimeProjection

noncomputable def K (q m n : ℕ) : ℂ := if hq : q = 0 then 0 else
  letI : NeZero q := ⟨hq⟩
  ∑ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
    χ (-1 : ZMod q) * χ (m : ZMod q) * (star χ) (n : ZMod q)

/- The conductor partition below adapts the primitive orthogonality argument in
AlpogeRoutePostGrhPrimitiveMixedProjection/Proof.lean from the Goldbach project,
under Apache-2.0. Applying it before Möbius inversion gives the divisor sum. -/
theorem clean {q : ℕ} [NeZero q] (m n : ℕ) (hcop : (m*n).Coprime q) :
    (∑ d ∈ q.divisors, K d m n) = if q ∣ m+n then (q.totient:ℂ) else 0 := by
  classical
  have hm := (Nat.coprime_mul_iff_left.mp hcop).1
  have hn := (Nat.coprime_mul_iff_left.mp hcop).2
  let u : ∀ d : ℕ, d ∣ q → (ZMod d)ˣ := fun d hd =>
    (-1 : (ZMod d)ˣ) * ZMod.unitOfCoprime m (hm.coprime_dvd_right hd) *
      (ZMod.unitOfCoprime n (hn.coprime_dvd_right hd))⁻¹
  have hu_map : ∀ {c d : ℕ} (hcd : c ∣ d) (hd : d ∣ q),
      ZMod.unitsMap hcd (u d hd) = u c (hcd.trans hd) := by
    intro c d hcd hd
    have h1 : ZMod.unitsMap hcd (-1 : (ZMod d)ˣ) = (-1 : (ZMod c)ˣ) := by
      apply Units.ext
      rw [ZMod.unitsMap_val, Units.val_neg, Units.val_one, Units.val_neg, Units.val_one]
      have hm1 := map_neg (ZMod.castHom hcd (ZMod c)) (1 : ZMod d)
      rw [map_one] at hm1
      simpa [ZMod.castHom_apply] using hm1
    have h2 : ZMod.unitsMap hcd (ZMod.unitOfCoprime m (hm.coprime_dvd_right hd)) =
        ZMod.unitOfCoprime m (hm.coprime_dvd_right (hcd.trans hd)) := by
      apply Units.ext
      rw [ZMod.unitsMap_val, ZMod.coe_unitOfCoprime, ZMod.coe_unitOfCoprime, ZMod.cast_natCast hcd]
    have h3 : ZMod.unitsMap hcd (ZMod.unitOfCoprime n (hn.coprime_dvd_right hd)) =
        ZMod.unitOfCoprime n (hn.coprime_dvd_right (hcd.trans hd)) := by
      apply Units.ext
      rw [ZMod.unitsMap_val, ZMod.coe_unitOfCoprime, ZMod.coe_unitOfCoprime, ZMod.cast_natCast hcd]
    simp only [u, map_mul, map_inv, h1, h2, h3]
  have hu_eval : ∀ {d : ℕ} (hd : d ∣ q) (χ : DirichletCharacter ℂ d),
      χ (-1 : ZMod d) * χ (m : ZMod d) * (χ⁻¹) (n : ZMod d) = χ (u d hd : ZMod d) := by
    intro d hd χ
    have hn_unit : IsUnit (n : ZMod d) := (ZMod.isUnit_iff_coprime n d).mpr (hn.coprime_dvd_right hd)
    have hinv : (χ⁻¹) (n : ZMod d) =
        χ (((ZMod.unitOfCoprime n (hn.coprime_dvd_right hd))⁻¹ : (ZMod d)ˣ) : ZMod d) := by
      have hcoe : (n : ZMod d) = (ZMod.unitOfCoprime n (hn.coprime_dvd_right hd) : ZMod d) := by
        rw [ZMod.coe_unitOfCoprime]
      rw [hcoe, MulChar.inv_apply, Ring.inverse_unit]
    rw [hinv, show (m : ZMod d) = (ZMod.unitOfCoprime m (hm.coprime_dvd_right hd) : ZMod d) from
      (ZMod.coe_unitOfCoprime _ _).symm,
      show (-1 : ZMod d) = ((-1 : (ZMod d)ˣ) : ZMod d) by simp,
      ← map_mul, ← map_mul]
    rfl
  have hu_one_iff : ∀ {d : ℕ} (hd : d ∣ q), ((u d hd : ZMod d) = 1) ↔ d ∣ m + n := by
    intro d hd
    set un : (ZMod d)ˣ := ZMod.unitOfCoprime n (hn.coprime_dvd_right hd)
    have hun_val : (un : ZMod d) = (n : ZMod d) := ZMod.coe_unitOfCoprime _ _
    have hu_val : (u d hd : ZMod d) = (-(m : ZMod d)) * (un⁻¹ : (ZMod d)ˣ) := by
      simp [u, un, ZMod.coe_unitOfCoprime]
    rw [hu_val]
    constructor
    · intro h
      have hmul := congrArg (fun x : ZMod d => x * (un : ZMod d)) h
      rw [mul_assoc, Units.inv_mul, mul_one, one_mul, hun_val] at hmul
      have hsum : ((m + n : ℕ) : ZMod d) = 0 := by
        rw [Nat.cast_add, ← hmul, add_neg_cancel]
      exact (ZMod.natCast_eq_zero_iff (m + n) d).mp hsum
    · intro hdvd
      have hsum : ((m + n : ℕ) : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff (m + n) d).mpr hdvd
      have hmn : -(m : ZMod d) = (n : ZMod d) := by
        rw [Nat.cast_add] at hsum
        linear_combination -hsum
      rw [hmn, ← hun_val, Units.mul_inv]
  let f : ℕ → ℂ := fun d =>
    if hd : d ∣ q then
      ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ.IsPrimitive),
        χ (u d hd : ZMod d)
    else 0
  let g : ℕ → ℂ := fun d =>
    if hd : d ∣ q then
      ∑ χ : DirichletCharacter ℂ d, χ (u d hd : ZMod d)
    else 0
  have hsum_fg : ∀ d > 0, d ∈ {k : ℕ | k ∣ q} → ∑ c ∈ d.divisors, f c = g d := by
    intro d _ hd
    change d ∣ q at hd
    have : NeZero d := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne q) hd⟩
    simp only [g, dite_eq_left hd]
    have hpart :
        (∑ χ : DirichletCharacter ℂ d, χ (u d hd : ZMod d)) =
          ∑ c ∈ d.divisors, ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ.conductor = c),
            χ (u d hd : ZMod d) := by
      symm
      exact Finset.sum_fiberwise_of_maps_to
        (fun χ _ => Nat.mem_divisors.mpr ⟨DirichletCharacter.conductor_dvd_level χ, NeZero.ne d⟩) _
    rw [hpart]
    apply Finset.sum_congr rfl
    intro c hc_mem
    have hcd : c ∣ d := (Nat.mem_divisors.mp hc_mem).1
    have hc : c ∣ q := hcd.trans hd
    have : NeZero c := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne d) hcd⟩
    simp only [f, dite_eq_left hc]
    refine Finset.sum_bij (fun ψ _ => DirichletCharacter.changeLevel hcd ψ) ?_ ?_ ?_ ?_
    · intro ψ hψ
      have hprim : ψ.IsPrimitive := (Finset.mem_filter.mp hψ).2
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [DirichletCharacter.conductor_changeLevel ψ hcd]
      exact hprim
    · intro ψ₁ _ ψ₂ _ heq
      exact DirichletCharacter.changeLevel_injective hcd heq
    · intro χ hχ
      have hcon : χ.conductor = c := (Finset.mem_filter.mp hχ).2
      have hcc : χ.conductor ∣ c := dvd_of_eq hcon
      let ψ : DirichletCharacter ℂ c := DirichletCharacter.changeLevel hcc χ.primitiveCharacter
      refine ⟨ψ, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        show ψ.conductor = c
        rw [DirichletCharacter.conductor_changeLevel χ.primitiveCharacter hcc]
        have hp := χ.primitiveCharacter_isPrimitive
        rw [DirichletCharacter.isPrimitive_def] at hp
        rw [hp, hcon]
      · dsimp only [ψ]
        rw [← DirichletCharacter.changeLevel_trans χ.primitiveCharacter hcc hcd]
        exact χ.changeLevel_primitiveCharacter
    · intro ψ _
      rw [DirichletCharacter.changeLevel_eq_cast_of_dvd ψ hcd (u d hd),
        ← ZMod.unitsMap_val hcd (u d hd), hu_map hcd hd]
  have he := hsum_fg q (Nat.pos_of_ne_zero (NeZero.ne q)) (dvd_refl q)
  calc
    _ = ∑ c ∈ q.divisors, f c := by
      apply sum_congr rfl
      intro c hc
      obtain ⟨hcq,_⟩ := Nat.mem_divisors.mp hc
      have hc0 := ne_zero_of_dvd_ne_zero (NeZero.ne q) hcq
      simp only [K, dite_eq_right hc0, f, dite_eq_left hcq, MulChar.star_eq_inv]
      apply sum_congr rfl
      intro χ _
      exact hu_eval hcq χ
    _ = g q := he
    _ = _ := by simp only [g, dite_eq_left (dvd_refl q), DirichletCharacter.sum_characters_eq ℂ,hu_one_iff]

def strip (N h : ℕ) := ∏ p ∈ N.primeFactors.filter (fun p => ¬ p ∣ h), p^(N.factorization p)

theorem strip_dvd {N : ℕ} (hN : N ≠ 0) (h : ℕ) : strip N h ∣ N := by
  conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hN]
  exact Finset.prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)

theorem cop_strip (N h : ℕ) : h.Coprime (strip N h) := by
  apply Nat.Coprime.prod_right
  intro p hp
  obtain ⟨hpn,hph⟩ := mem_filter.mp hp
  exact (((Nat.prime_of_mem_primeFactors hpn).coprime_iff_not_dvd.mpr hph).symm).pow_right _

theorem dvd_strip {N q h : ℕ} (hN : N ≠ 0) (hq : q ∣ N) (hc : h.Coprime q) : q ∣ strip N h := by
  have hq0 := ne_zero_of_dvd_ne_zero hN hq
  have hle := (Nat.factorization_le_iff_dvd hq0 hN).mpr hq
  conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hq0]
  unfold strip
  refine dvd_trans (Finset.prod_dvd_prod_of_dvd _ _ (fun p _ => pow_dvd_pow p (hle p))) ?_
  apply Finset.prod_dvd_prod_of_subset
  intro p hp
  have hpq := Nat.dvd_of_mem_primeFactors hp
  exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,hpq.trans hq,hN⟩,
      (Nat.prime_of_mem_primeFactors hp).coprime_iff_not_dvd.mp (hc.coprime_dvd_right hpq).symm⟩

theorem assembled (N : ℕ) (hN : 0 < N) (m n : ℕ) :
    (∑ q ∈ N.divisors, K q m n) =
      if strip N (m*n) ∣ m+n then ((strip N (m*n)).totient:ℂ) else 0 := by
  classical
  let d := strip N (m*n)
  have hdN : d ∣ N := strip_dvd hN.ne' _
  have hd : NeZero d := ⟨ne_zero_of_dvd_ne_zero hN.ne' hdN⟩
  have hsub : d.divisors ⊆ N.divisors := fun q hq =>
    Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp hq).1.trans hdN,hN.ne'⟩
  rw [← clean m n (cop_strip N (m*n))]
  symm
  apply Finset.sum_subset hsub
  intro q hq hnq
  have hqN := (Nat.mem_divisors.mp hq).1
  have hq0 := ne_zero_of_dvd_ne_zero hN.ne' hqN
  have hc : ¬(m*n).Coprime q := fun h => hnq (Nat.mem_divisors.mpr ⟨dvd_strip hN.ne' hqN h,hd.out⟩)
  simp only [K, dite_eq_right hq0]
  apply sum_eq_zero
  intro χ _
  rw [Nat.coprime_mul_iff_left,not_and_or] at hc
  rcases hc with hm|hn
  · rw [MulChar.map_nonunit χ (by rwa [ZMod.isUnit_iff_coprime] : ¬ IsUnit (m : ZMod q)), mul_zero,zero_mul]
  · rw [MulChar.map_nonunit (star χ) (by rwa [ZMod.isUnit_iff_coprime] : ¬ IsUnit (n : ZMod q)),mul_zero]

end DeletedPrimeProjection

theorem Conjectures.Goldbach.AlpogeRouteRatiosPrimitiveProjectionDeletedPrimes : (by
  classical
  exact
    let D := fun (N h : ℕ) =>
      ∏ p ∈ N.primeFactors.filter (fun p => ¬ p ∣ h), p^(N.factorization p)
    let K := fun (q m n : ℕ) =>
      if hq : q = 0 then (0 : ℂ) else
        letI : NeZero q := ⟨hq⟩
        ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
          χ (-1 : ZMod q) * χ (m : ZMod q) * (star χ) (n : ZMod q)
    ∀ (N : ℕ), 0 < N → ∀ m n : ℕ,
      let d := D N (m*n)
      (∑ q ∈ N.divisors, K q m n) =
        if d ∣ m+n then (d.totient : ℂ) else 0) := by
  exact DeletedPrimeProjection.assembled
