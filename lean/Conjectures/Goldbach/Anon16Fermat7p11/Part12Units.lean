import Conjectures.Goldbach.Anon16Fermat7p11.Part12Selmer

noncomputable section
namespace F711.Dyadic
open D0 NumberField

abbrev basePrime := Ideal.span {(2:𝓞 K)}

theorem base_norm : Ideal.absNorm basePrime = 8 := by
  simpa [RingOfIntegers.rank,F711.degree,basePrime] using
    (Ideal.absNorm_span_natCast (S := 𝓞 K) 2)

/-- The cubic has no root over the two proper possibilities for the size
of a residue field at two. The calculation follows Part5Wild. -/
theorem base_maximal : basePrime.IsMaximal := by
  have ht : basePrime ≠ ⊤ := fun he => (by decide : (8:ℕ) ≠ 1)
    (base_norm.symm.trans (Ideal.absNorm_eq_one_iff.mpr he))
  obtain ⟨P,hP,h⟩ := Ideal.exists_le_maximal basePrime ht
  have hd := Ideal.absNorm_dvd_absNorm_of_le h
  rw [base_norm] at hd
  have hn : Ideal.absNorm P = 8 := by
    by_contra h8
    have hn : Ideal.absNorm P = 2 ∨ Ideal.absNorm P = 4 := by
      have h1 := mt Ideal.absNorm_eq_one_iff.mp hP.ne_top
      obtain ⟨k,hk,he⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 2) (m := 3)).mp hd
      interval_cases k
      · exact False.elim (h1 he)
      · exact Or.inl he
      · exact Or.inr he
      · exact False.elim (h8 he)
    let _ := Ideal.Quotient.field P
    let _ : Finite (𝓞 K ⧸ P) := (Ideal.absNorm_ne_zero_iff _).mp (by omega)
    let _ := Fintype.ofFinite (𝓞 K ⧸ P)
    let r := Ideal.Quotient.mk P
    let x := r D4.θ
    have hq : (2:𝓞 K ⧸ P) = 0 := by
      rw [← map_ofNat r 2]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (h (Ideal.subset_span (Set.mem_singleton _)))
    have hp : x^3+x^2-2*x-1 = 0 := by
      simpa only [map_add,map_mul,map_pow,map_sub,map_ofNat,map_one,map_zero] using
        congrArg r D4.cubic_θ
    have hx := FiniteField.pow_card x
    rw [← Nat.card_eq_fintype_card,← Ideal.absNorm_eq_natCard] at hx
    have hx' : x^4 = x := by
      rcases hn with e|e
      · rw [e] at hx
        rw [show 4 = 2*2 by decide,pow_mul,hx,hx]
      · rwa [e] at hx
    have he : x^2 + x + 1 = x := by
      linear_combination -(x-1)*hp - (x^2-x-1)*hq + hx'
    apply one_ne_zero (α := 𝓞 K ⧸ P)
    linear_combination (x^2+x+1)*he - x*hp - (2*x^2+x)*hq
  have he : basePrime = P := by
    obtain ⟨J,hJ⟩ := Ideal.dvd_iff_le.mpr h
    have hb := base_norm
    rw [hJ,map_mul,hn] at hb
    have hj := Ideal.absNorm_eq_one_iff.mp (show Ideal.absNorm J = 1 by omega)
    rw [hJ,hj,Ideal.mul_top]
  exact he.symm ▸ hP

theorem base_frob (x : 𝓞 K) : red K x ^ 8 = red K x := by
  let : basePrime.IsMaximal := base_maximal
  let _ := Ideal.Quotient.field basePrime
  let _ : Finite (𝓞 K ⧸ basePrime) := (Ideal.absNorm_ne_zero_iff _).mp (by rw [base_norm]; decide)
  let _ := Fintype.ofFinite (𝓞 K ⧸ basePrime)
  have h := FiniteField.pow_card (Ideal.Quotient.mk basePrime x)
  rw [← Nat.card_eq_fintype_card,← Ideal.absNorm_eq_natCard,base_norm] at h
  exact h

variable (E : Type) [Field E] [Algebra K E]

abbrev extUnits := Units.map (algebraMap (𝓞 K) (𝓞 E) : 𝓞 K →* 𝓞 E)
abbrev redUnits := Units.map (red E : 𝓞 E →* Residue E)

theorem frob_extended (x : 𝓞 K) :
    red E (algebraMap (𝓞 K) (𝓞 E) x)^8 = red E (algebraMap (𝓞 K) (𝓞 E) x) := by
  have hx : x^8 - x ∈ basePrime := Ideal.Quotient.eq_zero_iff_mem.mp
    (by rw [map_sub,map_pow,sub_eq_zero]; exact base_frob x)
  rw [← map_pow,← map_pow,← sub_eq_zero,← map_sub,← map_sub]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  obtain ⟨z,hz⟩ := Ideal.mem_span_singleton.mp hx
  rw [hz,map_mul,map_ofNat]
  exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)

theorem red_ext (u : (𝓞 K)ˣ) : unitRed E (↑(extUnits E u)) = 1 := by
  apply (trivial_iff (redUnits E (extUnits E u))).mpr
  refine ⟨redUnits E (extUnits E u)^4, ?_⟩
  rw [← pow_mul]
  apply Units.ext
  rw [Units.val_pow_eq_pow_val]
  exact frob_extended E u.val

/-- A norm adjustment makes every global unit relative without changing
its residue square class. -/
theorem range_eq (hd : Module.finrank K E = 11) :
    (relativeRed K E).range = (unitRed E).range := by
  apply le_antisymm
  · rintro _ ⟨u,rfl⟩
    exact ⟨u.val,rfl⟩
  rintro _ ⟨u,rfl⟩
  induction u using QuotientGroup.induction_on with
  | _ u =>
    let n := Units.map (NumberField.RingOfIntegers.norm K) u
    have hn : unitNorm K E (↑(extUnits E n)) = (↑n : USC K)^11 := by
      rw [← QuotientGroup.mk_pow]
      change (↑(Units.map (NumberField.RingOfIntegers.norm K) (extUnits E n)) : USC K) = _
      have he : Units.map (NumberField.RingOfIntegers.norm K) (extUnits E n) = n^11 := by
        apply Units.ext
        change NumberField.RingOfIntegers.norm K (algebraMap (𝓞 K) (𝓞 E) n.val) = _
        rw [NumberField.RingOfIntegers.norm_algebraMap,hd,Units.val_pow_eq_pow_val]
      rw [he]
    have hv : (↑u : USC E) * ↑(extUnits E n) ∈ (unitNorm K E).ker := by
      rw [MonoidHom.mem_ker,map_mul,hn]
      change (↑n : USC K) * ↑n ^ 11 = 1
      rw [← pow_succ',← QuotientGroup.mk_pow]
      exact (trivial_iff _).mpr ⟨n^6,(pow_mul n 6 2).symm⟩
    refine ⟨⟨_,hv⟩,?_⟩
    change unitRed E ((↑u : USC E) * ↑(extUnits E n)) = _
    rw [map_mul, red_ext, mul_one]

theorem card_of_units (hd : Module.finrank K E = 11)
    (hc : Nat.card (unitNorm K E).ker = 32768)
    {ι : Type} (u : ι → (𝓞 E)ˣ)
    (hi : Function.Injective (fun i => (↑(redUnits E (u i)) : SC (Residue E)ˣ))) :
    Nat.card ι ≤ Nat.card (relativeRed K E).range := by
  let : Finite (unitNorm K E).ker := Nat.finite_of_card_ne_zero (by rw [hc]; decide)
  let : Finite (relativeRed K E).range := Finite.of_surjective _ (relativeRed K E).rangeRestrict_surjective
  let g : ι → (relativeRed K E).range := fun i =>
    ⟨↑(redUnits E (u i)),by rw [range_eq E hd]; exact ⟨↑(u i),rfl⟩⟩
  exact Nat.card_le_card_of_injective g (fun _ _ h => hi (congrArg Subtype.val h))

section
variable {R B : Type} [CommRing R] [CommRing B]
  (ρ : R →+* B) (D : R → B) (hD : ∀ x y, D (x*y) = D x * ρ y + ρ x * D y)

include hD in
def logDiff : Rˣ →* Multiplicative B where
  toFun x := Multiplicative.ofAdd (D x.val * ρ (x⁻¹).val)
  map_one' := by
    have h := hD 1 1
    rw [one_mul,map_one,mul_one,one_mul] at h
    have he : D 1 = 0 := add_left_cancel (h.symm.trans (add_zero _).symm)
    simp [he]
  map_mul' x y := by
    apply Multiplicative.toAdd.injective
    change D (x*y).val * ρ ((x*y)⁻¹).val =
      D x.val * ρ (x⁻¹).val + D y.val * ρ (y⁻¹).val
    rw [Units.val_mul, hD, mul_inv_rev, Units.val_mul, map_mul]
    have hu (z : Rˣ) : ρ z.val * ρ (z⁻¹).val = 1 := by
      rw [← map_mul,Units.mul_inv,map_one]
    linear_combination D x.val * ρ (x⁻¹).val * hu y + D y.val * ρ (y⁻¹).val * hu x

variable [CharP B 2]

include hD in
def logClass : SC Rˣ →* Multiplicative B :=
  QuotientGroup.lift _ (logDiff ρ D hD) (by
    rintro _ ⟨x,rfl⟩
    rw [MonoidHom.mem_ker]
    change logDiff ρ D hD (x^2) = 1
    rw [map_pow,sq]
    apply Multiplicative.toAdd.injective
    rw [toAdd_mul,toAdd_one,← two_mul,show (2:B) = 0 by simpa using CharP.cast_eq_zero B 2,zero_mul])

end

/-- For a presentation by truncated series, one can take formal differentiation
followed by truncation by one further degree. A full binary rank check on the
logarithmic derivatives witnesses the required lower bound. -/
theorem card_of_differentials (hd : Module.finrank K E = 11)
    (hc : Nat.card (unitNorm K E).ker = 32768)
    {B : Type} [CommRing B] [CharP B 2] (ρ : Residue E →+* B) (D : Residue E → B)
    (hD : ∀ x y, D (x*y) = D x * ρ y + ρ x * D y)
    {n : ℕ} (u : Fin n → (𝓞 E)ˣ)
    (hi : Function.Injective (fun b : Fin n → Bool => ∑ i, if b i then
      D (red E (u i).val) * ρ (red E ((u i)⁻¹).val) else 0)) :
    2^n ≤ Nat.card (relativeRed K E).range := by
  let f (b : Fin n → Bool) : (𝓞 E)ˣ := ∏ i, if b i then u i else 1
  let d := logClass ρ D hD
  let q : (𝓞 E)ˣ →* SC (Residue E)ˣ := (QuotientGroup.mk' _).comp (redUnits E)
  have he (b : Fin n → Bool) : (d (q (f b))).toAdd = ∑ i, if b i then
      D (red E (u i).val) * ρ (red E ((u i)⁻¹).val) else 0 := by
    rw [show f b = ∏ i, if b i then u i else 1 from rfl, map_prod, map_prod, toAdd_prod]
    refine Finset.sum_congr rfl fun i _ => ?_
    split
    · rfl
    · rw [map_one,map_one,toAdd_one]
  have hinj : Function.Injective (fun i => (↑(redUnits E (f i)) : SC (Residue E)ˣ)) := by
    intro a b h
    apply hi
    exact (he a).symm.trans ((congrArg (fun z => (d z).toAdd)
      (show q (f a) = q (f b) from h)).trans (he b))
  have h := card_of_units E hd hc f hinj
  rwa [Nat.card_fun,Nat.card_fin,show Nat.card Bool = 2 by simp] at h

end F711.Dyadic
end
