import Mathlib.NumberTheory.DirichletCharacter.Basic
import Conjectures.EmberEdisonNumberTheory.TauCetiKroneckerCharacter.Data_ZMod_Units
import Conjectures.EmberEdisonNumberTheory.TauCetiKroneckerCharacter.NumberTheory_MulChar_Basic

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 The Tau Ceti contributors.
https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/NumberTheory/DirichletCharacter/Basic.lean
-/

section

private abbrev TauCetiNatOdd (a : ℕ) : Prop := Odd a

namespace DirichletCharacter

 
theorem sum_range_eq_zero_of_ne_one {R : Type*} [CommRing R] [IsDomain R] {N : ℕ}
    (χ : DirichletCharacter R N) (hχ : χ ≠ 1) :
    ∑ n ∈ Finset.range N, χ n = 0 := by
  rcases N.eq_zero_or_pos with rfl | hN
  · simp
  have : NeZero N := ⟨hN.ne'⟩
  calc
    _ = ∑ a : ZMod N, χ a := by
      exact Finset.sum_nbij' (Nat.cast : ℕ → ZMod N) ZMod.val
        (by simp) (fun a _ ↦ Finset.mem_range.mpr a.val_lt)
        (fun n hn ↦ ZMod.val_natCast_of_lt (Finset.mem_range.mp hn))
        (fun a _ ↦ ZMod.natCast_zmod_val a) (by intros; rfl)
    _ = 0 := χ.sum_eq_zero_of_ne_one hχ


 
theorem three_le_level_of_ne_one {R : Type*} [CommMonoidWithZero R] {N : ℕ} [NeZero N]
    {χ : DirichletCharacter R N} (hχ : χ ≠ 1) : 3 ≤ N := by
  match N, NeZero.ne N, χ, hχ with
  | 1, _, χ, hχ => exact absurd χ.level_one hχ
  | 2, _, χ, hχ =>
    refine absurd (MulChar.ext fun u ↦ ?_) hχ
    rw [(by decide : ∀ u : (ZMod 2)ˣ, (u : ZMod 2) = 1) u]
    simp
  | _ + 3, _, _, _ => omega


 
theorem apply_eq_apply_of_factorsThrough {R : Type*} [CommMonoidWithZero R] {N d : ℕ}
    (chi : DirichletCharacter R N) (hfac : chi.FactorsThrough d) {a b : ℤ}
    (ha : IsCoprime a N) (hb : IsCoprime b N) (hab : a % d = b % d) :
    chi a = chi b := by
  obtain ⟨hd, psi, rfl⟩ := hfac
  rw [changeLevel_eq_cast_of_dvd' psi hd ha, changeLevel_eq_cast_of_dvd' psi hd hb]
  exact congrArg psi ((ZMod.intCast_eq_intCast_iff' a b d).2 hab)



 
theorem conductor_eq_prime_pow_of_emod_eq_of_apply_ne_apply {R : Type*} [CommMonoidWithZero R]
    {p k : ℕ} (hp : p.Prime) (chi : DirichletCharacter R (p ^ k)) {a b : ℤ}
    (ha : IsCoprime a (p ^ k : ℕ)) (hb : IsCoprime b (p ^ k : ℕ))
    (hab : a % (p ^ (k - 1) : ℕ) = b % (p ^ (k - 1) : ℕ)) (hdist : chi a ≠ chi b) :
    chi.conductor = p ^ k := by
  obtain ⟨j, hjk, hc⟩ := (Nat.dvd_prime_pow hp).mp chi.conductor_dvd_level
  rcases hjk.lt_or_eq with hlt | rfl
  · 
    have hdvd : chi.conductor ∣ p ^ (k - 1) := hc ▸ pow_dvd_pow p (by omega)
    exact absurd (apply_eq_apply_of_factorsThrough _ (factorsThrough_conductor chi) ha hb
      (Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr hdvd) hab)) hdist
  · exact hc

 
theorem conductor_eq_four_of_apply_one_ne_apply_three {R : Type*} [CommMonoidWithZero R]
    (chi : DirichletCharacter R 4) (hdist : chi (1 : ℤ) ≠ chi (3 : ℤ)) :
    chi.conductor = 4 :=
  conductor_eq_prime_pow_of_emod_eq_of_apply_ne_apply (p := 2) (k := 2) Nat.prime_two chi
    isCoprime_one_left ⟨-1, 1, by norm_num⟩ (by norm_num) hdist

 
theorem conductor_eq_eight_of_apply_one_ne_apply_five {R : Type*} [CommMonoidWithZero R]
    (chi : DirichletCharacter R 8) (hdist : chi (1 : ℤ) ≠ chi (5 : ℤ)) :
    chi.conductor = 8 :=
  conductor_eq_prime_pow_of_emod_eq_of_apply_ne_apply (p := 2) (k := 3) Nat.prime_two chi
    isCoprime_one_left ⟨5, -3, by norm_num⟩ (by norm_num) hdist

 
theorem ext_of_level_four {R : Type*} [CommMonoidWithZero R] {χ ψ : DirichletCharacter R 4}
    (h3 : χ 3 = ψ 3) : χ = ψ := by
  refine MulChar.ext fun u ↦ ?_
  rcases (by decide : ∀ u : (ZMod 4)ˣ, (u : ZMod 4) = 1 ∨ (u : ZMod 4) = 3) u with h | h <;>
    rw [h]
  · simp
  · exact h3

 
theorem ext_of_level_eight {R : Type*} [CommMonoidWithZero R]
    {χ ψ : DirichletCharacter R 8} (h3 : χ 3 = ψ 3) (h5 : χ 5 = ψ 5) :
    χ = ψ := by
  refine MulChar.ext fun u ↦ ?_
  rcases (by decide : ∀ u : (ZMod 8)ˣ, (u : ZMod 8) = 1 ∨ (u : ZMod 8) = 3 ∨
    (u : ZMod 8) = 5 ∨ (u : ZMod 8) = 3 * 5) u with h | h | h | h <;> rw [h]
  · simp
  · exact h3
  · exact h5
  · rw [map_mul, map_mul, h3, h5]


 
theorem subsingleton_of_le_two {R : Type*} [CommMonoidWithZero R] {n : ℕ} [NeZero n] (hn : n ≤ 2) :
    Subsingleton (DirichletCharacter R n) := by
  have : Subsingleton (ZMod n)ˣ := by
    obtain rfl | rfl : n = 1 ∨ n = 2 := by have := NeZero.ne n; omega
    all_goals infer_instance
  exact ⟨fun χ ψ ↦ MulChar.ext fun u ↦ by rw [Subsingleton.elim u 1]; simp⟩



 
theorem exists_alt_unit_in_coset_with_char_separation {R : Type*} [CommMonoidWithZero R] {N : ℕ}
    [NeZero N] {d : ℕ} (hd : d ∣ N) {χ : DirichletCharacter R N}
    (h_not_fac : ¬ χ.FactorsThrough d) (u : (ZMod N)ˣ) :
    ∃ u' : (ZMod N)ˣ,
      ZMod.unitsMap hd u' = ZMod.unitsMap hd u ∧ χ.toUnitHom u' ≠ χ.toUnitHom u := by
  rw [factorsThrough_iff_ker_unitsMap hd] at h_not_fac
  obtain ⟨v, hv_ker, hv_chi⟩ := IsConcreteLE.not_le_iff_exists.mp h_not_fac
  have hv_ker' : ZMod.unitsMap hd v = 1 := MonoidHom.mem_ker.mp hv_ker
  have hv_chi' : χ.toUnitHom v ≠ 1 := hv_chi ∘ MonoidHom.mem_ker.mpr
  exact ⟨u * v, by rw [map_mul, hv_ker', mul_one],
    by rw [map_mul, Ne, mul_eq_left]; exact hv_chi'⟩



 
theorem factorsThrough_gcd_of_changeLevel_factorsThrough {R : Type*} [CommMonoidWithZero R]
    {N M d : ℕ} [NeZero M] (hNM : N ∣ M) {ψ : DirichletCharacter R N}
    (hfac : (changeLevel hNM ψ).FactorsThrough d) : ψ.FactorsThrough (Nat.gcd N d) := by
  have : NeZero N := ⟨fun hN ↦ NeZero.ne M (Nat.eq_zero_of_zero_dvd (hN ▸ hNM))⟩
  have hc : ψ.conductor ∣ d := by
    have := conductor_dvd_of_mem_conductorSet _ hfac
    rwa [conductor_changeLevel] at this
  exact (mem_conductorSet_iff_conductor_dvd _ (Nat.gcd_dvd_left N d)).mpr
    (Nat.dvd_gcd ψ.conductor_dvd_level hc)




 
theorem factorsThrough_div_of_changeLevel_factorsThrough {R : Type*} [CommMonoidWithZero R]
    {N p L : ℕ} (hpN : p ∣ N) (hpL : Nat.Coprime p L)
    {ψ : DirichletCharacter R N}
    (hfac : (changeLevel (Nat.dvd_mul_left N L) ψ).FactorsThrough (L * N / p)) :
    ψ.FactorsThrough (N / p) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simpa using FactorsThrough.same_level ψ
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · rw [Nat.coprime_zero_right] at hpL
    subst hpL
    simpa using FactorsThrough.same_level ψ
  have : NeZero (L * N) := ⟨(Nat.mul_pos hL hN).ne'⟩
  have hgcd : Nat.gcd N (L * N / p) = N / p := by
    rw [Nat.mul_div_assoc L hpN]
    calc Nat.gcd N (L * (N / p)) = Nat.gcd (p * (N / p)) (L * (N / p)) := by
          rw [Nat.mul_div_cancel' hpN]
      _ = Nat.gcd p L * (N / p) := Nat.gcd_mul_right p (N / p) L
      _ = N / p := by rw [hpL.gcd_eq_one, one_mul]
  rw [← hgcd]
  exact factorsThrough_gcd_of_changeLevel_factorsThrough _ hfac





 
theorem exists_eq_comp_unitsMap_of_factorsThrough {R : Type*} [CommMonoidWithZero R] {N d : ℕ}
    (hd : d ∣ N) {χ : (ZMod N)ˣ →* Rˣ}
    (hfac : FactorsThrough (MulChar.ofUnitHom χ : DirichletCharacter R N) d) :
    ∃ χ₀ : (ZMod d)ˣ →* Rˣ, χ = χ₀.comp (ZMod.unitsMap hd) := by
  refine ⟨hfac.χ₀.toUnitHom, ?_⟩
  have h := congrArg MulChar.toUnitHom hfac.eq_changeLevel
  rw [changeLevel_toUnitHom] at h
  simpa using h


 
theorem changeLevel_primitiveCharacter_toUnitHom_comp_unitsMap {R : Type*}
    [CommMonoidWithZero R] {N M : ℕ} (hMN : M ∣ N) {χ : (ZMod N)ˣ →* Rˣ}
    (hc : conductor (MulChar.ofUnitHom χ) ∣ M) :
    ((changeLevel hc (primitiveCharacter (MulChar.ofUnitHom χ))).toUnitHom).comp
        (ZMod.unitsMap hMN) = χ := by
  rw [← changeLevel_toUnitHom, ← changeLevel_trans, changeLevel_primitiveCharacter,
    MulChar.toUnitHom_eq, MulChar.ofUnitHom_eq, Equiv.apply_symm_apply]



 
theorem eq_changeLevel_primitiveCharacter_toUnitHom_of_comp_unitsMap_eq {R : Type*}
    [CommMonoidWithZero R] {N M : ℕ} [NeZero N] (hMN : M ∣ N) {χ : (ZMod N)ˣ →* Rˣ}
    {ψ : (ZMod M)ˣ →* Rˣ} (hψ : ψ.comp (ZMod.unitsMap hMN) = χ)
    (hc : conductor (MulChar.ofUnitHom χ) ∣ M) :
    ψ = (changeLevel hc (primitiveCharacter (MulChar.ofUnitHom χ))).toUnitHom :=
  (MonoidHom.cancel_right (ZMod.unitsMap_surjective hMN)).mp <| by
    rw [hψ, changeLevel_primitiveCharacter_toUnitHom_comp_unitsMap hMN hc]



 
theorem conductor_dvd_and_eq_changeLevel_primitiveCharacter_toUnitHom
    {R : Type*} [CommMonoidWithZero R] {N M : ℕ} [NeZero N] (hMN : M ∣ N)
    {χ : (ZMod N)ˣ →* Rˣ} {ψ : (ZMod M)ˣ →* Rˣ} (hψ : ψ.comp (ZMod.unitsMap hMN) = χ) :
    ∃ hc : conductor (MulChar.ofUnitHom χ) ∣ M,
      ψ = (changeLevel hc (primitiveCharacter (MulChar.ofUnitHom χ))).toUnitHom := by
  have hc : conductor (MulChar.ofUnitHom χ) ∣ M :=
    conductor_dvd_of_mem_conductorSet _ <| by
      simpa only [mem_conductorSet_iff, changeLevel_def, MulChar.toUnitHom_eq,
        MulChar.ofUnitHom_eq, Equiv.apply_symm_apply, ← hψ] using
        changeLevel_factorsThrough (MulChar.ofUnitHom ψ) hMN
  exact ⟨hc, eq_changeLevel_primitiveCharacter_toUnitHom_of_comp_unitsMap_eq hMN hψ hc⟩

 
theorem conductor_ofUnitHom_one {R : Type*} [CommMonoidWithZero R] {N : ℕ} [NeZero N] :
    conductor (MulChar.ofUnitHom (1 : (ZMod N)ˣ →* Rˣ)) = 1 := by
  simp [conductor_one]


 
theorem changeLevel_primitiveCharacter_ofUnitHom_one_toUnitHom {R : Type*}
    [CommMonoidWithZero R] {N M : ℕ} [NeZero N]
    (hdvd : conductor (MulChar.ofUnitHom (1 : (ZMod N)ˣ →* Rˣ)) ∣ M) :
    (changeLevel hdvd (primitiveCharacter (MulChar.ofUnitHom (1 : (ZMod N)ˣ →* Rˣ)))).toUnitHom =
      1 := by
  revert hdvd
  rw [MulChar.ofUnitHom_eq, MulChar.equivToUnitHom_symm_one]
  intro hdvd
  rw [primitiveCharacter_one, changeLevel_one]
  simp



 
noncomputable def factorsThroughEquiv {R : Type*} [CommMonoidWithZero R] {N d : ℕ}
    [NeZero N] (h : d ∣ N) :
    {χ : DirichletCharacter R N // χ.FactorsThrough d} ≃ DirichletCharacter R d where
  toFun χ := χ.2.χ₀
  invFun ψ := ⟨changeLevel h ψ, changeLevel_factorsThrough ψ h⟩
  left_inv χ := Subtype.ext χ.2.eq_changeLevel.symm
  right_inv ψ := (changeLevel_injective h (changeLevel_factorsThrough ψ h).eq_changeLevel).symm

 
@[simp]
theorem factorsThroughEquiv_apply {R : Type*} [CommMonoidWithZero R] {N d : ℕ} [NeZero N]
    (h : d ∣ N) (χ : {χ : DirichletCharacter R N // χ.FactorsThrough d}) :
    factorsThroughEquiv h χ = χ.2.χ₀ :=
  (rfl)

 
@[simp]
theorem coe_factorsThroughEquiv_symm_apply {R : Type*} [CommMonoidWithZero R] {N d : ℕ}
    [NeZero N] (h : d ∣ N) (ψ : DirichletCharacter R d) :
    ((factorsThroughEquiv h).symm ψ : DirichletCharacter R N) = changeLevel h ψ :=
  (rfl)


 
theorem factorsThrough_div_iff_factorization_conductor_lt {R : Type*} [CommMonoidWithZero R]
    {N p : ℕ} [NeZero N] (hp : p.Prime) (hpN : p ∣ N)
    (χ : DirichletCharacter R N) :
    χ.FactorsThrough (N / p) ↔ χ.conductor.factorization p < N.factorization p := by
  have hNp : N / p ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) hpN) hp.pos).ne'
  have hle := (Nat.factorization_le_iff_dvd χ.conductor_ne_zero (NeZero.ne N)).mpr
    χ.conductor_dvd_level
  have hpos := hp.factorization_pos_of_dvd (NeZero.ne N) hpN
  rw [← mem_conductorSet_iff, mem_conductorSet_iff_conductor_dvd χ (Nat.div_dvd_of_dvd hpN),
    ← Nat.factorization_le_iff_dvd χ.conductor_ne_zero hNp, Nat.factorization_div hpN,
    hp.factorization, Finsupp.le_def]
  refine ⟨fun h ↦ ?_, fun h q ↦ ?_⟩
  · have := h p
    simp only [Finsupp.tsub_apply, Finsupp.single_eq_same] at this
    omega
  · rcases eq_or_ne q p with rfl | hq
    · simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
      omega
    · simpa [Finsupp.single_eq_of_ne hq] using hle q


 
theorem changeLevel_natCast_of_coprime {R : Type*} [CommMonoidWithZero R] {d n : ℕ} (h : d ∣ n)
    (χ : DirichletCharacter R d) {m : ℕ} (hm : m.Coprime n) : changeLevel h χ m = χ m := by
  simpa using changeLevel_eq_cast_of_dvd' χ h (a := (m : ℤ)) (Nat.isCoprime_iff_coprime.mpr hm)

 
theorem changeLevel_ringHomComp_intCast_apply {R : Type*} [CommRing R] {d N : ℕ} (h : d ∣ N)
    (ψ : DirichletCharacter ℤ d) {n : ℤ} (hn : IsCoprime n N) :
    changeLevel h (ψ.ringHomComp (Int.castRingHom R)) n = ψ n := by
  rw [changeLevel_eq_cast_of_dvd' _ h hn, MulChar.ringHomComp_apply, eq_intCast]




 
theorem apply_intCast_eq_of_forall_isCoprime {R : Type*} [CommMonoidWithZero R] {N M : ℕ}
    {χ : DirichletCharacter R N} {ψ : DirichletCharacter R M} (hNM : N = M)
    (h : ∀ n : ℤ, IsCoprime n N → χ n = ψ n) (n : ℤ) : χ n = ψ n := by
  by_cases hn : IsCoprime n N
  · exact h n hn
  · subst hNM
    rw [χ.map_nonunit (by rwa [ZMod.isUnit_intCast_iff_isCoprime, isCoprime_comm]),
      ψ.map_nonunit (by rwa [ZMod.isUnit_intCast_iff_isCoprime, isCoprime_comm])]


 
theorem one_natCast {R : Type*} [CommMonoidWithZero R] {N : ℕ} (n : ℕ) :
    (1 : DirichletCharacter R N) n = if n.Coprime N then 1 else 0 := by
  split_ifs with hn
  · exact MulChar.one_apply ((ZMod.isUnit_iff_coprime n N).mpr hn)
  · exact MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime n N).mp hn)


 
@[simp] theorem mul_natCast {R : Type*} [CommMonoidWithZero R] {M N : ℕ}
    (χ : DirichletCharacter R M) (ψ : DirichletCharacter R N) (n : ℕ) :
    χ.mul ψ n = χ n * ψ n := by
  by_cases hn : n.Coprime (Nat.lcm M N)
  · rw [DirichletCharacter.mul, MulChar.mul_apply,
      changeLevel_natCast_of_coprime _ _ hn, changeLevel_natCast_of_coprime _ _ hn]
  · have hzero : χ.mul ψ n = 0 :=
      (χ.mul ψ).map_nonunit (by rwa [ZMod.isUnit_iff_coprime])
    rw [hzero]
    have hbad : ¬ n.Coprime M ∨ ¬ n.Coprime N := by
      by_contra! h
      exact hn ((h.1.mul_right h.2).of_dvd_right (Nat.lcm_dvd_mul M N))
    rcases hbad with h | h
    · rw [χ.map_nonunit (by rwa [ZMod.isUnit_iff_coprime]), zero_mul]
    · rw [ψ.map_nonunit (by rwa [ZMod.isUnit_iff_coprime]), mul_zero]



 
theorem apply_eq_one_of_conductor_dvd {R : Type*} [CommMonoidWithZero R] {N d : ℕ}
    (χ : DirichletCharacter R N) (hd : χ.conductor ∣ d) {a : ℤ} (ha : IsCoprime a N)
    (had : a ≡ 1 [ZMOD d]) : χ a = 1 := by
  rw [← primitiveCharacter_apply_of_isCoprime χ ha,
    (ZMod.intCast_eq_intCast_iff _ _ _).mpr (had.of_dvd (Int.natCast_dvd_natCast.mpr hd)),
    Int.cast_one, map_one]


 
theorem primitiveCharacter_pow_eq_one {R : Type*} [CommMonoidWithZero R] {N : ℕ} [NeZero N]
    {χ : DirichletCharacter R N} {n : ℕ} (hχ : χ ^ n = 1) : χ.primitiveCharacter ^ n = 1 := by
  apply changeLevel_injective χ.conductor_dvd_level
  rw [map_pow, changeLevel_primitiveCharacter, map_one, hχ]




 
theorem conductor_dvd_iff_forall_odd {R : Type*} [CommMonoidWithZero R] {N : ℕ} [NeZero N]
    (χ : DirichletCharacter R N) {d : ℕ} :
    χ.conductor ∣ d ↔ ∀ a : ℕ, TauCetiNatOdd a → a.Coprime N → a ≡ 1 [MOD d] → χ a = 1 := by
  refine ⟨fun hd a _ haN had ↦ ?_, fun h ↦ ?_⟩
  · simpa using χ.apply_eq_one_of_conductor_dvd hd (Nat.isCoprime_iff_coprime.mpr haN)
      (Int.natCast_modEq_iff.mpr had)
  rcases eq_or_ne d 0 with rfl | hd
  · exact dvd_zero _
  
  
  
  have : NeZero (N * d) := ⟨mul_ne_zero (NeZero.ne N) hd⟩
  have hfac : (changeLevel (dvd_mul_right N d) χ).FactorsThrough d := by
    refine (factorsThrough_iff_ker_unitsMap (dvd_mul_left d N)).mpr fun u hu ↦ ?_
    obtain ⟨a, ha, hao, rfl⟩ := ZMod.exists_odd_unitOfCoprime_eq u
    have had : a ≡ 1 [MOD d] := by
      simpa [Units.ext_iff, ← ZMod.natCast_eq_natCast_iff] using hu
    simpa [Units.ext_iff, changeLevel_natCast_of_coprime _ _ ha] using
      h a hao (ha.coprime_dvd_right (dvd_mul_right N d)) had
  simpa [conductor_changeLevel] using conductor_dvd_of_mem_conductorSet _ hfac



 
theorem changeLevel_trans_mul_toUnitHom {R : Type*} [CommMonoidWithZero R] {a b m n : ℕ}
    (χ₁ : DirichletCharacter R a) (χ₂ : DirichletCharacter R b) (h₁ : a ∣ m) (h₂ : b ∣ m)
    (h : m ∣ n) :
    (changeLevel (h₁.trans h) χ₁ * changeLevel (h₂.trans h) χ₂).toUnitHom =
      (changeLevel h₁ χ₁ * changeLevel h₂ χ₂).toUnitHom.comp (ZMod.unitsMap h) := by
  rw [changeLevel_trans χ₁ h₁ h, changeLevel_trans χ₂ h₂ h, ← map_mul, changeLevel_toUnitHom]

 
@[simp]
theorem changeLevel_apply_neg_one {R : Type*} [CommMonoidWithZero R] {d n : ℕ} (h : d ∣ n)
    (χ : DirichletCharacter R d) : changeLevel h χ (-1) = χ (-1) := by
  simpa using changeLevel_eq_cast_of_dvd' χ h (a := -1) (IsCoprime.neg_left isCoprime_one_left)


 
@[simp]
theorem even_changeLevel_iff {S : Type*} [CommRing S] {d n : ℕ} (h : d ∣ n)
    (χ : DirichletCharacter S d) : (changeLevel h χ).Even ↔ χ.Even := by
  rw [Even, Even, changeLevel_apply_neg_one]




 
theorem sum_mul_eq_zero_of_forall_units {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {N : ℕ} [NeZero N] {ι : Type*} {s : Finset ι} [DecidableEq (DirichletCharacter R N)]
    {psi phi : ι → DirichletCharacter R N} {g : ι → R}
    (hunits : ∀ x y : (ZMod N)ˣ,
      ∑ i ∈ s, g i * ((psi i x + phi i x) * (psi i y + phi i y)) = 0)
    (χ χ' : DirichletCharacter R N) :
    ∑ i ∈ s, g i * (((if psi i = χ then 1 else 0) + if phi i = χ then 1 else 0) *
      ((if psi i = χ' then 1 else 0) + if phi i = χ' then 1 else 0)) = 0 := by
  classical
  
  let ε (i : ι) (χ : DirichletCharacter R N) : R :=
    (if psi i = χ then 1 else 0) + if phi i = χ then 1 else 0
  
  have horth (χ ψ : DirichletCharacter R N) :
      ∑ x, χ⁻¹ x * ψ x = if ψ = χ then (Fintype.card (ZMod N)ˣ : R) else 0 := by
    simp_rw [← MulChar.mul_apply]
    split_ifs with hψ
    · rw [hψ, inv_mul_cancel, MulChar.sum_one_eq_card_units]
    · exact MulChar.sum_eq_zero_of_ne_one (inv_mul_eq_one.not.mpr (Ne.symm hψ))
  have hc : (Fintype.card (ZMod N)ˣ : R) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hε (i : ι) (χ : DirichletCharacter R N) :
      ∑ x, χ⁻¹ x * (psi i x + phi i x) = Fintype.card (ZMod N)ˣ * ε i χ := by
    simp only [mul_add, Finset.sum_add_distrib, horth, ε]
    split_ifs <;> ring
  
  have hcoeff (χ χ' : DirichletCharacter R N) : ∑ i ∈ s, g i * (ε i χ * ε i χ') = 0 := by
    have hsum' : ∑ x, ∑ y, χ⁻¹ x * χ'⁻¹ y *
        ∑ i ∈ s, g i * ((psi i x + phi i x) * (psi i y + phi i y)) = 0 := by
      refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
      by_cases hx : IsUnit x
      · by_cases hy : IsUnit y
        · simpa using mul_eq_zero_of_right (χ⁻¹ x * χ'⁻¹ y) (hunits hx.unit hy.unit)
        · simp [MulChar.map_nonunit χ'⁻¹ hy]
      · simp [MulChar.map_nonunit χ⁻¹ hx]
    have key : ∑ i ∈ s, g i * ((∑ x, χ⁻¹ x * (psi i x + phi i x)) *
        ∑ y, χ'⁻¹ y * (psi i y + phi i y)) = 0 := by
      rw [← hsum']
      simp_rw [Finset.sum_mul_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    have key' : (Fintype.card (ZMod N)ˣ : R) ^ 2 * ∑ i ∈ s, g i * (ε i χ * ε i χ') = 0 := by
      rw [← key, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hε, hε]
      ring
    exact (mul_eq_zero.mp key').resolve_left (pow_ne_zero 2 hc)
  exact hcoeff χ χ'

end DirichletCharacter
