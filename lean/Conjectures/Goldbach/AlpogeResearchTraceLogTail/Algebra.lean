import Mathlib
import Conjectures.Goldbach.AlpogeResearchTraceLogTail.ThetaL
import Conjectures.Goldbach.AlpogeResearchTraceLogTail.Quad23
import Conjectures.Goldbach.AlpogeResearchTraceLogTail.AlgebraCore

/-!
# Dirichlet series of `-logDeriv LFun` and cubic root count `wCubic p`
-/

noncomputable section

open scoped Classical ComplexConjugate nonZeroDivisors
open NumberField Filter Topology
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Arith.Local
open OAI.NumberTheory.Transcendence.Arith.CFT
open OAI.NumberTheory.Transcendence.Artin

namespace TraceLogTail

/-! ## Section 6: Dirichlet series of `-logDeriv LFun` and `aCoeff p = w p` for `p ≥ 24` -/

/-- Prime-counting weight `w(p) = #{z ∈ [0, p) : z³ ≡ z + 1 (mod p)} - 1`. -/
def wCubic (p : ℕ) : ℝ :=
  (((Finset.range p).filter fun z => z ^ 3 % p = (z + 1) % p).card : ℝ) - 1

private lemma perm3_vandermonde {R : Type*} [CommRing R] (r : Fin 3 → R) (σ : Equiv.Perm (Fin 3)) :
    (r (σ 0) - r (σ 1)) * (r (σ 0) - r (σ 2)) * (r (σ 1) - r (σ 2)) =
    ((Equiv.Perm.sign σ : ℤ) : R) * ((r 0 - r 1) * (r 0 - r 2) * (r 1 - r 2)) := by
  have h6 : σ = 1 ∨ σ = Equiv.swap 0 1 ∨ σ = Equiv.swap 0 2 ∨ σ = Equiv.swap 1 2 ∨
      σ = Equiv.swap 0 1 * Equiv.swap 1 2 ∨ σ = Equiv.swap 1 2 * Equiv.swap 0 1 := by
    revert σ; decide
  rcases h6 with rfl | rfl | rfl | rfl | rfl | rfl
  · simp
  · simp only [Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1), Units.val_neg, Units.val_one,
      Int.cast_neg, Int.cast_one, Equiv.swap_apply_left, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (by decide : (2 : Fin 3) ≠ 0) (by decide : (2 : Fin 3) ≠ 1)]
    ring
  · simp only [Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 2), Units.val_neg, Units.val_one,
      Int.cast_neg, Int.cast_one, Equiv.swap_apply_left, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (by decide : (1 : Fin 3) ≠ 0) (by decide : (1 : Fin 3) ≠ 2)]
    ring
  · simp only [Equiv.Perm.sign_swap (by decide : (1 : Fin 3) ≠ 2), Units.val_neg, Units.val_one,
      Int.cast_neg, Int.cast_one, Equiv.swap_apply_left, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2)]
    ring
  · simp only [map_mul, Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1),
      Equiv.Perm.sign_swap (by decide : (1 : Fin 3) ≠ 2), mul_neg, neg_neg, mul_one,
      Units.val_one, Int.cast_one, Equiv.Perm.coe_mul, Function.comp_apply,
      Equiv.swap_apply_left, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2),
      Equiv.swap_apply_of_ne_of_ne (by decide : (2 : Fin 3) ≠ 0) (by decide : (2 : Fin 3) ≠ 1)]
    ring
  · simp only [map_mul, Equiv.Perm.sign_swap (by decide : (1 : Fin 3) ≠ 2),
      Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1), mul_neg, neg_neg, mul_one,
      Units.val_one, Int.cast_one, Equiv.Perm.coe_mul, Function.comp_apply,
      Equiv.swap_apply_left, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2),
      Equiv.swap_apply_of_ne_of_ne (by decide : (2 : Fin 3) ≠ 0) (by decide : (2 : Fin 3) ≠ 1)]
    ring

private lemma perm3_fixed_card_of_sign_one_ne_one (σ : Equiv.Perm (Fin 3))
    (hs : Equiv.Perm.sign σ = 1) (hne : σ ≠ 1) :
    (Finset.univ.filter fun i : Fin 3 => σ i = i).card = 0 ∧ σ 0 ≠ 0 := by
  revert σ hs hne; decide

private lemma perm3_fixed_card_of_sign_neg_one (σ : Equiv.Perm (Fin 3))
    (hs : Equiv.Perm.sign σ = -1) :
    (Finset.univ.filter fun i : Fin 3 => σ i = i).card = 1 := by
  revert σ hs; decide

private lemma split_prime_ideals_F23 {p : ℕ} (hp : Nat.Prime p) (hp24 : 24 ≤ p)
    (v1 : FinPlace F23) (hv1_norm : v1.asIdeal.absNorm = p) :
    ∃ J : Ideal (𝓞 F23),
      Ideal.span {(p : 𝓞 F23)} = v1.asIdeal * J ∧
      J.absNorm = p ∧
      v1.asIdeal ≠ J ∧
      ∀ I : Ideal (𝓞 F23), I.absNorm = p → I = v1.asIdeal ∨ I = J := by
  have hp_mem : (p : 𝓞 F23) ∈ v1.asIdeal := by
    have hfin : Finite (𝓞 F23 ⧸ v1.asIdeal) :=
      Nat.finite_of_card_ne_zero (by rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, hv1_norm]; exact hp.ne_zero)
    let _ : Fintype (𝓞 F23 ⧸ v1.asIdeal) := Fintype.ofFinite _
    have hcard : Fintype.card (𝓞 F23 ⧸ v1.asIdeal) = p := by
      rw [← Nat.card_eq_fintype_card, ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, hv1_norm]
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast, ← hcard]
    obtain ⟨k, hk⟩ := addOrderOf_dvd_card (x := (1 : 𝓞 F23 ⧸ v1.asIdeal))
    rw [hk, Nat.cast_mul]
    have h0 : ((addOrderOf (1 : 𝓞 F23 ⧸ v1.asIdeal) : ℕ) : 𝓞 F23 ⧸ v1.asIdeal) = 0 := by
      rw [← nsmul_one, addOrderOf_nsmul_eq_zero]
    rw [h0, zero_mul]
  have hle_p : Ideal.span {(p : 𝓞 F23)} ≤ v1.asIdeal :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hp_mem)
  obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.mpr hle_p
  have hp_norm : (Ideal.span {(p : 𝓞 F23)}).absNorm = p ^ 2 := by
    have hmk : (p : 𝓞 F23) = mkO (p : ℤ) 0 := by simp [mkO]
    have h := absNorm_span_mkO (p : ℤ) 0
    rw [← hmk] at h
    unfold Q₀ at h
    have hZ : ((Ideal.span {(p : 𝓞 F23)}).absNorm : ℤ) = ((p ^ 2 : ℕ) : ℤ) := by
      push_cast; linear_combination h
    exact_mod_cast hZ
  have hJ_norm : J.absNorm = p := by
    have hm : v1.asIdeal.absNorm * J.absNorm = p ^ 2 := by rw [← map_mul, ← hJ, hp_norm]
    rw [hv1_norm] at hm
    nlinarith [hp.pos]
  have hv1_ne_J : v1.asIdeal ≠ J := by
    have _ : NeZero p := ⟨hp.ne_zero⟩
    have _ : Fact p.Prime := ⟨hp⟩
    intro heq
    have hsq : Ideal.span {(p : 𝓞 F23)} = v1.asIdeal * v1.asIdeal := by rw [hJ, heq]
    have hfin : Finite (𝓞 F23 ⧸ v1.asIdeal) :=
      Nat.finite_of_card_ne_zero (by rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, hv1_norm]; exact hp.ne_zero)
    let _ : Fintype (𝓞 F23 ⧸ v1.asIdeal) := Fintype.ofFinite _
    have hcard : Fintype.card (𝓞 F23 ⧸ v1.asIdeal) = p := by
      rw [← Nat.card_eq_fintype_card, ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, hv1_norm]
    have hchar : CharP (𝓞 F23 ⧸ v1.asIdeal) p := by
      have hp0 : ((p : ℕ) : 𝓞 F23 ⧸ v1.asIdeal) = 0 := by
        rw [← map_natCast (Ideal.Quotient.mk v1.asIdeal), Ideal.Quotient.eq_zero_iff_mem]; exact hp_mem
      have h1ne : (1 : 𝓞 F23 ⧸ v1.asIdeal) ≠ 0 := by
        intro h1
        have h1m : (1 : 𝓞 F23) ∈ v1.asIdeal := Ideal.Quotient.eq_zero_iff_mem.mp (by simp at h1)
        exact v1.isPrime.ne_top ((Ideal.eq_top_iff_one v1.asIdeal).mpr h1m)
      rw [charP_iff]
      intro n
      constructor
      · intro hn0
        by_contra hndvd
        have hcop : Nat.Coprime n p := (hp.coprime_iff_not_dvd.mpr hndvd).symm
        have hbez : (n : ℤ) * Nat.gcdA n p + (p : ℤ) * Nat.gcdB n p = 1 := by
          have := Nat.gcd_eq_gcd_ab n p; rw [hcop] at this; exact_mod_cast this.symm
        have hcast := congrArg (Int.cast : ℤ → 𝓞 F23 ⧸ v1.asIdeal) hbez
        simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one,
          hn0, hp0, zero_mul, add_zero] at hcast
        exact h1ne hcast.symm
      · rintro ⟨k, rfl⟩; rw [Nat.cast_mul, hp0, zero_mul]
    let φ : ZMod p →+* 𝓞 F23 ⧸ v1.asIdeal := ZMod.castHom (dvd_refl p) (𝓞 F23 ⧸ v1.asIdeal)
    have hφ_bij : Function.Bijective φ :=
      (Fintype.bijective_iff_injective_and_card φ).mpr ⟨RingHom.injective φ, by rw [ZMod.card, hcard]⟩
    obtain ⟨kZ, hkZ⟩ := hφ_bij.2 (Ideal.Quotient.mk v1.asIdeal ωO)
    let k : ℤ := (kZ.val : ℤ)
    have hω_sub : ωO - (k : 𝓞 F23) ∈ v1.asIdeal := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_intCast, ← hkZ]
      have : (k : 𝓞 F23 ⧸ v1.asIdeal) = φ kZ := by
        dsimp [k]; rw [Int.cast_natCast, ← map_natCast φ, ZMod.natCast_zmod_val]
      rw [this, sub_self]
    let a : ℤ := 2 * k - 1
    let x : 𝓞 F23 := 2 * ωO - 1 - (a : 𝓞 F23)
    let y : 𝓞 F23 := 2 * ωO - 1 + (a : 𝓞 F23)
    have hx_mem : x ∈ v1.asIdeal := by
      have hx_eq : x = 2 * (ωO - (k : 𝓞 F23)) := by dsimp [x, a]; push_cast; ring
      rw [hx_eq]; exact v1.asIdeal.mul_mem_left 2 hω_sub
    have hxy : x * y = -((23 + a ^ 2 : ℤ) : 𝓞 F23) := by
      have h2ω : (2 * ωO - 1) ^ 2 = -23 := by
        apply Subtype.ext; change ((2 * ωF - 1) ^ 2 : F23) = -23; exact ωF_two_sub_one_sq
      dsimp [x, y]; push_cast; linear_combination h2ω
    have hdvd_int : ∀ m : ℤ, (m : 𝓞 F23) ∈ v1.asIdeal → (p : ℤ) ∣ m := fun m hm => by
      have hm0 : (m : 𝓞 F23 ⧸ v1.asIdeal) = 0 := by
        rw [← map_intCast (Ideal.Quotient.mk v1.asIdeal), Ideal.Quotient.eq_zero_iff_mem]; exact hm
      have hmZ : (m : ZMod p) = 0 := RingHom.injective φ (by simpa [φ] using hm0)
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd m p).mp hmZ
    have hp_dvd_sum : (p : ℤ) ∣ 23 + a ^ 2 := by
      apply hdvd_int
      have hmem : x * y ∈ v1.asIdeal := v1.asIdeal.mul_mem_right y hx_mem
      rw [hxy] at hmem
      exact (Ideal.neg_mem_iff v1.asIdeal).mp hmem
    have hy_nmem : y ∉ v1.asIdeal := by
      intro hy
      have h2a_mem : ((2 * a : ℤ) : 𝓞 F23) ∈ v1.asIdeal := by
        have : ((2 * a : ℤ) : 𝓞 F23) = y - x := by dsimp [x, y]; push_cast; ring
        rw [this]; exact v1.asIdeal.sub_mem hy hx_mem
      have hp_dvd_2a : (p : ℤ) ∣ 2 * a := hdvd_int (2 * a) h2a_mem
      have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      rcases hp_int.dvd_or_dvd hp_dvd_2a with hp2' | hpa
      · have : p ∣ 2 := by exact_mod_cast hp2'
        have := Nat.le_of_dvd (by norm_num) this; omega
      · have hp23' : (p : ℤ) ∣ 23 := by
          have : (p : ℤ) ∣ a ^ 2 := dvd_trans hpa (dvd_pow_self a (by norm_num))
          have hsub := dvd_sub hp_dvd_sum this
          simpa using hsub
        have : p ∣ 23 := by exact_mod_cast hp23'
        have := Nat.le_of_dvd (by norm_num) this; omega
    have hxy_span : Ideal.span {x} * Ideal.span {y} ≤ v1.asIdeal * v1.asIdeal := by
      rw [Ideal.span_singleton_mul_span_singleton, ← hsq, Ideal.span_le, Set.singleton_subset_iff]
      obtain ⟨q, hq⟩ := hp_dvd_sum
      change x * y ∈ Ideal.span {(p : 𝓞 F23)}
      rw [hxy, hq, Int.cast_mul, Int.cast_natCast, Ideal.mem_span_singleton]
      exact ⟨-(q : 𝓞 F23), by ring⟩
    obtain ⟨A, hA⟩ := Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx_mem))
    have hAy : A * Ideal.span {y} ≤ v1.asIdeal := by
      have h1 : v1.asIdeal * (A * Ideal.span {y}) ≤ v1.asIdeal * v1.asIdeal := by
        rw [← mul_assoc, ← hA]; exact hxy_span
      have h1' : v1.asIdeal * v1.asIdeal ∣ v1.asIdeal * (A * Ideal.span {y}) := Ideal.dvd_iff_le.mpr h1
      exact Ideal.dvd_iff_le.mp (mul_dvd_mul_iff_left v1.ne_bot |>.mp h1')
    have hA_le : A ≤ v1.asIdeal := by
      rcases v1.isPrime.mul_le.mp hAy with h | h
      · exact h
      · exfalso; exact hy_nmem (Ideal.span_le.mp h rfl)
    have hx_in_p : x ∈ Ideal.span {(p : 𝓞 F23)} := by
      rw [hsq]
      have : Ideal.span {x} ≤ v1.asIdeal * v1.asIdeal := by
        rw [hA]; exact Ideal.mul_mono le_rfl hA_le
      exact Ideal.span_le.mp this rfl
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hx_in_p
    have hcoord := congrArg (fun z => basisO.repr z 1) hq
    have hx_mkO : x = mkO (-1 - a) 2 := by
      dsimp [x]; apply Subtype.ext; change (2 * ωF - 1 - (a : F23) : F23) = (-1 - a : ℤ) + 2 * ωF
      push_cast; ring
    have hbasis_x : basisO.repr x 1 = 2 := by
      rw [hx_mkO]; exact (basisO_repr_mkO (-1 - a) 2).2
    have hbasis_pq : basisO.repr ((p : 𝓞 F23) * q) 1 = (p : ℤ) * basisO.repr q 1 := by
      have : (p : 𝓞 F23) * q = (p : ℤ) • q := by simp
      rw [this, map_zsmul]; simp
    rw [hbasis_x, hbasis_pq] at hcoord
    have hp_dvd2 : (p : ℤ) ∣ 2 := ⟨basisO.repr q 1, hcoord⟩
    have : p ∣ 2 := by exact_mod_cast hp_dvd2
    have := Nat.le_of_dvd (by norm_num) this; omega
  have hideal_eq : ∀ {A B : Ideal (𝓞 F23)}, A ≤ B → A.absNorm = B.absNorm → B.absNorm ≠ 0 → A = B := by
    intro A B hAB hN hB0
    obtain ⟨M, hM⟩ := Ideal.dvd_iff_le.mpr hAB
    have hM1 : M.absNorm = 1 := by
      have hm : B.absNorm * M.absNorm = B.absNorm := by rw [← map_mul, ← hM, hN]
      have hpos : 0 < B.absNorm := Nat.pos_of_ne_zero hB0
      nlinarith
    rw [hM, Ideal.absNorm_eq_one_iff.mp hM1, Ideal.mul_top]
  refine ⟨J, hJ, hJ_norm, hv1_ne_J, fun I hIn => ?_⟩
  have hpI : (p : 𝓞 F23) ∈ I := by
    have hfin : Finite (𝓞 F23 ⧸ I) :=
      Nat.finite_of_card_ne_zero (by rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, hIn]; exact hp.ne_zero)
    let _ : Fintype (𝓞 F23 ⧸ I) := Fintype.ofFinite _
    have hcard : Fintype.card (𝓞 F23 ⧸ I) = p := by
      rw [← Nat.card_eq_fintype_card, ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, hIn]
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast, ← hcard]
    obtain ⟨k, hk⟩ := addOrderOf_dvd_card (x := (1 : 𝓞 F23 ⧸ I))
    rw [hk, Nat.cast_mul]
    have h0 : ((addOrderOf (1 : 𝓞 F23 ⧸ I) : ℕ) : 𝓞 F23 ⧸ I) = 0 := by
      rw [← nsmul_one, addOrderOf_nsmul_eq_zero]
    rw [h0, zero_mul]
  have hI_prime : I.IsPrime := by
    have hI_max : I.IsMaximal := by
      rw [Ideal.isMaximal_iff]
      constructor
      · intro h1
        have htop : I = ⊤ := (Ideal.eq_top_iff_one I).mpr h1
        have := Ideal.absNorm_top (S := 𝓞 F23); rw [← htop, hIn] at this; exact hp.ne_one this
      · intro K x hIK hxI hxK
        have hK_dvd : K ∣ I := Ideal.dvd_iff_le.mpr hIK
        obtain ⟨M, hM⟩ := hK_dvd
        have hm : K.absNorm * M.absNorm = p := by rw [← map_mul, ← hM, hIn]
        rcases (Nat.dvd_prime hp).mp ⟨M.absNorm, hm.symm⟩ with hK1 | hKp
        · rw [Ideal.absNorm_eq_one_iff.mp hK1]; exact Submodule.mem_top
        · exfalso
          have hM1 : M.absNorm = 1 := by nlinarith [hp.pos]
          have hKI : K = I := by rw [hM, Ideal.absNorm_eq_one_iff.mp hM1, Ideal.mul_top]
          exact hxI (hKI ▸ hxK)
    exact hI_max.isPrime
  have hmul_le : v1.asIdeal * J ≤ I := by
    rw [← hJ, Ideal.span_le, Set.singleton_subset_iff]; exact hpI
  rcases hI_prime.mul_le.mp hmul_le with h1 | h2
  · left; exact (hideal_eq h1 (hv1_norm.trans hIn.symm) (by rw [hIn]; exact hp.ne_zero)).symm
  · right; exact (hideal_eq h2 (hJ_norm.trans hIn.symm) (by rw [hIn]; exact hp.ne_zero)).symm

/-- Frobenius cycle-type proof that `aCoeff p = wCubic p` for every prime `p ≥ 24`. -/
theorem aCoeff_prime_eq_wCubic {p : ℕ} (hp : Nat.Prime p) (hp24 : 24 ≤ p) :
    aCoeff p = wCubic p := by
  have _ : CFT.Reciprocity := cftFull.toReciprocity
  have _ : Fact p.Prime := ⟨hp⟩
  have hp23 : p ≠ 23 := by omega
  have hp2 : p ≠ 2 := by omega
  let ι : qbar →+* Qpbar p := Classical.arbitrary _
  obtain ⟨g, hg⟩ := exists_geoFrobAt ⊥ ι
  have hg_frob : IsGeoFrob g p := by simpa [IsGeoFrobAt] using hg
  -- The 3 roots of `X³ - X - 1` in `Qpbar p`.
  let r : Fin 3 → Qpbar p := fun i => ι (inclAlg L23 (rootL i))
  have hfac : (Polynomial.X - Polynomial.C (r 0)) * (Polynomial.X - Polynomial.C (r 1)) *
      (Polynomial.X - Polynomial.C (r 2)) = Polynomial.X ^ 3 - Polynomial.X - 1 := by
    have hf := congrArg (Polynomial.map (ι.comp (inclAlg L23))) (poly_factor_in_ring αL_cube δL_sq)
    simpa [r, rootL, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow] using hf
  have hr_cube : ∀ i : Fin 3, (r i) ^ 3 = r i + 1 := fun i => by
    have h0 : r 0 ^ 3 = r 0 + 1 := by
      have hev := congrArg (Polynomial.eval (r 0)) hfac
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_one] at hev
      linear_combination -hev
    have h1 : r 1 ^ 3 = r 1 + 1 := by
      have hev := congrArg (Polynomial.eval (r 1)) hfac
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_one] at hev
      linear_combination -hev
    have h2 : r 2 ^ 3 = r 2 + 1 := by
      have hev := congrArg (Polynomial.eval (r 2)) hfac
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_one] at hev
      linear_combination -hev
    match i with
    | 0 => exact h0
    | 1 => exact h1
    | 2 => exact h2
  have hr_norm : ∀ i : Fin 3, ‖r i‖ ≤ 1 := fun i => norm_le_one_of_cubic_root (hr_cube i)
  have hr_inj : Function.Injective r := by
    intro i j hij
    by_contra hne
    have hdisc0 : ((r 0 - r 1) * (r 0 - r 2) * (r 1 - r 2)) ^ 2 = 0 := by
      fin_cases i <;> fin_cases j <;> simp_all
    have h23 : (-23 : Qpbar p) ≠ 0 := by
      rw [neg_ne_zero]; exact_mod_cast (show (23 : ℚ) ≠ 0 by norm_num)
    obtain ⟨hs1, hs2, _⟩ := cubic_vieta hfac
    have h1 : (r 0 - r 1) * (r 0 - r 2) = 3 * (r 0) ^ 2 - 1 := by
      have h23' : r 1 + r 2 = -r 0 := by linear_combination hs1
      have hp23' : r 1 * r 2 = (r 0) ^ 2 - 1 := by linear_combination hs2 - r 0 * h23'
      linear_combination -r 0 * h23' + hp23'
    have h2 : (r 1 - r 2) ^ 2 = 4 - 3 * (r 0) ^ 2 := by
      have h23' : r 1 + r 2 = -r 0 := by linear_combination hs1
      have hp23' : r 1 * r 2 = (r 0) ^ 2 - 1 := by linear_combination hs2 - r 0 * h23'
      linear_combination (r 1 + r 2 - r 0) * h23' - 4 * hp23'
    have hid := cubic_disc_identity (r 0)
    have h3 : (r 0) ^ 3 - r 0 - 1 = 0 := by linear_combination hr_cube 0
    rw [h3, mul_zero, zero_mul] at hid
    have hdisc : ((r 0 - r 1) * (r 0 - r 2) * (r 1 - r 2)) ^ 2 = -23 := by
      calc ((r 0 - r 1) * (r 0 - r 2) * (r 1 - r 2)) ^ 2
          = ((r 0 - r 1) * (r 0 - r 2)) ^ 2 * (r 1 - r 2) ^ 2 := by ring
        _ = (3 * (r 0) ^ 2 - 1) ^ 2 * (4 - 3 * (r 0) ^ 2) := by rw [h1, h2]
        _ = -23 := by linear_combination hid
    exact h23 (hdisc.symm.trans hdisc0)
  have hr_dist : ∀ i j : Fin 3, i ≠ j → ‖r i - r j‖ = 1 := fun i j hij => by
    have hne : r i ≠ r j := fun h => hij (hr_inj h)
    have h01 : ‖r 0 - r 1‖ = 1 :=
      norm_sub_eq_one_of_cubic_roots hp23 hfac (fun h => by exact absurd (hr_inj h) (by decide))
    have h02 : ‖r 0 - r 2‖ = 1 :=
      norm_sub_eq_one_of_cubic_roots hp23 (r₃ := r 1) (by rw [← hfac]; ring)
        (fun h => by exact absurd (hr_inj h) (by decide))
    have h12 : ‖r 1 - r 2‖ = 1 :=
      norm_sub_eq_one_of_cubic_roots hp23 (r₃ := r 0) (by rw [← hfac]; ring)
        (fun h => by exact absurd (hr_inj h) (by decide))
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact h01
    · exact h02
    · rw [norm_sub_rev]; exact h01
    · exact absurd rfl hij
    · exact h12
    · rw [norm_sub_rev]; exact h02
    · rw [norm_sub_rev]; exact h12
    · exact absurd rfl hij
  -- `g` permutes `{r 0, r 1, r 2}` via a permutation `π : Equiv.Perm (Fin 3)`.
  have hg_mem : ∀ i : Fin 3, ∃ j : Fin 3, g (r i) = r j := fun i => by
    have h3 : (g (r i)) ^ 3 = g (r i) + 1 := by simpa using congrArg g (hr_cube i)
    have hev : Polynomial.eval (g (r i))
        ((Polynomial.X - Polynomial.C (r 0)) * (Polynomial.X - Polynomial.C (r 1)) *
          (Polynomial.X - Polynomial.C (r 2))) = 0 := by
      rw [hfac]; simp; linear_combination h3
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      mul_eq_zero, sub_eq_zero] at hev
    rcases hev with (h | h) | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
  let πFun : Fin 3 → Fin 3 := fun i => (hg_mem i).choose
  have hπ_spec : ∀ i : Fin 3, g (r i) = r (πFun i) := fun i => (hg_mem i).choose_spec
  have hπ_inj : Function.Injective πFun := fun i j hij =>
    hr_inj (g.injective (by rw [hπ_spec i, hπ_spec j, hij]))
  let π : Equiv.Perm (Fin 3) := Equiv.ofBijective πFun (Finite.injective_iff_bijective.mp hπ_inj)
  -- Step 1: Count of roots of `z³ ≡ z + 1 (mod p)` equals number of fixed points of `π`.
  have hcard_roots : ((Finset.range p).filter fun z => z ^ 3 % p = (z + 1) % p).card =
      (Finset.univ.filter fun i : Fin 3 => π i = i).card := by
    let rInt : Fin 3 → integers (Qpbar p) := fun i => ⟨r i, hr_norm i⟩
    let rbar : Fin 3 → res (Qpbar p) := fun i => IsLocalRing.residue (integers (Qpbar p)) (rInt i)
    have hrbar_inj : Function.Injective rbar := fun i j hij => by
      by_contra hne
      have hlt : ‖rInt i - rInt j‖ < 1 := Local.residue_eq_iff_norm.mp hij
      have hlt' : ‖r i - r j‖ < 1 := hlt
      rw [hr_dist i j hne] at hlt'
      exact lt_irrefl 1 hlt'
    have hrbar_frob : ∀ i : Fin 3, (rbar (π i)) ^ p = rbar i := fun i => by
      have h1 : ‖g (r i) ^ p - r i‖ < 1 := hg_frob (r i) (hr_norm i)
      rw [hπ_spec i] at h1
      have h1' : ‖rInt (π i) ^ p - rInt i‖ < 1 := h1
      have h2 := (Local.residue_eq_iff_norm (x := rInt (π i) ^ p) (y := rInt i)).mpr h1'
      simpa [rbar, map_pow] using h2
    -- `π i = i ↔ (rbar i)^p = rbar i`!
    have hfix_iff : ∀ i : Fin 3, π i = i ↔ (rbar i) ^ p = rbar i := fun i => by
      constructor
      · intro h; have := hrbar_frob i; rw [h] at this; exact this
      · intro h
        have h1 := hrbar_frob i
        rw [← h] at h1
        have hchar : CharP (res (Qpbar p)) p := inferInstance
        have hinj : Function.Injective (frobenius (res (Qpbar p)) p) := frobenius_inj _ p
        exact hrbar_inj (hinj (by simpa only [frobenius_def] using h1))
    -- `emb : ZMod p →+* res (Qpbar p)` is injective, and its range is `{x | x^p = x}`.
    let emb : ZMod p →+* res (Qpbar p) := ZMod.castHom (dvd_refl p) (res (Qpbar p))
    have hemb_inj : Function.Injective emb := RingHom.injective emb
    have hmem_range_iff : ∀ x : res (Qpbar p), x ^ p = x ↔ x ∈ Set.range emb := fun x => by
      constructor
      · intro hx
        let P : Polynomial (res (Qpbar p)) := Polynomial.X ^ p - Polynomial.X
        have hP_ne : P ≠ 0 := by
          intro h0
          have hc := congrArg (fun q => q.coeff 1) h0
          simp only [P, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X,
            Polynomial.coeff_zero] at hc
          have hp1 : 1 ≠ p := hp.one_lt.ne
          simp [hp1] at hc
        have hP_deg : P.natDegree ≤ p := by
          unfold P
          exact (Polynomial.natDegree_sub_le _ _).trans
            (max_le (by simp) (by simp; exact hp.one_lt.le))
        have hsub : Finset.univ.image emb ⊆ P.roots.toFinset := by
          intro y hy
          obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hy
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot]
          simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, ← map_pow,
            ZMod.pow_card, sub_self]
        have hcard_le : (P.roots.toFinset).card ≤ p :=
          (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' P).trans hP_deg)
        have hcard_img : (Finset.univ.image emb).card = p := by
          rw [Finset.card_image_of_injective _ hemb_inj, Finset.card_univ, ZMod.card]
        have heq_set : Finset.univ.image emb = P.roots.toFinset :=
          Finset.eq_of_subset_of_card_le hsub (by omega)
        have hxmem : x ∈ P.roots.toFinset := by
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot]
          simp [P, hx]
        rw [← heq_set, Finset.mem_image] at hxmem
        obtain ⟨a, _, rfl⟩ := hxmem
        exact ⟨a, rfl⟩
      · rintro ⟨a, rfl⟩
        rw [← map_pow, ZMod.pow_card]
    -- Also `emb a` is a root of `X³ - X - 1` iff `emb a ∈ Set.range rbar`.
    have hfac_res : (Polynomial.X - Polynomial.C (rbar 0)) * (Polynomial.X - Polynomial.C (rbar 1)) *
        (Polynomial.X - Polynomial.C (rbar 2)) = Polynomial.X ^ 3 - Polynomial.X - 1 := by
      obtain ⟨hs1, hs2, hs3⟩ := cubic_vieta hfac
      have hc0 : rbar 0 + rbar 1 + rbar 2 = 0 := by
        have hres := congrArg (IsLocalRing.residue (integers (Qpbar p)))
          (show rInt 0 + rInt 1 + rInt 2 = 0 from Subtype.ext hs1)
        simpa [rbar] using hres
      have hc1 : rbar 0 * rbar 1 + rbar 0 * rbar 2 + rbar 1 * rbar 2 = -1 := by
        have hres := congrArg (IsLocalRing.residue (integers (Qpbar p)))
          (show rInt 0 * rInt 1 + rInt 0 * rInt 2 + rInt 1 * rInt 2 = -1 from Subtype.ext hs2)
        simpa [rbar] using hres
      have hc2 : rbar 0 * rbar 1 * rbar 2 = 1 := by
        have hres := congrArg (IsLocalRing.residue (integers (Qpbar p)))
          (show rInt 0 * rInt 1 * rInt 2 = 1 from Subtype.ext hs3)
        simpa [rbar] using hres
      calc (Polynomial.X - Polynomial.C (rbar 0)) * (Polynomial.X - Polynomial.C (rbar 1)) *
            (Polynomial.X - Polynomial.C (rbar 2))
          = Polynomial.X ^ 3 - Polynomial.C (rbar 0 + rbar 1 + rbar 2) * Polynomial.X ^ 2 +
              Polynomial.C (rbar 0 * rbar 1 + rbar 0 * rbar 2 + rbar 1 * rbar 2) * Polynomial.X -
              Polynomial.C (rbar 0 * rbar 1 * rbar 2) := by
            simp only [map_add, map_mul]; ring
        _ = Polynomial.X ^ 3 - Polynomial.X - 1 := by
            rw [hc0, hc1, hc2, map_zero, map_neg, map_one]; ring
    -- Bijection between `{z ∈ range p | z³ % p = (z + 1) % p}` and `{i : Fin 3 | π i = i}`.
    have hbij : ((Finset.range p).filter fun z => z ^ 3 % p = (z + 1) % p).card =
        (Finset.univ.filter fun i : Fin 3 => π i = i).card := by
      have hex_root : ∀ z, z ∈ (Finset.range p).filter (fun z => z ^ 3 % p = (z + 1) % p) →
          ∃ i : Fin 3, rbar i = emb (z : ZMod p) := fun z hz => by
        have ha3 : ((z : ZMod p) : ZMod p) ^ 3 = (z : ZMod p) + 1 := by
          have hz' := (Finset.mem_filter.mp hz).2
          rw [← ZMod.natCast_eq_natCast_iff'] at hz'
          simpa using hz'
        have hev : Polynomial.eval (emb (z : ZMod p))
            ((Polynomial.X - Polynomial.C (rbar 0)) * (Polynomial.X - Polynomial.C (rbar 1)) *
              (Polynomial.X - Polynomial.C (rbar 2))) = 0 := by
          rw [hfac_res]; simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
            Polynomial.eval_one, ← map_pow, ha3, map_add, map_one]; ring
        simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
          mul_eq_zero, sub_eq_zero] at hev
        rcases hev with (h | h) | h
        · exact ⟨0, h.symm⟩
        · exact ⟨1, h.symm⟩
        · exact ⟨2, h.symm⟩
      let f : ∀ z, z ∈ (Finset.range p).filter (fun z => z ^ 3 % p = (z + 1) % p) → Fin 3 :=
        fun z hz => (hex_root z hz).choose
      have hf_spec : ∀ z hz, rbar (f z hz) = emb (z : ZMod p) :=
        fun z hz => (hex_root z hz).choose_spec
      refine Finset.card_bij f ?_ ?_ ?_
      · intro z hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hfix_iff, hmem_range_iff]
        exact ⟨(z : ZMod p), (hf_spec z hz).symm⟩
      · intro z₁ hz₁ z₂ hz₂ heq
        have hlt1 : z₁ < p := Finset.mem_range.mp (Finset.mem_filter.mp hz₁).1
        have hlt2 : z₂ < p := Finset.mem_range.mp (Finset.mem_filter.mp hz₂).1
        have hemb_eq : emb (z₁ : ZMod p) = emb (z₂ : ZMod p) := by
          rw [← hf_spec z₁ hz₁, ← hf_spec z₂ hz₂, heq]
        have hz_eq : (z₁ : ZMod p) = (z₂ : ZMod p) := hemb_inj hemb_eq
        have hval := congrArg ZMod.val hz_eq
        rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hval
        exact hval
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        obtain ⟨a, ha⟩ := (hmem_range_iff (rbar i)).mp ((hfix_iff i).mp hi)
        have ha_mem : a.val ∈ (Finset.range p).filter (fun z => z ^ 3 % p = (z + 1) % p) := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr a.val_lt, ?_⟩
          have hri3 : (rbar i) ^ 3 = rbar i + 1 := by
            have hres := congrArg (IsLocalRing.residue (integers (Qpbar p)))
              (show rInt i ^ 3 = rInt i + 1 from Subtype.ext (hr_cube i))
            simpa [rbar] using hres
          have ha3 : a ^ 3 = a + 1 := hemb_inj (by rw [map_pow, map_add, map_one, ha]; exact hri3)
          rw [← ZMod.natCast_eq_natCast_iff']
          simpa [ZMod.natCast_zmod_val] using ha3
        refine ⟨a.val, ha_mem, hrbar_inj ?_⟩
        rw [hf_spec a.val ha_mem, ZMod.natCast_zmod_val, ha]
    exact hbij
  -- Step 2: Relate `g` on `ωF` to the sign of `π`, and compute `aCoeff p` in all 3 cycle types!
  let w0 : Qpbar p := 2 * ι (inclAlg F23 ωF) - 1
  have hw0_sq : w0 ^ 2 = -23 := by
    have hwF : (2 * ωF - 1) ^ 2 = -23 := ωF_two_sub_one_sq
    simpa only [w0, map_pow, map_sub, map_mul, map_neg, map_ofNat, map_one] using
      congrArg (fun x => ι (inclAlg F23 x)) hwF
  have hw0_ne : w0 ≠ 0 := by
    intro h0; rw [h0, zero_pow (by norm_num)] at hw0_sq
    exact (by norm_num : (-23 : ℚ) ≠ 0) (by exact_mod_cast hw0_sq.symm)
  have hvand_sq : ((r 0 - r 1) * (r 0 - r 2) * (r 1 - r 2)) ^ 2 = w0 ^ 2 := by
    rw [hw0_sq]
    obtain ⟨hs1, hs2, _⟩ := cubic_vieta hfac
    have h1 : (r 0 - r 1) * (r 0 - r 2) = 3 * (r 0) ^ 2 - 1 := by
      have h23' : r 1 + r 2 = -r 0 := by linear_combination hs1
      have hp23' : r 1 * r 2 = (r 0) ^ 2 - 1 := by linear_combination hs2 - r 0 * h23'
      linear_combination -r 0 * h23' + hp23'
    have h2 : (r 1 - r 2) ^ 2 = 4 - 3 * (r 0) ^ 2 := by
      have h23' : r 1 + r 2 = -r 0 := by linear_combination hs1
      have hp23' : r 1 * r 2 = (r 0) ^ 2 - 1 := by linear_combination hs2 - r 0 * h23'
      linear_combination (r 1 + r 2 - r 0) * h23' - 4 * hp23'
    have hid := cubic_disc_identity (r 0)
    have h3 : (r 0) ^ 3 - r 0 - 1 = 0 := by linear_combination hr_cube 0
    rw [h3, mul_zero, zero_mul] at hid
    calc ((r 0 - r 1) * (r 0 - r 2) * (r 1 - r 2)) ^ 2
        = ((r 0 - r 1) * (r 0 - r 2)) ^ 2 * (r 1 - r 2) ^ 2 := by ring
      _ = (3 * (r 0) ^ 2 - 1) ^ 2 * (4 - 3 * (r 0) ^ 2) := by rw [h1, h2]
      _ = -23 := by linear_combination hid
  -- `F23` is unramified at `p ≠ 23` (`inertia p ≤ localGal F23 ι`).
  have hF_unram : inertia p ≤ localGal F23 ι := by
    intro u hu
    rw [mem_localGal_F23_iff]
    have hsq : (ι (inclAlg F23 ωF)) ^ 2 = ι (inclAlg F23 ωF) - 6 := by
      simpa only [map_pow, map_sub, map_ofNat] using congrArg (fun x => ι (inclAlg F23 x)) ωF_sq
    have hω_norm : ‖ι (inclAlg F23 ωF)‖ ≤ 1 := by
      by_contra hgt; push Not at hgt
      have h6 : ‖(6 : Qpbar p)‖ ≤ 1 := by
        have hcast : (6 : Qpbar p) = algebraMap ℚ_[p] (Qpbar p) (6 : ℚ_[p]) :=
          (map_natCast (algebraMap ℚ_[p] (Qpbar p)) 6).symm
        rw [hcast, norm_algebraMap']
        exact Padic.norm_int_le_one 6
      have h1 : ‖ι (inclAlg F23 ωF) - 6‖ ≤ max ‖ι (inclAlg F23 ωF)‖ ‖(6 : Qpbar p)‖ := by
        simpa [sub_eq_add_neg, norm_neg] using IsUltrametricDist.norm_add_le_max (ι (inclAlg F23 ωF)) (-6)
      rw [max_eq_left (h6.trans hgt.le)] at h1
      have h2 : ‖ι (inclAlg F23 ωF)‖ ^ 2 ≤ ‖ι (inclAlg F23 ωF)‖ := by rw [← norm_pow, hsq]; exact h1
      nlinarith
    have hclose : ‖u (ι (inclAlg F23 ωF)) - ι (inclAlg F23 ωF)‖ < 1 :=
      (mem_inertia_iff_norm.mp hu) _ hω_norm
    have hu_sq : (u (ι (inclAlg F23 ωF))) ^ 2 = u (ι (inclAlg F23 ωF)) - 6 := by
      simpa only [map_pow, map_sub, map_ofNat] using congrArg u hsq
    have hfac2 : (u (ι (inclAlg F23 ωF)) - ι (inclAlg F23 ωF)) *
        (u (ι (inclAlg F23 ωF)) + ι (inclAlg F23 ωF) - 1) = 0 := by
      linear_combination hu_sq - hsq
    rcases mul_eq_zero.mp hfac2 with h | h
    · exact sub_eq_zero.mp h
    · exfalso
      have heq : u (ι (inclAlg F23 ωF)) - ι (inclAlg F23 ωF) = -w0 := by
        dsimp [w0]; linear_combination h
      rw [heq, norm_neg] at hclose
      have hnorm_w0 : ‖w0‖ = 1 := by
        have h23 : ‖(-23 : Qpbar p)‖ = 1 := by
          rw [norm_neg]
          have hcast : (23 : Qpbar p) = algebraMap ℚ_[p] (Qpbar p) (23 : ℚ_[p]) :=
            (map_natCast (algebraMap ℚ_[p] (Qpbar p)) 23).symm
          rw [hcast, norm_algebraMap']
          exact Padic.norm_natCast_eq_one_iff.mpr (hp.coprime_iff_not_dvd.mpr (by
            intro hdvd; exact hp23 ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp hdvd)))
        have hsq' : ‖w0‖ ^ 2 = 1 := by rw [← norm_pow, hw0_sq, h23]
        nlinarith [norm_nonneg w0, sq_nonneg (‖w0‖ - 1)]
      rw [hnorm_w0] at hclose
      exact lt_irrefl 1 hclose
  -- Check `g w0 = (Equiv.Perm.sign π : Qpbar p) * w0`!
  have hgw0_sign : g w0 = ((Equiv.Perm.sign π : ℤ) : Qpbar p) * w0 := by
    have hv : (r 0 - r 1) * (r 0 - r 2) * (r 1 - r 2) = w0 ∨
        (r 0 - r 1) * (r 0 - r 2) * (r 1 - r 2) = -w0 := sq_eq_sq_iff_eq_or_eq_neg.mp hvand_sq
    have hgv : g ((r 0 - r 1) * (r 0 - r 2) * (r 1 - r 2)) =
        ((Equiv.Perm.sign π : ℤ) : Qpbar p) * ((r 0 - r 1) * (r 0 - r 2) * (r 1 - r 2)) := by
      simp only [map_mul, map_sub, show ∀ i, g (r i) = r (π i) from hπ_spec]
      exact perm3_vandermonde r π
    rcases hv with h | h
    · rw [← h, hgv]
    · have h1 := congrArg g h
      rw [hgv, map_neg, h] at h1
      linear_combination h1
  -- Compute `aCoeff p = ∑_{I.absNorm = p} Φ23([I])` via `sum_classChar_ideals_eq_aCoeff`!
  have _ : Finite {I : Ideal (𝓞 F23) // I.absNorm = p} :=
    (Ring.HasFiniteQuotients.finite_absNorm_eq p).to_subtype
  let _ : Fintype {I : Ideal (𝓞 F23) // I.absNorm = p} := Fintype.ofFinite _
  have haCoeff_sum : (aCoeff p : ℂ) =
      ∑ I : {I : Ideal (𝓞 F23) // I.absNorm = p},
        (Φ23 (classOf (ne_bot_of_absNorm_ne_zero I.2 hp.ne_zero)) : ℂ) :=
    (sum_classChar_ideals_eq_aCoeff Φ23 Φ23_c2_ne_one hp.ne_zero).symm
  -- Helper: relate `g ∈ localGal F23 ι` to `(finPlace F23 ι).f = 1` and ideals of norm `p`.
  have hgF_iff_f1 : g ∈ localGal F23 ι ↔ (finPlace F23 ι).f = 1 := by
    have h1 := IsGeoFrob.pow_mem_iff (K := F23) (ι := ι) hg_frob hF_unram 1
    rw [pow_one, Local.resDeg_eq_f, Nat.dvd_one] at h1
    exact h1
  -- Case split on `Equiv.Perm.sign π`:
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hsign | hsign
  · -- Even permutation (`π = 1` or 3-cycle): `g ∈ localGal F23 ι`, so `v₁ = finPlace F23 ι` has `f = 1`.
    have hgF : g ∈ localGal F23 ι := by
      rw [mem_localGal_F23_iff]
      have h1 : g w0 = w0 := by rw [hgw0_sign, hsign]; simp
      have h2 : g w0 = 2 * g (ι (inclAlg F23 ωF)) - 1 := by
        dsimp [w0]; rw [map_sub, map_mul, map_ofNat, map_one]
      have h3 : (2 : Qpbar p) * g (ι (inclAlg F23 ωF)) = 2 * ι (inclAlg F23 ωF) := by
        dsimp [w0] at h1; linear_combination h1 - h2
      exact mul_left_cancel₀ (by norm_num : (2 : Qpbar p) ≠ 0) h3
    have hf1 : (finPlace F23 ι).f = 1 := hgF_iff_f1.mp hgF
    let v1 : FinPlace F23 := finPlace F23 ι
    have hv1_norm : v1.asIdeal.absNorm = p := by
      rw [FinPlace.absNorm_eq, hf1, pow_one]
      exact Local.resPrime_finPlace F23 ι
    -- Since `(p)` has norm `p²` and `v1` has norm `p`, `(p) = v1 * J` with `J.absNorm = p` and `J ≠ v1`.
    obtain ⟨J, hJ, hJ_norm, hv1_ne_J, hset_p⟩ := split_prime_ideals_F23 hp hp24 v1 hv1_norm
    have hJ0 : J ≠ ⊥ := ne_bot_of_absNorm_ne_zero hJ_norm hp.ne_zero
    -- Hence `aCoeff p = Φ23([v1]) + Φ23([J]) = ψ23.euler v1 + (ψ23.euler v1)⁻¹`!
    have haCoeff_eq : (aCoeff p : ℂ) = (ψ23.euler v1 : ℂ) + (ψ23.euler v1 : ℂ)⁻¹ := by
      let x1 : {I : Ideal (𝓞 F23) // I.absNorm = p} := ⟨v1.asIdeal, hv1_norm⟩
      let x2 : {I : Ideal (𝓞 F23) // I.absNorm = p} := ⟨J, hJ_norm⟩
      have huniv : (Finset.univ : Finset {I : Ideal (𝓞 F23) // I.absNorm = p}) = {x1, x2} := by
        ext ⟨I, hIn⟩
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, true_iff]
        exact hset_p I hIn
      have hxne : x1 ≠ x2 := fun h => hv1_ne_J (congrArg Subtype.val h)
      rw [haCoeff_sum, huniv, Finset.sum_pair hxne]
      have hΦv1 : (Φ23 (classOf (ne_bot_of_absNorm_ne_zero x1.2 hp.ne_zero)) : ℂ) = (ψ23.euler v1 : ℂ) :=
        Φ23_classOf_finPlace v1
      have hΦJ : (Φ23 (classOf (ne_bot_of_absNorm_ne_zero x2.2 hp.ne_zero)) : ℂ) = (ψ23.euler v1 : ℂ)⁻¹ := by
        have hmul1 : classOf v1.ne_bot * classOf hJ0 = 1 := by
          rw [← classOf_mul, show classOf (mul_ne_zero v1.ne_bot hJ0) =
            classOf (Ideal.span_singleton_eq_bot.not.mpr (by exact_mod_cast hp.ne_zero : (p : 𝓞 F23) ≠ 0)) by
              congr 1; exact hJ.symm]
          exact classOf_span_singleton (by exact_mod_cast hp.ne_zero : (p : 𝓞 F23) ≠ 0)
        have hinv : classOf (ne_bot_of_absNorm_ne_zero x2.2 hp.ne_zero) = (classOf v1.ne_bot)⁻¹ :=
          eq_inv_of_mul_eq_one_right hmul1
        rw [hinv, map_inv, Units.val_inv_eq_inv_val, Φ23_classOf_finPlace v1]
      rw [hΦv1, hΦJ]
    -- Compute `ψ23.euler v1` via `Match.euler` at `g` (`IsGeoFrobAt F23 ι g` by `baseChange`)!
    have hgF_frob : IsGeoFrobAt F23 ι g := hg.baseChange bot_le hgF
    have hσF : IsGeoFrobK F23 ι (resK F23 ι ⟨g, hgF⟩) := ⟨g, hgF_frob, rfl⟩
    have heul_v1 : ψ23.euler v1 = χ23 (resK F23 ι ⟨g, hgF⟩)⁻¹ :=
      match_χ23_ψ23.euler ι (ψ23_unramified v1) (g := (resK F23 ι ⟨g, hgF⟩)⁻¹) (by simpa using hσF)
    -- Now check the two even cases: `π = 1` (3 fixed points) vs `π ≠ 1` (3-cycle, 0 fixed points).
    by_cases hπ1 : π = 1
    · have hcard3 : ((Finset.range p).filter fun z => z ^ 3 % p = (z + 1) % p).card = 3 := by
        rw [hcard_roots, hπ1]; decide
      have hgL : g ∈ localGal L23 ι := by
        rw [mem_localGal_L23_iff]
        refine ⟨by rw [inclAlg_ωL_eq]; exact (mem_localGal_F23_iff ι g).mp hgF, ?_⟩
        have := hπ_spec 0
        change g (ι (inclAlg L23 αL)) = r (π 0) at this
        rw [hπ1] at this; exact this
      have hχ1 : χ23 (resK F23 ι ⟨g, hgF⟩) = 1 := by
        have hmem : resK F23 ι ⟨g, hgF⟩ ∈ GKrel F23 L23 := hgL
        rw [← χ23_ker] at hmem; exact hmem
      have heul1 : ψ23.euler v1 = 1 := by rw [heul_v1, map_inv, hχ1, inv_one]
      have h1c : ((1 : qbar) : ℂ) = 1 := map_one (algebraMap qbar ℂ)
      rw [heul1, h1c, inv_one] at haCoeff_eq
      unfold wCubic; rw [hcard3]
      have ha2 : aCoeff p = 2 := by
        have : (aCoeff p : ℂ) = (2 : ℝ) := by norm_num at haCoeff_eq ⊢; exact haCoeff_eq
        exact Complex.ofReal_injective this
      push_cast; linarith
    · obtain ⟨hcard0', hπ0_ne⟩ := perm3_fixed_card_of_sign_one_ne_one π hsign hπ1
      have hcard0 : ((Finset.range p).filter fun z => z ^ 3 % p = (z + 1) % p).card = 0 :=
        hcard_roots.trans hcard0'
      have hgL_not : g ∉ localGal L23 ι := by
        intro hgL
        have hfix := ((mem_localGal_L23_iff ι g).mp hgL).2
        have := hπ_spec 0
        change g (ι (inclAlg L23 αL)) = r (π 0) at this
        rw [hfix] at this
        exact hπ0_ne (hr_inj this.symm)
      have heul_ne1 : ψ23.euler v1 ≠ 1 := by
        intro h1
        rw [heul_v1, map_inv, inv_eq_one] at h1
        have hmem : resK F23 ι ⟨g, hgF⟩ ∈ GKrel F23 L23 := by rw [← χ23_ker]; exact h1
        exact hgL_not hmem
      have hω3 : (ψ23.euler v1 : ℂ) ^ 3 = 1 := by
        have h3 : (ψ23 ^ 3).euler v1 = 1 := by rw [ψ23_pow_three]; simp
        rw [(ψ23_unramified v1).euler_pow] at h3; exact_mod_cast h3
      have hω_ne : (ψ23.euler v1 : ℂ) ≠ 1 := fun h => heul_ne1 (by exact_mod_cast h)
      have hω_inv : (ψ23.euler v1 : ℂ)⁻¹ = (ψ23.euler v1 : ℂ) ^ 2 := by
        field_simp [ψ23_euler_ne_zero v1]; exact hω3.symm
      have hsum_ω : (ψ23.euler v1 : ℂ) + (ψ23.euler v1 : ℂ) ^ 2 = -1 := by
        have hfac' : ((ψ23.euler v1 : ℂ) - 1) * ((ψ23.euler v1 : ℂ) ^ 2 + (ψ23.euler v1 : ℂ) + 1) = 0 := by
          linear_combination hω3
        have h0 := (mul_eq_zero.mp hfac').resolve_left (sub_ne_zero.mpr hω_ne)
        linear_combination h0
      rw [hω_inv, hsum_ω] at haCoeff_eq
      unfold wCubic; rw [hcard0]
      have ha_neg1 : aCoeff p = -1 := by
        have : (aCoeff p : ℂ) = (-1 : ℝ) := by push_cast; exact haCoeff_eq
        exact Complex.ofReal_injective this
      push_cast; linarith
  · -- Odd permutation (transposition): 1 fixed point (`wCubic p = 0`), `g ∉ localGal F23 ι`,
    -- so `p` is inert in `F23` (no ideal of norm `p`), hence `aCoeff p = 0`!
    have hcard1 : ((Finset.range p).filter fun z => z ^ 3 % p = (z + 1) % p).card = 1 :=
      hcard_roots.trans (perm3_fixed_card_of_sign_neg_one π hsign)
    have hgF_not : g ∉ localGal F23 ι := by
      intro hgF
      have hfix := (mem_localGal_F23_iff ι g).mp hgF
      have h1 : g w0 = w0 := by
        change g (2 * ι (inclAlg F23 ωF) - 1) = 2 * ι (inclAlg F23 ωF) - 1
        rw [map_sub, map_mul, map_ofNat, map_one, hfix]
      rw [hgw0_sign, hsign] at h1
      have h2 : (2 : Qpbar p) * w0 = 0 := by
        simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul] at h1
        linear_combination -h1
      exact hw0_ne ((mul_eq_zero.mp h2).resolve_left (by norm_num))
    have hf_ne1 : (finPlace F23 ι).f ≠ 1 := fun hf1 => hgF_not (hgF_iff_f1.mpr hf1)
    have hno_ideal : IsEmpty {I : Ideal (𝓞 F23) // I.absNorm = p} := by
      refine ⟨fun ⟨I, hIn⟩ => ?_⟩
      have hI_max : I.IsMaximal := by
        rw [Ideal.isMaximal_iff]
        constructor
        · intro h1
          have htop : I = ⊤ := (Ideal.eq_top_iff_one I).mpr h1
          have := Ideal.absNorm_top (S := 𝓞 F23); rw [← htop, hIn] at this; exact hp.ne_one this
        · intro K x hIK hxI hxK
          obtain ⟨M, hM⟩ := Ideal.dvd_iff_le.mpr hIK
          have hm : K.absNorm * M.absNorm = p := by rw [← map_mul, ← hM, hIn]
          rcases (Nat.dvd_prime hp).mp ⟨M.absNorm, hm.symm⟩ with hK1 | hKp
          · rw [Ideal.absNorm_eq_one_iff.mp hK1]; exact Submodule.mem_top
          · exfalso
            have hM1 : M.absNorm = 1 := by nlinarith [hp.pos]
            have hKI : K = I := by rw [hM, Ideal.absNorm_eq_one_iff.mp hM1, Ideal.mul_top]
            exact hxI (hKI ▸ hxK)
      let v : FinPlace F23 := ⟨I, hI_max.isPrime, ne_bot_of_absNorm_ne_zero hIn hp.ne_zero⟩
      have hv_f1 : v.f = 1 := by
        have h := FinPlace.absNorm_eq v
        change I.absNorm = v.resPrime.val ^ v.f at h
        rw [hIn] at h
        have hv_pos : 0 < v.f := v.f_pos
        by_contra hne
        have hge2 : 2 ≤ v.f := by omega
        have hle : v.resPrime.val ^ 2 ≤ p := h ▸ Nat.pow_le_pow_right v.resPrime.prop.pos hge2
        have hdvd : v.resPrime.val ∣ p := by
          rw [h]; exact dvd_pow_self _ hv_pos.ne'
        have heq : v.resPrime.val = p := (Nat.prime_dvd_prime_iff_eq v.resPrime.prop hp).mp hdvd
        rw [heq] at hle
        nlinarith [hp.two_le]
      have hv_res : v.resPrime.val = p := by
        have h := FinPlace.absNorm_eq v
        change I.absNorm = v.resPrime.val ^ v.f at h
        rw [hIn, hv_f1, pow_one] at h; exact h.symm
      have _ : IsGalois ℚ F23 := by
        have hnorm : Normal ℚ F23 := by
          have _ : Polynomial.IsSplittingField ℚ F23 polyF23 := by
            constructor
            · rw [Polynomial.splits_iff_exists_multiset]
              refine ⟨Multiset.ofList [ωF, 1 - ωF], ?_⟩
              rw [(polyF23_monic.map (algebraMap ℚ F23)).leadingCoeff, map_one, one_mul]
              simp only [Multiset.map_coe, List.map_cons, List.map_nil, Multiset.prod_coe,
                List.prod_cons, List.prod_nil, mul_one]
              calc Polynomial.map (algebraMap ℚ F23) polyF23
                  = Polynomial.X ^ 2 - Polynomial.X + Polynomial.C 6 := by simp [polyF23]
                _ = (Polynomial.X - Polynomial.C ωF) * (Polynomial.X - Polynomial.C (1 - ωF)) := by
                    have h6 : ωF * (1 - ωF) = 6 := by linear_combination -ωF_sq
                    rw [← h6, map_mul, map_sub, map_one]; ring
            · rw [eq_top_iff]; intro x _
              obtain ⟨q1, q2, rfl⟩ := F23_eq_rat_add_mul x
              have hω_mem : ωF ∈ Algebra.adjoin ℚ (polyF23.rootSet F23) := by
                refine Algebra.subset_adjoin ?_
                rw [Polynomial.mem_rootSet_of_ne polyF23_monic.ne_zero]
                simp only [polyF23, map_add, map_sub, map_pow, Polynomial.aeval_X, map_ofNat]
                apply Subtype.ext
                change ωC ^ 2 - ωC + 6 = 0
                simpa [polyF23] using polyF23_aeval_ωC
              exact Subalgebra.add_mem _ (Subalgebra.algebraMap_mem _ q1)
                (Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ q2) hω_mem)
          exact Normal.of_isSplittingField polyF23
        exact { to_isSeparable := inferInstance, to_normal := hnorm }
      have hcomap_eq : v.comap (algebraMap ℚ F23) = (finPlace F23 ι).comap (algebraMap ℚ F23) := by
        have h1 : (v.comap (algebraMap ℚ F23)).resPrime.val = p := by
          rw [FinPlace.resPrime_comap]; exact hv_res
        have h2 : ((finPlace F23 ι).comap (algebraMap ℚ F23)).resPrime.val = p := by
          rw [FinPlace.resPrime_comap]; exact Local.resPrime_finPlace F23 ι
        exact congrArg Subtype.val (Subsingleton.elim
          (⟨v.comap (algebraMap ℚ F23), h1⟩ : PPlace ℚ p)
          ⟨(finPlace F23 ι).comap (algebraMap ℚ F23), h2⟩)
      obtain ⟨σ, hσ⟩ := FinPlace.exists_smul (K := ℚ) hcomap_eq
      have hf_eq : (finPlace F23 ι).f = v.f := by
        rw [← hσ]; exact FinPlace.f_smul σ v
      exact hf_ne1 (hf_eq.trans hv_f1)
    have h0 : (aCoeff p : ℂ) = 0 := by
      rw [haCoeff_sum]
      exact Finset.sum_eq_zero fun x _ => (hno_ideal.false x).elim
    unfold wCubic; rw [hcard1]
    have ha0 : aCoeff p = 0 := Complex.ofReal_injective (by simpa using h0)
    push_cast; linarith

/-! ## Section 7: Von Mangoldt-type coefficients `cCoeff` for `-logDeriv LFun` -/

private instance instFintypeFinPlaceDvd (n : ℕ) :
    Fintype {v : FinPlace F23 // v.asIdeal.absNorm ∣ n ∧ v.asIdeal.absNorm ≤ n} := by
  have hfin_I : Finite {I : Ideal (𝓞 F23) // I.absNorm ≤ n} := by
    have hsub : {I : Ideal (𝓞 F23) // I.absNorm ≤ n} ↪
        Σ k : Fin (n + 1), {I : Ideal (𝓞 F23) // I.absNorm = k.val} :=
      ⟨fun ⟨I, hle⟩ => ⟨⟨I.absNorm, Nat.lt_succ_of_le hle⟩, ⟨I, rfl⟩⟩,
       fun _ _ h => Subtype.ext (by
         have := congrArg (fun x => x.2.1) h; exact this)⟩
    have _ : ∀ k : Fin (n + 1), Finite {I : Ideal (𝓞 F23) // I.absNorm = k.val} :=
      fun k => (Ring.HasFiniteQuotients.finite_absNorm_eq k.val).to_subtype
    exact Finite.of_injective hsub hsub.injective
  haveI : Finite {v : FinPlace F23 // v.asIdeal.absNorm ∣ n ∧ v.asIdeal.absNorm ≤ n} :=
    Finite.of_injective
      (f := fun v : {v : FinPlace F23 // v.asIdeal.absNorm ∣ n ∧ v.asIdeal.absNorm ≤ n} =>
        (⟨v.1.asIdeal, v.2.2⟩ : {I : Ideal (𝓞 F23) // I.absNorm ≤ n}))
      (fun _ _ h => Subtype.ext (IsDedekindDomain.HeightOneSpectrum.ext
        (congrArg Subtype.val h)))
  exact Fintype.ofFinite _

/-- The real Dirichlet coefficient `cCoeff n` of `-logDeriv LFun s` for `1 < s.re`:
sum over places `v : FinPlace F23` and `m ≥ 1` with `N(v)^m = n` of `Re((ψ23.euler v)^m) * log(N v)`. -/
def cCoeff (n : ℕ) : ℝ :=
  if n ≤ 1 then 0 else
  ∑ v : {v : FinPlace F23 // v.asIdeal.absNorm ∣ n ∧ v.asIdeal.absNorm ≤ n},
    if ∃ m : ℕ, 1 ≤ m ∧ v.1.asIdeal.absNorm ^ m = n then
      (((ψ23.euler v.1 : ℂ) ^ (Nat.log v.1.asIdeal.absNorm n)).re) *
        Real.log (v.1.asIdeal.absNorm : ℝ)
    else 0

lemma cCoeff_zero : cCoeff 0 = 0 := by simp [cCoeff]
lemma cCoeff_one : cCoeff 1 = 0 := by simp [cCoeff]

/-- Helper: for any prime `p`, the unique finite place of `ℚ` above `p`. -/
private def ratPlace (p : ℕ) [Fact p.Prime] : PPlace ℚ p := Classical.arbitrary _

private lemma ratPlace_eq {p : ℕ} [Fact p.Prime] (v : FinPlace ℚ) (hv : v.resPrime.val = p) :
    v = (ratPlace p).val :=
  congrArg Subtype.val (Subsingleton.elim (⟨v, hv⟩ : PPlace ℚ p) (ratPlace p))

/-- Bound `|cCoeff n| ≤ 2 * Λ(n)` for all `n : ℕ`. -/
theorem abs_cCoeff_le (n : ℕ) : |cCoeff n| ≤ 2 * ArithmeticFunction.vonMangoldt n := by
  by_cases hn : n ≤ 1
  · rw [cCoeff, ite_eq_left hn, abs_zero]
    exact mul_nonneg (by norm_num) ArithmeticFunction.vonMangoldt_nonneg
  · rw [cCoeff, ite_eq_right hn]
    -- If `n` is not a prime power, every term is 0!
    by_cases hpp : IsPrimePow n
    · obtain ⟨p, k, hp_nat, hk_pos, hpk⟩ := hpp
      have hp : Nat.Prime p := Nat.prime_iff.mpr hp_nat
      have _ : Fact p.Prime := ⟨hp⟩
      have hΛ : ArithmeticFunction.vonMangoldt n = Real.log p := by
        rw [← hpk, ArithmeticFunction.vonMangoldt_apply_pow hk_pos.ne',
          ArithmeticFunction.vonMangoldt_apply_prime hp]
      rw [hΛ]
      let vp : FinPlace ℚ := (ratPlace p).val
      have hsum_f : ∑ w : FinPlace.Above (algebraMap ℚ F23) vp, w.val.f ≤ 2 := by
        have hsum := Place.sum_relDeg ℚ F23 (Place.fin vp)
        rw [finrank_F23] at hsum
        have hsum_eq : (∑ w : FinPlace.Above (algebraMap ℚ F23) vp, w.val.f) =
            ∑ w : Place.Above (algebraMap ℚ F23) (Place.fin vp),
              match w.val with | .fin u => u.f | .inf _ => 0 :=
          Fintype.sum_equiv (FinPlace.aboveEquiv (algebraMap ℚ F23) vp) _ _ (fun _ => rfl)
        rw [hsum_eq]
        refine (Finset.sum_le_sum fun w _ => ?_).trans (le_of_eq hsum)
        rcases w with ⟨w, hw⟩
        cases w with
        | inf u => cases hw
        | fin u =>
          dsimp only
          have hdeg_eq := Place.deg_eq hw
          rw [Place.rat_deg, one_mul] at hdeg_eq
          change u.f ≤ (Place.fin u).relDeg (algebraMap ℚ F23)
          rw [← hdeg_eq]
          change u.f ≤ u.e * u.f
          exact Nat.le_mul_of_pos_left u.f u.e_pos
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      -- Bound each term by `v.1.f * log p` when `v.1.resPrime = p`, else `0`.
      have hterm : ∀ v : {v : FinPlace F23 // v.asIdeal.absNorm ∣ n ∧ v.asIdeal.absNorm ≤ n},
          |if ∃ m : ℕ, 1 ≤ m ∧ v.1.asIdeal.absNorm ^ m = n then
            (((ψ23.euler v.1 : ℂ) ^ (Nat.log v.1.asIdeal.absNorm n)).re) *
              Real.log (v.1.asIdeal.absNorm : ℝ)
          else 0| ≤
          if v.1.resPrime.val = p then (v.1.f : ℝ) * Real.log p else 0 := fun v => by
        split_ifs with h1 h2
        · obtain ⟨m, hm1, hvm⟩ := h1
          rw [abs_mul, FinPlace.absNorm_eq, h2, Nat.cast_pow, Real.log_pow,
            abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (Nat.one_le_cast.mpr hp.one_lt.le)))]
          have hre : |(((ψ23.euler v.1 : ℂ) ^ (Nat.log (p ^ v.1.f) n)).re)| ≤ 1 := by
            calc |(((ψ23.euler v.1 : ℂ) ^ (Nat.log (p ^ v.1.f) n)).re)|
                ≤ ‖(ψ23.euler v.1 : ℂ) ^ (Nat.log (p ^ v.1.f) n)‖ := Complex.abs_re_le_norm _
              _ = ‖(ψ23.euler v.1 : ℂ)‖ ^ (Nat.log (p ^ v.1.f) n) := norm_pow _ _
              _ ≤ 1 ^ (Nat.log (p ^ v.1.f) n) := pow_le_pow_left₀ (norm_nonneg _) (ψ23.norm_euler_le v.1) _
              _ = 1 := one_pow _
          exact mul_le_of_le_one_left (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (Nat.one_le_cast.mpr hp.one_lt.le))) hre
        · exfalso
          obtain ⟨m, hm1, hvm⟩ := h1
          rw [FinPlace.absNorm_eq, ← pow_mul] at hvm
          have hpow_eq : v.1.resPrime.val ^ (v.1.f * m) = p ^ k := hvm.trans hpk.symm
          have hdvd : v.1.resPrime.val ∣ p ^ k := by
            rw [← hpow_eq]; exact dvd_pow_self _ (mul_ne_zero v.1.f_pos.ne' (by omega))
          exact h2 ((Nat.prime_dvd_prime_iff_eq v.1.resPrime.prop hp).mp (v.1.resPrime.prop.dvd_of_dvd_pow hdvd))
        · rw [abs_zero]; exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (Nat.one_le_cast.mpr hp.one_lt.le))
        · simp
      refine (Finset.sum_le_sum fun v _ => hterm v).trans ?_
      have hle_above : (∑ v : {v : FinPlace F23 // v.asIdeal.absNorm ∣ n ∧ v.asIdeal.absNorm ≤ n},
          if v.1.resPrime.val = p then (v.1.f : ℝ) * Real.log p else 0) ≤
          ∑ w : FinPlace.Above (algebraMap ℚ F23) vp, (w.val.f : ℝ) * Real.log p := by
        rw [← Finset.sum_filter]
        let Sfilt := Finset.univ.filter (fun v : {v : FinPlace F23 // v.asIdeal.absNorm ∣ n ∧ v.asIdeal.absNorm ≤ n} =>
          v.1.resPrime.val = p)
        let toAbove : {v // v ∈ Sfilt} → FinPlace.Above (algebraMap ℚ F23) vp := fun ⟨v, hv⟩ =>
          ⟨v.1, ratPlace_eq _ (by rw [FinPlace.resPrime_comap]; exact (Finset.mem_filter.mp hv).2)⟩
        let img : Finset (FinPlace.Above (algebraMap ℚ F23) vp) := Sfilt.attach.image toAbove
        have hsum_img : (∑ v ∈ Sfilt, (v.1.f : ℝ) * Real.log p) =
            ∑ w ∈ img, (w.val.f : ℝ) * Real.log p := by
          rw [Finset.sum_image]
          · rw [← Finset.sum_attach Sfilt (fun v => (v.1.f : ℝ) * Real.log p)]
          · rintro ⟨v₁, _⟩ _ ⟨v₂, _⟩ _ h
            have hv12 : v₁.1 = v₂.1 := congrArg (fun x : FinPlace.Above (algebraMap ℚ F23) vp => x.val) h
            exact Subtype.ext (Subtype.ext hv12)
        rw [hsum_img]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ img) fun w _ _ =>
          mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (Nat.one_le_cast.mpr hp.one_lt.le))
      calc _ ≤ ∑ w : FinPlace.Above (algebraMap ℚ F23) vp, (w.val.f : ℝ) * Real.log p := hle_above
        _ = ((∑ w : FinPlace.Above (algebraMap ℚ F23) vp, w.val.f : ℕ) : ℝ) * Real.log p := by
            rw [Nat.cast_sum, Finset.sum_mul]
        _ ≤ 2 * Real.log p := by
            apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (Nat.one_le_cast.mpr hp.one_lt.le))
            exact_mod_cast hsum_f
    · -- `n` is not a prime power: every term in `cCoeff n` is `0`!
      have hzero : ∀ v : {v : FinPlace F23 // v.asIdeal.absNorm ∣ n ∧ v.asIdeal.absNorm ≤ n},
          (if ∃ m : ℕ, 1 ≤ m ∧ v.1.asIdeal.absNorm ^ m = n then
            (((ψ23.euler v.1 : ℂ) ^ (Nat.log v.1.asIdeal.absNorm n)).re) *
              Real.log (v.1.asIdeal.absNorm : ℝ)
          else 0) = 0 := fun v => by
        rw [ite_eq_right]
        rintro ⟨m, hm1, hvm⟩
        apply hpp
        rw [FinPlace.absNorm_eq, ← pow_mul] at hvm
        exact ⟨v.1.resPrime.val, v.1.f * m, v.1.resPrime.prop.prime,
          mul_pos v.1.f_pos (by omega), hvm⟩
      rw [Finset.sum_eq_zero fun v _ => hzero v, abs_zero]
      exact mul_nonneg (by norm_num) ArithmeticFunction.vonMangoldt_nonneg

/-- For every prime `p ≥ 24`, `cCoeff p = wCubic p * Real.log p`. -/
theorem cCoeff_prime {p : ℕ} (hp : Nat.Prime p) (hp24 : 24 ≤ p) :
    cCoeff p = wCubic p * Real.log p := by
  rw [← aCoeff_prime_eq_wCubic hp hp24]
  have hp1 : ¬ p ≤ 1 := by omega
  rw [cCoeff, ite_eq_right hp1]
  have _ : Finite {I : Ideal (𝓞 F23) // I.absNorm = p} :=
    (Ring.HasFiniteQuotients.finite_absNorm_eq p).to_subtype
  let _ : Fintype {I : Ideal (𝓞 F23) // I.absNorm = p} := Fintype.ofFinite _
  have haCoeff_sum : (aCoeff p : ℂ) =
      ∑ I : {I : Ideal (𝓞 F23) // I.absNorm = p},
        (Φ23 (classOf (ne_bot_of_absNorm_ne_zero I.2 hp.ne_zero)) : ℂ) :=
    (sum_classChar_ideals_eq_aCoeff Φ23 Φ23_c2_ne_one hp.ne_zero).symm
  have hre : aCoeff p =
      ∑ I : {I : Ideal (𝓞 F23) // I.absNorm = p},
        (Φ23 (classOf (ne_bot_of_absNorm_ne_zero I.2 hp.ne_zero)) : ℂ).re := by
    have := congrArg Complex.re haCoeff_sum
    simpa [Complex.re_sum] using this
  rw [hre, Finset.sum_mul]
  -- Bijection between nonzero summands `{v | v.asIdeal.absNorm = p}` and `{I | I.absNorm = p}`!
  have hfilter : (∑ v : {v : FinPlace F23 // v.asIdeal.absNorm ∣ p ∧ v.asIdeal.absNorm ≤ p},
      if ∃ m : ℕ, 1 ≤ m ∧ v.1.asIdeal.absNorm ^ m = p then
        (((ψ23.euler v.1 : ℂ) ^ (Nat.log v.1.asIdeal.absNorm p)).re) *
          Real.log (v.1.asIdeal.absNorm : ℝ)
      else 0) =
      ∑ v ∈ Finset.univ.filter (fun v : {v : FinPlace F23 // v.asIdeal.absNorm ∣ p ∧ v.asIdeal.absNorm ≤ p} =>
          v.1.asIdeal.absNorm = p),
        ((ψ23.euler v.1 : ℂ).re) * Real.log p := by
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun v => v.1.asIdeal.absNorm = p)]
    have hzero : ∑ v ∈ Finset.univ.filter (fun v : {v : FinPlace F23 // v.asIdeal.absNorm ∣ p ∧ v.asIdeal.absNorm ≤ p} =>
        ¬ v.1.asIdeal.absNorm = p),
        (if ∃ m : ℕ, 1 ≤ m ∧ v.1.asIdeal.absNorm ^ m = p then
          (((ψ23.euler v.1 : ℂ) ^ (Nat.log v.1.asIdeal.absNorm p)).re) *
            Real.log (v.1.asIdeal.absNorm : ℝ)
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun v hv => ?_
      have hne : v.1.asIdeal.absNorm ≠ p := (Finset.mem_filter.mp hv).2
      rw [ite_eq_right]
      rintro ⟨m, hm1, hvm⟩
      have hgt1 : 1 < v.1.asIdeal.absNorm := by
        rw [FinPlace.absNorm_eq]
        exact one_lt_pow₀ v.1.resPrime.prop.one_lt v.1.f_pos.ne'
      have hdvd : v.1.asIdeal.absNorm ∣ p := v.2.1
      rcases (Nat.dvd_prime hp).mp hdvd with h1 | hp'
      · omega
      · exact hne hp'
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun v hv => ?_
    have heq : v.1.asIdeal.absNorm = p := (Finset.mem_filter.mp hv).2
    have hlog1 : Nat.log p p = 1 := by
      simpa only [pow_one] using Nat.log_pow hp.one_lt 1
    rw [ite_eq_left ⟨1, le_rfl, by rw [pow_one, heq]⟩, heq, hlog1, pow_one]
  rw [hfilter]
  refine Finset.sum_bij (fun v hv => ⟨v.1.asIdeal, (Finset.mem_filter.mp hv).2⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun v₁ _ v₂ _ h => Subtype.ext (IsDedekindDomain.HeightOneSpectrum.ext (congrArg Subtype.val h)))
    (fun ⟨I, hIp⟩ _ => ?_)
    (fun v hv => ?_)
  · have hI_max : I.IsMaximal := by
      rw [Ideal.isMaximal_iff]
      constructor
      · intro h1
        have htop : I = ⊤ := (Ideal.eq_top_iff_one I).mpr h1
        have := Ideal.absNorm_top (S := 𝓞 F23); rw [← htop, hIp] at this; exact hp.ne_one this
      · intro K x hIK hxI hxK
        obtain ⟨M, hM⟩ := Ideal.dvd_iff_le.mpr hIK
        have hm : K.absNorm * M.absNorm = p := by rw [← map_mul, ← hM, hIp]
        rcases (Nat.dvd_prime hp).mp ⟨M.absNorm, hm.symm⟩ with hK1 | hKp
        · rw [Ideal.absNorm_eq_one_iff.mp hK1]; exact Submodule.mem_top
        · exfalso
          have hM1 : M.absNorm = 1 := by nlinarith [hp.pos]
          have hKI : K = I := by rw [hM, Ideal.absNorm_eq_one_iff.mp hM1, Ideal.mul_top]
          exact hxI (hKI ▸ hxK)
    let v : FinPlace F23 := ⟨I, hI_max.isPrime, ne_bot_of_absNorm_ne_zero hIp hp.ne_zero⟩
    refine ⟨⟨v, hIp ▸ dvd_refl p, le_of_eq hIp⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hIp⟩, rfl⟩
  · congr 1
    rw [← Φ23_classOf_finPlace v.1]

/-- Helper: local expansion of `logDeriv (CharacterSums.d ψ v) s` for any `ψ : Hecke F23`. -/
private lemma logDeriv_characterSum_d_hasSum (ψ : Hecke F23) {s : ℂ} (hs : 1 < s.re) (v : FinPlace F23) :
    HasSum (fun m : ℕ => if m = 0 then (0 : ℂ) else
      (ψ.euler v : ℂ) ^ m * (Real.log (v.asIdeal.absNorm : ℝ) : ℂ) *
        ((v.asIdeal.absNorm ^ m : ℕ) : ℂ) ^ (-s))
      (logDeriv (OAI.NumberTheory.Transcendence.PeriodRelations.Frobenius.CharacterSums.d ψ v) s) := by
  let Nv : ℝ := (v.asIdeal.absNorm : ℝ)
  have hNv_gt1 : 1 < Nv := by
    dsimp [Nv]; rw [FinPlace.absNorm_eq]; exact_mod_cast one_lt_pow₀ v.resPrime.prop.one_lt v.f_pos.ne'
  have hNv_pos : 0 < Nv := zero_lt_one.trans hNv_gt1
  have hNv_ne0 : v.asIdeal.absNorm ≠ 0 := by intro h; simp [Nv, h] at hNv_pos
  let x : ℂ := (ψ.euler v : ℂ) * Complex.exp (-s * Real.log Nv)
  have hx_lt1 : ‖x‖ < 1 := by
    have hxb := OAI.NumberTheory.Transcendence.PeriodRelations.Frobenius.CharacterSums.x_bound ψ v (le_refl s.re)
    change ‖x‖ ≤ Nv ^ (-s.re) at hxb
    refine hxb.trans_lt ?_
    rw [Real.rpow_neg hNv_pos.le, inv_lt_one_iff₀]
    right; exact Real.one_lt_rpow hNv_gt1 (zero_lt_one.trans hs)
  have hderiv_d : logDeriv (OAI.NumberTheory.Transcendence.PeriodRelations.Frobenius.CharacterSums.d ψ v) s =
      (Real.log Nv : ℂ) * (x * (1 - x)⁻¹) := by
    have hd_def : OAI.NumberTheory.Transcendence.PeriodRelations.Frobenius.CharacterSums.d ψ v =
        fun z => 1 - (ψ.euler v : ℂ) * Complex.exp (-z * Real.log Nv) := by
      ext z; simp [OAI.NumberTheory.Transcendence.PeriodRelations.Frobenius.CharacterSums.d,
        OAI.NumberTheory.Transcendence.PeriodRelations.Frobenius.CharacterSums.x,
        OAI.NumberTheory.Transcendence.Arith.Prime.PIT.Analytic.normReal, Nv, sub_eq_add_neg]
    rw [hd_def, logDeriv_apply]
    have hhd : HasDerivAt (fun z : ℂ => 1 - (ψ.euler v : ℂ) * Complex.exp (-z * Real.log Nv))
        ((Real.log Nv : ℂ) * x) s := by
      have h1 : HasDerivAt (fun z : ℂ => -z * (Real.log Nv : ℂ)) (-(Real.log Nv : ℂ)) s := by
        simpa using (hasDerivAt_neg s).mul_const (Real.log Nv : ℂ)
      have h2 := h1.cexp.const_mul (ψ.euler v : ℂ)
      have h3 := (hasDerivAt_const s (1 : ℂ)).sub h2
      convert h3 using 1; dsimp [x]; ring
    rw [hhd.deriv]; dsimp [x]; ring
  rw [hderiv_d]
  have hgeom : HasSum (fun k : ℕ => x ^ (k + 1)) (x * (1 - x)⁻¹) := by
    simpa [pow_succ'] using (hasSum_geometric_of_norm_lt_one hx_lt1).mul_left x
  have hgeom' : HasSum (fun m : ℕ => if m = 0 then (0 : ℂ) else x ^ m) (x * (1 - x)⁻¹) := by
    rw [← hasSum_nat_add_iff' 1]
    simpa [Finset.sum_range_one] using hgeom
  refine (hgeom'.mul_left (Real.log Nv : ℂ)).congr_fun fun m => ?_
  by_cases hm : m = 0
  · simp [hm]
  · rw [ite_eq_right hm, ite_eq_right hm]
    dsimp [x, Nv]
    have hne_pow : ((v.asIdeal.absNorm : ℂ) ^ m) ≠ 0 :=
      pow_ne_zero m (Nat.cast_ne_zero.mpr hNv_ne0)
    rw [mul_pow, ← Complex.exp_nat_mul, Nat.cast_pow, Complex.cpow_def_of_ne_zero hne_pow]
    have hlog_pow : Complex.log ((v.asIdeal.absNorm : ℂ) ^ m) = (m : ℂ) * (Real.log (v.asIdeal.absNorm : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_log (by positivity),
        Real.log_pow, Complex.ofReal_mul, Complex.ofReal_natCast]
    rw [hlog_pow]
    have hexp : Complex.exp ((m : ℂ) * (-s * (Real.log (v.asIdeal.absNorm : ℝ) : ℂ))) =
        Complex.exp ((m : ℂ) * (Real.log (v.asIdeal.absNorm : ℝ) : ℂ) * -s) := by
      congr 1; ring
    rw [hexp]; ring

/-- Helper: absolute summability of the double sum over `(v, m)` for `1 < s.re`. -/
private lemma summable_logDeriv_term {s : ℂ} (hs : 1 < s.re) :
    Summable (fun p : FinPlace F23 × ℕ =>
      if p.2 = 0 then (0 : ℂ) else
        (((ψ23.euler p.1 : ℂ) ^ p.2).re : ℂ) * (Real.log (p.1.asIdeal.absNorm : ℝ) : ℂ) *
          ((p.1.asIdeal.absNorm ^ p.2 : ℕ) : ℂ) ^ (-s)) := by
  let term (p : FinPlace F23 × ℕ) : ℂ :=
    if p.2 = 0 then 0 else
      (((ψ23.euler p.1 : ℂ) ^ p.2).re : ℂ) * (Real.log (p.1.asIdeal.absNorm : ℝ) : ℂ) *
        ((p.1.asIdeal.absNorm ^ p.2 : ℕ) : ℂ) ^ (-s)
  obtain ⟨r, hr, hrs⟩ := exists_between hs
  have hnorm_v : ∀ v : FinPlace F23, Summable (fun m : ℕ => ‖term (v, m)‖) := fun v => by
    let Nv : ℝ := (v.asIdeal.absNorm : ℝ)
    have hNv_gt1 : 1 < Nv := by
      dsimp [Nv]; rw [FinPlace.absNorm_eq]; exact_mod_cast one_lt_pow₀ v.resPrime.prop.one_lt v.f_pos.ne'
    have hNv_pos : 0 < Nv := zero_lt_one.trans hNv_gt1
    have hq : Nv ^ (-s.re) < 1 := by
      rw [Real.rpow_neg hNv_pos.le, inv_lt_one_iff₀]; right; exact Real.one_lt_rpow hNv_gt1 (zero_lt_one.trans hs)
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_)
      ((summable_geometric_of_lt_one (Real.rpow_nonneg hNv_pos.le _) hq).mul_left (Real.log Nv))
    by_cases hm : m = 0
    · simp [term, hm]; exact Real.log_nonneg hNv_gt1.le
    · simp only [term, ite_eq_right hm, norm_mul, Complex.norm_real, Real.norm_eq_abs, Nat.cast_pow]
      have hre : |(((ψ23.euler v : ℂ) ^ m).re)| ≤ 1 :=
        (Complex.abs_re_le_norm _).trans (by
          rw [norm_pow]; exact (pow_le_pow_left₀ (norm_nonneg _) (ψ23.norm_euler_le v) m).trans_eq (one_pow m))
      have hcpow : ‖((v.asIdeal.absNorm : ℂ) ^ m) ^ (-s)‖ = (Nv ^ (-s.re)) ^ m := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow,
          Complex.norm_cpow_eq_rpow_re_of_pos (pow_pos hNv_pos m), Complex.neg_re,
          ← Real.rpow_natCast Nv m, ← Real.rpow_mul hNv_pos.le, mul_comm,
          Real.rpow_mul hNv_pos.le, Real.rpow_natCast]
      rw [hcpow, abs_of_nonneg (Real.log_nonneg hNv_gt1.le)]
      calc |(((ψ23.euler v : ℂ) ^ m).re)| * Real.log Nv * (Nv ^ (-s.re)) ^ m
          ≤ 1 * Real.log Nv * (Nv ^ (-s.re)) ^ m := by gcongr
        _ = Real.log Nv * (Nv ^ (-s.re)) ^ m := by ring
  have houter : Summable (fun v : FinPlace F23 => ∑' m : ℕ, ‖term (v, m)‖) := by
    have hlog_bd : ∃ C > 0, ∀ x : ℝ, 1 ≤ x → Real.log x * x ^ (-(s.re - r)) ≤ C := by
      refine ⟨(s.re - r)⁻¹, by positivity, fun x hx => ?_⟩
      have h1 : Real.log (x ^ (s.re - r)) ≤ x ^ (s.re - r) :=
        (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (by linarith) _)).trans (by linarith)
      rw [Real.log_rpow (by linarith)] at h1
      have hpos : 0 < x ^ (s.re - r) := Real.rpow_pos_of_pos (by linarith) _
      rw [Real.rpow_neg (by linarith)]
      calc Real.log x * (x ^ (s.re - r))⁻¹
          = (s.re - r)⁻¹ * ((s.re - r) * Real.log x) * (x ^ (s.re - r))⁻¹ := by
            field_simp [(sub_pos.mpr hrs).ne']
        _ ≤ (s.re - r)⁻¹ * (x ^ (s.re - r)) * (x ^ (s.re - r))⁻¹ := by gcongr
        _ = (s.re - r)⁻¹ := by field_simp [hpos.ne']
    obtain ⟨C, hC, hCbd⟩ := hlog_bd
    refine Summable.of_nonneg_of_le (fun v => tsum_nonneg fun _ => norm_nonneg _) (fun v => ?_)
      ((FinPlace.summable_absNorm F23 hr).mul_left (2 * C))
    let Nv : ℝ := (v.asIdeal.absNorm : ℝ)
    have hNv_ge2 : 2 ≤ Nv := by
      dsimp [Nv]; rw [FinPlace.absNorm_eq]
      exact_mod_cast le_trans v.resPrime.prop.two_le (Nat.le_self_pow v.f_pos.ne' _)
    have hNv_pos : 0 < Nv := by linarith
    have hq : Nv ^ (-s.re) ≤ 1 / 2 := by
      rw [Real.rpow_neg hNv_pos.le, one_div]
      have h1 : Nv ≤ Nv ^ s.re := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ Nv) hs.le
      exact inv_anti₀ (by norm_num) (hNv_ge2.trans h1)
    have hq_lt1 : Nv ^ (-s.re) < 1 := hq.trans_lt (by norm_num)
    have htsum_le : (∑' m : ℕ, ‖term (v, m)‖) ≤
        ∑' m : ℕ, if m = 0 then (0 : ℝ) else Real.log Nv * (Nv ^ (-s.re)) ^ m := by
      refine Summable.tsum_le_tsum (fun m => ?_) (hnorm_v v) ?_
      · by_cases hm : m = 0
        · simp [term, hm]
        · simp only [term, ite_eq_right hm, norm_mul, Complex.norm_real, Real.norm_eq_abs, Nat.cast_pow]
          have hre : |(((ψ23.euler v : ℂ) ^ m).re)| ≤ 1 :=
            (Complex.abs_re_le_norm _).trans (by
              rw [norm_pow]; exact (pow_le_pow_left₀ (norm_nonneg _) (ψ23.norm_euler_le v) m).trans_eq (one_pow m))
          have hcpow : ‖((v.asIdeal.absNorm : ℂ) ^ m) ^ (-s)‖ = (Nv ^ (-s.re)) ^ m := by
            rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow,
              Complex.norm_cpow_eq_rpow_re_of_pos (pow_pos hNv_pos m), Complex.neg_re,
              ← Real.rpow_natCast Nv m, ← Real.rpow_mul hNv_pos.le, mul_comm,
              Real.rpow_mul hNv_pos.le, Real.rpow_natCast]
          rw [hcpow, abs_of_nonneg (Real.log_nonneg (by linarith))]
          calc |(((ψ23.euler v : ℂ) ^ m).re)| * Real.log Nv * (Nv ^ (-s.re)) ^ m
              ≤ 1 * Real.log Nv * (Nv ^ (-s.re)) ^ m := by gcongr
            _ = Real.log Nv * (Nv ^ (-s.re)) ^ m := by ring
      · exact ((summable_geometric_of_lt_one (Real.rpow_nonneg hNv_pos.le _) hq_lt1).mul_left
          (Real.log Nv)).of_nonneg_of_le (fun m => by split_ifs <;> positivity) (fun m => by
            split_ifs <;> [exact mul_nonneg (Real.log_nonneg (by linarith)) (by positivity); exact le_rfl])
    have hgeom_val : (∑' m : ℕ, if m = 0 then (0 : ℝ) else Real.log Nv * (Nv ^ (-s.re)) ^ m) =
        Real.log Nv * (Nv ^ (-s.re) / (1 - Nv ^ (-s.re))) := by
      have h1 : HasSum (fun k : ℕ => Real.log Nv * (Nv ^ (-s.re)) ^ (k + 1))
          (Real.log Nv * (Nv ^ (-s.re) * (1 - Nv ^ (-s.re))⁻¹)) := by
        simpa [pow_succ', mul_assoc] using
          ((hasSum_geometric_of_lt_one (Real.rpow_nonneg hNv_pos.le _) hq_lt1).mul_left (Nv ^ (-s.re))).mul_left (Real.log Nv)
      have h2 : HasSum (fun m : ℕ => if m = 0 then (0 : ℝ) else Real.log Nv * (Nv ^ (-s.re)) ^ m)
          (Real.log Nv * (Nv ^ (-s.re) * (1 - Nv ^ (-s.re))⁻¹)) := by
        rw [← hasSum_nat_add_iff' 1]; simpa [Finset.sum_range_one] using h1
      rw [h2.tsum_eq, div_eq_mul_inv]
    refine htsum_le.trans ?_
    rw [hgeom_val]
    have hdiv_le : Nv ^ (-s.re) / (1 - Nv ^ (-s.re)) ≤ 2 * Nv ^ (-s.re) := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [Real.rpow_nonneg hNv_pos.le (-s.re)]
    have hpow_split : Nv ^ (-s.re) = Nv ^ (-(s.re - r)) * Nv ^ (-r) := by
      rw [← Real.rpow_add hNv_pos]; congr 1; ring
    calc Real.log Nv * (Nv ^ (-s.re) / (1 - Nv ^ (-s.re)))
        ≤ Real.log Nv * (2 * Nv ^ (-s.re)) :=
          mul_le_mul_of_nonneg_left hdiv_le (Real.log_nonneg (by linarith))
      _ = 2 * (Real.log Nv * Nv ^ (-(s.re - r))) * Nv ^ (-r) := by rw [hpow_split]; ring
      _ ≤ 2 * C * Nv ^ (-r) := by gcongr; exact hCbd Nv (by linarith)
      _ = 2 * C * (v.asIdeal.absNorm : ℝ) ^ (-r) := rfl
  exact (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr ⟨hnorm_v, houter⟩ |>.of_norm

/-- For `1 < s.re`, `-logDeriv LFun s = LSeries (fun n => (cCoeff n : ℂ)) s` and it is `LSeriesSummable`. -/
theorem neg_logDeriv_LFun_eq_LSeries {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n => (cCoeff n : ℂ)) s ∧
    -logDeriv LFun s = LSeries (fun n => (cCoeff n : ℂ)) s := by
  let _ : Thesis.LTheory.{0} := lTheory
  have hsum_c : LSeriesSummable (fun n => (cCoeff n : ℂ)) s := by
    have hΛ : Summable (fun n => ‖LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) s n‖) :=
      (ArithmeticFunction.LSeriesSummable_vonMangoldt hs).norm
    refine Summable.of_norm_bounded (g := fun n => 2 * ‖LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) s n‖)
      (hΛ.mul_left 2) fun n => ?_
    unfold LSeries.term
    split_ifs with hn0
    · simp
    · rw [norm_div, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (abs_cCoeff_le n) (norm_nonneg _)
  refine ⟨hsum_c, ?_⟩
  have hlogDeriv_LFun_inv : logDeriv LFun⁻¹ s = -logDeriv LFun s := by
    have hne : LFun s ≠ 0 := LFun_ne_zero_of_one_le_re hs.le
    have hd : HasDerivAt (fun z => (LFun z)⁻¹) (-deriv LFun s / (LFun s) ^ 2) s :=
      (LFun_differentiable s).hasDerivAt.inv hne
    rw [logDeriv_apply, logDeriv_apply]
    change deriv (fun z => (LFun z)⁻¹) s / (LFun s)⁻¹ = -(deriv LFun s / LFun s)
    rw [hd.deriv]
    field_simp [hne]
  have hlog := OAI.NumberTheory.Transcendence.PeriodRelations.Frobenius.CharacterSums.logDerivative ψ23 hs
  have hlhs : logDeriv (OAI.NumberTheory.Transcendence.PeriodRelations.Frobenius.CharacterSums.L ψ23)⁻¹ s =
      -logDeriv LFun s := by
    have hEq : OAI.NumberTheory.Transcendence.PeriodRelations.Frobenius.CharacterSums.L ψ23 = LFun :=
      funext ψ23_L_eq_LFun_all
    rw [hEq, hlogDeriv_LFun_inv]
  rw [hlhs] at hlog
  have hlog_inv := OAI.NumberTheory.Transcendence.PeriodRelations.Frobenius.CharacterSums.logDerivative ψ23⁻¹ hs
  have hlhs_inv : logDeriv (OAI.NumberTheory.Transcendence.PeriodRelations.Frobenius.CharacterSums.L ψ23⁻¹)⁻¹ s =
      -logDeriv LFun s := by
    have hEq : OAI.NumberTheory.Transcendence.PeriodRelations.Frobenius.CharacterSums.L ψ23⁻¹ = LFun := by
      have h1 : AnalyticOnNhd ℂ (ψ23⁻¹.L ∅) Set.univ := fun z _ =>
        ψ23⁻¹.L_analyticAt ∅ (fun h => absurd (inv_eq_one.mp h) ψ23_ne_one)
      have h2 : AnalyticOnNhd ℂ LFun Set.univ := fun z _ => LFun_differentiable.analyticAt z
      refine AnalyticOnNhd.eq_of_eventuallyEq (𝕜 := ℂ) h1 h2 (z₀ := 2) ?_
      filter_upwards [Complex.continuous_re.continuousAt.eventually (eventually_gt_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re))]
        with z hz
      exact ψ23_inv_L_eq_LFun hz
    rw [hEq, hlogDeriv_LFun_inv]
  rw [hlhs_inv] at hlog_inv
  have havg_local (v : FinPlace F23) :
      HasSum (fun m : ℕ => if m = 0 then (0 : ℂ) else
        (((ψ23.euler v : ℂ) ^ m).re : ℂ) * (Real.log (v.asIdeal.absNorm : ℝ) : ℂ) *
          ((v.asIdeal.absNorm ^ m : ℕ) : ℂ) ^ (-s))
        ((logDeriv (OAI.NumberTheory.Transcendence.PeriodRelations.Frobenius.CharacterSums.d ψ23 v) s +
          logDeriv (OAI.NumberTheory.Transcendence.PeriodRelations.Frobenius.CharacterSums.d ψ23⁻¹ v) s) / 2) := by
    have h1 := logDeriv_characterSum_d_hasSum ψ23 hs v
    have h2 := logDeriv_characterSum_d_hasSum ψ23⁻¹ hs v
    refine ((h1.add h2).div_const 2).congr_fun fun m => ?_
    by_cases hm : m = 0
    · simp [hm]
    · simp only [ite_eq_right hm]
      have hinv_coe : (ψ23⁻¹.euler v : ℂ) = (ψ23.euler v : ℂ)⁻¹ := by
        rw [Hecke.euler_inv]; exact map_inv₀ (algebraMap qbar ℂ) (ψ23.euler v)
      have hunit : ‖(ψ23.euler v : ℂ)‖ = 1 := by
        have h3 : (ψ23.euler v : ℂ) ^ 3 = 1 := by
          have h3' : (ψ23 ^ 3).euler v = 1 := by rw [ψ23_pow_three]; simp
          rw [(ψ23_unramified v).euler_pow] at h3'; exact_mod_cast h3'
        have hpow : ‖(ψ23.euler v : ℂ)‖ ^ 3 = 1 := by rw [← norm_pow, h3, norm_one]
        nlinarith [norm_nonneg (ψ23.euler v : ℂ), sq_nonneg (‖(ψ23.euler v : ℂ)‖ - 1)]
      have hinv_conj : (ψ23.euler v : ℂ)⁻¹ = conj (ψ23.euler v : ℂ) := by
        rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hunit, one_pow]
        simp
      have hre_eq : (((ψ23.euler v : ℂ) ^ m).re : ℂ) = ((ψ23.euler v : ℂ) ^ m + ((ψ23.euler v : ℂ)⁻¹) ^ m) / 2 := by
        rw [hinv_conj, ← map_pow, Complex.add_conj]
        push_cast; ring
      rw [hinv_coe, hre_eq]; ring
  let term (p : FinPlace F23 × ℕ) : ℂ :=
    if p.2 = 0 then 0 else
      (((ψ23.euler p.1 : ℂ) ^ p.2).re : ℂ) * (Real.log (p.1.asIdeal.absNorm : ℝ) : ℂ) *
        ((p.1.asIdeal.absNorm ^ p.2 : ℕ) : ℂ) ^ (-s)
  have hsum_prod : Summable term := summable_logDeriv_term hs
  -- Total sum of `term` equals `-logDeriv LFun s`.
  have hsum_lhs : (∑' p : FinPlace F23 × ℕ, term p) = -logDeriv LFun s := by
    rw [hsum_prod.tsum_prod' (fun v => (havg_local v).summable)]
    rw [tsum_congr fun v => (havg_local v).tsum_eq]
    have havg := ((hlog.add hlog_inv).div_const 2).tsum_eq
    have : (-logDeriv LFun s + -logDeriv LFun s) / 2 = -logDeriv LFun s := by ring
    rw [this] at havg
    exact havg
  -- Group `∑' p : FinPlace F23 × ℕ, term p` by `n = p.1.asIdeal.absNorm ^ p.2` (with `p.2 = 0` mapped to `n = 0`)!
  let key (p : FinPlace F23 × ℕ) : ℕ := if p.2 = 0 then 0 else p.1.asIdeal.absNorm ^ p.2
  let e : (Σ n : ℕ, {p : FinPlace F23 × ℕ // key p = n}) ≃ FinPlace F23 × ℕ :=
    Equiv.sigmaFiberEquiv key
  have hsum_sig : Summable (term ∘ e) := (Equiv.summable_iff e).mpr hsum_prod
  rw [← hsum_lhs, ← Equiv.tsum_eq e]
  change (∑' c : (n : ℕ) × {p : FinPlace F23 × ℕ // key p = n}, (term ∘ e) c) =
      LSeries (fun n => (cCoeff n : ℂ)) s
  rw [hsum_sig.tsum_sigma]
  change (∑' n : ℕ, ∑' p : {p : FinPlace F23 × ℕ // key p = n}, term p.1) =
      ∑' n : ℕ, LSeries.term (fun k => (cCoeff k : ℂ)) s n
  refine tsum_congr fun n => ?_
  by_cases hn : n ≤ 1
  · have hc0 : cCoeff n = 0 := by rw [cCoeff, ite_eq_left hn]
    have hL0 : LSeries.term (fun k => (cCoeff k : ℂ)) s n = 0 := by
      unfold LSeries.term; split_ifs <;> simp [hc0]
    rw [hL0]
    have h0 : ∀ p : {p : FinPlace F23 × ℕ // key p = n}, term p.1 = 0 := fun ⟨⟨v, m⟩, hkey⟩ => by
      by_cases hm : m = 0
      · simp [term, hm]
      · exfalso
        dsimp [key] at hkey
        rw [ite_eq_right hm] at hkey
        have hge2 : 2 ≤ v.asIdeal.absNorm ^ m := by
          rw [FinPlace.absNorm_eq, ← pow_mul]
          exact le_trans v.resPrime.prop.two_le (Nat.le_self_pow (mul_ne_zero v.f_pos.ne' hm) _)
        omega
    simp_rw [h0]; exact tsum_zero
  · have hn0 : n ≠ 0 := by omega
    rw [LSeries.term, ite_eq_right hn0, div_eq_mul_inv, ← Complex.cpow_neg]
    simp only [cCoeff, ite_eq_right hn, Complex.ofReal_sum, Finset.sum_mul]
    have hfin_fib : Finite {p : FinPlace F23 × ℕ // key p = n} := by
      have hfin_v : Finite {v : FinPlace F23 // v.asIdeal.absNorm ≤ n} := by
        have hsub : {v : FinPlace F23 // v.asIdeal.absNorm ≤ n} ↪
            Σ k : Fin (n + 1), {I : Ideal (𝓞 F23) // I.absNorm = k.val} :=
          ⟨fun ⟨v, hle⟩ => ⟨⟨v.asIdeal.absNorm, Nat.lt_succ_of_le hle⟩, ⟨v.asIdeal, rfl⟩⟩,
           fun _ _ h => Subtype.ext (IsDedekindDomain.HeightOneSpectrum.ext
             (by have := congrArg (fun x => x.2.1) h; exact this))⟩
        have _ : ∀ k : Fin (n + 1), Finite {I : Ideal (𝓞 F23) // I.absNorm = k.val} :=
          fun k => (Ring.HasFiniteQuotients.finite_absNorm_eq k.val).to_subtype
        exact Finite.of_injective hsub hsub.injective
      let f : {p : FinPlace F23 × ℕ // key p = n} →
          {v : FinPlace F23 // v.asIdeal.absNorm ≤ n} × Fin (n + 1) := fun ⟨⟨v, m⟩, hk⟩ =>
        (⟨v, by
            dsimp [key] at hk
            have hm : m ≠ 0 := fun h => by rw [ite_eq_left h] at hk; omega
            rw [ite_eq_right hm] at hk
            rw [← hk]; exact Nat.le_self_pow hm _⟩,
         ⟨m, by
            dsimp [key] at hk
            have hm : m ≠ 0 := fun h => by rw [ite_eq_left h] at hk; omega
            rw [ite_eq_right hm] at hk
            have hge2 : 2 ≤ v.asIdeal.absNorm := by
              rw [FinPlace.absNorm_eq]
              exact le_trans v.resPrime.prop.two_le (Nat.le_self_pow v.f_pos.ne' _)
            have hlt : m < 2 ^ m := Nat.lt_two_pow_self
            have hle : 2 ^ m ≤ n := by rw [← hk]; exact Nat.pow_le_pow_left hge2 m
            omega⟩)
      exact Finite.of_injective f
        (fun a b h => Subtype.ext (Prod.ext (congrArg (fun x => x.1.1) h) (congrArg (fun x => x.2.1) h)))
    let _ : Fintype {p : FinPlace F23 × ℕ // key p = n} := Fintype.ofFinite _
    rw [tsum_fintype]
    -- Match the finite sum over `{p // key p = n}` with the filtered sum over `{v // N(v) ∣ n ∧ N(v) ≤ n}`!
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun v : {v : FinPlace F23 // v.asIdeal.absNorm ∣ n ∧ v.asIdeal.absNorm ≤ n} =>
        ∃ m : ℕ, 1 ≤ m ∧ v.1.asIdeal.absNorm ^ m = n)]
    have hrest : ∑ v ∈ Finset.univ.filter (fun v : {v : FinPlace F23 // v.asIdeal.absNorm ∣ n ∧ v.asIdeal.absNorm ≤ n} =>
        ¬ ∃ m : ℕ, 1 ≤ m ∧ v.1.asIdeal.absNorm ^ m = n),
        ((if ∃ m : ℕ, 1 ≤ m ∧ v.1.asIdeal.absNorm ^ m = n then
          (((ψ23.euler v.1 : ℂ) ^ (Nat.log v.1.asIdeal.absNorm n)).re) *
            Real.log (v.1.asIdeal.absNorm : ℝ)
        else 0 : ℝ) : ℂ) * (n : ℂ) ^ (-s) = 0 :=
      Finset.sum_eq_zero fun v hv => by simp [(Finset.mem_filter.mp hv).2]
    rw [hrest, add_zero]
    refine Finset.sum_bij (fun ⟨⟨v, m⟩, hk⟩ _ =>
      ⟨v, by
        dsimp [key] at hk
        have hm : m ≠ 0 := fun h => by rw [ite_eq_left h] at hk; omega
        rw [ite_eq_right hm] at hk
        exact ⟨by rw [← hk]; exact dvd_pow_self _ hm, by rw [← hk]; exact Nat.le_self_pow hm _⟩⟩) ?_ ?_ ?_ ?_
    · rintro ⟨⟨v, m⟩, hk⟩ _
      dsimp [key] at hk
      have hm : m ≠ 0 := fun h => by rw [ite_eq_left h] at hk; omega
      rw [ite_eq_right hm] at hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨m, by omega, hk⟩⟩
    · rintro ⟨⟨v₁, m₁⟩, hk1⟩ _ ⟨⟨v₂, m₂⟩, hk2⟩ _ hv_eq
      have hv12 : v₁ = v₂ := congrArg Subtype.val hv_eq
      subst hv12
      dsimp [key] at hk1 hk2
      have hm1 : m₁ ≠ 0 := fun h => by rw [ite_eq_left h] at hk1; omega
      have hm2 : m₂ ≠ 0 := fun h => by rw [ite_eq_left h] at hk2; omega
      rw [ite_eq_right hm1] at hk1; rw [ite_eq_right hm2] at hk2
      have hgt1 : 1 < v₁.asIdeal.absNorm := by
        rw [FinPlace.absNorm_eq]; exact one_lt_pow₀ v₁.resPrime.prop.one_lt v₁.f_pos.ne'
      have hm12 : m₁ = m₂ := Nat.pow_right_injective hgt1 (hk1.trans hk2.symm)
      subst hm12; rfl
    · intro v hv
      obtain ⟨m, hm1, hvm⟩ := (Finset.mem_filter.mp hv).2
      refine ⟨⟨(v.1, m), by dsimp [key]; rw [ite_eq_right (by omega : m ≠ 0), hvm]⟩, Finset.mem_univ _, rfl⟩
    · rintro ⟨⟨v, m⟩, hk⟩ _
      dsimp [key] at hk
      have hm : m ≠ 0 := fun h => by rw [ite_eq_left h] at hk; omega
      rw [ite_eq_right hm] at hk
      have hgt1 : 1 < v.asIdeal.absNorm := by
        rw [FinPlace.absNorm_eq]; exact one_lt_pow₀ v.resPrime.prop.one_lt v.f_pos.ne'
      have hlog_eq : Nat.log v.asIdeal.absNorm n = m := by
        rw [← hk]; exact Nat.log_pow hgt1 m
      have hex : ∃ m' : ℕ, 1 ≤ m' ∧ v.asIdeal.absNorm ^ m' = n := ⟨m, by omega, hk⟩
      simp only [term, ite_eq_right hm, ite_eq_left hex, hlog_eq, hk, Complex.ofReal_mul]

end TraceLogTail
