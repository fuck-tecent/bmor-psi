import Mathlib
import Conjectures.BenGreen.PyjamaPower.Defs
import Conjectures.BenGreen.PyjamaPower.PrimesAndDiff
import Conjectures.BenGreen.PyjamaPower.RingAlgebra

/-!
# Covering Lemma (Lemma 2.2) and Main Theorems for Korsky's Pyjama Upper Bound

This module proves:
- `lem_cover`: Korsky's Lemma 2.2, deducing the covering family `(M_ℓ, U_ℓ)` from `SampleHyp`.
- `pyjama_power_of_hyps`: Korsky's Theorem 1.1 (`N(ε) ≤ ε^(-C)`), assembling `PrimesMod12Hyp`,
  `ApproxHyp`, and `SampleHyp`.
- `pyjama_double_of_power`: Immediate doubly-exponential corollary `N(ε) ≤ exp(exp(ε^(-C)))`.
-/

noncomputable section

namespace PyjamaUpper

open Finset Real Matrix
open scoped BigOperators

/-! ## Frozen Module Hypotheses -/

abbrev ApproxHyp : Prop :=
  ∃ (C_H C_rot : ℕ) (b₀ : ℝ), 0 < b₀ ∧ b₀ ≤ 1 / 4 ∧
    ∀ ε : ℝ, 0 < ε → ε ≤ b₀ →
      ∃ H : ℕ, 2 ≤ H ∧ Real.log (H : ℝ) ≤ (Real.log (1 / ε)) ^ C_H ∧
        ∀ (M : ℕ), 1 ≤ M → ∀ x : ℂ, ‖x‖ ≤ 2 →
          ∃ U : Finset ℂ,
            (∀ u ∈ U, ‖u‖ = 1) ∧
            (U.card : ℝ) ≤ (1 / ε) * (Real.log (1 / ε) + Real.log (M : ℝ) + 2) ^ C_rot ∧
            ∀ z : ℂ, (∀ u ∈ U, ¬ Hits ε u z) →
              ∃ (a : GaussianInt) (b : ℕ),
                1 ≤ b ∧ b ≤ H ∧
                ‖x * z - ((M : ℂ) / (b : ℂ)) * gaussToC a‖ ≤ (H : ℝ)

abbrev SampleHyp : Prop :=
  ∃ (C_Y C_D C_S : ℕ),
    ∀ (ℓ : ℕ), ℓ.Prime → ℓ % 12 = 11 →
      ∀ (hℓ_odd : Odd ℓ) (hℓ3 : 3 ≤ ℓ)
      (ε : ℝ), 0 < ε → ε ≤ 1 / 4 →
      ∀ (m₀ : ℕ), 2 ≤ m₀ →
      ∀ (U : ℝ), 2 ≤ U →
        ∃ (Y D : ℕ) (S : Finset (CycloGauss ℓ)),
          2 * ℓ < Y ∧ 1 ≤ D ∧
          (Y : ℝ) ≤ ((ℓ : ℝ) + Real.log (m₀ : ℝ) + 2) ^ C_Y ∧
          Real.log (D : ℝ) ≤
            ((ℓ : ℝ) + Real.log (1 / ε) + Real.log (m₀ : ℝ) + Real.log U + 2) ^ C_D ∧
          (S.card : ℝ) ≤
            (1 / ε) * ((ℓ : ℝ) + Real.log (1 / ε) + Real.log (m₀ : ℝ) + Real.log U + 2) ^ C_S ∧
          (∀ h ∈ S, ∀ j : Fin ((ℓ - 1) / 2),
            ‖emb hℓ_odd hℓ3 j h‖ = (D : ℝ)) ∧
          (∀ (m : ℕ), 1 ≤ m → m ≤ m₀ →
            Nat.Coprime m D →
            (∀ p : ℕ, p.Prime → p ∣ m → Y < p) →
            ∀ (Λ : CycloGaussMod ℓ m →+ ZMod m),
              Function.Surjective Λ →
              (∀ p : ℕ, p.Prime → p ∣ m → (p % ℓ = 1 ∨ p % ℓ = ℓ - 1) →
                ∀ z : GaussianInt, (p : ℕ) ∣ (Λ (CycloGaussMod.gaussToRMod ℓ m z)).val) →
              ∀ (a : Fin ((ℓ - 1) / 2) → ℂ), (∀ j, ‖a j‖ ≤ U) →
                ∃ h ∈ S,
                  ∀ r : ℤ, (D : ZMod m) * (r : ZMod m) = Λ (CycloGaussMod.redMod ℓ m h) →
                    distInt ((r : ℝ) / (m : ℝ) +
                      (∑ j : Fin ((ℓ - 1) / 2), a j * (emb hℓ_odd hℓ3 j h / (D : ℂ))).re) ≤ ε)

/-! ## Elementary Arithmetic and Algebraic Helpers -/

private lemma split_coprime_dvd_pow {B n H : ℕ} (hB : 1 ≤ B) (hn : 1 ≤ n) (hnH : n ≤ H) :
    ∃ u v : ℕ, n = u * v ∧ 1 ≤ u ∧ 1 ≤ v ∧
      u ∣ B ^ (Nat.log 2 H + 1) ∧ Nat.Coprime v B := by
  classical
  have hn0 : n ≠ 0 := by omega
  have hB0 : B ≠ 0 := by omega
  let u : ℕ := ∏ p ∈ n.primeFactors.filter (fun p => p ∣ B), p ^ (n.factorization p)
  let v : ℕ := ∏ p ∈ n.primeFactors.filter (fun p => ¬ p ∣ B), p ^ (n.factorization p)
  have huv : u * v = n := by
    dsimp [u, v]
    rw [Finset.prod_filter_mul_prod_filter_not]
    exact Nat.prod_factorization_pow_eq_self hn0
  have hu_pos : 1 ≤ u := by
    have hne : u ≠ 0 := by
      intro h0; rw [h0, zero_mul] at huv; exact hn0 huv.symm
    omega
  have hv_pos : 1 ≤ v := by
    have hne : v ≠ 0 := by
      intro h0; rw [h0, mul_zero] at huv; exact hn0 huv.symm
    omega
  have hcop : Nat.Coprime v B := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
    have hpv : p ∣ v := dvd_trans hpdvd (Nat.gcd_dvd_left v B)
    have hpB : p ∣ B := dvd_trans hpdvd (Nat.gcd_dvd_right v B)
    have hmem : ∃ q ∈ n.primeFactors.filter (fun q => ¬ q ∣ B), p ∣ q ^ (n.factorization q) :=
      hp.prime.exists_mem_finset_dvd hpv
    obtain ⟨q, hq_mem, hpq⟩ := hmem
    have hq_pf : q ∈ n.primeFactors := (Finset.mem_filter.mp hq_mem).1
    have hq_not : ¬ q ∣ B := (Finset.mem_filter.mp hq_mem).2
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_pf
    have hp_dvd_q : p ∣ q := hp.dvd_of_dvd_pow hpq
    have hp_eq_q : p = q := (Nat.prime_dvd_prime_iff_eq hp hq_prime).mp hp_dvd_q
    subst hp_eq_q
    exact hq_not hpB
  have hu_dvd : u ∣ B ^ (Nat.log 2 H + 1) := by
    have hpow0 : B ^ (Nat.log 2 H + 1) ≠ 0 := pow_ne_zero _ hB0
    rw [← Nat.factorization_le_iff_dvd (by omega) hpow0]
    intro p
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    by_cases hp : p ∈ n.primeFactors.filter (fun q => q ∣ B)
    · have hp_pf : p ∈ n.primeFactors := (Finset.mem_filter.mp hp).1
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_pf
      have hpB : p ∣ B := (Finset.mem_filter.mp hp).2
      have hu_le_n : u.factorization p ≤ n.factorization p := by
        have hudvdn : u ∣ n := ⟨v, huv.symm⟩
        exact (Nat.factorization_le_iff_dvd (by omega) hn0).mpr hudvdn p
      have hfac_B : 1 ≤ B.factorization p := by
        have hpos : 0 < B.factorization p :=
          hp_prime.factorization_pos_of_dvd hB0 hpB
        omega
      have hexp_le : n.factorization p ≤ Nat.log 2 H + 1 := by
        have h2pow : 2 ^ (n.factorization p) ≤ n := by
          calc 2 ^ (n.factorization p)
              ≤ p ^ (n.factorization p) := Nat.pow_le_pow_left hp_prime.two_le _
            _ ≤ n := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd n p)
        have hlt : 2 ^ (n.factorization p) < 2 ^ (Nat.log 2 H + 1) := by
          have hHlt : H < 2 ^ (Nat.log 2 H + 1) :=
            Nat.lt_pow_succ_log_self (by norm_num) H
          omega
        have hlt_exp : n.factorization p < Nat.log 2 H + 1 :=
          (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hlt
        omega
      calc u.factorization p ≤ n.factorization p := hu_le_n
        _ ≤ Nat.log 2 H + 1 := hexp_le
        _ = (Nat.log 2 H + 1) * 1 := (mul_one _).symm
        _ ≤ (Nat.log 2 H + 1) * B.factorization p := Nat.mul_le_mul_left _ hfac_B
    · have hu0 : u.factorization p = 0 := by
        by_cases hp_prime : p.Prime
        · exact Nat.factorization_eq_zero_of_not_dvd (by
            intro hpu
            obtain ⟨q, hq_mem, hpq⟩ := hp_prime.prime.exists_mem_finset_dvd hpu
            have hq_pf : q ∈ n.primeFactors := (Finset.mem_filter.mp hq_mem).1
            have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_pf
            have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp_prime hq_prime).mp
              (hp_prime.dvd_of_dvd_pow hpq)
            subst heq
            exact hp hq_mem)
        · exact Nat.factorization_eq_zero_of_not_prime u hp_prime
      rw [hu0]
      exact Nat.zero_le _
  exact ⟨u, v, huv.symm, hu_pos, hv_pos, hu_dvd, hcop⟩

private lemma fromCoordsMod_add (ℓ m : ℕ)
    (c₁ c₂ : Fin ((ℓ - 1) / 2) → ZMod m × ZMod m) :
    RingAlg.fromCoordsMod ℓ m (c₁ + c₂) =
      RingAlg.fromCoordsMod ℓ m c₁ + RingAlg.fromCoordsMod ℓ m c₂ := by
  unfold RingAlg.fromCoordsMod
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← add_mul]
  congr 1
  apply CycloGaussMod.ext <;> simp [Pi.add_apply, Prod.fst_add, Prod.snd_add, map_add]

private def fromCoordsModAddEquiv {ℓ : ℕ} (hℓ3 : 3 ≤ ℓ) (m : ℕ) [NeZero m] :
    (Fin ((ℓ - 1) / 2) → ZMod m × ZMod m) ≃+ CycloGaussMod ℓ m :=
  AddEquiv.ofBijective
    (AddMonoidHom.mk' (RingAlg.fromCoordsMod ℓ m) (fromCoordsMod_add ℓ m))
    (RingAlg.fromCoordsMod_bijective hℓ3 m)

private def mkLambda {ℓ m : ℕ} (hℓ3 : 3 ≤ ℓ) [NeZero m] (D : ℕ)
    (α : Fin ((ℓ - 1) / 2) → GaussianInt) : CycloGaussMod ℓ m →+ ZMod m where
  toFun y :=
    let c := (fromCoordsModAddEquiv hℓ3 m).symm y
    ∑ k : Fin ((ℓ - 1) / 2),
      ((c k).1 * (((D : ℤ) * (α k).re : ℤ) : ZMod m) -
       (c k).2 * (((D : ℤ) * (α k).im : ℤ) : ZMod m))
  map_zero' := by simp
  map_add' y₁ y₂ := by
    simp only [map_add, Pi.add_apply, Prod.fst_add, Prod.snd_add, add_mul]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring

private lemma mkLambda_fromCoordsMod {ℓ m : ℕ} (hℓ3 : 3 ≤ ℓ) [NeZero m] (D : ℕ)
    (α : Fin ((ℓ - 1) / 2) → GaussianInt) (c : Fin ((ℓ - 1) / 2) → ZMod m × ZMod m) :
    mkLambda hℓ3 D α (RingAlg.fromCoordsMod ℓ m c) =
      ∑ k : Fin ((ℓ - 1) / 2),
        ((c k).1 * (((D : ℤ) * (α k).re : ℤ) : ZMod m) -
         (c k).2 * (((D : ℤ) * (α k).im : ℤ) : ZMod m)) := by
  change ∑ k : Fin ((ℓ - 1) / 2),
      (((fromCoordsModAddEquiv hℓ3 m).symm (fromCoordsModAddEquiv hℓ3 m c) k).1 *
        (((D : ℤ) * (α k).re : ℤ) : ZMod m) -
       ((fromCoordsModAddEquiv hℓ3 m).symm (fromCoordsModAddEquiv hℓ3 m c) k).2 *
        (((D : ℤ) * (α k).im : ℤ) : ZMod m)) = _
  rw [(fromCoordsModAddEquiv hℓ3 m).symm_apply_apply]

private lemma mkLambda_redMod {ℓ m : ℕ} (hℓ3 : 3 ≤ ℓ) [NeZero m] (D : ℕ)
    (α : Fin ((ℓ - 1) / 2) → GaussianInt) (h : CycloGauss ℓ) :
    mkLambda hℓ3 D α (CycloGaussMod.redMod ℓ m h) =
      (D : ZMod m) * (((∑ k : Fin ((ℓ - 1) / 2), RingAlg.toCoords hℓ3 h k * α k).re : ℤ) : ZMod m) := by
  set c := RingAlg.toCoords hℓ3 h
  have hred : CycloGaussMod.redMod ℓ m h =
      RingAlg.fromCoordsMod ℓ m (fun k => (((c k).re : ZMod m), ((c k).im : ZMod m))) := by
    conv_lhs => rw [← RingAlg.fromCoords_toCoords hℓ3 h]
    exact RingAlg.redMod_fromCoords ℓ m c
  rw [hred, mkLambda_fromCoordsMod]
  have hsum_re : ∀ s : Finset (Fin ((ℓ - 1) / 2)),
      (∑ k ∈ s, c k * α k).re = ∑ k ∈ s, ((c k).re * (α k).re - (c k).im * (α k).im) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have hadd : (c a * α a + ∑ x ∈ s, c x * α x).re =
          (c a * α a).re + (∑ x ∈ s, c x * α x).re := rfl
      rw [hadd, ih]
      have hmul : (c a * α a).re = (c a).re * (α a).re - (c a).im * (α a).im := by
        change (c a).re * (α a).re + (-1) * (c a).im * (α a).im = _
        ring
      rw [hmul]
  rw [hsum_re, Int.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  push_cast
  ring

private lemma mkLambda_gaussToRMod {ℓ m : ℕ} (hℓ3 : 3 ≤ ℓ) [NeZero m] (D : ℕ)
    (α : Fin ((ℓ - 1) / 2) → GaussianInt) (z : GaussianInt) :
    mkLambda hℓ3 D α (CycloGaussMod.gaussToRMod ℓ m z) =
      (((z.re * ((D : ℤ) * (α ⟨0, by omega⟩).re) -
        z.im * ((D : ℤ) * (α ⟨0, by omega⟩).im) : ℤ)) : ZMod m) := by
  let k0 : Fin ((ℓ - 1) / 2) := ⟨0, by omega⟩
  let c : Fin ((ℓ - 1) / 2) → ZMod m × ZMod m :=
    fun k => if k = k0 then ((z.re : ZMod m), (z.im : ZMod m)) else (0, 0)
  have hEq : CycloGaussMod.gaussToRMod ℓ m z = RingAlg.fromCoordsMod ℓ m c := by
    unfold RingAlg.fromCoordsMod
    rw [Finset.sum_eq_single k0]
    · simp only [c, ↓reduceIte, RingAlg.xElemMod, CycloGauss.xElem, k0, map_one, mul_one]
      apply CycloGaussMod.ext <;> simp [CycloGaussMod.gaussToRMod, map_intCast]
    · intro k _ hk
      have hc0 : (⟨((c k).1 : RealRingMod ℓ m), ((c k).2 : RealRingMod ℓ m)⟩ : CycloGaussMod ℓ m) = 0 := by
        apply CycloGaussMod.ext <;> simp [c, hk]
      rw [hc0, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hEq, mkLambda_fromCoordsMod, Finset.sum_eq_single k0]
  · simp only [c, ↓reduceIte]
    push_cast
    ring
  · intro k _ hk
    simp [c, hk]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma addSubgroup_mem_gcd {m : ℕ} (H : AddSubgroup (ZMod m)) {a b : ℕ}
    (ha : (a : ZMod m) ∈ H) (hb : (b : ZMod m) ∈ H) :
    ((Nat.gcd a b : ℕ) : ZMod m) ∈ H := by
  have hbez : ((Nat.gcd a b : ℕ) : ℤ) = (a : ℤ) * Nat.gcdA a b + (b : ℤ) * Nat.gcdB a b :=
    Nat.gcd_eq_gcd_ab a b
  have hcast : ((Nat.gcd a b : ℕ) : ZMod m) =
      (Nat.gcdA a b) • (a : ZMod m) + (Nat.gcdB a b) • (b : ZMod m) := by
    have h1 := congrArg (Int.cast (R := ZMod m)) hbez
    simp only [Int.cast_natCast, Int.cast_add, Int.cast_mul, zsmul_eq_mul, mul_comm] at h1 ⊢
    exact h1
  rw [hcast]
  exact H.add_mem (H.zsmul_mem ha _) (H.zsmul_mem hb _)

private lemma addSubgroup_mem_finset_gcd {ι : Type*} {m : ℕ} (H : AddSubgroup (ZMod m))
    (s : Finset ι) (f : ι → ℕ) (hf : ∀ i ∈ s, (f i : ZMod m) ∈ H) :
    ((s.gcd f : ℕ) : ZMod m) ∈ H := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.gcd_insert]
    exact addSubgroup_mem_gcd H (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma addSubgroup_mem_natAbs {m : ℕ} (H : AddSubgroup (ZMod m)) {x : ℤ}
    (hx : (x : ZMod m) ∈ H) : ((x.natAbs : ℕ) : ZMod m) ∈ H := by
  rcases Int.natAbs_eq x with h | h
  · have hcast : ((x.natAbs : ℕ) : ZMod m) = (x : ZMod m) := by
      rw [← Int.cast_natCast (R := ZMod m), ← h]
    rwa [hcast]
  · have hcast : ((x.natAbs : ℕ) : ZMod m) = -(x : ZMod m) := by
      have hneg : ((x.natAbs : ℕ) : ℤ) = -x := by omega
      rw [← Int.cast_natCast (R := ZMod m), hneg, Int.cast_neg]
    rw [hcast]
    exact H.neg_mem hx

private lemma mkLambda_surjective {ℓ m : ℕ} (hℓ3 : 3 ≤ ℓ) [NeZero m] (D : ℕ)
    (α : Fin ((ℓ - 1) / 2) → GaussianInt)
    (hcopD : Nat.Coprime m D)
    (hcopA : Nat.Coprime m (Finset.univ.gcd fun k : Fin ((ℓ - 1) / 2) =>
      Nat.gcd (α k).re.natAbs (α k).im.natAbs)) :
    Function.Surjective (mkLambda (m := m) hℓ3 D α) := by
  let H : AddSubgroup (ZMod m) := (mkLambda (m := m) hℓ3 D α).range
  have hmem_k : ∀ k : Fin ((ℓ - 1) / 2),
      (((D * Nat.gcd (α k).re.natAbs (α k).im.natAbs : ℕ) : ZMod m)) ∈ H := by
    intro k
    let c1 : Fin ((ℓ - 1) / 2) → ZMod m × ZMod m :=
      fun j => if j = k then (1, 0) else (0, 0)
    let c2 : Fin ((ℓ - 1) / 2) → ZMod m × ZMod m :=
      fun j => if j = k then (0, -1) else (0, 0)
    have hre : (((D : ℤ) * (α k).re : ℤ) : ZMod m) ∈ H := by
      refine ⟨RingAlg.fromCoordsMod ℓ m c1, ?_⟩
      rw [mkLambda_fromCoordsMod, Finset.sum_eq_single k]
      · simp [c1]
      · intro j _ hj; simp [c1, hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    have him : (((D : ℤ) * (α k).im : ℤ) : ZMod m) ∈ H := by
      refine ⟨RingAlg.fromCoordsMod ℓ m c2, ?_⟩
      rw [mkLambda_fromCoordsMod, Finset.sum_eq_single k]
      · simp [c2]
      · intro j _ hj; simp [c2, hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hre_nat : ((D * (α k).re.natAbs : ℕ) : ZMod m) ∈ H := by
      have h := addSubgroup_mem_natAbs H hre
      rwa [Int.natAbs_mul, Int.natAbs_natCast] at h
    have him_nat : ((D * (α k).im.natAbs : ℕ) : ZMod m) ∈ H := by
      have h := addSubgroup_mem_natAbs H him
      rwa [Int.natAbs_mul, Int.natAbs_natCast] at h
    have hgcd := addSubgroup_mem_gcd H hre_nat him_nat
    rwa [Nat.gcd_mul_left] at hgcd
  let G : ℕ := Finset.univ.gcd fun k : Fin ((ℓ - 1) / 2) =>
    D * Nat.gcd (α k).re.natAbs (α k).im.natAbs
  have hG_mem : ((G : ℕ) : ZMod m) ∈ H :=
    addSubgroup_mem_finset_gcd H Finset.univ _ (fun k _ => hmem_k k)
  have hG_eq : G = D * (Finset.univ.gcd fun k : Fin ((ℓ - 1) / 2) =>
      Nat.gcd (α k).re.natAbs (α k).im.natAbs) := by
    apply Nat.dvd_antisymm
    · by_cases hD0 : D = 0
      · subst hD0; simp [G]
      · have hD_dvd_G : D ∣ G :=
          Finset.dvd_gcd fun k _ => Nat.dvd_mul_right D _
        obtain ⟨q, hq⟩ := hD_dvd_G
        rw [hq]
        refine Nat.mul_dvd_mul_left D (Finset.dvd_gcd fun k hk => ?_)
        have h1 : D * q ∣ D * Nat.gcd (α k).re.natAbs (α k).im.natAbs := by
          rw [← hq]; exact Finset.gcd_dvd hk
        exact (Nat.mul_dvd_mul_iff_left (Nat.pos_of_ne_zero hD0)).mp h1
    · exact Finset.dvd_gcd fun k hk => Nat.mul_dvd_mul_left D (Finset.gcd_dvd hk)
  have hcopG : Nat.Coprime m G := by
    rw [hG_eq]
    exact hcopD.mul_right hcopA
  have h1_mem : (1 : ZMod m) ∈ H := by
    have hm_mem : ((m : ℕ) : ZMod m) ∈ H := by
      simp
    have hgcd1 := addSubgroup_mem_gcd H hm_mem hG_mem
    rwa [Nat.coprime_iff_gcd_eq_one.mp hcopG, Nat.cast_one] at hgcd1
  intro t
  have ht_mem : t ∈ H := by
    have hns := H.nsmul_mem h1_mem t.val
    simpa [nsmul_eq_mul, ZMod.natCast_zmod_val] using hns
  exact ht_mem

private lemma dvd_zmod_intCast_val {m p : ℕ} [NeZero m] (hpm : p ∣ m) (t : ℤ)
    (hpt : (p : ℤ) ∣ t) : p ∣ ((t : ZMod m)).val := by
  have h0 : (ZMod.castHom hpm (ZMod p)) (t : ZMod m) = 0 := by
    rw [map_intCast]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd t p).mpr hpt
  have hval : (((t : ZMod m).val : ℕ) : ZMod p) = 0 := by
    have h1 : (ZMod.castHom hpm (ZMod p)) (((t : ZMod m).val : ℕ) : ZMod m) = 0 := by
      rw [ZMod.natCast_zmod_val]
      exact h0
    rwa [map_natCast] at h1
  exact (ZMod.natCast_eq_zero_iff _ _).mp hval

private lemma nat_log_two_le_two_mul_log {H : ℕ} (hH : 2 ≤ H) :
    (Nat.log 2 H : ℝ) ≤ 2 * Real.log (H : ℝ) := by
  have hpow : (2 : ℝ) ^ (Nat.log 2 H) ≤ (H : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : H ≠ 0)
  have hlog : (Nat.log 2 H : ℝ) * Real.log 2 ≤ Real.log (H : ℝ) := by
    have h1 := Real.log_le_log (by positivity) hpow
    rwa [Real.log_pow] at h1
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 H)]

private lemma log_factorial_le_sq (n : ℕ) :
    Real.log (n.factorial : ℝ) ≤ (n : ℝ) ^ 2 := by
  by_cases hn0 : n = 0
  · subst hn0; simp
  · have hfac : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by
      exact_mod_cast Nat.factorial_le_pow n
    have hlog := Real.log_le_log (Nat.cast_pos.mpr (Nat.factorial_pos n)) hfac
    rw [Real.log_pow] at hlog
    have hlogn : Real.log (n : ℝ) ≤ (n : ℝ) := by
      have h := Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr (by omega : 0 < n))
      linarith
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    calc Real.log (n.factorial : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) := hlog
      _ ≤ (n : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_left hlogn hn_nn
      _ = (n : ℝ) ^ 2 := (sq _).symm

/-! ## Modularized Core of Lemma 2.2 (`lem_cover_err_sum`, `lem_cover_hit`) -/

private lemma lem_cover_err_sum {ℓ : ℕ} (hℓ_odd : Odd ℓ) (hℓ3 : 3 ≤ ℓ) (D : ℕ)
    (e_fn : Fin ((ℓ - 1) / 2) → ℂ) (h : CycloGauss ℓ) :
    let Vinv := (RingAlg.Vmat hℓ_odd hℓ3)⁻¹
    let a' : Fin ((ℓ - 1) / 2) → ℂ := fun j => ∑ k : Fin ((ℓ - 1) / 2), e_fn k * ((Vinv k j : ℝ) : ℂ)
    ∑ j : Fin ((ℓ - 1) / 2), a' j * (emb hℓ_odd hℓ3 j h / (D : ℂ)) =
      ∑ k : Fin ((ℓ - 1) / 2), (gaussToC (RingAlg.toCoords hℓ3 h k) / (D : ℂ)) * e_fn k := by
  intro Vinv a'
  let d := (ℓ - 1) / 2
  set c := RingAlg.toCoords hℓ3 h
  have hV_id : Vinv * RingAlg.Vmat hℓ_odd hℓ3 = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (RingAlg.Vmat_det_ne_zero hℓ_odd hℓ3))
  have hdelta : ∀ k l : Fin d,
      ∑ j : Fin d, ((Vinv k j : ℝ) : ℂ) * emb hℓ_odd hℓ3 j (CycloGauss.xElem ℓ l) =
        if k = l then (1 : ℂ) else 0 := by
    intro k l
    have hR : ∑ j : Fin d, Vinv k j * RingAlg.Vmat hℓ_odd hℓ3 j l =
        if k = l then (1 : ℝ) else 0 := by
      have hkl := congrFun (congrFun hV_id k) l
      simpa [Matrix.mul_apply, Matrix.one_apply] using hkl
    have hC := congrArg Complex.ofReal hR
    rw [Complex.ofReal_sum] at hC
    simp only [Complex.ofReal_mul] at hC
    have hstep : ∑ j : Fin d, ((Vinv k j : ℝ) : ℂ) * emb hℓ_odd hℓ3 j (CycloGauss.xElem ℓ l) =
        ∑ j : Fin d, ((Vinv k j : ℝ) : ℂ) * ((RingAlg.Vmat hℓ_odd hℓ3 j l : ℝ) : ℂ) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← RingAlg.embReal_xElemReal hℓ_odd hℓ3 j l]
      rfl
    rw [hstep, hC]
    split_ifs <;> simp
  have hemb_h : ∀ j : Fin d,
      emb hℓ_odd hℓ3 j h =
        ∑ l : Fin d, gaussToC (c l) * emb hℓ_odd hℓ3 j (CycloGauss.xElem ℓ l) := by
    intro j
    conv_lhs => rw [← RingAlg.fromCoords_toCoords hℓ3 h]
    exact RingAlg.emb_fromCoords hℓ_odd hℓ3 j c
  calc ∑ j : Fin d, a' j * (emb hℓ_odd hℓ3 j h / (D : ℂ))
      = (∑ j : Fin d, a' j * emb hℓ_odd hℓ3 j h) / (D : ℂ) := by
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j _ => by ring
    _ = (∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
          e_fn k * gaussToC (c l) * (((Vinv k j : ℝ) : ℂ) *
            emb hℓ_odd hℓ3 j (CycloGauss.xElem ℓ l))) / (D : ℂ) := by
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hemb_h j]
          dsimp [a']
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => by ring
    _ = (∑ k : Fin d, ∑ l : Fin d, e_fn k * gaussToC (c l) *
          ∑ j : Fin d, ((Vinv k j : ℝ) : ℂ) *
            emb hℓ_odd hℓ3 j (CycloGauss.xElem ℓ l)) / (D : ℂ) := by
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [← Finset.mul_sum]
    _ = (∑ k : Fin d, gaussToC (c k) * e_fn k) / (D : ℂ) := by
          congr 1
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_eq_single k]
          · rw [hdelta k k]
            simp [mul_comm]
          · intro l _ hl
            rw [hdelta k l]
            simp [Ne.symm hl]
          · intro h
            exact absurd (Finset.mem_univ k) h
    _ = ∑ k : Fin d, (gaussToC (c k) / (D : ℂ)) * e_fn k := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun k _ => by ring

private lemma lem_cover_hit
    {ℓ : ℕ} (hℓ_odd : Odd ℓ) (hℓ3 : 3 ≤ ℓ)
    {ε : ℝ} {H Y D : ℕ} (hD_pos : 1 ≤ D)
    {S : Finset (CycloGauss ℓ)}
    (hS_norm : ∀ h ∈ S, ∀ j : Fin ((ℓ - 1) / 2), ‖emb hℓ_odd hℓ3 j h‖ = (D : ℝ))
    (hS_hit :
      ∀ (m : ℕ), 1 ≤ m → m ≤ H ^ ((ℓ - 1) / 2) →
        Nat.Coprime m D →
        (∀ p : ℕ, p.Prime → p ∣ m → Y < p) →
        ∀ (Λ : CycloGaussMod ℓ m →+ ZMod m),
          Function.Surjective Λ →
          (∀ p : ℕ, p.Prime → p ∣ m → (p % ℓ = 1 ∨ p % ℓ = ℓ - 1) →
            ∀ w : GaussianInt, (p : ℕ) ∣ (Λ (CycloGaussMod.gaussToRMod ℓ m w)).val) →
          ∀ (a : Fin ((ℓ - 1) / 2) → ℂ),
            (∀ j, ‖a j‖ ≤ 2 * (((ℓ - 1) / 2 : ℕ) : ℝ) * (H : ℝ) *
              ((2 : ℝ) ^ ((ℓ - 1) / 2) * (((ℓ - 1) / 2).factorial : ℝ))) →
            ∃ h ∈ S,
              ∀ r : ℤ, (D : ZMod m) * (r : ZMod m) = Λ (CycloGaussMod.redMod ℓ m h) →
                distInt ((r : ℝ) / (m : ℝ) +
                  (∑ j : Fin ((ℓ - 1) / 2), a j * (emb hℓ_odd hℓ3 j h / (D : ℂ))).re) ≤ ε)
    {z : ℂ}
    {a_fn : Fin ((ℓ - 1) / 2) → GaussianInt} {b_fn : Fin ((ℓ - 1) / 2) → ℕ}
    (hab_ok : ∀ k : Fin ((ℓ - 1) / 2), 1 ≤ b_fn k ∧ b_fn k ≤ H ∧
      ‖xVal ℓ k * z -
        ((((D * Y.factorial) ^ (Nat.log 2 H + 2) : ℕ) : ℂ) / (b_fn k : ℂ)) *
          gaussToC (a_fn k)‖ ≤ (H : ℝ))
    (hb0_primes : ∀ p : ℕ, p.Prime → p ∣ b_fn ⟨0, by omega⟩ → p % ℓ ≠ 1 ∧ p % ℓ ≠ ℓ - 1) :
    ∃ u ∈ S.image (fun h => emb hℓ_odd hℓ3 ⟨0, by omega⟩ h / (D : ℂ)), Hits ε u z := by
  let d := (ℓ - 1) / 2
  have hd_pos : 0 < d := by omega
  let B_fac : ℕ := D * Y.factorial
  have hB_pos : 1 ≤ B_fac := Nat.mul_pos hD_pos (Nat.factorial_pos Y)
  let M : ℕ := B_fac ^ (Nat.log 2 H + 2)
  have hsplit : ∀ k : Fin d, ∃ u v : ℕ, b_fn k = u * v ∧ 1 ≤ u ∧ 1 ≤ v ∧
      u ∣ B_fac ^ (Nat.log 2 H + 1) ∧ Nat.Coprime v B_fac := fun k =>
    split_coprime_dvd_pow hB_pos (hab_ok k).1 (hab_ok k).2.1
  choose u_fn v_fn huv_eq hu_pos hv_pos hu_dvd hv_cop using hsplit
  have hw_ex : ∀ k : Fin d, ∃ w : ℕ, B_fac ^ (Nat.log 2 H + 1) = u_fn k * w := hu_dvd
  choose w_fn hw_eq using hw_ex
  let m_raw : ℕ := ∏ k : Fin d, v_fn k
  have hm_raw_pos : 1 ≤ m_raw :=
    Finset.one_le_prod fun k _ => hv_pos k
  have hm_raw_le : m_raw ≤ H ^ d := by
    have h1 : ∀ k ∈ (Finset.univ : Finset (Fin d)), v_fn k ≤ H := by
      intro k _
      have hv_le_b : v_fn k ≤ b_fn k := by
        have := huv_eq k; have := hu_pos k; nlinarith
      exact hv_le_b.trans (hab_ok k).2.1
    calc m_raw = ∏ k : Fin d, v_fn k := rfl
      _ ≤ ∏ _k : Fin d, H := Finset.prod_le_prod h1
      _ = H ^ d := by simp
  have hm_raw_cop_B : Nat.Coprime m_raw B_fac :=
    Nat.Coprime.prod_left fun k _ => hv_cop k
  have hm_raw_cop_D : Nat.Coprime m_raw D :=
    hm_raw_cop_B.coprime_dvd_right (Nat.dvd_mul_right D _)
  have hm_raw_primes : ∀ p : ℕ, p.Prime → p ∣ m_raw → Y < p := by
    intro p hp hpm
    by_contra hle
    push Not at hle
    have hp_fac : p ∣ Y.factorial := Nat.dvd_factorial hp.pos hle
    have hp_B : p ∣ B_fac := dvd_trans hp_fac (Nat.dvd_mul_left _ D)
    have hp_gcd : p ∣ Nat.gcd m_raw B_fac := Nat.dvd_gcd hpm hp_B
    rw [Nat.coprime_iff_gcd_eq_one.mp hm_raw_cop_B] at hp_gcd
    exact hp.ne_one (Nat.dvd_one.mp hp_gcd)
  let N_fn : Fin d → GaussianInt := fun k =>
    (((m_raw / v_fn k * Y.factorial * w_fn k : ℕ) : ℤ) : GaussianInt) * a_fn k
  let g_N : ℕ := Finset.univ.gcd fun k : Fin d => Nat.gcd (N_fn k).re.natAbs (N_fn k).im.natAbs
  let g_all : ℕ := Nat.gcd m_raw g_N
  have hg_pos : 1 ≤ g_all := Nat.pos_of_ne_zero (by
    intro h0
    have hm0 : m_raw = 0 := Nat.eq_zero_of_gcd_eq_zero_left h0
    omega)
  have hg_dvd_m : g_all ∣ m_raw := Nat.gcd_dvd_left m_raw g_N
  have hg_dvd_N : ∀ k : Fin d, (g_all : ℤ) ∣ (N_fn k).re ∧ (g_all : ℤ) ∣ (N_fn k).im := by
    intro k
    have hg_k : g_all ∣ Nat.gcd (N_fn k).re.natAbs (N_fn k).im.natAbs :=
      dvd_trans (Nat.gcd_dvd_right m_raw g_N) (Finset.gcd_dvd (Finset.mem_univ k))
    exact ⟨Int.natCast_dvd.mpr (dvd_trans hg_k (Nat.gcd_dvd_left _ _)),
           Int.natCast_dvd.mpr (dvd_trans hg_k (Nat.gcd_dvd_right _ _))⟩
  let m : ℕ := m_raw / g_all
  have hm_mul : m * g_all = m_raw := Nat.div_mul_cancel hg_dvd_m
  have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero (by
    intro h0
    rw [h0, zero_mul] at hm_mul
    omega)
  have : NeZero m := ⟨Nat.ne_of_gt hm_pos⟩
  have hm_dvd_raw : m ∣ m_raw := ⟨g_all, hm_mul.symm⟩
  have hm_le : m ≤ H ^ d := (Nat.le_of_dvd (by omega) hm_dvd_raw).trans hm_raw_le
  have hm_cop_D : Nat.Coprime m D := hm_raw_cop_D.coprime_dvd_left hm_dvd_raw
  have hm_primes : ∀ p : ℕ, p.Prime → p ∣ m → Y < p := fun p hp hpm =>
    hm_raw_primes p hp (dvd_trans hpm hm_dvd_raw)
  let α : Fin d → GaussianInt := fun k => ⟨(N_fn k).re / (g_all : ℤ), (N_fn k).im / (g_all : ℤ)⟩
  have hα_mul : ∀ k : Fin d, ((g_all : ℤ) : GaussianInt) * α k = N_fn k := by
    intro k
    ext
    · change (g_all : ℤ) * ((N_fn k).re / (g_all : ℤ)) + (-1) * 0 * _ = (N_fn k).re
      rw [mul_zero, zero_mul, add_zero]
      exact Int.mul_ediv_cancel' (hg_dvd_N k).1
    · change (g_all : ℤ) * ((N_fn k).im / (g_all : ℤ)) + 0 * _ = (N_fn k).im
      rw [zero_mul, add_zero]
      exact Int.mul_ediv_cancel' (hg_dvd_N k).2
  have hcopA : Nat.Coprime m (Finset.univ.gcd fun k : Fin d =>
      Nat.gcd (α k).re.natAbs (α k).im.natAbs) := by
    set g_α := Finset.univ.gcd fun k : Fin d => Nat.gcd (α k).re.natAbs (α k).im.natAbs
    have hα_re_abs : ∀ k : Fin d, g_all * (α k).re.natAbs = (N_fn k).re.natAbs := by
      intro k
      have h1 : (g_all : ℤ) * (α k).re = (N_fn k).re := Int.mul_ediv_cancel' (hg_dvd_N k).1
      simpa [Int.natAbs_mul, Int.natAbs_natCast] using congrArg Int.natAbs h1
    have hα_im_abs : ∀ k : Fin d, g_all * (α k).im.natAbs = (N_fn k).im.natAbs := by
      intro k
      have h1 : (g_all : ℤ) * (α k).im = (N_fn k).im := Int.mul_ediv_cancel' (hg_dvd_N k).2
      simpa [Int.natAbs_mul, Int.natAbs_natCast] using congrArg Int.natAbs h1
    have hgN_eq : g_N = g_all * g_α := by
      apply Nat.dvd_antisymm
      · obtain ⟨q, hq⟩ := Nat.gcd_dvd_right m_raw g_N
        rw [hq]
        refine Nat.mul_dvd_mul_left g_all (Finset.dvd_gcd fun k hk => ?_)
        have h1 : g_all * q ∣ Nat.gcd (N_fn k).re.natAbs (N_fn k).im.natAbs := by
          rw [← hq]; exact Finset.gcd_dvd hk
        rw [← hα_re_abs k, ← hα_im_abs k, Nat.gcd_mul_left] at h1
        exact (Nat.mul_dvd_mul_iff_left hg_pos).mp h1
      · refine Finset.dvd_gcd fun k hk => ?_
        rw [← hα_re_abs k, ← hα_im_abs k, Nat.gcd_mul_left]
        exact Nat.mul_dvd_mul_left g_all (Finset.gcd_dvd hk)
    have hgcd_eq : g_all * Nat.gcd m g_α = g_all := by
      calc g_all * Nat.gcd m g_α = Nat.gcd (g_all * m) (g_all * g_α) := (Nat.gcd_mul_left _ _ _).symm
        _ = Nat.gcd m_raw g_N := by rw [mul_comm g_all m, hm_mul, ← hgN_eq]
        _ = g_all := rfl
    rw [Nat.coprime_iff_gcd_eq_one]
    exact Nat.eq_of_mul_eq_mul_left hg_pos (by rw [mul_one]; exact hgcd_eq)
  let Λ : CycloGaussMod ℓ m →+ ZMod m := mkLambda (m := m) hℓ3 D α
  have hΛ_surj : Function.Surjective Λ := mkLambda_surjective (m := m) hℓ3 D α hm_cop_D hcopA
  have hΛ_vanish : ∀ p : ℕ, p.Prime → p ∣ m → (p % ℓ = 1 ∨ p % ℓ = ℓ - 1) →
      ∀ w : GaussianInt, (p : ℕ) ∣ (Λ (CycloGaussMod.gaussToRMod ℓ m w)).val := by
    intro p hp hpm hpmod w
    let k0 : Fin d := ⟨0, hd_pos⟩
    have hp_not_b0 : ¬ p ∣ b_fn k0 := by
      intro hpb
      have hne := hb0_primes p hp hpb
      rcases hpmod with h1 | h2
      · exact hne.1 h1
      · exact hne.2 h2
    have hp_not_v0 : ¬ p ∣ v_fn k0 := fun hpv =>
      hp_not_b0 (dvd_trans hpv ⟨u_fn k0, by rw [mul_comm]; exact huv_eq k0⟩)
    have hv0_dvd_raw : v_fn k0 ∣ m_raw := Finset.dvd_prod_of_mem v_fn (Finset.mem_univ k0)
    have hrel_N : ((v_fn k0 : ℤ) : GaussianInt) * N_fn k0 =
        ((m_raw : ℤ) : GaussianInt) *
          ((((Y.factorial * w_fn k0 : ℕ) : ℤ) : GaussianInt) * a_fn k0) := by
      have hN : v_fn k0 * (m_raw / v_fn k0 * Y.factorial * w_fn k0) =
          m_raw * (Y.factorial * w_fn k0) := by
        calc v_fn k0 * (m_raw / v_fn k0 * Y.factorial * w_fn k0)
            = (v_fn k0 * (m_raw / v_fn k0)) * (Y.factorial * w_fn k0) := by ring
          _ = m_raw * (Y.factorial * w_fn k0) := by rw [Nat.mul_div_cancel' hv0_dvd_raw]
      simp only [N_fn, Int.cast_natCast]
      rw [← mul_assoc, ← Nat.cast_mul, hN, Nat.cast_mul, mul_assoc]
    have hrel_α : ((v_fn k0 : ℤ) : GaussianInt) * α k0 =
        ((m : ℤ) : GaussianInt) *
          ((((Y.factorial * w_fn k0 : ℕ) : ℤ) : GaussianInt) * a_fn k0) := by
      have h1 : ((g_all : ℤ) : GaussianInt) * (((v_fn k0 : ℤ) : GaussianInt) * α k0) =
          ((g_all : ℤ) : GaussianInt) * (((m : ℤ) : GaussianInt) *
            ((((Y.factorial * w_fn k0 : ℕ) : ℤ) : GaussianInt) * a_fn k0)) := by
        calc ((g_all : ℤ) : GaussianInt) * (((v_fn k0 : ℤ) : GaussianInt) * α k0)
            = ((v_fn k0 : ℤ) : GaussianInt) * (((g_all : ℤ) : GaussianInt) * α k0) := by ring
          _ = ((v_fn k0 : ℤ) : GaussianInt) * N_fn k0 := by rw [hα_mul k0]
          _ = ((m_raw : ℤ) : GaussianInt) *
                ((((Y.factorial * w_fn k0 : ℕ) : ℤ) : GaussianInt) * a_fn k0) := hrel_N
          _ = ((g_all : ℤ) : GaussianInt) * (((m : ℤ) : GaussianInt) *
                ((((Y.factorial * w_fn k0 : ℕ) : ℤ) : GaussianInt) * a_fn k0)) := by
              simp only [Int.cast_natCast]
              rw [← hm_mul, Nat.cast_mul, mul_comm (m : GaussianInt) (g_all : GaussianInt), mul_assoc]
      have hg_ne : ((g_all : ℤ) : GaussianInt) ≠ 0 := by
        intro h0
        have hre := congrArg Zsqrtd.re h0
        change (g_all : ℤ) = 0 at hre
        omega
      exact mul_left_cancel₀ hg_ne h1
    have hp_dvd_α : (p : ℤ) ∣ (α k0).re ∧ (p : ℤ) ∣ (α k0).im := by
      set T_k0 : GaussianInt := ((((Y.factorial * w_fn k0 : ℕ) : ℤ) : GaussianInt) * a_fn k0)
      have hre_s : (v_fn k0 : ℤ) * (α k0).re = (m : ℤ) * T_k0.re := by
        have hre := congrArg Zsqrtd.re hrel_α
        change (v_fn k0 : ℤ) * (α k0).re + (-1) * 0 * (α k0).im =
          (m : ℤ) * T_k0.re + (-1) * 0 * T_k0.im at hre
        linarith
      have him_s : (v_fn k0 : ℤ) * (α k0).im = (m : ℤ) * T_k0.im := by
        have him := congrArg Zsqrtd.im hrel_α
        change (v_fn k0 : ℤ) * (α k0).im + 0 * (α k0).re =
          (m : ℤ) * T_k0.im + 0 * T_k0.re at him
        linarith
      have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      have hp_not_v0Z : ¬ (p : ℤ) ∣ (v_fn k0 : ℤ) := fun h =>
        hp_not_v0 (Int.natCast_dvd_natCast.mp h)
      have hpmZ : (p : ℤ) ∣ (m : ℤ) := Int.natCast_dvd_natCast.mpr hpm
      exact ⟨(hp_int.dvd_or_dvd (by rw [hre_s]; exact dvd_mul_of_dvd_left hpmZ _)).resolve_left hp_not_v0Z,
             (hp_int.dvd_or_dvd (by rw [him_s]; exact dvd_mul_of_dvd_left hpmZ _)).resolve_left hp_not_v0Z⟩
    rw [show Λ (CycloGaussMod.gaussToRMod ℓ m w) =
        (((w.re * ((D : ℤ) * (α k0).re) - w.im * ((D : ℤ) * (α k0).im) : ℤ)) : ZMod m) from
          mkLambda_gaussToRMod hℓ3 D α w]
    refine dvd_zmod_intCast_val hpm _ ?_
    exact dvd_sub
      (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hp_dvd_α.1 _) _)
      (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hp_dvd_α.2 _) _)
  let q_fn : Fin d → ℂ := fun k => ((M : ℂ) / (b_fn k : ℂ)) * gaussToC (a_fn k)
  let e_fn : Fin d → ℂ := fun k => xVal ℓ k * z - q_fn k
  let Vinv : Matrix (Fin d) (Fin d) ℝ := (RingAlg.Vmat hℓ_odd hℓ3)⁻¹
  let a' : Fin d → ℂ := fun j => ∑ k : Fin d, e_fn k * ((Vinv k j : ℝ) : ℂ)
  let V₀ : ℝ := (2 : ℝ) ^ d * (d.factorial : ℝ)
  have ha'_norm : ∀ j : Fin d, ‖a' j‖ ≤ 2 * (d : ℝ) * (H : ℝ) * V₀ := by
    intro j
    calc ‖a' j‖ ≤ ∑ k : Fin d, ‖e_fn k * ((Vinv k j : ℝ) : ℂ)‖ := norm_sum_le _ _
      _ = ∑ k : Fin d, ‖e_fn k‖ * |Vinv k j| := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ ∑ _k : Fin d, (H : ℝ) * V₀ := by
          refine Finset.sum_le_sum fun k _ => ?_
          exact mul_le_mul (hab_ok k).2.2 (RingAlg.abs_Vmat_inv_le hℓ_odd hℓ3 k j)
            (abs_nonneg _) (Nat.cast_nonneg H)
      _ = (d : ℝ) * (H : ℝ) * V₀ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ 2 * (d : ℝ) * (H : ℝ) * V₀ := by
          have : (0 : ℝ) ≤ (d : ℝ) * (H : ℝ) * V₀ := by dsimp [V₀]; positivity
          linarith
  obtain ⟨h, hhS, hh_hit⟩ :=
    hS_hit m hm_pos hm_le hm_cop_D hm_primes Λ hΛ_surj hΛ_vanish a' ha'_norm
  refine ⟨emb hℓ_odd hℓ3 ⟨0, hd_pos⟩ h / (D : ℂ), Finset.mem_image_of_mem _ hhS, ?_⟩
  have hD_neC : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm_neC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hu_norm : ‖emb hℓ_odd hℓ3 ⟨0, hd_pos⟩ h / (D : ℂ)‖ = 1 := by
    rw [norm_div, hS_norm h hhS ⟨0, hd_pos⟩, Complex.norm_natCast]
    exact div_self (Nat.cast_ne_zero.mpr (by omega))
  refine ⟨hu_norm, ?_⟩
  set c := RingAlg.toCoords hℓ3 h
  let r : ℤ := (∑ k : Fin d, c k * α k).re
  have hdist_r := hh_hit r (mkLambda_redMod hℓ3 D α h).symm
  have hq_div_D : ∀ k : Fin d, q_fn k / (D : ℂ) = gaussToC (α k) / (m : ℂ) := by
    intro k
    have hv_dvd_raw : v_fn k ∣ m_raw := Finset.dvd_prod_of_mem v_fn (Finset.mem_univ k)
    have hM_eq : M = D * Y.factorial * u_fn k * w_fn k := by
      dsimp [M, B_fac]
      rw [show Nat.log 2 H + 2 = (Nat.log 2 H + 1) + 1 by omega, pow_succ,
          mul_comm _ (D * Y.factorial), hw_eq k]
      ring
    have hmq : (m : ℂ) * q_fn k = (D : ℂ) * gaussToC (α k) := by
      have hg_neC : (g_all : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      apply mul_left_cancel₀ hg_neC
      have hLHS : (g_all : ℂ) * ((m : ℂ) * q_fn k) = (D : ℂ) * gaussToC (N_fn k) := by
        have hgmC : (g_all : ℂ) * (m : ℂ) = (m_raw : ℂ) := by
          exact_mod_cast (by rw [mul_comm]; exact hm_mul)
        have hbv : (b_fn k : ℂ) = (u_fn k : ℂ) * (v_fn k : ℂ) := by exact_mod_cast huv_eq k
        have hu_neC : (u_fn k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hu_pos k; omega)
        have hv_neC : (v_fn k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hv_pos k; omega)
        have hmdiv : (m_raw : ℂ) = (v_fn k : ℂ) * ((m_raw / v_fn k : ℕ) : ℂ) := by
          exact_mod_cast (Nat.mul_div_cancel' hv_dvd_raw).symm
        simp only [q_fn, N_fn, Int.cast_natCast]
        rw [← mul_assoc, hgmC, hM_eq, hbv, map_mul, map_natCast, hmdiv]
        push_cast
        field_simp [hu_neC, hv_neC]
      have hRHS : (g_all : ℂ) * ((D : ℂ) * gaussToC (α k)) = (D : ℂ) * gaussToC (N_fn k) := by
        have h1 := congrArg gaussToC (hα_mul k)
        rw [map_mul, map_intCast] at h1
        push_cast at h1
        calc (g_all : ℂ) * ((D : ℂ) * gaussToC (α k))
            = (D : ℂ) * ((g_all : ℂ) * gaussToC (α k)) := by ring
          _ = (D : ℂ) * gaussToC (N_fn k) := by rw [h1]
      rw [hLHS, hRHS]
    rw [div_eq_div_iff hD_neC hm_neC]
    calc q_fn k * (m : ℂ) = (m : ℂ) * q_fn k := mul_comm _ _
      _ = (D : ℂ) * gaussToC (α k) := hmq
      _ = gaussToC (α k) * (D : ℂ) := mul_comm _ _
  have herr_eq := lem_cover_err_sum hℓ_odd hℓ3 D e_fn h
  have hre_main :
      (emb hℓ_odd hℓ3 ⟨0, hd_pos⟩ h / (D : ℂ) * z).re =
        (r : ℝ) / (m : ℝ) +
          (∑ j : Fin d, a' j * (emb hℓ_odd hℓ3 j h / (D : ℂ))).re := by
    have hemb0 : emb hℓ_odd hℓ3 ⟨0, hd_pos⟩ h = ∑ k : Fin d, gaussToC (c k) * xVal ℓ k := by
      conv_lhs => rw [← RingAlg.fromCoords_toCoords hℓ3 h]
      rw [RingAlg.emb_fromCoords]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [emb_zero_xElem]
    have hsplit_uz :
        emb hℓ_odd hℓ3 ⟨0, hd_pos⟩ h / (D : ℂ) * z =
          gaussToC (∑ k : Fin d, c k * α k) / (m : ℂ) +
            ∑ j : Fin d, a' j * (emb hℓ_odd hℓ3 j h / (D : ℂ)) := by
      rw [herr_eq, hemb0, Finset.sum_div, Finset.sum_mul]
      have hdecomp : ∀ k : Fin d,
          gaussToC (c k) * xVal ℓ k / (D : ℂ) * z =
            gaussToC (c k * α k) / (m : ℂ) + gaussToC (c k) / (D : ℂ) * e_fn k := by
        intro k
        have hxz : xVal ℓ k * z = q_fn k + e_fn k := by dsimp [e_fn]; ring
        calc gaussToC (c k) * xVal ℓ k / (D : ℂ) * z
            = gaussToC (c k) * (xVal ℓ k * z) / (D : ℂ) := by ring
          _ = gaussToC (c k) * (q_fn k + e_fn k) / (D : ℂ) := by rw [hxz]
          _ = gaussToC (c k) * (q_fn k / (D : ℂ)) + gaussToC (c k) / (D : ℂ) * e_fn k := by ring
          _ = gaussToC (c k) * (gaussToC (α k) / (m : ℂ)) +
                gaussToC (c k) / (D : ℂ) * e_fn k := by rw [hq_div_D k]
          _ = gaussToC (c k * α k) / (m : ℂ) + gaussToC (c k) / (D : ℂ) * e_fn k := by
                rw [map_mul]; ring
      simp_rw [hdecomp]
      rw [Finset.sum_add_distrib, map_sum, Finset.sum_div]
    rw [hsplit_uz, Complex.add_re]
    congr 1
    rw [show (m : ℂ) = ((m : ℝ) : ℂ) by simp, Complex.div_ofReal_re, gaussToC_re]
  rw [hre_main]
  exact hdist_r

/-! ## Lemma 2.2 (`lem_cover`) from `SampleHyp` -/

theorem lem_cover (hSample : SampleHyp) :
    ∃ (C_M C_U : ℕ),
      ∀ (ℓ : ℕ), ℓ.Prime → ∀ (hℓ12 : ℓ % 12 = 11),
      ∀ (ε : ℝ), 0 < ε → ε ≤ 1 / 4 →
      ∀ (H : ℕ), 2 ≤ H →
        ∃ (M : ℕ) (U : Finset ℂ),
          1 ≤ M ∧
          Real.log (M : ℝ) ≤ ((ℓ : ℝ) + Real.log (1 / ε) + Real.log (H : ℝ) + 2) ^ C_M ∧
          (∀ u ∈ U, ‖u‖ = 1) ∧
          (U.card : ℝ) ≤
            (1 / ε) * ((ℓ : ℝ) + Real.log (1 / ε) + Real.log (H : ℝ) + 2) ^ C_U ∧
          ∀ z : ℂ,
            (∃ (a : Fin ((ℓ - 1) / 2) → GaussianInt) (b : Fin ((ℓ - 1) / 2) → ℕ),
              (∀ k, 1 ≤ b k ∧ b k ≤ H ∧
                ‖xVal ℓ k * z - ((M : ℂ) / (b k : ℂ)) * gaussToC (a k)‖ ≤ (H : ℝ)) ∧
              (∀ p : ℕ, p.Prime → p ∣ b ⟨0, by omega⟩ → p % ℓ ≠ 1 ∧ p % ℓ ≠ ℓ - 1)) →
            ∃ u ∈ U, Hits ε u z := by
  obtain ⟨C_Y, C_D, C_S, hS_all⟩ := hSample
  refine ⟨max (2 * C_D + 6) (4 * C_Y + 6), 2 * C_S + 4, ?_⟩
  intro ℓ hℓ_prime hℓ12 ε hε0 hε4 H hH
  have hℓ_odd : Odd ℓ := Nat.odd_iff.mpr (by omega)
  have hℓ3 : 3 ≤ ℓ := by omega
  set d := (ℓ - 1) / 2 with hd_def
  have hd_pos : 0 < d := by omega
  have hd_le_ℓ : (d : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (show d ≤ ℓ by omega)
  let m₀ : ℕ := H ^ d
  have hm₀ : 2 ≤ m₀ := by
    calc 2 ≤ H := hH
      _ = H ^ 1 := (pow_one H).symm
      _ ≤ H ^ d := Nat.pow_le_pow_right (by omega) hd_pos
  let V₀ : ℝ := (2 : ℝ) ^ d * (d.factorial : ℝ)
  have hV₀_ge : 2 ≤ V₀ := by
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ d := by
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (2 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) hd_pos
    have hfac : (1 : ℝ) ≤ (d.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos d
    nlinarith
  let U_bound : ℝ := 2 * (d : ℝ) * (H : ℝ) * V₀
  have hU_ge : 2 ≤ U_bound := by
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
    have hH2 : (2 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
    have h2d : (2 : ℝ) ≤ 2 * (d : ℝ) := by linarith
    have h2dH : (2 : ℝ) ≤ 2 * (d : ℝ) * (H : ℝ) := by nlinarith
    dsimp [U_bound]
    nlinarith
  obtain ⟨Y, D, S, _hY_gt, hD_pos, hY_bd, hD_bd, hS_card, hS_norm, hS_hit⟩ :=
    hS_all ℓ hℓ_prime hℓ12 hℓ_odd hℓ3 ε hε0 hε4 m₀ hm₀ U_bound hU_ge
  let E : ℕ := Nat.log 2 H + 2
  let B_fac : ℕ := D * Y.factorial
  have hB_pos : 1 ≤ B_fac := Nat.mul_pos hD_pos (Nat.factorial_pos Y)
  let M : ℕ := B_fac ^ E
  have hM_pos : 1 ≤ M := Nat.one_le_pow E B_fac hB_pos
  let U_set : Finset ℂ := S.image (fun h => emb hℓ_odd hℓ3 ⟨0, hd_pos⟩ h / (D : ℂ))
  set Q : ℝ := (ℓ : ℝ) + Real.log (1 / ε) + Real.log (H : ℝ) + 2 with hQ_def
  have hlogε_nn : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [one_le_div hε0]; linarith)
  have hlogH_nn : 0 ≤ Real.log (H : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ H))
  have hℓ_ge11 : (11 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (by omega : 11 ≤ ℓ)
  have hQ_ge : 13 ≤ Q := by linarith
  have hQ1 : (1 : ℝ) ≤ Q := by linarith
  have hlog_m₀ : Real.log (m₀ : ℝ) ≤ (ℓ : ℝ) * Real.log (H : ℝ) := by
    dsimp [m₀]
    rw [Nat.cast_pow, Real.log_pow]
    exact mul_le_mul_of_nonneg_right hd_le_ℓ hlogH_nn
  have hlog_V₀ : Real.log V₀ ≤ (ℓ : ℝ) + (ℓ : ℝ) ^ 2 := by
    dsimp [V₀]
    rw [Real.log_mul (by positivity) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)),
        Real.log_pow]
    have hlog2 : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h1 : (d : ℝ) * Real.log 2 ≤ (ℓ : ℝ) := by nlinarith
    have h2 : Real.log (d.factorial : ℝ) ≤ (ℓ : ℝ) ^ 2 :=
      (log_factorial_le_sq d).trans (pow_le_pow_left₀ (Nat.cast_nonneg d) hd_le_ℓ 2)
    linarith
  have hlog_U : Real.log U_bound ≤ 2 + 2 * (ℓ : ℝ) + (ℓ : ℝ) ^ 2 + Real.log (H : ℝ) := by
    dsimp [U_bound]
    have hd_posR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
    have hH_posR : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr (by omega)
    have hV_posR : (0 : ℝ) < V₀ := by linarith
    rw [Real.log_mul (by positivity) hV_posR.ne',
        Real.log_mul (by positivity) hH_posR.ne',
        Real.log_mul (by positivity) hd_posR.ne']
    have hlog2 : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hlogd : Real.log (d : ℝ) ≤ (ℓ : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos hd_posR]
    linarith
  have harg_le : (ℓ : ℝ) + Real.log (1 / ε) + Real.log (m₀ : ℝ) + Real.log U_bound + 2 ≤ Q ^ 2 := by
    nlinarith [hlog_m₀, hlog_U, hQ_ge, hlogε_nn, hlogH_nn, hℓ_ge11]
  have hargY_le : (ℓ : ℝ) + Real.log (m₀ : ℝ) + 2 ≤ Q ^ 2 := by
    nlinarith [hlog_m₀, hQ_ge, hlogε_nn, hlogH_nn, hℓ_ge11]
  have hlogm0_nn : 0 ≤ Real.log (m₀ : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m₀))
  have hlogU_nn : 0 ≤ Real.log U_bound := Real.log_nonneg (by linarith)
  refine ⟨M, U_set, hM_pos, ?_, ?_, ?_, ?_⟩
  · have hlogM_eq : Real.log (M : ℝ) = (E : ℝ) * (Real.log (D : ℝ) + Real.log (Y.factorial : ℝ)) := by
      dsimp [M, B_fac]
      rw [Nat.cast_pow, Real.log_pow, Nat.cast_mul,
          Real.log_mul (Nat.cast_ne_zero.mpr (by omega))
            (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero Y))]
    have hE_le : (E : ℝ) ≤ 2 * Q := by
      dsimp [E]; push_cast; linarith [nat_log_two_le_two_mul_log hH]
    have hD_le : Real.log (D : ℝ) ≤ Q ^ (2 * C_D) := by
      calc Real.log (D : ℝ)
          ≤ ((ℓ : ℝ) + Real.log (1 / ε) + Real.log (m₀ : ℝ) + Real.log U_bound + 2) ^ C_D := hD_bd
        _ ≤ (Q ^ 2) ^ C_D := pow_le_pow_left₀ (by linarith) harg_le C_D
        _ = Q ^ (2 * C_D) := (pow_mul Q 2 C_D).symm
    have hYfac_le : Real.log (Y.factorial : ℝ) ≤ Q ^ (4 * C_Y) := by
      have hY_le_Q : (Y : ℝ) ≤ Q ^ (2 * C_Y) := by
        calc (Y : ℝ) ≤ ((ℓ : ℝ) + Real.log (m₀ : ℝ) + 2) ^ C_Y := hY_bd
          _ ≤ (Q ^ 2) ^ C_Y := pow_le_pow_left₀ (by linarith) hargY_le C_Y
          _ = Q ^ (2 * C_Y) := (pow_mul Q 2 C_Y).symm
      calc Real.log (Y.factorial : ℝ) ≤ (Y : ℝ) ^ 2 := log_factorial_le_sq Y
        _ ≤ (Q ^ (2 * C_Y)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg Y) hY_le_Q 2
        _ = Q ^ (4 * C_Y) := by rw [← pow_mul]; ring_nf
    set K_M := max (2 * C_D + 6) (4 * C_Y + 6)
    have hD_le2 : Real.log (D : ℝ) ≤ Q ^ (K_M - 2) :=
      hD_le.trans (pow_le_pow_right₀ hQ1 (by omega))
    have hY_le2 : Real.log (Y.factorial : ℝ) ≤ Q ^ (K_M - 2) :=
      hYfac_le.trans (pow_le_pow_right₀ hQ1 (by omega))
    rw [hlogM_eq]
    calc (E : ℝ) * (Real.log (D : ℝ) + Real.log (Y.factorial : ℝ))
        ≤ (2 * Q) * (Q ^ (K_M - 2) + Q ^ (K_M - 2)) :=
          mul_le_mul hE_le (add_le_add hD_le2 hY_le2)
            (add_nonneg (Real.log_nonneg (by exact_mod_cast hD_pos))
              (Real.log_nonneg (by exact_mod_cast Nat.factorial_pos Y))) (by linarith)
      _ = 4 * Q * Q ^ (K_M - 2) := by ring
      _ ≤ Q * Q * Q ^ (K_M - 2) :=
          mul_le_mul_of_nonneg_right (by nlinarith : 4 * Q ≤ Q * Q) (by positivity)
      _ = Q ^ K_M := by
          have hK2 : K_M = 2 + (K_M - 2) := by omega
          conv_rhs => rw [hK2, pow_add, sq]
  · intro u hu
    rcases Finset.mem_image.mp hu with ⟨h, hhS, rfl⟩
    rw [norm_div, hS_norm h hhS ⟨0, hd_pos⟩, Complex.norm_natCast]
    exact div_self (Nat.cast_ne_zero.mpr (by omega))
  · have hcard_le : (U_set.card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast Finset.card_image_le
    calc (U_set.card : ℝ) ≤ (S.card : ℝ) := hcard_le
      _ ≤ (1 / ε) * ((ℓ : ℝ) + Real.log (1 / ε) + Real.log (m₀ : ℝ) + Real.log U_bound + 2) ^ C_S := hS_card
      _ ≤ (1 / ε) * (Q ^ 2) ^ C_S :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) harg_le C_S) (by positivity)
      _ = (1 / ε) * Q ^ (2 * C_S) := by rw [← pow_mul]
      _ ≤ (1 / ε) * Q ^ (2 * C_S + 4) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hQ1 (by omega)) (by positivity)
  · intro z ⟨a_fn, b_fn, hab_ok, hb0_primes⟩
    exact lem_cover_hit hℓ_odd hℓ3 hD_pos hS_norm hS_hit hab_ok hb0_primes

/-! ## Theorem 1.1 (`pyjama_power_of_hyps`) and Doubly-Exponential Corollary -/

private lemma exists_good_prime_avoiding_den {S_primes : Finset ℕ} {b₀ H : ℕ}
    (hb0 : 1 ≤ b₀) (hb0H : b₀ ≤ H)
    (hS_prime : ∀ ℓ ∈ S_primes, ℓ.Prime)
    (hS_card : 2 * Nat.log 2 H + 2 ≤ S_primes.card) :
    ∃ ℓ ∈ S_primes, ∀ p : ℕ, p.Prime → p ∣ b₀ → p % ℓ ≠ 1 ∧ p % ℓ ≠ ℓ - 1 := by
  classical
  let Bad : Finset ℕ := S_primes.filter (fun ℓ =>
    ∃ p : ℕ, p.Prime ∧ p ∣ b₀ ∧ (p % ℓ = 1 ∨ p % ℓ = ℓ - 1))
  let Q : ℕ := ∏ p ∈ b₀.primeFactors, (p ^ 2 - 1)
  have hQ_pos : 1 ≤ Q := by
    refine Finset.one_le_prod fun p hp => ?_
    have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
    have : 4 ≤ p ^ 2 := by nlinarith
    omega
  have hQ_le : Q ≤ H ^ 2 := by
    have hprod_le : ∏ p ∈ b₀.primeFactors, p ≤ b₀ :=
      Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd b₀)
    calc Q = ∏ p ∈ b₀.primeFactors, (p ^ 2 - 1) := rfl
      _ ≤ ∏ p ∈ b₀.primeFactors, p ^ 2 :=
          Finset.prod_le_prod (fun p _ => Nat.sub_le _ _)
      _ = (∏ p ∈ b₀.primeFactors, p) ^ 2 := Finset.prod_pow _ _ _
      _ ≤ b₀ ^ 2 := Nat.pow_le_pow_left hprod_le 2
      _ ≤ H ^ 2 := Nat.pow_le_pow_left hb0H 2
  have hBad_sub : Bad ⊆ Q.primeFactors := by
    intro ℓ hℓ
    have hℓS : ℓ ∈ S_primes := (Finset.mem_filter.mp hℓ).1
    have hℓP : ℓ.Prime := hS_prime ℓ hℓS
    obtain ⟨p, hp, hpb, hpmod⟩ := (Finset.mem_filter.mp hℓ).2
    have hp_mem : p ∈ b₀.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpb, by omega⟩
    have hℓ_dvd_p2 : ℓ ∣ p ^ 2 - 1 := by
      have hp1 : 1 ≤ p := hp.one_le
      have hfac : p ^ 2 - 1 = (p - 1) * (p + 1) := by
        zify [hp1, show 1 ≤ p ^ 2 by nlinarith]
        ring
      rw [hfac]
      rcases hpmod with h1 | h2
      · have hmod : p ≡ 1 [MOD ℓ] := by
          change p % ℓ = 1 % ℓ
          rw [h1, Nat.mod_eq_of_lt hℓP.one_lt]
        exact dvd_mul_of_dvd_left ((Nat.modEq_iff_dvd' hp1).mp hmod.symm) _
      · have hdiv : (p + 1) % ℓ = 0 := by
          rw [Nat.add_mod, h2]
          have : ℓ - 1 + 1 % ℓ = ℓ := by
            rw [Nat.mod_eq_of_lt hℓP.one_lt]; have := hℓP.two_le; omega
          rw [this, Nat.mod_self]
        exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero hdiv) _
    have hℓ_dvd_Q : ℓ ∣ Q := dvd_trans hℓ_dvd_p2 (Finset.dvd_prod_of_mem _ hp_mem)
    exact Nat.mem_primeFactors.mpr ⟨hℓP, hℓ_dvd_Q, by omega⟩
  have hBad_pow : 2 ^ Bad.card ≤ H ^ 2 := by
    calc 2 ^ Bad.card = ∏ _ℓ ∈ Bad, 2 := by simp
      _ ≤ ∏ ℓ ∈ Bad, ℓ := Finset.prod_le_prod fun ℓ hℓ =>
            (hS_prime ℓ (Finset.mem_filter.mp hℓ).1).two_le
      _ ≤ ∏ ℓ ∈ Q.primeFactors, ℓ := Finset.prod_le_prod_of_subset_of_one_le hBad_sub
            (fun ℓ hℓ _ => (Nat.prime_of_mem_primeFactors hℓ).one_le)
      _ ≤ Q := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd Q)
      _ ≤ H ^ 2 := hQ_le
  have hBad_lt : Bad.card < S_primes.card := by
    have hHlt : H < 2 ^ (Nat.log 2 H + 1) := Nat.lt_pow_succ_log_self (by norm_num) H
    have hH2lt : H ^ 2 < 2 ^ (2 * Nat.log 2 H + 2) := by
      calc H ^ 2 < (2 ^ (Nat.log 2 H + 1)) ^ 2 := Nat.pow_lt_pow_left hHlt (by norm_num)
        _ = 2 ^ (2 * Nat.log 2 H + 2) := by rw [← pow_mul]; ring_nf
    have hcard_lt : Bad.card < 2 * Nat.log 2 H + 2 :=
      (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp (lt_of_le_of_lt hBad_pow hH2lt)
    omega
  obtain ⟨ℓ, hℓS, hℓ_notBad⟩ := Finset.exists_mem_notMem_of_card_lt_card hBad_lt
  refine ⟨ℓ, hℓS, ?_⟩
  intro p hp hpb
  by_contra h
  push Not at h
  apply hℓ_notBad
  refine Finset.mem_filter.mpr ⟨hℓS, p, hp, hpb, ?_⟩
  by_cases h1 : p % ℓ = 1
  · exact Or.inl h1
  · exact Or.inr (h h1)

private lemma poly_log_le_inv_eps {ε A : ℝ} {P : ℕ} (hε0 : 0 < ε) (hA : 0 < A)
    (hL_ge : A * ((P + 1).factorial : ℝ) + 1 ≤ Real.log (1 / ε)) :
    (1 / ε) * A * (Real.log (1 / ε)) ^ P ≤ ε ^ (-(2 : ℝ)) := by
  set L := Real.log (1 / ε)
  have hfac_pos : (0 : ℝ) < ((P + 1).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hL_pos : 0 < L := by nlinarith
  have hexp_L : Real.exp L = 1 / ε := Real.exp_log (by positivity)
  have hpow_fac : L ^ (P + 1) / ((P + 1).factorial : ℝ) ≤ Real.exp L :=
    Real.pow_div_factorial_le_exp L hL_pos.le (P + 1)
  have hL_big : A * ((P + 1).factorial : ℝ) ≤ L := by linarith
  have hpoly_le : A * L ^ P ≤ 1 / ε := by
    rw [← hexp_L]
    have hmul : A * L ^ P ≤ L ^ (P + 1) / ((P + 1).factorial : ℝ) := by
      rw [le_div_iff₀ hfac_pos, pow_succ]
      calc A * L ^ P * ((P + 1).factorial : ℝ)
          = (A * ((P + 1).factorial : ℝ)) * L ^ P := by ring
        _ ≤ L * L ^ P := mul_le_mul_of_nonneg_right hL_big (by positivity)
        _ = L ^ P * L := mul_comm _ _
    exact hmul.trans hpow_fac
  calc (1 / ε) * A * L ^ P = (1 / ε) * (A * L ^ P) := by ring
    _ ≤ (1 / ε) * (1 / ε) := mul_le_mul_of_nonneg_left hpoly_le (by positivity)
    _ = ε ^ (-(2 : ℝ)) := by
        rw [Real.rpow_neg hε0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        field_simp [hε0.ne']

private lemma pyjama_union_card_le
    {S_primes : Finset ℕ} {K : ℕ} (hK1 : 1 ≤ K) (hS_card : S_primes.card = K)
    (hS_le : ∀ ℓ ∈ S_primes, ℓ ≤ K ^ 2)
    {U_main : Finset ℂ} {Ucov : ℕ → Finset ℂ}
    {Uaux : (ℓ : ℕ) → Fin ((ℓ - 1) / 2) → Finset ℂ}
    {B_each : ℝ} (hB_nn : 0 ≤ B_each)
    (h1 : (U_main.card : ℝ) ≤ B_each)
    (h2 : ∀ ℓ ∈ S_primes, ((Ucov ℓ).card : ℝ) ≤ B_each)
    (h3 : ∀ ℓ ∈ S_primes, ∀ k : Fin ((ℓ - 1) / 2), ((Uaux ℓ k).card : ℝ) ≤ B_each) :
    (((U_main ∪ S_primes.biUnion Ucov ∪
        S_primes.biUnion fun ℓ => Finset.univ.biUnion fun k : Fin ((ℓ - 1) / 2) => Uaux ℓ k).card :
      ℕ) : ℝ) ≤ 3 * (K : ℝ) ^ 3 * B_each := by
  classical
  have hn : (U_main ∪ S_primes.biUnion Ucov ∪
      S_primes.biUnion fun ℓ => Finset.univ.biUnion fun k : Fin ((ℓ - 1) / 2) => Uaux ℓ k).card ≤
      U_main.card + (∑ ℓ ∈ S_primes, (Ucov ℓ).card) +
      (∑ ℓ ∈ S_primes, ∑ k : Fin ((ℓ - 1) / 2), (Uaux ℓ k).card) := by
    calc _ ≤ (U_main ∪ S_primes.biUnion Ucov).card +
            (S_primes.biUnion fun ℓ => Finset.univ.biUnion fun k : Fin ((ℓ - 1) / 2) => Uaux ℓ k).card :=
          Finset.card_union_le _ _
      _ ≤ (U_main.card + (S_primes.biUnion Ucov).card) +
            (∑ ℓ ∈ S_primes, (Finset.univ.biUnion fun k : Fin ((ℓ - 1) / 2) => Uaux ℓ k).card) :=
          Nat.add_le_add (Finset.card_union_le _ _) Finset.card_biUnion_le
      _ ≤ (U_main.card + ∑ ℓ ∈ S_primes, (Ucov ℓ).card) +
            (∑ ℓ ∈ S_primes, ∑ k : Fin ((ℓ - 1) / 2), (Uaux ℓ k).card) :=
          Nat.add_le_add (Nat.add_le_add_left Finset.card_biUnion_le _)
            (Finset.sum_le_sum fun ℓ _ => Finset.card_biUnion_le)
  have hR : (((U_main ∪ S_primes.biUnion Ucov ∪
      S_primes.biUnion fun ℓ => Finset.univ.biUnion fun k : Fin ((ℓ - 1) / 2) => Uaux ℓ k).card : ℕ) : ℝ) ≤
      (U_main.card : ℝ) + (∑ ℓ ∈ S_primes, ((Ucov ℓ).card : ℝ)) +
      (∑ ℓ ∈ S_primes, ∑ k : Fin ((ℓ - 1) / 2), ((Uaux ℓ k).card : ℝ)) := by exact_mod_cast hn
  have hsum2 : ∑ ℓ ∈ S_primes, ((Ucov ℓ).card : ℝ) ≤ (K : ℝ) * B_each := by
    calc ∑ ℓ ∈ S_primes, ((Ucov ℓ).card : ℝ) ≤ ∑ _ℓ ∈ S_primes, B_each := Finset.sum_le_sum h2
      _ = (K : ℝ) * B_each := by rw [Finset.sum_const, hS_card, nsmul_eq_mul]
  have hsum3 : ∑ ℓ ∈ S_primes, ∑ k : Fin ((ℓ - 1) / 2), ((Uaux ℓ k).card : ℝ) ≤
      (K : ℝ) ^ 3 * B_each := by
    calc ∑ ℓ ∈ S_primes, ∑ k : Fin ((ℓ - 1) / 2), ((Uaux ℓ k).card : ℝ)
        ≤ ∑ ℓ ∈ S_primes, ∑ _k : Fin ((ℓ - 1) / 2), B_each :=
          Finset.sum_le_sum fun ℓ hℓ => Finset.sum_le_sum fun k _ => h3 ℓ hℓ k
      _ = ∑ ℓ ∈ S_primes, (((ℓ - 1) / 2 : ℕ) : ℝ) * B_each := by
          refine Finset.sum_congr rfl fun ℓ _ => ?_
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ _ℓ ∈ S_primes, (K : ℝ) ^ 2 * B_each := by
          refine Finset.sum_le_sum fun ℓ hℓ => ?_
          have hdℓ : ((ℓ - 1) / 2 : ℕ) ≤ K ^ 2 :=
            (Nat.div_le_self _ 2).trans ((Nat.sub_le _ 1).trans (hS_le ℓ hℓ))
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hdℓ) hB_nn
      _ = (K : ℝ) ^ 3 * B_each := by rw [Finset.sum_const, hS_card, nsmul_eq_mul]; ring
  have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
  have hK_le3 : (K : ℝ) ≤ (K : ℝ) ^ 3 := by
    calc (K : ℝ) = (K : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (K : ℝ) ^ 3 := pow_le_pow_right₀ hK_ge1 (by norm_num)
  have h1_le3 : (1 : ℝ) ≤ (K : ℝ) ^ 3 := hK_ge1.trans hK_le3
  have hcoeff : 1 + (K : ℝ) + (K : ℝ) ^ 3 ≤ 3 * (K : ℝ) ^ 3 := by linarith
  calc _ ≤ B_each + (K : ℝ) * B_each + (K : ℝ) ^ 3 * B_each := by linarith
    _ = (1 + (K : ℝ) + (K : ℝ) ^ 3) * B_each := by ring
    _ ≤ 3 * (K : ℝ) ^ 3 * B_each := mul_le_mul_of_nonneg_right hcoeff hB_nn

theorem pyjama_power_of_hyps (hP12 : PrimesMod12Hyp) (hApprox : ApproxHyp) (hSample : SampleHyp) :
    ∃ C b : ℝ, 0 < b ∧ ∀ ε : ℝ, 0 < ε → ε ≤ b →
      ((sInf {n : ℕ | ∃ T : Finset ℝ, T.card = n ∧
        ∀ z : ℂ, ∃ θ ∈ T, ∃ w : ℂ,
          (∃ k : ℤ, |w.re - (k : ℝ)| ≤ ε) ∧
          Complex.exp ((θ : ℂ) * Complex.I) * w = z} : ℕ) : ℝ) ≤ ε ^ (-C) := by
  classical
  obtain ⟨K₀, hK₀_ge, hP12_all⟩ := hP12
  obtain ⟨C_H, C_rot, b₀, hb₀_pos, hb₀_le, hApprox_all⟩ := hApprox
  obtain ⟨C_M, C_U, hCov_all⟩ := lem_cover hSample
  let P_K : ℕ := C_H + 1
  let A_K : ℝ := (K₀ : ℝ) + 6
  let P_Q : ℕ := 2 * P_K + 1
  let A_Q : ℝ := A_K ^ 2 + 4
  let P_M : ℕ := P_K + C_M * P_Q
  let A_M : ℝ := A_K * A_Q ^ C_M
  let P_L : ℕ := max (P_M + 1) (C_M * P_Q + 1)
  let A_L : ℝ := A_M + A_Q ^ C_M + 4
  let P_tot : ℕ := 3 * P_K + max (C_rot * P_L) (C_U * P_Q) + 1
  let A_tot : ℝ := 3 * A_K ^ 3 * (A_L ^ C_rot + A_Q ^ C_U + 1)
  have hAK_ge : 1 ≤ A_K := by dsimp [A_K]; linarith [Nat.cast_nonneg (α := ℝ) K₀]
  have hAQ_ge : 1 ≤ A_Q := by dsimp [A_Q]; nlinarith
  have hAQ_nn : 0 ≤ A_Q := by linarith
  have hAQM_ge : 1 ≤ A_Q ^ C_M := one_le_pow₀ hAQ_ge
  have hAM_ge : 1 ≤ A_M := one_le_mul_of_one_le_of_one_le hAK_ge hAQM_ge
  have hAL_ge : 1 ≤ A_L := by dsimp [A_L]; linarith
  have hAL_nn : 0 ≤ A_L := by linarith
  have hAtot_pos : 0 < A_tot := by
    dsimp [A_tot]
    have h1 : 0 < A_K ^ 3 := by positivity
    have h2 : 0 < A_L ^ C_rot + A_Q ^ C_U + 1 := by positivity
    positivity
  let X_thr : ℝ := max 2 (A_tot * ((P_tot + 1).factorial : ℝ) + 1)
  let b : ℝ := min b₀ (Real.exp (-X_thr))
  refine ⟨2, b, lt_min hb₀_pos (Real.exp_pos _), ?_⟩
  intro ε hε0 hεb
  have hεb₀ : ε ≤ b₀ := hεb.trans (min_le_left _ _)
  have hε4 : ε ≤ 1 / 4 := hεb₀.trans hb₀_le
  set L : ℝ := Real.log (1 / ε) with hL_def
  have hL_ge_X : X_thr ≤ L := by
    have hεexp : ε ≤ Real.exp (-X_thr) := hεb.trans (min_le_right _ _)
    have hinv : Real.exp X_thr ≤ 1 / ε := by
      rw [le_div_iff₀ hε0]
      have h1 : Real.exp X_thr * ε ≤ Real.exp X_thr * Real.exp (-X_thr) :=
        mul_le_mul_of_nonneg_left hεexp (Real.exp_pos _).le
      rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h1
    have hlog := Real.log_le_log (Real.exp_pos _) hinv
    rwa [Real.log_exp] at hlog
  have hL_ge2 : 2 ≤ L := (le_max_left _ _).trans hL_ge_X
  have hL_ge1 : 1 ≤ L := by linarith
  obtain ⟨H, hH2, hlogH_le, hApprox_H⟩ := hApprox_all ε hε0 hεb₀
  let K : ℕ := max K₀ (2 * Nat.log 2 H + 2)
  have hK1 : 1 ≤ K := by dsimp [K]; omega
  obtain ⟨S_primes, hS_card, hS_spec⟩ := hP12_all K (le_max_left _ _)
  have hK_le : (K : ℝ) ≤ A_K * L ^ P_K := by
    have h1 : (K : ℝ) ≤ (K₀ : ℝ) + (2 * (Nat.log 2 H : ℝ) + 2) := by
      dsimp [K]
      rcases max_cases K₀ (2 * Nat.log 2 H + 2) with ⟨h, _⟩ | ⟨h, _⟩
      · rw [h]; linarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 H)]
      · rw [h]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) K₀]
    have h2 : (Nat.log 2 H : ℝ) ≤ 2 * L ^ C_H :=
      (nat_log_two_le_two_mul_log hH2).trans (mul_le_mul_of_nonneg_left hlogH_le (by norm_num))
    have hL_pow1 : (1 : ℝ) ≤ L ^ P_K := one_le_pow₀ hL_ge1
    have hL_powC : L ^ C_H ≤ L ^ P_K := pow_le_pow_right₀ hL_ge1 (by omega)
    dsimp [A_K]
    nlinarith
  have hCov_S : ∀ ℓ : ℕ, ∃ (M : ℕ) (U : Finset ℂ),
      ∀ (hℓ : ℓ ∈ S_primes),
        1 ≤ M ∧
        Real.log (M : ℝ) ≤ ((ℓ : ℝ) + L + Real.log (H : ℝ) + 2) ^ C_M ∧
        (∀ u ∈ U, ‖u‖ = 1) ∧
        (U.card : ℝ) ≤ (1 / ε) * ((ℓ : ℝ) + L + Real.log (H : ℝ) + 2) ^ C_U ∧
        ∀ z : ℂ,
          (∃ (a : Fin ((ℓ - 1) / 2) → GaussianInt) (b : Fin ((ℓ - 1) / 2) → ℕ),
            (∀ k, 1 ≤ b k ∧ b k ≤ H ∧
              ‖xVal ℓ k * z - ((M : ℂ) / (b k : ℂ)) * gaussToC (a k)‖ ≤ (H : ℝ)) ∧
            (∀ p : ℕ, p.Prime → p ∣ b ⟨0, by have := (hS_spec ℓ hℓ).2.1; omega⟩ →
              p % ℓ ≠ 1 ∧ p % ℓ ≠ ℓ - 1)) →
          ∃ u ∈ U, Hits ε u z := by
    intro ℓ
    by_cases hℓ : ℓ ∈ S_primes
    · obtain ⟨M, U, h1, h2, h3, h4, h5⟩ :=
        hCov_all ℓ (hS_spec ℓ hℓ).1 (hS_spec ℓ hℓ).2.1 ε hε0 hε4 H hH2
      exact ⟨M, U, fun _ => ⟨h1, h2, h3, h4, h5⟩⟩
    · exact ⟨1, ∅, fun h => absurd h hℓ⟩
  choose Mfun Ucov hCov_prop using hCov_S
  let M_all : ℕ := ∏ ℓ ∈ S_primes, Mfun ℓ
  have hM_all_pos : 1 ≤ M_all := Finset.one_le_prod fun ℓ hℓ => (hCov_prop ℓ hℓ).1
  obtain ⟨U_main, hU_main_unit, hU_main_card, hU_main_approx⟩ :=
    hApprox_H M_all hM_all_pos (1 : ℂ) (by norm_num)
  have hAux_ex : ∀ (ℓ : ℕ) (k : Fin ((ℓ - 1) / 2)), ∃ U : Finset ℂ,
      (ℓ ∈ S_primes →
        (∀ u ∈ U, ‖u‖ = 1) ∧
        (U.card : ℝ) ≤ (1 / ε) * (L + Real.log (Mfun ℓ : ℝ) + 2) ^ C_rot ∧
        ∀ z : ℂ, (∀ u ∈ U, ¬ Hits ε u z) →
          ∃ (a : GaussianInt) (b : ℕ), 1 ≤ b ∧ b ≤ H ∧
            ‖xVal ℓ k * z - ((Mfun ℓ : ℂ) / (b : ℂ)) * gaussToC a‖ ≤ (H : ℝ)) := by
    intro ℓ k
    by_cases hℓ : ℓ ∈ S_primes
    · obtain ⟨U, h1, h2, h3⟩ := hApprox_H (Mfun ℓ) (hCov_prop ℓ hℓ).1 (xVal ℓ k) (norm_xVal_le_two ℓ k)
      exact ⟨U, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨∅, fun h => absurd h hℓ⟩
  choose Uaux hUaux_prop using hAux_ex
  let U_total : Finset ℂ :=
    U_main ∪ (S_primes.biUnion Ucov) ∪
      (S_primes.biUnion fun ℓ => Finset.univ.biUnion fun k : Fin ((ℓ - 1) / 2) => Uaux ℓ k)
  have hU_total_unit : ∀ u ∈ U_total, ‖u‖ = 1 := by
    intro u hu
    simp only [U_total, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and] at hu
    rcases hu with (hu | ⟨ℓ, hℓ, hu⟩) | ⟨ℓ, hℓ, k, hu⟩
    · exact hU_main_unit u hu
    · exact (hCov_prop ℓ hℓ).2.2.1 u hu
    · exact (hUaux_prop ℓ k hℓ).1 u hu
  have hU_total_cov : ∀ z : ℂ, ∃ u ∈ U_total, Hits ε u z := by
    intro z
    by_contra hmiss
    push Not at hmiss
    have hmiss_main : ∀ u ∈ U_main, ¬ Hits ε u z := fun u hu =>
      hmiss u (Finset.mem_union_left _ (Finset.mem_union_left _ hu))
    obtain ⟨a₀, b₀_den, hb₀_1, hb₀_H, hz₀⟩ := hU_main_approx z hmiss_main
    obtain ⟨ℓ, hℓS, hℓ_good⟩ := exists_good_prime_avoiding_den hb₀_1 hb₀_H
      (fun ℓ hℓ => (hS_spec ℓ hℓ).1) (by rw [hS_card]; exact le_max_right _ _)
    have hℓ11 : ℓ % 12 = 11 := (hS_spec ℓ hℓS).2.1
    have hd_pos : 0 < (ℓ - 1) / 2 := by omega
    obtain ⟨Q_ℓ, hQ_ℓ⟩ := Finset.dvd_prod_of_mem Mfun hℓS
    have hcoords : ∀ k : Fin ((ℓ - 1) / 2), ∃ (ak : GaussianInt) (bk : ℕ),
        1 ≤ bk ∧ bk ≤ H ∧
        ‖xVal ℓ k * z - ((Mfun ℓ : ℂ) / (bk : ℂ)) * gaussToC ak‖ ≤ (H : ℝ) ∧
        (k.val = 0 → bk = b₀_den) := by
      intro k
      by_cases hk0 : k.val = 0
      · refine ⟨((Q_ℓ : ℤ) : GaussianInt) * a₀, b₀_den, hb₀_1, hb₀_H, ?_, fun _ => rfl⟩
        have hx0 : xVal ℓ k = 1 := by unfold xVal; simp [hk0]
        rw [hx0]
        have hEq : ((Mfun ℓ : ℂ) / (b₀_den : ℂ)) * gaussToC (((Q_ℓ : ℤ) : GaussianInt) * a₀) =
            ((M_all : ℂ) / (b₀_den : ℂ)) * gaussToC a₀ := by
          dsimp [M_all]
          rw [map_mul, map_intCast, hQ_ℓ]
          push_cast
          ring
        rw [hEq]; exact hz₀
      · have hmiss_aux : ∀ u ∈ Uaux ℓ k, ¬ Hits ε u z := fun u hu =>
          hmiss u (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨ℓ, hℓS, Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, hu⟩⟩))
        obtain ⟨ak, bk, hbk1, hbkH, hzk⟩ := (hUaux_prop ℓ k hℓS).2.2 z hmiss_aux
        exact ⟨ak, bk, hbk1, hbkH, hzk, fun h => absurd h hk0⟩
    choose a_fn b_fn hb1 hbH hzk hbk0 using hcoords
    have hcov_hit : ∃ u ∈ Ucov ℓ, Hits ε u z := by
      refine (hCov_prop ℓ hℓS).2.2.2.2 z ⟨a_fn, b_fn, fun k => ⟨hb1 k, hbH k, hzk k⟩, ?_⟩
      rw [hbk0 ⟨0, hd_pos⟩ rfl]
      exact hℓ_good
    obtain ⟨u, hu, huhit⟩ := hcov_hit
    exact hmiss u (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨ℓ, hℓS, hu⟩))) huhit
  have hQ_bound : ∀ ℓ ∈ S_primes, (ℓ : ℝ) + L + Real.log (H : ℝ) + 2 ≤ A_Q * L ^ P_Q := by
    intro ℓ hℓ
    have hℓK : (ℓ : ℝ) ≤ (K : ℝ) ^ 2 := by exact_mod_cast (hS_spec ℓ hℓ).2.2
    have hK2 : (K : ℝ) ^ 2 ≤ A_K ^ 2 * L ^ (2 * P_K) := by
      calc (K : ℝ) ^ 2 ≤ (A_K * L ^ P_K) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg K) hK_le 2
        _ = A_K ^ 2 * L ^ (2 * P_K) := by rw [mul_pow, ← pow_mul, mul_comm P_K 2]
    have h1 : L ^ (2 * P_K) ≤ L ^ P_Q := pow_le_pow_right₀ hL_ge1 (by omega)
    have h2 : L ^ C_H ≤ L ^ P_Q := pow_le_pow_right₀ hL_ge1 (by omega)
    have h3 : L ≤ L ^ P_Q := by simpa using pow_le_pow_right₀ hL_ge1 (show 1 ≤ P_Q by omega)
    have h4 : (1 : ℝ) ≤ L ^ P_Q := one_le_pow₀ hL_ge1
    dsimp [A_Q]
    nlinarith [hlogH_le, hℓK, hK2, h1, h2, h3, h4]
  have hlogM_each : ∀ ℓ ∈ S_primes, Real.log (Mfun ℓ : ℝ) ≤ A_Q ^ C_M * L ^ (C_M * P_Q) := by
    intro ℓ hℓ
    have hpos : 0 ≤ (ℓ : ℝ) + L + Real.log (H : ℝ) + 2 := by
      have : 0 ≤ Real.log (H : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ H))
      positivity
    calc Real.log (Mfun ℓ : ℝ)
        ≤ ((ℓ : ℝ) + L + Real.log (H : ℝ) + 2) ^ C_M := (hCov_prop ℓ hℓ).2.1
      _ ≤ (A_Q * L ^ P_Q) ^ C_M := pow_le_pow_left₀ hpos (hQ_bound ℓ hℓ) C_M
      _ = A_Q ^ C_M * L ^ (C_M * P_Q) := by rw [mul_pow, ← pow_mul, mul_comm P_Q C_M]
  have hlogM_all : Real.log (M_all : ℝ) ≤ A_M * L ^ P_M := by
    have hprod_log : Real.log (M_all : ℝ) = ∑ ℓ ∈ S_primes, Real.log (Mfun ℓ : ℝ) := by
      dsimp [M_all]
      rw [Nat.cast_prod, Real.log_prod]
      intro ℓ hℓ
      exact Nat.cast_ne_zero.mpr (by have := (hCov_prop ℓ hℓ).1; omega)
    rw [hprod_log]
    calc ∑ ℓ ∈ S_primes, Real.log (Mfun ℓ : ℝ)
        ≤ ∑ _ℓ ∈ S_primes, A_Q ^ C_M * L ^ (C_M * P_Q) := Finset.sum_le_sum hlogM_each
      _ = (K : ℝ) * (A_Q ^ C_M * L ^ (C_M * P_Q)) := by rw [Finset.sum_const, hS_card, nsmul_eq_mul]
      _ ≤ (A_K * L ^ P_K) * (A_Q ^ C_M * L ^ (C_M * P_Q)) :=
          mul_le_mul_of_nonneg_right hK_le (by positivity)
      _ = A_M * L ^ P_M := by dsimp [A_M, P_M]; rw [pow_add]; ring
  let B_each : ℝ := (1 / ε) * (A_L ^ C_rot + A_Q ^ C_U + 1) * L ^ (max (C_rot * P_L) (C_U * P_Q))
  have hB_each_nn : 0 ≤ B_each := by dsimp [B_each]; positivity
  have hU_main_le_B : (U_main.card : ℝ) ≤ B_each := by
    have harg : L + Real.log (M_all : ℝ) + 2 ≤ A_L * L ^ P_L := by
      have h1 : L ≤ L ^ P_L := by simpa using pow_le_pow_right₀ hL_ge1 (show 1 ≤ P_L by omega)
      have h2 : L ^ P_M ≤ L ^ P_L := pow_le_pow_right₀ hL_ge1 (by omega)
      have h3 : (1 : ℝ) ≤ L ^ P_L := one_le_pow₀ hL_ge1
      have hMstep : A_M * L ^ P_M ≤ A_M * L ^ P_L :=
        mul_le_mul_of_nonneg_left h2 (by linarith)
      dsimp [A_L]
      nlinarith [hlogM_all, h1, h3, hMstep, hAQM_ge]
    have hnn : 0 ≤ L + Real.log (M_all : ℝ) + 2 := by
      linarith [Real.log_nonneg (by exact_mod_cast hM_all_pos : (1 : ℝ) ≤ (M_all : ℝ))]
    have hmc : (U_main.card : ℝ) ≤ (1 / ε) * A_L ^ C_rot * L ^ (C_rot * P_L) := by
      calc (U_main.card : ℝ) ≤ (1 / ε) * (L + Real.log (M_all : ℝ) + 2) ^ C_rot := hU_main_card
        _ ≤ (1 / ε) * (A_L * L ^ P_L) ^ C_rot :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnn harg C_rot) (by positivity)
        _ = (1 / ε) * A_L ^ C_rot * L ^ (C_rot * P_L) := by
            rw [mul_pow, ← pow_mul, mul_comm P_L C_rot]; ring
    exact hmc.trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (by linarith [pow_nonneg hAQ_nn C_U]) (by positivity))
      (pow_le_pow_right₀ hL_ge1 (le_max_left _ _)) (by positivity) (by positivity))
  have hU_cov_le_B : ∀ ℓ ∈ S_primes, ((Ucov ℓ).card : ℝ) ≤ B_each := by
    intro ℓ hℓ
    have hpos : 0 ≤ (ℓ : ℝ) + L + Real.log (H : ℝ) + 2 := by
      have : 0 ≤ Real.log (H : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ H))
      positivity
    have hcc : ((Ucov ℓ).card : ℝ) ≤ (1 / ε) * A_Q ^ C_U * L ^ (C_U * P_Q) := by
      calc ((Ucov ℓ).card : ℝ)
          ≤ (1 / ε) * ((ℓ : ℝ) + L + Real.log (H : ℝ) + 2) ^ C_U := (hCov_prop ℓ hℓ).2.2.2.1
        _ ≤ (1 / ε) * (A_Q * L ^ P_Q) ^ C_U :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpos (hQ_bound ℓ hℓ) C_U) (by positivity)
        _ = (1 / ε) * A_Q ^ C_U * L ^ (C_U * P_Q) := by
            rw [mul_pow, ← pow_mul, mul_comm P_Q C_U]; ring
    exact hcc.trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (by linarith [pow_nonneg hAL_nn C_rot]) (by positivity))
      (pow_le_pow_right₀ hL_ge1 (le_max_right _ _)) (by positivity) (by positivity))
  have hU_aux_le_B : ∀ ℓ ∈ S_primes, ∀ k : Fin ((ℓ - 1) / 2), ((Uaux ℓ k).card : ℝ) ≤ B_each := by
    intro ℓ hℓ k
    have harg : L + Real.log (Mfun ℓ : ℝ) + 2 ≤ A_L * L ^ P_L := by
      have h1 : L ≤ L ^ P_L := by simpa using pow_le_pow_right₀ hL_ge1 (show 1 ≤ P_L by omega)
      have h2 : L ^ (C_M * P_Q) ≤ L ^ P_L := pow_le_pow_right₀ hL_ge1 (by omega)
      have h3 : (1 : ℝ) ≤ L ^ P_L := one_le_pow₀ hL_ge1
      have hstep : A_Q ^ C_M * L ^ (C_M * P_Q) ≤ A_Q ^ C_M * L ^ P_L :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      dsimp [A_L]
      nlinarith [hlogM_each ℓ hℓ, h1, h3, hstep, hAM_ge]
    have hnn : 0 ≤ L + Real.log (Mfun ℓ : ℝ) + 2 := by
      linarith [Real.log_nonneg (by exact_mod_cast (hCov_prop ℓ hℓ).1 : (1 : ℝ) ≤ (Mfun ℓ : ℝ))]
    have hac : ((Uaux ℓ k).card : ℝ) ≤ (1 / ε) * A_L ^ C_rot * L ^ (C_rot * P_L) := by
      calc ((Uaux ℓ k).card : ℝ)
          ≤ (1 / ε) * (L + Real.log (Mfun ℓ : ℝ) + 2) ^ C_rot := (hUaux_prop ℓ k hℓ).2.1
        _ ≤ (1 / ε) * (A_L * L ^ P_L) ^ C_rot :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnn harg C_rot) (by positivity)
        _ = (1 / ε) * A_L ^ C_rot * L ^ (C_rot * P_L) := by
            rw [mul_pow, ← pow_mul, mul_comm P_L C_rot]; ring
    exact hac.trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (by linarith [pow_nonneg hAQ_nn C_U]) (by positivity))
      (pow_le_pow_right₀ hL_ge1 (le_max_left _ _)) (by positivity) (by positivity))
  have hU_total_card : (U_total.card : ℝ) ≤ (1 / ε) * A_tot * L ^ P_tot := by
    have hbase := pyjama_union_card_le hK1 hS_card (fun ℓ hℓ => (hS_spec ℓ hℓ).2.2)
      hB_each_nn hU_main_le_B hU_cov_le_B hU_aux_le_B
    have hK3_le : (K : ℝ) ^ 3 ≤ A_K ^ 3 * L ^ (3 * P_K) := by
      calc (K : ℝ) ^ 3 ≤ (A_K * L ^ P_K) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg K) hK_le 3
        _ = A_K ^ 3 * L ^ (3 * P_K) := by rw [mul_pow, ← pow_mul, mul_comm P_K 3]
    calc (U_total.card : ℝ) ≤ 3 * (K : ℝ) ^ 3 * B_each := hbase
      _ ≤ 3 * (A_K ^ 3 * L ^ (3 * P_K)) * B_each :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK3_le (by norm_num)) hB_each_nn
      _ = (1 / ε) * A_tot * L ^ (3 * P_K + max (C_rot * P_L) (C_U * P_Q)) := by
          dsimp [A_tot, B_each]; rw [pow_add]; ring
      _ ≤ (1 / ε) * A_tot * L ^ P_tot :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL_ge1 (by omega)) (by positivity)
  have hsInf_le :
      ((sInf {n : ℕ | ∃ T : Finset ℝ, T.card = n ∧
        ∀ z : ℂ, ∃ θ ∈ T, ∃ w : ℂ,
          (∃ k : ℤ, |w.re - (k : ℝ)| ≤ ε) ∧
          Complex.exp ((θ : ℂ) * Complex.I) * w = z} : ℕ) : ℝ) ≤ (U_total.card : ℝ) := by
    exact_mod_cast pyjama_sInf_le_of_unit_finset U_total hU_total_unit hU_total_cov
  exact hsInf_le.trans (hU_total_card.trans
    (poly_log_le_inv_eps hε0 hAtot_pos ((le_max_right _ _).trans hL_ge_X)))

theorem pyjama_double_of_power
    (hPow : ∃ C b : ℝ, 0 < b ∧ ∀ ε : ℝ, 0 < ε → ε ≤ b →
      ((sInf {n : ℕ | ∃ T : Finset ℝ, T.card = n ∧
        ∀ z : ℂ, ∃ θ ∈ T, ∃ w : ℂ,
          (∃ k : ℤ, |w.re - (k : ℝ)| ≤ ε) ∧
          Complex.exp ((θ : ℂ) * Complex.I) * w = z} : ℕ) : ℝ) ≤ ε ^ (-C)) :
    ∃ C b : ℝ, 0 < b ∧ ∀ ε : ℝ, 0 < ε → ε ≤ b →
      ((sInf {n : ℕ | ∃ T : Finset ℝ, T.card = n ∧
        ∀ z : ℂ, ∃ θ ∈ T, ∃ w : ℂ,
          (∃ k : ℤ, |w.re - (k : ℝ)| ≤ ε) ∧
          Complex.exp ((θ : ℂ) * Complex.I) * w = z} : ℕ) : ℝ) ≤
        Real.exp (Real.exp (ε ^ (-C))) := by
  obtain ⟨C, b, hb, hbound⟩ := hPow
  refine ⟨C, b, hb, fun ε hε0 hεb => ?_⟩
  have h1 := hbound ε hε0 hεb
  have h2 : ε ^ (-C) ≤ Real.exp (ε ^ (-C)) := by linarith [Real.add_one_le_exp (ε ^ (-C))]
  have h3 : Real.exp (ε ^ (-C)) ≤ Real.exp (Real.exp (ε ^ (-C))) := by
    linarith [Real.add_one_le_exp (Real.exp (ε ^ (-C)))]
  exact h1.trans (h2.trans h3)

end PyjamaUpper
