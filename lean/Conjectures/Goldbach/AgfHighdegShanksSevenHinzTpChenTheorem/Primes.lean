import Mathlib
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.CMPart1
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.Field

/-
Adapted from Conjectures.Goldbach.AgfHighdegShanksSevenMitsuiTpTernaryTheorem.Primes
in https://github.com/CGandGameEngineLearner/goldbach-proofs (Apache-2.0).
-/

/-! Complete prime ideal splitting in `K7 = ℚ(ζ_7)^+`:
- `q = 7`: unique prime `P7` of norm `7` (`f = 1`).
- `q ≡ ±1 (mod 7)`: 3 distinct primes of norm `q` (`f = 1`).
- `q ≡ ±2, ±3 (mod 7)`: unique prime `(q)` of norm `q^3` (`f = 3`). -/

open Polynomial NumberField Ideal Finset
open scoped Classical

noncomputable section

namespace Shanks7

/-- Inertia degree of a rational prime `q` in `K7 = ℚ(ζ_7)^+`. -/
def shanksInertia (q : ℕ) : ℕ :=
  if q = 7 ∨ (q : ZMod 7) = 1 ∨ (q : ZMod 7) = 6 then 1 else 3

lemma shanksInertia_pos (q : ℕ) : 0 < shanksInertia q := by
  unfold shanksInertia; split_ifs <;> decide

/-- Reduction of `shanksPolyZ` modulo `q`. -/
def shanksPolyMod (q : ℕ) : Polynomial (ZMod q) :=
  shanksPolyZ.map (Int.castRingHom (ZMod q))

lemma shanksPolyMod_monic (q : ℕ) : (shanksPolyMod q).Monic :=
  shanksPolyZ_monic.map _

lemma shanksPolyMod_natDegree {q : ℕ} (hq : Nat.Prime q) :
    (shanksPolyMod q).natDegree = 3 := by
  have : Fact q.Prime := ⟨hq⟩
  rw [shanksPolyMod, shanksPolyZ_monic.natDegree_map, shanksPolyZ_natDegree]

private lemma exists_lift_poly (q : ℕ) (p : Polynomial (ZMod q)) :
    ∃ f : Polynomial ℤ, f.map (Int.castRingHom (ZMod q)) = p :=
  Polynomial.map_surjective (Int.castRingHom (ZMod q)) ZMod.intCast_surjective p

/-- Canonical ring hom `𝓞 K7 →+* (ZMod q)[X] ⧸ (shanksPolyMod q)` with kernel `(q)`. -/
def modQHom (q : ℕ) : 𝓞 K7 →+* (Polynomial (ZMod q) ⧸ Ideal.span {shanksPolyMod q}) :=
  (Ideal.Quotient.lift shanksIdealZ
    ((Ideal.Quotient.mk (Ideal.span {shanksPolyMod q})).comp
      (Polynomial.mapRingHom (Int.castRingHom (ZMod q)))) (by
      intro p hp
      rw [shanksIdealZ, Ideal.mem_span_singleton] at hp
      obtain ⟨r, rfl⟩ := hp
      simp only [RingHom.coe_comp, Function.comp_apply, Polynomial.coe_mapRingHom, map_mul]
      have h0 : Ideal.Quotient.mk (Ideal.span {shanksPolyMod q})
          (shanksPolyZ.map (Int.castRingHom (ZMod q))) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
      rw [h0, zero_mul])).comp ringEquivO7.symm.toRingHom

lemma modQHom_surjective (q : ℕ) : Function.Surjective (modQHom q) := by
  intro y
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨liftPoly, hmap⟩ := exists_lift_poly q p
  refine ⟨ringEquivO7 (Ideal.Quotient.mk shanksIdealZ liftPoly), ?_⟩
  simp [modQHom, hmap]

lemma modQHom_evalO7 (q : ℕ) (p : Polynomial ℤ) :
    modQHom q (evalO7 p) =
      Ideal.Quotient.mk (Ideal.span {shanksPolyMod q}) (p.map (Int.castRingHom (ZMod q))) := by
  have heq : ringEquivO7 (Ideal.Quotient.mk shanksIdealZ p) = evalO7 p := rfl
  rw [← heq]
  simp [modQHom]

lemma modQHom_ker (q : ℕ) : RingHom.ker (modQHom q) = Ideal.span {(q : 𝓞 K7)} := by
  ext x
  obtain ⟨p, rfl⟩ := evalO7_surjective x
  rw [RingHom.mem_ker, modQHom_evalO7, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton,
    Ideal.mem_span_singleton]
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨gZ, hgZ⟩ := exists_lift_poly q g
    let d : Polynomial ℤ := p - shanksPolyZ * gZ
    have hd_map : d.map (Int.castRingHom (ZMod q)) = 0 := by
      dsimp only [d]
      rw [Polynomial.map_sub, Polynomial.map_mul, hgZ]
      exact sub_eq_zero.mpr hg
    have hd_dvd : ∀ n, (q : ℤ) ∣ d.coeff n := by
      intro n
      have hc := congrArg (fun r => r.coeff n) hd_map
      rw [Polynomial.coeff_map, Polynomial.coeff_zero] at hc
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd (d.coeff n) q).mp hc
    let hZ : Polynomial ℤ :=
      ∑ k ∈ d.support, Polynomial.monomial k (d.coeff k / (q : ℤ))
    have hq_eq : Polynomial.C (q : ℤ) * hZ = d := by
      ext n
      rw [Polynomial.coeff_C_mul]
      have hcn : hZ.coeff n = d.coeff n / (q : ℤ) := by
        change (Polynomial.lcoeff ℤ n) hZ = d.coeff n / (q : ℤ)
        rw [map_sum]
        by_cases hn : n ∈ d.support
        · rw [Finset.sum_eq_single n]
          · simp [Polynomial.lcoeff]
          · intro b _ hb; simp [Polynomial.lcoeff, hb]
          · intro h; exact (h hn).elim
        · rw [Polynomial.notMem_support_iff.mp hn, Int.zero_ediv]
          refine Finset.sum_eq_zero fun b hb => ?_
          have hbn : b ≠ n := fun h => hn (h ▸ hb)
          simp [Polynomial.lcoeff, hbn]
      rw [hcn, Int.mul_ediv_cancel' (hd_dvd n)]
    refine ⟨evalO7 hZ, ?_⟩
    have he : evalO7 p = evalO7 d := by
      simp [d, map_sub, map_mul, evalO7_shanksPolyZ]
    rw [he, ← hq_eq, map_mul, evalO7_C, Int.cast_natCast]
  · rintro ⟨y, hy⟩
    obtain ⟨hZ, rfl⟩ := evalO7_surjective y
    have hker : p - Polynomial.C (q : ℤ) * hZ ∈ shanksIdealZ := by
      rw [← evalO7_ker, RingHom.mem_ker, map_sub, map_mul, evalO7_C, Int.cast_natCast, hy, sub_self]
    rw [shanksIdealZ, Ideal.mem_span_singleton] at hker
    obtain ⟨gZ, hgZ⟩ := hker
    refine ⟨gZ.map (Int.castRingHom (ZMod q)), ?_⟩
    have hp : p = shanksPolyZ * gZ + Polynomial.C (q : ℤ) * hZ := eq_add_of_sub_eq hgZ
    rw [hp, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C]
    simp [shanksPolyMod]

/-- Ring isomorphism `𝓞 K7 ⧸ (q) ≃+* (ZMod q)[X] ⧸ (shanksPolyMod q)`. -/
def modQEquiv (q : ℕ) :
    (𝓞 K7 ⧸ Ideal.span {(q : 𝓞 K7)}) ≃+* (Polynomial (ZMod q) ⧸ Ideal.span {shanksPolyMod q}) :=
  (Ideal.quotientEquivAlgOfEq ℤ (modQHom_ker q).symm).toRingEquiv.trans
    (RingHom.quotientKerEquivOfSurjective (modQHom_surjective q))

/-- Map an evaluation `α : ZMod q` with `(shanksPolyMod q).eval α = 0` to `𝓞 K7 →+* ZMod q`. -/
def evalModQHom (q : ℕ) (α : ZMod q) (hα : (shanksPolyMod q).eval α = 0) : 𝓞 K7 →+* ZMod q :=
  (Ideal.Quotient.lift (Ideal.span {shanksPolyMod q}) (Polynomial.evalRingHom α) (by
    intro p hp
    rw [Ideal.mem_span_singleton] at hp
    obtain ⟨g, rfl⟩ := hp
    simp [hα])).comp (modQHom q)

lemma evalModQHom_natCast_val (q : ℕ) (α : ZMod q) (hα : (shanksPolyMod q).eval α = 0) (m : ℕ) :
    evalModQHom q α hα (m : 𝓞 K7) = (m : ZMod q) := by
  have h : (m : 𝓞 K7) = evalO7 (Polynomial.C (m : ℤ)) := by
    rw [evalO7_C, Int.cast_natCast]
  rw [h, evalModQHom, RingHom.coe_comp, Function.comp_apply, modQHom_evalO7, Polynomial.map_C]
  change Polynomial.eval α (Polynomial.C ((Int.castRingHom (ZMod q)) (m : ℤ))) = (m : ZMod q)
  simp

lemma evalModQHom_surjective (q : ℕ) [NeZero q] (α : ZMod q) (hα : (shanksPolyMod q).eval α = 0) :
    Function.Surjective (evalModQHom q α hα) := by
  intro a
  refine ⟨(a.val : 𝓞 K7), ?_⟩
  rw [evalModQHom_natCast_val, ZMod.natCast_zmod_val]

lemma evalModQHom_θ7O (q : ℕ) (α : ZMod q) (hα : (shanksPolyMod q).eval α = 0) :
    evalModQHom q α hα θ7O = α := by
  have h : θ7O = evalO7 Polynomial.X := by rw [evalO7_X]
  rw [h, evalModQHom, RingHom.coe_comp, Function.comp_apply, modQHom_evalO7]
  simp

lemma evalModQHom_natCast (q : ℕ) (α : ZMod q) (hα : (shanksPolyMod q).eval α = 0) :
    evalModQHom q α hα (q : 𝓞 K7) = 0 := by
  rw [evalModQHom_natCast_val, ZMod.natCast_self]

private lemma ker_evalModQHom_props {q : ℕ} (hq : Nat.Prime q) (α : ZMod q)
    (hα : (shanksPolyMod q).eval α = 0) :
    let P := RingHom.ker (evalModQHom q α hα)
    P ∈ CMGold.idealOver K7 q ∧ Ideal.absNorm P = q := by
  have : Fact q.Prime := ⟨hq⟩
  set f := evalModQHom q α hα
  set P := RingHom.ker f
  have heq : (𝓞 K7 ⧸ P) ≃+* ZMod q :=
    RingHom.quotientKerEquivOfSurjective (evalModQHom_surjective q α hα)
  have hmax : P.IsMaximal := Ideal.Quotient.maximal_ideal_iff_isField_quotient P |>.mpr
    (heq.toMulEquiv.isField_congr.mpr (Field.toIsField (ZMod q)))
  have hprime : Prime P := by
    refine Ideal.prime_of_isPrime ?_ hmax.isPrime
    intro h0
    have hqP : (q : 𝓞 K7) ∈ P := by
      rw [RingHom.mem_ker]; exact evalModQHom_natCast q α hα
    rw [h0, Ideal.mem_bot] at hqP
    exact (Nat.cast_ne_zero.mpr hq.ne_zero) hqP
  have hmem : P ∈ CMGold.idealOver K7 q :=
    CMGold.mem_idealOver_of_mem hq hprime (by rw [RingHom.mem_ker]; exact evalModQHom_natCast q α hα)
  have hnorm : Ideal.absNorm P = q := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
    change Nat.card (𝓞 K7 ⧸ P) = q
    rw [Nat.card_congr heq.toEquiv, Nat.card_zmod]
  exact ⟨hmem, hnorm⟩

/-- Case `q = 7`: `shanksPolyMod 7 = (X - 2)^3`. -/
lemma shanksPolyMod_seven : shanksPolyMod 7 = (Polynomial.X - Polynomial.C 2) ^ 3 := by
  rw [shanksPolyMod, shanksPolyZ]
  simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C, Polynomial.map_one]
  have h2 : (Int.castRingHom (ZMod 7)) 2 = 2 := rfl
  rw [h2, show Polynomial.C (2 : ZMod 7) = 2 from map_ofNat _ 2]
  have h7 : (7 : Polynomial (ZMod 7)) = 0 := by
    rw [← map_ofNat Polynomial.C 7, show (7 : ZMod 7) = 0 by decide, map_zero]
  linear_combination (Polynomial.X ^ 2 - 2 * Polynomial.X + 1) * h7

private lemma natCast_mem_of_mem_idealOver {q : ℕ} (hq : Nat.Prime q) {Q : Ideal (𝓞 K7)}
    (hQ : Q ∈ CMGold.idealOver K7 q) : (q : 𝓞 K7) ∈ Q := by
  have hm := (CMGold.mem_idealOver hq).mp hQ
  have hle : Ideal.span {(q : ℤ)} ≤ Ideal.under ℤ Q := by rw [hm.2.over]
  have hqmem : (q : ℤ) ∈ Ideal.under ℤ Q := hle (Ideal.subset_span rfl)
  simpa [Ideal.mem_under] using hqmem

lemma idealOver_seven :
    ∃ P : Ideal (𝓞 K7), CMGold.idealOver K7 7 = {P} ∧ Ideal.absNorm P = 7 := by
  have hq : Nat.Prime 7 := by decide
  have h2 : (shanksPolyMod 7).eval (2 : ZMod 7) = 0 := by
    rw [shanksPolyMod_seven]; simp
  set P := RingHom.ker (evalModQHom 7 2 h2)
  obtain ⟨hPmem, hPnorm⟩ := ker_evalModQHom_props hq 2 h2
  refine ⟨P, ?_, hPnorm⟩
  ext Q
  rw [Finset.mem_singleton]
  constructor
  · intro hQ
    have hQp := CMGold.prime_of_mem_idealOver hq hQ
    have hQisP : Q.IsPrime := Ideal.isPrime_of_prime hQp
    have h7Q : ((7 : ℕ) : 𝓞 K7) ∈ Q := natCast_mem_of_mem_idealOver hq hQ
    have hcube : (θ7O - 2) ^ 3 ∈ Ideal.span {((7 : ℕ) : 𝓞 K7)} := by
      rw [← modQHom_ker 7, RingHom.mem_ker]
      have he : (θ7O - 2) ^ 3 = evalO7 ((Polynomial.X - Polynomial.C 2) ^ 3) := by
        rw [map_pow, map_sub, evalO7_X, evalO7_C]; norm_num
      rw [he, modQHom_evalO7]
      have hmap : ((Polynomial.X - Polynomial.C (2 : ℤ)) ^ 3).map (Int.castRingHom (ZMod 7)) =
          shanksPolyMod 7 := by
        rw [shanksPolyMod_seven]
        simp only [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
        rfl
      rw [hmap]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    have hcubeQ : (θ7O - 2) ^ 3 ∈ Q :=
      (Ideal.span_singleton_le_iff_mem Q).mpr h7Q hcube
    have hmem2 : θ7O - 2 ∈ Q := hQisP.mem_of_pow_mem 3 hcubeQ
    have hPleQ : P ≤ Q := by
      intro x hx
      obtain ⟨p, rfl⟩ := evalO7_surjective x
      have hp0 : (p.map (Int.castRingHom (ZMod 7))).eval (2 : ZMod 7) = 0 := by
        rw [RingHom.mem_ker] at hx
        simpa [evalModQHom, modQHom_evalO7] using hx
      obtain ⟨g, hg⟩ := Polynomial.dvd_iff_isRoot.mpr hp0
      obtain ⟨gZ, hgZ⟩ := exists_lift_poly 7 g
      let r : Polynomial ℤ := p - (Polynomial.X - Polynomial.C 2) * gZ
      have hr_map : r.map (Int.castRingHom (ZMod 7)) = 0 := by
        dsimp only [r]
        rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X,
          Polynomial.map_C, hgZ]
        exact sub_eq_zero.mpr hg
      have hr_mem : evalO7 r ∈ Ideal.span {((7 : ℕ) : 𝓞 K7)} := by
        rw [← modQHom_ker 7, RingHom.mem_ker, modQHom_evalO7, hr_map, map_zero]
      have hrQ : evalO7 r ∈ Q := (Ideal.span_singleton_le_iff_mem Q).mpr h7Q hr_mem
      have hsub : evalO7 p = evalO7 r + (θ7O - 2) * evalO7 gZ := by
        dsimp only [r]
        rw [map_sub, map_mul, map_sub, evalO7_X, evalO7_C]
        norm_num
      rw [hsub]
      exact Q.add_mem hrQ (Q.mul_mem_right _ hmem2)
    have hPmax : P.IsMaximal :=
      (Ideal.isPrime_of_prime (CMGold.prime_of_mem_idealOver hq hPmem)).isMaximal
        (CMGold.prime_of_mem_idealOver hq hPmem).ne_zero
    exact (hPmax.eq_of_le hQisP.ne_top hPleQ).symm
  · rintro rfl; exact hPmem

/-- Algebraic analysis of `shanksPolyMod q` for any prime `q ≠ 7` via a primitive 7th root of unity
in `AlgebraicClosure (ZMod q)`. -/
private lemma shanksPolyMod_splitting {q : ℕ} (hq : Nat.Prime q) (hq7 : q ≠ 7) :
    ((q : ZMod 7) = 1 ∨ (q : ZMod 7) = 6 →
      ∃ α₁ α₂ α₃ : ZMod q, α₁ ≠ α₂ ∧ α₁ ≠ α₃ ∧ α₂ ≠ α₃ ∧
        shanksPolyMod q = (Polynomial.X - Polynomial.C α₁) * (Polynomial.X - Polynomial.C α₂) *
          (Polynomial.X - Polynomial.C α₃)) ∧
    ((q : ZMod 7) ≠ 1 ∧ (q : ZMod 7) ≠ 6 → Irreducible (shanksPolyMod q)) := by
  have : Fact q.Prime := ⟨hq⟩
  let L := AlgebraicClosure (ZMod q)
  have h7ne : ((7 : ℕ) : L) ≠ 0 := by
    intro h0
    have hq7' : ((7 : ℕ) : ZMod q) = 0 := by
      apply (algebraMap (ZMod q) L).injective
      rw [map_natCast, map_zero]
      exact h0
    have hd : q ∣ 7 := (ZMod.natCast_eq_zero_iff 7 q).mp hq7'
    exact hq7 ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 7)).mp hd)
  have hsep : (Polynomial.X ^ 7 - 1 : Polynomial L).Separable :=
    Polynomial.separable_X_pow_sub_C 1 h7ne one_ne_zero
  have hcard : (Polynomial.X ^ 7 - 1 : Polynomial L).roots.card = 7 := by
    calc (Polynomial.X ^ 7 - 1 : Polynomial L).roots.card
        = (Polynomial.X ^ 7 - 1 : Polynomial L).natDegree :=
          (IsAlgClosed.splits (Polynomial.X ^ 7 - 1 : Polynomial L)).natDegree_eq_card_roots.symm
      _ = 7 := by compute_degree!
  have hnd : (Polynomial.X ^ 7 - 1 : Polynomial L).roots.Nodup :=
    Polynomial.nodup_roots hsep
  have hne_one : ∃ ζ : L, ζ ∈ (Polynomial.X ^ 7 - 1 : Polynomial L).roots ∧ ζ ≠ 1 := by
    by_contra! hall
    have hsub : (Polynomial.X ^ 7 - 1 : Polynomial L).roots.toFinset ⊆ ({1} : Finset L) := by
      intro x hx
      rw [Finset.mem_singleton]
      exact hall x (Multiset.mem_toFinset.mp hx)
    have hle := Finset.card_le_card hsub
    rw [Multiset.toFinset_card_of_nodup hnd, hcard, Finset.card_singleton] at hle
    omega
  obtain ⟨ζ, hζmem, hζ1⟩ := hne_one
  have hX7ne0 : (Polynomial.X ^ 7 - 1 : Polynomial L) ≠ 0 := by
    intro h0
    have := congrArg (fun p : Polynomial L => p.coeff 7) h0
    simp [Polynomial.coeff_one] at this
  have hζ7 : ζ ^ 7 = 1 := by
    have hroot : (Polynomial.X ^ 7 - 1 : Polynomial L).eval ζ = 0 :=
      (Polynomial.mem_roots hX7ne0).mp hζmem
    simpa [sub_eq_zero] using hroot
  have hζ0 : ζ ≠ 0 := by
    intro h0; rw [h0, zero_pow (by decide : 7 ≠ 0)] at hζ7; exact zero_ne_one hζ7
  have hcyclo : ζ ^ 6 + ζ ^ 5 + ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1 = 0 := by
    have hfac : (ζ - 1) * (ζ ^ 6 + ζ ^ 5 + ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1) = ζ ^ 7 - 1 := by ring
    rw [hζ7, sub_self] at hfac
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hζ1)
  have hpow_ne : ∀ k : ℕ, 0 < k → k < 7 → ζ ^ k ≠ 1 := by
    intro k hk1 hk7 hk
    have hord : orderOf ζ ∣ 7 := orderOf_dvd_of_pow_eq_one hζ7
    have hord1 : orderOf ζ ≠ 1 := fun h1 => hζ1 (orderOf_eq_one_iff.mp h1)
    have hord7 : orderOf ζ = 7 := ((Nat.dvd_prime (by decide : Nat.Prime 7)).mp hord).resolve_left hord1
    have hd : 7 ∣ k := hord7 ▸ orderOf_dvd_of_pow_eq_one hk
    exact absurd (Nat.le_of_dvd hk1 hd) (by omega)
  have hζ_mod : ∀ n : ℕ, ζ ^ n = ζ ^ (n % 7) := by
    intro n
    conv_lhs => rw [← Nat.div_add_mod n 7, pow_add, pow_mul, hζ7, one_pow, one_mul]
  let t1 : L := ζ + ζ ^ 6
  let t2 : L := ζ ^ 2 + ζ ^ 5
  let t3 : L := ζ ^ 3 + ζ ^ 4
  have hne12 : t1 ≠ t2 := by
    intro h
    have hf : -(ζ - 1) * (ζ ^ 3 - 1) = ζ ^ 2 * (t1 - t2) - (ζ - 1) * (ζ ^ 7 - 1) := by
      dsimp only [t1, t2]; ring
    rw [h, sub_self, mul_zero, hζ7, sub_self, mul_zero, sub_zero] at hf
    rcases mul_eq_zero.mp hf with h1 | h3
    · exact hζ1 (sub_eq_zero.mp (neg_eq_zero.mp h1))
    · exact hpow_ne 3 (by decide) (by decide) (sub_eq_zero.mp h3)
  have hne13 : t1 ≠ t3 := by
    intro h
    have hf : -(ζ ^ 2 - 1) * (ζ ^ 4 - 1) = ζ ^ 3 * (t1 - t3) - (ζ ^ 2 - 1) * (ζ ^ 7 - 1) := by
      dsimp only [t1, t3]; ring
    rw [h, sub_self, mul_zero, hζ7, sub_self, mul_zero, sub_zero] at hf
    rcases mul_eq_zero.mp hf with h2 | h4
    · exact hpow_ne 2 (by decide) (by decide) (sub_eq_zero.mp (neg_eq_zero.mp h2))
    · exact hpow_ne 4 (by decide) (by decide) (sub_eq_zero.mp h4)
  have hne23 : t2 ≠ t3 := by
    intro h
    have hf : -(ζ - 1) * (ζ ^ 5 - 1) = ζ ^ 3 * (t2 - t3) - (ζ - 1) * (ζ ^ 7 - 1) := by
      dsimp only [t2, t3]; ring
    rw [h, sub_self, mul_zero, hζ7, sub_self, mul_zero, sub_zero] at hf
    rcases mul_eq_zero.mp hf with h1 | h5
    · exact hζ1 (sub_eq_zero.mp (neg_eq_zero.mp h1))
    · exact hpow_ne 5 (by decide) (by decide) (sub_eq_zero.mp h5)
  have hmapL : (shanksPolyMod q).map (algebraMap (ZMod q) L) =
      (Polynomial.X - Polynomial.C t1) * (Polynomial.X - Polynomial.C t2) *
        (Polynomial.X - Polynomial.C t3) := by
    have hsum : t1 + t2 + t3 = -1 := by
      dsimp only [t1, t2, t3]; linear_combination hcyclo
    have hs2 : t1 * t2 + t2 * t3 + t3 * t1 = -2 := by
      dsimp only [t1, t2, t3]
      linear_combination (ζ ^ 4 + ζ ^ 3 + 2 * ζ ^ 2 + 2 * ζ) * hζ7 + 2 * hcyclo
    have hprod : t1 * t2 * t3 = 1 := by
      dsimp only [t1, t2, t3]
      linear_combination (ζ ^ 8 + ζ ^ 7 + ζ ^ 5 + ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 2) * hζ7 + hcyclo
    have hL : (shanksPolyMod q).map (algebraMap (ZMod q) L) =
        Polynomial.X ^ 3 + Polynomial.X ^ 2 - Polynomial.C (2 : L) * Polynomial.X - 1 := by
      rw [shanksPolyMod, shanksPolyZ, Polynomial.map_map]
      simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_C, Polynomial.map_one]
      simp
    rw [hL]
    have hexp : (Polynomial.X - Polynomial.C t1) * (Polynomial.X - Polynomial.C t2) *
        (Polynomial.X - Polynomial.C t3) =
        Polynomial.X ^ 3 - Polynomial.C (t1 + t2 + t3) * Polynomial.X ^ 2 +
        Polynomial.C (t1 * t2 + t2 * t3 + t3 * t1) * Polynomial.X -
        Polynomial.C (t1 * t2 * t3) := by
      simp only [map_add, map_mul]; ring
    rw [hexp, hsum, hs2, hprod]
    simp only [map_neg, map_one, map_ofNat]
    ring
  have : CharP L q := charP_of_injective_algebraMap (algebraMap (ZMod q) L).injective q
  have hFrob_add : ∀ x y : L, (x + y) ^ q = x ^ q + y ^ q := fun x y => add_pow_char x y q
  have hfixed_mem : ∀ x : L, x ^ q = x → ∃ a : ZMod q, algebraMap (ZMod q) L a = x := by
    intro x hx
    let P : Polynomial L := Polynomial.X ^ q - Polynomial.X
    have hP0 : P ≠ 0 := by
      intro h0
      have := congrArg (fun p : Polynomial L => p.coeff q) h0
      have hq1 : q ≠ 1 := hq.ne_one
      simp [P, Polynomial.coeff_X, hq1.symm] at this
    have hx_root : x ∈ P.roots := by
      rw [Polynomial.mem_roots hP0, Polynomial.IsRoot, Polynomial.eval_sub,
        Polynomial.eval_pow, Polynomial.eval_X, hx, sub_self]
    let S : Finset L := Finset.univ.image (algebraMap (ZMod q) L)
    have hScard : S.card = q := by
      rw [Finset.card_image_of_injective _ (algebraMap (ZMod q) L).injective,
        Finset.card_univ, ZMod.card]
    have hSsub : S ⊆ P.roots.toFinset := by
      intro y hy
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hy
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot,
        Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, ← map_pow,
        ZMod.pow_card, sub_self]
    have hRcard : P.roots.toFinset.card ≤ q := by
      calc P.roots.toFinset.card ≤ P.roots.card := Multiset.toFinset_card_le _
        _ ≤ P.natDegree := Polynomial.card_roots' P
        _ ≤ q := by
          dsimp only [P]
          refine (Polynomial.natDegree_sub_le _ _).trans ?_
          simp [hq.one_lt.le]
    have hSeq : S = P.roots.toFinset :=
      Finset.eq_of_subset_of_card_le hSsub (by omega)
    have hxS : x ∈ S := by rw [hSeq]; exact Multiset.mem_toFinset.mpr hx_root
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hxS
    exact ⟨a, ha⟩
  have hqm : q % 7 = 1 ∨ q % 7 = 2 ∨ q % 7 = 3 ∨ q % 7 = 4 ∨ q % 7 = 5 ∨ q % 7 = 6 := by
    have h0 : q % 7 ≠ 0 := by
      intro hz
      have hd : 7 ∣ q := Nat.dvd_of_mod_eq_zero hz
      exact hq7 ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 7) hq).mp hd).symm
    omega
  constructor
  · intro hsplit
    have hq16 : q % 7 = 1 ∨ q % 7 = 6 := by
      rcases hsplit with h1 | h6
      · left
        have hv := congrArg ZMod.val h1
        rw [ZMod.val_natCast, show (1 : ZMod 7).val = 1 by decide] at hv
        exact hv
      · right
        have hv := congrArg ZMod.val h6
        rw [ZMod.val_natCast, show (6 : ZMod 7).val = 6 by decide] at hv
        exact hv
    have hfix : t1 ^ q = t1 ∧ t2 ^ q = t2 ∧ t3 ^ q = t3 := by
      dsimp only [t1, t2, t3]
      simp only [hFrob_add, ← pow_mul]
      rw [hζ_mod q, hζ_mod (6 * q), hζ_mod (2 * q), hζ_mod (5 * q),
        hζ_mod (3 * q), hζ_mod (4 * q)]
      rcases hq16 with h1 | h6
      · have m6 : 6 * q % 7 = 6 := by omega
        have m2 : 2 * q % 7 = 2 := by omega
        have m5 : 5 * q % 7 = 5 := by omega
        have m3 : 3 * q % 7 = 3 := by omega
        have m4 : 4 * q % 7 = 4 := by omega
        rw [h1, m6, m2, m5, m3, m4]; simp
      · have m6 : 6 * q % 7 = 1 := by omega
        have m2 : 2 * q % 7 = 5 := by omega
        have m5 : 5 * q % 7 = 2 := by omega
        have m3 : 3 * q % 7 = 4 := by omega
        have m4 : 4 * q % 7 = 3 := by omega
        rw [h6, m6, m2, m5, m3, m4]; simp [add_comm]
    obtain ⟨α₁, hα₁⟩ := hfixed_mem t1 hfix.1
    obtain ⟨α₂, hα₂⟩ := hfixed_mem t2 hfix.2.1
    obtain ⟨α₃, hα₃⟩ := hfixed_mem t3 hfix.2.2
    refine ⟨α₁, α₂, α₃, fun h => hne12 (by rw [← hα₁, ← hα₂, h]),
      fun h => hne13 (by rw [← hα₁, ← hα₃, h]),
      fun h => hne23 (by rw [← hα₂, ← hα₃, h]), ?_⟩
    apply Polynomial.map_injective (algebraMap (ZMod q) L) (algebraMap (ZMod q) L).injective
    rw [hmapL]
    simp [hα₁, hα₂, hα₃]
  · intro hinert
    have hq2345 : q % 7 = 2 ∨ q % 7 = 3 ∨ q % 7 = 4 ∨ q % 7 = 5 := by
      rcases hqm with h | h | h | h | h | h
      · exfalso; apply hinert.1
        rw [← Nat.div_add_mod q 7, h]
        push_cast
        rw [show (7 : ZMod 7) = 0 by decide]; simp
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
      · exfalso; apply hinert.2
        rw [← Nat.div_add_mod q 7, h]
        push_cast
        rw [show (7 : ZMod 7) = 0 by decide]; simp
    have hnofix : t1 ^ q ≠ t1 ∧ t2 ^ q ≠ t2 ∧ t3 ^ q ≠ t3 := by
      dsimp only [t1, t2, t3]
      simp only [hFrob_add, ← pow_mul]
      rw [hζ_mod q, hζ_mod (6 * q), hζ_mod (2 * q), hζ_mod (5 * q),
        hζ_mod (3 * q), hζ_mod (4 * q)]
      rcases hq2345 with h | h | h | h
      · have m6 : 6 * q % 7 = 5 := by omega
        have m2 : 2 * q % 7 = 4 := by omega
        have m5 : 5 * q % 7 = 3 := by omega
        have m3 : 3 * q % 7 = 6 := by omega
        have m4 : 4 * q % 7 = 1 := by omega
        rw [h, m6, m2, m5, m3, m4, pow_one]
        exact ⟨hne12.symm, by rw [add_comm]; exact hne23.symm, by rw [add_comm]; exact hne13⟩
      · have m6 : 6 * q % 7 = 4 := by omega
        have m2 : 2 * q % 7 = 6 := by omega
        have m5 : 5 * q % 7 = 1 := by omega
        have m3 : 3 * q % 7 = 2 := by omega
        have m4 : 4 * q % 7 = 5 := by omega
        rw [h, m6, m2, m5, m3, m4, pow_one]
        exact ⟨hne13.symm, by rw [add_comm]; exact hne12, hne23⟩
      · have m6 : 6 * q % 7 = 3 := by omega
        have m2 : 2 * q % 7 = 1 := by omega
        have m5 : 5 * q % 7 = 6 := by omega
        have m3 : 3 * q % 7 = 5 := by omega
        have m4 : 4 * q % 7 = 2 := by omega
        rw [h, m6, m2, m5, m3, m4, pow_one]
        exact ⟨by rw [add_comm]; exact hne13.symm, hne12, by rw [add_comm]; exact hne23⟩
      · have m6 : 6 * q % 7 = 2 := by omega
        have m2 : 2 * q % 7 = 3 := by omega
        have m5 : 5 * q % 7 = 4 := by omega
        have m3 : 3 * q % 7 = 1 := by omega
        have m4 : 4 * q % 7 = 6 := by omega
        rw [h, m6, m2, m5, m3, m4, pow_one]
        exact ⟨by rw [add_comm]; exact hne12.symm, hne23.symm, hne13⟩
    have hno_root : ∀ a : ZMod q, (shanksPolyMod q).eval a ≠ 0 := by
      intro a ha
      have hL0 : ((shanksPolyMod q).map (algebraMap (ZMod q) L)).eval (algebraMap (ZMod q) L a) = 0 := by
        rw [Polynomial.eval_map, Polynomial.eval₂_at_apply, ha, map_zero]
      rw [hmapL] at hL0
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hL0
      have hfix_a : (algebraMap (ZMod q) L a) ^ q = algebraMap (ZMod q) L a := by
        rw [← map_pow, ZMod.pow_card]
      rcases mul_eq_zero.mp hL0 with h12 | h3
      · rcases mul_eq_zero.mp h12 with h1 | h2
        · exact hnofix.1 (by rw [← sub_eq_zero.mp h1]; exact hfix_a)
        · exact hnofix.2.1 (by rw [← sub_eq_zero.mp h2]; exact hfix_a)
      · exact hnofix.2.2 (by rw [← sub_eq_zero.mp h3]; exact hfix_a)
    refine (Polynomial.irreducible_iff_roots_eq_zero_of_degree_le_three
      (by rw [shanksPolyMod_natDegree hq]; omega)
      (by rw [shanksPolyMod_natDegree hq])).mpr ?_
    rw [Multiset.eq_zero_iff_forall_notMem]
    intro a ha
    exact hno_root a ((Polynomial.mem_roots (shanksPolyMod_monic q).ne_zero).mp ha)

private lemma eq_ker_of_root_mem {q : ℕ} (hq : Nat.Prime q) {Q : Ideal (𝓞 K7)}
    (hQ : Q ∈ CMGold.idealOver K7 q) (α : ZMod q) (hα : (shanksPolyMod q).eval α = 0)
    (hmem : θ7O - (α.val : 𝓞 K7) ∈ Q) :
    Q = RingHom.ker (evalModQHom q α hα) := by
  have hQisP : Q.IsPrime := Ideal.isPrime_of_prime (CMGold.prime_of_mem_idealOver hq hQ)
  have hqQ : (q : 𝓞 K7) ∈ Q := natCast_mem_of_mem_idealOver hq hQ
  set R := RingHom.ker (evalModQHom q α hα)
  have hRleQ : R ≤ Q := by
    intro x hx
    obtain ⟨p, rfl⟩ := evalO7_surjective x
    have hp0 : (p.map (Int.castRingHom (ZMod q))).eval α = 0 := by
      rw [RingHom.mem_ker] at hx
      simpa [evalModQHom, modQHom_evalO7] using hx
    obtain ⟨g, hg⟩ := Polynomial.dvd_iff_isRoot.mpr hp0
    obtain ⟨gZ, hgZ⟩ := exists_lift_poly q g
    let r : Polynomial ℤ := p - (Polynomial.X - Polynomial.C (α.val : ℤ)) * gZ
    have hr_map : r.map (Int.castRingHom (ZMod q)) = 0 := by
      dsimp only [r]
      rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X,
        Polynomial.map_C, hgZ]
      have hαv : (Int.castRingHom (ZMod q)) (α.val : ℤ) = α := by
        have : NeZero q := ⟨hq.ne_zero⟩
        simp
      rw [hαv]
      exact sub_eq_zero.mpr hg
    have hrQ : evalO7 r ∈ Q :=
      (Ideal.span_singleton_le_iff_mem Q).mpr hqQ
        (by rw [← modQHom_ker q, RingHom.mem_ker, modQHom_evalO7, hr_map, map_zero])
    have hsub : evalO7 p = evalO7 r + (θ7O - (α.val : 𝓞 K7)) * evalO7 gZ := by
      dsimp only [r]
      rw [map_sub, map_mul, map_sub, evalO7_X, evalO7_C, Int.cast_natCast]
      ring
    rw [hsub]
    exact Q.add_mem hrQ (Q.mul_mem_right _ hmem)
  have hRmax : R.IsMaximal :=
    (Ideal.isPrime_of_prime (CMGold.prime_of_mem_idealOver hq (ker_evalModQHom_props hq α hα).1)).isMaximal
      (CMGold.prime_of_mem_idealOver hq (ker_evalModQHom_props hq α hα).1).ne_zero
  exact (hRmax.eq_of_le hQisP.ne_top hRleQ).symm

private lemma split_prod_mem {q : ℕ} [NeZero q] (α₁ α₂ α₃ : ZMod q)
    (hfac : shanksPolyMod q = (Polynomial.X - Polynomial.C α₁) * (Polynomial.X - Polynomial.C α₂) *
      (Polynomial.X - Polynomial.C α₃)) :
    (θ7O - (α₁.val : 𝓞 K7)) * (θ7O - (α₂.val : 𝓞 K7)) *
      (θ7O - (α₃.val : 𝓞 K7)) ∈ Ideal.span {(q : 𝓞 K7)} := by
  rw [← modQHom_ker q, RingHom.mem_ker]
  have he : (θ7O - (α₁.val : 𝓞 K7)) * (θ7O - (α₂.val : 𝓞 K7)) * (θ7O - (α₃.val : 𝓞 K7)) =
      evalO7 ((Polynomial.X - Polynomial.C (α₁.val : ℤ)) *
        (Polynomial.X - Polynomial.C (α₂.val : ℤ)) *
        (Polynomial.X - Polynomial.C (α₃.val : ℤ))) := by
    simp only [map_mul, map_sub, evalO7_X, evalO7_C, Int.cast_natCast]
  rw [he, modQHom_evalO7]
  have hmap : ((Polynomial.X - Polynomial.C (α₁.val : ℤ)) *
      (Polynomial.X - Polynomial.C (α₂.val : ℤ)) *
      (Polynomial.X - Polynomial.C (α₃.val : ℤ))).map (Int.castRingHom (ZMod q)) =
      shanksPolyMod q := by
    rw [hfac]
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    have hv : ∀ α : ZMod q, (Int.castRingHom (ZMod q)) (α.val : ℤ) = α := fun α => by
      simp
    rw [hv α₁, hv α₂, hv α₃]
  rw [hmap]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)

/-- For every rational prime `q`, every prime ideal `P ∈ idealOver K7 q` has norm `q ^ shanksInertia q`. -/
lemma absNorm_of_mem_idealOver {q : ℕ} (hq : Nat.Prime q) {P : Ideal (𝓞 K7)}
    (hP : P ∈ CMGold.idealOver K7 q) :
    Ideal.absNorm P = q ^ shanksInertia q := by
  have : Fact q.Prime := ⟨hq⟩
  by_cases hq7 : q = 7
  · subst q
    obtain ⟨P7, hset, hnorm⟩ := idealOver_seven
    rw [hset, Finset.mem_singleton] at hP
    rw [hP, hnorm, shanksInertia, ite_eq_left (Or.inl rfl), pow_one]
  · obtain ⟨hsplit, hinert⟩ := shanksPolyMod_splitting hq hq7
    by_cases hs : (q : ZMod 7) = 1 ∨ (q : ZMod 7) = 6
    · obtain ⟨α₁, α₂, α₃, _, _, _, hfac⟩ := hsplit hs
      have h1 : (shanksPolyMod q).eval α₁ = 0 := by rw [hfac]; simp
      have h2 : (shanksPolyMod q).eval α₂ = 0 := by rw [hfac]; simp
      have h3 : (shanksPolyMod q).eval α₃ = 0 := by rw [hfac]; simp
      have hPisP : P.IsPrime := Ideal.isPrime_of_prime (CMGold.prime_of_mem_idealOver hq hP)
      have hqP : (q : 𝓞 K7) ∈ P := natCast_mem_of_mem_idealOver hq hP
      have hprodP := (Ideal.span_singleton_le_iff_mem P).mpr hqP (split_prod_mem α₁ α₂ α₃ hfac)
      rw [shanksInertia, ite_eq_left (Or.inr hs), pow_one]
      rcases hPisP.mem_or_mem hprodP with h12 | h3'
      · rcases hPisP.mem_or_mem h12 with h1' | h2'
        · rw [eq_ker_of_root_mem hq hP α₁ h1 h1']; exact (ker_evalModQHom_props hq α₁ h1).2
        · rw [eq_ker_of_root_mem hq hP α₂ h2 h2']; exact (ker_evalModQHom_props hq α₂ h2).2
      · rw [eq_ker_of_root_mem hq hP α₃ h3 h3']; exact (ker_evalModQHom_props hq α₃ h3).2
    · push Not at hs
      have hirr : Irreducible (shanksPolyMod q) := hinert hs
      have hmax_span : (Ideal.span {shanksPolyMod q}).IsMaximal :=
        PrincipalIdealRing.isMaximal_of_irreducible hirr
      have hfield : IsField (Polynomial (ZMod q) ⧸ Ideal.span {shanksPolyMod q}) :=
        (Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mp hmax_span
      have hmax_q : (Ideal.span {(q : 𝓞 K7)}).IsMaximal :=
        (Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mpr
          ((modQEquiv q).toMulEquiv.isField_congr.mpr hfield)
      have hPisP : P.IsPrime := Ideal.isPrime_of_prime (CMGold.prime_of_mem_idealOver hq hP)
      have hqP : Ideal.span {(q : 𝓞 K7)} ≤ P :=
        (Ideal.span_singleton_le_iff_mem P).mpr (natCast_mem_of_mem_idealOver hq hP)
      have hPeq : P = Ideal.span {(q : 𝓞 K7)} := (hmax_q.eq_of_le hPisP.ne_top hqP).symm
      rw [hPeq, shanksInertia, ite_eq_right (by tauto)]
      change Ideal.absNorm (CMGold.spanI (q : 𝓞 K7)) = q ^ 3
      rw [CMGold.absNorm_spanI, CMGold.nrm_natCast, deg_K7]

/-- Exact card × inertia formula: `1` if `q = 7`, `3` if `q ≠ 7`. -/
lemma card_idealOver_mul_inertia {q : ℕ} (hq : Nat.Prime q) :
    (CMGold.idealOver K7 q).card * shanksInertia q = if q = 7 then 1 else 3 := by
  have : Fact q.Prime := ⟨hq⟩
  by_cases hq7 : q = 7
  · subst q
    obtain ⟨P7, hset, _⟩ := idealOver_seven
    rw [hset, Finset.card_singleton, shanksInertia, ite_eq_left (Or.inl rfl), ite_eq_left rfl,
      one_mul]
  · rw [ite_eq_right hq7]
    obtain ⟨hsplit, hinert⟩ := shanksPolyMod_splitting hq hq7
    by_cases hs : (q : ZMod 7) = 1 ∨ (q : ZMod 7) = 6
    · obtain ⟨α₁, α₂, α₃, h12, h13, h23, hfac⟩ := hsplit hs
      have h1 : (shanksPolyMod q).eval α₁ = 0 := by rw [hfac]; simp
      have h2 : (shanksPolyMod q).eval α₂ = 0 := by rw [hfac]; simp
      have h3 : (shanksPolyMod q).eval α₃ = 0 := by rw [hfac]; simp
      set P1 := RingHom.ker (evalModQHom q α₁ h1)
      set P2 := RingHom.ker (evalModQHom q α₂ h2)
      set P3 := RingHom.ker (evalModQHom q α₃ h3)
      have hne_ker : ∀ (a b : ZMod q) (ha : (shanksPolyMod q).eval a = 0)
          (hb : (shanksPolyMod q).eval b = 0), a ≠ b →
          RingHom.ker (evalModQHom q a ha) ≠ RingHom.ker (evalModQHom q b hb) := by
        intro a b ha hb hab heq
        have hm : θ7O - (a.val : 𝓞 K7) ∈ RingHom.ker (evalModQHom q a ha) := by
          rw [RingHom.mem_ker, map_sub, evalModQHom_θ7O, evalModQHom_natCast_val,
            ZMod.natCast_zmod_val, sub_self]
        rw [heq, RingHom.mem_ker, map_sub, evalModQHom_θ7O, evalModQHom_natCast_val,
          ZMod.natCast_zmod_val, sub_eq_zero] at hm
        exact hab hm.symm
      have hne12 : P1 ≠ P2 := hne_ker α₁ α₂ h1 h2 h12
      have hne13 : P1 ≠ P3 := hne_ker α₁ α₃ h1 h3 h13
      have hne23 : P2 ≠ P3 := hne_ker α₂ α₃ h2 h3 h23
      have hset : CMGold.idealOver K7 q = {P1, P2, P3} := by
        ext Q
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hQ
          have hQisP : Q.IsPrime := Ideal.isPrime_of_prime (CMGold.prime_of_mem_idealOver hq hQ)
          have hqQ : (q : 𝓞 K7) ∈ Q := natCast_mem_of_mem_idealOver hq hQ
          have hprodQ := (Ideal.span_singleton_le_iff_mem Q).mpr hqQ (split_prod_mem α₁ α₂ α₃ hfac)
          rcases hQisP.mem_or_mem hprodQ with h12' | h3'
          · rcases hQisP.mem_or_mem h12' with h1' | h2'
            · exact Or.inl (eq_ker_of_root_mem hq hQ α₁ h1 h1')
            · exact Or.inr (Or.inl (eq_ker_of_root_mem hq hQ α₂ h2 h2'))
          · exact Or.inr (Or.inr (eq_ker_of_root_mem hq hQ α₃ h3 h3'))
        · rintro (rfl | rfl | rfl)
          · exact (ker_evalModQHom_props hq α₁ h1).1
          · exact (ker_evalModQHom_props hq α₂ h2).1
          · exact (ker_evalModQHom_props hq α₃ h3).1
      rw [hset, shanksInertia, ite_eq_left (Or.inr hs), mul_one,
        Finset.card_insert_of_notMem (by simp [hne12, hne13]),
        Finset.card_insert_of_notMem (by simp [hne23]), Finset.card_singleton]
    · push Not at hs
      have hirr : Irreducible (shanksPolyMod q) := hinert hs
      have hmax_q : (Ideal.span {(q : 𝓞 K7)}).IsMaximal :=
        (Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mpr
          ((modQEquiv q).toMulEquiv.isField_congr.mpr
            ((Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mp
              (PrincipalIdealRing.isMaximal_of_irreducible hirr)))
      have hprime_q : Prime (Ideal.span {(q : 𝓞 K7)}) :=
        Ideal.prime_of_isPrime (mt Ideal.span_singleton_eq_bot.mp (Nat.cast_ne_zero.mpr hq.ne_zero))
          hmax_q.isPrime
      have hset : CMGold.idealOver K7 q = {Ideal.span {(q : 𝓞 K7)}} := by
        ext Q
        rw [Finset.mem_singleton]
        constructor
        · intro hQ
          have hQisP := Ideal.isPrime_of_prime (CMGold.prime_of_mem_idealOver hq hQ)
          have hqQ : Ideal.span {(q : 𝓞 K7)} ≤ Q :=
            (Ideal.span_singleton_le_iff_mem Q).mpr (natCast_mem_of_mem_idealOver hq hQ)
          exact (hmax_q.eq_of_le hQisP.ne_top hqQ).symm
        · rintro rfl
          exact CMGold.mem_idealOver_of_mem hq hprime_q (Ideal.subset_span rfl)
      rw [hset, Finset.card_singleton, shanksInertia, ite_eq_right (by tauto), one_mul]

/-- Every prime ideal of `𝓞 K7` has norm `≥ 7` (`2` is inert of norm `8`, NO parity obstruction!). -/
lemma absNorm_prime_ge_seven {P : Ideal (𝓞 K7)} (hP : Prime P) :
    7 ≤ Ideal.absNorm P := by
  obtain ⟨q, hq, hPq⟩ := CMGold.exists_mem_idealOver hP
  rw [absNorm_of_mem_idealOver hq hPq]
  by_cases h7 : q = 7
  · subst q; rw [shanksInertia, ite_eq_left (Or.inl rfl), pow_one]
  · by_cases hs : (q : ZMod 7) = 1 ∨ (q : ZMod 7) = 6
    · rw [shanksInertia, ite_eq_left (Or.inr hs), pow_one]
      have hq2 := hq.two_le
      have hqm : q % 7 = 1 ∨ q % 7 = 6 := by
        rcases hs with h1 | h6
        · left
          have hv := congrArg ZMod.val h1
          rw [ZMod.val_natCast, show (1 : ZMod 7).val = 1 by decide] at hv
          exact hv
        · right
          have hv := congrArg ZMod.val h6
          rw [ZMod.val_natCast, show (6 : ZMod 7).val = 6 by decide] at hv
          exact hv
      have hnot6 : q ≠ 6 := fun h => by subst h; norm_num at hq
      omega
    · rw [shanksInertia, ite_eq_right (by tauto)]
      have hq2 := hq.two_le
      have : 2 ^ 3 ≤ q ^ 3 := Nat.pow_le_pow_left hq2 3
      omega

/-- At most 3 prime ideals of `𝓞 K7` have any given norm `n`. -/
lemma shanks_card_prime_le (n : ℕ) :
    ((CMGold.idealLayer K7 n).filter Prime).card ≤ 3 := by
  by_cases hn : ((CMGold.idealLayer K7 n).filter Prime).Nonempty
  · obtain ⟨P, hP⟩ := hn
    obtain ⟨hm, hpP⟩ := Finset.mem_filter.mp hP
    obtain ⟨q, hq, hPq⟩ := CMGold.exists_mem_idealOver hpP
    have he := (CMGold.mem_idealLayer.mp hm).2.symm.trans (absNorm_of_mem_idealOver hq hPq)
    have hpos := shanksInertia_pos q
    refine le_trans (Finset.card_le_card (t := CMGold.idealOver K7 q) ?_) ?_
    · intro Q hQ
      obtain ⟨hmQ, hpQ⟩ := Finset.mem_filter.mp hQ
      exact CMGold.mem_idealOver_of_prime_pow hq hpQ hpos (dvd_refl Q)
        ((CMGold.mem_idealLayer.mp hmQ).2.trans he)
    · have hc := card_idealOver_mul_inertia hq
      have h1 : (CMGold.idealOver K7 q).card ≤ (CMGold.idealOver K7 q).card * shanksInertia q :=
        Nat.le_mul_of_pos_right _ hpos
      split_ifs at hc <;> omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.card_empty]
    omega

end Shanks7
end
