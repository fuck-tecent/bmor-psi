import Conjectures.EmberEdisonNumberTheory.OeisBalaCosetLatticeCount
import Conjectures.EmberEdisonNumberTheory.OeisBalaGoodPrimeFactor

/-
SPDX-License-Identifier: Apache-2.0
Good-prime layer for the Bala fractional factorials.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/bala_fractional_factorials.md#2-primes-not-dividing-d
-/

namespace BalaFractionalFactor

def solutionFinset (q den : ℕ) (num : ℤ) (K : ℕ) : Finset ℕ :=
  (Finset.Icc 0 K).filter fun j => (q : ℤ) ∣ (j : ℤ) * den + num

noncomputable def quotientInterval (a q K : ℕ) : Finset ℤ :=
  Finset.Icc
    (Int.ceil (-((a : ℝ) / (q : ℝ))))
    (Int.floor ((K : ℝ) / (q : ℝ) - (a : ℝ) / (q : ℝ)))

noncomputable def modularResidue (q den : ℕ) (num : ℤ) [NeZero q]
    (hcop : Nat.Coprime den q) : ℕ :=
  (-(num : ZMod q) *
      (((ZMod.unitOfCoprime den hcop)⁻¹ : (ZMod q)ˣ) : ZMod q)).val

theorem modularResidue_lt (q den : ℕ) (num : ℤ) [NeZero q]
    (hcop : Nat.Coprime den q) : modularResidue q den num hcop < q := by
  unfold modularResidue
  exact ZMod.val_lt _

theorem modularResidue_dvd (q den : ℕ) (num : ℤ) [NeZero q]
    (hcop : Nat.Coprime den q) :
    (q : ℤ) ∣ (modularResidue q den num hcop : ℤ) * den + num := by
  let u := ZMod.unitOfCoprime den hcop
  have hu : (den : ZMod q) * (((u⁻¹ : (ZMod q)ˣ) : ZMod q)) = 1 :=
    Units.mul_inv u
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  unfold modularResidue
  push_cast
  rw [ZMod.natCast_zmod_val]
  change (-(num : ZMod q) * (((u⁻¹ : (ZMod q)ˣ) : ZMod q))) * (den : ZMod q) +
      (num : ZMod q) = 0
  calc
    (-(num : ZMod q) * (((u⁻¹ : (ZMod q)ˣ) : ZMod q))) * (den : ZMod q) +
        (num : ZMod q) =
      -(num : ZMod q) * ((den : ZMod q) * (((u⁻¹ : (ZMod q)ˣ) : ZMod q))) +
        (num : ZMod q) := by ring
    _ = 0 := by rw [hu]; ring

theorem dvd_iff_cast_eq_modularResidue (q den : ℕ) (num : ℤ) [NeZero q]
    (hcop : Nat.Coprime den q) (j : ℤ) :
    (q : ℤ) ∣ j * den + num ↔
      (j : ZMod q) = (modularResidue q den num hcop : ZMod q) := by
  let u := ZMod.unitOfCoprime den hcop
  have hu : (den : ZMod q) * (((u⁻¹ : (ZMod q)ˣ) : ZMod q)) = 1 :=
    Units.mul_inv u
  have ha : (modularResidue q den num hcop : ZMod q) =
      -(num : ZMod q) * (((u⁻¹ : (ZMod q)ˣ) : ZMod q)) := by
    unfold modularResidue
    push_cast
    rw [ZMod.natCast_zmod_val]
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hcast : (((j * den + num : ℤ) : ZMod q)) =
      (den : ZMod q) * (j : ZMod q) + (num : ZMod q) := by
    push_cast
    ring
  rw [hcast, ha]
  constructor
  · intro h
    calc
      (j : ZMod q) =
          (j : ZMod q) * ((den : ZMod q) * (((u⁻¹ : (ZMod q)ˣ) : ZMod q))) := by
        rw [hu, mul_one]
      _ = ((den : ZMod q) * (j : ZMod q) + (num : ZMod q)) *
            (((u⁻¹ : (ZMod q)ˣ) : ZMod q)) -
          (num : ZMod q) * (((u⁻¹ : (ZMod q)ˣ) : ZMod q)) := by ring
      _ = -(num : ZMod q) * (((u⁻¹ : (ZMod q)ˣ) : ZMod q)) := by rw [h]; ring
  · intro hj
    rw [hj]
    calc
      (den : ZMod q) * (-(num : ZMod q) * (((u⁻¹ : (ZMod q)ˣ) : ZMod q))) +
          (num : ZMod q) =
        -(num : ZMod q) * ((den : ZMod q) * (((u⁻¹ : (ZMod q)ˣ) : ZMod q))) +
          (num : ZMod q) := by ring
      _ = 0 := by rw [hu]; ring

theorem sub_modularResidue_dvd (q den : ℕ) (num : ℤ) [NeZero q]
    (hcop : Nat.Coprime den q) (j : ℤ) (hj : (q : ℤ) ∣ j * den + num) :
    (q : ℤ) ∣ j - (modularResidue q den num hcop : ℤ) := by
  have hmod := (dvd_iff_cast_eq_modularResidue q den num hcop j).mp hj
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [hmod]
  simp

theorem mem_quotientInterval_iff (a q K : ℕ) (t : ℤ) :
    t ∈ quotientInterval a q K ↔
      -((a : ℝ) / (q : ℝ)) ≤ (t : ℝ) ∧
        (t : ℝ) ≤ (K : ℝ) / (q : ℝ) - (a : ℝ) / (q : ℝ) := by
  simp only [quotientInterval, Finset.mem_Icc, Int.ceil_le, Int.le_floor]

theorem quotient_mem_of_solution (q den K : ℕ) (num : ℤ) [NeZero q]
    (hcop : Nat.Coprime den q) (j : ℕ)
    (hj : j ∈ solutionFinset q den num K) :
    ((j : ℤ) - (modularResidue q den num hcop : ℤ)) / (q : ℤ) ∈
      quotientInterval (modularResidue q den num hcop) q K := by
  let a := modularResidue q den num hcop
  have hq : 0 < q := NeZero.pos q
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hj' := Finset.mem_filter.mp hj
  have hjI := Finset.mem_Icc.mp hj'.1
  have hj0 : (0 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hjI.1
  have hjK : (j : ℝ) ≤ (K : ℝ) := by exact_mod_cast hjI.2
  have hdiff : (q : ℤ) ∣ (j : ℤ) - (a : ℤ) :=
    sub_modularResidue_dvd q den num hcop (j : ℤ) hj'.2
  let t : ℤ := ((j : ℤ) - (a : ℤ)) / (q : ℤ)
  have hmul : (q : ℤ) * t = (j : ℤ) - (a : ℤ) :=
    Int.mul_ediv_cancel_of_dvd hdiff
  have hrel : (a : ℤ) + (q : ℤ) * t = (j : ℤ) := by linarith
  have hrelR : (a : ℝ) + (q : ℝ) * (t : ℝ) = (j : ℝ) := by exact_mod_cast hrel
  rw [mem_quotientInterval_iff]
  constructor
  · have hEq : -((a : ℝ) / (q : ℝ)) = (-(a : ℝ)) / (q : ℝ) := by ring
    rw [hEq, div_le_iff₀ hqR]
    linarith
  · have hEq : (K : ℝ) / (q : ℝ) - (a : ℝ) / (q : ℝ) =
        ((K : ℝ) - (a : ℝ)) / (q : ℝ) := by ring
    rw [hEq, le_div_iff₀ hqR]
    linarith

theorem quotientInterval_bounds (q den K : ℕ) (num : ℤ) [NeZero q]
    (hcop : Nat.Coprime den q) (t : ℤ)
    (ht : t ∈ quotientInterval (modularResidue q den num hcop) q K) :
    0 ≤ (modularResidue q den num hcop : ℤ) + (q : ℤ) * t ∧
      (modularResidue q den num hcop : ℤ) + (q : ℤ) * t ≤ (K : ℤ) := by
  let a := modularResidue q den num hcop
  have hq : 0 < q := NeZero.pos q
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hb := (mem_quotientInterval_iff a q K t).mp ht
  have hlow : (-(a : ℝ)) / (q : ℝ) ≤ (t : ℝ) := by
    have hEq : -((a : ℝ) / (q : ℝ)) = (-(a : ℝ)) / (q : ℝ) := by ring
    rw [← hEq]
    exact hb.1
  have hup : (t : ℝ) ≤ ((K : ℝ) - (a : ℝ)) / (q : ℝ) := by
    have hEq : (K : ℝ) / (q : ℝ) - (a : ℝ) / (q : ℝ) =
        ((K : ℝ) - (a : ℝ)) / (q : ℝ) := by ring
    rw [← hEq]
    exact hb.2
  have hlowMul : (-(a : ℝ)) ≤ (t : ℝ) * (q : ℝ) :=
    (div_le_iff₀ hqR).mp hlow
  have hupMul : (t : ℝ) * (q : ℝ) ≤ (K : ℝ) - (a : ℝ) :=
    (le_div_iff₀ hqR).mp hup
  have hlowZ : -(a : ℤ) ≤ t * (q : ℤ) := by exact_mod_cast hlowMul
  have hupZ : t * (q : ℤ) ≤ (K : ℤ) - (a : ℤ) := by exact_mod_cast hupMul
  constructor <;> linarith

theorem solution_mem_of_quotient (q den K : ℕ) (num : ℤ) [NeZero q]
    (hcop : Nat.Coprime den q) (t : ℤ)
    (ht : t ∈ quotientInterval (modularResidue q den num hcop) q K) :
    Int.toNat ((modularResidue q den num hcop : ℤ) + (q : ℤ) * t) ∈
      solutionFinset q den num K := by
  let a := modularResidue q den num hcop
  let z : ℤ := (a : ℤ) + (q : ℤ) * t
  have hbounds := quotientInterval_bounds q den K num hcop t ht
  have hz0 : 0 ≤ z := hbounds.1
  have hzK : z ≤ (K : ℤ) := hbounds.2
  have hcast : ((Int.toNat z : ℕ) : ℤ) = z := Int.toNat_of_nonneg hz0
  have hjI : Int.toNat z ∈ Finset.Icc 0 K := by
    rw [Finset.mem_Icc]
    constructor <;> omega
  have hbase : (q : ℤ) ∣ (a : ℤ) * den + num := modularResidue_dvd q den num hcop
  have hstep : (q : ℤ) ∣ z * den + num := by
    have hdecomp : z * den + num = ((a : ℤ) * den + num) + (q : ℤ) * (t * den) := by
      dsimp [z]
      ring
    rw [hdecomp]
    exact dvd_add hbase (dvd_mul_right (q : ℤ) (t * den))
  rw [solutionFinset, Finset.mem_filter]
  refine ⟨hjI, ?_⟩
  change (q : ℤ) ∣ ((Int.toNat z : ℕ) : ℤ) * den + num
  rw [hcast]
  exact hstep

noncomputable def solutionQuotientEquiv (q den K : ℕ) (num : ℤ) [NeZero q]
    (hcop : Nat.Coprime den q) :
    {j : ℕ // j ∈ solutionFinset q den num K} ≃
      {t : ℤ // t ∈ quotientInterval (modularResidue q den num hcop) q K} where
  toFun j := ⟨((j.1 : ℤ) - (modularResidue q den num hcop : ℤ)) / (q : ℤ),
    quotient_mem_of_solution q den K num hcop j.1 j.2⟩
  invFun t := ⟨Int.toNat ((modularResidue q den num hcop : ℤ) + (q : ℤ) * t.1),
    solution_mem_of_quotient q den K num hcop t.1 t.2⟩
  left_inv j := by
    apply Subtype.ext
    let a := modularResidue q den num hcop
    have hj' := Finset.mem_filter.mp j.2
    have hj0 := (Finset.mem_Icc.mp hj'.1).1
    have hdiff : (q : ℤ) ∣ (j.1 : ℤ) - (a : ℤ) :=
      sub_modularResidue_dvd q den num hcop (j.1 : ℤ) hj'.2
    let t : ℤ := ((j.1 : ℤ) - (a : ℤ)) / (q : ℤ)
    have hmul : (q : ℤ) * t = (j.1 : ℤ) - (a : ℤ) :=
      Int.mul_ediv_cancel_of_dvd hdiff
    have hz : (a : ℤ) + (q : ℤ) * t = (j.1 : ℤ) := by linarith
    change Int.toNat ((a : ℤ) + (q : ℤ) * t) = j.1
    simpa only [Int.toNat_natCast] using congrArg Int.toNat hz
  right_inv t := by
    apply Subtype.ext
    let a := modularResidue q den num hcop
    let z : ℤ := (a : ℤ) + (q : ℤ) * t.1
    have hbounds := quotientInterval_bounds q den K num hcop t.1 t.2
    have hcast : ((Int.toNat z : ℕ) : ℤ) = z := Int.toNat_of_nonneg hbounds.1
    have hq : (q : ℤ) ≠ 0 := by
      have hqpos : 0 < q := NeZero.pos q
      exact_mod_cast hqpos.ne'
    change (((Int.toNat z : ℕ) : ℤ) - (a : ℤ)) / (q : ℤ) = t.1
    rw [hcast]
    have hz : z - (a : ℤ) = t.1 * (q : ℤ) := by
      dsimp [z]
      ring
    rw [hz]
    exact Int.ediv_eq_of_eq_mul_left hq rfl

theorem solutionFinset_card (q den K : ℕ) (num : ℤ) [NeZero q]
    (hcop : Nat.Coprime den q) :
    (solutionFinset q den num K).card =
      (Int.floor ((K : ℝ) / (q : ℝ) -
          (modularResidue q den num hcop : ℝ) / (q : ℝ)) +
        Int.floor ((modularResidue q den num hcop : ℝ) / (q : ℝ)) + 1).toNat := by
  have hcard : (solutionFinset q den num K).card =
      (quotientInterval (modularResidue q den num hcop) q K).card := by
    simpa only [Fintype.card_coe] using
      Fintype.card_congr (solutionQuotientEquiv q den K num hcop)
  rw [hcard]
  simpa only [quotientInterval] using
    Conjectures.EmberEdisonNumberTheory.OeisBalaCosetLatticeCount
      ((modularResidue q den num hcop : ℝ) / (q : ℝ)) ((K : ℝ) / (q : ℝ))

noncomputable def factorResidue (p e : ℕ) (f : ℚ) (hp : p.Prime)
    (hden : ¬ p ∣ f.den) : ℕ :=
  @modularResidue (p ^ e) f.den f.num ⟨pow_ne_zero e hp.ne_zero⟩
    (hp.coprime_pow_of_not_dvd hden)

theorem factorResidue_lt (p e : ℕ) (f : ℚ) (hp : p.Prime)
    (hden : ¬ p ∣ f.den) : factorResidue p e f hp hden < p ^ e := by
  letI : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  simpa only [factorResidue] using
    modularResidue_lt (p ^ e) f.den f.num (hp.coprime_pow_of_not_dvd hden)

theorem factorResidue_dvd (p e : ℕ) (f : ℚ) (hp : p.Prime)
    (hden : ¬ p ∣ f.den) :
    (p : ℤ) ^ e ∣ (factorResidue p e f hp hden : ℤ) * f.den + f.num := by
  letI : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  simpa only [factorResidue, Nat.cast_pow] using
    modularResidue_dvd (p ^ e) f.den f.num (hp.coprime_pow_of_not_dvd hden)

noncomputable def factorSolutionQuotientEquiv (p e : ℕ) (f : ℚ) (K : ℕ)
    (hp : p.Prime) (hden : ¬ p ∣ f.den) :
    {j : ℕ // j ∈ solutionFinset (p ^ e) f.den f.num K} ≃
      {t : ℤ // t ∈ quotientInterval (factorResidue p e f hp hden) (p ^ e) K} := by
  letI : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  exact solutionQuotientEquiv (p ^ e) f.den K f.num
    (hp.coprime_pow_of_not_dvd hden)

theorem factorSolutionFinset_card (p e : ℕ) (f : ℚ) (K : ℕ)
    (hp : p.Prime) (hden : ¬ p ∣ f.den) :
    (solutionFinset (p ^ e) f.den f.num K).card =
      (Int.floor ((K : ℝ) / ((p ^ e : ℕ) : ℝ) -
          (factorResidue p e f hp hden : ℝ) / ((p ^ e : ℕ) : ℝ)) +
        Int.floor ((factorResidue p e f hp hden : ℝ) / ((p ^ e : ℕ) : ℝ)) + 1).toNat := by
  letI : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  simpa only [factorResidue] using
    solutionFinset_card (p ^ e) f.den K f.num (hp.coprime_pow_of_not_dvd hden)

theorem valuationFilter_eq_solutionFinset (p e : ℕ) (f : ℚ) (K : ℕ)
    (hp : p.Prime) (hden : ¬ p ∣ f.den) :
    (Finset.Icc 0 K).filter (fun j : ℕ =>
      ((j : ℚ) + f = 0 ∨ (e : ℤ) ≤ padicValRat p ((j : ℚ) + f))) =
      solutionFinset (p ^ e) f.den f.num K := by
  ext j
  simp only [solutionFinset, Finset.mem_filter]
  refine and_congr_right fun _ => ?_
  simpa only [Int.cast_natCast, Nat.cast_pow] using
    Conjectures.EmberEdisonNumberTheory.OeisBalaGoodPrimeFactor p e f (j : ℤ) hp hden


end BalaFractionalFactor
