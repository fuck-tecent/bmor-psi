import Mathlib
import Conjectures.Goldbach.KcOmegaSatheShift.Spec
import Conjectures.Goldbach.KcOmegaSatheShift.Prop1110W
import Conjectures.Goldbach.KcOmegaSatheShift.Prop1110A1
import Conjectures.Goldbach.KcOmegaSatheShift.Prop1110A2U
import Conjectures.Goldbach.KcOmegaSatheShift.Prop1110A5
import Conjectures.Goldbach.KcOmegaSatheShift.Euler
import Conjectures.Goldbach.KcOmegaSatheShift.Prop118

/-!
# Main-peak slice core for `L-goldbach-kc-omega-beyond-pb-clt`

Basic arithmetic for `P = Pb b` and `b' = b * P`, slice weight `cSlice` / `WSlice`,
and Steps 1 (`slice_A1`), 2 (`slice_A2U`), and 4 (`slice_A5`) of the main-peak asymptotic.
-/

namespace KcBeyondPbClt.MainPeak

noncomputable section

open Finset Filter KcSatheShift KcSatheShift.KOA2U KcSatheShift.KOA5
open scoped BigOperators Classical

/-! ### 1. Arithmetic of `P = Pb b` and `b' = b * P` for nonzero even `b` -/

lemma Pb_spec {b : ℤ} (hb : b ≠ 0) :
    (Pb b).Prime ∧ ¬ (((Pb b : ℕ) : ℤ) ∣ b) ∧
      ∀ q : ℕ, q.Prime → q < Pb b → (q : ℤ) ∣ b := by
  have hne : {p : ℕ | Nat.Prime p ∧ ¬ ((p : ℤ) ∣ b)}.Nonempty := by
    obtain ⟨p, hge, hpr⟩ := Nat.exists_infinite_primes (Int.natAbs b + 1)
    refine ⟨p, hpr, fun hdvd => ?_⟩
    have hnat : p ∣ Int.natAbs b := Int.natCast_dvd.mp hdvd
    have hle : p ≤ Int.natAbs b := Nat.le_of_dvd (Int.natAbs_pos.mpr hb) hnat
    omega
  have hmem := Nat.sInf_mem hne
  refine ⟨hmem.1, hmem.2, fun q hq hlt => ?_⟩
  by_contra hndvd
  have hle : Pb b ≤ q := Nat.sInf_le ⟨hq, hndvd⟩
  omega

lemma Pb_ge_three {b : ℤ} (hb : b ≠ 0) (hbe : Even b) : 3 ≤ Pb b := by
  obtain ⟨hpr, hndvd, _⟩ := Pb_spec hb
  have h2 : 2 ≤ Pb b := hpr.two_le
  have hne2 : Pb b ≠ 2 := by
    intro heq
    apply hndvd
    rw [heq]
    exact even_iff_two_dvd.mp hbe
  omega

lemma Pb_ne_zero {b : ℤ} (hb : b ≠ 0) : Pb b ≠ 0 := (Pb_spec hb).1.ne_zero

lemma mul_Pb_ne_zero {b : ℤ} (hb : b ≠ 0) : b * (Pb b : ℤ) ≠ 0 :=
  mul_ne_zero hb (Int.natCast_ne_zero.mpr (Pb_ne_zero hb))

lemma mul_Pb_even {b : ℤ} (hbe : Even b) : Even (b * (Pb b : ℤ)) :=
  hbe.mul_right (Pb b : ℤ)

lemma varpi_eq_zero_of_even {b : ℤ} (hbe : Even b) : varpi b = 0 := by
  unfold varpi; simp [hbe]

lemma Pb_mul_Pb_ge {b : ℤ} (hb : b ≠ 0) (hbe : Even b) : Pb b + 2 ≤ Pb (b * (Pb b : ℤ)) := by
  set P : ℕ := Pb b with hPdef
  have hP3 : 3 ≤ P := Pb_ge_three hb hbe
  obtain ⟨hPpr, _, hPlt⟩ := Pb_spec hb
  obtain ⟨hQpr, hQndvd, _⟩ := Pb_spec (mul_Pb_ne_zero hb)
  have hQne : Pb (b * (P : ℤ)) ≠ P := by
    intro heq
    apply hQndvd
    rw [heq]
    exact dvd_mul_left (P : ℤ) b
  have hQgt : P < Pb (b * (P : ℤ)) := by
    by_contra hle
    push Not at hle
    have hlt : Pb (b * (P : ℤ)) < P := lt_of_le_of_ne hle hQne
    exact hQndvd (dvd_mul_of_dvd_left (hPlt _ hQpr hlt) (P : ℤ))
  have hQne1 : Pb (b * (P : ℤ)) ≠ P + 1 := by
    intro heq
    have hPodd : Odd P := hPpr.odd_of_ne_two (by omega)
    have hev : Even (P + 1) := hPodd.add_one
    have h2 : 2 ∣ Pb (b * (P : ℤ)) := by rw [heq]; exact even_iff_two_dvd.mp hev
    have hQeq : 2 = 1 ∨ 2 = Pb (b * (P : ℤ)) := hQpr.eq_one_or_self_of_dvd 2 h2
    rcases hQeq with h | h
    · omega
    · omega
  omega

/-- Safe Selberg-Delange radius `R_of b = Pb b + 1/2`, strictly below `Pb (b * Pb b)`. -/
def R_of (b : ℤ) : ℝ := (Pb b : ℝ) + 1 / 2

lemma R_of_pos (b : ℤ) : 0 < R_of b := by
  unfold R_of; positivity

lemma RCond_mul_Pb {b : ℤ} (hb : b ≠ 0) (hbe : Even b) :
    RCond false (b * (Pb b : ℤ)) (R_of b) := by
  right
  unfold R_of
  have h := Pb_mul_Pb_ge hb hbe
  have hR : ((Pb b : ℕ) : ℝ) + 2 ≤ (Pb (b * (Pb b : ℤ)) : ℝ) := by exact_mod_cast h
  linarith

lemma coprime_Pb_natAbs {b : ℤ} (hb : b ≠ 0) : Nat.Coprime (Pb b) (Int.natAbs b) := by
  obtain ⟨hpr, hndvd, _⟩ := Pb_spec hb
  exact hpr.coprime_iff_not_dvd.mpr fun hd => hndvd (Int.natCast_dvd.mpr hd)

lemma Sb_mul_Pb {b : ℤ} (hb : b ≠ 0) (hbe : Even b) :
    Sb (b * (Pb b : ℤ)) = ((Pb b : ℝ) - 1) / ((Pb b : ℝ) - 2) * Sb b := by
  set P : ℕ := Pb b
  have hP3 : 3 ≤ P := Pb_ge_three hb hbe
  obtain ⟨hPpr, _, _⟩ := Pb_spec hb
  have hcop : Nat.Coprime (Int.natAbs b) P := (coprime_Pb_natAbs hb).symm
  have habs : Int.natAbs (b * (P : ℤ)) = Int.natAbs b * P := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
  have hpf : (Int.natAbs b * P).primeFactors = insert P (Int.natAbs b).primeFactors := by
    rw [Nat.primeFactors_mul (Int.natAbs_ne_zero.mpr hb) hPpr.ne_zero, hPpr.primeFactors,
      Finset.union_comm]
    rfl
  have hnotmem : P ∉ (Int.natAbs b).primeFactors := by
    intro hmem
    have hd : P ∣ Int.natAbs b := Nat.dvd_of_mem_primeFactors hmem
    exact (hPpr.coprime_iff_not_dvd.mp (coprime_Pb_natAbs hb)) hd
  unfold Sb
  rw [habs, hpf, Finset.filter_insert, ite_eq_left_of_eq_true _ _ (eq_true (show 2 < P by omega)),
    Finset.prod_insert (fun h => hnotmem (Finset.mem_filter.mp h).1)]
  ring

lemma rhoFn_mul_pow_Pb {b : ℤ} (hb : b ≠ 0) (hbe : Even b) {h m : ℕ}
    (hh : 1 ≤ h) (hm : m ≠ 0) (hndvd : ¬ (Pb b ∣ m)) :
    rhoFn (Pb b ^ h * m) = ((Pb b : ℝ) - 1) / ((Pb b : ℝ) - 2) * rhoFn m := by
  set P : ℕ := Pb b
  have hP3 : 3 ≤ P := Pb_ge_three hb hbe
  obtain ⟨hPpr, _, _⟩ := Pb_spec hb
  have hPh0 : P ^ h ≠ 0 := pow_ne_zero h hPpr.ne_zero
  have hpfPh : (P ^ h).primeFactors = {P} := by
    rw [Nat.primeFactors_pow P (by omega : h ≠ 0), hPpr.primeFactors]
  have hpf : (P ^ h * m).primeFactors = insert P m.primeFactors := by
    rw [Nat.primeFactors_mul hPh0 hm, hpfPh]
    rfl
  have hnotmem : P ∉ m.primeFactors := fun hmem => hndvd (Nat.dvd_of_mem_primeFactors hmem)
  unfold rhoFn
  rw [hpf, Finset.filter_insert, ite_eq_left_of_eq_true _ _ (eq_true (show 2 < P by omega)),
    Finset.prod_insert (fun h => hnotmem (Finset.mem_filter.mp h).1)]

lemma Sbe_mul_pow_eq {b : ℤ} (hb : b ≠ 0) (hbe : Even b) {h m : ℕ}
    (hh : 1 ≤ h) (hndvd : ¬ (Pb b ∣ m)) :
    Sbe b (Pb b ^ h * m) = Sbe (b * (Pb b : ℤ)) m := by
  set P : ℕ := Pb b
  obtain ⟨hPpr, _, _⟩ := Pb_spec hb
  have hm0 : m ≠ 0 := fun h0 => hndvd (h0 ▸ dvd_zero P)
  have hcopP : Nat.Coprime P m := hPpr.coprime_iff_not_dvd.mpr hndvd
  have hcopPb : Nat.Coprime P (Int.natAbs b) := coprime_Pb_natAbs hb
  have hcop_iff : Nat.Coprime (P ^ h * m) (Int.natAbs b) ↔
      Nat.Coprime m (Int.natAbs (b * (P : ℤ))) := by
    rw [Int.natAbs_mul, Int.natAbs_natCast, Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_right]
    exact ⟨fun hc => ⟨hc.2, hcopP.symm⟩, fun hc => ⟨hcopPb.pow_left h, hc.1⟩⟩
  have hev1 : Even (b * ((P ^ h * m : ℕ) : ℤ)) := hbe.mul_right _
  have hev2 : Even ((b * (P : ℤ)) * (m : ℤ)) := (mul_Pb_even hbe).mul_right _
  unfold Sbe
  by_cases hc : Nat.Coprime m (Int.natAbs (b * (P : ℤ)))
  · have hc1 : Nat.Coprime (P ^ h * m) (Int.natAbs b) := hcop_iff.mpr hc
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hc1, hev1⟩),
      ite_eq_left_of_eq_true _ _ (eq_true ⟨hc, hev2⟩),
      rhoFn_mul_pow_Pb hb hbe hh hm0 hndvd, Sb_mul_Pb hb hbe]
    ring
  · have hc1 : ¬ Nat.Coprime (P ^ h * m) (Int.natAbs b) := fun h' => hc (hcop_iff.mp h')
    rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h' => hc1 h'.1)),
      ite_eq_right_of_eq_false _ _ (eq_false (fun h' => hc h'.1))]

/-! ### 2. Compatibility of marks and chains between `b` and `b * P` -/

lemma markP_eq_mul_Pb {b : ℤ} (hb : b ≠ 0) {lam0 : ℝ} (hlam0 : 0 ≤ lam0)
    (hP : (Pb b : ℝ) ≤ Real.exp lam0) (t : ℕ) :
    markP lam0 b t = markP lam0 (b * (Pb b : ℤ)) t := by
  ext p
  rw [mem_markP, mem_markP]
  have hle : Real.exp lam0 ≤ Real.exp (((2 : ℕ) ^ (t - 1) : ℝ) * lam0) :=
    exp_le_mark lam0 hlam0 (t - 1)
  have hPpos : 0 < Pb b := (Pb_spec hb).1.pos
  refine ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, fun hdvd => ?_⟩,
    fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, fun hdvd => h4 (dvd_mul_of_dvd_left hdvd _)⟩⟩
  have hgt : (Pb b : ℝ) < (p : ℝ) := lt_of_le_of_lt (hP.trans hle) h2
  have hgtN : Pb b < p := by exact_mod_cast hgt
  rcases (Int.prime_iff_natAbs_prime.mpr (by simpa using h1)).dvd_mul.mp hdvd with h | h
  · exact h4 h
  · have hnat : p ∣ Pb b := Int.natCast_dvd_natCast.mp h
    have hle' : p ≤ Pb b := Nat.le_of_dvd hPpos hnat
    omega

lemma omegaI_eq_mul_Pb {b : ℤ} (hb : b ≠ 0) {lam0 : ℝ} (hlam0 : 0 ≤ lam0)
    (hP : (Pb b : ℝ) ≤ Real.exp lam0) (t n : ℕ) :
    omegaI lam0 b t n = omegaI lam0 (b * (Pb b : ℤ)) t n := by
  unfold omegaI
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_range]
  have hle : Real.exp lam0 ≤ Real.exp (((2 : ℕ) ^ (t - 1) : ℝ) * lam0) :=
    exp_le_mark lam0 hlam0 (t - 1)
  have hPpos : 0 < Pb b := (Pb_spec hb).1.pos
  refine ⟨fun ⟨h0, h1, h2, h3, h4, h5⟩ => ⟨h0, h1, h2, h3, fun hdvd => ?_, h5⟩,
    fun ⟨h0, h1, h2, h3, h4, h5⟩ => ⟨h0, h1, h2, h3, fun hdvd => h4 (dvd_mul_of_dvd_left hdvd _), h5⟩⟩
  have hgt : (Pb b : ℝ) < (p : ℝ) := lt_of_le_of_lt (hP.trans hle) h2
  have hgtN : Pb b < p := by exact_mod_cast hgt
  rcases (Int.prime_iff_natAbs_prime.mpr (by simpa using h1)).dvd_mul.mp hdvd with h | h
  · exact h4 h
  · have hnat : p ∣ Pb b := Int.natCast_dvd_natCast.mp h
    have hle' : p ≤ Pb b := Nat.le_of_dvd hPpos hnat
    omega

lemma AJ_eq_mul_Pb {b : ℤ} (hb : b ≠ 0) {lam0 : ℝ} (hlam0 : 0 ≤ lam0)
    (hP : (Pb b : ℝ) ≤ Real.exp lam0) (J : Finset ℕ) :
    AJ lam0 b J = AJ lam0 (b * (Pb b : ℤ)) J := by
  unfold AJ
  congr 1
  ext f
  simp only [Fintype.mem_piFinset]
  exact forall_congr' fun j => by rw [markP_eq_mul_Pb hb hlam0 hP j]

lemma gJ_eq_mul_Pb {b : ℤ} (hb : b ≠ 0) {lam0 : ℝ} (hlam0 : 0 ≤ lam0)
    (hP : (Pb b : ℝ) ≤ Real.exp lam0) (B : ℕ) (J : Finset ℕ) (m : ℕ) :
    gJ lam0 b B J m = gJ lam0 (b * (Pb b : ℤ)) B J m := by
  unfold gJ
  congr 1
  · refine Finset.prod_congr rfl fun t _ => by rw [omegaI_eq_mul_Pb hb hlam0 hP t m]
  · refine Finset.prod_congr rfl fun t _ => by rw [omegaI_eq_mul_Pb hb hlam0 hP t m]

lemma AJ_coprime_Pb {b : ℤ} (hb : b ≠ 0) {lam0 : ℝ} (hlam0 : 0 ≤ lam0)
    (hP : (Pb b : ℝ) ≤ Real.exp lam0) {J : Finset ℕ} {a : ℕ} (ha : a ∈ AJ lam0 b J) :
    Nat.Coprime a (Pb b) := by
  have hPpos : 0 < Pb b := (Pb_spec hb).1.pos
  unfold AJ at ha
  obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp ha
  refine Nat.Coprime.prod_left fun j _ => ?_
  have hm := (mem_markP lam0 b j (f j)).mp (Fintype.mem_piFinset.mp hf j)
  have hle := exp_le_mark lam0 hlam0 ((j : ℕ) - 1)
  have hgt : Pb b < f j := by exact_mod_cast (lt_of_le_of_lt (hP.trans hle) hm.2.1)
  exact hm.1.coprime_iff_not_dvd.mpr fun hd => by
    have := Nat.le_of_dvd hPpos hd
    omega

/-! ### 3. Slice definitions `cSlice`, `WSlice`, `MSlice`, `SSlice`, `slicePset` -/

/-- Exact divisibility predicate `P^h ∥ n`. -/
def ExactPow (P h n : ℕ) : Prop :=
  P ^ h ∣ n ∧ ¬ (P ^ (h + 1) ∣ n)

/-- Primes `p ≤ x` with `P^h ∥ |p - b|` and `Ω(|p - b|) = h + i + 1`. -/
def slicePset (b : ℤ) (h i x : ℕ) : Finset ℕ :=
  (Finset.range (x + 1)).filter (fun p =>
    Nat.Prime p ∧ ExactPow (Pb b) h (shiftNat b p) ∧
      ArithmeticFunction.cardFactors (shiftNat b p) = h + i + 1)

/-- 1-bounded slice cofactor weight absorbing `P^h ∥ d` for black-box `Prop118Stmt`. -/
def cSlice (b : ℤ) (lam0 : ℝ) (B k h i : ℕ) (J : Finset ℕ) (d : ℕ) : ℝ :=
  if ExactPow (Pb b) h d ∧
      ArithmeticFunction.cardFactors (d / Pb b ^ h) + k = i ∧
      Nat.Coprime (d / Pb b ^ h) (Int.natAbs (b * (Pb b : ℤ))) then
    gJ lam0 b B J (d / Pb b ^ h)
  else 0

/-- Full slice weight `W_slice(n)` summed over all chains. -/
def WSlice (lam lam0 : ℝ) (b : ℤ) (B k h i x n : ℕ) : ℝ :=
  ∑ J ∈ chains k B, ∑ a ∈ (AJ lam0 b J).filter (fun a => a ∣ n),
    cLam lam x (cSlice b lam0 B k h i J) (n / a)

/-- Sum of `Prop118` main terms for the slice weight `cSlice`. -/
def MSlice (lam η : ℝ) (b : ℤ) (x k h i : ℕ) : ℝ :=
  ∑ J ∈ chains k (BOf x),
    rhs118 lam η b x (AJ (lam0Of x) b J) (cSlice b (lam0Of x) (BOf x) k h i J)

/-- Integer slice target set `{m : η x ≤ P^h m + b ≤ x ∧ Ω(m) = i + 1}`. -/
def sliceMset (η : ℝ) (b : ℤ) (x h i : ℕ) : Finset ℕ :=
  (Finset.range (x + Int.natAbs b + 1)).filter (fun m : ℕ =>
    η * (x : ℝ) ≤ ((Pb b ^ h * m : ℕ) : ℝ) + (b : ℝ) ∧
    ((Pb b ^ h * m : ℕ) : ℝ) + (b : ℝ) ≤ (x : ℝ) ∧
    ArithmeticFunction.cardFactors m = i + 1)

/-- Integer slice Selberg-Delange sum `S_slice(h, i)`. -/
def SSlice (η : ℝ) (b : ℤ) (x h i : ℕ) : ℝ :=
  ∑ m ∈ sliceMset η b x h i, Sbe (b * (Pb b : ℤ)) m

/-- Main-peak slice parameter box with arbitrary width constants `Hc, R_hi`. -/
def InSliceBox (b : ℤ) (Hc : ℝ) (x h i : ℕ) : Prop :=
  let P : ℕ := Pb b
  let L2 : ℝ := Real.log (Real.log (x : ℝ))
  1 ≤ h ∧ 1 ≤ i ∧ (h : ℝ) ≤ Hc * Real.sqrt L2 ∧
    (P : ℝ) / 2 * L2 ≤ (i : ℝ) ∧ (i : ℝ) ≤ R_of b * L2

lemma cSlice_nonneg (b : ℤ) (lam0 : ℝ) (B k h i : ℕ) (J : Finset ℕ) (d : ℕ) :
    0 ≤ cSlice b lam0 B k h i J d := by
  unfold cSlice
  split_ifs
  · exact gJ_nonneg _ _ _ _ _
  · exact le_rfl

lemma cSlice_abs_le (b : ℤ) (lam0 : ℝ) (B k h i : ℕ) (J : Finset ℕ) (d : ℕ) :
    |cSlice b lam0 B k h i J d| ≤ 1 := by
  rw [abs_of_nonneg (cSlice_nonneg _ _ _ _ _ _ _ _)]
  unfold cSlice
  split_ifs
  · exact gJ_le_one _ _ _ _ _
  · norm_num

lemma cSlice_coprime {b : ℤ} (hb : b ≠ 0) (lam0 : ℝ) (B k h i : ℕ) (J : Finset ℕ) (d : ℕ)
    (hd : cSlice b lam0 B k h i J d ≠ 0) :
    Nat.Coprime d (Int.natAbs b) := by
  unfold cSlice at hd
  split_ifs at hd with hc
  · have hmul : Pb b ^ h * (d / Pb b ^ h) = d := Nat.mul_div_cancel' hc.1.1
    rw [← hmul, Nat.coprime_mul_iff_left]
    have hcop_m : Nat.Coprime (d / Pb b ^ h) (Int.natAbs b) := by
      have h1 := hc.2.2
      rw [Int.natAbs_mul, Int.natAbs_natCast, Nat.coprime_mul_iff_right] at h1
      exact h1.1
    exact ⟨(coprime_Pb_natAbs hb).pow_left h, hcop_m⟩
  · exact absurd rfl hd

lemma cSlice_mul_pow_eq {b : ℤ} (hb : b ≠ 0) {lam0 : ℝ} (hlam0 : 0 ≤ lam0)
    (hP : (Pb b : ℝ) ≤ Real.exp lam0) (B k h i : ℕ) (J : Finset ℕ) {m : ℕ}
    (hndvd : ¬ (Pb b ∣ m)) :
    cSlice b lam0 B k h i J (Pb b ^ h * m) =
      cStar false lam0 (b * (Pb b : ℤ)) B k i J m := by
  set P : ℕ := Pb b
  have hPpos : 0 < P := (Pb_spec hb).1.pos
  have hPhpos : 0 < P ^ h := pow_pos hPpos h
  have hdiv : P ^ h * m / P ^ h = m := Nat.mul_div_cancel_left m hPhpos
  have hex : ExactPow (Pb b) h (Pb b ^ h * m) := by
    refine ⟨dvd_mul_right _ _, fun hdvd => hndvd ?_⟩
    rw [pow_succ] at hdvd
    exact (mul_dvd_mul_iff_left hPhpos.ne').mp hdvd
  unfold cSlice cStar
  rw [hdiv]
  by_cases hc : ArithmeticFunction.cardFactors m + k = i ∧
      Nat.Coprime m (Int.natAbs (b * (Pb b : ℤ)))
  · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hex, hc.1, hc.2⟩),
      ite_eq_left_of_eq_true _ _ (eq_true hc), gJ_eq_mul_Pb hb hlam0 hP]
    simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
    rfl
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h' => hc ⟨h'.2.1, h'.2.2⟩)),
      ite_eq_right_of_eq_false _ _ (eq_false hc)]

lemma exactPow_iff_div {P h n : ℕ} (hP : 0 < P) (hdvd : P ^ h ∣ n) :
    ExactPow P h n ↔ ¬ (P ∣ n / P ^ h) := by
  have hPh : 0 < P ^ h := pow_pos hP h
  constructor
  · intro hex hPm
    apply hex.2
    obtain ⟨c, hc⟩ := hPm
    refine ⟨c, ?_⟩
    have hmul := Nat.mul_div_cancel' hdvd
    rw [hc] at hmul
    rw [pow_succ, mul_assoc, hmul]
  · intro hndvd
    refine ⟨hdvd, fun hsucc => hndvd ?_⟩
    obtain ⟨c, hc⟩ := hsucc
    refine ⟨c, ?_⟩
    rw [pow_succ, mul_assoc] at hc
    have h1 := congr_arg (· / P ^ h) hc
    rwa [Nat.mul_div_cancel_left _ hPh] at h1

lemma Pplus_mul_pow_eq {P h m : ℕ} (hP : P.Prime) {y : ℝ} (hy : (P : ℝ) < y) (hy1 : 1 ≤ y)
    (hm : m ≠ 0) :
    (y < (Pplus (P ^ h * m) : ℝ) ↔ y < (Pplus m : ℝ)) ∧
      (y < (Pplus m : ℝ) → Pplus (P ^ h * m) = Pplus m) := by
  have hPh0 : P ^ h ≠ 0 := pow_ne_zero h hP.ne_zero
  have hle1 : Pplus m ≤ Pplus (P ^ h * m) :=
    Pplus_le_of_dvd m (P ^ h * m) (mul_ne_zero hPh0 hm) (dvd_mul_left m (P ^ h))
  have hgt_imp : y < (Pplus (P ^ h * m) : ℝ) → Pplus (P ^ h * m) = Pplus m := by
    intro hlt
    have hmem := Pplus_mem (P ^ h * m) y hy1 hlt
    rw [Nat.primeFactors_mul hPh0 hm, Finset.mem_union] at hmem
    rcases hmem with h1 | h2
    · have hp_eq : Pplus (P ^ h * m) = P := by
        have hsub : (P ^ h).primeFactors ⊆ {P} := by
          by_cases hh : h = 0
          · subst hh; simp
          · rw [Nat.primeFactors_pow P hh, hP.primeFactors]
        exact Finset.mem_singleton.mp (hsub h1)
      rw [hp_eq] at hlt
      linarith
    · exact le_antisymm (le_Pplus m _ h2) hle1
  constructor
  · constructor
    · intro hlt; rw [← hgt_imp hlt]; exact hlt
    · intro hlt
      exact lt_of_lt_of_le hlt (by exact_mod_cast hle1)
  · intro hlt
    exact hgt_imp (lt_of_lt_of_le hlt (by exact_mod_cast hle1))

/-- Exact pointwise identity relating `WSlice` to `Wfun` for `b' = b * P`. -/
lemma WSlice_eq_Wfun {lam lam0 : ℝ} {b : ℤ} (hb : b ≠ 0) (hlam0 : 0 ≤ lam0)
    {B k h i x n : ℕ} (hP_lam0 : (Pb b : ℝ) ≤ Real.exp lam0)
    (hP_xlam : (Pb b : ℝ) < (x : ℝ) ^ lam) (hx1 : 1 ≤ (x : ℝ) ^ lam) :
    WSlice lam lam0 b B k h i x n =
      if ExactPow (Pb b) h n then
        Wfun false lam lam0 (b * (Pb b : ℤ)) B k i x (n / Pb b ^ h)
      else 0 := by
  set P : ℕ := Pb b
  obtain ⟨hPpr, _, _⟩ := Pb_spec hb
  have hPhpos : 0 < P ^ h := pow_pos hPpr.pos h
  by_cases hn0 : n = 0
  · subst hn0
    have hnot : ¬ ExactPow P h 0 := fun hex => hex.2 (dvd_zero _)
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
    unfold WSlice
    refine Finset.sum_eq_zero fun J _ => Finset.sum_eq_zero fun a _ => ?_
    unfold cLam
    rw [Nat.zero_div]
    have hP0 : Pplus 0 = 1 := by unfold Pplus; simp
    rw [hP0, ite_eq_right_of_eq_false _ _ (eq_false (by push_cast; linarith))]
  by_cases hex : ExactPow P h n
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hex)]
    set m : ℕ := n / P ^ h with hmdef
    have hnm : P ^ h * m = n := Nat.mul_div_cancel' hex.1
    have hm0 : m ≠ 0 := fun h0 => hn0 (by rw [← hnm, h0, mul_zero])
    have hndvd : ¬ (P ∣ m) := (exactPow_iff_div hPpr.pos hex.1).mp hex
    unfold WSlice Wfun
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [← AJ_eq_mul_Pb hb hlam0 hP_lam0 J]
    have hfilt : (AJ lam0 b J).filter (fun a => a ∣ n) = (AJ lam0 b J).filter (fun a => a ∣ m) := by
      apply Finset.filter_congr
      intro a ha
      have hcop : Nat.Coprime a (P ^ h) := (AJ_coprime_Pb hb hlam0 hP_lam0 ha).pow_right h
      rw [← hnm]
      exact ⟨fun hd => hcop.dvd_of_dvd_mul_left hd, fun hd => dvd_mul_of_dvd_right hd _⟩
    rw [hfilt]
    refine Finset.sum_congr rfl fun a ha => ?_
    have ham : a ∣ m := (Finset.mem_filter.mp ha).2
    have ha1 : 1 ≤ a := AJ_pos (Finset.mem_filter.mp ha).1
    have hma0 : m / a ≠ 0 := by
      intro h0
      have := Nat.mul_div_cancel' ham
      rw [h0, mul_zero] at this
      exact hm0 this.symm
    have hdiv_eq : n / a = P ^ h * (m / a) := by
      rw [← hnm, Nat.mul_div_assoc (P ^ h) ham]
    rw [hdiv_eq]
    obtain ⟨hiff, hPeq⟩ := Pplus_mul_pow_eq (P := P) (h := h) hPpr hP_xlam hx1 hma0
    unfold cLam
    by_cases hgt : (x : ℝ) ^ lam < (Pplus (m / a) : ℝ)
    · have hgt' : (x : ℝ) ^ lam < (Pplus (P ^ h * (m / a)) : ℝ) := hiff.mpr hgt
      rw [ite_eq_left_of_eq_true _ _ (eq_true hgt'), ite_eq_left_of_eq_true _ _ (eq_true hgt),
        hPeq hgt]
      have hqdvd : Pplus (m / a) ∣ m / a := Nat.dvd_of_mem_primeFactors (Pplus_mem _ _ hx1 hgt)
      rw [Nat.mul_div_assoc (P ^ h) hqdvd]
      have hndvd_q : ¬ (P ∣ (m / a) / Pplus (m / a)) := fun hPq =>
        hndvd (hPq.trans ((Nat.div_dvd_of_dvd hqdvd).trans (Nat.div_dvd_of_dvd ham)))
      exact cSlice_mul_pow_eq hb hlam0 hP_lam0 B k h i J hndvd_q
    · have hgt' : ¬ ((x : ℝ) ^ lam < (Pplus (P ^ h * (m / a)) : ℝ)) := fun h' => hgt (hiff.mp h')
      rw [ite_eq_right_of_eq_false _ _ (eq_false hgt'),
        ite_eq_right_of_eq_false _ _ (eq_false hgt)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hex)]
    unfold WSlice
    refine Finset.sum_eq_zero fun J _ => Finset.sum_eq_zero fun a ha => ?_
    have haJ : a ∈ AJ lam0 b J := (Finset.mem_filter.mp ha).1
    have han : a ∣ n := (Finset.mem_filter.mp ha).2
    have hcop_a : Nat.Coprime a P := AJ_coprime_Pb hb hlam0 hP_lam0 haJ
    unfold cLam
    split_ifs with hgt
    · set q : ℕ := Pplus (n / a)
      have hqmem := Pplus_mem (n / a) _ hx1 hgt
      have hqpr : q.Prime := Nat.prime_of_mem_primeFactors hqmem
      have hqdvd : q ∣ n / a := Nat.dvd_of_mem_primeFactors hqmem
      have hqgt : P < q := by exact_mod_cast (lt_trans hP_xlam hgt)
      have hcop_q : Nat.Coprime q P := (Nat.coprime_primes hqpr hPpr).mpr (by omega)
      have hmul_aq : (n / a / q) * (a * q) = n := by
        calc (n / a / q) * (a * q) = a * ((n / a / q) * q) := by ring
          _ = a * (n / a) := by rw [Nat.div_mul_cancel hqdvd]
          _ = n := Nat.mul_div_cancel' han
      have hcop_aq : Nat.Coprime (a * q) P := hcop_a.mul_left hcop_q
      have hnotex : ¬ ExactPow P h (n / a / q) := by
        intro hex_d
        apply hex
        refine ⟨hex_d.1.trans ⟨a * q, hmul_aq.symm⟩, fun hsucc => hex_d.2 ?_⟩
        rw [← hmul_aq] at hsucc
        exact (hcop_aq.symm.pow_left (h + 1)).dvd_of_dvd_mul_right hsucc
      unfold cSlice
      rw [ite_eq_right_of_eq_false _ _ (eq_false (fun hc => hnotex hc.1))]
    · rfl

lemma WSlice_nonneg (lam lam0 : ℝ) (b : ℤ) (B k h i x n : ℕ) :
    0 ≤ WSlice lam lam0 b B k h i x n := by
  unfold WSlice
  exact Finset.sum_nonneg fun J _ => Finset.sum_nonneg fun a _ =>
    cLam_nonneg _ _ _ (cSlice_nonneg _ _ _ _ _ _ _) _

lemma WSlice_le_one {lam lam0 : ℝ} {b : ℤ} (hb : b ≠ 0) (hlam0 : 1 ≤ lam0)
    {B k h i x n : ℕ} (hk : 1 ≤ k) (hP_lam0 : (Pb b : ℝ) ≤ Real.exp lam0)
    (hP_xlam : (Pb b : ℝ) < (x : ℝ) ^ lam) (hx1 : 1 ≤ (x : ℝ) ^ lam)
    (hM : MarksBelow lam lam0 x B) :
    WSlice lam lam0 b B k h i x n ≤ 1 := by
  rw [WSlice_eq_Wfun hb (by linarith) hP_lam0 hP_xlam hx1]
  split_ifs
  · exact Wfun_le_one false lam lam0 (b * (Pb b : ℤ)) B k i x _ hk (mul_Pb_ne_zero hb) hlam0 hx1 hM
  · exact zero_le_one

lemma sum_WSlice_le_slicePset {lam lam0 η : ℝ} {b : ℤ} (hb : b ≠ 0) (hlam0 : 1 ≤ lam0)
    {B k h i x : ℕ} (hk : 1 ≤ k) (hP_lam0 : (Pb b : ℝ) ≤ Real.exp lam0)
    (hP_xlam : (Pb b : ℝ) < (x : ℝ) ^ lam) (hx1 : 1 ≤ (x : ℝ) ^ lam)
    (hM : MarksBelow lam lam0 x B) :
    (∑ p ∈ primesI η x, WSlice lam lam0 b B k h i x (shiftNat b p)) ≤
      ((slicePset b h i x).card : ℝ) := by
  have hPpr := (Pb_spec hb).1
  have hPh0 : Pb b ^ h ≠ 0 := pow_ne_zero h hPpr.ne_zero
  have hΩPh : ArithmeticFunction.cardFactors (Pb b ^ h) = h := by
    rw [ArithmeticFunction.cardFactors_pow, ArithmeticFunction.cardFactors_apply_prime hPpr, mul_one]
  calc (∑ p ∈ primesI η x, WSlice lam lam0 b B k h i x (shiftNat b p))
      ≤ ∑ p ∈ primesI η x, if p ∈ slicePset b h i x then (1 : ℝ) else 0 := by
        refine Finset.sum_le_sum fun p hp => ?_
        by_cases hW0 : WSlice lam lam0 b B k h i x (shiftNat b p) = 0
        · rw [hW0]; split_ifs <;> norm_num
        · have hWeq := WSlice_eq_Wfun (lam := lam) (lam0 := lam0) (B := B) (k := k) (h := h)
            (i := i) (x := x) (n := shiftNat b p) hb (by linarith) hP_lam0 hP_xlam hx1
          have hex : ExactPow (Pb b) h (shiftNat b p) := by
            by_contra hnot
            rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)] at hWeq
            exact hW0 hWeq
          rw [ite_eq_left_of_eq_true _ _ (eq_true hex)] at hWeq
          have hWne : Wfun false lam lam0 (b * (Pb b : ℤ)) B k i x (shiftNat b p / Pb b ^ h) ≠ 0 :=
            hWeq ▸ hW0
          have hm0 : shiftNat b p / Pb b ^ h ≠ 0 := by
            intro h0
            have hn0 : shiftNat b p = 0 := by
              rw [← Nat.mul_div_cancel' hex.1, h0, mul_zero]
            exact hex.2 (hn0 ▸ dvd_zero _)
          have hΩm := (Wfun_spec false lam lam0 (b * (Pb b : ℤ)) B k i x _ hm0 hk (by linarith)
            hx1 hM hWne).1
          have hΩn : ArithmeticFunction.cardFactors (shiftNat b p) = h + i + 1 := by
            rw [← Nat.mul_div_cancel' hex.1, ArithmeticFunction.cardFactors_mul hPh0 hm0, hΩPh, hΩm]
            omega
          have hp_mem : p ∈ slicePset b h i x := by
            have hp' := Finset.mem_filter.mp hp
            exact Finset.mem_filter.mpr ⟨hp'.1, hp'.2.1, hex, hΩn⟩
          rw [ite_eq_left_of_eq_true _ _ (eq_true hp_mem)]
          exact WSlice_le_one hb hlam0 hk hP_lam0 hP_xlam hx1 hM
    _ ≤ ∑ p ∈ Finset.range (x + 1), if p ∈ slicePset b h i x then (1 : ℝ) else 0 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => by split_ifs <;> norm_num)
    _ = ((slicePset b h i x).card : ℝ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        congr 2
        ext p
        simp only [Finset.mem_filter, slicePset]
        exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, h.1, h.2⟩⟩

/-! ### 4. Asymptotic growth helper for `P^h = (log x)^{o(1)}` -/

lemma ev_Ph_le_rpow (P : ℕ) (hP : 1 ≤ P) (Hc α : ℝ) (hHc : 0 ≤ Hc) (hα : 0 < α) :
    ∃ x0 : ℕ, ∀ x : ℕ, x0 ≤ x →
      1 ≤ Real.log (Real.log (x : ℝ)) ∧
      ∀ h : ℕ, (h : ℝ) ≤ Hc * Real.sqrt (Real.log (Real.log (x : ℝ))) →
        (P : ℝ) ^ h ≤ Real.log (x : ℝ) ^ α := by
  set C : ℝ := Hc * Real.log (P : ℝ) with hCdef
  have hP1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
  have hlogP0 : 0 ≤ Real.log (P : ℝ) := Real.log_nonneg hP1
  have hC0 : 0 ≤ C := mul_nonneg hHc hlogP0
  obtain ⟨x0, hx0⟩ := ev_log2_ge (max 1 ((C / α) ^ 2))
  refine ⟨x0, fun x hx => ?_⟩
  have hL2 := hx0 x hx
  have hL21 : 1 ≤ Real.log (Real.log (x : ℝ)) := le_trans (le_max_left _ _) hL2
  have hL0 : 0 < Real.log (x : ℝ) := by
    by_contra hle; push Not at hle
    have : Real.log (Real.log (x : ℝ)) ≤ 0 := by
      rcases eq_or_lt_of_le hle with h | h
      · rw [h, Real.log_zero]
      · rw [← Real.log_abs]; have : Real.log (x : ℝ) = 0 ∨ Real.log (x : ℝ) < 0 := Or.inr h
        have hnn : 0 ≤ Real.log (x : ℝ) := Real.log_natCast_nonneg x
        linarith
    linarith
  refine ⟨hL21, fun h hh => ?_⟩
  have hsq : C / α ≤ Real.sqrt (Real.log (Real.log (x : ℝ))) := by
    have h1 : (C / α) ^ 2 ≤ Real.log (Real.log (x : ℝ)) := le_trans (le_max_right _ _) hL2
    calc C / α = Real.sqrt ((C / α) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt (Real.log (Real.log (x : ℝ))) := Real.sqrt_le_sqrt h1
  have hmul : C * Real.sqrt (Real.log (Real.log (x : ℝ))) ≤ α * Real.log (Real.log (x : ℝ)) := by
    have h1 := (div_le_iff₀ hα).mp hsq
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg (Real.log (Real.log (x : ℝ))))
    have hsq2 : Real.sqrt (Real.log (Real.log (x : ℝ))) * Real.sqrt (Real.log (Real.log (x : ℝ))) =
        Real.log (Real.log (x : ℝ)) := Real.mul_self_sqrt (by linarith)
    nlinarith
  have hhexp : (h : ℝ) * Real.log (P : ℝ) ≤ α * Real.log (Real.log (x : ℝ)) := by
    have h1 : (h : ℝ) * Real.log (P : ℝ) ≤ C * Real.sqrt (Real.log (Real.log (x : ℝ))) := by
      rw [hCdef]
      calc (h : ℝ) * Real.log (P : ℝ)
          ≤ (Hc * Real.sqrt (Real.log (Real.log (x : ℝ)))) * Real.log (P : ℝ) :=
            mul_le_mul_of_nonneg_right hh hlogP0
        _ = Hc * Real.log (P : ℝ) * Real.sqrt (Real.log (Real.log (x : ℝ))) := by ring
    linarith
  have hPpos : (0 : ℝ) < (P : ℝ) := by linarith
  calc (P : ℝ) ^ h = Real.exp ((h : ℝ) * Real.log (P : ℝ)) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos hPpos, mul_comm]
    _ ≤ Real.exp (α * Real.log (Real.log (x : ℝ))) := Real.exp_le_exp.mpr hhexp
    _ = Real.log (x : ℝ) ^ α := by rw [Real.rpow_def_of_pos hL0, mul_comm]

/-! ### 5. Step 1 (`slice_A1`): black-box `Prop118Stmt` summed over chains -/

lemma sum_lhs_slice (lam η : ℝ) (b : ℤ) (x k h i : ℕ) :
    (∑ p ∈ primesI η x, Real.log (p : ℝ) *
        WSlice lam (lam0Of x) b (BOf x) k h i x (shiftNat b p)) =
      ∑ J ∈ chains k (BOf x), lhs118 lam η b x (AJ (lam0Of x) b J)
        (cSlice b (lam0Of x) (BOf x) k h i J) := by
  unfold WSlice lhs118
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

theorem slice_A1 (b : ℤ) (hb : b ≠ 0) (_hbe : Even b) :
    ∃ k : ℕ, 1 ≤ k ∧
    ∀ (Hc : ℝ), 0 ≤ Hc →
    ∀ η : ℝ, 0 < η → η ≤ 1 / 4 →
    ∀ lam : ℝ, 0 < lam → lam ≤ 1 / 8 →
    ∀ ε : ℝ, 0 < ε →
    ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x →
    ∀ h i : ℕ, InSliceBox b Hc x h i →
      |(∑ p ∈ primesI η x, Real.log (p : ℝ) *
          WSlice lam (lam0Of x) b (BOf x) k h i x (shiftNat b p)) - MSlice lam η b x k h i|
        ≤ ε * (HL (b * (Pb b : ℤ)) x i / (Pb b : ℝ) ^ h) := by
  set P : ℕ := Pb b with hPdef
  set b' : ℤ := b * (P : ℤ) with hb'def
  set R : ℝ := R_of b with hRdef
  have hR : 0 < R := R_of_pos b
  have hP1 : 1 ≤ P := (Pb_spec hb).1.one_le
  set κ : ℝ := R * Real.log (2 * R + 1) with hκdef
  have hκ0 : 0 ≤ κ := mul_nonneg hR.le (Real.log_nonneg (by linarith))
  obtain ⟨k, hk, h118k⟩ := KcSatheShift.prop118_shift_proof (κ + 3) (by linarith)
  refine ⟨k, hk, fun Hc hHc η hη hη4 lam hl hl8 ε hε => ?_⟩
  obtain ⟨C, hC, xp, hxp⟩ := h118k b hb η hη (by linarith) lam hl hl8
  obtain ⟨xs, hxs⟩ := sb_small b' (1 / 2) (by norm_num)
  have hSpos : 0 < Sb b' := Sb_pos b'
  obtain ⟨xl, hxl⟩ := ev_logpow_small k (ε * Sb b' / C) (by positivity)
  obtain ⟨xP, hxP⟩ := ev_Ph_le_rpow P hP1 Hc 1 hHc one_pos
  refine ⟨max (max xp xs) (max xl xP), ?_⟩
  intro x hx h i hbox
  have hxp' : xp ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxs' : xs ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxl' : xl ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hxP' : xP ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  obtain ⟨hL2one, hsb⟩ := hxs x hxs'
  obtain ⟨hL1, hLk⟩ := hxl x hxl'
  obtain ⟨_, hPh_le_L⟩ := hxP x hxP'
  set L := Real.log (x : ℝ) with hL
  set L2 := Real.log L with hL2
  have hL0 : 0 < L := by linarith
  have hBL : (BOf x : ℝ) ≤ L2 := BOf_le x hL1
  have hcard := card_chains_le k (BOf x) L2 hBL
  have hPhL : (P : ℝ) ^ h ≤ L := by
    have h1 := hPh_le_L h hbox.2.2.1
    rwa [Real.rpow_one] at h1
  have hPhpos : 0 < (P : ℝ) ^ h := pow_pos (by exact_mod_cast hP1) h
  set Qp : ℝ := L ^ (-κ) with hQp
  have hQppos : 0 < Qp := Real.rpow_pos_of_pos hL0 _
  have hpow : L ^ (-(κ + 3)) = Qp / L ^ 3 := by
    calc L ^ (-(κ + 3)) = L ^ (-κ) * L ^ (-(3 : ℝ)) := by
          rw [show -(κ + 3) = -κ + -(3 : ℝ) by ring, Real.rpow_add hL0]
      _ = Qp / L ^ 3 := by
          rw [hQp, Real.rpow_neg hL0.le (3 : ℝ), show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
            Real.rpow_natCast, div_eq_mul_inv]
  have hchain : ∀ J ∈ chains k (BOf x),
      |lhs118 lam η b x (AJ (lam0Of x) b J) (cSlice b (lam0Of x) (BOf x) k h i J) -
        rhs118 lam η b x (AJ (lam0Of x) b J) (cSlice b (lam0Of x) (BOf x) k h i J)|
        ≤ C * (x : ℝ) * (Qp / L ^ 3) := by
    intro J hJ
    have h1 := hxp x hxp' J hJ (cSlice b (lam0Of x) (BOf x) k h i J)
      (fun d => cSlice_abs_le b (lam0Of x) (BOf x) k h i J d)
      (fun d hd => cSlice_coprime hb (lam0Of x) (BOf x) k h i J d hd)
    rwa [hpow] at h1
  have hdiff : |(∑ p ∈ primesI η x, Real.log (p : ℝ) *
        WSlice lam (lam0Of x) b (BOf x) k h i x (shiftNat b p)) - MSlice lam η b x k h i|
      ≤ ((chains k (BOf x)).card : ℝ) * (C * (x : ℝ) * (Qp / L ^ 3)) := by
    rw [sum_lhs_slice, MSlice, ← Finset.sum_sub_distrib]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine le_trans (Finset.sum_le_sum hchain) ?_
    rw [Finset.sum_const, nsmul_eq_mul]
  refine le_trans hdiff ?_
  have hm : L2 / 2 ≤ mb b' x := by unfold mb; rw [← hL, ← hL2]; linarith
  have hHL := HL_lower b' R hR x i hL0 hL2one hbox.2.1 hbox.2.2.2.2 hm
  have hkey : ((chains k (BOf x)).card : ℝ) * C ≤ ε * Sb b' * L := by
    have h1 : L2 ^ k * C ≤ (ε * Sb b' / C * L) * C :=
      mul_le_mul_of_nonneg_right hLk hC.le
    have h2 : (ε * Sb b' / C * L) * C = ε * Sb b' * L := by field_simp
    have h3 : ((chains k (BOf x)).card : ℝ) * C ≤ L2 ^ k * C :=
      mul_le_mul_of_nonneg_right hcard hC.le
    linarith
  have hdiv_Ph : (1 : ℝ) / L ≤ 1 / (P : ℝ) ^ h := one_div_le_one_div_of_le hPhpos hPhL
  have hHL_div : Sb b' * (x : ℝ) * Qp / (L * (P : ℝ) ^ h) ≤ HL b' x i / (P : ℝ) ^ h := by
    rw [show Sb b' * (x : ℝ) * Qp / (L * (P : ℝ) ^ h) = (Sb b' * (x : ℝ) * Qp / L) / (P : ℝ) ^ h by ring]
    exact div_le_div_of_nonneg_right hHL hPhpos.le
  calc ((chains k (BOf x)).card : ℝ) * (C * (x : ℝ) * (Qp / L ^ 3))
      = (((chains k (BOf x)).card : ℝ) * C) * ((x : ℝ) * Qp / L ^ 3) := by ring
    _ ≤ (ε * Sb b' * L) * ((x : ℝ) * Qp / L ^ 3) := mul_le_mul_of_nonneg_right hkey (by positivity)
    _ = ε * (Sb b' * (x : ℝ) * Qp / L) * (1 / L) := by field_simp
    _ ≤ ε * (Sb b' * (x : ℝ) * Qp / L) * (1 / (P : ℝ) ^ h) :=
        mul_le_mul_of_nonneg_left hdiv_Ph (by positivity)
    _ = ε * (Sb b' * (x : ℝ) * Qp / (L * (P : ℝ) ^ h)) := by ring
    _ ≤ ε * (HL b' x i / (P : ℝ) ^ h) := mul_le_mul_of_nonneg_left hHL_div hε.le

/-! ### 6. Step 2 (`slice_A2U`): exact zero-error upper bound `MSlice ≤ SSlice` -/

/-- Prime-cofactor condition `QcSlice` for `m = e * q` in the `P^h`-slice. -/
def QcSlice (lam η : ℝ) (b : ℤ) (x h e q : ℕ) : Prop :=
  Nat.Prime q ∧
  η * (x : ℝ) ≤ ((Pb b ^ h * (e * q) : ℕ) : ℝ) + (b : ℝ) ∧
  ((Pb b ^ h * (e * q) : ℕ) : ℝ) + (b : ℝ) ≤ (x : ℝ) ∧
  (x : ℝ) ^ lam < (q : ℝ) ∧ Pplus e ≤ q

/-- Term `TmSlice` rewriting `MSlice` into a sum over `m`. -/
def TmSlice (lam η : ℝ) (b : ℤ) (x h : ℕ) (cs : ℕ → ℝ) (a m d1 : ℕ) : ℝ :=
  cs d1 * Sbe (b * (Pb b : ℤ)) (a * d1) *
    (if a * d1 ∣ m ∧ QcSlice lam η b x h (a * d1) (m / (a * d1)) then (1 : ℝ) else 0)

lemma piLam_mul_pow_eq {lam η : ℝ} {b : ℤ} (hb : b ≠ 0) {x h e : ℕ}
    (he : 1 ≤ e) (hP_xlam : (Pb b : ℝ) < (x : ℝ) ^ lam) :
    (piLam lam η b x (Pb b ^ h * e) : ℝ) =
      ∑ m ∈ Finset.range (x + Int.natAbs b + 1),
        if e ∣ m ∧ QcSlice lam η b x h e (m / e) then (1 : ℝ) else 0 := by
  set P : ℕ := Pb b
  have hPpr := (Pb_spec hb).1
  have hPh1 : 1 ≤ P ^ h := pow_pos hPpr.pos h
  have hP_le : ∀ q : ℕ, (x : ℝ) ^ lam < (q : ℝ) → (Pplus (P ^ h * e) ≤ q ↔ Pplus e ≤ q) := by
    intro q hq
    have h1 : Pplus e ≤ Pplus (P ^ h * e) :=
      Pplus_le_of_dvd e (P ^ h * e) (mul_ne_zero (by omega) (by omega)) (dvd_mul_left e _)
    constructor
    · exact le_trans h1
    · intro hle
      by_cases hne : (P ^ h * e).primeFactors.Nonempty
      · unfold Pplus; simp only [hne, ↓reduceDIte]
        apply Finset.max'_le
        intro p hp
        rw [Nat.primeFactors_mul (by omega) (by omega), Finset.mem_union] at hp
        rcases hp with h1' | h2'
        · have hpP : p = P := by
            by_cases hh : h = 0
            · subst hh; simp at h1'
            · rw [Nat.primeFactors_pow P hh, hPpr.primeFactors, Finset.mem_singleton] at h1'
              exact h1'
          subst hpP
          have : (P : ℝ) < (q : ℝ) := lt_trans hP_xlam hq
          exact_mod_cast this.le
        · exact le_trans (le_Pplus e p h2') hle
      · unfold Pplus; simp only [hne, ↓reduceDIte]
        have : (1 : ℝ) < (q : ℝ) := lt_of_le_of_lt (by exact_mod_cast hPpr.one_le) (lt_trans hP_xlam hq)
        exact_mod_cast this.le
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1
  unfold piLam
  apply Finset.card_nbij' (fun q => e * q) (fun m => m / e)
  · intro q hq
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hq ⊢
    dsimp only
    have hmul_assoc : P ^ h * e * q = P ^ h * (e * q) := by ring
    have hle : ((P ^ h * (e * q) : ℕ) : ℝ) ≤ (x : ℝ) + (Int.natAbs b : ℝ) := by
      have hb' : -(Int.natAbs b : ℝ) ≤ (b : ℝ) := by
        have := neg_abs_le (b : ℝ)
        rwa [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast] at this
      rw [← hmul_assoc]
      linarith [hq.2.2.2.1]
    have hleN : P ^ h * (e * q) ≤ x + Int.natAbs b := by
      have : ((P ^ h * (e * q) : ℕ) : ℝ) ≤ ((x + Int.natAbs b : ℕ) : ℝ) := by
        rw [Nat.cast_add]; exact hle
      exact_mod_cast this
    have heq_le : e * q ≤ P ^ h * (e * q) := Nat.le_mul_of_pos_left (e * q) hPh1
    refine ⟨by omega, dvd_mul_right e q, ?_⟩
    rw [Nat.mul_div_cancel_left q he]
    refine ⟨hq.2.1, ?_, ?_, hq.2.2.2.2.1, (hP_le q hq.2.2.2.2.1).mp hq.2.2.2.2.2⟩
    · rw [← hmul_assoc]; exact hq.2.2.1
    · rw [← hmul_assoc]; exact hq.2.2.2.1
  · intro m hm
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hm ⊢
    dsimp only
    have hmul_assoc : P ^ h * e * (m / e) = P ^ h * (e * (m / e)) := by ring
    have hdiv_le := Nat.div_le_self m e
    refine ⟨by omega, hm.2.2.1, ?_, ?_, hm.2.2.2.2.2.1,
      (hP_le (m / e) hm.2.2.2.2.2.1).mpr hm.2.2.2.2.2.2⟩
    · rw [hmul_assoc]; exact hm.2.2.2.1
    · rw [hmul_assoc]; exact hm.2.2.2.2.1
  · intro q _
    exact Nat.mul_div_cancel_left q he
  · intro m hm
    exact Nat.mul_div_cancel' (Finset.mem_filter.mp hm).2.1

lemma MSlice_eq {lam η : ℝ} {b : ℤ} (hb : b ≠ 0) (hbe : Even b) {x k h i : ℕ}
    (hh : 1 ≤ h) (hlam0 : 0 ≤ lam0Of x) (hP_lam0 : (Pb b : ℝ) ≤ Real.exp (lam0Of x))
    (hP_xlam : (Pb b : ℝ) < (x : ℝ) ^ lam) :
    MSlice lam η b x k h i = ∑ m ∈ Finset.range (x + Int.natAbs b + 1),
      ∑ J ∈ chains k (BOf x), ∑ a ∈ AJ (lam0Of x) (b * (Pb b : ℤ)) J,
        ∑ d1 ∈ Finset.Icc 1 (x + Int.natAbs b),
          TmSlice lam η b x h (cStar false (lam0Of x) (b * (Pb b : ℤ)) (BOf x) k i J) a m d1 := by
  set P : ℕ := Pb b
  set b' : ℤ := b * (P : ℤ)
  have hPpr := (Pb_spec hb).1
  have hPhpos : 0 < P ^ h := pow_pos hPpr.pos h
  unfold MSlice rhs118
  rw [← Finset.sum_comm]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [← AJ_eq_mul_Pb hb hlam0 hP_lam0 J]
  have hinner : ∀ a ∈ AJ (lam0Of x) b J,
      (∑ d ∈ Finset.Icc 1 (x + Int.natAbs b),
        cSlice b (lam0Of x) (BOf x) k h i J d * Sbe b (a * d) * (piLam lam η b x (a * d) : ℝ)) =
      ∑ d1 ∈ Finset.Icc 1 (x + Int.natAbs b),
        ∑ m ∈ Finset.range (x + Int.natAbs b + 1),
          TmSlice lam η b x h (cStar false (lam0Of x) b' (BOf x) k i J) a m d1 := by
    intro a ha
    have ha1 : 1 ≤ a := AJ_pos ha
    have hcop_a : Nat.Coprime a P := AJ_coprime_Pb hb hlam0 hP_lam0 ha
    -- Restrict the `d`-sum to `d = P^h * d1` with `¬ P ∣ d1`
    let g : ℕ → ℕ := fun d1 => P ^ h * d1
    have hsupp_d : ∀ d ∈ Finset.Icc 1 (x + Int.natAbs b),
        cSlice b (lam0Of x) (BOf x) k h i J d * Sbe b (a * d) * (piLam lam η b x (a * d) : ℝ) ≠ 0 →
        d ∈ ((Finset.Icc 1 (x + Int.natAbs b)).filter (fun d1 => ¬ (P ∣ d1) ∧ P ^ h * d1 ≤ x + Int.natAbs b)).image g := by
      intro d hd hne
      have hc0 : cSlice b (lam0Of x) (BOf x) k h i J d ≠ 0 := by
        intro h0; apply hne; rw [h0, zero_mul, zero_mul]
      have hex : ExactPow P h d := by
        unfold cSlice at hc0
        split_ifs at hc0 with hc
        · exact hc.1
        · exact absurd rfl hc0
      have hd' := Finset.mem_Icc.mp hd
      refine Finset.mem_image.mpr ⟨d / P ^ h, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ?_, ?_, ?_⟩,
        Nat.mul_div_cancel' hex.1⟩
      · exact ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hex.1) hPhpos, (Nat.div_le_self _ _).trans hd'.2⟩
      · exact (exactPow_iff_div hPpr.pos hex.1).mp hex
      · rw [Nat.mul_div_cancel' hex.1]; exact hd'.2
    have hsub_img : ((Finset.Icc 1 (x + Int.natAbs b)).filter
        (fun d1 => ¬ (P ∣ d1) ∧ P ^ h * d1 ≤ x + Int.natAbs b)).image g ⊆
        Finset.Icc 1 (x + Int.natAbs b) := by
      intro d hd
      obtain ⟨d1, hd1, rfl⟩ := Finset.mem_image.mp hd
      have h1 := Finset.mem_filter.mp hd1
      have h2 := Finset.mem_Icc.mp h1.1
      exact Finset.mem_Icc.mpr ⟨Nat.mul_pos hPhpos h2.1, h1.2.2⟩
    have hsum1 :
        (∑ d ∈ Finset.Icc 1 (x + Int.natAbs b),
          cSlice b (lam0Of x) (BOf x) k h i J d * Sbe b (a * d) * (piLam lam η b x (a * d) : ℝ)) =
        ∑ d1 ∈ (Finset.Icc 1 (x + Int.natAbs b)).filter
            (fun d1 => ¬ (P ∣ d1) ∧ P ^ h * d1 ≤ x + Int.natAbs b),
          cStar false (lam0Of x) b' (BOf x) k i J d1 * Sbe b' (a * d1) *
            (piLam lam η b x (P ^ h * (a * d1)) : ℝ) := by
      rw [← Finset.sum_subset hsub_img (fun d hd hnot => by
        by_contra hne; exact hnot (hsupp_d d hd hne)),
        Finset.sum_image (fun u _ v _ huv => Nat.eq_of_mul_eq_mul_left hPhpos huv)]
      refine Finset.sum_congr rfl fun d1 hd1 => ?_
      have hndvd : ¬ (P ∣ d1) := (Finset.mem_filter.mp hd1).2.1
      have hndvd_ad1 : ¬ (P ∣ a * d1) := fun hP_ad =>
        hndvd ((hcop_a.symm).dvd_of_dvd_mul_left hP_ad)
      rw [show a * (P ^ h * d1) = P ^ h * (a * d1) by ring,
        cSlice_mul_pow_eq hb hlam0 hP_lam0 (BOf x) k h i J hndvd,
        Sbe_mul_pow_eq hb hbe hh hndvd_ad1]
    rw [hsum1]
    have hsum2 :
        (∑ d1 ∈ (Finset.Icc 1 (x + Int.natAbs b)).filter
            (fun d1 => ¬ (P ∣ d1) ∧ P ^ h * d1 ≤ x + Int.natAbs b),
          cStar false (lam0Of x) b' (BOf x) k i J d1 * Sbe b' (a * d1) *
            (piLam lam η b x (P ^ h * (a * d1)) : ℝ)) =
        ∑ d1 ∈ Finset.Icc 1 (x + Int.natAbs b),
          cStar false (lam0Of x) b' (BOf x) k i J d1 * Sbe b' (a * d1) *
            (piLam lam η b x (P ^ h * (a * d1)) : ℝ) := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun d1 hd1 hnot => ?_
      by_cases hP1 : P ∣ d1
      · have hcs0 : cStar false (lam0Of x) b' (BOf x) k i J d1 = 0 := by
          unfold cStar
          rw [ite_eq_right_of_eq_false _ _ (eq_false (fun hc => by
            have hcop := hc.2
            rw [Int.natAbs_mul, Int.natAbs_natCast, Nat.coprime_mul_iff_right] at hcop
            exact (hPpr.coprime_iff_not_dvd.mp hcop.2.symm) hP1))]
        rw [hcs0, zero_mul, zero_mul]
      · have hgt : x + Int.natAbs b < P ^ h * d1 := by
          by_contra hle; apply hnot; exact Finset.mem_filter.mpr ⟨hd1, hP1, by omega⟩
        have hpi0 : piLam lam η b x (P ^ h * (a * d1)) = 0 := by
          unfold piLam
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro q _ hq
          have hq2 : 2 ≤ q := hq.1.two_le
          have hle_b : -(Int.natAbs b : ℝ) ≤ (b : ℝ) := by
            have := neg_abs_le (b : ℝ)
            rwa [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast] at this
          have hle1 : ((P ^ h * (a * d1) * q : ℕ) : ℝ) ≤ (x : ℝ) + (Int.natAbs b : ℝ) := by
            linarith [hq.2.2.1]
          have hle2 : P ^ h * (a * d1) * q ≤ x + Int.natAbs b := by exact_mod_cast hle1
          have hbig : P ^ h * d1 ≤ P ^ h * (a * d1) * q := by
            calc P ^ h * d1 ≤ P ^ h * (a * d1) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left d1 ha1)
              _ ≤ P ^ h * (a * d1) * q := Nat.le_mul_of_pos_right _ (by omega)
          omega
        rw [hpi0, Nat.cast_zero, mul_zero]
    rw [hsum2]
    refine Finset.sum_congr rfl fun d1 hd1 => ?_
    have had1 : 1 ≤ a * d1 := Nat.mul_pos ha1 (Finset.mem_Icc.mp hd1).1
    rw [piLam_mul_pow_eq hb had1 hP_xlam, Finset.mul_sum]
    rfl
  calc (∑ a ∈ AJ (lam0Of x) b J, ∑ d ∈ Finset.Icc 1 (x + Int.natAbs b),
          cSlice b (lam0Of x) (BOf x) k h i J d * Sbe b (a * d) * (piLam lam η b x (a * d) : ℝ))
      = ∑ a ∈ AJ (lam0Of x) b J, ∑ d1 ∈ Finset.Icc 1 (x + Int.natAbs b),
          ∑ m ∈ Finset.range (x + Int.natAbs b + 1),
            TmSlice lam η b x h (cStar false (lam0Of x) b' (BOf x) k i J) a m d1 :=
        Finset.sum_congr rfl hinner
    _ = ∑ a ∈ AJ (lam0Of x) b J, ∑ m ∈ Finset.range (x + Int.natAbs b + 1),
          ∑ d1 ∈ Finset.Icc 1 (x + Int.natAbs b),
            TmSlice lam η b x h (cStar false (lam0Of x) b' (BOf x) k i J) a m d1 :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

lemma TmSlice_spec {lam η : ℝ} {b : ℤ} {x h : ℕ} {cs : ℕ → ℝ} {a m d1 : ℕ}
    (ha : 1 ≤ a) (hd1 : 1 ≤ d1) (hT : TmSlice lam η b x h cs a m d1 ≠ 0) :
    QcSlice lam η b x h (m / Pplus m) (Pplus m) ∧ a ∣ m ∧ m / Pplus m = a * d1 ∧
      cLam lam x cs (m / a) = cs d1 := by
  unfold TmSlice at hT
  by_cases hc : a * d1 ∣ m ∧ QcSlice lam η b x h (a * d1) (m / (a * d1))
  · obtain ⟨hdv, hQ⟩ := hc
    set q := m / (a * d1) with hq
    have had0 : a * d1 ≠ 0 := by positivity
    have hm : m = a * d1 * q := (Nat.mul_div_cancel' hdv).symm
    have hqp : q.Prime := hQ.1
    have hPq : Pplus m = q := by rw [hm]; exact Pplus_mul_prime _ _ had0 hqp hQ.2.2.2.2
    have he : m / Pplus m = a * d1 := by rw [hPq, hm]; exact Nat.mul_div_cancel _ hqp.pos
    refine ⟨by rw [he, hPq]; exact hQ, ⟨d1 * q, by rw [hm]; ring⟩, he, ?_⟩
    have hma : m / a = d1 * q := by rw [hm, mul_assoc]; exact Nat.mul_div_cancel_left _ ha
    have hd0 : d1 ≠ 0 := by omega
    have hPd : Pplus d1 ≤ q :=
      le_trans (Pplus_le_of_dvd d1 (a * d1) had0 (dvd_mul_left d1 a)) hQ.2.2.2.2
    have hPdq : Pplus (d1 * q) = q := Pplus_mul_prime d1 q hd0 hqp hPd
    unfold cLam
    rw [hma, hPdq, ite_eq_left_of_eq_true _ _ (eq_true hQ.2.2.2.1), Nat.mul_div_cancel _ hqp.pos]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hc), mul_zero] at hT
    exact absurd rfl hT

lemma sum_TmSlice_le (lam η : ℝ) (b : ℤ) (x h : ℕ) (cs : ℕ → ℝ) (hcs : ∀ d, 0 ≤ cs d)
    (a m : ℕ) (ha : 1 ≤ a) :
    ∑ d1 ∈ Finset.Icc 1 (x + Int.natAbs b), TmSlice lam η b x h cs a m d1 ≤
      if QcSlice lam η b x h (m / Pplus m) (Pplus m) then
        (if a ∣ m then cLam lam x cs (m / a) else 0) * Sbe (b * (Pb b : ℤ)) (m / Pplus m) else 0 := by
  have hR0 : 0 ≤ (if QcSlice lam η b x h (m / Pplus m) (Pplus m) then
        (if a ∣ m then cLam lam x cs (m / a) else 0) * Sbe (b * (Pb b : ℤ)) (m / Pplus m) else 0) := by
    split_ifs
    · exact mul_nonneg (cLam_nonneg _ _ _ hcs _) (Sbe_nonneg _ _)
    · simp
    · exact le_refl _
  set d0 := m / Pplus m / a with hd0
  have hsingle : ∑ d1 ∈ Finset.Icc 1 (x + Int.natAbs b), TmSlice lam η b x h cs a m d1 =
      if d0 ∈ Finset.Icc 1 (x + Int.natAbs b) then TmSlice lam η b x h cs a m d0 else 0 := by
    split_ifs with hmem
    · apply Finset.sum_eq_single_of_mem d0 hmem
      intro d1 hd1 hne
      by_contra hT
      obtain ⟨-, -, he, -⟩ := TmSlice_spec ha (Finset.mem_Icc.mp hd1).1 hT
      apply hne
      rw [hd0, he]; exact (Nat.mul_div_cancel_left d1 ha).symm
    · apply Finset.sum_eq_zero
      intro d1 hd1
      by_contra hT
      obtain ⟨-, -, he, -⟩ := TmSlice_spec ha (Finset.mem_Icc.mp hd1).1 hT
      apply hmem
      rw [hd0, he, Nat.mul_div_cancel_left d1 ha]; exact hd1
  rw [hsingle]
  by_cases hmem : d0 ∈ Finset.Icc 1 (x + Int.natAbs b)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hmem)]
    by_cases hT : TmSlice lam η b x h cs a m d0 = 0
    · rw [hT]; exact hR0
    · obtain ⟨hQ, ham, he, hc⟩ := TmSlice_spec ha (Finset.mem_Icc.mp hmem).1 hT
      rw [ite_eq_left_of_eq_true _ _ (eq_true hQ), ite_eq_left_of_eq_true _ _ (eq_true ham), hc]
      unfold TmSlice
      rw [← he]
      have : (if m / Pplus m ∣ m ∧ QcSlice lam η b x h (m / Pplus m) (m / (m / Pplus m)) then (1 : ℝ) else 0)
          ≤ 1 := by split_ifs <;> norm_num
      have h0 : 0 ≤ cs d0 * Sbe (b * (Pb b : ℤ)) (m / Pplus m) := mul_nonneg (hcs _) (Sbe_nonneg _ _)
      nlinarith
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hmem)]; exact hR0

/-- Step 2 (`slice_A2U`): exact upper bound `MSlice ≤ SSlice` with zero error for `flat = false`! -/
theorem slice_A2U {lam η : ℝ} {b : ℤ} (hb : b ≠ 0) (hbe : Even b) {x k h i : ℕ}
    (hk : 1 ≤ k) (hh : 1 ≤ h) (hlam0 : 1 ≤ lam0Of x)
    (hP_lam0 : (Pb b : ℝ) ≤ Real.exp (lam0Of x))
    (hb'_xlam : (Int.natAbs (b * (Pb b : ℤ)) : ℝ) < (x : ℝ) ^ lam)
    (hx1 : 1 ≤ (x : ℝ) ^ lam) (hM : MarksBelow lam (lam0Of x) x (BOf x)) :
    MSlice lam η b x k h i ≤ SSlice η b x h i := by
  set P : ℕ := Pb b
  set b' : ℤ := b * (P : ℤ)
  have hP_le_b' : (P : ℝ) ≤ (Int.natAbs b' : ℝ) := by
    have : P ≤ Int.natAbs b' := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.le_mul_of_pos_left P (Int.natAbs_pos.mpr hb)
    exact_mod_cast this
  have hP_xlam : (P : ℝ) < (x : ℝ) ^ lam := lt_of_le_of_lt hP_le_b' hb'_xlam
  rw [MSlice_eq hb hbe hh (by linarith) hP_lam0 hP_xlam]
  unfold SSlice sliceMset
  rw [Finset.sum_filter]
  refine Finset.sum_le_sum fun m _ => ?_
  have hFn : (∑ J ∈ chains k (BOf x), ∑ a ∈ AJ (lam0Of x) b' J,
      ∑ d1 ∈ Finset.Icc 1 (x + Int.natAbs b),
        TmSlice lam η b x h (cStar false (lam0Of x) b' (BOf x) k i J) a m d1) ≤
      if QcSlice lam η b x h (m / Pplus m) (Pplus m) then
        Sbe b' (m / Pplus m) * Wfun false lam (lam0Of x) b' (BOf x) k i x m else 0 := by
    have hT := fun J a (ha : a ∈ AJ (lam0Of x) b' J) =>
      sum_TmSlice_le lam η b x h (cStar false (lam0Of x) b' (BOf x) k i J)
        (fun d => cStar_nonneg _ _ _ _ _ _ _ d) a m (AJ_pos ha)
    by_cases hQ : QcSlice lam η b x h (m / Pplus m) (Pplus m)
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hQ)]
      unfold Wfun
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun J _ => ?_
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_le_sum fun a ha => ?_
      refine le_trans (hT J a ha) (le_of_eq ?_)
      rw [ite_eq_left_of_eq_true _ _ (eq_true hQ)]; split_ifs <;> ring
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hQ)]
      refine Finset.sum_nonpos fun J _ => Finset.sum_nonpos fun a ha => ?_
      refine le_trans (hT J a ha) (le_of_eq ?_)
      rw [ite_eq_right_of_eq_false _ _ (eq_false hQ)]
  refine le_trans hFn ?_
  have hRHS0 : 0 ≤ (if η * (x : ℝ) ≤ ((P ^ h * m : ℕ) : ℝ) + (b : ℝ) ∧
      ((P ^ h * m : ℕ) : ℝ) + (b : ℝ) ≤ (x : ℝ) ∧ ArithmeticFunction.cardFactors m = i + 1
      then Sbe b' m else 0) := by
    split_ifs
    · exact Sbe_nonneg _ _
    · exact le_rfl
  by_cases hQ : QcSlice lam η b x h (m / Pplus m) (Pplus m)
  swap
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hQ)]; exact hRHS0
  rw [ite_eq_left_of_eq_true _ _ (eq_true hQ)]
  set W := Wfun false lam (lam0Of x) b' (BOf x) k i x m
  by_cases hWz : W = 0
  · rw [hWz, mul_zero]; exact hRHS0
  obtain ⟨hq, hI1, hI2, hqlam, -⟩ := hQ
  obtain ⟨hqm, hm0⟩ := Pplus_prime_dvd m hq
  have hmul : (m / Pplus m) * Pplus m = m := Nat.div_mul_cancel hqm
  rw [hmul] at hI1 hI2
  have hΩ := (Wfun_spec false lam (lam0Of x) b' (BOf x) k i x m hm0 hk (by linarith) hx1 hM hWz).1
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hI1, hI2, hΩ⟩)]
  have hW1 : W ≤ 1 := Wfun_le_one false lam (lam0Of x) b' (BOf x) k i x m hk (mul_Pb_ne_zero hb) hlam0 hx1 hM
  have hqb' : ¬ (Pplus m ∣ Int.natAbs b') := by
    intro hd
    have hle : Pplus m ≤ Int.natAbs b' := Nat.le_of_dvd (Int.natAbs_pos.mpr (mul_Pb_ne_zero hb)) hd
    have hleR : (Pplus m : ℝ) ≤ (Int.natAbs b' : ℝ) := by exact_mod_cast hle
    linarith
  have hcop : Nat.Coprime (m / Pplus m) (Int.natAbs b') → Nat.Coprime m (Int.natAbs b') := by
    intro hc
    rw [← hmul]
    exact Nat.coprime_mul_iff_left.mpr ⟨hc, hq.coprime_iff_not_dvd.mpr hqb'⟩
  have hSm : Sbe b' (m / Pplus m) ≤ Sbe b' m :=
    Sbe_le b' (m / Pplus m) m hm0 ⟨Pplus m, hmul.symm⟩ hcop
  exact le_trans (mul_le_of_le_one_right (Sbe_nonneg _ _) hW1) hSm

/-! ### 7. Step 4 (`slice_A5`): Selberg-Delange evaluation of `SSlice` -/

lemma SSlice_eq_SX_sub {η : ℝ} (hη : 0 < η) (hη4 : η ≤ 1 / 4) {b : ℤ} (hb : b ≠ 0)
    {x h i : ℕ} (hηx : (Int.natAbs b : ℝ) + 2 * (Pb b : ℝ) ^ h ≤ η * (x : ℝ)) :
    SSlice η b x h i = Sb (b * (Pb b : ℤ)) *
      (SX false (b * (Pb b : ℤ)) (i + 1) (((x : ℝ) - (b : ℝ)) / (Pb b : ℝ) ^ h) -
       SX false (b * (Pb b : ℤ)) (i + 1)
         (((Nat.ceil ((η * (x : ℝ) - (b : ℝ)) / (Pb b : ℝ) ^ h) - 1 : ℕ) : ℝ))) := by
  set P : ℕ := Pb b
  set b' : ℤ := b * (P : ℤ)
  have hPpos : 0 < P := (Pb_spec hb).1.pos
  have hPhpos : (0 : ℝ) < (P : ℝ) ^ h := pow_pos (by exact_mod_cast hPpos) h
  have hPh1 : (1 : ℝ) ≤ (P : ℝ) ^ h := one_le_pow₀ (by exact_mod_cast hPpos)
  have hb_le : (b : ℝ) ≤ (Int.natAbs b : ℝ) := by
    have := le_abs_self (b : ℝ)
    rwa [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast] at this
  have hb_ge : -(Int.natAbs b : ℝ) ≤ (b : ℝ) := by
    have := neg_abs_le (b : ℝ)
    rwa [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast] at this
  have hlo_ge2 : 2 ≤ (η * (x : ℝ) - (b : ℝ)) / (P : ℝ) ^ h := by
    rw [le_div_iff₀ hPhpos]; linarith
  set a : ℕ := Nat.ceil ((η * (x : ℝ) - (b : ℝ)) / (P : ℝ) ^ h) - 1 with hadef
  set c : ℕ := Nat.floor (((x : ℝ) - (b : ℝ)) / (P : ℝ) ^ h) with hcdef
  have hc1 : 1 ≤ Nat.ceil ((η * (x : ℝ) - (b : ℝ)) / (P : ℝ) ^ h) :=
    Nat.one_le_iff_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.ceil_pos.mpr (by linarith)))
  have hab : a ≤ c := by
    apply Nat.le_floor
    have h1 : ((Nat.ceil ((η * (x : ℝ) - (b : ℝ)) / (P : ℝ) ^ h) : ℕ) : ℝ) <
        (η * (x : ℝ) - (b : ℝ)) / (P : ℝ) ^ h + 1 := Nat.ceil_lt_add_one (by linarith)
    have h2 : ((a : ℕ) : ℝ) = ((Nat.ceil ((η * (x : ℝ) - (b : ℝ)) / (P : ℝ) ^ h) : ℕ) : ℝ) - 1 := by
      rw [hadef, Nat.cast_sub hc1]; simp
    have h3 : (η * (x : ℝ) - (b : ℝ)) / (P : ℝ) ^ h ≤ ((x : ℝ) - (b : ℝ)) / (P : ℝ) ^ h :=
      div_le_div_of_nonneg_right (by nlinarith) hPhpos.le
    linarith
  have hset : sliceMset η b x h i =
      (Ioc a c).filter (fun m => ArithmeticFunction.cardFactors m = i + 1) := by
    ext m
    simp only [sliceMset, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc, Nat.cast_mul,
      Nat.cast_pow]
    constructor
    · rintro ⟨_, h1, h2, h3⟩
      refine ⟨⟨?_, Nat.le_floor ?_⟩, h3⟩
      · have hle : (η * (x : ℝ) - (b : ℝ)) / (P : ℝ) ^ h ≤ (m : ℝ) := by
          rw [div_le_iff₀ hPhpos]; linarith
        have := Nat.ceil_le.mpr hle
        omega
      · rw [le_div_iff₀ hPhpos]; linarith
    · rintro ⟨⟨h1, h2⟩, h3⟩
      have h4 : Nat.ceil ((η * (x : ℝ) - (b : ℝ)) / (P : ℝ) ^ h) ≤ m := by omega
      have h5 : (m : ℝ) ≤ ((x : ℝ) - (b : ℝ)) / (P : ℝ) ^ h :=
        (Nat.le_floor_iff (div_nonneg (by nlinarith) hPhpos.le)).mp h2
      have h6 : (η * (x : ℝ) - (b : ℝ)) / (P : ℝ) ^ h ≤ (m : ℝ) := Nat.ceil_le.mp h4
      have hlo' : η * (x : ℝ) ≤ (P : ℝ) ^ h * (m : ℝ) + (b : ℝ) := by
        rw [div_le_iff₀ hPhpos] at h6; linarith
      have hhi' : (P : ℝ) ^ h * (m : ℝ) + (b : ℝ) ≤ (x : ℝ) := by
        rw [le_div_iff₀ hPhpos] at h5; linarith
      refine ⟨?_, hlo', hhi', h3⟩
      have hm_le : (m : ℝ) ≤ (P : ℝ) ^ h * (m : ℝ) := le_mul_of_one_le_left (Nat.cast_nonneg m) hPh1
      have h7 : (m : ℝ) ≤ ((x + Int.natAbs b : ℕ) : ℝ) := by push_cast; linarith
      have h8 : m ≤ x + Int.natAbs b := by exact_mod_cast h7
      omega
  unfold SSlice
  rw [hset, Finset.sum_filter]
  have hIcc : ∀ K : ℕ, Icc 1 K = Ioc 0 K := by
    intro K; ext m; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  unfold SX
  rw [Nat.floor_natCast, ← hcdef, hIcc, hIcc]
  have hcons := Finset.sum_Ioc_consecutive
    (fun m => if ArithmeticFunction.cardFactors m = i + 1 then wSD false b' m else 0)
    (Nat.zero_le a) hab
  rw [← hcons, add_sub_cancel_left, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  split_ifs
  · have := rSel_eq false b' m
    unfold rSel at this
    simpa only [Bool.false_eq_true, ↓reduceIte] using this
  · simp

lemma tendsto_id_div_log : Tendsto (fun x : ℕ => (x : ℝ) / Real.log (x : ℝ)) atTop atTop := by
  have h1 := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).bound one_pos
  have h2 := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  rw [Filter.tendsto_atTop]
  intro M
  have hev := ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (h1.and (eventually_ge_atTop (3 : ℝ)))).and (h2.eventually (eventually_ge_atTop M))
  filter_upwards [hev] with x ⟨⟨ho, hx3r⟩, hxM⟩
  simp only [Function.comp] at hxM
  have hxpos : 0 < (x : ℝ) := by linarith only [hx3r]
  have hLpos : 0 < Real.log (x : ℝ) := Real.log_pos (by linarith only [hx3r])
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hLpos.le,
    abs_of_nonneg (Real.rpow_nonneg hxpos.le _), one_mul] at ho
  rw [le_div_iff₀ hLpos]
  have hsplit : (x : ℝ) = (x : ℝ) ^ (1 / 2 : ℝ) * (x : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hxpos]; norm_num
  by_cases hM0 : 0 ≤ M
  · have hmul := mul_le_mul hxM ho hLpos.le (Real.rpow_nonneg hxpos.le _)
    linarith only [hmul, hsplit]
  · have hnp : M * Real.log (x : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hM0) hLpos.le
    linarith only [hnp, hxpos]

set_option maxHeartbeats 1200000 in
lemma slice_A5_endpoint {b : ℤ} (hb : b ≠ 0) (hbe : Even b) {η ε Hc : ℝ}
    (hη : 0 < η) (_hη4 : η ≤ 1 / 4) (hε : 0 < ε) (_hHc : 0 ≤ Hc)
    {K1 C X0 Q' τ ℓ C_h B_abs Mv : ℝ} (hK1 : 1 ≤ K1) (hC : 0 < C)
    (_hQ' : R_of b < Q') (hQ'0 : 0 < Q') (hQg : Q' ≤ (R_of b + (R_of b + (pR (R_of b) : ℝ)) / 2) / 2)
    (hQq : Q' ≤ Rq false (R_of b)) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1 / 4) (hRQ : R_of b ≤ Q' * (1 - 2 * τ))
    (hℓdef : ℓ = Real.log (2 / η)) (hlog2_le_ℓ : Real.log 2 ≤ ℓ)
    (hChdef : C_h = Hc * Real.log (Pb b : ℝ)) (_hBabs_pos : 0 < B_abs) (_hMv0 : 0 < Mv)
    (hEul : (∀ ξ : ℝ, 0 ≤ ξ → ξ ≤ Rq false (R_of b) →
        Tendsto (fun y => GpSel false (b * (Pb b : ℤ)) ξ y) atTop
          (nhds (Glim false (b * (Pb b : ℤ)) ξ)) ∧
        1 / K1 ≤ Afun false (b * (Pb b : ℤ)) ξ ∧ Afun false (b * (Pb b : ℤ)) ξ ≤ K1) ∧
      ∀ ξ ξ' : ℝ, 0 ≤ ξ → ξ ≤ Rq false (R_of b) → 0 ≤ ξ' → ξ' ≤ Rq false (R_of b) →
        |Afun false (b * (Pb b : ℤ)) ξ - Afun false (b * (Pb b : ℤ)) ξ'| ≤ K1 * |ξ - ξ'|)
    (hSD : ∀ X : ℝ, X0 ≤ X → ∀ b0 : ℤ, b0 ≠ 0 → (Int.natAbs b0 : ℝ) ≤ X ^ 2 →
      ∀ (flat : Bool) (r : ℕ),
        (flat = false → (∀ p : ℕ, Nat.Prime p → (p : ℝ) ≤ R_of b → (p : ℤ) ∣ b0) ∧
          (r : ℝ) ≤ (R_of b + (R_of b + (pR (R_of b) : ℝ)) / 2) / 2 *
            (Real.log (Real.log X) - KcSatheShift.sb b0)) →
        (flat = true → (r : ℝ) ≤ (R_of b + (R_of b + 1)) / 2 *
          (Real.log (Real.log X) - KcSatheShift.sb b0)) →
        ∃ G : ℝ, Tendsto (fun y => GpSel flat b0 ((r : ℝ) / (Real.log (Real.log X) - KcSatheShift.sb b0)) y)
            atTop (nhds G) ∧
          |SX flat b0 (r + 1 + varpi b0) X - mainX b0 r X *
            (Real.exp (KcSatheShift.sb b0 * ((r : ℝ) / (Real.log (Real.log X) - KcSatheShift.sb b0))) *
              G / Real.Gamma (1 + (r : ℝ) / (Real.log (Real.log X) - KcSatheShift.sb b0)))| ≤
          C * mainX b0 r X * ((r : ℝ) + 1) / (Real.log (Real.log X) - KcSatheShift.sb b0) ^ 2)
    {x h i : ℕ} (hx4 : 4 ≤ x) (hbox : InSliceBox b Hc x h i)
    (hL21 : 1 ≤ Real.log (Real.log (x : ℝ)))
    (hsτ : KcSatheShift.sb (b * (Pb b : ℤ)) ≤ τ * Real.log (Real.log (x : ℝ)))
    (hL_4ℓ : 4 * ℓ / τ ≤ Real.log (x : ℝ))
    (hL_12R : 12 * R_of b * ℓ ≤ Real.log (x : ℝ))
    (hL_16K : 16 * K1 * (8 + 18 * R_of b) * ℓ / ε ≤ Real.log (x : ℝ))
    (hL2_256 : 256 * C * (R_of b + 1) / ε ≤ Real.log (Real.log (x : ℝ)))
    (hMv_4Ch : 4 * C_h / τ ≤ Mv) (hMv_12R : 12 * R_of b * C_h ≤ Mv)
    (hMv_16K : 16 * K1 * (8 + 18 * R_of b) * C_h / ε ≤ Mv)
    (hMv_L2 : Mv * Real.sqrt (Real.log (Real.log (x : ℝ))) ≤ Real.log (x : ℝ))
    (hxh_8K : 8 * K1 * B_abs / ε ≤ (x : ℝ) / (Pb b : ℝ) ^ h)
    {X c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hX0 : X0 ≤ X)
    (hb'X2 : (Int.natAbs (b * (Pb b : ℤ)) : ℝ) ≤ X ^ 2) (hXp : 0 < X)
    (hXlo : η / 2 ≤ X / ((x : ℝ) / (Pb b : ℝ) ^ h))
    (hXhi : X / ((x : ℝ) / (Pb b : ℝ) ^ h) ≤ 2)
    (hXc : |X / ((x : ℝ) / (Pb b : ℝ) ^ h) - c| ≤ B_abs / ((x : ℝ) / (Pb b : ℝ) ^ h)) :
    |Sb (b * (Pb b : ℤ)) * SX false (b * (Pb b : ℤ)) (i + 1) X -
        c * Afun false (b * (Pb b : ℤ)) ((i : ℝ) / mb (b * (Pb b : ℤ)) x) *
          (HL (b * (Pb b : ℤ)) x i / (Pb b : ℝ) ^ h)| ≤
      (ε / 2) * (HL (b * (Pb b : ℤ)) x i / (Pb b : ℝ) ^ h) := by
  set P : ℕ := Pb b with hPdef
  set b' : ℤ := b * (P : ℤ) with hb'def
  have hb' : b' ≠ 0 := mul_Pb_ne_zero hb
  have hbe' : Even b' := mul_Pb_even hbe
  have hP1 : 1 ≤ P := (Pb_spec hb).1.one_le
  have hPpos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP1
  have hPhpos : (0 : ℝ) < (P : ℝ) ^ h := pow_pos hPpos h
  set R : ℝ := R_of b with hRdef
  have hR : 0 < R := R_of_pos b
  have hRC : RCond false b' R := RCond_mul_Pb hb hbe
  set L := Real.log (x : ℝ) with hLdef
  set L2 := Real.log L with hL2def
  set s := KcSatheShift.sb b' with hsdef
  have hx0 : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hL0 : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < x by omega))
  have hs0 : 0 ≤ s := sb_nonneg b'
  set xh : ℝ := (x : ℝ) / (P : ℝ) ^ h with hxhdef
  have hxh_pos : 0 < xh := div_pos hx0 hPhpos
  have hmb : mb b' x = L2 - s := rfl
  have hm0 : 0 < L2 - s := by
    have h1 : τ * L2 ≤ (1 / 4) * L2 := mul_le_mul_of_nonneg_right hτ1 (by linarith only [hL21])
    linarith only [hL21, hsτ, h1]
  have hrR : (i : ℝ) ≤ R * L2 := hbox.2.2.2.2
  set α : ℝ := (i : ℝ) / mb b' x with hαdef
  have hα0 : 0 ≤ α := by rw [hαdef, hmb]; exact div_nonneg (Nat.cast_nonneg i) hm0.le
  have hαQ : α ≤ Q' := by
    rw [hαdef, hmb, div_le_iff₀ hm0]
    have h1 : (1 - 2 * τ) * L2 ≤ L2 - s := by
      have : 0 ≤ τ * L2 := mul_nonneg hτ0.le (by linarith only [hL21])
      linarith only [hsτ, this]
    have h2 : R * L2 ≤ Q' * (1 - 2 * τ) * L2 := mul_le_mul_of_nonneg_right hRQ (by linarith only [hL21])
    have h3 : Q' * ((1 - 2 * τ) * L2) ≤ Q' * (L2 - s) := mul_le_mul_of_nonneg_left h1 hQ'0.le
    have e : Q' * (1 - 2 * τ) * L2 = Q' * ((1 - 2 * τ) * L2) := by ring
    linarith only [hrR, h2, h3, e]
  set A := Afun false b' α with hAdef
  have hHLh0 : 0 ≤ HL b' x i / (P : ℝ) ^ h := by
    refine div_nonneg ?_ hPhpos.le
    unfold HL Hstar
    refine mul_nonneg (div_nonneg ?_ (by positivity)) hL0.le
    exact mul_nonneg (mul_nonneg (Sb_nonneg b') hx0.le) (by rw [hmb]; exact pow_nonneg hm0.le i)
  have hK0 : 0 < K1 := by linarith only [hK1]
  have hhlogP : (h : ℝ) * Real.log (P : ℝ) ≤ C_h * Real.sqrt L2 := by
    rw [hChdef]
    calc (h : ℝ) * Real.log (P : ℝ)
        ≤ (Hc * Real.sqrt L2) * Real.log (P : ℝ) :=
          mul_le_mul_of_nonneg_right hbox.2.2.1 (Real.log_nonneg (by exact_mod_cast hP1))
      _ = Hc * Real.log (P : ℝ) * Real.sqrt L2 := by ring
  set P1 := X / xh with hP1def
  have hP0 : 0 < P1 := div_pos hXp hxh_pos
  set u := Real.log P1 with hudef
  have hu_abs : |u| ≤ ℓ := by
    rw [abs_le]
    constructor
    · rw [hudef, hℓdef, ← Real.log_inv]
      have : (2 / η)⁻¹ = η / 2 := by field_simp
      rw [this]
      exact Real.log_le_log (by positivity) hXlo
    · exact le_trans (Real.log_le_log hP0 hXhi) hlog2_le_ℓ
  set v := (u - (h : ℝ) * Real.log (P : ℝ)) / L with hvdef
  have hv_abs : |v| ≤ ℓ / L + C_h * Real.sqrt L2 / L := by
    rw [hvdef, abs_div, abs_of_pos hL0, ← add_div]
    refine div_le_div_of_nonneg_right ?_ hL0.le
    have h1 : |u - (h : ℝ) * Real.log (P : ℝ)| ≤ |u| + |(h : ℝ) * Real.log (P : ℝ)| := abs_sub _ _
    rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg h) (Real.log_nonneg (by exact_mod_cast hP1)))] at h1
    linarith only [h1, hu_abs, hhlogP]
  have hℓ1 : ℓ / L ≤ τ / 4 := by
    rw [div_le_iff₀ hL0]
    have := (div_le_iff₀ hτ0).mp hL_4ℓ
    linarith only [this]
  have hCh1 : C_h * Real.sqrt L2 / L ≤ τ / 4 := by
    rw [div_le_iff₀ hL0]
    have h2 := (div_le_iff₀ hτ0).mp hMv_4Ch
    have h3 := mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg L2)
    have h4 : Mv * τ * Real.sqrt L2 = τ * (Mv * Real.sqrt L2) := by ring
    have h5 := mul_le_mul_of_nonneg_left hMv_L2 hτ0.le
    linarith only [h3, h4, h5]
  have hℓ2 : 3 * R * (ℓ / L) ≤ 1 / 4 := by
    rw [← mul_div_assoc, div_le_iff₀ hL0]; linarith only [hL_12R]
  have hCh2 : 3 * R * (C_h * Real.sqrt L2 / L) ≤ 1 / 4 := by
    rw [← mul_div_assoc, div_le_iff₀ hL0]
    have h2 := mul_le_mul_of_nonneg_right hMv_12R (Real.sqrt_nonneg L2)
    linarith only [h2, hMv_L2]
  have hℓ3 : K1 * (8 + 18 * R) * (ℓ / L) ≤ ε / 16 := by
    have h' := (div_le_iff₀ hε).mp hL_16K
    rw [← mul_div_assoc, div_le_iff₀ hL0]; linarith only [h']
  have hCh3 : K1 * (8 + 18 * R) * (C_h * Real.sqrt L2 / L) ≤ ε / 16 := by
    rw [← mul_div_assoc, div_le_iff₀ hL0]
    have h2 := (div_le_iff₀ hε).mp hMv_16K
    have h3 := mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg L2)
    have h4 : Mv * ε * Real.sqrt L2 = ε * (Mv * Real.sqrt L2) := by ring
    have h5 := mul_le_mul_of_nonneg_left hMv_L2 hε.le
    linarith only [h3, h4, h5]
  have hv_τ : |v| ≤ τ / 2 := by linarith only [hv_abs, hℓ1, hCh1]
  have hRv : 3 * R * |v| ≤ 1 / 2 := by
    have h1 := mul_le_mul_of_nonneg_left hv_abs (show 0 ≤ 3 * R by linarith only [hR])
    linarith only [h1, hℓ2, hCh2]
  obtain ⟨hmX1, _, hρc, _, hρ8, hαX, hEbd⟩ :=
    ratio_est_two_sided (L2 := L2) (s := s) (v := v) (P1 := P1) (R := R) (τ := τ) (c := c)
      (δ0 := B_abs / xh) i hL21 hτ0.le hτ1 hs0 hsτ hv_τ hR hRv hrR hP0 hXhi hXc
  have hXeq : X = xh * P1 := by rw [hP1def]; field_simp
  have hLX : Real.log X = L * (1 + v) := by
    rw [hXeq, hxhdef, Real.log_mul (div_pos hx0 hPhpos).ne' hP0.ne',
      Real.log_div hx0.ne' hPhpos.ne', Real.log_pow, hvdef, ← hLdef, ← hudef]
    field_simp; ring
  have h1v : 0 < 1 + v := by
    have h1 := (abs_le.mp hv_τ).1
    linarith only [h1, hτ1]
  have hLLX : Real.log (Real.log X) = L2 + Real.log (1 + v) := by
    rw [hLX, Real.log_mul hL0.ne' h1v.ne']
  set mX := L2 + Real.log (1 + v) - s with hmXdef
  have hmXe : Real.log (Real.log X) - KcSatheShift.sb b' = mX := by rw [hLLX]
  have hmXp : 0 < mX := by
    have : 0 < (1 - 2 * τ) * L2 := mul_pos (by linarith only [hτ1]) (by linarith only [hL21])
    linarith only [hmX1, this]
  have hrX : (i : ℝ) ≤ Q' * mX := by
    have h2 : R * L2 ≤ Q' * (1 - 2 * τ) * L2 := mul_le_mul_of_nonneg_right hRQ (by linarith only [hL21])
    have h3 : Q' * ((1 - 2 * τ) * L2) ≤ Q' * mX := mul_le_mul_of_nonneg_left hmX1 hQ'0.le
    have e : Q' * (1 - 2 * τ) * L2 = Q' * ((1 - 2 * τ) * L2) := by ring
    linarith only [hrR, h2, h3, e]
  have hcondF : false = false → (∀ p : ℕ, Nat.Prime p → (p : ℝ) ≤ R → (p : ℤ) ∣ b') ∧
      (i : ℝ) ≤ (R + (R + (pR R : ℝ)) / 2) / 2 * (Real.log (Real.log X) - KcSatheShift.sb b') := by
    intro _
    exact ⟨RCond_dvd hRC, by rw [hmXe]; exact hrX.trans (mul_le_mul_of_nonneg_right hQg hmXp.le)⟩
  have hcondT : false = true →
      (i : ℝ) ≤ (R + (R + 1)) / 2 * (Real.log (Real.log X) - KcSatheShift.sb b') := fun h => by cases h
  obtain ⟨G, hG1, hG2⟩ := hSD X hX0 b' hb' hb'X2 false i hcondF hcondT
  rw [hmXe] at hG1 hG2
  rw [varpi_eq_zero_of_even hbe', add_zero] at hG2
  set αX : ℝ := (i : ℝ) / mX with hαXdef
  have hαX0 : 0 ≤ αX := div_nonneg (Nat.cast_nonneg i) hmXp.le
  have hαXQ : αX ≤ Q' := by rw [hαXdef, div_le_iff₀ hmXp]; exact hrX
  obtain ⟨hT, hAXlo, hAXhi⟩ := hEul.1 αX hαX0 (hαXQ.trans hQq)
  have hGeq : G = Glim false b' αX := tendsto_nhds_unique hG1 hT
  have hAX : Real.exp (KcSatheShift.sb b' * αX) * G / Real.Gamma (1 + αX) = Afun false b' αX := by
    rw [hGeq]; rfl
  rw [hAX] at hG2
  have hLip := hEul.2 αX α hαX0 (hαXQ.trans hQq) hα0 (hαQ.trans hQq)
  have hαd : |αX - α| ≤ 6 * R * |v| := by rw [hαXdef, hαdef, hmb]; exact hαX
  have hLip' : |Afun false b' αX - A| ≤ K1 * (6 * R * |v|) :=
    hLip.trans (mul_le_mul_of_nonneg_left hαd hK0.le)
  have hmain : Sb b' * mainX b' i X =
      (P1 * (1 / (1 + v)) * (mX / (L2 - s)) ^ i) * (HL b' x i / (P : ℝ) ^ h) := by
    unfold mainX HL Hstar
    rw [hmXe, hLX, hmb, div_pow, ← hLdef, hXeq, hxhdef]
    have hLne : L ≠ 0 := hL0.ne'
    have hvne : 1 + v ≠ 0 := h1v.ne'
    have hmne : (L2 - s) ^ i ≠ 0 := pow_ne_zero _ hm0.ne'
    have hPhne : (P : ℝ) ^ h ≠ 0 := hPhpos.ne'
    field_simp
  have hSDf : |SX false b' (i + 1) X - mainX b' i X * Afun false b' αX| ≤
      C * mainX b' i X * (((i : ℝ) + 1) / mX ^ 2) := by
    rw [← mul_div_assoc]; exact hG2
  have hcore := perX_core (Sst := Sb b') (A := A) (c := c) (Sb_nonneg b') hHLh0
    (le_trans (by positivity) hAXlo) hAXhi hc0 hc1 hmain hSDf hρc hLip' hK0.le (by positivity)
  refine hcore.trans (mul_le_mul_of_nonneg_right ?_ hHLh0)
  have e1 : K1 * (B_abs / xh) ≤ ε / 8 := by
    have h' := (div_le_iff₀ hε).mp hxh_8K
    rw [← mul_div_assoc, div_le_iff₀ hxh_pos]; linarith only [h']
  have e2 : K1 * ((8 + 12 * R) * |v|) + K1 * (6 * R * |v|) ≤ ε / 8 := by
    have h' := mul_le_mul_of_nonneg_left hv_abs (by positivity : (0 : ℝ) ≤ K1 * (8 + 18 * R))
    have e : K1 * ((8 + 12 * R) * |v|) + K1 * (6 * R * |v|) = K1 * (8 + 18 * R) * |v| := by ring
    rw [e]; linarith only [h', hℓ3, hCh3]
  have e3 : C * (P1 * (1 / (1 + v)) * (mX / (L2 - s)) ^ i) * (((i : ℝ) + 1) / mX ^ 2) ≤ ε / 8 := by
    have h1 : C * (P1 * (1 / (1 + v)) * (mX / (L2 - s)) ^ i) ≤ C * 8 :=
      mul_le_mul_of_nonneg_left hρ8 hC.le
    have h2 : C * (P1 * (1 / (1 + v)) * (mX / (L2 - s)) ^ i) * (((i : ℝ) + 1) / mX ^ 2) ≤
        C * 8 * (4 * (R + 1) / L2) := mul_le_mul h1 hEbd (by positivity) (by positivity)
    have h3 : C * 8 * (4 * (R + 1) / L2) ≤ ε / 8 := by
      have h' := (div_le_iff₀ hε).mp hL2_256
      rw [← mul_div_assoc, div_le_iff₀ (by linarith only [hL21])]; linarith only [h']
    linarith only [h2, h3]
  have e4 : K1 * (B_abs / xh + (8 + 12 * R) * |v|) =
      K1 * (B_abs / xh) + K1 * ((8 + 12 * R) * |v|) := by ring
  rw [e4]; linarith only [e1, e2, e3, hε]

set_option maxHeartbeats 800000 in
theorem slice_A5 (b : ℤ) (hb : b ≠ 0) (hbe : Even b) (Hc : ℝ) (hHc : 0 ≤ Hc)
    (η : ℝ) (hη : 0 < η) (hη4 : η ≤ 1 / 4) (ε : ℝ) (hε : 0 < ε) :
    ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x →
    ∀ h i : ℕ, InSliceBox b Hc x h i →
      |SSlice η b x h i -
          (1 - η) * Afun false (b * (Pb b : ℤ)) ((i : ℝ) / mb (b * (Pb b : ℤ)) x) *
            (HL (b * (Pb b : ℤ)) x i / (Pb b : ℝ) ^ h)| ≤
        ε * (HL (b * (Pb b : ℤ)) x i / (Pb b : ℝ) ^ h) := by
  set P : ℕ := Pb b with hPdef
  set b' : ℤ := b * (P : ℤ) with hb'def
  have hb' : b' ≠ 0 := mul_Pb_ne_zero hb
  have hP1 : 1 ≤ P := (Pb_spec hb).1.one_le
  have hPpos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP1
  set R : ℝ := R_of b with hRdef
  have hR : 0 < R := R_of_pos b
  have hRC : RCond false b' R := RCond_mul_Pb hb hbe
  obtain ⟨K1, hK1, hE'⟩ := KcSatheShift.blkEuler_proof R hR
  obtain ⟨C, hC, X0, hSD⟩ := SD_apply R hR
  have hpR := lt_pR R
  set Q' : ℝ := min (R + 1 / 2) (R + ((pR R : ℝ) - R) / 4) with hQ'def
  have hQ' : R < Q' := lt_min (by linarith only) (by linarith only [hpR])
  have hQ'0 : 0 < Q' := by linarith only [hR, hQ']
  have hQg : Q' ≤ (R + (R + (pR R : ℝ)) / 2) / 2 := by
    have := min_le_right (R + 1 / 2) (R + ((pR R : ℝ) - R) / 4); linarith only [this]
  have hQq : Q' ≤ Rq false R := by
    simp only [Rq, Bool.false_eq_true, ↓reduceIte]
    have := min_le_right (R + 1 / 2) (R + ((pR R : ℝ) - R) / 4)
    linarith only [this, hpR]
  set τ : ℝ := min (1 / 4) ((Q' - R) / (2 * Q')) with hτdef
  have hτ0 : 0 < τ := lt_min (by norm_num) (div_pos (by linarith only [hQ']) (by linarith only [hQ'0]))
  have hτ1 : τ ≤ 1 / 4 := min_le_left _ _
  have hτ2 : τ ≤ (Q' - R) / (2 * Q') := min_le_right _ _
  have hRQ : R ≤ Q' * (1 - 2 * τ) := by
    have h1 := mul_le_mul_of_nonneg_left hτ2 (show 0 ≤ 2 * Q' by linarith only [hQ'0])
    rw [mul_div_cancel₀ _ (by positivity)] at h1
    linarith only [h1]
  set ℓ : ℝ := Real.log (2 / η) with hℓdef
  have hlog2_le_ℓ : Real.log 2 ≤ ℓ :=
    Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hη]; linarith only [hη, hη4])
  set C_h : ℝ := Hc * Real.log (P : ℝ) with hChdef
  set B_abs : ℝ := (Int.natAbs b : ℝ) + 2 with hBabs
  have hBabs_pos : 0 < B_abs := by positivity
  set Λ : ℝ := max 1 (max (4 * ℓ / τ) (max (12 * R * ℓ) (16 * K1 * (8 + 18 * R) * ℓ / ε)))
  set Λ2 : ℝ := max 1 (256 * C * (R + 1) / ε)
  set Mv : ℝ := max (4 * C_h / τ) (max (12 * R * C_h) (16 * K1 * (8 + 18 * R) * C_h / ε)) + 1
  have hMv0 : 0 < Mv := by
    have hCh0 : 0 ≤ C_h := mul_nonneg hHc (Real.log_nonneg (by exact_mod_cast hP1))
    have h1 : 0 ≤ 4 * C_h / τ := div_nonneg (by linarith only [hCh0]) hτ0.le
    have h2 := le_max_left (4 * C_h / τ) (max (12 * R * C_h) (16 * K1 * (8 + 18 * R) * C_h / ε))
    linarith only [h1, h2]
  obtain ⟨x1, hx1⟩ := sb_small b' τ hτ0
  obtain ⟨x2, hx2⟩ := ev_log_ge Λ
  obtain ⟨x3, hx3⟩ := ev_log2_ge Λ2
  obtain ⟨x4, hx4⟩ := ev_logpow_small 1 (1 / Mv) (by positivity)
  obtain ⟨x5, hx5⟩ := ev_Ph_le_rpow P hP1 Hc 1 hHc one_pos
  set Nc : ℝ := max 4 (max (8 * K1 * B_abs / ε)
    (max (2 * (|X0| + B_abs + 2) / η) (max (4 * B_abs / η) (4 * ((Int.natAbs b' : ℝ) + 1) / η ^ 2))))
  obtain ⟨x6, hx6⟩ := eventually_atTop.mp (tendsto_id_div_log.eventually (eventually_ge_atTop Nc))
  obtain ⟨x7, hx7⟩ := ev_log_ge 2
  refine ⟨max (max (max x1 x2) (max x3 x4)) (max (max x5 x6) (max x7 4)), ?_⟩
  intro x hx h i hbox
  have hx1' : x1 ≤ x := by omega
  have hx2' : x2 ≤ x := by omega
  have hx3' : x3 ≤ x := by omega
  have hx4' : x4 ≤ x := by omega
  have hx5' : x5 ≤ x := by omega
  have hx6' : x6 ≤ x := by omega
  have hx4_nat : 4 ≤ x := by omega
  obtain ⟨hL21, hsτ⟩ := hx1 x hx1'
  have hLΛ : Λ ≤ Real.log (x : ℝ) := hx2 x hx2'
  have hL2Λ : Λ2 ≤ Real.log (Real.log (x : ℝ)) := hx3 x hx3'
  obtain ⟨_, hL2_le⟩ := hx4 x hx4'
  obtain ⟨_, hPh_L_fn⟩ := hx5 x hx5'
  have hxdivN : Nc ≤ (x : ℝ) / Real.log (x : ℝ) := hx6 x hx6'
  have hx0 : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hPhpos : 0 < (P : ℝ) ^ h := pow_pos hPpos h
  have hPh1 : (1 : ℝ) ≤ (P : ℝ) ^ h := one_le_pow₀ (by exact_mod_cast hP1)
  have hPhL : (P : ℝ) ^ h ≤ Real.log (x : ℝ) := by
    have h1 := hPh_L_fn h hbox.2.2.1; rwa [Real.rpow_one] at h1
  set xh : ℝ := (x : ℝ) / (P : ℝ) ^ h with hxhdef
  have hxh_ge_N : Nc ≤ xh :=
    hxdivN.trans (div_le_div_of_nonneg_left hx0.le hPhpos hPhL)
  have hxh_pos : 0 < xh := div_pos hx0 hPhpos
  have hL2_sqrt : Real.sqrt (Real.log (Real.log (x : ℝ))) ≤ Real.log (Real.log (x : ℝ)) := by
    have h1 := Real.sqrt_le_sqrt (show Real.log (Real.log (x : ℝ)) ≤ Real.log (Real.log (x : ℝ)) ^ 2
      by nlinarith only [hL21])
    rwa [Real.sqrt_sq (by linarith only [hL21])] at h1
  have hMv_L2 : Mv * Real.sqrt (Real.log (Real.log (x : ℝ))) ≤ Real.log (x : ℝ) := by
    rw [pow_one] at hL2_le
    have h1 : Mv * Real.log (Real.log (x : ℝ)) ≤ Real.log (x : ℝ) := by
      have h2 := mul_le_mul_of_nonneg_left hL2_le hMv0.le
      rw [show Mv * (1 / Mv * Real.log (x : ℝ)) = Real.log (x : ℝ) by field_simp] at h2
      exact h2
    exact (mul_le_mul_of_nonneg_left hL2_sqrt hMv0.le).trans h1
  have hL_4ℓ : 4 * ℓ / τ ≤ Real.log (x : ℝ) :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hLΛ
  have hL_12R : 12 * R * ℓ ≤ Real.log (x : ℝ) :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hLΛ
  have hL_16K : 16 * K1 * (8 + 18 * R) * ℓ / ε ≤ Real.log (x : ℝ) :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hLΛ
  have hL2_256 : 256 * C * (R + 1) / ε ≤ Real.log (Real.log (x : ℝ)) :=
    le_trans (le_max_right _ _) hL2Λ
  have hMv_4Ch : 4 * C_h / τ ≤ Mv := by
    have := le_max_left (4 * C_h / τ) (max (12 * R * C_h) (16 * K1 * (8 + 18 * R) * C_h / ε))
    linarith only [this]
  have hMv_12R : 12 * R * C_h ≤ Mv := by
    have := le_trans (le_max_left _ _) (le_max_right (4 * C_h / τ)
      (max (12 * R * C_h) (16 * K1 * (8 + 18 * R) * C_h / ε)))
    linarith only [this]
  have hMv_16K : 16 * K1 * (8 + 18 * R) * C_h / ε ≤ Mv := by
    have := le_trans (le_max_right _ _) (le_max_right (4 * C_h / τ)
      (max (12 * R * C_h) (16 * K1 * (8 + 18 * R) * C_h / ε)))
    linarith only [this]
  have hxh_8K : 8 * K1 * B_abs / ε ≤ xh :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hxh_ge_N
  have hN1 : 2 * (|X0| + B_abs + 2) / η ≤ xh :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hxh_ge_N
  have hN2 : 4 * B_abs / η ≤ xh :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans
      (le_max_right _ _) (le_max_right _ _)))) hxh_ge_N
  have hN3 : 4 * ((Int.natAbs b' : ℝ) + 1) / η ^ 2 ≤ xh :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans
      (le_max_right _ _) (le_max_right _ _)))) hxh_ge_N
  rw [div_le_iff₀ hη] at hN1 hN2
  rw [div_le_iff₀ (by positivity)] at hN3
  have hxh_ge4 : 4 ≤ xh := le_trans (le_max_left _ _) hxh_ge_N
  have hb_abs : |(b : ℝ)| = (Int.natAbs b : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hb_le : (b : ℝ) ≤ (Int.natAbs b : ℝ) := by linarith only [(abs_le.mp hb_abs.le).2]
  have hb_ge : -(Int.natAbs b : ℝ) ≤ (b : ℝ) := by linarith only [(abs_le.mp hb_abs.le).1]
  have hηx_big : (Int.natAbs b : ℝ) + 2 * (P : ℝ) ^ h ≤ η * (x : ℝ) := by
    have h1 : B_abs ≤ η * xh := by linarith only [hN2, hBabs_pos]
    have h2 : B_abs * (P : ℝ) ^ h ≤ η * (x : ℝ) := by
      have := mul_le_mul_of_nonneg_right h1 hPhpos.le
      rw [hxhdef, mul_div_assoc', div_mul_cancel₀ _ hPhpos.ne'] at this
      exact this
    have h3 : (Int.natAbs b : ℝ) + 2 * (P : ℝ) ^ h ≤ B_abs * (P : ℝ) ^ h := by
      rw [hBabs]; nlinarith only [hPh1, Nat.cast_nonneg (α := ℝ) (Int.natAbs b)]
    linarith only [h2, h3]
  have hsq : ∀ X : ℝ, η * xh / 2 ≤ X → (Int.natAbs b' : ℝ) ≤ X ^ 2 := by
    intro X hX
    have h1 := pow_le_pow_left₀ (by positivity) hX 2
    have h2 : (η * xh / 2) ^ 2 = (xh * η ^ 2) * xh / 4 := by ring
    have h3 : 4 * ((Int.natAbs b' : ℝ) + 1) * xh ≤ (xh * η ^ 2) * xh :=
      mul_le_mul_of_nonneg_right hN3 hxh_pos.le
    nlinarith only [h1, h2, h3, hxh_ge4, Nat.cast_nonneg (α := ℝ) (Int.natAbs b')]
  set X1 : ℝ := ((x : ℝ) - (b : ℝ)) / (P : ℝ) ^ h with hX1def
  set a : ℕ := Nat.ceil ((η * (x : ℝ) - (b : ℝ)) / (P : ℝ) ^ h) - 1 with hadef
  set X0_pt : ℝ := (a : ℝ) with hX0pt
  have hlo_ge2 : 2 ≤ (η * (x : ℝ) - (b : ℝ)) / (P : ℝ) ^ h := by
    rw [le_div_iff₀ hPhpos]; linarith only [hηx_big, hb_le]
  have hc1 : 1 ≤ Nat.ceil ((η * (x : ℝ) - (b : ℝ)) / (P : ℝ) ^ h) :=
    Nat.one_le_iff_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.ceil_pos.mpr (by linarith only [hlo_ge2])))
  have hacast : X0_pt = ((Nat.ceil ((η * (x : ℝ) - (b : ℝ)) / (P : ℝ) ^ h) : ℕ) : ℝ) - 1 := by
    rw [hX0pt, hadef, Nat.cast_sub hc1]; simp
  have ha1 : X0_pt ≤ (η * (x : ℝ) - (b : ℝ)) / (P : ℝ) ^ h := by
    have := Nat.ceil_lt_add_one (by linarith only [hlo_ge2] : 0 ≤ (η * (x : ℝ) - (b : ℝ)) / (P : ℝ) ^ h)
    linarith only [hacast, this]
  have ha2 : (η * (x : ℝ) - (b : ℝ)) / (P : ℝ) ^ h - 1 ≤ X0_pt := by
    have := Nat.le_ceil ((η * (x : ℝ) - (b : ℝ)) / (P : ℝ) ^ h)
    linarith only [hacast, this]
  have hb_div : |(b : ℝ)| / (P : ℝ) ^ h ≤ (Int.natAbs b : ℝ) := by
    rw [hb_abs]; exact div_le_self (Nat.cast_nonneg _) hPh1
  have hb_div_le : (b : ℝ) / (P : ℝ) ^ h ≤ (Int.natAbs b : ℝ) :=
    (div_le_div_of_nonneg_right hb_le hPhpos.le).trans (div_le_self (Nat.cast_nonneg _) hPh1)
  have hb_div_ge : -(Int.natAbs b : ℝ) ≤ (b : ℝ) / (P : ℝ) ^ h := by
    have h1 : -(Int.natAbs b : ℝ) ≤ -(Int.natAbs b : ℝ) / (P : ℝ) ^ h := by
      rw [neg_div]; exact neg_le_neg (div_le_self (Nat.cast_nonneg _) hPh1)
    exact h1.trans (div_le_div_of_nonneg_right hb_ge hPhpos.le)
  have hηxh_eq : (η * (x : ℝ) - (b : ℝ)) / (P : ℝ) ^ h = η * xh - (b : ℝ) / (P : ℝ) ^ h := by
    rw [hxhdef]; ring
  have hX1_eq : X1 = xh - (b : ℝ) / (P : ℝ) ^ h := by rw [hX1def, hxhdef]; ring
  have hX0_lo : η * xh / 2 ≤ X0_pt := by linarith only [ha2, hηxh_eq, hb_div_le, hN2, hBabs]
  have hX1_lo : η * xh / 2 ≤ X1 := by
    have h1 : η * xh ≤ xh := mul_le_of_le_one_left hxh_pos.le (by linarith only [hη4])
    linarith only [hX1_eq, hb_div_le, hN2, hBabs, h1]
  have hX0_X0 : X0 ≤ X0_pt := by
    have h1 := le_abs_self X0
    linarith only [h1, hN1, hX0_lo, hBabs_pos]
  have hX1_X0 : X0 ≤ X1 := by
    have h1 := le_abs_self X0
    linarith only [h1, hN1, hX1_lo, hBabs_pos]
  have hX1_hi : X1 / xh ≤ 2 := by
    rw [div_le_iff₀ hxh_pos]
    have h1 : η * xh ≤ xh := mul_le_of_le_one_left hxh_pos.le (by linarith only [hη4])
    linarith only [hX1_eq, hb_div_ge, hN2, hBabs, h1]
  have hX0_hi : X0_pt / xh ≤ 2 := by
    rw [div_le_iff₀ hxh_pos]
    have h1 : η * xh ≤ xh := mul_le_of_le_one_left hxh_pos.le (by linarith only [hη4])
    linarith only [ha1, hηxh_eq, hb_div_ge, hN2, hBabs, h1]
  have hX1_c : |X1 / xh - 1| ≤ B_abs / xh := by
    have heq : X1 / xh - 1 = -((b : ℝ) / (P : ℝ) ^ h) / xh := by
      rw [hX1def, hxhdef]; field_simp [hPhpos.ne', hx0.ne']; ring
    rw [heq, abs_div, abs_neg, abs_div, abs_of_pos hxh_pos, abs_of_pos hPhpos]
    exact div_le_div_of_nonneg_right (by linarith only [hb_div, hBabs]) hxh_pos.le
  have hX0_c : |X0_pt / xh - η| ≤ B_abs / xh := by
    have heq : X0_pt / xh - η = (X0_pt - η * xh) / xh := by field_simp [hxh_pos.ne']
    rw [heq, abs_div, abs_of_pos hxh_pos]
    refine div_le_div_of_nonneg_right ?_ hxh_pos.le
    have h2 : |(b : ℝ) / (P : ℝ) ^ h| ≤ (Int.natAbs b : ℝ) := by
      rw [abs_div, abs_of_pos hPhpos]; exact hb_div
    have h2' := abs_le.mp h2
    rw [abs_le]; constructor <;> linarith only [ha1, ha2, hηxh_eq, h2'.1, h2'.2, hBabs]
  have hX1_pos : 0 < X1 := by
    have h1 : 0 < η * xh / 2 := by positivity
    linarith only [h1, hX1_lo]
  have hX0_pos : 0 < X0_pt := by
    have h1 : 0 < η * xh / 2 := by positivity
    linarith only [h1, hX0_lo]
  have hX1_lo' : η / 2 ≤ X1 / xh := by
    rw [le_div_iff₀ hxh_pos]; linarith only [hX1_lo]
  have hX0_lo' : η / 2 ≤ X0_pt / xh := by
    rw [le_div_iff₀ hxh_pos]; linarith only [hX0_lo]
  have hk1 := slice_A5_endpoint hb hbe hη hη4 hε hHc hK1 hC hQ' hQ'0 hQg hQq hτ0 hτ1 hRQ hℓdef
    hlog2_le_ℓ hChdef hBabs_pos hMv0 (hE' false b' hb' hRC) hSD hx4_nat hbox hL21 hsτ
    hL_4ℓ hL_12R hL_16K hL2_256 hMv_4Ch hMv_12R hMv_16K hMv_L2 hxh_8K
    zero_le_one le_rfl hX1_X0 (hsq X1 hX1_lo) hX1_pos hX1_lo' hX1_hi hX1_c
  have hk0 := slice_A5_endpoint hb hbe hη hη4 hε hHc hK1 hC hQ' hQ'0 hQg hQq hτ0 hτ1 hRQ hℓdef
    hlog2_le_ℓ hChdef hBabs_pos hMv0 (hE' false b' hb' hRC) hSD hx4_nat hbox hL21 hsτ
    hL_4ℓ hL_12R hL_16K hL2_256 hMv_4Ch hMv_12R hMv_16K hMv_L2 hxh_8K
    hη.le (by linarith only [hη4]) hX0_X0 (hsq X0_pt hX0_lo) hX0_pos hX0_lo' hX0_hi hX0_c
  rw [SSlice_eq_SX_sub hη hη4 hb hηx_big, mul_sub]
  have heq_sub :
      Sb b' * SX false b' (i + 1) X1 - Sb b' * SX false b' (i + 1) X0_pt -
        (1 - η) * Afun false b' ((i : ℝ) / mb b' x) * (HL b' x i / (P : ℝ) ^ h) =
      (Sb b' * SX false b' (i + 1) X1 - 1 * Afun false b' ((i : ℝ) / mb b' x) * (HL b' x i / (P : ℝ) ^ h)) -
      (Sb b' * SX false b' (i + 1) X0_pt - η * Afun false b' ((i : ℝ) / mb b' x) * (HL b' x i / (P : ℝ) ^ h)) := by
    ring
  rw [heq_sub]
  exact (abs_sub _ _).trans (by linarith only [hk1, hk0])

end

end KcBeyondPbClt.MainPeak
