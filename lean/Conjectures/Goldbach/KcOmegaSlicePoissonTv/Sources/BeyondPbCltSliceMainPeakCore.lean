import Mathlib
import Conjectures.Goldbach.KcOmegaSlicePoissonTv.Sources.SatheShiftEuler
import Conjectures.Goldbach.KcOmegaSlicePoissonTv.Sources.SatheShiftProp1110A1
import Conjectures.Goldbach.KcOmegaSlicePoissonTv.Sources.SatheShiftProp1110A2U
import Conjectures.Goldbach.KcOmegaSlicePoissonTv.Sources.SatheShiftProp118Defs
import Conjectures.Goldbach.KcOmegaSlicePoissonTv.Sources.SatheShiftProp118

-- Source: KcOmegaBeyondPbClt.SliceMainPeakCore by whyself.
section
namespace KcBeyondPbClt.MainPeak

noncomputable section

open Finset Filter KcSatheShift KcSatheShift.KOA2U KcSatheShift.KOA5
open scoped BigOperators Classical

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

def ExactPow (P h n : ℕ) : Prop :=
  P ^ h ∣ n ∧ ¬ (P ^ (h + 1) ∣ n)

def slicePset (b : ℤ) (h i x : ℕ) : Finset ℕ :=
  (Finset.range (x + 1)).filter (fun p =>
    Nat.Prime p ∧ ExactPow (Pb b) h (shiftNat b p) ∧
      ArithmeticFunction.cardFactors (shiftNat b p) = h + i + 1)

def cSlice (b : ℤ) (lam0 : ℝ) (B k h i : ℕ) (J : Finset ℕ) (d : ℕ) : ℝ :=
  if ExactPow (Pb b) h d ∧
      ArithmeticFunction.cardFactors (d / Pb b ^ h) + k = i ∧
      Nat.Coprime (d / Pb b ^ h) (Int.natAbs (b * (Pb b : ℤ))) then
    gJ lam0 b B J (d / Pb b ^ h)
  else 0

def WSlice (lam lam0 : ℝ) (b : ℤ) (B k h i x n : ℕ) : ℝ :=
  ∑ J ∈ chains k B, ∑ a ∈ (AJ lam0 b J).filter (fun a => a ∣ n),
    cLam lam x (cSlice b lam0 B k h i J) (n / a)

def MSlice (lam η : ℝ) (b : ℤ) (x k h i : ℕ) : ℝ :=
  ∑ J ∈ chains k (BOf x),
    rhs118 lam η b x (AJ (lam0Of x) b J) (cSlice b (lam0Of x) (BOf x) k h i J)

def sliceMset (η : ℝ) (b : ℤ) (x h i : ℕ) : Finset ℕ :=
  (Finset.range (x + Int.natAbs b + 1)).filter (fun m : ℕ =>
    η * (x : ℝ) ≤ ((Pb b ^ h * m : ℕ) : ℝ) + (b : ℝ) ∧
    ((Pb b ^ h * m : ℕ) : ℝ) + (b : ℝ) ≤ (x : ℝ) ∧
    ArithmeticFunction.cardFactors m = i + 1)

def SSlice (η : ℝ) (b : ℤ) (x h i : ℕ) : ℝ :=
  ∑ m ∈ sliceMset η b x h i, Sbe (b * (Pb b : ℤ)) m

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

lemma sum_lhs_slice (lam η : ℝ) (b : ℤ) (x k h i : ℕ) :
    (∑ p ∈ primesI η x, Real.log (p : ℝ) *
        WSlice lam (lam0Of x) b (BOf x) k h i x (shiftNat b p)) =
      ∑ J ∈ chains k (BOf x), lhs118 lam η b x (AJ (lam0Of x) b J)
        (cSlice b (lam0Of x) (BOf x) k h i J) := by
  unfold WSlice lhs118
  simp only [Finset.mul_sum]
  exact Finset.sum_comm
def QcSlice (lam η : ℝ) (b : ℤ) (x h e q : ℕ) : Prop :=
  Nat.Prime q ∧
  η * (x : ℝ) ≤ ((Pb b ^ h * (e * q) : ℕ) : ℝ) + (b : ℝ) ∧
  ((Pb b ^ h * (e * q) : ℕ) : ℝ) + (b : ℝ) ≤ (x : ℝ) ∧
  (x : ℝ) ^ lam < (q : ℝ) ∧ Pplus e ≤ q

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

end

end KcBeyondPbClt.MainPeak

end
