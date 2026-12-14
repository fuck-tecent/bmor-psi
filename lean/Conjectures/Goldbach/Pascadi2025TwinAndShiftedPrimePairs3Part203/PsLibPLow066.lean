import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsLibPActual061
import Mathlib
import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part011
import Conjectures.Goldbach.WorstNumeratorQuadraticMean.Goldbach19.DyadicBoxes
import Conjectures.Goldbach.Dyadic2kLitHighModulusSingleSmooth
import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsLibPSpectral022
import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsLibPOuter050
import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsLibTDispEnvelope

section PsLibPSieve057Scope

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Goldbach-Proofs contributors, Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Sieve057
-- at 7e36bd86704bf69029636c7bdbcd987c88472e0b. Shared sieve and
-- character estimates are imported only once, from the Wang sieve library.

-- Fixed-residue adaptation of HighRows.
namespace DistributionSieve.High

open Finset TwinSwitch.ETwo
open scoped Classical

noncomputable section

def exactMain (q t m i : ℕ) : ℝ :=
  if (m*i).Coprime (q*t) then (1:ℝ)/((q*t).totient:ℝ) else 0

def rowMain (q t m i : ℕ) : ℝ :=
  if m.Coprime q ∧ i.Coprime q ∧ i.Coprime t then
    (1:ℝ)/((q.totient:ℝ)*t) else 0

def rowKernel (q t m i : ℕ) : ℝ :=
  (if q*t ∣ m*i+2 then 1 else 0) - rowMain q t m i

theorem aux_pos {E e : ℕ} (he : e ∈ aux E) : 0 < e := by
  unfold aux at he
  split_ifs at he with h
  · rw [mem_singleton.mp he]
    decide
  · exact (mem_filter.mp he).2.pos

private theorem sum_rows {N e : ℕ} (he : 0<e) (g : ℕ → ℂ) :
    (∑ v ∈ range e, ∑ i ∈ row N e v, g i) =
      ∑ i ∈ (Ioc N (2*N)).filter (fun i => i.Coprime e), g i := by
  let I := (Ioc N (2*N)).filter (fun i => i.Coprime e)
  have hEq (v : ℕ) : row N e v = I.filter (fun i => i % e = v) := by
    simp [row,I,filter_filter]
  simp_rw [hEq]
  exact sum_fiberwise_of_maps_to
    (fun i (_hi : i ∈ I) => mem_range.mpr (Nat.mod_lt i he)) g

theorem sum_count_rows {N e q m : ℕ} {T : Finset ℕ} {β : ℕ → ℂ} {F : ℕ → ℝ}
    (he : 0<e) :
    (∑ v ∈ range e, count N T β F e q v m) =
      ∑ i ∈ (Ioc N (2*N)).filter (fun i => i.Coprime e), ∑ t ∈ inner T e,
        (F i:ℂ)*β t*(if q*t ∣ m*i+2 then 1 else 0) := by
  unfold count
  rw [sum_rows he]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro t _
  split_ifs <;> simp

theorem sum_center_rows {N e q m : ℕ} {T : Finset ℕ} {β : ℕ → ℂ} {F : ℕ → ℝ}
    (he : 0<e) :
    (∑ v ∈ range e, center N T β F e q v m) =
      ∑ i ∈ (Ioc N (2*N)).filter (fun i => i.Coprime e), ∑ t ∈ inner T e,
        (F i:ℂ)*β t*(rowMain q t m i:ℂ) := by
  unfold center
  by_cases hm : m.Coprime q
  · simp only [ite_eq_left hm]
    have heq (v : ℕ) : expected N T β F e q v =
        ∑ i ∈ row N e v, (if i.Coprime q then link T β F e i else 0)/(q.totient:ℂ) := by
      rw [expected, Finset.sum_div, Finset.sum_filter]
      apply sum_congr rfl
      intro i _
      by_cases hi : i.Coprime q
      · simp only [ite_eq_left hi]
      · simp [hi]
    simp_rw [heq]
    rw [sum_rows he]
    apply sum_congr rfl
    intro i _
    by_cases hi : i.Coprime q
    · rw [ite_eq_left hi,link,Finset.sum_div]
      apply sum_congr rfl
      intro t _
      unfold rowMain
      by_cases ht : i.Coprime t
      · rw [ite_eq_left ht,ite_eq_left (⟨hm,hi,ht⟩ : m.Coprime q ∧ i.Coprime q ∧ i.Coprime t)]
        push_cast
        ring
      · rw [ite_eq_right ht,ite_eq_right (fun h : m.Coprime q ∧ i.Coprime q ∧ i.Coprime t => ht h.2.2)]
        simp
    · rw [ite_eq_right hi,zero_div]
      symm
      exact sum_eq_zero fun t _ => by simp [rowMain,hi]
  · simp only [ite_eq_right hm,sum_const_zero]
    symm
    refine sum_eq_zero fun i _ => sum_eq_zero fun t _ => ?_
    simp [rowMain,hm]

theorem sum_centered_rows {N e q m : ℕ} {T : Finset ℕ} {β : ℕ → ℂ} {F : ℕ → ℝ}
    (he : 0<e) :
    (∑ v ∈ range e, (count N T β F e q v m - center N T β F e q v m)) =
      ∑ i ∈ (Ioc N (2*N)).filter (fun i => i.Coprime e), ∑ t ∈ inner T e,
        (F i:ℂ)*β t*(rowKernel q t m i:ℂ) := by
  rw [sum_sub_distrib,sum_count_rows he,sum_center_rows he,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro t _
  unfold rowKernel
  rw [Complex.ofReal_sub, mul_sub]
  by_cases h : q*t ∣ m*i+2 <;> simp [h]

theorem coprime_conditions_iff {e q t i : ℕ} (he : e.Prime) :
    (q.Coprime e ∧ i.Coprime e ∧ t.Coprime e) ↔ ¬e ∣ q*t*i := by
  calc
    _ ↔ (¬e ∣ q) ∧ (¬e ∣ i) ∧ (¬e ∣ t) :=
      and_congr (Nat.coprime_comm.trans he.coprime_iff_not_dvd)
        (and_congr (Nat.coprime_comm.trans he.coprime_iff_not_dvd)
          (Nat.coprime_comm.trans he.coprime_iff_not_dvd))
    _ ↔ _ := by simp only [he.dvd_mul]; tauto

end
end DistributionSieve.High

end PsLibPSieve057Scope

section PsLibPPrime045Scope

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Goldbach-Proofs contributors, Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Prime045
-- at 7e36bd86704bf69029636c7bdbcd987c88472e0b. Shared sieve and
-- character estimates are imported only once, from the Wang sieve library.

-- Fixed-residue adaptation of PrimeHB, PrimeSW, PrimeInput.
section SourcePrimeHB

namespace Pascal.Prime

open ArithmeticFunction Finset
open WnqmGoldbach19.HeathBrown WnqmGoldbach19.Boxes

noncomputable section

abbrev Arith := ArithmeticFunction ℝ

def sift (P : ℕ) (f : Arith) : Arith :=
  ⟨fun n => if n.Coprime P then f n else 0, by simp⟩

@[simp]
theorem sift_apply (P : ℕ) (f : Arith) (n : ℕ) :
    sift P f n = if n.Coprime P then f n else 0 := rfl

theorem sift_mul (P : ℕ) (f g : Arith) : sift P (f*g) = sift P f * sift P g := by
  ext n
  simp only [sift_apply, ArithmeticFunction.mul_apply]
  by_cases hn : n.Coprime P
  · rw [ite_eq_left hn]
    refine sum_congr rfl fun d hd => ?_
    have he := (Nat.mem_divisorsAntidiagonal.mp hd).1
    have hp : (d.1*d.2).Coprime P := by rwa [he]
    obtain ⟨h₁, h₂⟩ := Nat.coprime_mul_iff_left.mp hp
    change f d.1 * g d.2 = sift P f d.1 * sift P g d.2
    rw [sift_apply, sift_apply, ite_eq_left h₁, ite_eq_left h₂]
  · rw [ite_eq_right hn]
    symm
    apply sum_eq_zero
    intro d hd
    have he := (Nat.mem_divisorsAntidiagonal.mp hd).1
    by_cases h₁ : d.1.Coprime P
    · have h₂ : ¬ d.2.Coprime P := fun hd2 => hn (he ▸ h₁.mul_left hd2)
      simp [h₂]
    · simp [h₁]

def siftHom (P : ℕ) : Arith →* Arith where
  toFun := sift P
  map_one' := by
    ext n
    by_cases h : n = 1 <;> simp [h]
  map_mul' := sift_mul P

abbrev Slot (j : ℕ) := Unit ⊕ (Fin j ⊕ Fin (j-1))

def smoothSlot {j : ℕ} : Slot j → Prop
  | .inl _ => True
  | .inr (.inl _) => False
  | .inr (.inr _) => True

def hbAtom (T j : ℕ) : Slot j → Arith :=
  Sum.elim (fun _ => log) (Sum.elim (fun _ => truncatedMoebius T) (fun _ => zeta))

theorem hbAtom_prod (T j : ℕ) :
    (∏ i : Slot j, hbAtom T j i) =
      truncatedMoebius T ^ j * (zeta : Arith) ^ (j-1) * log := by
  simp [hbAtom, Fintype.prod_sum_type, mul_comm]

def hbBox (H T P j : ℕ) (b : Slot j → Fin (depth H)) : Arith :=
  ∏ i : Slot j, band (sift P (hbAtom T j i)) (b i).val

private theorem dyadic_cover {H n : ℕ} (hn : n ≤ H) (f : Arith) :
    (∑ b : Fin (depth H), band f b.val) n = f n := by
  let a : Fin (depth H) := ⟨Nat.log 2 n, Nat.lt_succ_of_le (Nat.log_mono_right hn)⟩
  rw [sum_apply, sum_eq_single a]
  · change (if Nat.log 2 n = a.val then f n else 0) = f n
    exact ite_eq_left rfl
  · intro b _ hb
    exact ite_eq_right (fun h => hb (Fin.ext h.symm))
  · exact fun h => (h (mem_univ a)).elim

private theorem mul_congr_on {H : ℕ} {f f' g g' : Arith}
    (hf : ∀ n ≤ H, f n = f' n) (hg : ∀ n ≤ H, g n = g' n) :
    ∀ n ≤ H, (f*g) n = (f'*g') n := by
  intro n hn
  simp only [ArithmeticFunction.mul_apply]
  refine sum_congr rfl fun d hd => ?_
  obtain ⟨he, hp⟩ := Nat.mem_divisorsAntidiagonal.mp hd
  have h1 := Nat.le_of_dvd (Nat.pos_of_ne_zero hp) (show d.1 ∣ n from ⟨_, he.symm⟩)
  have h2 := Nat.le_of_dvd (Nat.pos_of_ne_zero hp) (show d.2 ∣ n from ⟨_, by rw [mul_comm, he]⟩)
  rw [hf _ (h1.trans hn), hg _ (h2.trans hn)]

private theorem prod_congr_on {ι : Type*} [DecidableEq ι] {H : ℕ} (s : Finset ι)
    {f g : ι → Arith} (h : ∀ i ∈ s, ∀ n ≤ H, f i n = g i n) :
    ∀ n ≤ H, (∏ i ∈ s, f i) n = (∏ i ∈ s, g i) n := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi]
    exact mul_congr_on (h i (mem_insert_self i s))
      (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem hbBox_sum {H n : ℕ} (T P j : ℕ) (hn : n ≤ H) :
    ∑ b : Slot j → Fin (depth H), hbBox H T P j b n =
      sift P (truncatedMoebius T ^ j * (zeta : Arith) ^ (j-1) * log) n := by
  classical
  rw [← hbAtom_prod, ← show (siftHom P) _ = sift P _ from rfl, map_prod]
  simp only [siftHom, MonoidHom.coe_mk, OneHom.coe_mk]
  unfold hbBox
  rw [← sum_apply, ← Fintype.prod_sum
    (fun (i : Slot j) (b : Fin (depth H)) => band (sift P (hbAtom T j i)) b.val)]
  exact prod_congr_on univ (fun i _ m hm => dyadic_cover hm (sift P (hbAtom T j i))) n hn

 
theorem hbThree_expand {H n : ℕ} (P : ℕ) (hn : n ≤ H) :
    sift P vonMangoldt n =
      ∑ j ∈ Icc 1 3, (-1 : ℝ) ^ (j-1) * (Nat.choose 3 j : ℝ) *
        ∑ b : Slot j → Fin (depth H), hbBox H (Nat.nthRoot 3 H) P j b n := by
  rw [sift_apply, identity _ 3 (hn.trans_lt (Nat.lt_pow_nthRoot_add_one (by decide) H))]
  simp_rw [hbBox_sum (hn := hn), sift_apply]
  by_cases h : n.Coprime P <;> simp [h]

theorem hbBox_card (H j : ℕ) (hj : 1 ≤ j) :
    Fintype.card (Slot j → Fin (depth H)) = depth H ^ (2*j) := by
  simp only [Slot, Fintype.card_fun, Fintype.card_fin, Fintype.card_sum, Fintype.card_unit]
  congr 1
  omega

theorem hbBox_split {H T P j : ℕ} (b : Slot j → Fin (depth H)) (s : Finset (Slot j)) :
    hbBox H T P j b =
      (∏ i ∈ s, band (sift P (hbAtom T j i)) (b i).val) *
      (∏ i ∈ sᶜ, band (sift P (hbAtom T j i)) (b i).val) :=
  (Finset.prod_mul_prod_compl s _).symm

end

end Pascal.Prime

end SourcePrimeHB

section SourcePrimeSW

namespace Pascal.Prime

open ArithmeticFunction Finset Filter
open Goldbach.Dyadic2k.HighModulus
open WnqmGoldbach19.HeathBrown WnqmGoldbach19.Boxes
open scoped Classical

noncomputable section

def primeRoughProduct (H : ℕ) : ℕ := (ablRoughPrimeBound H).factorial

theorem coprime_factorial_primes (n w : ℕ) :
    n.Coprime w.factorial ↔ ∀ p : ℕ, p.Prime → p ∣ n → p ∉ Nat.primesLE w := by
  constructor
  · intro h p hp hd hw
    have hd' := hp.dvd_factorial.mpr (Nat.mem_primesLE.mp hw).1
    exact (hp.not_dvd_one (h.gcd_eq_one ▸ Nat.dvd_gcd hd hd')).elim
  · intro h
    by_contra hn
    obtain ⟨p, hp, h₁, h₂⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
    exact h p hp h₁ (Nat.mem_primesLE.mpr ⟨hp.dvd_factorial.mp h₂, hp⟩)

theorem sift_primeRough (H : ℕ) (f : Arith) (n : ℕ) :
    sift (primeRoughProduct H) f n =
      roughMask (r3Primes H : Set ℕ) n * f n := by
  by_cases hn : n = 0
  · simp [hn]
  have he : n.Coprime (primeRoughProduct H) ↔
      n ≠ 0 ∧ ∀ p : ℕ, p.Prime → p ∣ n → p ∉ (r3Primes H : Set ℕ) := by
    simpa [hn, primeRoughProduct, r3Primes] using coprime_factorial_primes n (ablRoughPrimeBound H)
  simp only [sift_apply, roughMask_apply, he, ite_mul, one_mul, zero_mul]

def hbRawFun {j : ℕ} : Slot j → ℕ → ℝ
  | .inl _ => r3Log
  | .inr (.inl _) => r3Mu
  | .inr (.inr _) => r3U

theorem hbRawFun_kind {j : ℕ} (i : Slot j) : R4Kind (hbRawFun i) := by
  rcases i with i | i
  · exact Or.inr (Or.inr rfl)
  rcases i with i | i
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl rfl

def hbAxisTop {j : ℕ} (T b : ℕ) : Slot j → ℕ
  | .inl _ => 2*2^b-1
  | .inr (.inl _) => min T (2*2^b-1)
  | .inr (.inr _) => 2*2^b-1

theorem hbAxis_eq (H T j b : ℕ) (i : Slot j) (n : ℕ) :
    (band (sift (primeRoughProduct H) (hbAtom T j i)) b n : ℂ) =
      if n ∈ Ioc (2^b-1) (hbAxisTop T b i) then r4RoughCoefficient H (hbRawFun i) n else 0 := by
  by_cases hn : n = 0
  · simp [hn]
  have hlog : Nat.log 2 n = b ↔ 2^b ≤ n ∧ n < 2*2^b := by
    rw [Nat.log_eq_iff (Or.inr ⟨by decide, hn⟩), pow_succ, mul_comm _ 2]
  have hb₀ : 0 < 2^b := Nat.two_pow_pos b
  have hb₁ : 0 < 2*2^b := by positivity
  change ((if Nat.log 2 n = b then sift (primeRoughProduct H) (hbAtom T j i) n else 0 : ℝ) : ℂ) = _
  simp only [hlog, sift_primeRough]
  rcases i with i | i
  · have he : n ∈ Ioc (2^b-1) (hbAxisTop T b (Sum.inl i : Slot j)) ↔
        2^b ≤ n ∧ n < 2*2^b := by
      simp only [hbAxisTop, mem_Ioc]
      omega
    simp only [he]
    simp only [hbAtom, Sum.elim_inl, hbRawFun, r4RoughCoefficient, r3Log]
    split <;> rfl
  rcases i with i | i
  · have he : n ∈ Ioc (2^b-1) (hbAxisTop T b (Sum.inr (Sum.inl i) : Slot j)) ↔
        (2^b ≤ n ∧ n < 2*2^b) ∧ n ≤ T := by
      simp only [hbAxisTop, mem_Ioc, le_min_iff]
      omega
    simp only [he]
    simp only [hbAtom, Sum.elim_inr, Sum.elim_inl, hbRawFun, r4RoughCoefficient,
      r3Mu, truncatedMoebius_apply]
    by_cases h₁ : 2^b ≤ n ∧ n < 2*2^b <;> by_cases h₂ : n ≤ T <;> simp [h₁,h₂]
  · have he : n ∈ Ioc (2^b-1) (hbAxisTop T b (Sum.inr (Sum.inr i) : Slot j)) ↔
        2^b ≤ n ∧ n < 2*2^b := by
      simp only [hbAxisTop, mem_Ioc]
      omega
    simp only [he]
    simp only [hbAtom, Sum.elim_inr, hbRawFun, r4RoughCoefficient, r3U]
    split <;> simp [hn]

theorem hbAxis_convolution (H T j b : ℕ) (i : Slot j) (F : Arith) (Y : ℕ)
    (hF : ∀ n, F n ≠ 0 → n ∈ Ioc 0 Y) :
    (fun n => ((F * band (sift (primeRoughProduct H) (hbAtom T j i)) b) n : ℂ)) =
      ablBoxWeight (Ioc 0 Y) (Ioc (2^b-1) (hbAxisTop T b i))
        (fun x => (F x:ℂ)) (r4RoughCoefficient H (hbRawFun i)) := by
  refine r4_convolution_box (fun _ h => (mem_Ioc.mp h).1)
    (fun _ h => lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp h).1) hF ?_ ?_
  · intro n hn
    by_contra h
    have hz := hbAxis_eq H T j b i n
    rw [ite_eq_right h] at hz
    exact hn (by exact_mod_cast hz)
  · intro n hn
    rw [hbAxis_eq, ite_eq_left hn]

theorem groupedSW_atom (hGRH : Goldbach.GRH) {η : ℝ} (hη : 0 < η) (u G J : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ H : ℕ in atTop,
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      (q:ℝ) ≤ Real.log H ^ u → ∀ (d A X T j b Y : ℕ) (i : Slot j)
      (F : Arith) (_ : ∀ n, F n ≠ 0 → n ∈ Ioc 0 Y), 0 < d → (d:ℝ) ≤ (H:ℝ)^G →
      (H:ℝ)^η ≤ ((2^b-1 : ℕ):ℝ) → (hbAxisTop T b i : ℝ) ≤ (H:ℝ)^G →
      ‖coprimeCharacterMoment χ d (Ioc A X)
        (fun n => ((F * band (sift (primeRoughProduct H) (hbAtom T j i)) b) n : ℂ))‖ ≤
      (C * (hbAxisTop T b i : ℝ) / Real.log H ^ J) * ∑ x ∈ Ioc 0 Y, |F x| := by
  obtain ⟨C,hC,h⟩ := grh_abl_groupedRoughMasked_interval_uniform hGRH hη u G J
  refine ⟨C,hC,?_⟩
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually h]
    with H h q _ χ hχ hq d A X T j b Y i F hF hd hdH hlo hhi
  rw [hbAxis_convolution H T j b i F Y hF]
  simpa only [Complex.norm_real, Real.norm_eq_abs] using
    h q χ hχ hq d A X (2^b-1) (hbAxisTop T b i) hd hdH hlo hhi
      (Ioc 0 Y) (fun x => (F x : ℂ)) (r4RoughCoefficient H (hbRawFun i))
      (fun n hn => (mem_Ioc.mp hn).1) ((hbRawFun_kind i).rough H)

 
theorem groupedSW_restricted (hGRH : Goldbach.GRH) {η : ℝ} (hη : 0 < η) (u G J : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ H : ℕ in atTop,
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      (q:ℝ) ≤ Real.log H ^ u → ∀ (d A X T j b L U Y : ℕ) (i : Slot j)
      (F : Arith) (_ : ∀ n, F n ≠ 0 → n ∈ Ioc 0 Y), 0 < d → (d:ℝ) ≤ (H:ℝ)^G →
      (H:ℝ)^η ≤ ((2^b-1 : ℕ):ℝ) → (hbAxisTop T b i : ℝ) ≤ (H:ℝ)^G →
      ‖coprimeCharacterMoment χ d (Ioc A X)
        (fun n => ((F * intervalPart L U
          (band (sift (primeRoughProduct H) (hbAtom T j i)) b)) n : ℂ))‖ ≤
      (C * (hbAxisTop T b i : ℝ) / Real.log H ^ J) * ∑ x ∈ Ioc 0 Y, |F x| := by
  obtain ⟨C,hC,h⟩ := grh_abl_groupedRoughMasked_interval_uniform hGRH hη u G J
  refine ⟨C,hC,?_⟩
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually h]
    with H h q _ χ hχ hq d A X T j b L U Y i F hF hd hdH hlo hhi
  let B := max (2^b-1) L
  let V := min (hbAxisTop T b i) U
  let R := intervalPart L U (band (sift (primeRoughProduct H) (hbAtom T j i)) b)
  have heq (n : ℕ) : n ∈ Ioc B V ↔ n ∈ Ioc L U ∧ n ∈ Ioc (2^b-1) (hbAxisTop T b i) := by
    simp only [mem_Ioc, B, V, max_lt_iff,le_min_iff]
    tauto
  have hR (n : ℕ) : (R n : ℂ) =
      if n ∈ Ioc B V then r4RoughCoefficient H (hbRawFun i) n else 0 := by
    change ((if n ∈ Ioc L U then
      band (sift (primeRoughProduct H) (hbAtom T j i)) b n else 0 : ℝ):ℂ) = _
    by_cases hn : n ∈ Ioc L U
    · simp only [hn,ite_true,hbAxis_eq,heq,true_and]
    · simp only [hn,ite_false,Complex.ofReal_zero,heq,false_and]
  have he : (fun n => ((F*R) n : ℂ)) =
      ablBoxWeight (Ioc 0 Y) (Ioc B V) (fun x => (F x:ℂ)) (r4RoughCoefficient H (hbRawFun i)) := by
    refine r4_convolution_box (fun _ hn => (mem_Ioc.mp hn).1)
      (fun _ hn => (Nat.zero_le B).trans_lt (mem_Ioc.mp hn).1) hF ?_ ?_
    · intro n hn
      by_contra hzero
      exact hn (by exact_mod_cast show (R n:ℂ) = 0 by rw [hR,ite_eq_right hzero])
    · intro n hn
      rw [hR,ite_eq_left hn]
  change ‖coprimeCharacterMoment χ d (Ioc A X) (fun n => ((F*R) n : ℂ))‖ ≤ _
  rw [he]
  have hB : (H:ℝ)^η ≤ B := hlo.trans (by exact_mod_cast (le_max_left (2^b-1) L))
  have hV : (V:ℝ) ≤ (hbAxisTop T b i:ℝ) := by exact_mod_cast min_le_left _ _
  have hs := h q χ hχ hq d A X B V hd hdH hB (hV.trans hhi)
    (Ioc 0 Y) (fun x => (F x:ℂ)) (r4RoughCoefficient H (hbRawFun i))
    (fun _ hn => (mem_Ioc.mp hn).1) ((hbRawFun_kind i).rough H)
  simp only [Complex.norm_real, Real.norm_eq_abs] at hs
  refine hs.trans (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => abs_nonneg _))
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hV hC.le)
    (pow_nonneg (Real.log_natCast_nonneg H) _)

end

end Pascal.Prime

end SourcePrimeSW

section SourcePrimeInput

namespace Pascal.Prime

open Finset Filter Goldbach.Dyadic2k.HighModulus
open scoped Classical

noncomputable section

def TriplyFactorable (Q : ℝ) (lam : ℕ → ℝ) : Prop :=
  (∀ d : ℕ, (d = 0 ∨ Q < (d:ℝ)) → lam d = 0) ∧
  ∀ R S T : ℝ, 1 ≤ R → 1 ≤ S → 1 ≤ T → R*S*T = Q →
    ∃ α β γ : ℕ → ℝ,
      (∀ n : ℕ, |α n| ≤ 1 ∧ (n = 0 ∨ R < (n:ℝ) → α n = 0)) ∧
      (∀ n : ℕ, |β n| ≤ 1 ∧ (n = 0 ∨ S < (n:ℝ) → β n = 0)) ∧
      (∀ n : ℕ, |γ n| ≤ 1 ∧ (n = 0 ∨ T < (n:ℝ) → γ n = 0)) ∧
      (∀ d : ℕ, 1 ≤ d → lam d =
        ∑ r ∈ d.divisors, ∑ s ∈ (d/r).divisors, α r * β s * γ (d/r/s))

def SW (H N U G J : ℕ) (F : ℕ → ℝ) : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
    (q:ℝ) ≤ Real.log H ^ U → ∀ d A X : ℕ, 0 < d → (d:ℝ) ≤ (H:ℝ)^G →
      ‖coprimeCharacterMoment χ d (Ioc A X) (fun n => (F n:ℂ))‖ ≤
        (N:ℝ) / Real.log H ^ J

def sourceModuli (a : ℕ) (Q : ℝ) : Finset ℕ :=
  (Icc 1 ⌊Q⌋₊).filter (fun d => d.Coprime a)

theorem TriplyFactorable.abs_le {Q : ℝ} {lam : ℕ → ℝ} (h : TriplyFactorable Q lam)
    (d : ℕ) (hd : 1 ≤ d) : |lam d| ≤ 1 := by
  by_cases hQ : 1 ≤ Q
  · obtain ⟨α,β,γ,hα,hβ,hγ,hfactor⟩ := h.2 Q 1 1 hQ le_rfl le_rfl (by ring)
    rw [hfactor d hd]
    have hcollapse (r : ℕ) (hr : r ∈ d.divisors) :
        (∑ s ∈ (d/r).divisors, α r*β s*γ (d/r/s)) =
          if r = d then α r*β 1*γ 1 else 0 := by
      have hrp := Nat.pos_of_mem_divisors hr
      have hdiv := Nat.dvd_of_mem_divisors hr
      have hquot : 0 < d/r := Nat.div_pos (Nat.le_of_dvd (by omega) hdiv) hrp
      have hone : 1 ∈ (d/r).divisors := Nat.mem_divisors.mpr ⟨one_dvd _, hquot.ne'⟩
      rw [sum_eq_single 1]
      · rw [Nat.div_one]
        by_cases he : r = d
        · subst r
          simp [Nat.div_self (show 0 < d by omega)]
        · have h₂ : 1 < d/r := by
            by_contra! hh
            have h₁ : d/r = 1 := by omega
            apply he
            simpa [h₁] using Nat.mul_div_cancel' hdiv
          simp only [ite_eq_right he, (hγ _).2 (Or.inr (by exact_mod_cast h₂)), mul_zero]
      · intro s hs hne
        have h₂ : 1 < s := by have := Nat.pos_of_mem_divisors hs; omega
        simp only [(hβ _).2 (Or.inr (by exact_mod_cast h₂)), mul_zero, zero_mul]
      · exact fun hh => (hh hone).elim
    rw [sum_congr rfl hcollapse, sum_ite_eq', ite_eq_left (Nat.mem_divisors_self _ (by omega))]
    simp only [abs_mul]
    exact (mul_le_mul (mul_le_mul (hα _).1 (hβ _).1 (abs_nonneg _) zero_le_one)
      (hγ _).1 (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  · simp [(h.1 d (Or.inr ((lt_of_not_ge hQ).trans_le (by exact_mod_cast hd))))]

def rectangle (a q M N : ℕ) (G F : ℕ → ℝ) : ℝ :=
  ∑ m ∈ Ioc M (2*M), ∑ n ∈ Ioc N (2*N), G m * F n * hbKernel a q (m*n)

 
def TypeII : Prop :=
  ∀ (a : ℕ) (η : ℝ) (A P : ℕ), 1 ≤ a → 0 < η → η ≤ 1/10000 →
  ∃ K U G J : ℕ, ∀ᶠ H : ℕ in atTop,
    ∀ (M N : ℕ) (F B : ℕ → ℝ) (Q : ℝ) (lam : ℕ → ℝ),
      1 ≤ M → 1 ≤ N → (H:ℝ)^(59/1000:ℝ) ≤ N → (N:ℝ) ≤ (H:ℝ)^(3/8:ℝ) →
      M*N ≤ H → (H:ℝ) / Real.log H ^ P ≤ (M:ℝ)*N →
      (∀ m ∈ Ioc M (2*M), |B m| ≤ (Real.log H*(m.divisors.card:ℝ))^6) →
      (∀ n ∈ Ioc N (2*N), |F n| ≤ (Real.log H*(n.divisors.card:ℝ))^6 ∧
        (F n ≠ 0 → Pascal.RoughAt (Real.log H ^ K) n)) →
      SW H N U G J F → Q ≤ (H:ℝ)^(5/8-η) → TriplyFactorable Q lam →
      |∑ q ∈ sourceModuli a Q, lam q * rectangle a q M N B F| ≤
        (H:ℝ) / Real.log H ^ A

end

end Pascal.Prime

end SourcePrimeInput

end PsLibPPrime045Scope

section PsLibPCs058Scope

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Goldbach-Proofs contributors, Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Cs058
-- at 7e36bd86704bf69029636c7bdbcd987c88472e0b. Shared sieve and
-- character estimates are imported only once, from the Wang sieve library.

-- Fixed-residue adaptation of CsIdentity, CsMoments.
section SourceCsIdentity

noncomputable section
open Finset Real Goldbach.Dyadic2k.HighModulus
open DistributionSieve.High (rowMain exactMain)
open scoped Classical

namespace Pascal.CS

def rowRect (a q t M N : ℕ) (G F : ℕ → ℝ) :=
  ∑ m ∈ Ioc M (2*M), ∑ i ∈ Ioc N (2*N),
    G m * F i * ((if hit a (q*t) m i then (1:ℝ) else 0) - rowMain q t m i)

def rowValue (a M N : ℕ) (T : Finset ℕ) (β : ℕ → ℂ) (G F : ℕ → ℝ) (q : ℕ) : ℂ :=
  ∑ m ∈ Ioc M (2*M), (G m:ℂ) * (count a N T β F q m - center N T β F q m)

lemma center_sum (N : ℕ) (T : Finset ℕ) (β : ℕ → ℂ) (F : ℕ → ℝ) (q m : ℕ) :
    center N T β F q m = ∑ i ∈ Ioc N (2*N), ∑ t ∈ T,
      (F i:ℂ)*β t*(rowMain q t m i:ℂ) := by
  unfold center
  by_cases hm : m.Coprime q
  · rw [ite_eq_left hm,expected,sum_filter,sum_div]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : i.Coprime q
    · rw [ite_eq_left hi,link,sum_div]
      refine sum_congr rfl fun t _ => ?_
      by_cases ht : i.Coprime t
      · rw [ite_eq_left ht,rowMain,ite_eq_left ⟨hm,hi,ht⟩]
        push_cast
        ring
      · simp [rowMain,ht]
    · simp [rowMain,hi]
  · simp [rowMain,hm]

lemma row_eq (a M N : ℕ) (T : Finset ℕ) (β : ℕ → ℂ) (G F : ℕ → ℝ) (q : ℕ) :
    rowValue a M N T β G F q = ∑ t ∈ T, β t * (rowRect a q t M N G F:ℂ) := by
  simp only [rowValue,center_sum,count,← sum_sub_distrib,mul_sum,rowRect,Complex.ofReal_sum]
  rw [sum_comm (s:=T) (t:=Ioc M (2*M))]
  refine sum_congr rfl fun m _ => ?_
  rw [sum_comm (s:=T)]
  refine sum_congr rfl fun i _ => sum_congr rfl fun t _ => ?_
  by_cases h : hit a (q*t) m i <;> simp [h] <;> ring

lemma rectangle_diff (a q t M N : ℕ) (G F : ℕ → ℝ) :
    |Prime.rectangle a (q*t) M N G F - rowRect a q t M N G F| ≤
      ∑ i ∈ Ioc N (2*N), |F i| *
        ∑ m ∈ Ioc M (2*M), |G m| * |exactMain q t m i - rowMain q t m i| := by
  have hk (m i : ℕ) :
      G m * F i * hbKernel a (q*t) (m*i) -
      G m * F i * ((if hit a (q*t) m i then 1 else 0) - rowMain q t m i) =
        F i * (G m * (rowMain q t m i - exactMain q t m i)) := by
    simp only [hbKernel,exactMain,hit,Nat.ModEq,one_div]
    by_cases h : m*i % (q*t) = a % (q*t) <;> simp only [h, ↓reduceIte] <;> ring
  simp only [Prime.rectangle,rowRect,← sum_sub_distrib,hk]
  rw [sum_comm]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [← mul_sum,abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun m _ => ?_)
  rw [abs_mul,abs_sub_comm]

end Pascal.CS
end

end SourceCsIdentity

section SourceCsMoments

noncomputable section
open Finset Real TwinSwitch.Disp
open scoped Classical

namespace Pascal.CS

def cost (j : ℕ) := 2 * 2^j

def longCost := (12 + cost 12 + 2) / 2

lemma log_majorant {H : ℕ} (hl : 24576 ≤ log H) :
    1 + log ((2*H:ℕ):ℝ) ≤ log H ^ 2 := by
  have hH : H ≠ 0 := by rintro rfl; norm_num at hl
  rw [Nat.cast_mul,Nat.cast_ofNat,log_mul (by norm_num : (2:ℝ) ≠ 0) (by positivity)]
  nlinarith only [hl,log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ))]

lemma divisor_sum {H Y : ℕ} (hl : 24576 ≤ log H) (hY : 0 < Y) (hYH : Y ≤ H)
    (S : Finset ℕ) (hs : S ⊆ Icc 1 (2*Y)) (j : ℕ) :
    ∑ n ∈ S, (n.divisors.card:ℝ)^j ≤ 2*Y * log H ^ cost j := by
  have h : 1 + log ((2*Y:ℕ):ℝ) ≤ log H ^ 2 :=
    (add_le_add_right (log_le_log (by positivity : 0 < ((2*Y:ℕ):ℝ))
      (Nat.cast_le.mpr (Nat.mul_le_mul_left 2 hYH))) 1).trans (log_majorant hl)
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans
    ((DistributionSieve.High.divisor_moment j (show 0 < 2*Y by omega)).trans ?_)
  have hh : 0 ≤ 1 + log ((2*Y:ℕ):ℝ) := add_nonneg zero_le_one (log_natCast_nonneg _)
  simpa only [cost,pow_mul,Nat.cast_mul,Nat.cast_ofNat] using
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh h (2^j)) (Nat.cast_nonneg (α:=ℝ) (2*Y))

lemma divisor_ratio_sum {H : ℕ} (hl : 24576 ≤ log H) (hH : 0 < H)
    (S : Finset ℕ) (hs : S ⊆ Icc 1 (2*H)) (j : ℕ) :
    ∑ n ∈ S, (n.divisors.card:ℝ)^j/n ≤ log H ^ cost j := by
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans
    ((ExceptionalModuli.sum_divisors_pow_div_le j (2*H) (by omega)).trans ?_)
  rw [cost,pow_mul]
  exact pow_le_pow_left₀ (add_nonneg zero_le_one (log_natCast_nonneg _)) (log_majorant hl) _

lemma weight_sq {H Y : ℕ} (hl : 24576 ≤ log H) (hY : 0 < Y) (hYH : Y ≤ H)
    (G : ℕ → ℝ) (hG : ∀ n ∈ Ioc Y (2*Y), |G n| ≤ (log H*(n.divisors.card:ℝ))^6) :
    (∑ n ∈ Ioc Y (2*Y), |G n|^2) ≤ Y * (log H ^ longCost)^2 := by
  have hl' : (2:ℝ) ≤ log H ^ 2 := by nlinarith only [hl]
  have hs : Ioc Y (2*Y) ⊆ Icc 1 (2*Y) := fun n hn =>
    mem_Icc.mpr ⟨Nat.zero_lt_of_lt (mem_Ioc.mp hn).1,(mem_Ioc.mp hn).2⟩
  calc
    _ ≤ ∑ n ∈ Ioc Y (2*Y), log H^12 * (n.divisors.card:ℝ)^12 := by
      refine sum_le_sum fun n hn => (pow_le_pow_left₀ (abs_nonneg _) (hG n hn) 2).trans_eq ?_
      rw [← pow_mul,mul_pow]
    _ ≤ log H^12 * (2*Y * log H ^ cost 12) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (divisor_sum hl hY hYH _ hs 12) (by positivity)
    _ = (2:ℝ) * (Y * log H ^ (12+cost 12)) := by rw [pow_add]; ring
    _ ≤ log H ^ 2 * (Y * log H ^ (12+cost 12)) := by
      have hn := log_natCast_nonneg H
      exact mul_le_mul_of_nonneg_right hl' (by positivity)
    _ = _ := by
      rw [← pow_mul,show longCost * 2 = 2+(12+cost 12) by decide,pow_add]
      ring

lemma weight_sum {H Y : ℕ} (hl : 24576 ≤ log H) (hY : 0 < Y) (hYH : Y ≤ H)
    (G : ℕ → ℝ) (hG : ∀ n ∈ Ioc Y (2*Y), |G n| ≤ (log H*(n.divisors.card:ℝ))^6) :
    (∑ n ∈ Ioc Y (2*Y), |G n|) ≤ Y * log H ^ longCost := by
  have hn := log_natCast_nonneg H
  refine le_of_sq_le_sq (sq_sum_le_card_mul_sum_sq.trans ?_) (by positivity)
  rw [Nat.card_Ioc,show 2*Y-Y=Y by omega]
  refine (mul_le_mul_of_nonneg_left (weight_sq hl hY hYH G hG) (Nat.cast_nonneg _)).trans_eq ?_
  rw [← mul_assoc,← pow_two,← mul_pow]

lemma grouped_sum {ι : Type} [DecidableEq ι] {Q : ℕ} (I : Finset ι) (mods : ι → Finset ℕ)
    (hW : ∀ b ∈ I, mods b ⊆ Icc Q (2*Q)) (f : ℕ → ℝ) :
    (∑ b ∈ I,∑ q ∈ mods b,f q) =
      ∑ q ∈ Icc Q (2*Q), ((I.filter (fun b => q ∈ mods b)).card:ℝ)*f q := by
  calc
    _ = ∑ b ∈ I,∑ q ∈ Icc Q (2*Q),if q ∈ mods b then f q else 0 := by
      refine sum_congr rfl fun b hb => ?_
      rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (hW b hb)]
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun q _ => by rw [← sum_filter,sum_const,nsmul_eq_mul]

lemma group_card {ι : Type} [DecidableEq ι] {H Q B : ℕ} (hl : 24576 ≤ log H)
    (hQ : 0 < Q) (hQH : Q ≤ H) (I : Finset ι) (mods : ι → Finset ℕ)
    (hW : ∀ b ∈ I, mods b ⊆ Icc Q (2*Q))
    (hmult : ∀ q ∈ Icc Q (2*Q), ((I.filter (fun b => q ∈ mods b)).card:ℝ) ≤
      (q.divisors.card:ℝ)^B) :
    ((I.sigma mods).card:ℝ) ≤ 2*Q * log H ^ cost B := by
  have hs : Icc Q (2*Q) ⊆ Icc 1 (2*Q) := Icc_subset_Icc hQ le_rfl
  have he := grouped_sum I mods hW (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one] at he
  rw [card_sigma,Nat.cast_sum,he]
  exact (sum_le_sum hmult).trans (divisor_sum hl hQ hQH _ hs B)

lemma group_ratio_sum {ι : Type} [DecidableEq ι] {H Q B : ℕ} (hl : 24576 ≤ log H)
    (hQ : 0 < Q) (hQH : Q ≤ H) (I : Finset ι) (mods : ι → Finset ℕ)
    (hW : ∀ b ∈ I, mods b ⊆ Icc Q (2*Q))
    (hmult : ∀ q ∈ Icc Q (2*Q), ((I.filter (fun b => q ∈ mods b)).card:ℝ) ≤
      (q.divisors.card:ℝ)^B) :
    (∑ b ∈ I,∑ q ∈ mods b,(q.divisors.card:ℝ)/q) ≤ log H ^ cost (B+1) := by
  rw [grouped_sum I mods hW]
  refine le_trans ?_ (divisor_ratio_sum hl (hQ.trans_le hQH) _
    (Icc_subset_Icc hQ (Nat.mul_le_mul_left 2 hQH)) (B+1))
  refine sum_le_sum fun q hq => ?_
  rw [pow_succ,mul_div_assoc]
  exact mul_le_mul_of_nonneg_right (hmult q hq) (by positivity)

end Pascal.CS
end

end SourceCsMoments

end PsLibPCs058Scope

section PsLibPLow066Scope

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Goldbach-Proofs contributors, Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Low066
-- at 7e36bd86704bf69029636c7bdbcd987c88472e0b. Shared sieve and
-- character estimates are imported only once, from the Wang sieve library.

-- Fixed-residue adaptation of LowGroup, LowSieve, LowPay, LowUnweighted.
section SourceLowGroup

open Finset Goldbach.Dyadic2k.HighModulus
open scoped Classical

namespace Pascal.Low

noncomputable section

def characters (f : ℕ) : Finset (DirichletCharacter ℂ f) :=
  univ.filter DirichletCharacter.IsPrimitive

def primitiveBlock (M N k f : ℕ) (B F : ℕ → ℝ) : ℝ :=
  ∑ χ ∈ characters f,
    ‖coprimeCharacterMoment χ k (Ioc M (2*M)) (fun n => (B n : ℂ))‖ *
      ‖coprimeCharacterMoment χ k (Ioc N (2*N)) (fun n => (F n : ℂ))‖

theorem primitiveBlock_nonneg (M N k f : ℕ) (B F : ℕ → ℝ) :
    0 ≤ primitiveBlock M N k f B F :=
  sum_nonneg fun _ _ => by positivity

private theorem kernel_eq_character {a q n : ℕ} (hq : 0 < q) (ha : a.Coprime q) :
    letI : NeZero q := ⟨hq.ne'⟩
    (hbKernel a q n : ℂ) = ((q.totient : ℂ)⁻¹) *
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => 1 < χ.conductor),
        χ (a : ZMod q)⁻¹ * χ (n : ZMod q) := by
  let : NeZero q := ⟨hq.ne'⟩
  have ha' : IsUnit (a : ZMod q) := (ZMod.isUnit_iff_coprime _ _).mpr ha
  have hcop : IsUnit (n : ZMod q) ↔ n.Coprime q := ZMod.isUnit_iff_coprime _ _
  have he : (a : ZMod q) = (n : ZMod q) ↔ n % q = a % q := by
    rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq, eq_comm]
  have hφ : (q.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr hq).ne'
  rw [nonprincipal_character_sum ha' (n : ZMod q)]
  simp only [hbKernel, he, hcop]
  by_cases h : n % q = a % q <;> by_cases hn : n.Coprime q <;>
    simp [h, hn, hφ, mul_sub, apply_ite] <;> assumption

private theorem masked_induced {q f : ℕ} (hfq : f ∣ q)
    (ψ : DirichletCharacter ℂ f) (s : Finset ℕ) (B : ℕ → ℝ) :
    (∑ n ∈ s, (B n : ℂ) * TwinSwitch.Disp.induced f q ψ (n : ZMod q)) =
      coprimeCharacterMoment ψ (q/f) s (fun n => (B n : ℂ)) := by
  have hmul := Nat.mul_div_cancel' hfq
  generalize hk : q/f = k
  rw [hk] at hmul
  subst q
  simpa only [TwinSwitch.Disp.induced, dite_eq_left (dvd_mul_right f k)] using
    sum_changeLevel_natCast (j := k) ψ s (fun n => (B n : ℂ))

set_option maxHeartbeats 1800000 in
theorem rectangle_le_conductors {a q M N : ℕ} (hq : 0 < q) (ha : a.Coprime q)
    (B F : ℕ → ℝ) :
    |Pascal.Prime.rectangle a q M N B F| ≤
      (q.totient : ℝ)⁻¹ *
        ∑ f ∈ q.divisors.filter (fun f => 1 < f), primitiveBlock M N (q/f) f B F := by
  let : NeZero q := ⟨hq.ne'⟩
  let S := (univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => 1 < χ.conductor)
  let X (χ : DirichletCharacter ℂ q) := ∑ m ∈ Ioc M (2*M), (B m : ℂ) * χ (m : ZMod q)
  let Y (χ : DirichletCharacter ℂ q) := ∑ n ∈ Ioc N (2*N), (F n : ℂ) * χ (n : ZMod q)
  let Z (χ : DirichletCharacter ℂ q) := χ (a : ZMod q)⁻¹ * X χ * Y χ
  have he : (Pascal.Prime.rectangle a q M N B F : ℂ) =
      ((q.totient : ℂ)⁻¹) * ∑ χ ∈ S, Z χ := by
    unfold Pascal.Prime.rectangle
    push_cast
    simp_rw [kernel_eq_character hq ha, Nat.cast_mul, map_mul]
    unfold Z X Y
    simp only [mul_sum, sum_mul, S]
    simp_rw [← mul_sum]
    simp only [mul_sum]
    conv_lhs =>
      enter [2, m]
      rw [sum_comm]
    rw [sum_comm]
    apply sum_congr rfl
    intro χ _
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have heq : |Pascal.Prime.rectangle a q M N B F| =
      ‖(Pascal.Prime.rectangle a q M N B F : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [heq,he,norm_mul,norm_inv,Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold S
  rw [TwinSwitch.Disp.sum_by_conductor (d := q) (1 < ·) Z]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro f hf
  unfold primitiveBlock characters
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro ψ _
  have hfq := Nat.dvd_of_mem_divisors (mem_filter.mp hf).1
  unfold Z X Y
  rw [norm_mul,norm_mul, masked_induced hfq, masked_induced hfq]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right ((TwinSwitch.Disp.induced f q ψ).norm_le_one _) (norm_nonneg _)).trans_eq
      (one_mul _)) (norm_nonneg _)

set_option maxHeartbeats 1800000 in
theorem rectangles_le_primitive_blocks (a D M N : ℕ) (B F : ℕ → ℝ) :
    (∑ q ∈ (Icc 1 D).filter (fun q => q.Coprime a),
      |Pascal.Prime.rectangle a q M N B F|) ≤
    ∑ k ∈ Icc 1 D, (k.totient : ℝ)⁻¹ *
      (∑ f ∈ Icc 2 D, (f.totient : ℝ)⁻¹ * primitiveBlock M N k f B F) := by
  let W (q f : ℕ) := (q.totient : ℝ)⁻¹ * primitiveBlock M N (q/f) f B F
  have hW (q f : ℕ) : 0 ≤ W q f :=
    mul_nonneg (by positivity) (primitiveBlock_nonneg _ _ _ _ _ _)
  calc
    _ ≤ ∑ q ∈ (Icc 1 D).filter (fun q => q.Coprime a),
        ∑ f ∈ q.divisors.filter (fun f => 1 < f), W q f := by
      apply sum_le_sum
      intro q hq
      rw [← mul_sum]
      exact rectangle_le_conductors (mem_Icc.mp (mem_filter.mp hq).1).1
        (mem_filter.mp hq).2.symm B F
    _ ≤ ∑ q ∈ Icc 1 D, ∑ f ∈ (Icc 2 D).filter (fun f => f ∣ q), W q f := by
      apply (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sum_nonneg (fun _ _ => hW _ _))).trans
      apply sum_le_sum
      intro q hq
      apply sum_le_sum_of_subset_of_nonneg
      · intro f hf
        have hd := Nat.dvd_of_mem_divisors (mem_filter.mp hf).1
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_filter.mp hf).2,
          (Nat.le_of_dvd (mem_Icc.mp hq).1 hd).trans (mem_Icc.mp hq).2⟩, hd⟩
      · intro _ _ _
        exact hW _ _
    _ = ∑ f ∈ Icc 2 D, ∑ q ∈ (Icc 1 D).filter (fun q => f ∣ q), W q f := by
      simp only [sum_filter]
      rw [sum_comm]
    _ = ∑ f ∈ Icc 2 D, ∑ k ∈ Icc 1 (D/f), ((f*k).totient : ℝ)⁻¹ * primitiveBlock M N k f B F := by
      apply sum_congr rfl
      intro f hf
      have hf0 : 0 < f := by have := (mem_Icc.mp hf).1; omega
      refine sum_bij (fun q _ => q/f) ?_ ?_ ?_ ?_
      · intro q hq
        have hm := mem_Icc.mp (mem_filter.mp hq).1
        have hd := (mem_filter.mp hq).2
        exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hm.1 hd) hf0, Nat.div_le_div_right hm.2⟩
      · intro q hq q' hq' he
        rw [← Nat.mul_div_cancel' (mem_filter.mp hq).2, ← Nat.mul_div_cancel' (mem_filter.mp hq').2, he]
      · intro k hk
        have hm := mem_Icc.mp hk
        refine ⟨f*k, mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hf0 hm.1, ?_⟩,
          dvd_mul_right _ _⟩, Nat.mul_div_cancel_left _ hf0⟩
        exact (Nat.mul_le_mul_left f hm.2).trans (Nat.mul_div_le D f)
      · intro q hq
        unfold W
        rw [Nat.mul_div_cancel' (mem_filter.mp hq).2]
    _ ≤ ∑ f ∈ Icc 2 D, ∑ k ∈ Icc 1 D,
        (k.totient : ℝ)⁻¹ * ((f.totient : ℝ)⁻¹ * primitiveBlock M N k f B F) := by
      apply sum_le_sum
      intro f hf
      apply (sum_le_sum (g := fun k => (k.totient : ℝ)⁻¹ *
        ((f.totient : ℝ)⁻¹ * primitiveBlock M N k f B F)) ?_).trans
        (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl (Nat.div_le_self _ _))
          (fun k _ _ => mul_nonneg (by positivity) (mul_nonneg (by positivity)
            (primitiveBlock_nonneg M N k f B F))))
      intro k hk
      have hf0 : 0 < f := by have := (mem_Icc.mp hf).1; omega
      have hk0 : 0 < k := (mem_Icc.mp hk).1
      have h := Nat.totient_super_multiplicative k f
      rw [mul_comm k f] at h
      rw [← mul_assoc, ← mul_inv, ← Nat.cast_mul]
      exact mul_le_mul_of_nonneg_right
        (inv_anti₀ (by exact_mod_cast Nat.mul_pos (Nat.totient_pos.mpr hk0) (Nat.totient_pos.mpr hf0))
          (by exact_mod_cast h)) (primitiveBlock_nonneg _ _ _ _ _ _)
    _ = _ := by
      simp only [mul_sum]
      rw [sum_comm]

end

end Pascal.Low

end SourceLowGroup

section SourceLowSieve

open Finset Filter Goldbach.Dyadic2k.HighModulus
open scoped Classical

namespace Pascal.Low

noncomputable section

abbrev energyPower : ℕ := Pascal.Zero.shortLogCost

theorem rectangle_energy {H M : ℕ} {B : ℕ → ℝ}
    (hH : 0 < H) (hM : 0 < M) (hMH : M ≤ H) (hlog : 5 ≤ Real.log H)
    (hB : ∀ n ∈ Ioc M (2*M), |B n| ≤ (Real.log H * (n.divisors.card : ℝ))^6) :
    ∑ n ∈ Ioc M (2*M), (B n)^2 ≤ 2*M*(Real.log H)^energyPower := by
  have h := Pascal.Zero.left_energy_six (K := 0) hH hlog hM hMH
    (F := B) ⟨hB, fun _ _ _ _ hp _ => by simpa using hp.one_lt.le⟩
  apply le_trans _ h
  unfold DistributionSieve.High.Zero.energy DistributionSieve.High.Zero.left
  apply sum_le_sum
  intro n hn
  have hn₀ := hM.trans (mem_Ioc.mp hn).1
  have hdiv : (1:ℝ) ≤ n.divisors.card := by
    exact_mod_cast (Finset.card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr hn₀.ne'⟩)
  rw [sq_abs]
  exact le_mul_of_one_le_right (sq_nonneg _) hdiv

theorem moment_l1 {f M k : ℕ} (χ : DirichletCharacter ℂ f) (B : ℕ → ℝ) :
    ‖coprimeCharacterMoment χ k (Ioc M (2*M)) (fun n => (B n : ℂ))‖ ≤
      ∑ n ∈ Ioc M (2*M), |B n| := by
  unfold coprimeCharacterMoment
  apply (norm_sum_le _ _).trans
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (filter_subset (fun n : ℕ => n.Coprime k) (Ioc M (2*M)))
    (f := fun n => |B n|) (fun _ _ _ => abs_nonneg _))
  apply sum_le_sum
  intro n _
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (χ.norm_le_one _)

theorem moment_l1_energy {H M f k : ℕ} (χ : DirichletCharacter ℂ f) (B : ℕ → ℝ)
    (hl : 1 ≤ Real.log H)
    (hB : ∑ n ∈ Ioc M (2*M), (B n)^2 ≤ 2*M*(Real.log H)^energyPower) :
    ‖coprimeCharacterMoment χ k (Ioc M (2*M)) (fun n => (B n : ℂ))‖ ≤
      2*M*(Real.log H)^energyPower := by
  apply (moment_l1 χ B).trans
  have h := sq_sum_le_card_mul_sum_sq (s := Ioc M (2*M)) (f := fun n => |B n|)
  simp only [Nat.card_Ioc, show 2*M-M=M by omega, sq_abs] at h
  apply le_of_sq_le_sq _ (by positivity)
  refine h.trans ((mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg M)).trans ?_)
  have hp : 1 ≤ (Real.log H)^energyPower := one_le_pow₀ hl
  have he : (M:ℝ) ≤ 2*M*(Real.log H)^energyPower :=
    (show (M:ℝ) ≤ 2*M by linarith [Nat.cast_nonneg (α := ℝ) M]).trans (le_mul_of_one_le_right (by positivity) hp)
  rw [pow_two]
  exact mul_le_mul_of_nonneg_right he (by positivity)

set_option maxHeartbeats 1800000 in
theorem small_conductors {H M N k T J : ℕ} {B F : ℕ → ℝ}
    (hl : 1 ≤ Real.log H) (hk : 0 < k) (hkH : (k:ℝ) ≤ (H:ℝ)^2)
    (hT : (T:ℝ) ≤ (Real.log H)^J)
    (hB : ∑ n ∈ Ioc M (2*M), (B n)^2 ≤ 2*M*(Real.log H)^energyPower)
    (hSW : Pascal.Prime.SW H N J 2 J F) :
    (∑ f ∈ Icc 2 T, (f.totient : ℝ)⁻¹ * primitiveBlock M N k f B F) ≤
      (T:ℝ) * ((2*M*(Real.log H)^energyPower) * (N / (Real.log H)^J)) := by
  let C : ℝ := (2*M*(Real.log H)^energyPower) * (N / (Real.log H)^J)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hcard : # (Icc 2 T) ≤ T := by simp [Nat.card_Icc]
  calc
    _ ≤ ∑ _f ∈ Icc 2 T, C := by
      apply sum_le_sum
      intro f hf
      have hf0 : 0 < f := by have := (mem_Icc.mp hf).1; omega
      let : NeZero f := ⟨hf0.ne'⟩
      have hφ : (0:ℝ) < f.totient := by exact_mod_cast Nat.totient_pos.mpr hf0
      have hcap : (f:ℝ) ≤ (Real.log H)^J :=
        (Nat.cast_le.mpr (mem_Icc.mp hf).2).trans hT
      have hsum : primitiveBlock M N k f B F ≤ (f.totient:ℝ) * C := by
        calc
          _ ≤ ∑ _χ : DirichletCharacter ℂ f, C := by
            apply (sum_le_sum (g := fun _ => C) ?_).trans
              (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => hC))
            intro χ hχ
            have hp := (mem_filter.mp hχ).2
            have hχ1 : χ ≠ 1 := by
              intro he
              have hc := DirichletCharacter.eq_one_iff_conductor_eq_one.mp he
              have h := (mem_Icc.mp hf).1
              change χ.conductor = f at hp
              omega
            exact mul_le_mul (moment_l1_energy χ B hl hB)
              (hSW f χ hχ1 hcap k N (2*N) hk hkH) (norm_nonneg _) (by positivity)
          _ = _ := by
            simp only [sum_const, nsmul_eq_mul, card_univ]
            rw [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
      exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hφ.le)).trans_eq
        (by rw [← mul_assoc, inv_mul_cancel₀ hφ.ne', one_mul])
    _ = (#(Icc 2 T) : ℝ) * C := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hC

def maskedWeight (k : ℕ) (C : ℕ → ℝ) (n : ℕ) : ℂ :=
  if n.Coprime k then (C n : ℂ) else 0

private theorem moment_eq_masked {f : ℕ} (χ : DirichletCharacter ℂ f) (k T : ℕ) (C : ℕ → ℝ) :
    coprimeCharacterMoment χ k (Ioc T (2*T)) (fun n => (C n : ℂ)) =
      ∑ n ∈ Ioc T (2*T), maskedWeight k C n * χ (n : ZMod f) := by
  unfold coprimeCharacterMoment
  rw [sum_filter]
  apply sum_congr rfl
  intro n _
  by_cases hn : n.Coprime k <;> simp [maskedWeight,hn]

private theorem masked_energy {M k : ℕ} {B : ℕ → ℝ} :
    ∑ n ∈ Ioc M (2*M), ‖maskedWeight k B n‖^2 ≤
      ∑ n ∈ Ioc M (2*M), (B n)^2 := by
  apply sum_le_sum
  intro n _
  unfold maskedWeight
  split_ifs
  · simp [Complex.norm_real, Real.norm_eq_abs]
  · simpa using sq_nonneg (B n)

set_option maxHeartbeats 1800000 in
theorem dyadic_primitiveBlock {H M N k R : ℕ} {B F : ℕ → ℝ}
    (hl : 1 ≤ Real.log H) (hR : 0 < R)
    (hB : ∑ n ∈ Ioc M (2*M), (B n)^2 ≤ 2*M*(Real.log H)^energyPower)
    (hF : ∑ n ∈ Ioc N (2*N), (F n)^2 ≤ 2*N*(Real.log H)^energyPower) :
    (∑ f ∈ Ioc R (2*R), primitiveBlock M N k f B F) ≤
      8*(Real.log H)^energyPower *
        (((M:ℝ)+(R:ℝ)*Real.sqrt M)*((N:ℝ)+(R:ℝ)*Real.sqrt N)) := by
  let K (T : ℕ) (C : ℕ → ℝ) (f : ℕ) :=
    ∑ χ ∈ characters f, ‖coprimeCharacterMoment χ k (Ioc T (2*T)) (fun n => (C n : ℂ))‖^2
  have hK (T : ℕ) (C : ℕ → ℝ)
      (hC : ∑ n ∈ Ioc T (2*T), (C n)^2 ≤ 2*T*(Real.log H)^energyPower) :
      (∑ f ∈ Ioc R (2*R), K T C f) ≤
        (8*(Real.log H)^energyPower) * ((T:ℝ)+(R:ℝ)*Real.sqrt T)^2 := by
    have hsub : Ioc R (2*R) ⊆ Icc 1 (2*R) :=
      fun _ hf => mem_Icc.mpr ⟨hR.trans_le (mem_Ioc.mp hf).1.le, (mem_Ioc.mp hf).2⟩
    have h0 (f : ℕ) : 0 ≤ K T C f := sum_nonneg fun _ _ => sq_nonneg _
    have hls := SwitchSqrt.mult_large_sieve_Ioc (2*R) T (2*T) (by omega) (maskedWeight k C)
    have henergy := (masked_energy (M:=T) (k:=k) (B:=C)).trans hC
    simp only [show 2*T-T=T by omega] at hls
    simp_rw [← sum_filter] at hls
    have hx := (sum_le_sum_of_subset_of_nonneg hsub (fun f _ _ => h0 f)).trans
      (show (∑ f ∈ Icc 1 (2*R), K T C f) ≤ _ from by
        simpa only [K,characters,moment_eq_masked] using hls)
    calc
      _ ≤ (Real.pi*T+((2*R:ℕ):ℝ)^2)*(2*T*(Real.log H)^energyPower) :=
        hx.trans (mul_le_mul_of_nonneg_left henergy (by positivity))
      _ ≤ (4*T+4*(R:ℝ)^2)*(2*T*(Real.log H)^energyPower) := by
        push_cast
        have hh := mul_le_mul_of_nonneg_right Real.pi_lt_four.le (Nat.cast_nonneg (α := ℝ) T)
        nlinarith only [mul_le_mul_of_nonneg_right hh (show 0 ≤ 2*T*(Real.log H)^energyPower by positivity)]
      _ ≤ _ := by
        have he : (T:ℝ)^2 + (R:ℝ)^2*T ≤ ((T:ℝ)+R*Real.sqrt T)^2 := by
          rw [add_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg T)]
          linarith only [show 0 ≤ 2*(T:ℝ)*(R*Real.sqrt T) by positivity]
        convert mul_le_mul_of_nonneg_left he (show 0 ≤ 8*(Real.log H)^energyPower by positivity) using 1; ring
  have hg (f : ℕ) : (primitiveBlock M N k f B F)^2 ≤ K M B f * K N F f := by
    unfold primitiveBlock K
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul
    · exact fun _ _ => sq_nonneg _
    · exact fun _ _ => sq_nonneg _
    · exact fun _ _ => le_of_eq (by ring)
  have hn (T : ℕ) (C : ℕ → ℝ) : 0 ≤ ∑ f ∈ Ioc R (2*R), K T C f :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hsq :
      (∑ f ∈ Ioc R (2*R), primitiveBlock M N k f B F)^2 ≤
        (∑ f ∈ Ioc R (2*R), K M B f) * (∑ f ∈ Ioc R (2*R), K N F f) := by
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul
    · exact fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
    · exact fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
    · exact fun f _ => hg f
  apply le_of_sq_le_sq _ (by positivity)
  refine hsq.trans ((mul_le_mul (hK M B hB) (hK N F hF) (hn N F) (by positivity)).trans_eq ?_)
  ring

end

end Pascal.Low

end SourceLowSieve

section SourceLowPay

open Finset Filter
open scoped Classical

namespace Pascal.Low

noncomputable section

private lemma sum_biUnion_le_sum {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hunion : ∑ b ∈ t a ∪ s.biUnion t, f b ≤ (∑ b ∈ t a, f b) + ∑ b ∈ s.biUnion t, f b := by
      have h := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
      have hnn : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, f b := Finset.sum_nonneg (fun b _ => hf b)
      linarith
    linarith

private theorem dyadic_cover {F₀ D₀ : ℕ} (hF₀ : 0 < F₀) :
    Ioc F₀ D₀ ⊆
      ((range (Nat.log 2 D₀ + 1)).filter (fun j => 2 ^ j * F₀ ≤ D₀)).biUnion
        (fun j => Ioc (2 ^ j * F₀) (2 * (2 ^ j * F₀))) := by
  intro f hf
  have hf1 : F₀ < f := (Finset.mem_Ioc.mp hf).1
  have hf2 : f ≤ D₀ := (Finset.mem_Ioc.mp hf).2
  let j := Nat.log 2 ((f - 1) / F₀)
  have hq_ne : (f - 1) / F₀ ≠ 0 := (Nat.div_pos (by omega) (by omega)).ne'
  have hj_le : j ≤ Nat.log 2 D₀ := Nat.log_mono_right ((Nat.div_le_self (f - 1) F₀).trans (by omega))
  have hlo : 2 ^ j ≤ (f - 1) / F₀ := Nat.pow_log_le_self 2 hq_ne
  have hhi : (f - 1) / F₀ < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have h2jF : 2 ^ j * F₀ < f := by
    have h1 : 2 ^ j * F₀ ≤ ((f - 1) / F₀) * F₀ := Nat.mul_le_mul_right F₀ hlo
    have h2 : ((f - 1) / F₀) * F₀ ≤ f - 1 := Nat.div_mul_le_self (f - 1) F₀
    omega
  refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩,
    Finset.mem_Ioc.mpr ⟨h2jF, ?_⟩⟩
  have h1 : (f - 1) / F₀ + 1 ≤ 2 ^ (j + 1) := by omega
  have h2 : f - 1 < ((f - 1) / F₀ + 1) * F₀ := by
    have := Nat.div_add_mod (f - 1) F₀
    have := Nat.mod_lt (f - 1) (by omega : 0 < F₀)
    rw [add_mul, one_mul, mul_comm F₀] at *
    omega
  have h3 : ((f - 1) / F₀ + 1) * F₀ ≤ 2 ^ (j + 1) * F₀ := Nat.mul_le_mul_right F₀ h1
  have h4 : 2 ^ (j + 1) * F₀ = 2 * (2 ^ j * F₀) := by ring
  omega
set_option maxHeartbeats 1800000 in
theorem large_conductors {H M N k D T : ℕ} {B F : ℕ → ℝ}
    (hl : 1 ≤ Real.log H) (hD : D ≤ H) (hT : 0 < T)
    (hB : ∑ n ∈ Ioc M (2*M), (B n)^2 ≤ 2*M*(Real.log H)^energyPower)
    (hF : ∑ n ∈ Ioc N (2*N), (F n)^2 ≤ 2*N*(Real.log H)^energyPower) :
    (∑ f ∈ Ioc T D, (f.totient : ℝ)⁻¹ * primitiveBlock M N k f B F) ≤
      (Nat.log 2 D + 1 : ℕ) * (40*(Real.log H)^(energyPower+1)) *
        ((M:ℝ)*N/T + M*Real.sqrt N + N*Real.sqrt M + D*(Real.sqrt M*Real.sqrt N)) := by
  let V := (range (Nat.log 2 D + 1)).filter (fun j => 2 ^ j * T ≤ D)
  let g (f : ℕ) := (f.totient:ℝ)⁻¹ * primitiveBlock M N k f B F
  let C := 40*(Real.log H)^(energyPower+1) *
    ((M:ℝ)*N/T + M*Real.sqrt N + N*Real.sqrt M + D*(Real.sqrt M*Real.sqrt N))
  have hnon (f : ℕ) : 0 ≤ g f := mul_nonneg (by positivity) (primitiveBlock_nonneg _ _ _ _ _ _)
  have hC : 0 ≤ C := by unfold C; positivity
  calc
    _ ≤ ∑ f ∈ V.biUnion (fun j => Ioc (2^j*T) (2*(2^j*T))), g f :=
      sum_le_sum_of_subset_of_nonneg (dyadic_cover hT) (fun f _ _ => hnon f)
    _ ≤ ∑ j ∈ V, ∑ f ∈ Ioc (2^j*T) (2*(2^j*T)), g f :=
      sum_biUnion_le_sum _ _ g hnon
    _ ≤ ∑ _j ∈ V, C := by
      apply sum_le_sum
      intro j hj
      let R := 2^j*T
      have hR : 0 < R := Nat.mul_pos (by positivity) hT
      have hRT : T ≤ R := le_mul_of_one_le_left (Nat.zero_le T) (Nat.one_le_two_pow)
      have hRD : R ≤ D := (mem_filter.mp hj).2
      have hRr : 0 < (R:ℝ) := Nat.cast_pos.mpr hR
      have hφ (f : ℕ) (hf : f ∈ Ioc R (2*R)) : (f.totient:ℝ)⁻¹ ≤ 5*(Real.log H)/R := by
        have hf₁ : 1 ≤ f := hR.trans_le (mem_Ioc.mp hf).1.le
        have hf₀ : 0 < (f:ℝ) := Nat.cast_pos.mpr hf₁
        have hfR : (R:ℝ) ≤ f := by exact_mod_cast (mem_Ioc.mp hf).1.le
        have hfH : (f:ℝ) ≤ 2*H := by
          exact_mod_cast (mem_Ioc.mp hf).2.trans (Nat.mul_le_mul_left 2 (hRD.trans hD))
        have hH₀ : 0 < (H:ℝ) := by linarith only [hf₀,hfH]
        have hlog := Real.log_le_log hf₀ hfH
        rw [Real.log_mul (by norm_num) hH₀.ne'] at hlog
        have hh := SwitchSqrt.div_totient_le_two_log_add_one f hf₁
        have hl2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
        apply (le_div_iff₀ hRr).mpr
        calc
          _ ≤ (f.totient:ℝ)⁻¹ * f := mul_le_mul_of_nonneg_left hfR (by positivity)
          _ = (f:ℝ)/f.totient := by ring
          _ ≤ _ := by linarith
      calc
        _ ≤ (5 * Real.log H / R) * ∑ f ∈ Ioc R (2*R), primitiveBlock M N k f B F := by
          rw [mul_sum]
          apply sum_le_sum
          intro f hf
          exact mul_le_mul_of_nonneg_right (hφ f hf) (primitiveBlock_nonneg _ _ _ _ _ _)
        _ ≤ (5 * Real.log H / R) * (8*(Real.log H)^energyPower *
              (((M:ℝ)+(R:ℝ)*Real.sqrt M)*((N:ℝ)+(R:ℝ)*Real.sqrt N))) :=
          mul_le_mul_of_nonneg_left (dyadic_primitiveBlock hl hR hB hF) (by positivity)
        _ = 40*(Real.log H)^(energyPower+1) *
            ((M:ℝ)*N/R + M*Real.sqrt N + N*Real.sqrt M + R*(Real.sqrt M*Real.sqrt N)) := by
          rw [pow_succ]
          field_simp
          ring
        _ ≤ C := by
          unfold C
          have hs := div_le_div_of_nonneg_left (show 0 ≤ (M:ℝ)*N by positivity)
            (Nat.cast_pos.mpr hT) (Nat.cast_le.mpr hRT)
          gcongr
    _ = (V.card:ℝ) * C := by simp
    _ ≤ _ := by
      have hc : V.card ≤ Nat.log 2 D + 1 := (card_filter_le _ _).trans_eq (card_range _)
      have h := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) hC
      exact h.trans_eq (by dsimp [C]; ring)

end

end Pascal.Low

end SourceLowPay

section SourceLowUnweighted

open Finset Filter
open SingleSmoothHighModulus.Task3Boundary (L reciprocal_polylog)
open scoped Classical

namespace Pascal.Low

noncomputable section

def moduli (a H : ℕ) (δ : ℝ) : Finset ℕ :=
  (Icc 1 ⌊(H:ℝ)^(1/2-δ)⌋₊).filter (fun q => q.Coprime a)

def conductorCut (A : ℕ) : ℕ := A + energyPower + 5

set_option maxHeartbeats 2000000 in
private theorem conductor_sum_bound {H M N D T p k : ℕ} {B F : ℕ → ℝ} {ℓ : ℝ}
    (heq : ℓ = Real.log H) (hl₁ : 1 ≤ ℓ) (hDH : D ≤ H) (hk : k ∈ Icc 1 D)
    (hT : 1 ≤ T) (hTu : (T:ℝ) ≤ ℓ^p) (hXMN : (M:ℝ)*N ≤ H) (hx : (1:ℝ) ≤ H)
    (hb : (∑ n ∈ Ioc M (2*M), (B n)^2) ≤ 2*M*ℓ^energyPower)
    (hf : (∑ n ∈ Ioc N (2*N), (F n)^2) ≤ 2*N*ℓ^energyPower)
    (hSW : Pascal.Prime.SW H N (2*p) 2 (2*p) F)
    (hlg : ((Nat.log 2 D + 1 : ℕ):ℝ) ≤ 4*ℓ)
    (hsum : (M:ℝ)*N/T + M*Real.sqrt N + N*Real.sqrt M + D*(Real.sqrt M*Real.sqrt N) ≤
      5*H/ℓ^p) :
    (∑ f ∈ Icc 2 D, (f.totient:ℝ)⁻¹ * primitiveBlock M N k f B F) ≤
      900 * H * ℓ^(energyPower+2) / ℓ^p := by
  subst ℓ
  let ℓ := Real.log H
  have hkl : (k:ℝ) ≤ (H:ℝ)^2 :=
    (Nat.cast_le.mpr ((mem_Icc.mp hk).2.trans hDH)).trans (by simpa only [pow_one] using
      (pow_le_pow_right₀ hx (show 1 ≤ (2:ℕ) by decide)))
  have htJ : (T:ℝ) ≤ ℓ^(2*p) :=
    hTu.trans (pow_le_pow_right₀ hl₁ (by omega))
  have hsmall := small_conductors hl₁ (mem_Icc.mp hk).1 hkl htJ hb hSW
  have hlarge := large_conductors (k:=k) hl₁ hDH hT hb hf
  let g (f : ℕ) := (f.totient:ℝ)⁻¹ * primitiveBlock M N k f B F
  have hn (f : ℕ) : 0 ≤ g f := mul_nonneg (by positivity) (primitiveBlock_nonneg _ _ _ _ _ _)
  have hsplit : ∑ f ∈ Icc 2 D, g f ≤ (∑ f ∈ Icc 2 T, g f)+(∑ f ∈ Ioc T D, g f) := by
    have hc : Icc 2 D ⊆ Icc 2 T ∪ Ioc T D := by
      intro f hf
      obtain ⟨hf1,hf2⟩ := mem_Icc.mp hf
      by_cases hft : f ≤ T
      · exact mem_union.mpr (Or.inl (mem_Icc.mpr ⟨hf1,hft⟩))
      · exact mem_union.mpr (Or.inr (mem_Ioc.mpr ⟨lt_of_not_ge hft,hf2⟩))
    apply (sum_le_sum_of_subset_of_nonneg hc (fun f _ _ => hn f)).trans
    rw [sum_union]
    exact disjoint_left.mpr (fun _ ha hb => (mem_Ioc.mp hb).1.not_ge (mem_Icc.mp ha).2)
  have hs : (∑ f ∈ Icc 2 T, g f) ≤ 2*H*ℓ^energyPower/ℓ^p := by
    apply hsmall.trans
    calc
      _ ≤ ℓ^p * ((2*M*ℓ^energyPower) * (N/ℓ^(2*p))) := by gcongr
      _ = 2*((M:ℝ)*N)*ℓ^energyPower/ℓ^p := by
        rw [mul_comm 2 p, pow_mul]
        field_simp
      _ ≤ _ := by gcongr
  have hla : (∑ f ∈ Ioc T D, g f) ≤ 800*H*ℓ^(energyPower+2)/ℓ^p := by
    apply hlarge.trans
    calc
      _ ≤ (4*ℓ)*(40*ℓ^(energyPower+1))*(5*H/ℓ^p) := by gcongr
      _ = _ := by rw [show energyPower+2 = (energyPower+1)+1 by omega,pow_succ]; ring
  exact hsplit.trans ((add_le_add hs hla).trans (by
    have he : 2*H*ℓ^energyPower/ℓ^p ≤ 100*H*ℓ^(energyPower+2)/ℓ^p := by
      have hp' := pow_le_pow_right₀ hl₁ (show energyPower ≤ energyPower+2 by omega)
      gcongr
      norm_num
    have hc : 100*H*ℓ^(energyPower+2)/ℓ^p + 800*H*ℓ^(energyPower+2)/ℓ^p =
        900*H*ℓ^(energyPower+2)/ℓ^p := by
      generalize ℓ^(energyPower+2) = u
      generalize ℓ^p = v
      ring
    exact (add_le_add_left he (800*H*ℓ^(energyPower+2)/ℓ^p)).trans_eq hc))

set_option maxHeartbeats 2000000 in
private theorem arithmetic_sum_bound {p P H M N : ℕ} {δ : ℝ} (hδ₁ : δ ≤ 1/10000)
    (hx : (1:ℝ) ≤ H) (hl₁ : 1 ≤ Real.log H)
    (hp : Real.log H ^ p ≤ (H:ℝ)^δ)
    (hP : Real.log H ^ P ≤ (H:ℝ)^(1/8:ℝ))
    (hN : 1 ≤ N) (hNlo : (H:ℝ)^(59/1000:ℝ) ≤ N)
    (hNhi : (N:ℝ) ≤ (H:ℝ)^(3/8:ℝ)) (hMN : M*N ≤ H)
    (hNM : (H:ℝ)/Real.log H ^ P ≤ (M:ℝ)*N) :
    let ℓ := Real.log H
    let D := ⌊(H:ℝ)^(1/2-δ)⌋₊
    let T := ⌊ℓ^p⌋₊
    (M:ℝ)*N/T + M*Real.sqrt N + N*Real.sqrt M + D*(Real.sqrt M*Real.sqrt N) ≤
      5*H/ℓ^p := by
  intro ℓ D T
  have hx₀ := zero_lt_one.trans_le hx
  have hT : 1 ≤ T := Nat.le_floor (by simpa using one_le_pow₀ hl₁ : _)
  have hT₀ : 0 < (T:ℝ) := Nat.cast_pos.mpr hT
  have hTl : ℓ^p ≤ 2*(T:ℝ) := by
    have h := Nat.lt_floor_add_one (ℓ^p)
    change ℓ^p < (T:ℝ)+1 at h
    linarith [show (1:ℝ) ≤ T by exact_mod_cast hT]
  have hXMN : (M:ℝ)*N ≤ H := by exact_mod_cast hMN
  have hMδ : (H:ℝ)^(2*δ) ≤ M := by
    have hgood : (H:ℝ)^(2*δ) * (Real.log H)^P * N ≤ H := by
      calc
        _ ≤ (H:ℝ)^(2*δ) * (H:ℝ)^(1/8:ℝ) * (H:ℝ)^(3/8:ℝ) := by gcongr
        _ = (H:ℝ)^(2*δ+1/8+3/8) := by rw [← Real.rpow_add hx₀, ← Real.rpow_add hx₀]
        _ ≤ _ := by
          simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx (show 2*δ+1/8+3/8 ≤ 1 by linarith)
    have h : (H:ℝ)^(2*δ) * N ≤ (H:ℝ)/(Real.log H)^P := by
      apply (le_div_iff₀ (show 0 < (Real.log H)^P by positivity)).2
      convert hgood using 1; ring
    exact le_of_mul_le_mul_right (h.trans hNM) (Nat.cast_pos.mpr hN)
  have hNδ : (H:ℝ)^(2*δ) ≤ N :=
    (Real.rpow_le_rpow_of_exponent_le hx (show 2*δ ≤ 59/1000 by linarith)).trans hNlo
  have hroot (Y : ℕ) (hY : (H:ℝ)^(2*δ) ≤ Y) :
      (H:ℝ)^δ ≤ Real.sqrt (Y:ℝ) := by
    apply Real.le_sqrt_of_sq_le
    convert hY using 1
    rw [← Real.rpow_mul_natCast hx₀.le]
    congr 1
    push_cast
    ring
  have hMX := hp.trans (hroot M hMδ)
  have hNX := hp.trans (hroot N hNδ)
  have hDHroot : (D:ℝ) * Real.sqrt H ≤ (H:ℝ)/ℓ^p := by
    have hd : (D:ℝ) ≤ (H:ℝ)^(1/2-δ) := Nat.floor_le (by positivity)
    calc
      _ ≤ (H:ℝ)^(1/2-δ) * Real.sqrt H := mul_le_mul_of_nonneg_right hd (Real.sqrt_nonneg _)
      _ = (H:ℝ)/(H:ℝ)^δ := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx₀, show 1/2-δ+1/2=1-δ by ring,
          Real.rpow_sub hx₀, Real.rpow_one]
      _ ≤ _ := div_le_div_of_nonneg_left (Nat.cast_nonneg H) (by positivity) hp
  have hA₁ : (M:ℝ)*N/T ≤ 2*H/ℓ^p := by
    apply (div_le_div_iff₀ hT₀ (by positivity : 0 < ℓ^p)).mpr
    convert mul_le_mul hXMN hTl (by positivity) (by positivity) using 1; ring
  have hA₂ : (M:ℝ)*Real.sqrt N ≤ (H:ℝ)/ℓ^p := by
    apply (le_div_iff₀ (by positivity : 0 < ℓ^p)).mpr
    calc
      _ ≤ (M:ℝ)*Real.sqrt N*Real.sqrt N := by gcongr
      _ ≤ H := by rw [mul_assoc,Real.mul_self_sqrt (Nat.cast_nonneg N)]; exact hXMN
  have hA₃ : (N:ℝ)*Real.sqrt M ≤ (H:ℝ)/ℓ^p := by
    apply (le_div_iff₀ (by positivity : 0 < ℓ^p)).mpr
    calc
      _ ≤ (N:ℝ)*Real.sqrt M*Real.sqrt M := by gcongr
      _ ≤ H := by rw [mul_assoc,Real.mul_self_sqrt (Nat.cast_nonneg M),mul_comm]; exact hXMN
  have hA₄ : (D:ℝ)*(Real.sqrt M*Real.sqrt N) ≤ (H:ℝ)/ℓ^p := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg M)]
    exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hXMN) (Nat.cast_nonneg D)).trans hDHroot
  show (M:ℝ)*N/T + M*Real.sqrt N + N*Real.sqrt M + D*(Real.sqrt M*Real.sqrt N) ≤
      5*H/ℓ^p
  exact
    (add_le_add (add_le_add (add_le_add hA₁ hA₂) hA₃) hA₄).trans_eq (by ring)

set_option maxHeartbeats 3000000 in
private theorem unweighted_at {a A P H M N : ℕ} {δ : ℝ} {B F : ℕ → ℝ}
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1/10000) (hH : 2 ≤ H) (hl : 4000 ≤ Real.log H)
    (hp : Real.log H ^ conductorCut A ≤ (H:ℝ)^δ)
    (hP : Real.log H ^ P ≤ (H:ℝ)^(1/8:ℝ))
    (hM : 1 ≤ M) (hN : 1 ≤ N) (hNlo : (H:ℝ)^(59/1000:ℝ) ≤ N)
    (hNhi : (N:ℝ) ≤ (H:ℝ)^(3/8:ℝ)) (hMN : M*N ≤ H)
    (hNM : (H:ℝ)/Real.log H ^ P ≤ (M:ℝ)*N)
    (hB : ∀ m ∈ Ioc M (2*M), |B m| ≤ (Real.log H*(m.divisors.card:ℝ))^6)
    (hF : ∀ n ∈ Ioc N (2*N), |F n| ≤ (Real.log H*(n.divisors.card:ℝ))^6)
    (hSW : Pascal.Prime.SW H N (2*conductorCut A) 2 (2*conductorCut A) F) :
    (∑ q ∈ moduli a H δ, |Pascal.Prime.rectangle a q M N B F|) ≤
      (H:ℝ)/Real.log H^A := by
  let p := conductorCut A
  let ℓ := Real.log H
  let D := ⌊(H:ℝ)^(1/2-δ)⌋₊
  let T := ⌊ℓ^p⌋₊
  have hx : (1:ℝ) ≤ H := by exact_mod_cast (by omega : 1 ≤ H)
  have hl₁ : 1 ≤ ℓ := by change 4000 ≤ ℓ at hl; linarith
  have hlp : 1 ≤ ℓ^p := one_le_pow₀ hl₁
  have hT : 1 ≤ T := Nat.le_floor (by simpa using hlp)
  have hTu : (T:ℝ) ≤ ℓ^p := Nat.floor_le (by positivity)
  have hD₀ : 1 ≤ D := Nat.le_floor (by simpa using Real.one_le_rpow hx (show 0 ≤ 1/2-δ by linarith))
  have hDH : D ≤ H := Nat.floor_le_of_le (by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx (show 1/2-δ ≤ 1 by linarith))
  have hMH : M ≤ H := (Nat.le_mul_of_pos_right M hN).trans hMN
  have hNH : N ≤ H := (Nat.le_mul_of_pos_left N hM).trans hMN
  have hXMN : (M:ℝ)*N ≤ H := by exact_mod_cast hMN
  have hsum := arithmetic_sum_bound hδ₁ hx hl₁ hp hP hN hNlo hNhi hMN hNM
  have hb := rectangle_energy ((by omega : 0 < H)) hM hMH (by linarith) hB
  have hf := rectangle_energy ((by omega : 0 < H)) hN hNH (by linarith) hF
  have hlg : ((Nat.log 2 D + 1 : ℕ):ℝ) ≤ 4*ℓ := by
    have hh := SwitchSqrt.log2_le_two_log D hD₀
    have hlD := Real.log_le_log (Nat.cast_pos.mpr hD₀) (Nat.cast_le.mpr hDH : (D:ℝ) ≤ H)
    push_cast
    linarith
  have hφ := reciprocal_polylog H 0 (by omega) (Icc 1 D) (fun _ => 1)
    (Icc_subset_Icc le_rfl hDH) (by intro _ _; simp)
  simp only [Nat.cast_zero, zero_add, pow_one, abs_one, one_mul, one_div] at hφ
  have hφ' : (∑ k ∈ Icc 1 D, (k.totient:ℝ)⁻¹) ≤ 4*ℓ^2 := by
    apply hφ.trans
    unfold L
    have hh : 1+ℓ ≤ 2*ℓ := by linarith
    nlinarith only [pow_le_pow_left₀ (show 0 ≤ 1+ℓ by positivity) hh 2]
  apply (rectangles_le_primitive_blocks a D M N B F).trans
  calc
    _ ≤ ∑ k ∈ Icc 1 D, (k.totient:ℝ)⁻¹ * (900*H*ℓ^(energyPower+2)/ℓ^p) := by
      exact sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
        (conductor_sum_bound rfl hl₁ hDH hk hT hTu hXMN hx hb hf hSW hlg hsum) (by positivity)
    _ ≤ (4*ℓ^2)*(900*H*ℓ^(energyPower+2)/ℓ^p) := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right hφ' (by positivity)
    _ = 3600*(H:ℝ)/ℓ^(A+1) := by
      have he : p = (A+1) + (energyPower+2) + 2 := by dsimp [p,conductorCut]; omega
      rw [he,pow_add,pow_add]
      field_simp
      ring
    _ ≤ _ := by
      rw [pow_succ]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      have h := mul_le_mul_of_nonneg_right (show 3600 ≤ ℓ by linarith) (show 0 ≤ (H:ℝ)*ℓ^A by positivity)
      nlinarith only [h]

theorem eventually_unweighted (a A P : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1/10000) :
    ∀ᶠ H : ℕ in atTop, ∀ (M N : ℕ) (B F : ℕ → ℝ),
      1 ≤ M → 1 ≤ N → (H:ℝ)^(59/1000:ℝ) ≤ N → (N:ℝ) ≤ (H:ℝ)^(3/8:ℝ) →
      M*N ≤ H → (H:ℝ)/Real.log H ^ P ≤ (M:ℝ)*N →
      (∀ m ∈ Ioc M (2*M), |B m| ≤ (Real.log H*(m.divisors.card:ℝ))^6) →
      (∀ n ∈ Ioc N (2*N), |F n| ≤ (Real.log H*(n.divisors.card:ℝ))^6) →
      Pascal.Prime.SW H N (2*conductorCut A) 2 (2*conductorCut A) F →
      (∑ q ∈ moduli a H δ, |Pascal.Prime.rectangle a q M N B F|) ≤
        (H:ℝ)/Real.log H^A := by
  let p := conductorCut A
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop (2 : ℕ),hlog.eventually_ge_atTop 4000,
    TwinSwitch.Disp.log_le_power p δ hδ,
    TwinSwitch.Disp.log_le_power P (1/8) (by norm_num)]
    with H hH hl hp hP
  change 4000 ≤ Real.log H at hl
  rw [Real.rpow_natCast] at hp hP
  exact fun M N B F hM hN hNlo hNhi hMN hNM hB hF hSW =>
    unweighted_at hδ hδ₁ hH hl hp hP hM hN hNlo hNhi hMN hNM hB hF hSW

end

end Pascal.Low

end SourceLowUnweighted

end PsLibPLow066Scope

section PsLibPZero046Scope

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Goldbach-Proofs contributors, Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Zero046
-- at 7e36bd86704bf69029636c7bdbcd987c88472e0b. Shared sieve and
-- character estimates are imported only once, from the Wang sieve library.

-- Fixed-residue adaptation of ZeroBDH, ZeroTrimTotal, ZeroFinal.
section SourceZeroBDH

noncomputable section
open Finset Filter Real Goldbach.Dyadic2k.HighModulus TwinSwitch.Disp
open scoped Classical

namespace Pascal.Zero

open DistributionSieve.High.Zero

private def bdhEnergy : ℕ := shortLogCost + 1

def bdhCut (B A : ℕ) : ℕ := (4+(bdhEnergy+2)+bdhEnergy+r4TauLoss B)+(A*2)

private theorem masked_energy {H N K : ℕ} {F : ℕ → ℝ}
    (hN : 0 < N) (hNH : N ≤ H) (hl : 5 ≤ Real.log H)
    (hf : Pascal.ShortWeight H N K F) (r : ℕ) :
    (∑ n ∈ Ioc N (2*N), ‖hbMasked r (fun n => (F n:ℂ)) n‖^2) ≤
      (N:ℝ)*(Real.log H)^bdhEnergy := by
  have he := left_energy_six (hN.trans_le hNH) hl hN hNH hf
  refine le_trans ?_ (he.trans ?_)
  · apply sum_le_sum
    intro i hi
    have ht := tau_ge_one (hN.trans (mem_Ioc.mp hi).1)
    change ‖hbMasked r (fun n => (F n:ℂ)) i‖^2 ≤ (left F i)^2 * (i.divisors.card:ℝ)
    unfold hbMasked
    split_ifs
    · rw [Complex.norm_real,Real.norm_eq_abs,← left]
      exact le_mul_of_one_le_right (sq_nonneg _) ht
    · simp only [norm_zero,zero_pow (by decide : 2 ≠ 0)]
      positivity
  · rw [bdhEnergy,pow_succ]
    nlinarith only [mul_le_mul_of_nonneg_left (show 2 ≤ log H by linarith)
      (show 0 ≤ (N:ℝ)*log H^shortLogCost by positivity)]

private theorem two_terms {U N L V E : ℝ} {T : ℕ}
    (hn : 0 ≤ N) (hl : 2 ≤ L) (he : 0 ≤ E)
    (hu : U ≤ L^T) (hv : V ≤ L*N/L^T) (hen : E ≤ N*L^bdhEnergy) :
    U*(N/L^T)^2 + V*E ≤ N^2*L^(bdhEnergy+2)/L^T := by
  have hl₀ : 0 < L := by linarith
  have h₁ : U*(N/L^T)^2 ≤ N^2/L^T := by
    refine (mul_le_mul_of_nonneg_right hu (sq_nonneg _)).trans_eq ?_
    field_simp
  have h₂ : V*E ≤ N^2*L^(bdhEnergy+1)/L^T := by
    refine (mul_le_mul hv hen he (by positivity)).trans_eq ?_
    rw [pow_succ L bdhEnergy]
    ring
  refine (add_le_add h₁ h₂).trans ?_
  rw [← add_div,div_le_div_iff_of_pos_right (by positivity)]
  have h1 : 1 ≤ L := by linarith
  have hsum : 1+L^(bdhEnergy+1) ≤ L^(bdhEnergy+2) := by
    rw [show bdhEnergy+2 = (bdhEnergy+1)+1 by omega, pow_succ L (bdhEnergy+1)]
    nlinarith [one_le_pow₀ h1 (n := bdhEnergy+1)]
  simpa only [mul_add,mul_one] using mul_le_mul_of_nonneg_left hsum (sq_nonneg N)

private theorem bdh_absorb {B A : ℕ} {N L F U V E D W : ℝ}
    (hn : 0 ≤ N) (hl : 2 ≤ L) (hu₀ : 0 ≤ U) (hv₀ : 0 ≤ V)
    (he₀ : 0 ≤ E) (hd₀ : 0 ≤ D)
    (hf : F ≤ L^4) (hu : U ≤ L^(bdhCut B A)) (hv : V ≤ L*N/L^(bdhCut B A))
    (he : E ≤ N*L^bdhEnergy) (hd : D ≤ N*L^r4TauLoss B)
    (hw : W^2 ≤ F*(U*(N/L^(bdhCut B A))^2+V*E)*E*D) :
    W ≤ N^2/L^A := by
  have hl₀ : 0 < L := by linarith
  have ht := two_terms hn hl he₀ hu hv he
  apply le_of_sq_le_sq _ (by positivity)
  refine hw.trans ?_
  calc
    _ ≤ L^4*(N^2*L^(bdhEnergy+2)/L^(bdhCut B A))*(N*L^bdhEnergy)*(N*L^r4TauLoss B) := by
      refine mul_le_mul ?_ hd hd₀ (by positivity)
      refine mul_le_mul ?_ he he₀ (by positivity)
      exact mul_le_mul hf ht (by positivity) (by positivity)
    _ = _ := by
      rw [bdhCut,pow_add L (4+(bdhEnergy+2)+bdhEnergy+r4TauLoss B) (A*2),
        pow_add L (4+(bdhEnergy+2)+bdhEnergy) (r4TauLoss B),pow_mul L A 2]
      field_simp
      ring

private theorem bdh_of_energy {H N K B A : ℕ} {η : ℝ} {a : ℕ → ℂ}
    (ha : R4ShortAt H N (bdhCut B A) 2 (bdhCut B A) a)
    (hn : 0 < N) (hNH : N ≤ H) (hK : 0 < K)
    (he : ∀ r : ℕ, (∑ n ∈ Ioc N (2*N), ‖hbMasked r a n‖^2) ≤
      (N:ℝ)*(Real.log H)^bdhEnergy)
    (hl : 2 ≤ Real.log H) (hk : 3*(K:ℝ) ≤ Real.log H)
    (hc : 2*((K:ℝ)^2+4*(1+(2*Real.pi)^2)) ≤ Real.log H)
    (hk' : (K:ℝ) ≤ (H:ℝ)^η) (ht : (Real.log H)^bdhCut B A ≤ (H:ℝ)^η) :
    R4BDHAt H N K B A η a := by
  intro Y r hY hYN hr hrH S hs
  let T := bdhCut B A
  let L := Real.log H
  let U := ⌊L^T⌋₊
  have hl' : 1 ≤ L := by unfold L; linarith
  have hL := zero_lt_one.trans_le hl'
  have hp : 1 ≤ L^T := one_le_pow₀ hl'
  have hu : 1 ≤ U := Nat.le_floor (by simpa using hp)
  have hu' : (U:ℝ) ≤ L^T := Nat.floor_le (by positivity)
  have hu'' : L^T ≤ 2*(U:ℝ) := by
    have huR : (1:ℝ) ≤ U := by exact_mod_cast hu
    have h := Nat.lt_floor_add_one (L^T)
    change L^T < (U:ℝ)+1 at h
    linarith
  have hKY : K*Y ≤ N := by
    exact_mod_cast ((mul_le_mul_of_nonneg_right hk' (Nat.cast_nonneg Y)).trans
      ((mul_comm _ _).trans_le hYN))
  have hKYH := hKY.trans hNH
  have hd : Y ≤ N := (Nat.le_mul_of_pos_left _ hK).trans hKY
  have hm : ((K*Y*r:ℕ):ℝ) ≤ (H:ℝ)^2 := by
    rw [pow_two]
    exact_mod_cast Nat.mul_le_mul hKYH hrH
  have hf : (1+Real.log ((K*Y:ℕ):ℝ))^2 ≤ L^4 := by
    have h₁ : Real.log ((K*Y:ℕ):ℝ) ≤ L :=
      Real.log_le_log (by positivity) (by exact_mod_cast hKYH)
    have h₂ : 1+Real.log ((K*Y:ℕ):ℝ) ≤ L^2 := by
      change 2 ≤ L at hl
      nlinarith
    have h₃ := pow_le_pow_left₀ (add_nonneg zero_le_one (Real.log_natCast_nonneg _)) h₂ 2
    rwa [← pow_mul] at h₃
  have hsieve := r4_sieve_cost (zero_lt_one.trans_le hp) hu''
    ((mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg Y)).trans hYN) hc
  have hv : 0 ≤ hbSieveCost Y K U ((2*N:ℕ):ℝ) := by unfold hbSieveCost; positivity
  have hw := ha.weighted_variance hY hK hu hu' hr hm S hs N (2*N) (by positivity) B
  have htau : 0 ≤ hbTauBudget (2*N) Y K B := by
    have := Real.log_natCast_nonneg (K*Y)
    unfold hbTauBudget
    positivity
  exact bdh_absorb (B := B) (A := A) (Nat.cast_nonneg N) hl (Nat.cast_nonneg U)
    hv (sum_nonneg (fun _ _ => sq_nonneg _)) htau hf hu' hsieve (he r)
    (r4_tau_cost hY hK hd hKYH hl hk B) hw

 
theorem eventually_bdh (B A : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ H : ℕ in atTop, ∀ (N K : ℕ) (F : ℕ → ℝ), 0 < N → N ≤ H →
      Pascal.ShortWeight H N K F →
      Pascal.Prime.SW H N (bdhCut B A) 2 (bdhCut B A) F →
      R4BDHAt H N 2 B A η (fun n => (F n:ℂ)) := by
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hlog.eventually_ge_atTop 6,
    hlog.eventually_ge_atTop (2*((2:ℝ)^2+4*(1+(2*Real.pi)^2))),
    log_le_power (bdhCut B A) η hη,log_le_power 1 η hη] with H hl hc ht hk
  change 6 ≤ log H at hl
  change 2*((2:ℝ)^2+4*(1+(2*Real.pi)^2)) ≤ log H at hc
  rw [Real.rpow_natCast] at ht
  intro N K F hN hNH hf hs
  have hk' : (2:ℝ) ≤ (H:ℝ)^η := (by linarith : (2:ℝ) ≤ log H).trans (by simpa using hk)
  exact bdh_of_energy (K:=2) hs hN hNH (by decide) (masked_energy hN hNH (by linarith) hf)
    (by linarith) (by norm_num; exact hl) (by simpa using hc) (by simpa using hk') ht

end Pascal.Zero
end

end SourceZeroBDH

section SourceZeroTrimTotal

noncomputable section
open Finset Filter Real TwinSwitch.Disp
open scoped Classical

namespace Pascal.Zero

open DistributionSieve.High.Zero

theorem count_moduli_le {ι : Type} [DecidableEq ι] {H Q B : ℕ}
    (hH : 0 < H) (hl : 5 ≤ log H) (hQ : 0 < Q) (hQH : Q ≤ H)
    (I : Finset ι) (mods : ι → Finset ℕ)
    (hW : ∀ b ∈ I, mods b ⊆ Icc Q (2*Q))
    (hmult : ∀ q ∈ Icc Q (2*Q), ((I.filter (fun b => q ∈ mods b)).card:ℝ) ≤
      (q.divisors.card:ℝ)^B) :
    (∑ b ∈ I, ((mods b).card:ℝ)) ≤ 2*(Q:ℝ)*log H^(2*2^B:ℕ) := by
  have h₁ (b : ι) (hb : b ∈ I) :
      ((mods b).card:ℝ) = ∑ q ∈ Icc Q (2*Q), if q ∈ mods b then 1 else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (hW b hb)]
    simp
  calc
    _ = ∑ b ∈ I,∑ q ∈ Icc Q (2*Q), if q ∈ mods b then 1 else 0 := sum_congr rfl h₁
    _ = ∑ q ∈ Icc Q (2*Q), ((I.filter (fun b => q ∈ mods b)).card:ℝ) := by
      rw [sum_comm]
      exact sum_congr rfl fun q _ => by rw [← sum_filter]; simp
    _ ≤ ∑ q ∈ Icc Q (2*Q), (q.divisors.card:ℝ)^B := sum_le_sum hmult
    _ ≤ ∑ q ∈ Icc 1 (2*Q), (q.divisors.card:ℝ)^B :=
      sum_le_sum_of_subset_of_nonneg
        (fun q hq => mem_Icc.mpr ⟨hQ.trans_le (mem_Icc.mp hq).1,(mem_Icc.mp hq).2⟩)
        (fun _ _ _ => by positivity)
    _ ≤ _ := by
      have hh := small_log hH hl (show 0 < 2*Q by omega) (show 2*Q ≤ 4*(H*H) by nlinarith)
      have h := (DistributionSieve.High.divisor_moment B (show 0 < 2*Q by omega)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
          (by linarith [Real.log_natCast_nonneg (2*Q)]) hh (2^B)) (Nat.cast_nonneg _))
      simpa only [← pow_mul,Nat.cast_mul,Nat.cast_ofNat] using h

def trimCut (A J B : ℕ) : ℕ := shortLogCost+logCost J+2*2^B+1+A

theorem sum_trim_error (A J B : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ H : ℕ in atTop, ∀ (M N Q D K : ℕ), 0 < N → N ≤ H → 0 < Q →
    0 < D → D ≤ H*H → trimCut A J B ≤ K → (Q:ℝ)*(H:ℝ)^η ≤ N →
    ∀ {ι : Type} [DecidableEq ι] (I : Finset ι) (mods : ι → Finset ℕ),
    (∀ b ∈ I, mods b ⊆ Icc Q (2*Q)) →
    (∀ q ∈ Icc Q (2*Q), ((I.filter (fun b => q ∈ mods b)).card:ℝ) ≤
      (q.divisors.card:ℝ)^B) →
    ∀ (T : Finset ℕ), T ⊆ Icc D (4*D) → ∀ (β : ι → ℕ → ℂ) (F : ℕ → ℝ),
    (∀ b ∈ I, ∀ t ∈ T, ‖β b t‖ ≤ (t.divisors.card:ℝ)^J) →
    (∀ b ∈ I, ∀ t ∈ T, β b t ≠ 0 → Pascal.RoughAt (log H^K) t) →
    Pascal.ShortWeight H N K F →
    (∑ b ∈ I,∑ q ∈ mods b,‖fullZero M N T (β b) F q - goodZero M N T (β b) F q‖) ≤
      (M:ℝ)*(N:ℝ)^2/(Q*log H^A) := by
  let L := trimCut A J B
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hlog.eventually_ge_atTop (2048:ℝ),log_le_power (L+1:ℕ) η hη] with H hl hh
  change 2048 ≤ log H at hl
  rw [Real.rpow_natCast,pow_succ'] at hh
  have hₗ : 5 ≤ log H := by linarith
  have h₁ : 1 ≤ log H := by linarith
  have hₚ : 1 ≤ log H^L := one_le_pow₀ h₁
  have hw : 0 < log H^L := by positivity
  have hpow : 2*log H^L ≤ (H:ℝ)^η :=
    (mul_le_mul_of_nonneg_right (show 2 ≤ log H by linarith) hw.le).trans hh
  intro M N Q D K hN hNH hQ hD hDH hK hgeom ι _ I mods hW hmult T hT β F hβ hβR hF
  have hQH : Q ≤ H := by
    have h : 1 ≤ (H:ℝ)^η := (by linarith : (1:ℝ) ≤ 2*log H^L).trans hpow
    exact (Nat.cast_le.mp ((le_mul_of_one_le_right (Nat.cast_nonneg Q) h).trans hgeom)).trans hNH
  let C : ℝ := 1024*(M:ℝ)*(N:ℝ)^2*log H^(shortLogCost+logCost J)/((Q:ℝ)^2*log H^L)
  have hC : 0 ≤ C := by unfold C; positivity
  have hrow (b : ι) (hb : b ∈ I) (q : ℕ) (hq : q ∈ mods b) :
      ‖fullZero M N T (β b) F q - goodZero M N T (β b) F q‖ ≤ C := by
    have hq' := mem_Icc.mp (hW b hb hq)
    have hqL : (q:ℝ)*log H^L ≤ N := by
      calc
        _ ≤ (2*(Q:ℝ))*log H^L := mul_le_mul_of_nonneg_right (by exact_mod_cast hq'.2) hw.le
        _ = (Q:ℝ)*(2*log H^L) := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg Q)).trans hgeom
    refine (trim_row_le (hN.trans_le hNH) hₗ hN hNH hD hDH (hQ.trans_le hq'.1) hqL
      (show 0 < L by unfold L trimCut; omega) hK hT (hβ b hb) (hβR b hb) hF).trans ?_
    unfold C
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Nat.cast_nonneg Q) (Nat.cast_le.mpr hq'.1) 2) hw.le)
  calc
    _ ≤ ∑ b ∈ I,∑ q ∈ mods b,C :=
      sum_le_sum fun b hb => sum_le_sum fun q hq => hrow b hb q hq
    _ = (∑ b ∈ I, ((mods b).card:ℝ))*C := by simp [sum_mul,nsmul_eq_mul]
    _ ≤ (2*(Q:ℝ)*log H^(2*2^B:ℕ))*C :=
      mul_le_mul_of_nonneg_right (count_moduli_le (hN.trans_le hNH) hₗ hQ hQH I mods hW hmult) hC
    _ = (2048:ℝ)*((M:ℝ)*(N:ℝ)^2/(Q*log H^A*log H)) := by
      dsimp [C,L,trimCut]
      simp only [pow_add,pow_one]
      field_simp
      ring
    _ ≤ _ := by
      rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
      have hnonneg : 0 ≤ (M:ℝ)*(N:ℝ)^2*(Q*log H^A) := by positivity
      nlinarith only [mul_le_mul_of_nonneg_right hl hnonneg]

end Pascal.Zero
end

end SourceZeroTrimTotal

section SourceZeroFinal

noncomputable section
open Finset Filter Real TwinSwitch.ETwo TwinSwitch.Disp
open scoped Classical

namespace Pascal.Zero

def swCut (A J B : ℕ) : ℕ := bdhCut B (A+1+2*2^J+1)

 
theorem eventually_zero_error (A J B : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ H : ℕ in atTop,
    ∀ M N Q R S K : ℕ, 0 < N → N ≤ H → 0 < Q → 0 < R*S → 4*(R*S) ≤ H →
    trimCut (A+1) J B ≤ K → (Q:ℝ)*(H:ℝ)^η ≤ N →
    ∀ {ι : Type} [DecidableEq ι] (I : Finset ι) (mods : ι → Finset ℕ),
    (∀ b ∈ I, mods b ⊆ Icc Q (2*Q)) →
    (∀ q ∈ Icc Q (2*Q), ((I.filter (fun b => q ∈ mods b)).card:ℝ) ≤
      (q.divisors.card:ℝ)^B) →
    ∀ (β : ι → ℕ → ℂ) (F : ℕ → ℝ),
    (∀ b ∈ I, Pascal.ColumnWeight H R S J K (β b)) →
    Pascal.ShortWeight H N K F →
    Pascal.Prime.SW H N (swCut A J B) 2 (swCut A J B) F →
    (∑ b ∈ I,∑ q ∈ mods b,(goodZero M N (bulkT R S) (β b) F q -
      mean M N (bulkT R S) (β b) F q).re) ≤ (M:ℝ)*(N:ℝ)^2/(Q*log H^A) := by
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_bdh B (A+1+2*2^J+1) hη,sum_trim_error (A+1) J B hη,
    hlog.eventually_ge_atTop (3:ℝ),hlog.eventually_ge_atTop ((2:ℝ)^(2*2^J:ℕ))]
    with H hbdh htrim hl hlj
  change 3 ≤ log H at hl
  intro M N Q R S K hN hNH hQ hRS hRSH hK hgeom ι _ I mods hW hmult β F hβ hF hsw
  let T := bulkT R S
  have hT : T ⊆ Icc (R*S) (4*(R*S)) := filter_subset ..
  have htH : T ⊆ Ioc 0 H := fun t ht => mem_Ioc.mpr
    ⟨hRS.trans_le (mem_Icc.mp (hT ht)).1,(mem_Icc.mp (hT ht)).2.trans hRSH⟩
  have hb := sum_full_mean_le (A:=A+1) (M:=M) I mods (hN.trans_le hNH) hQ hW hmult hgeom F
    (hbdh N K F hN hNH hF hsw) hlj T htH β (fun b hb => (hβ b hb).size)
  have ht := htrim M N Q (R*S) K hN hNH hQ hRS (by nlinarith) hK hgeom
    I mods hW hmult T hT β F (fun b hb => (hβ b hb).size) (fun b hb => (hβ b hb).rough) hF
  calc
    _ ≤ ∑ b ∈ I,∑ q ∈ mods b, ((fullZero M N T (β b) F q - mean M N T (β b) F q).re +
        ‖fullZero M N T (β b) F q - goodZero M N T (β b) F q‖) := by
      refine sum_le_sum fun b _ => sum_le_sum fun q _ => ?_
      have hh := Complex.re_le_norm (-(fullZero M N T (β b) F q - goodZero M N T (β b) F q))
      simp only [Complex.sub_re,Complex.neg_re,norm_neg] at *
      linarith
    _ ≤ (2*(M:ℝ)/Q)*((N:ℝ)^2/log H^(A+1)) +
        (M:ℝ)*(N:ℝ)^2/(Q*log H^(A+1)) := by simp only [sum_add_distrib]; exact add_le_add hb ht
    _ = 3*((M:ℝ)*(N:ℝ)^2/(Q*log H^A*log H)) := by rw [pow_succ]; ring
    _ ≤ _ := by
      rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
      have hnonneg : 0 ≤ (M:ℝ)*(N:ℝ)^2*(Q*log H^A) := by positivity
      nlinarith only [mul_le_mul_of_nonneg_right hl hnonneg]

end Pascal.Zero
end

end SourceZeroFinal

end PsLibPZero046Scope
