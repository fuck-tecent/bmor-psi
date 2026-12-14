import Mathlib
import Conjectures.Goldbach.WorstNumeratorQuadraticMean.Goldbach19.DyadicBoxes
import Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.SieveGh011
import Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Base023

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
