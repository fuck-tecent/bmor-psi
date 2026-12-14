import Conjectures.TwinPrimes.RefinedChenCount1715218.IssuedScale
import Conjectures.TwinPrimes.RefinedChenCount1715218.IssuedChars
import Conjectures.TwinPrimes.RefinedChenCount1715218.IssuedPhase
import Conjectures.TwinPrimes.RefinedChenCount1715218.IssuedMass
import Conjectures.TwinPrimes.RefinedChenCount1715218.IssuedCore
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispPower
import Conjectures.Goldbach.WeakChen17693SmallFactorTail.ExceptionalModuli
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispDyad

/-
Adapted from the Goldbach-Proofs contributors, Apache-2.0.
Sources at ef86c8cf0973cda7d79612cc4c2e2555dd69f720 are listed below.
The small conductor estimates here use CosetLograngeAp, as in
PrimeSquareMinusTwoUpperSieve. Local dispersion declarations are renamed.
-/


open TwinSwitch.Disp

section ReboundDispS2Bad

-- Adapted from Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispS2Bad
section PartDispS2Project

open Finset SwitchSqrt
open scoped Classical ComplexConjugate

namespace TwinSwitch.RChenDisp

noncomputable section

lemma conj_primitiveCharacterMass (f i j : ℕ) :
    conj (primitiveCharacterMass f i j) = primitiveCharacterMass f i j := by
  classical
  by_cases hf : f = 0
  · simp [primitiveCharacterMass,hf]
  let : NeZero f := ⟨hf⟩
  let P := (univ : Finset (DirichletCharacter ℂ f)).filter DirichletCharacter.IsPrimitive
  have hm (χ : DirichletCharacter ℂ f) (hχ : χ ∈ P) : χ⁻¹ ∈ P :=
    mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hχ).2.inv⟩
  have he : primitiveCharacterMass f i j =
      ∑ χ ∈ P, conj (χ (i : ZMod f)) * χ (j : ZMod f) := by
    rw [primitiveCharacterMass,dite_eq_right hf]
  rw [he,map_sum]
  refine sum_bij (fun χ _ => χ⁻¹) hm ?_ ?_ ?_
  · exact fun _ _ _ _ h => inv_injective h
  · exact fun χ hχ => ⟨χ⁻¹,hm χ hχ,inv_inv _⟩
  · intro χ _
    rw [← MulChar.star_apply',← MulChar.star_apply',map_mul]
    rfl

 
lemma proj_expansion (I : Finset ℕ) (L q i : ℕ)
    (hq : 0 < q) (hi : Nat.Coprime i q) (hI : ∀ j ∈ I, Nat.Coprime j q) :
    proj I L q i = (1 / (q.totient : ℂ)) *
      ∑ f ∈ (Icc 1 L).filter (fun f => f ∣ q), ∑ j ∈ I, primitiveCharacterMass f i j := by
  classical
  let : NeZero q := ⟨hq.ne'⟩
  let A := (univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.conductor ≤ L)
  let F := fun χ : DirichletCharacter ℂ q =>
    ∑ j ∈ I, conj (χ (i : ZMod q)) * χ (j : ZMod q)
  have hex : proj I L q i = (1 / (q.totient : ℂ)) * ∑ χ ∈ A, F χ := by
    rw [proj_eq,classPartial]
    unfold A
    rw [sum_filter,mul_sum]
    refine sum_congr rfl ?_
    intro χ _
    unfold F
    rw [← mul_sum]
    split_ifs <;> ring
  have hfs : q.divisors.filter (· ≤ L) = (Icc 1 L).filter (fun f => f ∣ q) := by
    ext f
    simp only [mem_filter, Nat.mem_divisors, mem_Icc]
    constructor
    · rintro ⟨⟨hf,_⟩,hl⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hf hq,hl⟩,hf⟩
    · rintro ⟨⟨_,hl⟩,hf⟩
      exact ⟨⟨hf,hq.ne'⟩,hl⟩
  rw [hex]
  unfold A
  rw [sum_by_conductor (· ≤ L) F,hfs]
  congr 1
  refine sum_congr rfl ?_
  intro f hf
  have hfd := (mem_filter.mp hf).2
  have hf0 : f ≠ 0 := by have := (mem_Icc.mp (mem_filter.mp hf).1).1; omega
  let : NeZero f := ⟨hf0⟩
  unfold F
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro j hj
  rw [primitiveCharacterMass,dite_eq_right hf0]
  refine sum_congr rfl ?_
  intro χ _
  simp only [induced,dite_eq_left hfd, changeLevel_apply_nat hfd χ hi,
    changeLevel_apply_nat hfd χ (hI j hj)]

lemma s2Coeff_expansion (I : Finset ℕ) (L q s i : ℕ)
    (hq : 0 < q) (hi : Nat.Coprime i q) (hI : ∀ j ∈ I, Nat.Coprime j q) :
    s2Coeff I L q s i = (1 / ((q*s).totient : ℂ)) *
      ∑ f ∈ (Icc 1 L).filter (fun f => f ∣ q), ∑ j ∈ I, primitiveCharacterMass f i j := by
  have hφ : (q.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hq).ne'
  rw [s2Coeff, proj_expansion I L q i hq hi hI]
  simp only [map_mul,map_div₀,map_one,map_natCast,map_sum,conj_primitiveCharacterMass]
  rw [← mul_assoc]
  congr 1
  field_simp

lemma norm_s2Coeff_le (I : Finset ℕ) (L q s i : ℕ)
    (hq : 0 < q) (hi : Nat.Coprime i q) (hI : ∀ j ∈ I, Nat.Coprime j q) :
    ‖s2Coeff I L q s i‖ ≤ ((I.card : ℝ) * L^2) / ((q*s).totient : ℝ) := by
  rw [s2Coeff_expansion I L q s i hq hi hI, norm_mul, norm_div, norm_one,
    Complex.norm_natCast, div_eq_mul_inv, one_mul, div_eq_mul_inv, mul_comm]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  let D := (Icc 1 L).filter fun f => f ∣ q
  have hc : D.card ≤ L :=
    (card_filter_le _ _).trans (by simp [Nat.card_Icc])
  calc
    _ ≤ ∑ _f ∈ D, ∑ _j ∈ I, (L : ℝ) := by
      refine (norm_sum_le _ _).trans (sum_le_sum ?_)
      intro f hf
      refine (norm_sum_le _ _).trans (sum_le_sum ?_)
      intro j _
      exact (norm_primitiveCharacterMass_le _ _ _).trans
        (Nat.cast_le.mpr (mem_Icc.mp (mem_filter.mp hf).1).2)
    _ = (D.card : ℝ) * ((I.card : ℝ) * L) := by simp [nsmul_eq_mul]
    _ ≤ (L : ℝ) * ((I.card : ℝ) * L) := by gcongr
    _ = _ := by ring

end
end TwinSwitch.RChenDisp

end PartDispS2Project

section PartDispS2Rows

open Finset SwitchSqrt
open scoped Classical ComplexConjugate

namespace TwinSwitch.RChenDisp

 
structure S2Good (I T : Finset ℕ) (Q R L W : ℕ) : Prop where
  hQ : 1 ≤ Q
  hR : 1 ≤ R
  hW : L < W
  short : ∀ i ∈ I, Nat.Prime i ∧ 3*Q < i ∧ 4*R < i
  secondary : ∀ s ∈ T, s ∈ Icc R (4*R) ∧ Odd s ∧ ∀ p : ℕ, p.Prime → p ∣ s → W ≤ p

namespace S2Good

variable {I T : Finset ℕ} {Q R L W : ℕ}

lemma mod_pos {q : ℕ} (hq : q ∈ RChenETwo.qWindow Q) : 0 < q :=
  (mem_Icc.mp (mem_filter.mp hq).1).1

lemma sec_pos (g : S2Good I T Q R L W) {s : ℕ} (hs : s ∈ T) : 0 < s :=
  g.hR.trans (mem_Icc.mp (g.secondary s hs).1).1

lemma short_main (g : S2Good I T Q R L W) {q : ℕ} (hq : q ∈ RChenETwo.qWindow Q)
    (i : ℕ) (hi : i ∈ I) : Nat.Coprime i q := by
  apply (g.short i hi).1.coprime_iff_not_dvd.mpr
  intro hd
  exact (not_le.mpr (g.short i hi).2.1) ((Nat.le_of_dvd (mod_pos hq) hd).trans
    (mem_Icc.mp (mem_filter.mp hq).1).2)

lemma short_both (g : S2Good I T Q R L W) {q s : ℕ} (hq : q ∈ RChenETwo.qWindow Q)
    (hs : s ∈ T) (i : ℕ) (hi : i ∈ I) : Nat.Coprime i (q*s) := by
  refine Nat.coprime_mul_iff_right.mpr ⟨g.short_main hq i hi, (g.short i hi).1.coprime_iff_not_dvd.mpr ?_⟩
  intro hd
  exact (not_le.mpr (g.short i hi).2.2) ((Nat.le_of_dvd (g.sec_pos hs) hd).trans
    (mem_Icc.mp (g.secondary s hs).1).2)

lemma conductor (g : S2Good I T Q R L W) {q s : ℕ} (hq : q ∈ RChenETwo.qWindow Q) (hs : s ∈ T)
    (f : ℕ) (hf : f ≤ L) (hfd : f ∣ q*s) : f ∣ q := by
  have hf0 : 0 < f := Nat.pos_of_dvd_of_pos hfd (Nat.mul_pos (mod_pos hq) (g.sec_pos hs))
  have hfs : Nat.Coprime f s := by
    by_contra h
    obtain ⟨p,hp,hpf,hps⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have hpW := (g.secondary s hs).2.2 p hp hps
    exact (not_le.mpr g.hW) (hpW.trans ((Nat.le_of_dvd hf0 hpf).trans hf))
  exact hfs.dvd_of_dvd_mul_right hfd

lemma projected (g : S2Good I T Q R L W) {q r s i m : ℕ}
    (hq : q ∈ RChenETwo.qWindow Q) (hs : s ∈ T) (hi : i ∈ I) (hmi : m*i ≡ 2 [MOD q*r]) :
    conj (dispLow I L (q*s) m) =
      if Nat.Coprime m s then s2Coeff I L q s i else 0 := by
  have hq0 := mod_pos hq
  let : NeZero q := ⟨hq0.ne'⟩
  let : NeZero (q*s) := ⟨(Nat.mul_pos hq0 (g.sec_pos hs)).ne'⟩
  have hodd := (mem_filter.mp hq).2.2
  have hmq : (m : ZMod q) * (i : ZMod q) = (2 : ZMod q) := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hmi.of_dvd (dvd_mul_right q r))
  have hut : IsUnit (2 : ZMod q) :=
    (ZMod.isUnit_iff_coprime 2 q).mpr (Nat.coprime_two_left.mpr hodd)
  have hum : IsUnit (m : ZMod q) := isUnit_of_mul_isUnit_left (hmq.symm ▸ hut)
  have hmc : Nat.Coprime m q := (ZMod.isUnit_iff_coprime _ _).mp hum
  have he : (2 : ZMod q) * (m : ZMod q)⁻¹ = (i : ZMod q) := by
    rw [← hmq,mul_comm (m : ZMod q),mul_assoc,ZMod.mul_inv_of_unit _ hum,mul_one]
  rw [dispLow_eq]
  split_ifs with hm
  · have hc : Nat.Coprime m (q*s) := Nat.coprime_mul_iff_right.mpr ⟨hmc,hm⟩
    have hu : IsUnit (i : ZMod q) := (ZMod.isUnit_iff_coprime _ _).mpr (g.short_main hq i hi)
    rw [lowRow_changeLevel I (dvd_mul_right q s) (g.conductor hq hs)
      (hodd.mul (g.secondary s hs).2.1) (g.short_both hq hs) hc,
      lowRow_eq_lowClass_mul I L m hodd hmc, he, ← classPartial_eq_lowClass I L hu,
      s2Coeff,proj_eq,map_mul,map_div₀,map_natCast,map_natCast]
  · have hn : ¬ Nat.Coprime m (q*s) := fun h => hm (Nat.coprime_mul_iff_right.mp h).2
    rw [lowRow_eq_zero_of_not_coprime I L m hn,map_zero]

end S2Good

noncomputable section

def s2Functional (I T : Finset ℕ) (β : ℕ → ℂ) (Q L : ℕ)
    (V : ℕ → ℕ → ℕ → ℕ → ℂ) : ℂ :=
  ∑ q ∈ RChenETwo.qWindow Q, bumpC ((q : ℝ)/Q) *
    ∑ r ∈ T, ∑ s ∈ T, β r * conj (β s) *
      ∑ i ∈ I, s2Coeff I L q s i * V q r s i

def s2Progression (M q r _s i : ℕ) : ℂ :=
  ∑ m ∈ (Icc 1 (3*M)).filter (fun m => m*i ≡ 2 [MOD q*r]), bumpC ((m : ℝ)/M)

def s2Bad (M q r s i : ℕ) : ℂ :=
  ∑ m ∈ (Icc 1 (3*M)).filter (fun m => m*i ≡ 2 [MOD q*r] ∧ ¬Nat.Coprime m s), bumpC ((m : ℝ)/M)

lemma mixedTwo_eq {I T : Finset ℕ} {Q R L W : ℕ} (g : S2Good I T Q R L W)
    (β : ℕ → ℂ) (M : ℕ) :
    mixedTwo I T β Q M L =
      s2Functional I T β Q L (fun q r s i => s2Progression M q r s i - s2Bad M q r s i) := by
  classical
  unfold mixedTwo s2Functional
  refine sum_congr rfl ?_
  intro q hq
  congr 1
  simp_rw [lin_comb_expand,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro r _
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro s hs
  simp only [countRow,card_eq_sum_indicators, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro i hi
  simp only [s2Progression,s2Bad,sum_filter,← sum_sub_distrib,mul_sum]
  refine sum_congr rfl ?_
  intro m _
  by_cases hmi : m*i ≡ 2 [MOD q*r]
  · rw [g.projected hq hs hi hmi]
    change m*i % (q*r) = 2 % (q*r) at hmi
    by_cases hc : Nat.Coprime m s
    · rw [ite_eq_left hc]
      simp [hmi,hc,Nat.ModEq]
      ring
    · rw [ite_eq_right hc]
      simp [hmi,hc,Nat.ModEq]
  · change ¬ m*i % (q*r) = 2 % (q*r) at hmi
    simp [hmi,Nat.ModEq]

end
end TwinSwitch.RChenDisp

end PartDispS2Rows

section PartDispS2Poisson

open Finset SwitchSqrt
open scoped Classical ComplexConjugate

namespace TwinSwitch.RChenDisp

noncomputable section

def s2Zero (M q r _s _i : ℕ) : ℂ := (M : ℂ) / (q*r) * bumpHat 0

def s2Freq (M H q r _s i : ℕ) : ℂ :=
  (1 : ℂ) / (q*r) * ∑ h ∈ firstFrequencyIndices H,
    bumpHat ((h : ℝ)*M/((q : ℝ)*r)) * firstFrequencyPhase i r (2*h) q

def s2Tail (M H q r s i : ℕ) : ℂ :=
  s2Progression M q r s i - (s2Zero M q r s i + (M : ℂ) * s2Freq M H q r s i)

lemma s2_residue {q r i m : ℕ} (hd : 0 < q*r) (hi : Nat.Coprime i (q*r)) :
    m*i ≡ 2 [MOD q*r] ↔
      (m : ℤ) ≡ ((2 * WeakChen17693.rChen_zmodInvNat (q*r) i : ℕ) : ℤ) [ZMOD ((q*r : ℕ) : ℤ)] := by
  rw [Int.natCast_modEq_iff]
  have hmi : 2 * WeakChen17693.rChen_zmodInvNat (q*r) i * i ≡ 2 [MOD q*r] := by
    rw [mul_assoc, mul_comm _ i]
    simpa only [mul_one] using (inverse_mul_modEq hd hi).mul_left 2
  exact ⟨fun h => Nat.ModEq.cancel_right_of_coprime hi.symm.gcd_eq_one (h.trans hmi.symm),
    fun h => (h.mul_right i).trans hmi⟩

lemma s2_phase {q r i : ℕ} (hd : 0 < q*r) (h : ℤ) :
    eC ((h : ℝ) * ((((2 * WeakChen17693.rChen_zmodInvNat (q*r) i : ℕ) : ℤ) : ℝ) - 0) /
       ((q*r : ℕ) : ℝ)) = firstFrequencyPhase i r (2*h) q := by
  let : NeZero (q*r) := ⟨hd.ne'⟩
  rw [firstFrequencyPhase,dite_eq_right hd.ne',inversePhase,WeakChen17693.rChen_zmodInvNat_eq]
  congr 1
  push_cast
  ring

lemma s2_split_frequency {q r : ℕ} (hd : 0 < q*r) (M H i s : ℕ) :
    (((M : ℝ)/(q*r : ℕ) : ℝ) : ℂ) *
        (∑ h ∈ Icc (-(H : ℤ)) (H : ℤ),
          bumpHat ((h : ℝ)*M/((q*r : ℕ) : ℝ)) *
          eC ((h : ℝ) * ((((2 * WeakChen17693.rChen_zmodInvNat (q*r) i : ℕ) : ℤ) : ℝ) - 0) /
            ((q*r : ℕ) : ℝ))) =
      s2Zero M q r s i + (M : ℂ) * s2Freq M H q r s i := by
  let g := fun h : ℤ =>
    bumpHat ((h : ℝ)*M/((q*r : ℕ) : ℝ)) *
    eC ((h : ℝ) * ((((2 * WeakChen17693.rChen_zmodInvNat (q*r) i : ℕ) : ℤ) : ℝ) - 0) /
      ((q*r : ℕ) : ℝ))
  let J := Icc (-(H : ℤ)) (H : ℤ)
  have hJ : J.filter (· = 0) = {0} := by
    ext h
    simp only [J,mem_filter,mem_Icc,mem_singleton]
    omega
  have hsum : (∑ h ∈ J, g h) = bumpHat 0 +
      ∑ h ∈ firstFrequencyIndices H, bumpHat ((h : ℝ)*M/((q : ℝ)*r)) *
        firstFrequencyPhase i r (2*h) q := by
    rw [← sum_filter_add_sum_filter_not J (· = 0), hJ, sum_singleton]
    refine congrArg₂ (fun a b : ℂ => a + b) ?_ ?_
    · simp [g,eC_zero]
    · refine sum_congr rfl ?_
      intro h _
      dsimp only [g]
      rw [s2_phase hd,Nat.cast_mul]
  rw [hsum,s2Zero,s2Freq]
  push_cast
  ring

lemma s2_tail_estimate (P : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ (q r s i M H : ℕ), 0 < q → 0 < r → Nat.Coprime i (q*r) → 0 < M →
    ‖s2Tail M H q r s i‖ ≤
      C * (((q : ℝ)*r)/M) * (((q : ℝ)*r)/(((H+1 : ℕ) : ℝ)*M)) ^ P := by
  obtain ⟨C,hC,hPoisson⟩ := finite_poisson_bump P
  refine ⟨C,hC,?_⟩
  intro q r s i M H hq hr hi hM
  have hd := Nat.mul_pos hq hr
  have h := hPoisson (q*r) (3*M) H ((2 * WeakChen17693.rChen_zmodInvNat (q*r) i : ℕ) : ℤ)
    0 M hd le_rfl (by positivity) (by push_cast; linarith)
  have he : (Icc 1 (3*M)).filter (fun m => m*i ≡ 2 [MOD q*r]) =
      (Icc 1 (3*M)).filter (fun m : ℕ => (m : ℤ) ≡
        ((2 * WeakChen17693.rChen_zmodInvNat (q*r) i : ℕ) : ℤ) [ZMOD ((q*r : ℕ) : ℤ)]) := by
    ext m
    simp only [mem_filter, s2_residue hd hi]
  rw [s2_split_frequency hd M H i s,← he] at h
  simpa only [s2Tail,s2Progression,sub_zero,Nat.cast_mul] using h

lemma s2_zero_functional (I T : Finset ℕ) (β : ℕ → ℂ) (Q M L : ℕ) :
    s2Functional I T β Q L (s2Zero M) = zeroTwo I T β Q M L := by
  unfold s2Functional zeroTwo
  refine sum_congr rfl ?_
  intro q _
  congr 1
  refine sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_
  congr 1
  rw [mul_sum]
  refine sum_congr rfl ?_
  intro i _
  unfold s2Zero s2Coeff
  ring

end
end TwinSwitch.RChenDisp

end PartDispS2Poisson

section PartDispS2Frequency

open Finset SwitchSqrt
open scoped Classical ComplexConjugate

namespace TwinSwitch.RChenDisp
noncomputable section

private lemma frequency_order (I T : Finset ℕ) (Q H L : ℕ)
    (A : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℤ → ℂ)
    (hz : ∀ q, 2*q < Q → ∀ r s i f j h, A q r s i f j h = 0) :
    (∑ q ∈ RChenETwo.qWindow Q, ∑ r ∈ T, ∑ s ∈ T, ∑ i ∈ I,
      ∑ f ∈ (Icc 1 L).filter (fun f => f ∣ q), ∑ j ∈ I,
      ∑ h ∈ firstFrequencyIndices H, A q r s i f j h) =
    ∑ f ∈ Icc 1 L, ∑ i ∈ I, ∑ j ∈ I, ∑ r ∈ T, ∑ s ∈ T,
      ∑ h ∈ firstFrequencyIndices H,
      ∑ q ∈ (Icc 1 (3*Q)).filter (fun q => Odd q ∧ f ∣ q), A q r s i f j h := by
  let J := firstFrequencyIndices H
  let F := fun q : ℕ => (Icc 1 L).filter (fun f => f ∣ q)
  have h₁ (q : ℕ) :
      (∑ r ∈ T, ∑ s ∈ T, ∑ i ∈ I, ∑ f ∈ F q, ∑ j ∈ I, ∑ h ∈ J, A q r s i f j h) =
      ∑ f ∈ F q, ∑ i ∈ I, ∑ j ∈ I, ∑ r ∈ T, ∑ s ∈ T, ∑ h ∈ J, A q r s i f j h := by
    calc
      _ = ∑ f ∈ F q, ∑ r ∈ T, ∑ s ∈ T, ∑ i ∈ I, ∑ j ∈ I, ∑ h ∈ J,
          A q r s i f j h := by
        simpa only [sum_product] using
          (sum_comm (s := T ×ˢ T ×ˢ I) (t := F q)
            (f := fun a f => ∑ j ∈ I, ∑ h ∈ J, A q a.1 a.2.1 a.2.2 f j h))
      _ = _ := by
        refine sum_congr rfl ?_
        intro f _
        simpa only [sum_product] using
          (sum_comm (s := T ×ˢ T) (t := I ×ˢ I)
            (f := fun a b => ∑ h ∈ J, A q a.1 a.2 b.1 f b.2 h))
  change (∑ q ∈ RChenETwo.qWindow Q, ∑ r ∈ T, ∑ s ∈ T, ∑ i ∈ I,
    ∑ f ∈ F q, ∑ j ∈ I, ∑ h ∈ J, A q r s i f j h) = _
  simp_rw [h₁]
  unfold F
  conv_lhs =>
    arg 2; ext q; rw [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro f _
  rw [← sum_filter]
  let Qf := (RChenETwo.qWindow Q).filter (fun q => f ∣ q)
  let Df := (Icc 1 (3*Q)).filter (fun q => Odd q ∧ f ∣ q)
  calc
    _ = ∑ i ∈ I, ∑ j ∈ I, ∑ r ∈ T, ∑ s ∈ T, ∑ h ∈ J, ∑ q ∈ Qf,
        A q r s i f j h := by
      simpa only [sum_product] using (sum_comm (s := Qf) (t := I ×ˢ I ×ˢ T ×ˢ T ×ˢ J)
        (f := fun q a => A q a.2.2.1 a.2.2.2.1 a.1 f a.2.1 a.2.2.2.2))
    _ = _ := by
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
        sum_congr rfl fun r _ => sum_congr rfl fun s _ => sum_congr rfl fun h _ => ?_
      have hsub : Qf ⊆ Df := by
        intro q hq
        obtain ⟨hq,hf⟩ := mem_filter.mp hq
        exact mem_filter.mpr ⟨(mem_filter.mp hq).1,(mem_filter.mp hq).2.2,hf⟩
      apply sum_subset hsub
      intro q hq hq'
      apply hz
      by_contra! hn
      obtain ⟨hqq,hodd,hf⟩ := mem_filter.mp hq
      exact hq' (mem_filter.mpr ⟨mem_filter.mpr ⟨hqq,hn,hodd⟩,hf⟩)

def s2Summand (β : ℕ → ℂ) (Q M q r s i f j : ℕ) (h : ℤ) : ℂ :=
  primitiveCharacterMass f i j * (β r * conj (β s) / (r : ℂ)) *
    (firstFrequencyWeightRaw Q M r 0 h q / ((q : ℂ) * ((q*s).totient : ℂ)) *
      firstFrequencyPhase i r (2*h) q)

private lemma local_sum (I : Finset ℕ) (β : ℕ → ℂ) (Q M q r s i H L : ℕ)
    (hq : 0 < q) (hi : Nat.Coprime i q) (hI : ∀ j ∈ I, Nat.Coprime j q) :
    bumpC ((q : ℝ)/Q) * (β r * conj (β s) * (s2Coeff I L q s i * s2Freq M H q r s i)) =
      ∑ f ∈ (Icc 1 L).filter (fun f => f ∣ q), ∑ j ∈ I, ∑ h ∈ firstFrequencyIndices H,
        s2Summand β Q M q r s i f j h := by
  rw [s2Coeff_expansion I L q s i hq hi hI]
  simp only [mul_sum, sum_mul]
  simp only [s2Freq, mul_sum]
  refine sum_congr rfl fun f _ => sum_congr rfl fun j _ => sum_congr rfl fun h _ => ?_
  simp only [s2Summand,firstFrequencyWeightRaw,bumpC,mul_zero,zero_div,eC_zero,mul_one]
  ring

theorem s2_firstFrequency {I T : Finset ℕ} {Q R L W : ℕ} (g : S2Good I T Q R L W)
    (β : ℕ → ℂ) (M H : ℕ) :
    s2Functional I T β Q L (s2Freq M H) = firstFrequency I T β Q M H L 0 := by
  have hz (q : ℕ) (hq : 2*q < Q) (r s i f j : ℕ) (h : ℤ) :
      s2Summand β Q M q r s i f j h = 0 := by
    have hQ := g.hQ
    have hle : (q : ℝ)/Q ≤ 1/2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : 2*(q : ℝ) < Q := by exact_mod_cast hq
      linarith
    simp [s2Summand,firstFrequencyWeightRaw,bumpFun_eq_zero_of_le hle]
  refine Eq.trans ?_ ((frequency_order I T Q H L (s2Summand β Q M) hz).trans ?_)
  · unfold s2Functional
    simp only [mul_sum]
    refine sum_congr rfl fun q hq => sum_congr rfl fun r _ =>
      sum_congr rfl fun s _ => sum_congr rfl fun i hi => ?_
    exact local_sum I β Q M q r s i H L (S2Good.mod_pos hq) (g.short_main hq i hi) (g.short_main hq)
  · simp only [firstFrequency,mul_sum,s2Summand,mul_assoc]

 
theorem mixedTwo_identity {I T : Finset ℕ} {Q R L W : ℕ}
    (g : S2Good I T Q R L W) (β : ℕ → ℂ) (M H : ℕ) :
    mixedTwo I T β Q M L =
      zeroTwo I T β Q M L + (M : ℂ) * firstFrequency I T β Q M H L 0 +
        s2Functional I T β Q L (s2Tail M H) - s2Functional I T β Q L (s2Bad M) := by
  rw [mixedTwo_eq g,← s2_firstFrequency g,← s2_zero_functional]
  simp only [s2Functional,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun q _ => sum_congr rfl fun r _ =>
    sum_congr rfl fun s _ => sum_congr rfl fun i _ => ?_
  unfold s2Tail
  ring

end
end TwinSwitch.RChenDisp

end PartDispS2Frequency

section PartDispS2Norm

open Finset SwitchSqrt
open scoped Classical ComplexConjugate

namespace TwinSwitch.RChenDisp
noncomputable section

def s2Norm (I T : Finset ℕ) (Q : ℕ) (V : ℕ → ℕ → ℕ → ℕ → ℂ) : ℝ :=
  ∑ q ∈ RChenETwo.qWindow Q, ∑ r ∈ T, ∑ s ∈ T, ∑ i ∈ I, ‖V q r s i‖

lemma s2_card_q (Q : ℕ) : ((RChenETwo.qWindow Q).card : ℝ) ≤ 3 * Q := by
  have h : (RChenETwo.qWindow Q).card ≤ 3 * Q := (card_filter_le _ _).trans (by simp [Nat.card_Icc])
  exact_mod_cast h

namespace S2Good

variable {I T : Finset ℕ} {Q R L W : ℕ}

lemma card_T (g : S2Good I T Q R L W) : (T.card : ℝ) ≤ 4 * R := by
  have h : T ⊆ Icc 1 (4*R) := fun s hs =>
    mem_Icc.mpr ⟨g.sec_pos hs,(mem_Icc.mp (g.secondary s hs).1).2⟩
  have hc : T.card ≤ 4 * R := (card_le_card h).trans (by simp [Nat.card_Icc])
  exact_mod_cast hc

lemma low_size (g : S2Good I T Q R L W)
    {q s : ℕ} (hq : q ∈ RChenETwo.qWindow Q) (hs : s ∈ T) :
    (Q : ℝ)*R ≤ 2 * q * (s : ℝ) := by
  exact_mod_cast Nat.mul_le_mul (mem_filter.mp hq).2.1 (mem_Icc.mp (g.secondary s hs).1).1

lemma high_size (g : S2Good I T Q R L W)
    {q s : ℕ} (hq : q ∈ RChenETwo.qWindow Q) (hs : s ∈ T) :
    (q : ℝ)*s ≤ 12 * Q * (R : ℝ) := by
  have h := Nat.mul_le_mul (mem_Icc.mp (mem_filter.mp hq).1).2 (mem_Icc.mp (g.secondary s hs).1).2
  exact_mod_cast h.trans_eq (by ring : 3*Q*(4*R) = 12*Q*R)

lemma coeff_bound (g : S2Good I T Q R L W)
    {Y : ℝ} {q s i : ℕ} (hq : q ∈ RChenETwo.qWindow Q) (hs : s ∈ T) (hi : i ∈ I)
    (hφ : (q : ℝ)*s / ((q*s).totient : ℝ) ≤ Y) :
    ‖s2Coeff I L q s i‖ ≤ 2 * I.card * (L : ℝ)^2 * Y / ((Q : ℝ)*R) := by
  refine (norm_s2Coeff_le I L q s i (mod_pos hq) (g.short_main hq i hi) (g.short_main hq)).trans ?_
  have hQ := g.hQ
  have hR := g.hR
  have hφp : (0 : ℝ) < (q*s).totient :=
    by exact_mod_cast Nat.totient_pos.mpr (Nat.mul_pos (mod_pos hq) (g.sec_pos hs))
  rw [div_le_div_iff₀ hφp (by positivity)]
  calc
    _ ≤ (I.card : ℝ)*L^2 * (2*q*s) :=
      mul_le_mul_of_nonneg_left (g.low_size hq hs) (by positivity)
    _ = 2 * I.card * (L : ℝ)^2 * ((q : ℝ)*s) := by ring
    _ ≤ 2 * I.card * (L : ℝ)^2 * (Y * (q*s).totient) :=
      mul_le_mul_of_nonneg_left ((div_le_iff₀ hφp).mp hφ) (by positivity)
    _ = _ := by ring

end S2Good

lemma s2_bump_norm (x : ℝ) : ‖bumpC x‖ ≤ 1 := by
  rw [bumpC,Complex.norm_real,Real.norm_of_nonneg (bumpFun_nonneg _)]
  exact bumpFun_le_one _

theorem s2Functional_bound {I T : Finset ℕ} {Q R L W : ℕ} (g : S2Good I T Q R L W)
    (β : ℕ → ℂ) {B Y : ℝ} (hB : 0 ≤ B) (_hY : 0 ≤ Y)
    (hβ : ∀ r ∈ T, ‖β r‖ ≤ B)
    (hφ : ∀ q ∈ RChenETwo.qWindow Q, ∀ s ∈ T, (q : ℝ)*s / ((q*s).totient : ℝ) ≤ Y)
    (V : ℕ → ℕ → ℕ → ℕ → ℂ) :
    ‖s2Functional I T β Q L V‖ ≤
      B^2 * (2 * I.card * (L : ℝ)^2 * Y / ((Q : ℝ)*R)) * s2Norm I T Q V := by
  simp only [s2Functional,s2Norm,mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun q hq => ?_)
  refine (norm_sum_le _ _).trans (sum_le_sum fun r hr => ?_)
  refine (norm_sum_le _ _).trans (sum_le_sum fun s hs => ?_)
  refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
  simp only [norm_mul,Complex.norm_conj]
  refine (mul_le_of_le_one_left (by positivity) (s2_bump_norm _)).trans ?_
  rw [← mul_assoc,sq]
  exact mul_le_mul_of_nonneg_right (mul_le_mul
    (mul_le_mul (hβ r hr) (hβ s hs) (norm_nonneg _) hB)
    (g.coeff_bound hq hs hi (hφ q hq s hs)) (norm_nonneg _) (by positivity)) (norm_nonneg _)

def s2Remainder (P Q R M H : ℕ) : ℝ :=
  (12 * (Q : ℝ) * R/M) * (12 * (Q : ℝ) * R/(((H : ℝ)+1)*M)) ^ P

theorem s2TailBound (P : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ {I T : Finset ℕ} {Q R L W : ℕ}, S2Good I T Q R L W →
      ∀ (M H : ℕ), 1 ≤ M →
        s2Norm I T Q (s2Tail M H) ≤
          48 * (Q : ℝ) * R^2 * I.card * (C * s2Remainder P Q R M H) := by
  obtain ⟨C,hC,hest⟩ := s2_tail_estimate P
  refine ⟨C,hC,?_⟩
  intro I T Q R L W g M H hm
  let E := C * s2Remainder P Q R M H
  have he : 0 ≤ E := by unfold E s2Remainder; positivity
  calc
    _ ≤ ∑ _q ∈ RChenETwo.qWindow Q, ∑ _r ∈ T, ∑ _s ∈ T, ∑ _i ∈ I, E := by
      refine sum_le_sum fun q hq => sum_le_sum fun r hr =>
        sum_le_sum fun s _ => sum_le_sum fun i hi => ?_
      refine (hest _ _ _ _ _ _ (S2Good.mod_pos hq) (g.sec_pos hr)
        (g.short_both hq hr i hi) hm).trans ?_
      have hqr := g.high_size hq hr
      unfold E s2Remainder
      rw [← mul_assoc C,Nat.cast_add,Nat.cast_one]
      gcongr
    _ = ((RChenETwo.qWindow Q).card : ℝ) * (T.card * (T.card * (I.card * E))) := by
      simp only [sum_const,nsmul_eq_mul]
    _ ≤ 3 * (Q : ℝ) * (4 * R * (4 * R * (I.card * E))) := by
      have h₁ := s2_card_q Q
      have h₂ := g.card_T
      gcongr
    _ = _ := by unfold E; ring

end
end TwinSwitch.RChenDisp

end PartDispS2Norm

section PartDispS2Rough

open Finset
open scoped Classical ComplexConjugate

namespace TwinSwitch.RChenDisp

 
lemma card_nonunits_rough (U : Finset ℕ) {n B W K : ℕ}
    (hn0 : 0 < n) (hW : 1 ≤ W) (hn : n.divisors.card ≤ K)
    (hU : ∀ s ∈ U, 1 ≤ s ∧ s ≤ B)
    (hrough : ∀ s ∈ U, ∀ p : ℕ, p.Prime → p ∣ n → p ∣ s → W ≤ p) :
    (U.filter (fun s => ¬ Nat.Coprime n s)).card ≤ K * (B/W) := by
  let D := n.divisors.filter (fun p => W ≤ p)
  let A := fun p => (range B.succ).filter (fun s => s ≠ 0 ∧ p ∣ s)
  have hsub : U.filter (fun s => ¬ Nat.Coprime n s) ⊆ D.biUnion A := by
    intro s hs
    obtain ⟨hsU,hns⟩ := mem_filter.mp hs
    obtain ⟨p,hp,hpn,hps⟩ := Nat.Prime.not_coprime_iff_dvd.mp hns
    have hs' := hU s hsU
    exact mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hpn,hn0.ne'⟩,
      hrough s hsU p hp hpn hps⟩,mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,hps⟩⟩
  calc
    _ ≤ (D.biUnion A).card := card_le_card hsub
    _ ≤ ∑ p ∈ D, (A p).card := card_biUnion_le
    _ ≤ ∑ _p ∈ D, B/W := by
      refine sum_le_sum ?_
      intro p hp
      rw [show (A p).card = B/p from Nat.card_multiples' B p]
      exact Nat.div_le_div_left (mem_filter.mp hp).2 hW
    _ = D.card * (B/W) := by rw [sum_const,smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ ((card_filter_le _ _).trans hn)

lemma card_nonunits_rough_real (U : Finset ℕ) {n B W K : ℕ}
    (hn0 : 0 < n) (hW : 1 ≤ W) (hn : n.divisors.card ≤ K)
    (hU : ∀ s ∈ U, 1 ≤ s ∧ s ≤ B)
    (hrough : ∀ s ∈ U, ∀ p : ℕ, p.Prime → p ∣ n → p ∣ s → W ≤ p) :
    ((U.filter (fun s => ¬ Nat.Coprime n s)).card : ℝ) ≤ (K : ℝ) * (B/W) := by
  refine (Nat.cast_le (α := ℝ) |>.mpr (card_nonunits_rough U hn0 hW hn hU hrough)).trans ?_
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left Nat.cast_div_le (Nat.cast_nonneg _)

lemma s2_totient_mul_le (q s : ℕ) (hq : 0 < q) :
    (q*s).totient ≤ q.totient * s := by
  rw [Nat.totient_eq_card_coprime, Nat.totient_eq_card_coprime]
  refine le_trans ?_ (show (((range q).filter (fun a => Nat.Coprime q a)) ×ˢ range s).card ≤ _
    by rw [card_product,card_range])
  apply card_le_card_of_injOn (fun a => (a % q, a / q))
  · intro a ha
    obtain ⟨ha₁,ha₂⟩ := mem_filter.mp ha
    have hap : Nat.Coprime q a := ha₂.of_dvd_left (dvd_mul_right _ _)
    have ham : Nat.Coprime q (a % q) := by
      rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_comm,← Nat.gcd_rec]
      exact hap.gcd_eq_one
    have had : a/q < s := (Nat.div_lt_iff_lt_mul hq).mpr
      ((mem_range.mp ha₁).trans_eq (mul_comm q s))
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt a hq),ham⟩,mem_range.mpr had⟩
  · intro a _ b _ he
    obtain ⟨hm,hd⟩ := Prod.mk.inj he
    exact (Nat.mod_add_div a q).symm.trans (by rw [hm,hd,Nat.mod_add_div])

lemma s2_totient_gap {s W K : ℕ} (hs : 0 < s) (hW : 1 ≤ W)
    (hk : s.divisors.card ≤ K)
    (hr : ∀ p : ℕ, p.Prime → p ∣ s → W ≤ p) :
    (s : ℝ) - s.totient ≤ (K : ℝ)*(s/W) := by
  have hb := card_nonunits_rough_real (Ico 1 (1+s)) (B := s) hs hW hk
    (fun i hi => ⟨(mem_Ico.mp hi).1, by have := (mem_Ico.mp hi).2; omega⟩)
    (fun _ _ p hp hd _ => hr p hp hd)
  have he := card_filter_add_card_filter_not (s := Ico 1 (1+s)) (fun a => Nat.Coprime s a)
  rw [Nat.filter_coprime_Ico_eq_totient,Nat.card_Ico] at he
  have hc : s.totient + ((Ico 1 (1+s)).filter (fun i => ¬ Nat.Coprime s i)).card = s :=
    he.trans (by omega)
  have hcr : (s.totient : ℝ) + ((Ico 1 (1+s)).filter (fun i => ¬ Nat.Coprime s i)).card =
      (s : ℝ) := by exact_mod_cast hc
  linarith

noncomputable def s2Scale (q r s : ℕ) : ℂ :=
  if Nat.Coprime r s then ((q*s).totient : ℂ) / ((q.totient : ℂ) * s) else 0

lemma norm_s2Scale_err {q r s W K : ℕ} (hq : 0 < q) (hs : 0 < s) (hW : 1 ≤ W)
    (hk : s.divisors.card ≤ K) (hr : ∀ p : ℕ, p.Prime → p ∣ s → W ≤ p) :
    ‖1 - s2Scale q r s‖ ≤ (K : ℝ)/W + if ¬Nat.Coprime r s then 1 else 0 := by
  by_cases hc : Nat.Coprime r s
  · have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
    have hhi : ((q*s).totient : ℝ) ≤ (q.totient : ℝ)*s := by exact_mod_cast s2_totient_mul_le q s hq
    have hlo : (q.totient : ℝ)*s.totient ≤ ((q*s).totient : ℝ) :=
      by exact_mod_cast Nat.totient_super_multiplicative q s
    have hr' := s2_totient_gap hs hW hk hr
    have hratio : ((q*s).totient : ℝ) / ((q.totient : ℝ)*s) ≤ 1 :=
      (div_le_one (by positivity)).mpr hhi
    rw [s2Scale,ite_eq_left hc,ite_eq_right (not_not.mpr hc),add_zero,
      show (1 : ℂ) - ((q*s).totient : ℂ)/((q.totient : ℂ)*s) =
        ((1 - ((q*s).totient : ℝ)/((q.totient : ℝ)*s) : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr hratio)]
    rw [sub_le_comm, le_div_iff₀ (by positivity)]
    refine le_trans ?_ hlo
    calc
      _ = (q.totient : ℝ)*((s : ℝ) - (K : ℝ)*(s/W)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hr']) hφ.le
  · rw [s2Scale,ite_eq_right hc,ite_eq_left hc,sub_zero,norm_one]
    exact le_add_of_nonneg_left (by positivity)

end TwinSwitch.RChenDisp

end PartDispS2Rough

section PartDispS2Bad

open Finset SwitchSqrt
open scoped Classical ComplexConjugate

namespace TwinSwitch.RChenDisp

lemma S2Good.nonunit {I T : Finset ℕ} {Q R L W : ℕ} (g : S2Good I T Q R L W)
    {K n : ℕ} (hn : 0 < n) (hK : n.divisors.card ≤ K) :
    ((T.filter (fun s => ¬Nat.Coprime n s)).card : ℝ) ≤ (K : ℝ)*(4*R/W) := by
  have h := card_nonunits_rough_real T (B := 4*R) hn (show 1 ≤ W by have := g.hW; omega) hK
    (fun s hs => ⟨g.sec_pos hs,(mem_Icc.mp (g.secondary s hs).1).2⟩)
    (fun s hs p hp _ hps => (g.secondary s hs).2.2 p hp hps)
  push_cast at h
  exact h

 
lemma s2Bad_fixed {I T : Finset ℕ} {Q R L W : ℕ} (g : S2Good I T Q R L W)
    {m i K : ℕ} (hi : i ∈ I) (hm : 0 < m)
    (ht : (m*i-2).divisors.card ≤ K) (hu : m.divisors.card ≤ K) :
    (∑ q ∈ RChenETwo.qWindow Q, ∑ r ∈ T, ∑ s ∈ T,
      if m*i ≡ 2 [MOD q*r] ∧ ¬Nat.Coprime m s then (1 : ℝ) else 0) ≤
        (K : ℝ)^3 * (4*R/W) := by
  let V := RChenETwo.qWindow Q ×ˢ T ×ˢ T
  let A := V.filter (fun p => m*i ≡ 2 [MOD p.1*p.2.1] ∧ ¬ Nat.Coprime m p.2.2)
  let D := (m*i-2).divisors
  let S := T.filter fun s => ¬Nat.Coprime m s
  have hmi : 2 < m*i := by
    have := (g.short i hi).2.1
    have := g.hQ
    exact (show 2 < i by omega).trans_le (Nat.le_mul_of_pos_left _ hm)
  have hsub : A ⊆ D ×ˢ D ×ˢ S := by
    rintro ⟨q,r,s⟩ h
    obtain ⟨h₁,h₂,h₃⟩ := mem_filter.mp h
    have hd : q*r ∣ m*i-2 := (Nat.modEq_iff_dvd' hmi.le).mp h₂.symm
    have hpos : m*i-2 ≠ 0 := by omega
    exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨(dvd_mul_right _ _).trans hd,hpos⟩,
      mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨(dvd_mul_left _ _).trans hd,hpos⟩,
        mem_filter.mpr ⟨(mem_product.mp (mem_product.mp h₁).2).2,h₃⟩⟩⟩
  have hS : (S.card : ℝ) ≤ (K : ℝ)*(4*R/W) := g.nonunit hm hu
  have hD : (D.card : ℝ) ≤ K := Nat.cast_le.mpr ht
  calc
    _ = (A.card : ℝ) := by
      symm
      rw [show (A.card : ℝ) = ∑ _a ∈ A, (1 : ℝ) by simp]
      unfold A V
      rw [sum_filter]
      simp only [sum_product]
    _ ≤ ((D ×ˢ D ×ˢ S).card : ℝ) := Nat.cast_le.mpr (card_le_card hsub)
    _ = (D.card : ℝ)*(D.card*(S.card : ℝ)) := by rw [card_product, card_product]; push_cast; rfl
    _ ≤ (K : ℝ)*(K*((K : ℝ)*(4*R/W))) := by gcongr
    _ = _ := by ring

theorem s2Bad_bound {I T : Finset ℕ} {Q R L W : ℕ}
    (g : S2Good I T Q R L W) (M N K : ℕ)
    (hI : ∀ i ∈ I, i ≤ N) (hK : ∀ n ≤ 3*M*N, n.divisors.card ≤ K) :
    s2Norm I T Q (s2Bad M) ≤ 12 * (M : ℝ) * R * I.card * (K : ℝ)^3 / W := by
  let A := fun (q r s i m : ℕ) =>
    if m*i ≡ 2 [MOD q*r] ∧ ¬ Nat.Coprime m s then (1 : ℝ) else 0
  let J := Icc 1 (3*M)
  calc
    _ ≤ ∑ q ∈ RChenETwo.qWindow Q, ∑ r ∈ T, ∑ s ∈ T, ∑ i ∈ I, ∑ m ∈ J, A q r s i m := by
      refine sum_le_sum fun q _ => sum_le_sum fun r _ => sum_le_sum fun s _ =>
        sum_le_sum fun i _ => ?_
      unfold s2Bad A
      rw [← sum_filter]
      exact (norm_sum_le _ _).trans (sum_le_sum fun m _ => s2_bump_norm _)
    _ = ∑ i ∈ I, ∑ m ∈ J, ∑ q ∈ RChenETwo.qWindow Q, ∑ r ∈ T, ∑ s ∈ T, A q r s i m := by
      simpa only [sum_product] using (sum_comm (s := RChenETwo.qWindow Q ×ˢ T ×ˢ T)
        (t := I ×ˢ J) (f := fun p a => A p.1 p.2.1 p.2.2 a.1 a.2))
    _ ≤ ∑ _i ∈ I, ∑ _m ∈ J, (K : ℝ)^3 * (4*R/W) := by
      refine sum_le_sum fun i hi => sum_le_sum fun m hm => ?_
      obtain ⟨hm1,hm2⟩ := mem_Icc.mp hm
      have hmi := Nat.mul_le_mul hm2 (hI i hi)
      exact s2Bad_fixed g hi hm1
        (hK _ ((Nat.sub_le _ _).trans hmi))
        (hK _ ((Nat.le_mul_of_pos_right _ (g.short i hi).1.pos).trans hmi))
    _ = _ := by
      simp only [J,sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
      push_cast
      ring

end TwinSwitch.RChenDisp

end PartDispS2Bad

end ReboundDispS2Bad

section ReboundDispS2

-- Adapted from Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispS2
section PartDispS2Zero

open Finset SwitchSqrt
open scoped Classical ComplexConjugate

namespace TwinSwitch.RChenDisp

noncomputable def s2Adjustment (M q r s i : ℕ) : ℂ :=
  s2Zero M q r s i * (1 - s2Scale q r s)

lemma zeroTwo_adjust {I T : Finset ℕ} {Q R L W : ℕ} (g : S2Good I T Q R L W)
    (β : ℕ → ℂ) (M : ℕ) :
    zeroTwo I T β Q M L - fixedZero2 I T β Q M L =
      s2Functional I T β Q L (s2Adjustment M) := by
  unfold zeroTwo fixedZero2 s2Functional
  rw [← sum_sub_distrib]
  refine sum_congr rfl ?_
  intro q hq
  rw [← mul_sub,← sum_sub_distrib]
  apply congrArg (_ * ·)
  refine sum_congr rfl ?_
  intro r _
  rw [← sum_sub_distrib]
  refine sum_congr rfl ?_
  intro s hs
  have hφ : (q.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (S2Good.mod_pos hq)).ne'
  have hφ' : ((q*s).totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (Nat.mul_pos (S2Good.mod_pos hq) (g.sec_pos hs))).ne'
  by_cases hc : Nat.Coprime r s
  · rw [ite_eq_left hc]
    simp only [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl ?_
    intro i _
    simp only [s2Adjustment,s2Zero,s2Coeff,s2Scale,ite_eq_left hc]
    field_simp
  · rw [ite_eq_right hc,sub_zero]
    simp only [mul_sum]
    refine sum_congr rfl ?_
    intro i _
    simp only [s2Adjustment,s2Zero,s2Coeff,s2Scale,ite_eq_right hc,sub_zero,mul_one]
    ring

lemma S2Good.norm_zero {I T : Finset ℕ} {Q R L W : ℕ} (g : S2Good I T Q R L W)
    (M : ℕ) {q r : ℕ} (hq : q ∈ RChenETwo.qWindow Q) (hr : r ∈ T) (s i : ℕ) :
    ‖s2Zero M q r s i‖ ≤ 4 * (M : ℝ) / ((Q : ℝ)*R) := by
  have hQ := g.hQ
  have hR := g.hR
  have hq0 := S2Good.mod_pos hq
  have hr0 := g.sec_pos hr
  obtain ⟨b,hb,hb',he⟩ := bumpHat_zero_real
  rw [s2Zero, norm_mul,norm_div,norm_mul,Complex.norm_natCast,Complex.norm_natCast,
    Complex.norm_natCast,he,Complex.norm_real,Real.norm_of_nonneg (zero_le_one.trans hb)]
  calc
    _ ≤ (M : ℝ) / ((q : ℝ)*r) * 2 := mul_le_mul_of_nonneg_left hb' (by positivity)
    _ ≤ _ := by
      rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
      calc
        _ ≤ (M : ℝ) * 2 * (2*q*r) := mul_le_mul_of_nonneg_left (g.low_size hq hr) (by positivity)
        _ = _ := by ring

lemma S2Good.scale_sum {I T : Finset ℕ} {Q R L W K : ℕ} (g : S2Good I T Q R L W)
    (hK : ∀ r ∈ T, r.divisors.card ≤ K) {q r : ℕ}
    (hq : q ∈ RChenETwo.qWindow Q) (hr : r ∈ T) :
    ∑ s ∈ T, ‖1 - s2Scale q r s‖ ≤ (8 : ℝ) * R * K / W := by
  have hw : 1 ≤ W := by have := g.hW; omega
  calc
    _ ≤ ∑ s ∈ T, ((K : ℝ)/W + if ¬ Nat.Coprime r s then (1 : ℝ) else 0) :=
      sum_le_sum fun s hs => norm_s2Scale_err (S2Good.mod_pos hq) (g.sec_pos hs) hw
        (hK s hs) (g.secondary s hs).2.2
    _ = (T.card : ℝ) * ((K : ℝ)/W) + ((T.filter (fun s => ¬Nat.Coprime r s)).card : ℝ) := by
      rw [sum_add_distrib, ← sum_filter]
      simp only [sum_const,nsmul_eq_mul,mul_one]
    _ ≤ 4 * (R : ℝ) * ((K : ℝ)/W) + (K : ℝ) * (4*R/W) :=
      (add_le_add) (mul_le_mul_of_nonneg_right g.card_T (by positivity))
        (g.nonunit (g.sec_pos hr) (hK r hr))
    _ = _ := by ring

lemma s2Adjustment_bound {I T : Finset ℕ} {Q R L W K : ℕ}
    (g : S2Good I T Q R L W)
    (hK : ∀ r ∈ T, r.divisors.card ≤ K) (M : ℕ) :
    s2Norm I T Q (s2Adjustment M) ≤
      384 * (M : ℝ) * R * I.card * K / W := by
  let V := (I.card : ℝ) * (4 * (M : ℝ) / ((Q : ℝ)*R)) * (8 * (R : ℝ)*K/W)
  have hV : 0 ≤ V := by unfold V; positivity
  have hQ := g.hQ
  have hR := g.hR
  calc
    _ ≤ ∑ _q ∈ RChenETwo.qWindow Q, ∑ _r ∈ T, V := by
      refine sum_le_sum fun q hq => sum_le_sum fun r hr => ?_
      calc
        _ ≤ ∑ s ∈ T, (I.card : ℝ) * (4 * (M : ℝ)/((Q : ℝ)*R)) *
              ‖1 - s2Scale q r s‖ := by
          refine sum_le_sum ?_
          intro s hs
          calc
            _ ≤ ∑ _i ∈ I, 4*(M : ℝ)/((Q : ℝ)*R)*‖1 - s2Scale q r s‖ := by
              refine sum_le_sum ?_
              intro i _
              rw [s2Adjustment,norm_mul]
              exact mul_le_mul_of_nonneg_right (g.norm_zero M hq hr s i) (norm_nonneg _)
            _ = _ := by rw [sum_const,nsmul_eq_mul,mul_assoc]
        _ ≤ V := by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (g.scale_sum hK hq hr) (by positivity)
    _ = ((RChenETwo.qWindow Q).card : ℝ) * (T.card * V) := by simp only [sum_const,nsmul_eq_mul]
    _ ≤ 3 * (Q : ℝ) * (4 * R * V) := by
      have h₁ := s2_card_q Q
      have h₂ := g.card_T
      gcongr
    _ = _ := by
      unfold V
      field_simp
      ring

end TwinSwitch.RChenDisp

end PartDispS2Zero

section PartDispS2

open Finset SwitchSqrt
open scoped Classical ComplexConjugate

namespace TwinSwitch.RChenDisp

private lemma s2_bound_algebra {B Y I L C K M Q R W F : ℝ}
    (hY : 0 ≤ Y) (hI : 0 ≤ I) (hC : 0 ≤ C) (hK : 1 ≤ K) (hM : 0 ≤ M)
    (hQ : 0 < Q) (hR : 0 < R) (hW : 0 < W) (hF : 0 ≤ F) :
    B^2 * (2 * I * L^2 * Y / (Q*R)) * (384*M*R*I*K/W) +
    B^2 * (2 * I * L^2 * Y / (Q*R)) * (48*Q*R^2*I*(C*F)) +
    B^2 * (2 * I * L^2 * Y / (Q*R)) * (12*M*R*I*K^3/W) ≤
      (792+96*C)*B^2*Y*I^2*L^2*(M/Q*K^3/W + R*F) := by
  have hk : K ≤ K^3 := (pow_one K).symm.le.trans (pow_le_pow_right₀ hK (by norm_num))
  calc
    _ ≤ B^2 * (2 * I * L^2 * Y / (Q*R)) * (384*M*R*I*K^3/W) +
        B^2 * (2 * I * L^2 * Y / (Q*R)) * (48*Q*R^2*I*(C*F)) +
        B^2 * (2 * I * L^2 * Y / (Q*R)) * (12*M*R*I*K^3/W) := by gcongr
    _ = B^2*Y*I^2*L^2*(792*(M/Q*K^3/W) + 96*C*(R*F)) := by
      field_simp
      ring
    _ ≤ B^2*Y*I^2*L^2*((792+96*C)*(M/Q*K^3/W) + (792+96*C)*(R*F)) := by
      gcongr
      · exact le_add_of_nonneg_right (by positivity)
      · exact le_add_of_nonneg_left (by norm_num)
    _ = _ := by ring

 
theorem mixedTwo_bound (P : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ {I T : Finset ℕ} {Q R L W : ℕ}, S2Good I T Q R L W →
    ∀ (β : ℕ → ℂ) (M N H K : ℕ) (B Y : ℝ), 1 ≤ M → 1 ≤ K → 0 ≤ B → 0 ≤ Y →
    (∀ i ∈ I, i ≤ N) → (∀ r ∈ T, ‖β r‖ ≤ B) →
    (∀ n ≤ max (3*M*N) (12*Q*R), n.divisors.card ≤ K) →
    (∀ q ∈ RChenETwo.qWindow Q, ∀ s ∈ T, (q : ℝ)*s / ((q*s).totient : ℝ) ≤ Y) →
    ‖mixedTwo I T β Q M L - (fixedZero2 I T β Q M L +
      (M : ℂ)*firstFrequency I T β Q M H L 0)‖ ≤
      C * B^2 * Y * (I.card : ℝ)^2 * (L : ℝ)^2 *
         ((M : ℝ)/Q * (K : ℝ)^3/W + R * s2Remainder P Q R M H) := by
  obtain ⟨C,hC,ht⟩ := s2TailBound P
  refine ⟨792+96*C, by positivity, ?_⟩
  intro I T Q R L W g β M N H K B Y hm hk hb hy hi hβ hK hφ
  have hKr : ∀ r ∈ T, r.divisors.card ≤ K := by
    intro r hr
    have hQ := g.hQ
    exact hK r (((mem_Icc.mp (g.secondary r hr).1).2.trans
      (Nat.mul_le_mul_right R (show 4 ≤ 12*Q by omega))).trans (le_max_right _ _))
  have hV (V : ℕ → ℕ → ℕ → ℕ → ℂ) {A : ℝ} (h : s2Norm I T Q V ≤ A) :
      ‖s2Functional I T β Q L V‖ ≤ B^2 * (2*I.card*(L : ℝ)^2*Y/((Q : ℝ)*R))*A :=
    (s2Functional_bound g β hb hy hβ hφ V).trans (mul_le_mul_of_nonneg_left h (by positivity))
  have ha := hV _ (s2Adjustment_bound g hKr M)
  have hd := hV _ (ht g M H hm)
  have he := hV _ (s2Bad_bound g M N K hi (fun n hn => hK n (hn.trans (le_max_left _ _))))
  have hmix : mixedTwo I T β Q M L - (fixedZero2 I T β Q M L +
      (M : ℂ)*firstFrequency I T β Q M H L 0) =
      s2Functional I T β Q L (s2Adjustment M) + s2Functional I T β Q L (s2Tail M H) -
        s2Functional I T β Q L (s2Bad M) := by
    rw [mixedTwo_identity g β M H, ← zeroTwo_adjust g β M]
    ring
  rw [hmix]
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add ha hd)) he).trans ?_)
  exact s2_bound_algebra hy (by positivity) hC.le (by exact_mod_cast hk) (by positivity)
    (by exact_mod_cast g.hQ) (by exact_mod_cast g.hR)
    (by exact_mod_cast (Nat.zero_le L).trans_lt g.hW) (by unfold s2Remainder; positivity)

end TwinSwitch.RChenDisp

end PartDispS2

end ReboundDispS2

section ReboundDispAssembly

-- Adapted from Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispAssembly
open Finset BigOperators SwitchSqrt
open scoped Classical ComplexConjugate

namespace TwinSwitch.RChenDisp

noncomputable section

 
def smoothPair (Q M : ℕ) (F G : ℕ → ℕ → ℂ) : ℂ :=
  ∑ q ∈ RChenETwo.qWindow Q, bumpC ((q : ℝ)/Q) *
    ∑ m ∈ Icc 1 (3*M), bumpC ((m : ℝ)/M) * (F q m * conj (G q m))

lemma re_smoothPair (Q M : ℕ) (F G : ℕ → ℕ → ℂ) :
    (smoothPair Q M F G).re = ∑ q ∈ RChenETwo.qWindow Q, bumpFun ((q : ℝ)/Q) *
      ∑ m ∈ Icc 1 (3*M), bumpFun ((m : ℝ)/M) * (F q m * conj (G q m)).re := by
  simp [smoothPair, bumpC, Complex.mul_re, Complex.re_sum]

lemma re_smoothPair_swap (Q M : ℕ) (F G : ℕ → ℕ → ℂ) :
    (smoothPair Q M F G).re = (smoothPair Q M G F).re := by
  rw [re_smoothPair, re_smoothPair]
  apply Finset.sum_congr rfl
  intro q _
  congr 1
  apply Finset.sum_congr rfl
  intro m _
  congr 1
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

lemma re_smoothPair_sq (Q M : ℕ) (F : ℕ → ℕ → ℂ) :
    (smoothPair Q M F F).re = ∑ q ∈ RChenETwo.qWindow Q, bumpFun ((q : ℝ)/Q) *
      ∑ m ∈ Icc 1 (3*M), bumpFun ((m : ℝ)/M) * ‖F q m‖^2 := by
  simp only [re_smoothPair, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

lemma re_smoothPair_sub_sq (Q M : ℕ) (F G : ℕ → ℕ → ℂ) :
    (∑ q ∈ RChenETwo.qWindow Q, bumpFun ((q : ℝ)/Q) *
      ∑ m ∈ Icc 1 (3*M), bumpFun ((m : ℝ)/M) * ‖F q m-G q m‖^2) =
      (smoothPair Q M G G - 2*smoothPair Q M F G + smoothPair Q M F F).re := by
  have hh := norm_sub_sq_sum (RChenETwo.qWindow Q) (Icc 1 (3*M))
    (fun q m => bumpFun ((q : ℝ)/Q) * bumpFun ((m : ℝ)/M)) F G
  have htwo (z : ℂ) : (2*z).re = 2*z.re := by simp [Complex.mul_re]
  simp only [Complex.add_re, Complex.sub_re, htwo, re_smoothPair_sq, re_smoothPair]
  simpa only [Finset.mul_sum, mul_assoc] using hh

 
lemma re_linear_le_errors (S₁ S₂ S₃ Z₁ Z₂ Z₃ : ℂ) :
    (S₁ - 2*S₂ + S₃).re ≤ ‖Z₁ - 2*Z₂ + Z₃‖ + ‖S₁-Z₁‖ + 2*‖S₂-Z₂‖ + ‖S₃-Z₃‖ := by
  calc _ ≤ ‖S₁-2*S₂+S₃‖ := Complex.re_le_norm _
    _ = ‖(Z₁-2*Z₂+Z₃) + (S₁-Z₁) + (-(2*(S₂-Z₂))) + (S₃-Z₃)‖ := by congr 1; ring
    _ ≤ _ := by
      have h₁ := norm_add_le (Z₁-2*Z₂+Z₃) (S₁-Z₁)
      have h₂ := norm_add_le ((Z₁-2*Z₂+Z₃)+(S₁-Z₁)) (-(2*(S₂-Z₂)))
      have h₃ := norm_add_le ((Z₁-2*Z₂+Z₃)+(S₁-Z₁)+(-(2*(S₂-Z₂)))) (S₃-Z₃)
      have hn : ‖(2 : ℂ)‖ = 2 := by norm_num
      simp only [norm_neg, norm_mul, hn] at h₂ h₃ ⊢
      linarith

 
def highBlock (I J T : Finset ℕ) (α β : ℕ → ℂ) (Q L : ℕ) : ℂ :=
  ∑ q ∈ (Icc Q (2*Q)).filter Odd, α q * ∑ t ∈ T, β t * highRect I J (q*t) L

lemma highBlock_cs (I J T : Finset ℕ) (α β : ℕ → ℂ) {Q M L : ℕ}
    (hQ : 0 < Q) (hM : 0 < M) (hL : 1 ≤ L)
    (hT : ∀ t ∈ T, 0 < t ∧ Odd t) (hJ : J ⊆ Icc M (2*M)) :
    let F := fun q m => ∑ t ∈ T, β t * countRow I (q*t) m
    let G := fun q m => ∑ t ∈ T, β t * dispLow I L (q*t) m
    ‖highBlock I J T α β Q L‖^2 ≤
      (2*(M : ℝ)*(∑ q ∈ (Icc Q (2*Q)).filter Odd, ‖α q‖^2)) *
        (smoothPair Q M G G - 2*smoothPair Q M F G + smoothPair Q M F F).re := by
  classical
  intro F G
  let Qs := (Icc Q (2*Q)).filter Odd
  have hQsub : Qs ⊆ RChenETwo.qWindow Q := by
    intro q hq
    obtain ⟨hqi,hqo⟩ := Finset.mem_filter.mp hq
    obtain ⟨hq₁,hq₂⟩ := Finset.mem_Icc.mp hqi
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,by omega,hqo⟩
  have hJsub : J ⊆ Icc 1 (3*M) := by
    intro m hm
    have hx := Finset.mem_Icc.mp (hJ hm)
    exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  have hQone (q : ℕ) (hq : q ∈ Qs) : 1 ≤ bumpFun ((q : ℝ)/Q) := by
    obtain ⟨hq₁,hq₂⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1
    have h1 : (1 : ℝ) ≤ (q : ℝ)/Q := (le_div_iff₀ (by positivity : 0 < (Q : ℝ))).mpr
      (by rw [one_mul]; exact_mod_cast hq₁)
    have h2 : (q : ℝ)/Q ≤ 2 := (div_le_iff₀ (by positivity : 0 < (Q : ℝ))).mpr (by exact_mod_cast hq₂)
    rw [bumpFun_eq_one h1 h2]
  have hJone (m : ℕ) (hm : m ∈ J) : 1 ≤ bumpFun ((m : ℝ)/M) := by
    obtain ⟨hm₁,hm₂⟩ := Finset.mem_Icc.mp (hJ hm)
    have h1 : (1 : ℝ) ≤ (m : ℝ)/M := (le_div_iff₀ (by positivity : 0 < (M : ℝ))).mpr
      (by rw [one_mul]; exact_mod_cast hm₁)
    have h2 : (m : ℝ)/M ≤ 2 := (div_le_iff₀ (by positivity : 0 < (M : ℝ))).mpr (by exact_mod_cast hm₂)
    rw [bumpFun_eq_one h1 h2]
  have hreorder : highBlock I J T α β Q L = ∑ q ∈ Qs, α q * ∑ m ∈ J, (F q m-G q m) := by
    unfold highBlock
    apply Finset.sum_congr rfl
    intro q hq
    congr 1
    have hqpos : 0 < q := hQ.trans_le (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
    have hqOdd := (Finset.mem_filter.mp hq).2
    simp only [F, G, ← Finset.sum_sub_distrib, ← mul_sub]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t ht
    rw [← Finset.mul_sum]
    have hdt0 := Nat.mul_pos hqpos (hT t ht).1
    let : NeZero (q*t) := ⟨hdt0.ne'⟩
    rw [highRect_eq I J _ _ (hqOdd.mul (hT t ht).2) hL]
    congr 1
    apply Finset.sum_congr rfl
    intro m _
    rw [dispLow_eq, ← highRow, highRow_eq_charRow I (hqOdd.mul (hT t ht).2)]
  rw [hreorder]
  have hh := weighted_rectangle_sq_le Qs J (RChenETwo.qWindow Q) (Icc 1 (3*M)) hQsub hJsub
    α (fun q m => F q m-G q m) (fun q => bumpFun ((q : ℝ)/Q)) (fun m => bumpFun ((m : ℝ)/M))
    (fun _ _ => bumpFun_nonneg _) (fun _ _ => bumpFun_nonneg _) hQone hJone
  refine hh.trans ?_
  rw [re_smoothPair_sub_sq Q M F G]
  apply mul_le_mul_of_nonneg_right
  · have hjc : (J.card : ℝ) ≤ 2*M := by
      exact_mod_cast ((Finset.card_le_card hJ).trans (by simp [Nat.card_Icc]; omega : (Icc M (2*M)).card ≤ 2*M))
    exact mul_le_mul_of_nonneg_right hjc (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  · rw [← re_smoothPair_sub_sq Q M F G]
    exact Finset.sum_nonneg fun q _ => mul_nonneg (bumpFun_nonneg _)
      (Finset.sum_nonneg fun m _ => mul_nonneg (bumpFun_nonneg _) (sq_nonneg _))

end
end TwinSwitch.RChenDisp

end ReboundDispAssembly

section ReboundDispBulkBound

-- Adapted from Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispBulkBound
section PartDispBulkRaw

open Finset SwitchSqrt TwinSwitch.RChenETwo
open scoped Classical ComplexConjugate

namespace TwinSwitch.RChenDisp
noncomputable section

lemma bulk_sum_sub (I : Finset ℕ) (β : ℕ → ℂ) (Q R S : ℕ)
    (g f k : ℕ → ℕ → ℕ → ℕ → ℕ → ℂ) (c : ℂ) :
    bulkSum I β Q R S g - (bulkSum I β Q R S f + c * bulkSum I β Q R S k) =
      bulkSum I β Q R S
        (fun q t u i j => g q t u i j - (f q t u i j + c * k q t u i j)) := by
  simp only [bulkSum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun q _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases h : i ≠ j ∧ i ≡ j [MOD q]
  · simp only [ite_eq_left h, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun t _ => sum_congr rfl fun u _ => ?_
    split_ifs <;> ring
  · simp [h]

lemma jointNZ_eq_rawInner {I : Finset ℕ} {N Q R S : ℕ} (m : BulkRange I N Q R S)
    (β : ℕ → ℂ) (M H q : ℕ) {i j : ℕ} (hi : i ∈ I) (hj : j ∈ I) :
    (∑ t ∈ bulkT R S, ∑ u ∈ bulkT R S, if t.Coprime u then
        β t * conj (β u) * jointNZ M H q t u i j else 0) =
    rawInner β M H (R*S) 0 q i j := by
  simp only [bulkT, sum_filter, rawInner]
  refine sum_congr rfl fun t ht => ?_
  by_cases ht' : Odd t
  · rw [ite_eq_left ht']
    refine sum_congr rfl fun u hu => ?_
    have hit := m.coprime_t hi ht
    have hju := m.coprime_t hj hu
    by_cases hc : t.Coprime u
    · by_cases hu' : Odd u
      · rw [ite_eq_left hu', ite_eq_left hc, ite_eq_left ⟨hc,ht',hu',hit,hju⟩]
        unfold jointNZ
        ring
      · simp [modCond, hu']
    · simp [modCond, hc]
  · simp [modCond, ht']

lemma bulk_jointNZ_eq_raw {I : Finset ℕ} {N Q R S : ℕ} (m : BulkRange I N Q R S)
    (β : ℕ → ℂ) (M H : ℕ) :
    bulkSum I β Q R S (jointNZ M H) =
      raw (shortMarker I) β M N Q R S H 0 := by
  simp only [bulkSum, raw, mul_sum]
  refine sum_congr rfl fun q _ => ?_
  symm
  have hz (i j : ℕ) (h : i ∉ I ∨ j ∉ I) :
      (if pairCond q i j then
        (bumpFun ((q:ℝ)/Q):ℂ) * shortMarker I i * conj (shortMarker I j) *
          rawInner β M H (R*S) 0 q i j else 0) = 0 := by
    rcases h with h|h <;> simp [shortMarker, h]
  refine Eq.trans (sum_subset m.hsub (fun i _ hi => sum_eq_zero fun j _ => hz i j (Or.inl hi))).symm ?_
  refine sum_congr rfl fun i hi => ?_
  refine Eq.trans (sum_subset m.hsub (fun j _ hj => hz i j (Or.inr hj))).symm ?_
  refine sum_congr rfl fun j hj => ?_
  have hc : pairCond q i j ↔ i ≠ j ∧ i ≡ j [MOD q] :=
    ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1, m.coprime_pair hi hj h.1, h.2⟩⟩
  by_cases h : i ≠ j ∧ i ≡ j [MOD q]
  · rw [ite_eq_left (hc.mpr h), ite_eq_left h, jointNZ_eq_rawInner m β M H q hi hj]
    simp [shortMarker,hi,hj,bumpC]
  · rw [ite_eq_right (mt hc.mp h), ite_eq_right h, mul_zero]

end
end TwinSwitch.RChenDisp

end PartDispBulkRaw

section PartDispBulkNorm

open Finset SwitchSqrt TwinSwitch.RChenETwo
open scoped Classical ComplexConjugate

namespace TwinSwitch.RChenDisp
noncomputable section

private lemma norm_sum_budget {I : Finset ℕ} {f : ℕ → ℂ} {B D : ℝ}
    (hD : (I.card:ℝ) ≤ D) (hB : 0 ≤ B) (hf : ∀ i ∈ I, ‖f i‖ ≤ B) :
    ‖∑ i ∈ I, f i‖ ≤ D*B := by
  refine (norm_sum_le _ _).trans ((sum_le_sum hf).trans ?_)
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hD hB

lemma bulkSum_norm {I : Finset ℕ} {N Q R S : ℕ} {β : ℕ → ℂ} {B E : ℝ}
    {g : ℕ → ℕ → ℕ → ℕ → ℕ → ℂ}
    (m : BulkRange I N Q R S) (hB : 0 ≤ B) (hE : 0 ≤ E)
    (hβ : ∀ t ∈ bulkT R S, ‖β t‖ ≤ B)
    (hg : ∀ q ∈ qWindow Q, ∀ i ∈ I, ∀ j ∈ I, i ≠ j → i ≡ j [MOD q] →
      ∀ t ∈ bulkT R S, ∀ u ∈ bulkT R S, t.Coprime u → ‖g q t u i j‖ ≤ E) :
    ‖bulkSum I β Q R S g‖ ≤ 192*B^2*Q*(N:ℝ)^2*((R*S:ℕ):ℝ)^2*E := by
  have hi : (I.card:ℝ) ≤ 2*(N:ℝ) := by
    have hn : 0 < N := lt_of_le_of_lt (Nat.zero_le _) m.ht
    exact_mod_cast (card_le_card m.hsub).trans (show (Icc N (2*N)).card ≤ 2*N by
      rw [Nat.card_Icc]; omega)
  have ht : ((bulkT R S).card:ℝ) ≤ 4*((R*S:ℕ):ℝ) := by
    have hm := m.ht0
    exact_mod_cast (card_filter_le _ _).trans
      (show (Icc (R*S) (4*(R*S))).card ≤ 4*(R*S) by rw [Nat.card_Icc]; omega)
  have hq : ((qWindow Q).card:ℝ) ≤ 3*Q := by
    exact_mod_cast (card_filter_le _ _).trans
      (show (Icc 1 (3*Q)).card ≤ 3*Q by rw [Nat.card_Icc]; omega)
  let E₁ := 4*((R*S:ℕ):ℝ) * (4*((R*S:ℕ):ℝ) * (B*B*E))
  let E₂ := 2*(N:ℝ) * (2*N*E₁)
  have h₁ : 0 ≤ E₁ := by unfold E₁; positivity
  have h₂ : 0 ≤ E₂ := by unfold E₂; positivity
  have he : 192*B^2*Q*(N:ℝ)^2*((R*S:ℕ):ℝ)^2*E = 3*Q*E₂ := by
    unfold E₂ E₁
    ring
  rw [he, bulkSum]
  refine norm_sum_budget hq h₂ fun q hq' => ?_
  rw [norm_mul]
  have hb : ‖bumpC ((q:ℝ)/Q)‖ ≤ 1 := by
    rw [bumpC, Complex.norm_real, Real.norm_of_nonneg (bumpFun_nonneg _)]
    exact bumpFun_le_one _
  refine (mul_le_of_le_one_left (norm_nonneg _) hb).trans ?_
  refine norm_sum_budget hi (by positivity : 0 ≤ 2*(N:ℝ)*E₁) fun i hi' => ?_
  refine norm_sum_budget hi h₁ fun j hj' => ?_
  split_ifs with h
  · refine norm_sum_budget ht (by positivity : 0 ≤ 4*((R*S:ℕ):ℝ) * (B*B*E)) fun t ht' => ?_
    refine norm_sum_budget ht (by positivity : 0 ≤ B*B*E) fun u hu' => ?_
    split_ifs with hc
    · rw [norm_mul, norm_mul, RCLike.norm_conj]
      exact mul_le_mul (mul_le_mul (hβ t ht') (hβ u hu') (norm_nonneg _) hB)
        (hg q hq' i hi' j hj' h.1 h.2 t ht' u hu' hc) (norm_nonneg _) (by positivity)
    · rw [norm_zero]
      positivity
  · rwa [norm_zero]

def bulkModulus (Q R S : ℕ) : ℝ := 48*Q*((R*S:ℕ):ℝ)^2

lemma le_bulkModulus {q t u Q R S : ℕ} (hq : q ∈ qWindow Q)
    (ht : t ∈ bulkT R S) (hu : u ∈ bulkT R S) :
    ((q*t*u:ℕ):ℝ) ≤ bulkModulus Q R S := by
  have hq' := (mem_Icc.mp (mem_filter.mp hq).1).2
  have ht' := (mem_Icc.mp (mem_filter.mp ht).1).2
  have hu' := (mem_Icc.mp (mem_filter.mp hu).1).2
  unfold bulkModulus
  exact_mod_cast (Nat.mul_le_mul (Nat.mul_le_mul hq' ht') hu').trans_eq
    (show 3*Q*(4*(R*S))*(4*(R*S)) = 48*Q*(R*S)^2 by ring)

end
end TwinSwitch.RChenDisp

end PartDispBulkNorm

section PartDispBulk

open Finset SwitchSqrt TwinSwitch.RChenETwo
open scoped Classical

namespace TwinSwitch.RChenDisp

noncomputable section

 
def bulk3 (I : Finset ℕ) (β : ℕ → ℂ) (K M Q R S : ℕ) : ℂ :=
  bulkSum I β Q R S (jointCount K M)

 
theorem bulk3_poisson (P : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {I : Finset ℕ} {N Q R S : ℕ}, BulkRange I N Q R S →
      ∀ {K M H : ℕ} {β : ℕ → ℂ} {B : ℝ}, 1 ≤ M → 3*M ≤ K → 0 ≤ B →
      (∀ t ∈ bulkT R S, ‖β t‖ ≤ B) →
      ‖bulk3 I β K M Q R S - (zero3bulk I β M Q R S +
        (M:ℂ) * raw (shortMarker I) β M N Q R S H 0)‖ ≤
        C*B^2*Q*(N:ℝ)^2*((R*S:ℕ):ℝ)^2 * (bulkModulus Q R S/M) *
          (bulkModulus Q R S / (((H+1:ℕ):ℝ)*M))^P := by
  obtain ⟨C,hC,hP⟩ := joint_poisson_bump P
  refine ⟨192*C,by positivity,?_⟩
  intro I N Q R S m K M H β B hM hK hB hβ
  rw [bulk3, zero3bulk, ← bulk_jointNZ_eq_raw m β M H, bulk_sum_sub]
  let E := C * (bulkModulus Q R S/M) * (bulkModulus Q R S / (((H+1:ℕ):ℝ)*M))^P
  have hD : 0 ≤ bulkModulus Q R S := by unfold bulkModulus; positivity
  have hE : 0 ≤ E := by unfold E; positivity
  refine le_trans (bulkSum_norm m hB hE hβ ?_) (le_of_eq ?_)
  · intro q hq i hi j hj hne he t ht u hu htu
    have hq' : 0 < q := (mem_Icc.mp (mem_filter.mp hq).1).1
    have ht' : 0 < t := m.ht0.trans (mem_Icc.mp (mem_filter.mp ht).1).1
    have hu' : 0 < u := m.ht0.trans (mem_Icc.mp (mem_filter.mp hu).1).1
    have hi' := Nat.coprime_mul_iff_right.mpr ⟨m.coprime_q hi hq,
      m.coprime_t hi (mem_filter.mp ht).1⟩
    have hj' := Nat.coprime_mul_iff_right.mpr ⟨m.coprime_q hj hq,
      m.coprime_t hj (mem_filter.mp hu).1⟩
    have hi₀ : 0 < i := (m.hprime i hi).pos
    have hj₀ : 0 < j := (m.hprime j hj).pos
    have h := hP q t u i j K H 0 M hq' ht' hu' hi₀ hj₀ (m.coprime_pair hi hj hne)
      htu hi' hj' he le_rfl (by exact_mod_cast hM) (by rw [zero_add]; exact_mod_cast hK)
    rw [← joint_poisson_split]
    simp only [sub_zero] at h
    refine h.trans ?_
    have hd := le_bulkModulus hq ht hu
    unfold E
    gcongr
  · unfold E
    ring

end
end TwinSwitch.RChenDisp

end PartDispBulk

section PartDispBulkBound

open Finset Filter TwinSwitch.RChenETwo
open scoped Classical

namespace TwinSwitch.RChenDisp

lemma bulk_ratio {M Q R S H : ℕ} {Y : ℝ} (hm : 1 ≤ M) (hy : 1 ≤ Y)
    (hcut : Y*Q*((R*S:ℕ):ℝ)^2 < ((H+1:ℕ):ℝ)*M) :
    bulkModulus Q R S / (((H+1:ℕ):ℝ)*M) ≤ 48/Y := by
  rw [div_le_div_iff₀ (by positivity) (by positivity), bulkModulus]
  exact le_trans (le_of_eq (show 48*Q*((R*S:ℕ):ℝ)^2*Y = 48*(Y*Q*((R*S:ℕ):ℝ)^2) by ring))
    (mul_le_mul_of_nonneg_left hcut.le (by norm_num))

private lemma bulk_combine {M N Q T C D B Y E : ℝ} {P : ℕ} (hm : 0 < M) (hq : 0 < Q) :
    M*(1^2*B^2*N^2/Q*E) +
      C*(D*B)^2*Q*N^2*T^2*(48*Q*T^2/M)*(48/Y)^P =
    M*N^2/Q*B^2*(E + 48*C*D^2*Q^3*T^4/M^2*(48/Y)^P) := by
  field_simp

theorem bulk3_le (hspec : SpectralInput) (P : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      ∀ {I : Finset ℕ} {Y Z : ℝ} {K M N Q R S H : ℕ} {D B : ℝ} {w : ℕ → ℕ → ℂ},
      BulkRange I N Q R S → Ranges x Y Z M N Q R S H → 3*M ≤ K →
      Y*Q*((R*S:ℕ):ℝ)^2 < ((H+1:ℕ):ℝ)*M → 0 ≤ D → 0 ≤ B →
      (∀ t ∈ bulkT R S, (t.divisors.card:ℝ) ≤ D) →
      (∀ r ∈ Icc R (2*R), ∀ s ∈ Icc S (2*S), ‖w r s‖ ≤ B) →
      ‖bulk3 I (splitWeight R S w) K M Q R S - zero3bulk I (splitWeight R S w) M Q R S‖ ≤
        (M:ℝ)*(N:ℝ)^2/Q*B^2*(x^(1/10^10:ℝ)*Real.sqrt (Y/Z) +
          C*D^2*(Q:ℝ)^3*((R*S:ℕ):ℝ)^4/(M:ℝ)^2*(48/Y)^P) := by
  obtain ⟨C,hC,hp⟩ := bulk3_poisson P
  refine ⟨48*C,by positivity,?_⟩
  filter_upwards [raw_le hspec] with x he
  intro I Y Z K M N Q R S H D B w b m hK hcut hD hB hd hw
  have hb (t : ℕ) (ht : t ∈ bulkT R S) : ‖splitWeight R S w t‖ ≤ D*B :=
    (norm_splitWeight_le w m.hs (m.tpos.trans (mem_Icc.mp (mem_filter.mp ht).1).1) hB hw).trans
      (mul_le_mul_of_nonneg_right (hd _ ht) hB)
  have hp' := hp (H := H) b m.hm hK (mul_nonneg hD hB) hb
  have hα (n : ℕ) (_ : n ∈ Icc N (2*N)) : ‖shortMarker I n‖ ≤ 1 := by
    unfold shortMarker
    split_ifs <;> simp
  have he' := he m (M₀ := 0) (by rw [abs_zero]; positivity) hB hα hw
  have hratio := bulk_ratio m.hm m.hy hcut
  have hm : 0 < (M:ℝ) := by exact_mod_cast m.hm
  have hq : 0 < (Q:ℝ) := by exact_mod_cast m.hq
  have hmod : 0 ≤ bulkModulus Q R S := by unfold bulkModulus; positivity
  let z := (M:ℂ) * raw (shortMarker I) (splitWeight R S w) M N Q R S H 0
  let a := bulk3 I (splitWeight R S w) K M Q R S
  let c := zero3bulk I (splitWeight R S w) M Q R S
  have hz : a - c = z + (a - (c + z)) := by ring
  change ‖a-c‖ ≤ _
  rw [hz, ← bulk_combine hm hq]
  refine (norm_add_le _ _).trans (add_le_add ?_ (hp'.trans ?_))
  · unfold z
    rw [norm_mul, Complex.norm_natCast, ← mul_assoc _ _ (Real.sqrt _)]
    exact mul_le_mul_of_nonneg_left he' hm.le
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hratio P) (by positivity)

end TwinSwitch.RChenDisp

end PartDispBulkBound

end ReboundDispBulkBound

section ReboundDispBulkErrors

-- Adapted from Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispBulkErrors
section PartDispBulkCompare

open Finset SwitchSqrt TwinSwitch.RChenETwo
open scoped Classical ComplexConjugate

namespace TwinSwitch.RChenDisp

noncomputable section

def smoothThree (I : Finset ℕ) (β : ℕ → ℂ) (M Q R S : ℕ) : ℂ :=
  ∑ q ∈ qWindow Q, bumpC ((q : ℝ)/Q) *
    ∑ m ∈ Icc 1 (3*M), bumpC ((m : ℝ)/M) *
      ((∑ t ∈ bulkT R S, β t * countRow I (q*t) m) *
        conj (∑ u ∈ bulkT R S, β u * countRow I (q*u) m))

def jointHits (M q t u i j : ℕ) : ℝ :=
  ∑ m ∈ Icc 1 (3*M),
    if (m*i) ≡ 2 [MOD q*t] ∧ (m*j) ≡ 2 [MOD q*u] then 1 else 0

def badCountThree (I Qs T : Finset ℕ) (M : ℕ) : ℝ :=
  ∑ q ∈ Qs, ∑ i ∈ I, ∑ j ∈ I, ∑ t ∈ T, ∑ u ∈ T,
    if i = j ∨ ¬ Nat.Coprime t u then jointHits M q t u i j else 0

lemma norm_jointCount_le (M q t u i j : ℕ) :
    ‖jointCount (3*M) M q t u i j‖ ≤ jointHits M q t u i j := by
  rw [jointCount, jointHits, sum_filter]
  refine norm_sum_le_of_le _ fun m _ => ?_
  split_ifs
  · rw [bumpC, Complex.norm_real, Real.norm_of_nonneg (bumpFun_nonneg _)]
    exact bumpFun_le_one _
  · simp

lemma smoothThree_eq (I : Finset ℕ) (β : ℕ → ℂ) (M Q R S : ℕ) :
    smoothThree I β M Q R S =
      ∑ q ∈ qWindow Q, bumpC ((q:ℝ)/Q) *
        ∑ i ∈ I, ∑ j ∈ I, ∑ t ∈ bulkT R S, ∑ u ∈ bulkT R S,
          β t * conj (β u) * jointCount (3*M) M q t u i j := by
  unfold smoothThree
  refine sum_congr rfl fun q _ => ?_
  rw [sum_s3_expand]
  simp_rw [mul_sum, sum_comm (s := bulkT R S) (t := I)]

lemma bulk3_eq_full (I : Finset ℕ) (β : ℕ → ℂ) (M Q R S : ℕ) :
    bulk3 I β (3*M) M Q R S =
      ∑ q ∈ qWindow Q, bumpC ((q:ℝ)/Q) *
        ∑ i ∈ I, ∑ j ∈ I, ∑ t ∈ bulkT R S, ∑ u ∈ bulkT R S,
          if i = j ∨ ¬ Nat.Coprime t u then 0
          else β t * conj (β u) * jointCount (3*M) M q t u i j := by
  unfold bulk3 bulkSum
  refine sum_congr rfl fun q hq => congrArg (_ * ·) ?_
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases hij : i = j
  · simp [hij]
  by_cases he : i ≡ j [MOD q]
  · rw [ite_eq_left ⟨hij,he⟩]
    refine sum_congr rfl fun t _ => sum_congr rfl fun u _ => ?_
    by_cases ht : t.Coprime u <;> simp [ht,hij]
  · rw [ite_eq_right (fun h => he h.2)]
    obtain ⟨hq₁,_,hodd⟩ := mem_filter.mp hq
    have hq' : 0 < q := (mem_Icc.mp hq₁).1
    simp [jointCount_eq_zero_of_ne hq' hodd he]

private lemma norm_sum_on_support {A T : Finset ℕ} {f : ℕ → ℂ} {g : ℕ → ℝ}
    (hT : T ⊆ A) (hz : ∀ t ∈ A, t ∉ T → f t = 0)
    (h : ∀ t ∈ T, ‖f t‖ ≤ g t) :
    ‖∑ t ∈ A, f t‖ ≤ ∑ t ∈ T, g t := by
  rw [← sum_subset hT hz]
  exact norm_sum_le_of_le _ h

lemma smoothThree_sub_bulk3_aux (I T : Finset ℕ) (β : ℕ → ℂ) (M Q R S : ℕ)
    {B : ℝ} (hT : T ⊆ bulkT R S) (hz : ∀ t ∈ bulkT R S, t ∉ T → β t = 0)
    (hB : 0 ≤ B) (hβ : ∀ t ∈ T, ‖β t‖ ≤ B) :
    ‖smoothThree I β M Q R S - bulk3 I β (3*M) M Q R S‖ ≤
      B^2 * badCountThree I (qWindow Q) T M := by
  rw [smoothThree_eq, bulk3_eq_full, ← sum_sub_distrib, badCountThree, mul_sum]
  refine norm_sum_le_of_le _ fun q _ => ?_
  rw [← mul_sub, norm_mul]
  have hb : ‖bumpC ((q:ℝ)/Q)‖ ≤ 1 := by
    rw [bumpC, Complex.norm_real, Real.norm_of_nonneg (bumpFun_nonneg _)]
    exact bumpFun_le_one _
  refine (mul_le_of_le_one_left (norm_nonneg _) hb).trans ?_
  simp only [← sum_sub_distrib, mul_sum]
  refine norm_sum_le_of_le _ fun i _ => norm_sum_le_of_le _ fun j _ =>
    norm_sum_on_support hT ?_ fun t ht => norm_sum_on_support hT ?_ fun u hu => ?_
  · intro t ht hnot
    simp [hz t ht hnot]
  · intro u hu hnot
    simp [hz u hu hnot]
  split_ifs
  · rw [sub_zero, norm_mul, norm_mul, RCLike.norm_conj, sq]
    exact mul_le_mul (mul_le_mul (hβ _ ht) (hβ _ hu) (norm_nonneg _) hB)
      (norm_jointCount_le _ _ _ _ _ _) (norm_nonneg _) (by positivity)
  · simp

private lemma badHits_eq (M q t u i j : ℕ) :
    (if i = j ∨ ¬Nat.Coprime t u then jointHits M q t u i j else 0) =
      ∑ m ∈ Icc 1 (3*M),
        if (m*i) ≡ 2 [MOD q*t] then
          if (m*j) ≡ 2 [MOD q*u] ∧ (i=j ∨ ¬ Nat.Coprime t u) then (1:ℝ) else 0
        else 0 := by
  by_cases h : i=j ∨ ¬ Nat.Coprime t u
  · rw [ite_eq_left h, jointHits]
    refine sum_congr rfl fun m _ => ?_
    simp [h, ite_and]
  · simp [h]

lemma badCountThree_eq (I Qs T : Finset ℕ) (M : ℕ) :
    badCountThree I Qs T M =
      ((∑ m ∈ Icc 1 (3*M), ∑ i ∈ I, ∑ q ∈ Qs, ∑ t ∈ T,
         if (m*i) ≡ 2 [MOD q*t] then
           ((I ×ˢ T).filter (fun z => (m*z.1) ≡ 2 [MOD q*z.2] ∧
             (i=z.1 ∨ ¬ Nat.Coprime t z.2))).card
         else 0 : ℕ) : ℝ) := by
  simp only [badCountThree, badHits_eq, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero]
  simp_rw [sum_comm (s := T) (t := Icc 1 (3*M)),
    sum_comm (s := I) (t := Icc 1 (3*M)), sum_comm (s := Qs) (t := Icc 1 (3*M))]
  refine sum_congr rfl fun m _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun q _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  by_cases h : (m*i) ≡ 2 [MOD q*t]
  · simp only [ite_eq_left h]
    rw [← sum_product', sum_boole]
  · simp [h]

end
end TwinSwitch.RChenDisp

end PartDispBulkCompare

section PartDispExceptional

open Finset BigOperators
open scoped Classical

namespace TwinSwitch.RChenDisp

noncomputable section

 
lemma card_filter_product_le {α β : Type*} (I : Finset α) (T : Finset β) (P : α → β → Prop)
    [∀ i, DecidablePred (P i)] (K : ℕ) (h : ∀ i ∈ I, (T.filter (P i)).card ≤ K) :
    ((I ×ˢ T).filter (fun p => P p.1 p.2)).card ≤ I.card*K := by
  classical
  rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
  calc _ ≤ ∑ _i ∈ I, K := by
        apply Finset.sum_le_sum
        intro i hi
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        exact h i hi
    _ = _ := by simp

lemma dvd_shift_of_mul_cong {q m i : ℕ} (hmi : 2 ≤ m*i) (h : m*i ≡ 2 [MOD q]) : q ∣ m*i - 2 :=
  (Nat.modEq_iff_dvd' hmi).mp h.symm

lemma card_secondary_coprime_or_diag (I T : Finset ℕ) {q r i m N Q₀ W K : ℕ}
    (hQ₀ : 0 < Q₀) (hQ : Q₀ ≤ q) (hQr : Odd q) (hr0 : 0 < r) (hro : Odd r)
    (hW : 0 < W) (hm : 1 ≤ m) (hi : i ∈ I) (hI : ∀ j ∈ I, 3 ≤ j ∧ j ≤ N)
    (hrough : ∀ f : ℕ, Nat.Prime f → f ∣ r → W ≤ f)
    (hτr : r.divisors.card ≤ K) (hτ : ∀ j ∈ I, (m*j-2).divisors.card ≤ K)
    (hmi : m*i ≡ 2 [MOD q*r]) :
    ((I ×ˢ T).filter (fun z =>
      (m*z.1) ≡ 2 [MOD q*z.2] ∧ (i=z.1 ∨ ¬ Nat.Coprime r z.2))).card ≤
        K + K * (N/(Q₀*W)+1) * K := by
  classical
  let valid (j s : ℕ) : Prop := (m*j) ≡ 2 [MOD q*s]
  letI : ∀ j, DecidablePred (valid j) := fun _ _ => Nat.instDecidableModEq
  let Diag := (({i} : Finset ℕ) ×ˢ T).filter (fun z => valid z.1 z.2)
  let Fs := r.divisors.filter (fun f => Nat.Prime f ∧ W ≤ f)
  let fiber (f : ℕ) := (((I.filter (fun j => j ≡ i [MOD q*f])) ×ˢ T).filter (fun z => valid z.1 z.2))
  have hτpair (j : ℕ) (hj : j ∈ I) : (T.filter (valid j)).card ≤ K := by
    refine (Finset.card_le_card (t := (m*j-2).divisors) ?_).trans (hτ j hj)
    intro s hs
    have hpos : 2 < m*j := by
      have hj3 := (hI j hj).1
      calc 2 < j := by omega
        _ ≤ m*j := Nat.le_mul_of_pos_left j hm
    have hd := dvd_shift_of_mul_cong hpos.le (Finset.mem_filter.mp hs).2
    exact Nat.mem_divisors.mpr ⟨(dvd_mul_left s q).trans hd, by omega⟩
  have hDiag : Diag.card ≤ K := by
    have h := card_filter_product_le ({i} : Finset ℕ) T valid K (by simpa using hτpair i hi)
    simpa [Diag] using h
  have hFs : Fs.card ≤ K := (Finset.card_filter_le _ _).trans hτr
  have hfiber (f : ℕ) (hf : f ∈ Fs) : (fiber f).card ≤ (N/(Q₀*W)+1)*K := by
    have hWf := (Finset.mem_filter.mp hf).2.2
    have hap : (I.filter (fun j => j ≡ i [MOD q*f])).card ≤ N/(q*f)+1 := by
      refine (Finset.card_le_card (t := (Icc 1 N).filter (fun j => j % (q*f) = i % (q*f))) ?_).trans
        (WeakChen17693.rChen_card_Icc_mod_eq_le N (q*f) (i % (q*f)))
      intro j hj
      obtain ⟨hjI,hcon⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(by have := (hI j hjI).1; omega), (hI j hjI).2⟩, hcon⟩
    have hden : Q₀*W ≤ q*f := Nat.mul_le_mul hQ hWf
    have hnew : N/(q*f) ≤ N/(Q₀*W) := Nat.div_le_div_left hden (Nat.mul_pos hQ₀ hW)
    apply (card_filter_product_le _ T valid K (fun j hj => hτpair j (Finset.mem_filter.mp hj).1)).trans
    exact Nat.mul_le_mul_right K (hap.trans (Nat.add_le_add_right hnew 1))
  have hs : ((I ×ˢ T).filter (fun z => valid z.1 z.2 ∧ (i=z.1 ∨ ¬ Nat.Coprime r z.2))) ⊆
      Diag ∪ Fs.biUnion fiber := by
    intro z hz
    obtain ⟨_,hvalid,hbad⟩ := Finset.mem_filter.mp hz
    rcases hbad with he | hc
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_singleton.mpr he.symm, (Finset.mem_product.mp (Finset.mem_filter.mp hz).1).2⟩, hvalid⟩)
    · obtain ⟨f,hf,hfg⟩ := Nat.exists_prime_and_dvd (show r.gcd z.2 ≠ 1 from hc)
      have hfr := hfg.trans (Nat.gcd_dvd_left r z.2)
      have hfs := hfg.trans (Nat.gcd_dvd_right r z.2)
      have hmif := hmi.of_dvd (Nat.mul_dvd_mul_left q hfr)
      have hmjf := hvalid.of_dvd (Nat.mul_dvd_mul_left q hfs)
      have hmco := (coprime_left_of_mul_modEq_two (Nat.mul_pos (hQ₀.trans_le hQ) hr0)
        (hQr.mul hro) hmi).of_dvd_right (Nat.mul_dvd_mul_left q hfr)
      have hjcon := Nat.ModEq.cancel_left_of_coprime hmco.symm.gcd_eq_one (hmjf.trans hmif.symm)
      have hzP := Finset.mem_product.mp (Finset.mem_filter.mp hz).1
      apply Finset.mem_union_right
      exact Finset.mem_biUnion.mpr ⟨f,Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hfr,hr0.ne'⟩,
        hf,hrough f hf hfr⟩,Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨hzP.1,hjcon⟩,hzP.2⟩,hvalid⟩⟩
  calc
    _ ≤ (Diag ∪ Fs.biUnion fiber).card := Finset.card_le_card hs
    _ ≤ Diag.card + (Fs.biUnion fiber).card := Finset.card_union_le _ _
    _ ≤ K + ∑ f ∈ Fs, (fiber f).card := Nat.add_le_add hDiag (Finset.card_biUnion_le)
    _ ≤ K + ∑ _f ∈ Fs, (N/(Q₀*W)+1)*K := Nat.add_le_add_left (Finset.sum_le_sum hfiber) _
    _ ≤ _ := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      simpa [mul_assoc] using Nat.add_le_add_left (Nat.mul_le_mul_right ((N/(Q₀*W)+1)*K) hFs) K

 
def exceptionalCount (I Qs T : Finset ℕ) (M : ℕ) : ℕ :=
  ∑ m ∈ Icc 1 (3*M), ∑ i ∈ I, ∑ q ∈ Qs, ∑ r ∈ T,
    if (m*i) ≡ 2 [MOD q*r] then
      ((I ×ˢ T).filter (fun z => (m*z.1) ≡ 2 [MOD q*z.2] ∧
        (i=z.1 ∨ ¬ Nat.Coprime r z.2))).card
    else 0

lemma exceptionalCount_bound (I Qs T : Finset ℕ) {M N Q₀ W K : ℕ}
    (hQ₀ : 0 < Q₀) (hW : 0 < W)
    (hQs : ∀ q ∈ Qs, Q₀ ≤ q ∧ Odd q)
    (hT : ∀ r ∈ T, 0 < r ∧ Odd r ∧ r.divisors.card ≤ K ∧
      ∀ f : ℕ, Nat.Prime f → f ∣ r → W ≤ f)
    (hI : ∀ i ∈ I, 3 ≤ i ∧ i ≤ N)
    (hτ : ∀ m ∈ Icc 1 (3*M), ∀ i ∈ I, (m*i-2).divisors.card ≤ K) :
    exceptionalCount I Qs T M ≤ 3*M*I.card*K^2*(K+K*(N/(Q₀*W)+1)*K) := by
  classical
  let B := K+K*(N/(Q₀*W)+1)*K
  have hlocal (m : ℕ) (hm : m ∈ Icc 1 (3*M)) (i : ℕ) (hi : i ∈ I) :
      (∑ q ∈ Qs, ∑ r ∈ T, if (m*i) ≡ 2 [MOD q*r] then
        ((I ×ˢ T).filter (fun z => (m*z.1) ≡ 2 [MOD q*z.2] ∧
          (i=z.1 ∨ ¬ Nat.Coprime r z.2))).card else 0) ≤ K^2*B := by
    let E := m*i-2
    have hm1 := (Finset.mem_Icc.mp hm).1
    have hmi : 2 < m*i := ((show 2 < i from (hI i hi).1)).trans_le (Nat.le_mul_of_pos_left i hm1)
    have hE0 : E ≠ 0 := by dsimp [E]; omega
    have hq (q : ℕ) (hq : q ∈ Qs) :
        (∑ r ∈ T, if (m*i) ≡ 2 [MOD q*r] then
          ((I ×ˢ T).filter (fun z => (m*z.1) ≡ 2 [MOD q*z.2] ∧
            (i=z.1 ∨ ¬ Nat.Coprime r z.2))).card else 0) ≤
        ∑ r ∈ T, if q ∣ E ∧ r ∣ E then B else 0 := by
      apply Finset.sum_le_sum
      intro r hr
      by_cases hc : (m*i) ≡ 2 [MOD q*r]
      · have hdiv : q*r ∣ E := dvd_shift_of_mul_cong hmi.le hc
        have hd : q ∣ E ∧ r ∣ E := ⟨(dvd_mul_right q r).trans hdiv, (dvd_mul_left r q).trans hdiv⟩
        simp only [ite_eq_left hc, ite_eq_left hd]
        exact card_secondary_coprime_or_diag I T hQ₀ (hQs q hq).1 (hQs q hq).2
          (hT r hr).1 (hT r hr).2.1 hW hm1 hi hI (hT r hr).2.2.2 (hT r hr).2.2.1 (hτ m hm) hc
      · rw [ite_eq_right hc]
        exact Nat.zero_le _
    have hcard (U : Finset ℕ) : (U.filter (fun d => d ∣ E)).card ≤ K := by
      exact (Finset.card_le_card (t := E.divisors) (fun d hd =>
        Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hd).2,hE0⟩)).trans (hτ m hm i hi)
    calc
      _ ≤ ∑ q ∈ Qs, ∑ r ∈ T, if q ∣ E ∧ r ∣ E then B else 0 := Finset.sum_le_sum hq
      _ = ∑ q ∈ Qs, if q ∣ E then ∑ r ∈ T, if r ∣ E then B else 0 else 0 := by
        apply Finset.sum_congr rfl
        intro q _
        by_cases hqE : q ∣ E <;> simp [hqE]
      _ = (Qs.filter (fun q => q ∣ E)).card * (T.filter (fun r => r ∣ E)).card * B := by
        rw [← Finset.sum_filter]
        simp [← Finset.sum_filter, mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_right B (by simpa [pow_two] using Nat.mul_le_mul (hcard Qs) (hcard T))
  unfold exceptionalCount
  calc _ ≤ ∑ _m ∈ Icc 1 (3*M), ∑ _i ∈ I, K^2*B :=
      Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun i hi => hlocal m hm i hi
    _ = _ := by simp [B, Nat.card_Icc, mul_assoc]

end
end TwinSwitch.RChenDisp

end PartDispExceptional

section PartDispBulkException

open Finset TwinSwitch.RChenETwo
open scoped Classical

namespace TwinSwitch.RChenDisp

 
theorem smoothThree_sub_bulk3 (I T : Finset ℕ) (β : ℕ → ℂ) (M Q R S : ℕ)
    {B : ℝ} (hT : T ⊆ bulkT R S) (hz : ∀ t ∈ bulkT R S, t ∉ T → β t = 0)
    (hB : 0 ≤ B) (hβ : ∀ t ∈ T, ‖β t‖ ≤ B) :
    ‖smoothThree I β M Q R S - bulk3 I β (3*M) M Q R S‖ ≤
      B^2 * exceptionalCount I (qWindow Q) T M := by
  rw [exceptionalCount, ← badCountThree_eq]
  exact smoothThree_sub_bulk3_aux I T β M Q R S hT hz hB hβ

end TwinSwitch.RChenDisp

end PartDispBulkException

section PartDispBulkErrors

open Finset TwinSwitch.RChenETwo
open scoped Classical

namespace TwinSwitch.RChenDisp

lemma card_I_le_two {I : Finset ℕ} {N : ℕ} (hn : 1 ≤ N) (hsub : I ⊆ Icc N (2*N)) :
    (I.card:ℝ) ≤ 2*N := by
  exact_mod_cast (card_le_card hsub).trans (show (Icc N (2*N)).card ≤ 2*N by
    rw [Nat.card_Icc]; omega)

private lemma exception_nat_ratio {N Q W : ℕ} (hq : 0 < Q) (hw : 0 < W) :
    ((2*N / (((Q+1)/2)*W) : ℕ):ℝ) ≤ 4*N/((Q:ℝ)*W) := by
  have h : Q*W ≤ 2*(((Q+1)/2)*W) := by
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  have h' : (2*N / (((Q+1)/2)*W)) * (Q*W) ≤ 4*N := by
    calc
      _ ≤ (2*N / (((Q+1)/2)*W)) * (2*(((Q+1)/2)*W)) := Nat.mul_le_mul_left _ h
      _ = 2*((2*N / (((Q+1)/2)*W))*(((Q+1)/2)*W)) := by ring
      _ ≤ 2*(2*N) := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
      _ = _ := by ring
  exact (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast h')

private lemma exception_scale {B M N Q K W A j : ℝ}
    (hm : 0 ≤ M) (hn : 0 < N) (hq : 0 < Q) (hK : 1 ≤ K) (hW : 0 < W)
    (_hA : 0 ≤ A) (ha : A ≤ 2*N) (hj : 0 ≤ j) (hj' : j ≤ 4*N/(Q*W)) :
    (K*B)^2 * (3*M*A*K^2*(K+K*(j+1)*K)) ≤
      M*N^2/Q*B^2 * (24*K^6 * (Q/N + 1/W)) := by
  have hK2 : K ≤ K^2 := by nlinarith only [hK]
  calc
    _ ≤ (K*B)^2 * (3*M*(2*N)*K^2*(K^2+K*(4*N/(Q*W)+1)*K)) := by gcongr
    _ = M*N^2/Q*B^2 * (K^6 * (12*(Q/N) + 24*(1/W))) := by field_simp; ring
    _ ≤ _ := by
      rw [mul_assoc 24, mul_left_comm 24, mul_add 24]
      gcongr
      norm_num

theorem three_exception_le {I T : Finset ℕ} {M N Q R S W K : ℕ}
    {β : ℕ → ℂ} {B : ℝ}
    (m : BulkRange I N Q R S) (hn : 3 ≤ N) (hq : 0 < Q) (hw : 0 < W) (hK : 1 ≤ K)
    (hT : T ⊆ bulkT R S) (hz : ∀ t ∈ bulkT R S, t ∉ T → β t = 0)
    (hrough : ∀ t ∈ T, ∀ p : ℕ, p.Prime → p ∣ t → W ≤ p)
    (hd : ∀ t ∈ bulkT R S, t.divisors.card ≤ K)
    (hτ : ∀ a ∈ Icc 1 (3*M), ∀ i ∈ I, (a*i-2).divisors.card ≤ K)
    (hB : 0 ≤ B) (hβ : ∀ t ∈ bulkT R S, ‖β t‖ ≤ K*B) :
    ‖smoothThree I β M Q R S - bulk3 I β (3*M) M Q R S‖ ≤
      (M:ℝ)*(N:ℝ)^2/Q*B^2 * (24*(K:ℝ)^6 * ((Q:ℝ)/N + 1/(W:ℝ))) := by
  have hq₀ : 0 < (Q+1)/2 := by omega
  have hqs (q : ℕ) (h : q ∈ qWindow Q) : (Q+1)/2 ≤ q ∧ Odd q :=
    ⟨by have := (mem_filter.mp h).2.1; omega, (mem_filter.mp h).2.2⟩
  have hts (t : ℕ) (h : t ∈ T) : 0 < t ∧ Odd t ∧ t.divisors.card ≤ K ∧
      ∀ p : ℕ, p.Prime → p ∣ t → W ≤ p :=
    ⟨m.ht0.trans (mem_Icc.mp (mem_filter.mp (hT h)).1).1,
      (mem_filter.mp (hT h)).2, hd _ (hT h), hrough _ h⟩
  have his (i : ℕ) (h : i ∈ I) : 3 ≤ i ∧ i ≤ 2*N :=
    ⟨hn.trans (mem_Icc.mp (m.hsub h)).1, (mem_Icc.mp (m.hsub h)).2⟩
  have hh := exceptionalCount_bound I (qWindow Q) T hq₀ hw hqs hts his hτ
  refine (smoothThree_sub_bulk3 I T β M Q R S hT hz (mul_nonneg (Nat.cast_nonneg K) hB)
    (fun t h => hβ t (hT h))).trans ?_
  refine (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hh) (sq_nonneg _)).trans ?_
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
  exact exception_scale (by positivity) (by positivity) (by positivity)
    (by exact_mod_cast hK) (by positivity) (by positivity)
    (card_I_le_two (by omega) m.hsub) (by positivity) (exception_nat_ratio hq hw)

theorem three_diagonal_le {I : Finset ℕ} {M N Q R S W K : ℕ} {β : ℕ → ℂ} {B : ℝ}
    (m : BulkRange I N Q R S) (hn : 1 ≤ N) (hq : 0 < Q) (hK : 1 ≤ K)
    (hB : 0 ≤ B) (hβ : ∀ t ∈ bulkT R S, ‖β t‖ ≤ K*B) :
    ‖zero3full I β M Q R S - zero3bulk I β M Q R S‖ ≤
      (M:ℝ)*(N:ℝ)^2/Q*B^2 * (384*(K:ℝ)^6 * ((Q:ℝ)/N + 1/(W:ℝ))) := by
  have hc : ((qWindow Q).card:ℝ) ≤ 3*Q := by
    exact_mod_cast (card_filter_le _ _).trans
      (show (Icc 1 (3*Q)).card ≤ 3*Q by rw [Nat.card_Icc]; omega)
  have hi := card_I_le_two hn m.hsub
  have hk : (K:ℝ)^2 ≤ (K:ℝ)^6 := pow_le_pow_right₀ (by exact_mod_cast hK) (by norm_num)
  rw [zero3_diagonal]
  refine (norm_commonMain_le β _ hq m.ht0 (mul_nonneg (Nat.cast_nonneg K) hB) hβ).trans ?_
  simp only [sum_const, nsmul_eq_mul, Complex.norm_natCast]
  calc
    _ ≤ 64*((K:ℝ)*B)^2*M/Q * (3*Q*(2*N)) := by gcongr
    _ = (M:ℝ)*(N:ℝ)^2/Q*B^2 * (384*(K:ℝ)^2 * ((Q:ℝ)/N)) := by field_simp; ring
    _ ≤ _ := by
      gcongr
      exact le_add_of_nonneg_right (by positivity)

end TwinSwitch.RChenDisp

end PartDispBulkErrors

end ReboundDispBulkErrors

section ReboundDispMainPower

-- Adapted from Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispMainPower
section PartDispMainVariance

open Finset Filter TwinSwitch.RChenETwo
open scoped Classical

namespace TwinSwitch.RChenDisp

private lemma main_nat_log {x : ℝ} {D : ℕ} (hl : 1 ≤ Real.log x)
    (hd : 1 ≤ D) (hD : (D:ℝ) ≤ x) :
    ((Nat.log 2 D+1:ℕ):ℝ) ≤ 3 * Real.log x := by
  have h2 : (1/2:ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hb := Real.log_le_log (by positivity : 0 < (2:ℝ)^Nat.log 2 D)
    (by exact_mod_cast Nat.pow_log_le_self 2 (Nat.ne_of_gt hd) : (2:ℝ)^Nat.log 2 D ≤ (D:ℝ))
  rw [Real.log_pow] at hb
  have hdx := Real.log_le_log (by positivity : (0:ℝ)<D) hD
  rw [Nat.cast_add, Nat.cast_one]
  linarith only [hl, hb, hdx, mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (Nat.log 2 D))]

private lemma main_tail {N Q L : ℕ} {l : ℝ}
    (hl : 0 < l) (hc : l ≤ 2*L) (hq : (Q:ℝ) ≤ 4*N/l) :
    Real.pi * ((2*N-N:ℕ):ℝ) / L + 4*((3*Q:ℕ):ℝ) ≤ 56*N/l := by
  have h3 : Real.pi < 4 := Real.pi_lt_four
  rw [show 2*N-N=N by omega,Nat.cast_mul,Nat.cast_ofNat]
  calc
    _ ≤ 4*(N:ℝ)/(l/2) + 4*(3*(4*N/l)) := by
      exact add_le_add (div_le_div₀ (by positivity) (by gcongr) (by positivity)
        (by linarith only [hc])) (by gcongr)
    _ = _ := by ring

lemma main_variance_le {x : ℝ} {N Q L : ℕ} {l : ℝ} {I : Finset ℕ}
    (hl : 1 ≤ Real.log x) (hl' : 0 < l) (hL : 1 ≤ L) (hcut : l ≤ 2*L)
    (hd : 3*Q < N) (hD : (N:ℝ) ≤ x) (hq : (Q:ℝ) ≤ 4*N/l)
    (hi : ∀ i ∈ I, i.Prime ∧ N < i ∧ i ≤ 2*N) :
    (∑ q ∈ qWindow Q, ‖(highVariance I L q:ℂ)‖) ≤
      3024*(Real.log x)^4*(N:ℝ)^2/l := by
  have hsum : (∑ q ∈ qWindow Q, ‖(highVariance I L q:ℂ)‖) ≤
      ∑ q ∈ Icc 1 (3*Q), highVariance I L q := by
    simp only [Complex.norm_real, Real.norm_of_nonneg (highVariance_nonneg I L _)]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun q _ _ => highVariance_nonneg I L q)
  refine hsum.trans ?_
  by_cases h : L ≤ 3*Q
  · have hi' : I ⊆ Ioc N (2*N) := fun i h => mem_Ioc.mpr (hi i h).2
    have hc : (I.card:ℝ) ≤ N := by
      have h' := card_le_card hi'
      rw [Nat.card_Ioc] at h'
      exact_mod_cast (show I.card ≤ N by omega)
    have hk := highVariance_mean_bound I (show N ≤ 2*N by omega) hi'
      (fun i h => ⟨(hi i h).1, hd.trans (hi i h).2.1⟩) hL h
    have hd' := hL.trans h
    have hdx : ((3*Q:ℕ):ℝ) ≤ x := (Nat.cast_le.mpr hd.le).trans hD
    have hlog := Real.log_le_log (by positivity : (0:ℝ) < (3*Q:ℕ)) hdx
    have h0 := Real.log_nonneg (show (1:ℝ) ≤ (3*Q:ℕ) by exact_mod_cast hd')
    have h1 : 2 * Real.log ((3*Q:ℕ):ℝ) + 1 ≤ 3*Real.log x := by linarith only [hl,hlog]
    have h2 : Real.log ((3*Q:ℕ):ℝ) + 1 ≤ 2*Real.log x := by linarith only [hl,hlog]
    have h3 := main_nat_log hl hd' hdx
    have h4 := main_tail hl' hcut hq
    refine hk.trans ?_
    calc
      _ ≤ (3*Real.log x * (2*Real.log x)) *
          (3*Real.log x * (3*Real.log x) * N * (56*N/l)) := by gcongr
      _ = _ := by ring
  · rw [sum_eq_zero (fun q hq => highVariance_zero I
      ((mem_Icc.mp hq).2.trans (le_of_not_ge h)))]
    positivity

lemma eventual_main_cut (Lpow : ℕ) :
    ∀ᶠ x : ℝ in atTop, ∀ {margin t q : ℝ} {N Q : ℕ},
      1/10^8 ≤ margin → q+margin ≤ t → x^t/2 ≤ (N:ℝ) → (Q:ℝ) ≤ 2*x^q →
      (Q:ℝ) ≤ 4*N/(Real.log x)^Lpow := by
  have hp := eventually_power_log_le 1 0 Lpow (by norm_num : (0:ℝ) < 1/10^8)
  filter_upwards [hp,eventually_gt_atTop (1:ℝ)] with x h hx
  intro margin t q N Q hm hqt hn hq
  have hN : (0:ℝ) < N := lt_of_lt_of_le (by positivity) hn
  have hl := Real.log_pos hx
  rw [Real.rpow_zero,one_mul,one_mul,Real.rpow_neg hl.le,Real.rpow_natCast] at h
  have hh : x^(-margin) ≤ ((Real.log x)^Lpow)⁻¹ :=
    (Real.rpow_le_rpow_of_exponent_le hx.le (neg_le_neg hm)).trans h
  have he := (disp_q_ratio hx.le hqt hn hq).trans
    (mul_le_mul_of_nonneg_left hh (by norm_num))
  calc
    _ ≤ (4*((Real.log x)^Lpow)⁻¹)*N := (div_le_iff₀ hN).mp he
    _ = _ := by ring

end TwinSwitch.RChenDisp

end PartDispMainVariance

section PartDispWeightMoments

open Finset BigOperators
open scoped Classical

namespace TwinSwitch.RChenDisp

noncomputable section

lemma splitWeight_norm_divisors {R S t : ℕ} (w : ℕ → ℕ → ℂ) (B : ℕ) (hS : 1 ≤ S)
    (ht : 0 < t) (hw : ∀ r s, ‖w r s‖ ≤ ((r*s).divisors.card : ℝ)^B) :
    ‖RChenETwo.splitWeight R S w t‖ ≤ (t.divisors.card : ℝ)^(B+1) := by
  classical
  let v : ℕ → ℕ → ℂ := fun r s => if t=r*s then w r s else 0
  have heq : RChenETwo.splitWeight R S w t = RChenETwo.splitWeight R S v t := by
    unfold RChenETwo.splitWeight
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro r _
    by_cases h : t=r*s <;> simp [v,h]
  have hv (r : ℕ) (_hr : r ∈ Icc R (2*R)) (s : ℕ) (_hs : s ∈ Icc S (2*S)) :
      ‖v r s‖ ≤ (t.divisors.card : ℝ)^B := by
    unfold v
    split_ifs with h
    · rw [h]; exact hw r s
    · simp
  rw [heq]
  exact (RChenETwo.norm_splitWeight_le v hS ht (by positivity) hv).trans_eq (by rw [pow_succ, mul_comm])

lemma secondaryMass_divisors {R S : ℕ} (w : ℕ → ℕ → ℂ) (B : ℕ) (hR : 0 < R)
    (hS : 0 < S) (hw : ∀ r s, ‖w r s‖ ≤ ((r*s).divisors.card : ℝ)^B) :
    secondaryMass (RChenETwo.splitWeight R S w) R S ≤
      2*(1+Real.log (4*((R*S : ℕ) : ℝ)))^(2^(B+1)+1) := by
  let T := R*S
  have hT1 : 1 ≤ T := Nat.mul_pos hR hS
  have h4T : 1 ≤ 4*T := by omega
  have hsub : bulkT R S ⊆ Icc 1 (4*T) := by
    intro r hr
    have hh := Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1
    exact Finset.mem_Icc.mpr ⟨hT1.trans hh.1,hh.2⟩
  unfold secondaryMass
  calc _ ≤ ∑ r ∈ bulkT R S, ((r.divisors.card : ℝ)^(B+1)) / (r.totient : ℝ) := by
        apply Finset.sum_le_sum
        intro r hr
        have hr1 := (Finset.mem_Icc.mp (hsub hr)).1
        have hrpos : (0 : ℝ) < r.totient := by exact_mod_cast Nat.totient_pos.mpr hr1
        apply div_le_div₀ (by positivity) (splitWeight_norm_divisors w B hS hr1 hw) hrpos
        exact_mod_cast Nat.totient_le r
    _ ≤ ∑ r ∈ Icc 1 (4*T), ((r.divisors.card : ℝ)^(B+1)) / (r.totient : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ _ := by
      simpa only [T, Nat.cast_mul, Nat.cast_ofNat] using
        ExceptionalModuli.sum_divisors_pow_div_totient_le (B+1) (4*T) h4T

lemma firstWeight_divisors {Q : ℕ} (α : ℕ → ℂ) (B : ℕ) (hQ : 0 < Q)
    (hα : ∀ q, ‖α q‖ ≤ (q.divisors.card : ℝ)^B) :
    (∑ q ∈ (Icc Q (2*Q)).filter Odd, ‖α q‖^2) ≤
      4*(Q : ℝ)*(1+Real.log (2*(Q : ℝ)))^(2^(2*B)+1) := by
  have hsub : (Icc Q (2*Q)).filter Odd ⊆ Icc 1 (2*Q) := by
    intro q hq
    have hh := Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1
    exact Finset.mem_Icc.mpr ⟨hQ.trans_le hh.1,hh.2⟩
  have h2Q : 1 ≤ 2*Q := by omega
  calc
    _ ≤ ∑ q ∈ (Icc Q (2*Q)).filter Odd,
        (2*(Q : ℝ))*(((q.divisors.card : ℝ)^(2*B))/(q.totient : ℝ)) := by
      apply Finset.sum_le_sum
      intro q hq
      have hh := Finset.mem_Icc.mp (hsub hq)
      have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hh.1
      have ht : (q.totient : ℝ) ≤ 2*(Q : ℝ) := by exact_mod_cast (Nat.totient_le q).trans hh.2
      calc _ ≤ ((q.divisors.card : ℝ)^B)^2 := pow_le_pow_left₀ (norm_nonneg _) (hα q) 2
        _ = (q.divisors.card : ℝ)^(2*B) := by rw [mul_comm 2 B, pow_mul]
        _ ≤ _ := by
          rw [← mul_div_assoc, le_div_iff₀ hφ]
          simpa [mul_comm] using mul_le_mul_of_nonneg_right ht
            (show 0 ≤ (q.divisors.card : ℝ)^(2*B) by positivity)
    _ ≤ (2*(Q : ℝ)) * ∑ q ∈ Icc 1 (2*Q), ((q.divisors.card : ℝ)^(2*B))/(q.totient : ℝ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ (2*(Q : ℝ)) * (2*(1+Real.log ((2*Q : ℕ) : ℝ))^(2^(2*B)+1)) :=
      mul_le_mul_of_nonneg_left (ExceptionalModuli.sum_divisors_pow_div_totient_le (2*B) (2*Q) h2Q) (by positivity)
    _ = _ := by push_cast; ring

end
end TwinSwitch.RChenDisp

end PartDispWeightMoments

section PartDispMainPower

open Finset Filter TwinSwitch.RChenETwo
open scoped Classical

namespace TwinSwitch.RChenDisp

private lemma main_absorb {l M N Q : ℝ} {A d L : ℕ}
    (hm : 0 ≤ M) (hq : 0 < Q) (hl : 1 ≤ l)
    (hc : 48384*((2:ℝ)^d)^2 ≤ l)
    (hL : A + 2*d + 8 ≤ L) :
    4*M/Q*(2*(2*l)^d)^2 * (3024*l^4*N^2/l^L) ≤ M*N^2/Q/l^A := by
  have hpoly : 48384*((2:ℝ)^d)^2 * l^(A+2*d+4) ≤ l^L := by
    calc
      _ ≤ l*l^(A+2*d+4) := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = l^(A+2*d+4+1) := (pow_succ' _ _).symm
      _ ≤ _ := pow_le_pow_right₀ hl (by omega)
  have hl0 : 0 < l := zero_lt_one.trans_le hl
  rw [← mul_div_assoc]
  rw [div_le_div_iff₀ (show (0:ℝ) < l^L by positivity) (show (0:ℝ)<l^A by positivity)]
  calc
    _ = (M*N^2/Q)*(48384*(2^d:ℝ)^2*l^(A+2*d+4)) := by
      rw [mul_pow 2 l d, pow_add, pow_add, Nat.mul_comm 2 d, pow_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hpoly (by positivity)

 
theorem main_power (A B Lpow : ℕ) (hL : A + 2*(2^(B+1)+1) + 8 ≤ Lpow) :
    ∀ᶠ x : ℝ in atTop,
      ∀ {margin Y q t : ℝ} {M N Q R S : ℕ} {I : Finset ℕ} {w : ℕ → ℕ → ℂ},
      ScaleBounds x margin Y M N Q R S → 1/10^8 ≤ margin → q+margin ≤ t →
      x^t/2 ≤ (N:ℝ) → (Q:ℝ) ≤ 2*x^q →
      (∀ i ∈ I, i.Prime ∧ N < i ∧ i ≤ 2*N) →
      (∀ r s, ‖w r s‖ ≤ ((r*s).divisors.card:ℝ)^B) →
      ‖commonMain (splitWeight R S w) M Q R S
          (fun b => (highVariance I ⌊(Real.log x)^Lpow⌋₊ b:ℂ))‖ ≤
        (M:ℝ)*(N:ℝ)^2/Q/(Real.log x)^A := by
  let d := 2^(B+1)+1
  filter_upwards [eventual_main_cut Lpow,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ)),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (48384*((2:ℝ)^d)^2))]
    with x hcut hl hc
  intro margin Y q t M N Q R S I w sc hm hqt hn hq hi hw
  let l := Real.log x
  let L := ⌊l^Lpow⌋₊
  have h1 : 1 ≤ L := Nat.le_floor (by rw [Nat.cast_one]; exact one_le_pow₀ hl)
  have h2 : l^Lpow ≤ 2*L := by
    have hh : l^Lpow < (L:ℝ)+1 := Nat.lt_floor_add_one _
    linarith only [hh, (show (1:ℝ) ≤ L by exact_mod_cast h1)]
  have hvar := main_variance_le hl (by positivity : 0 < (Real.log x)^Lpow) h1 h2
    sc.q_lt sc.eTwo.hnhi (hcut hm hqt hn hq) hi
  have hβ := secondaryMass_divisors w B sc.eTwo.hr sc.eTwo.hs hw
  have hT : 0 < ((R*S:ℕ):ℝ) := by exact_mod_cast sc.eTwo.tpos
  have hT1 : (1:ℝ) ≤ 4*((R*S:ℕ):ℝ) := by
    have h := sc.eTwo.tpos
    exact_mod_cast (show 1 ≤ 4*(R*S) by omega)
  have hT2 : 4*((R*S:ℕ):ℝ) ≤ x := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using sc.eTwo.tbound
  have ht := Real.log_nonneg hT1
  have hh : 1 + Real.log (4*((R*S:ℕ):ℝ)) ≤ 2*l := by
    unfold l
    linarith only [hl, Real.log_le_log (by positivity) hT2]
  have hβ' : secondaryMass (splitWeight R S w) R S ≤ 2*(2*l)^d :=
    hβ.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hh d) (by norm_num))
  have hβ₀ : 0 ≤ secondaryMass (splitWeight R S w) R S :=
    sum_nonneg fun _ _ => by positivity
  refine (norm_commonMain_harmonic _ _ sc.eTwo.hq sc.eTwo.tpos).trans ?_
  refine le_trans ?_ (main_absorb (Nat.cast_nonneg M) (by exact_mod_cast sc.eTwo.hq) hl hc hL)
  exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hβ₀ hβ' 2) (by positivity))
    hvar (sum_nonneg fun _ _ => norm_nonneg _) (by positivity)

end TwinSwitch.RChenDisp

end PartDispMainPower

end ReboundDispMainPower
