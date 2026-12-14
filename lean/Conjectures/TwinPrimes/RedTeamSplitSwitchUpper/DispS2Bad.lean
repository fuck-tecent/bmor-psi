import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispS2Defs
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispConductors
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispPoisson

section PartDispS2Project

open Finset SwitchSqrt
open scoped Classical ComplexConjugate

namespace TwinSwitch.Disp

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

/-- Primitive conductor expansion at a shifted row already lying in the
prescribed residue class. This retains the principal conductor. -/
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
end TwinSwitch.Disp

end PartDispS2Project

section PartDispS2Rows

open Finset SwitchSqrt
open scoped Classical ComplexConjugate

namespace TwinSwitch.Disp

/-- The short primes dominate both modulus ranges. Every secondary prime
factor exceeds the conductor cutoff. -/
structure S2Good (I T : Finset ℕ) (Q R L W : ℕ) : Prop where
  hQ : 1 ≤ Q
  hR : 1 ≤ R
  hW : L < W
  short : ∀ i ∈ I, Nat.Prime i ∧ 3*Q < i ∧ 4*R < i
  secondary : ∀ s ∈ T, s ∈ Icc R (4*R) ∧ Odd s ∧ ∀ p : ℕ, p.Prime → p ∣ s → W ≤ p

namespace S2Good

variable {I T : Finset ℕ} {Q R L W : ℕ}

lemma mod_pos {q : ℕ} (hq : q ∈ ETwo.qWindow Q) : 0 < q :=
  (mem_Icc.mp (mem_filter.mp hq).1).1

lemma sec_pos (g : S2Good I T Q R L W) {s : ℕ} (hs : s ∈ T) : 0 < s :=
  g.hR.trans (mem_Icc.mp (g.secondary s hs).1).1

lemma short_main (g : S2Good I T Q R L W) {q : ℕ} (hq : q ∈ ETwo.qWindow Q)
    (i : ℕ) (hi : i ∈ I) : Nat.Coprime i q := by
  apply (g.short i hi).1.coprime_iff_not_dvd.mpr
  intro hd
  exact (not_le.mpr (g.short i hi).2.1) ((Nat.le_of_dvd (mod_pos hq) hd).trans
    (mem_Icc.mp (mem_filter.mp hq).1).2)

lemma short_both (g : S2Good I T Q R L W) {q s : ℕ} (hq : q ∈ ETwo.qWindow Q)
    (hs : s ∈ T) (i : ℕ) (hi : i ∈ I) : Nat.Coprime i (q*s) := by
  refine Nat.coprime_mul_iff_right.mpr ⟨g.short_main hq i hi, (g.short i hi).1.coprime_iff_not_dvd.mpr ?_⟩
  intro hd
  exact (not_le.mpr (g.short i hi).2.2) ((Nat.le_of_dvd (g.sec_pos hs) hd).trans
    (mem_Icc.mp (g.secondary s hs).1).2)

lemma conductor (g : S2Good I T Q R L W) {q s : ℕ} (hq : q ∈ ETwo.qWindow Q) (hs : s ∈ T)
    (f : ℕ) (hf : f ≤ L) (hfd : f ∣ q*s) : f ∣ q := by
  have hf0 : 0 < f := Nat.pos_of_dvd_of_pos hfd (Nat.mul_pos (mod_pos hq) (g.sec_pos hs))
  have hfs : Nat.Coprime f s := by
    by_contra h
    obtain ⟨p,hp,hpf,hps⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have hpW := (g.secondary s hs).2.2 p hp hps
    exact (not_le.mpr g.hW) (hpW.trans ((Nat.le_of_dvd hf0 hpf).trans hf))
  exact hfs.dvd_of_dvd_mul_right hfd

lemma projected (g : S2Good I T Q R L W) {q r s i m : ℕ}
    (hq : q ∈ ETwo.qWindow Q) (hs : s ∈ T) (hi : i ∈ I) (hmi : m*i ≡ 2 [MOD q*r]) :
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
  ∑ q ∈ ETwo.qWindow Q, bumpC ((q : ℝ)/Q) *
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
end TwinSwitch.Disp

end PartDispS2Rows

section PartDispS2Poisson

open Finset SwitchSqrt
open scoped Classical ComplexConjugate

namespace TwinSwitch.Disp

noncomputable section

def s2Zero (M q r _s _i : ℕ) : ℂ := (M : ℂ) / (q*r) * bumpHat 0

def s2Freq (M H q r _s i : ℕ) : ℂ :=
  (1 : ℂ) / (q*r) * ∑ h ∈ firstFrequencyIndices H,
    bumpHat ((h : ℝ)*M/((q : ℝ)*r)) * firstFrequencyPhase i r (2*h) q

def s2Tail (M H q r s i : ℕ) : ℂ :=
  s2Progression M q r s i - (s2Zero M q r s i + (M : ℂ) * s2Freq M H q r s i)

lemma s2_residue {q r i m : ℕ} (hd : 0 < q*r) (hi : Nat.Coprime i (q*r)) :
    m*i ≡ 2 [MOD q*r] ↔
      (m : ℤ) ≡ ((2 * WeakChen17693.zmodInvNat (q*r) i : ℕ) : ℤ) [ZMOD ((q*r : ℕ) : ℤ)] := by
  rw [Int.natCast_modEq_iff]
  have hmi : 2 * WeakChen17693.zmodInvNat (q*r) i * i ≡ 2 [MOD q*r] := by
    rw [mul_assoc, mul_comm _ i]
    simpa only [mul_one] using (inverse_mul_modEq hd hi).mul_left 2
  exact ⟨fun h => Nat.ModEq.cancel_right_of_coprime hi.symm.gcd_eq_one (h.trans hmi.symm),
    fun h => (h.mul_right i).trans hmi⟩

lemma s2_phase {q r i : ℕ} (hd : 0 < q*r) (h : ℤ) :
    eC ((h : ℝ) * ((((2 * WeakChen17693.zmodInvNat (q*r) i : ℕ) : ℤ) : ℝ) - 0) /
       ((q*r : ℕ) : ℝ)) = firstFrequencyPhase i r (2*h) q := by
  let : NeZero (q*r) := ⟨hd.ne'⟩
  rw [firstFrequencyPhase,dite_eq_right hd.ne',inversePhase,WeakChen17693.zmodInvNat_eq]
  congr 1
  push_cast
  ring

lemma s2_split_frequency {q r : ℕ} (hd : 0 < q*r) (M H i s : ℕ) :
    (((M : ℝ)/(q*r : ℕ) : ℝ) : ℂ) *
        (∑ h ∈ Icc (-(H : ℤ)) (H : ℤ),
          bumpHat ((h : ℝ)*M/((q*r : ℕ) : ℝ)) *
          eC ((h : ℝ) * ((((2 * WeakChen17693.zmodInvNat (q*r) i : ℕ) : ℤ) : ℝ) - 0) /
            ((q*r : ℕ) : ℝ))) =
      s2Zero M q r s i + (M : ℂ) * s2Freq M H q r s i := by
  let g := fun h : ℤ =>
    bumpHat ((h : ℝ)*M/((q*r : ℕ) : ℝ)) *
    eC ((h : ℝ) * ((((2 * WeakChen17693.zmodInvNat (q*r) i : ℕ) : ℤ) : ℝ) - 0) /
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
  have h := hPoisson (q*r) (3*M) H ((2 * WeakChen17693.zmodInvNat (q*r) i : ℕ) : ℤ)
    0 M hd le_rfl (by positivity) (by push_cast; linarith)
  have he : (Icc 1 (3*M)).filter (fun m => m*i ≡ 2 [MOD q*r]) =
      (Icc 1 (3*M)).filter (fun m : ℕ => (m : ℤ) ≡
        ((2 * WeakChen17693.zmodInvNat (q*r) i : ℕ) : ℤ) [ZMOD ((q*r : ℕ) : ℤ)]) := by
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
end TwinSwitch.Disp

end PartDispS2Poisson

section PartDispS2Frequency

open Finset SwitchSqrt
open scoped Classical ComplexConjugate

namespace TwinSwitch.Disp
noncomputable section

private lemma frequency_order (I T : Finset ℕ) (Q H L : ℕ)
    (A : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℤ → ℂ)
    (hz : ∀ q, 2*q < Q → ∀ r s i f j h, A q r s i f j h = 0) :
    (∑ q ∈ ETwo.qWindow Q, ∑ r ∈ T, ∑ s ∈ T, ∑ i ∈ I,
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
  change (∑ q ∈ ETwo.qWindow Q, ∑ r ∈ T, ∑ s ∈ T, ∑ i ∈ I,
    ∑ f ∈ F q, ∑ j ∈ I, ∑ h ∈ J, A q r s i f j h) = _
  simp_rw [h₁]
  unfold F
  conv_lhs =>
    arg 2; ext q; rw [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro f _
  rw [← sum_filter]
  let Qf := (ETwo.qWindow Q).filter (fun q => f ∣ q)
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

/-- Exact mixed-term identity. The bad set records the second modulus
sharing a factor with the long variable. -/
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
end TwinSwitch.Disp

end PartDispS2Frequency

section PartDispS2Norm

open Finset SwitchSqrt
open scoped Classical ComplexConjugate

namespace TwinSwitch.Disp
noncomputable section

def s2Norm (I T : Finset ℕ) (Q : ℕ) (V : ℕ → ℕ → ℕ → ℕ → ℂ) : ℝ :=
  ∑ q ∈ ETwo.qWindow Q, ∑ r ∈ T, ∑ s ∈ T, ∑ i ∈ I, ‖V q r s i‖

lemma s2_card_q (Q : ℕ) : ((ETwo.qWindow Q).card : ℝ) ≤ 3 * Q := by
  have h : (ETwo.qWindow Q).card ≤ 3 * Q := (card_filter_le _ _).trans (by simp [Nat.card_Icc])
  exact_mod_cast h

namespace S2Good

variable {I T : Finset ℕ} {Q R L W : ℕ}

lemma card_T (g : S2Good I T Q R L W) : (T.card : ℝ) ≤ 4 * R := by
  have h : T ⊆ Icc 1 (4*R) := fun s hs =>
    mem_Icc.mpr ⟨g.sec_pos hs,(mem_Icc.mp (g.secondary s hs).1).2⟩
  have hc : T.card ≤ 4 * R := (card_le_card h).trans (by simp [Nat.card_Icc])
  exact_mod_cast hc

lemma low_size (g : S2Good I T Q R L W)
    {q s : ℕ} (hq : q ∈ ETwo.qWindow Q) (hs : s ∈ T) :
    (Q : ℝ)*R ≤ 2 * q * (s : ℝ) := by
  exact_mod_cast Nat.mul_le_mul (mem_filter.mp hq).2.1 (mem_Icc.mp (g.secondary s hs).1).1

lemma high_size (g : S2Good I T Q R L W)
    {q s : ℕ} (hq : q ∈ ETwo.qWindow Q) (hs : s ∈ T) :
    (q : ℝ)*s ≤ 12 * Q * (R : ℝ) := by
  have h := Nat.mul_le_mul (mem_Icc.mp (mem_filter.mp hq).1).2 (mem_Icc.mp (g.secondary s hs).1).2
  exact_mod_cast h.trans_eq (by ring : 3*Q*(4*R) = 12*Q*R)

lemma coeff_bound (g : S2Good I T Q R L W)
    {Y : ℝ} {q s i : ℕ} (hq : q ∈ ETwo.qWindow Q) (hs : s ∈ T) (hi : i ∈ I)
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
    (hφ : ∀ q ∈ ETwo.qWindow Q, ∀ s ∈ T, (q : ℝ)*s / ((q*s).totient : ℝ) ≤ Y)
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
    _ ≤ ∑ _q ∈ ETwo.qWindow Q, ∑ _r ∈ T, ∑ _s ∈ T, ∑ _i ∈ I, E := by
      refine sum_le_sum fun q hq => sum_le_sum fun r hr =>
        sum_le_sum fun s _ => sum_le_sum fun i hi => ?_
      refine (hest _ _ _ _ _ _ (S2Good.mod_pos hq) (g.sec_pos hr)
        (g.short_both hq hr i hi) hm).trans ?_
      have hqr := g.high_size hq hr
      unfold E s2Remainder
      rw [← mul_assoc C,Nat.cast_add,Nat.cast_one]
      gcongr
    _ = ((ETwo.qWindow Q).card : ℝ) * (T.card * (T.card * (I.card * E))) := by
      simp only [sum_const,nsmul_eq_mul]
    _ ≤ 3 * (Q : ℝ) * (4 * R * (4 * R * (I.card * E))) := by
      have h₁ := s2_card_q Q
      have h₂ := g.card_T
      gcongr
    _ = _ := by unfold E; ring

end
end TwinSwitch.Disp

end PartDispS2Norm

section PartDispS2Rough

open Finset
open scoped Classical ComplexConjugate

namespace TwinSwitch.Disp

/-- Count the exceptional secondary moduli sharing a prime with a fixed integer.
The roughness condition is only needed on the common factors. -/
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

end TwinSwitch.Disp

end PartDispS2Rough

section PartDispS2Bad

open Finset SwitchSqrt
open scoped Classical ComplexConjugate

namespace TwinSwitch.Disp

lemma S2Good.nonunit {I T : Finset ℕ} {Q R L W : ℕ} (g : S2Good I T Q R L W)
    {K n : ℕ} (hn : 0 < n) (hK : n.divisors.card ≤ K) :
    ((T.filter (fun s => ¬Nat.Coprime n s)).card : ℝ) ≤ (K : ℝ)*(4*R/W) := by
  have h := card_nonunits_rough_real T (B := 4*R) hn (show 1 ≤ W by have := g.hW; omega) hK
    (fun s hs => ⟨g.sec_pos hs,(mem_Icc.mp (g.secondary s hs).1).2⟩)
    (fun s hs p hp _ hps => (g.secondary s hs).2.2 p hp hps)
  push_cast at h
  exact h

/-- For fixed i and m the two moduli q and r divide the same nonzero integer.
Roughness saves a factor W on the remaining modulus s. -/
lemma s2Bad_fixed {I T : Finset ℕ} {Q R L W : ℕ} (g : S2Good I T Q R L W)
    {m i K : ℕ} (hi : i ∈ I) (hm : 0 < m)
    (ht : (m*i-2).divisors.card ≤ K) (hu : m.divisors.card ≤ K) :
    (∑ q ∈ ETwo.qWindow Q, ∑ r ∈ T, ∑ s ∈ T,
      if m*i ≡ 2 [MOD q*r] ∧ ¬Nat.Coprime m s then (1 : ℝ) else 0) ≤
        (K : ℝ)^3 * (4*R/W) := by
  let V := ETwo.qWindow Q ×ˢ T ×ˢ T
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
    _ ≤ ∑ q ∈ ETwo.qWindow Q, ∑ r ∈ T, ∑ s ∈ T, ∑ i ∈ I, ∑ m ∈ J, A q r s i m := by
      refine sum_le_sum fun q _ => sum_le_sum fun r _ => sum_le_sum fun s _ =>
        sum_le_sum fun i _ => ?_
      unfold s2Bad A
      rw [← sum_filter]
      exact (norm_sum_le _ _).trans (sum_le_sum fun m _ => s2_bump_norm _)
    _ = ∑ i ∈ I, ∑ m ∈ J, ∑ q ∈ ETwo.qWindow Q, ∑ r ∈ T, ∑ s ∈ T, A q r s i m := by
      simpa only [sum_product] using (sum_comm (s := ETwo.qWindow Q ×ˢ T ×ˢ T)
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

end TwinSwitch.Disp

end PartDispS2Bad
