import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsLibPActual061
import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsLibPOuter050

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Goldbach-Proofs contributors, Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Poisson040
-- at 7e36bd86704bf69029636c7bdbcd987c88472e0b. Shared sieve and
-- character estimates are imported only once, from the Wang sieve library.

-- Fixed-residue adaptation of PoissonOrient, PoissonCRT, PoissonTrunc, PoissonSmall, PoissonPoint, PoissonCount.
section SourcePoissonOrient

namespace Pascal.Poisson

noncomputable section
open Finset SwitchSqrt TwinSwitch.Disp TwinSwitch.ETwo
open scoped Classical ComplexConjugate

def orientedPairs (N : ℕ) (T : Finset ℕ) (β : ℕ → ℂ) (F : ℕ → ℝ) (q : ℕ)
    (g : ℕ → ℕ → ℕ → ℕ → ℕ → ℂ) : ℂ :=
  weightedPairs N T β F q (fun q t u i j => if j < i then g q t u i j else 0)

theorem orientedRaw_eq (a M H N : ℕ) (T : Finset ℕ) (β : ℕ → ℂ) (F : ℕ → ℝ) (q : ℕ) :
    orientedRaw a M H N T β F q = orientedPairs N T β F q (kernel a M H) := rfl

private theorem entry_swap (q i j : ℕ) :
    pairCond q i j ↔ pairCond q j i := by
  unfold pairCond
  exact ⟨fun h => ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩,
    fun h => ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩⟩

private theorem mod_swap (t u i j : ℕ) : modCond i j t u ↔ modCond j i u t := by
  unfold modCond
  exact ⟨fun h => ⟨h.1.symm,h.2.2.1,h.2.1,h.2.2.2.2,h.2.2.2.1⟩,
    fun h => ⟨h.1.symm,h.2.2.1,h.2.1,h.2.2.2.2,h.2.2.2.1⟩⟩

theorem weightedPairs_sub (N : ℕ) (T : Finset ℕ) (β : ℕ → ℂ) (F : ℕ → ℝ)
    (q : ℕ) (f g : ℕ → ℕ → ℕ → ℕ → ℕ → ℂ) :
    weightedPairs N T β F q (fun q t u i j => f q t u i j-g q t u i j) =
      weightedPairs N T β F q f-weightedPairs N T β F q g := by
  unfold weightedPairs
  simp only [← sum_sub_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  split_ifs with hp
  · rw [← mul_sub, ← sum_sub_distrib]
    congr 1
    refine sum_congr rfl fun t _ => ?_
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun u _ => ?_
    split_ifs <;> ring
  · ring

theorem weightedPairs_mul (N : ℕ) (T : Finset ℕ) (β : ℕ → ℂ) (F : ℕ → ℝ)
    (q : ℕ) (c : ℂ) (g : ℕ → ℕ → ℕ → ℕ → ℕ → ℂ) :
    weightedPairs N T β F q (fun q t u i j => c*g q t u i j) =
      c*weightedPairs N T β F q g := by
  unfold weightedPairs
  simp only [mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  split_ifs with hp
  · simp only [mul_sum]
    refine sum_congr rfl fun t _ => sum_congr rfl fun u _ => ?_
    split_ifs <;> ring
  · simp

theorem orientedPairs_sub (N : ℕ) (T : Finset ℕ) (β : ℕ → ℂ) (F : ℕ → ℝ)
    (q : ℕ) (f g : ℕ → ℕ → ℕ → ℕ → ℕ → ℂ) :
    orientedPairs N T β F q (fun q t u i j => f q t u i j-g q t u i j) =
      orientedPairs N T β F q f-orientedPairs N T β F q g := by
  unfold orientedPairs
  rw [← weightedPairs_sub]
  congr 1
  funext q t u i j
  split_ifs <;> simp

theorem orientedPairs_mul (N : ℕ) (T : Finset ℕ) (β : ℕ → ℂ) (F : ℕ → ℝ)
    (q : ℕ) (c : ℂ) (g : ℕ → ℕ → ℕ → ℕ → ℕ → ℂ) :
    orientedPairs N T β F q (fun q t u i j => c*g q t u i j) =
      c*orientedPairs N T β F q g := by
  unfold orientedPairs
  rw [← weightedPairs_mul]
  congr 1
  funext q t u i j
  split_ifs <;> simp

theorem weightedPairs_orient (N : ℕ) (T : Finset ℕ) (β : ℕ → ℂ) (F : ℕ → ℝ)
    (q : ℕ) (g : ℕ → ℕ → ℕ → ℕ → ℕ → ℂ)
    (hs : ∀ t u i j, g q t u i j = conj (g q u t j i)) :
    weightedPairs N T β F q g =
      orientedPairs N T β F q g + conj (orientedPairs N T β F q g) := by
  let row (i j : ℕ) : ℂ :=
    if pairCond q i j then
      (F i:ℂ)*(F j:ℂ)*∑ t ∈ T, ∑ u ∈ T,
        if modCond i j t u then β t * conj (β u) * g q t u i j else 0
    else 0
  have hsym (i j : ℕ) : row i j = conj (row j i) := by
    unfold row
    by_cases h : pairCond q i j
    · rw [ite_eq_left h, ite_eq_left ((entry_swap q i j).mp h)]
      simp only [map_mul, Complex.conj_ofReal, map_sum, apply_ite (starRingEnd ℂ), map_zero]
      rw [mul_comm (F j:ℂ), sum_comm (s := T) (t := T)
        (f := fun t u => if modCond j i t u then
          conj (β t) * conj (conj (β u)) * conj (g q t u j i) else 0)]
      congr 1
      refine sum_congr rfl fun t _ => sum_congr rfl fun u _ => ?_
      by_cases hm : modCond i j t u
      · rw [ite_eq_left hm, ite_eq_left ((mod_swap t u i j).mp hm), ← hs t u i j]
        simp only [starRingEnd_apply, star_star]
        ring
      · rw [ite_eq_right hm, ite_eq_right (mt (mod_swap t u i j).mpr hm)]
    · rw [ite_eq_right h, ite_eq_right (mt (entry_swap q i j).mpr h), map_zero]
  have hdiag (i : ℕ) : row i i = 0 := by simp [row, pairCond]
  let I := Ioc N (2*N)
  have hI : orientedPairs N T β F q g =
      ∑ i ∈ I, ∑ j ∈ I, if j < i then row i j else 0 := by
    unfold orientedPairs weightedPairs I
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases hp : pairCond q i j
    · by_cases hij : j < i
      · simp [row, hp, hij]
      · simp [hij]
    · simp [row, hp]
  have hR : conj (orientedPairs N T β F q g) =
      ∑ i ∈ I, ∑ j ∈ I, if i < j then row i j else 0 := by
    rw [hI, map_sum]
    simp only [map_sum, apply_ite (starRingEnd ℂ), map_zero]
    rw [sum_comm]
    simp_rw [← hsym]
  rw [hR, hI, ← sum_add_distrib]
  unfold weightedPairs
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h, h.not_gt, row]
  · simp [pairCond]
  · simp [h, h.not_gt, row]

theorem pair_base_orient (a M N : ℕ) (T : Finset ℕ) (β : ℕ → ℂ) (F : ℕ → ℝ) (q : ℕ) :
    weightedPairs N T β F q (pairCount a M) - Pascal.Zero.goodZero M N T β F q =
      orientedPairs N T β F q (fun q t u i j => pairCount a M q t u i j - jointZero M q t u) +
      conj (orientedPairs N T β F q (fun q t u i j => pairCount a M q t u i j - jointZero M q t u)) := by
  rw [Pascal.Zero.goodZero, ← weightedPairs_sub]
  refine weightedPairs_orient N T β F q _ ?_
  intro t u i j
  simp only [map_sub]
  congr 1
  · unfold pairCount
    rw [map_sum]
    simp only [bumpC, Complex.conj_ofReal, and_comm]
  · unfold jointZero
    obtain ⟨v,_,_,hv⟩ := bumpHat_zero_real
    rw [hv, map_mul]
    simp only [map_mul, map_div₀, Complex.conj_ofReal, Complex.conj_natCast, mul_right_comm (q:ℂ)]

end

end Pascal.Poisson

end SourcePoissonOrient

section SourcePoissonCRT

namespace Pascal.Poisson

open Nat TwinSwitch.Disp

 
theorem joint_residue (a : ℤ) {q r s n₁ n₂ : ℕ} (hq : 0 < q) (hr : 0 < r) (hs : 0 < s)
    (hn₁ : 0 < n₁) (_hn₂ : 0 < n₂)
    (hcop₁₂ : Nat.Coprime n₁ n₂) (hcoprs : Nat.Coprime r s)
    (hcop₁ : Nat.Coprime n₁ (q * r)) (hcop₂ : Nat.Coprime n₂ (q * s))
    (hnmod : n₁ ≡ n₂ [MOD q]) :
    let f : ℤ := ((n₁ : ℤ) - n₂) / (q : ℤ)
    let v := WeakChen17693.zmodInvNat (n₁ * s) (n₂ * r)
    ∃ μ : ℤ,
      (∀ m : ℤ, (m * (n₁ : ℤ) ≡ a [ZMOD (q : ℤ) * r]) ∧
          (m * (n₂ : ℤ) ≡ a [ZMOD (q : ℤ) * s]) ↔ m ≡ μ [ZMOD (q : ℤ) * r * s]) ∧
      (μ : ℝ) / ((q : ℝ) * r * s) =
        ((a : ℝ) * (f : ℝ) * v) / ((n₁ : ℝ) * s) + (a : ℝ) / ((q : ℝ) * r * s * n₁) := by
  intro f v
  have hqf : (q : ℤ) * f = (n₁ : ℤ) - n₂ := by
    have hdiv : (q : ℤ) ∣ (n₁ : ℤ) - n₂ := (Int.natCast_modEq_iff.mpr hnmod.symm).dvd
    exact Int.mul_ediv_cancel' hdiv
  have hnr : Nat.Coprime (n₂ * r) (n₁ * s) :=
    (hcop₁₂.symm.mul_right (hcop₂.of_dvd_right (dvd_mul_left _ _))).mul_left
      ((hcop₁.of_dvd_right (dvd_mul_left _ _)).symm.mul_right hcoprs)
  have hv : ((n₂ : ℤ) * r) * (v : ℤ) ≡ 1 [ZMOD (n₁ : ℤ) * s] := by
    simpa only [Nat.cast_mul, Nat.cast_one] using
      Int.natCast_modEq_iff.mpr (inverse_mul_modEq (Nat.mul_pos hn₁ hs) hnr)
  let k : ℤ := a * f * v
  have hk : k * (n₂ : ℤ) * r ≡ a * f [ZMOD (n₁ : ℤ) * s] := by
    convert hv.mul_left (a * f) using 1 <;> simp [k]
    ring
  obtain ⟨j, hj⟩ := hk.dvd
  have heq : ((q : ℤ) * r * k + a) * n₂ = (n₁ : ℤ) * (a - (q : ℤ) * j * s) := by
    linear_combination -(q : ℤ) * hj + a * hqf
  have hdvd : (n₁ : ℤ) ∣ (q : ℤ) * r * k + a := by
    exact Int.dvd_of_dvd_mul_left_of_gcd_one (c := (n₂ : ℤ))
      (by rw [heq]; exact dvd_mul_right _ _) (by exact_mod_cast hcop₁₂.gcd_eq_one)
  obtain ⟨μ, hμ⟩ := hdvd
  have hμ₁ : μ * (n₁ : ℤ) = (q : ℤ) * r * k + a := by simpa [mul_comm] using hμ.symm
  have hμ₂ : μ * (n₂ : ℤ) = a - (q : ℤ) * j * s := by
    have hn₁0 : (n₁ : ℤ) ≠ 0 := by exact_mod_cast hn₁.ne'
    apply mul_left_cancel₀ hn₁0
    linear_combination heq + (n₂ : ℤ) * hμ₁
  have hmod₁ : μ * (n₁ : ℤ) ≡ a [ZMOD (q : ℤ) * r] := by
    rw [Int.modEq_iff_dvd, hμ₁]
    exact ⟨-k, by ring⟩
  have hmod₂ : μ * (n₂ : ℤ) ≡ a [ZMOD (q : ℤ) * s] := by
    rw [Int.modEq_iff_dvd, hμ₂]
    exact ⟨j, by ring⟩
  refine ⟨μ, fun m => ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨hm₁, hm₂⟩
    have hc₁ := intModEq_mul_cancel hcop₁ (by simpa only [Nat.cast_mul] using hm₁.trans hmod₁.symm)
    have hc₂ := intModEq_mul_cancel hcop₂ (by simpa only [Nat.cast_mul] using hm₂.trans hmod₂.symm)
    exact intModEq_common_factor hq hcoprs (by simpa only [Nat.cast_mul] using hc₁)
      (by simpa only [Nat.cast_mul] using hc₂)
  · intro h
    exact ⟨((h.of_dvd (dvd_mul_right _ _)).mul_right (n₁ : ℤ)).trans hmod₁,
      ((h.of_dvd (show (q : ℤ) * s ∣ (q : ℤ) * r * s by
        exact ⟨r, by ring⟩)).mul_right (n₂ : ℤ)).trans hmod₂⟩
  · have hc : (μ : ℝ) * (n₁ : ℝ) = (q : ℝ) * r * (k : ℝ) + (a : ℝ) := by exact_mod_cast hμ₁
    have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
    have hs' : (s : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
    have hn' : (n₁ : ℝ) ≠ 0 := by exact_mod_cast hn₁.ne'
    have hk' : (k : ℝ) = (a : ℝ) * (f : ℝ) * v := by exact_mod_cast (show k = a * f * v by rfl)
    rw [← hk']
    field_simp [hq', hr', hs', hn']
    linear_combination hc

end Pascal.Poisson

end SourcePoissonCRT

section SourcePoissonTrunc

namespace Pascal.Poisson

noncomputable section
open Finset SwitchSqrt DistributionSwitch TwinSwitch.Disp TwinSwitch.ETwo
open scoped Classical ComplexConjugate

private theorem coprime_pair_q {q i j : ℕ} (hij : i.Coprime j)
    (hm : i ≡ j [MOD q]) : i.Coprime q ∧ j.Coprime q := by
  have h (i j : ℕ) (hij : i.Coprime j) (hm : i ≡ j [MOD q]) : i.Coprime q := by
    let d := i.gcd q
    have hd : d ∣ i := Nat.gcd_dvd_left _ _
    have hq : d ∣ q := Nat.gcd_dvd_right _ _
    have hdj : d ∣ j := Nat.modEq_zero_iff_dvd.mp ((hm.of_dvd hq).symm.trans hd.modEq_zero_nat)
    have h1 : d ∣ 1 := by rw [← hij.gcd_eq_one]; exact Nat.dvd_gcd hd hdj
    exact Nat.dvd_one.mp h1
  exact ⟨h i j hij hm,h j i hij.symm hm.symm⟩

theorem pair_hard (P : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (a M H q t u i j : ℕ),
    0 < M → 0 < q → 0 < t → 0 < u → 0 < i → 0 < j →
    pairCond q i j → modCond i j t u →
    ‖pairCount a M q t u i j -
      (jointZero M q t u + (M:ℂ)*fullKernel a M (freqs H) (fun _ => 1) q t u i j)‖ ≤
      C * (((q:ℝ)*t*u)/M) * (((q:ℝ)*t*u)/(((H+1:ℕ):ℝ)*M))^P := by
  obtain ⟨C,hC,hPoisson⟩ := finite_poisson_bump P
  refine ⟨C, hC, fun a M H q t u i j hM hq ht hu hi hj hp hm => ?_⟩
  obtain ⟨hiQ,hjQ⟩ := coprime_pair_q hp.2.1 hp.2.2
  obtain ⟨μ,hμ,harg⟩ := joint_residue (a:ℤ) hq ht hu hi hj hp.2.1 hm.1
    (hiQ.mul_right hm.2.2.2.1) (hjQ.mul_right hm.2.2.2.2) hp.2.2
  let d := q*t*u
  have he := hPoisson d (3*M) H μ 0 M
    (Nat.mul_pos (Nat.mul_pos hq ht) hu) le_rfl (by positivity)
      (by push_cast; ring_nf; rfl)
  have hD : (d:ℝ) = (q:ℝ)*t*u := by simp only [d,Nat.cast_mul]
  have hphase (h : ℤ) : eC ((h:ℝ)*((μ:ℝ)-0)/d) =
      mainPhase a q t u i j h * smallPhase a q t u i h := by
    unfold mainPhase smallPhase phaseInv
    rw [← eC_add]
    congr 1
    have h' : (μ:ℝ)/(d:ℝ) =
        ((a:ℝ)*(compDiv q i j:ℝ)*WeakChen17693.zmodInvNat (i*u) (j*t))/((i:ℝ)*u) +
          (a:ℝ)/((d:ℝ)*i) := by simpa only [hD,compDiv,Int.cast_natCast] using harg
    simp only [Int.cast_mul, Int.cast_natCast, Nat.cast_mul, sub_zero]
    rw [← hD]
    calc
      _ = (h:ℝ)*((μ:ℝ)/d) := by ring
      _ = _ := by rw [h']; ring
  have hzero : (0:ℤ) ∈ Icc (-(H:ℤ)) H := by simp
  have hsum :
      (((M:ℝ)/d:ℝ):ℂ) * ∑ h ∈ Icc (-(H:ℤ)) H,
        bumpHat ((h:ℝ)*M/d)*eC ((h:ℝ)*((μ:ℝ)-0)/d) =
        jointZero M q t u+(M:ℂ)*fullKernel a M (freqs H) (fun _ => 1) q t u i j := by
    rw [← add_sum_erase _ _ hzero,mul_add]
    congr 1
    · simp [jointZero,d,eC_zero]
    · unfold fullKernel freqTerm
      simp only [← hD]
      rw [mul_sum,mul_sum]
      refine sum_congr rfl fun h _ => ?_
      rw [hphase]
      simp only [one_mul,Complex.ofReal_div,Complex.ofReal_natCast,d,Nat.cast_mul,Complex.ofReal_mul]
      ring
  have hsame : (∑ m ∈ (Icc 1 (3*M)).filter (fun m : ℕ => (m:ℤ) ≡ μ [ZMOD (d:ℤ)]),
      bumpC ((m:ℝ)/M)) = pairCount a M q t u i j := by
    unfold pairCount
    refine sum_congr ?_ (fun _ _ => rfl)
    ext m
    have hm := hμ (m:ℤ)
    simp only [← Nat.cast_mul, Int.natCast_modEq_iff] at hm
    constructor
    · intro hh
      obtain ⟨hmm, hres⟩ := mem_filter.mp hh
      obtain ⟨h₁, h₂⟩ := hm.mpr hres
      exact mem_filter.mpr ⟨hmm, h₁, h₂⟩
    · intro hh
      obtain ⟨hmm, h₁, h₂⟩ := mem_filter.mp hh
      exact mem_filter.mpr ⟨hmm, hm.mp ⟨h₁, h₂⟩⟩
  rw [hsum] at he
  simp only [sub_zero] at he
  rw [hsame, hD] at he
  exact he

theorem smooth_compare (P : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a H M q t u i j : ℕ), 0 < H → 0 < M → 0 < q → 0 < t → 0 < u →
      ‖fullKernel a M (freqs (2*H)) (cutoffWeight H) q t u i j -
        fullKernel a M (freqs H) (fun _ => 1) q t u i j‖ ≤
        C/(M:ℝ) * (((q:ℝ)*t*u)/((H:ℝ)*M))^P := by
  obtain ⟨C,hC,hdec⟩ := bumpHat_decay (P+1)
  refine ⟨4*C,by positivity,?_⟩
  intro a H M q t u i j hH hM hq ht hu
  let d : ℝ := (q:ℝ)*t*u
  have hd : 0 < d := by dsimp [d]; positivity
  have hM' : 0 < (M:ℝ) := by positivity
  have hH' : 0 < (H:ℝ) := by positivity
  let F (h : ℤ) : ℂ := cutoffWeight H h * freqTerm a M q t u i j h *
    smallPhase a q t u i h / ((q:ℂ)*t*u)
  have hF : fullKernel a M (freqs H) (fun _ => 1) q t u i j = ∑ h ∈ freqs H,F h := by
    unfold fullKernel
    apply sum_congr rfl
    intro h hh
    simp only [F,cutoffWeight_one hH hh,one_mul]
  have hmem := freqs_subset (show H ≤ 2*H by omega)
  change ‖(∑ h ∈ freqs (2*H), F h) - fullKernel a M (freqs H) (fun _ => 1) q t u i j‖ ≤ _
  rw [hF,← sum_sdiff_eq_sub hmem]
  have hCard' : (((freqs (2*H) \ freqs H).card : ℕ) : ℝ) ≤ 4*H := by
    have hh := card_le_card ((sdiff_subset : freqs (2*H) \ freqs H ⊆ freqs (2*H)))
    have hz : (0:ℤ) ∈ Icc (-((2*H:ℕ):ℤ)) ((2*H:ℕ):ℤ) := by simp
    have hb : (freqs (2*H)).card = 4*H := by
      rw [freqs,card_erase_of_mem hz,Int.card_Icc]
      push_cast
      omega
    exact_mod_cast (hh.trans_eq hb)
  have hFle (h : ℤ) (hh : h ∈ freqs (2*H) \ freqs H) :
      ‖F h‖ ≤ C/(d*(H*M/d)^(P+1)) := by
    have hn := (mem_erase.mp (mem_sdiff.mp hh).1).1
    have hlow := freq_abs_gt hn (mem_sdiff.mp hh).2
    have hArg : H*M/d ≤ 1+|(h:ℝ)*M/d| := by
      rw [abs_div,abs_mul,abs_of_pos hM',abs_of_pos hd]
      exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hlow.le hM'.le) hd.le).trans
        (le_add_of_nonneg_left zero_le_one)
    have hB : ‖bumpHat ((h:ℝ)*M/d)‖ ≤ C/(H*M/d)^(P+1) :=
      (hdec _).trans (div_le_div_of_nonneg_left hC.le (by positivity)
        (pow_le_pow_left₀ (by positivity) hArg _))
    unfold F freqTerm
    simp only [norm_div, norm_mul, mainPhase, phaseInv, smallPhase, norm_eC, mul_one,
      Complex.norm_natCast]
    change ‖cutoffWeight H h‖ * ‖bumpHat ((h:ℝ)*M/d)‖ / d ≤ _
    rw [show C/(d*(H*M/d)^(P+1)) = (C/(H*M/d)^(P+1))/d by ring]
    exact div_le_div_of_nonneg_right
      (by simpa only [one_mul] using
        mul_le_mul (cutoffWeight_norm_le _ _) hB (norm_nonneg _) (by norm_num)) hd.le
  calc
    _ ≤ ∑ h ∈ freqs (2*H) \ freqs H, ‖F h‖ := norm_sum_le _ _
    _ ≤ ∑ _h ∈ freqs (2*H) \ freqs H, C/(d*(H*M/d)^(P+1)) := sum_le_sum hFle
    _ ≤ 4*H*(C/(d*(H*M/d)^(P+1))) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hCard' (by positivity)
    _ = _ := by
      rw [pow_succ]
      have hr : (H*M/d : ℝ)⁻¹ = d/(H*M) := inv_div _ _
      rw [div_eq_mul_inv, mul_inv_rev, mul_inv_rev, ← inv_pow, hr]
      change 4*(H:ℝ)*(C*((d/((H:ℝ)*M))*(d/((H:ℝ)*M))^P*d⁻¹)) =
        4*C/(M:ℝ)*(d/((H:ℝ)*M))^P
      field_simp

end

end Pascal.Poisson

end SourcePoissonTrunc

section SourcePoissonSmall

namespace Pascal.Poisson

noncomputable section
open Finset SwitchSqrt DistributionSwitch TwinSwitch.Disp TwinSwitch.ETwo
open scoped Classical ComplexConjugate

private theorem norm_eC_sub_one (x : ℝ) : ‖eC x - 1‖ ≤ 2 * Real.pi * |x| := by
  let t : ℝ := Real.pi*x
  have hexp : eC x - 1 = Complex.exp ((t : ℂ)*Complex.I) *
      (Complex.exp ((t : ℂ)*Complex.I) - Complex.exp ((-(t:ℝ):ℂ)*Complex.I)) := by
    unfold eC
    rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
    have ha : ((t : ℂ)*Complex.I + ((-(t:ℝ):ℂ)*Complex.I)) = 0 := by ring
    have hb : ((t : ℂ)*Complex.I + (t : ℂ)*Complex.I) =
        (((2 * Real.pi * x : ℝ) : ℂ)*Complex.I) := by dsimp [t]; push_cast; ring
    rw [ha, hb, Complex.exp_zero]
  have hs : Complex.exp ((t : ℂ)*Complex.I) - Complex.exp ((-(t:ℝ):ℂ)*Complex.I) =
      (2:ℂ)*Complex.I*(Real.sin t : ℂ) := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I]
    push_cast
    rw [Complex.cos_neg, Complex.sin_neg]
    ring
  rw [hexp, hs, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_mul,
    Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hsin := Real.abs_sin_le_abs (x := t)
  unfold t at hsin
  rw [abs_mul, abs_of_nonneg Real.pi_pos.le] at hsin
  linarith

theorem fold_freqs {A : Type*} [AddCommMonoid A] (K : ℕ) (f : ℤ → A) :
    ∑ h ∈ freqs K, f h = ∑ h ∈ Icc 1 K, (f (h:ℤ)+f (-(h:ℤ))) := by
  have he (h : ℤ) (hh : h ∈ freqs K) :
      h ≠ 0 ∧ -(K:ℤ) ≤ h ∧ h ≤ (K:ℤ) := by
    exact ⟨(mem_erase.mp hh).1, (mem_Icc.mp (mem_erase.mp hh).2)⟩
  have hpos :
      (∑ h ∈ (freqs K).filter (0 < ·), f h) = ∑ h ∈ Icc 1 K, f (h:ℤ) := by
    symm
    refine sum_nbij' (fun n : ℕ => (n:ℤ)) Int.toNat ?_ ?_ ?_ ?_ ?_
    · intro n hn
      have h := mem_Icc.mp hn
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨by omega, mem_Icc.mpr ⟨by omega, by omega⟩⟩, by omega⟩
    · intro h hh
      obtain ⟨hf,hp⟩ := mem_filter.mp hh
      obtain ⟨_, _, hu⟩ := he h hf
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    · intro n _
      simp
    · intro h hh
      exact Int.toNat_of_nonneg (mem_filter.mp hh).2.le
    · intro n _
      rfl
  have hneg : (∑ h ∈ (freqs K).filter (fun h => ¬ 0 < h), f h) =
      ∑ h ∈ Icc 1 K, f (-(h:ℤ)) := by
    symm
    refine sum_nbij' (fun n : ℕ => -(n:ℤ)) (fun h => (-h).toNat) ?_ ?_ ?_ ?_ ?_
    · intro n hn
      have h := mem_Icc.mp hn
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨by omega, mem_Icc.mpr ⟨by omega, by omega⟩⟩, by omega⟩
    · intro h hh
      obtain ⟨hf,hp⟩ := mem_filter.mp hh
      obtain ⟨hn, hl, _⟩ := he h hf
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    · intro n _
      simp
    · intro h hh
      have h : 0 ≤ -h := by have := (mem_filter.mp hh).2; omega
      simp [Int.toNat_of_nonneg h]
    · intro n _
      rfl
  rw [← sum_filter_add_sum_filter_not (freqs K) (0 < ·) f, hpos, hneg, sum_add_distrib]

private theorem inv_square_sum_aux (z : ℝ) (hz : 0 < z) (K : ℕ) :
    ∑ h ∈ Icc 1 K, (1+((h:ℕ):ℝ)*z)⁻¹^2 ≤ (1-(1+(K:ℝ)*z)⁻¹)/z := by
  induction K with
  | zero => simp
  | succ k ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ k+1)]
    let L := 1+(k:ℝ)*z
    let R := 1+((k+1:ℕ):ℝ)*z
    have hL : 0 < L := by unfold L; positivity
    have hR : 0 < R := by unfold R; positivity
    have hLR : L ≤ R := by unfold L R; push_cast; nlinarith only [hz]
    have hInv : R⁻¹ ≤ L⁻¹ := (inv_le_inv₀ hR hL).mpr hLR
    have hstep : (R⁻¹)^2 ≤ (L⁻¹-R⁻¹)/z := by
      have he : (L⁻¹-R⁻¹)/z = R⁻¹*L⁻¹ := by
        have h : R-L = z := by unfold L R; push_cast; ring
        field_simp [hL.ne', hR.ne', hz.ne']
        linarith only [h]
      rw [he, sq]
      exact mul_le_mul_of_nonneg_left hInv (by positivity)
    calc
      _ ≤ (1-L⁻¹)/z+(L⁻¹-R⁻¹)/z := add_le_add ih hstep
      _ = _ := by change _ = (1-R⁻¹)/z; ring

private theorem freq_inv_squares (z : ℝ) (hz : 0 < z) (K : ℕ) :
    ∑ h ∈ freqs K, (1+|(h:ℝ)| * z)⁻¹^2 ≤ 2/z := by
  rw [fold_freqs K]
  simp only [Int.cast_natCast, Int.cast_neg, abs_neg, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
  rw [sum_add_distrib]
  have h := inv_square_sum_aux z hz K
  have ht : (1-(1+(K:ℝ)*z)⁻¹)/z ≤ 1/z :=
    div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) hz.le
  linarith only [h.trans ht, show (1:ℝ)/z+1/z = 2/z by ring]

theorem small_phase_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (a M H q t u i j : ℕ),
      0 < M → 0 < q → 0 < t → 0 < u → 0 < i →
      ‖fullKernel a M (freqs (2*H)) (cutoffWeight H) q t u i j - kernel a M H q t u i j‖ ≤
        C * (a:ℝ) / ((M:ℝ)^2*i) := by
  obtain ⟨C, hC, hdec⟩ := bumpHat_decay 3
  refine ⟨4*Real.pi*C, by positivity, fun a M H q t u i j hM hq ht hu hi => ?_⟩
  let d : ℝ := (q:ℝ)*t*u
  let z := (M:ℝ)/d
  have hd : 0 < d := by unfold d; positivity
  have hz : 0 < z := by unfold z; positivity
  have hM' : (0:ℝ) < M := Nat.cast_pos.mpr hM
  have hi' : (0:ℝ) < i := Nat.cast_pos.mpr hi
  let G (h : ℤ) : ℂ := cutoffWeight H h * freqTerm a M q t u i j h *
      (smallPhase a q t u i h-1) / ((q:ℂ)*t*u)
  have hsum : fullKernel a M (freqs (2*H)) (cutoffWeight H) q t u i j -
        kernel a M H q t u i j = ∑ h ∈ freqs (2*H), G h := by
    unfold fullKernel kernel cutJointNZ G
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun h _ => ?_
    unfold freqTerm mainPhase
    ring
  have hlocal (h : ℤ) :
      ‖G h‖ ≤ (2*Real.pi*C*(a:ℝ)/((M:ℝ)*i*d)) * (1+|(h:ℝ)| * z)⁻¹^2 := by
    let v := |(h:ℝ)| * z
    have hv : 0 ≤ v := mul_nonneg (abs_nonneg _) hz.le
    have hB : ‖bumpHat ((h:ℝ)*M/d)‖ ≤ C/(1+v)^3 := by
      simpa only [abs_div, abs_mul, abs_of_pos hM', abs_of_pos hd, v, z, mul_div_assoc] using
        hdec ((h:ℝ)*M/d)
    have hsmall := norm_eC_sub_one ((a:ℝ)*h/(d*i))
    have haPos : (0:ℝ) ≤ a := Nat.cast_nonneg _
    have hsi : ‖smallPhase a q t u i h-1‖ ≤ 2*Real.pi*(a:ℝ)*v/((M:ℝ)*i) := by
      change ‖eC ((a:ℝ)*h/(d*i))-1‖ ≤ _
      refine hsmall.trans_eq ?_
      rw [abs_div, abs_mul, abs_of_nonneg (mul_nonneg hd.le hi'.le), abs_of_nonneg haPos]
      unfold v z
      field_simp
    unfold G freqTerm mainPhase phaseInv
    simp only [norm_mul, norm_div, norm_eC, mul_one, Complex.norm_natCast]
    change ‖cutoffWeight H h‖ * ‖bumpHat ((h:ℝ)*M/d)‖ *
      ‖smallPhase a q t u i h-1‖ / d ≤ _
    have hcoef : 0 ≤ 2*Real.pi*C*(a:ℝ)/((M:ℝ)*i*d) := by positivity
    calc
      _ ≤ (1 * (C/(1+v)^3) * (2*Real.pi*(a:ℝ)*v/((M:ℝ)*i))) / d := by
        apply div_le_div_of_nonneg_right _ hd.le
        exact mul_le_mul
          (mul_le_mul (cutoffWeight_norm_le _ _) hB (norm_nonneg _) zero_le_one)
          hsi (norm_nonneg _) (by positivity)
      _ = (2*Real.pi*C*(a:ℝ)/((M:ℝ)*i*d)) * (v/(1+v)^3) := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hcoef
        change v/(1+v)^3 ≤ (1+v)⁻¹^2
        rw [inv_pow, ← one_div, pow_succ]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hh := mul_le_mul_of_nonneg_right (show v ≤ 1+v by linarith) (sq_nonneg (1+v))
        linarith only [hh]
  rw [hsum]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ h ∈ freqs (2*H),
      (2*Real.pi*C*(a:ℝ)/((M:ℝ)*i*d)) * (1+|(h:ℝ)| * z)⁻¹^2 := sum_le_sum fun h _ => hlocal h
    _ ≤ (2*Real.pi*C*(a:ℝ)/((M:ℝ)*i*d)) * (2/z) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (freq_inv_squares z hz _) (by positivity)
    _ = _ := by unfold z; field_simp; ring

end

end Pascal.Poisson

end SourcePoissonSmall

section SourcePoissonPoint

namespace Pascal.Poisson

noncomputable section
open Finset SwitchSqrt DistributionSwitch TwinSwitch.Disp TwinSwitch.ETwo
open scoped Classical ComplexConjugate

theorem residual_bound (P : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a M H q t u i j : ℕ),
      0 < H → 0 < M → 0 < q → 0 < t → 0 < u → 0 < i → 0 < j →
      pairCond q i j → modCond i j t u →
      ‖residual a M H q t u i j‖ ≤
        C * ((1+((q:ℝ)*t*u)/M) * (((q:ℝ)*t*u)/((H:ℝ)*M))^P +
          (a:ℝ)/((M:ℝ)*i)) := by
  obtain ⟨A,hA,ha⟩ := pair_hard P
  obtain ⟨B,hB,hb⟩ := smooth_compare P
  obtain ⟨C,hC,hc⟩ := small_phase_bound
  refine ⟨A+B+C, by positivity, fun a M H q t u i j hH hM hq ht hu hi hj hp hm => ?_⟩
  let d : ℝ := (q:ℝ)*t*u
  let r := d/((H:ℝ)*M)
  let G₀ := fullKernel a M (freqs H) (fun _ => 1) q t u i j
  let G₁ := fullKernel a M (freqs (2*H)) (cutoffWeight H) q t u i j
  let G₂ := kernel a M H q t u i j
  let W := pairCount a M q t u i j - (jointZero M q t u+(M:ℂ)*G₀)
  have hdecomp : residual a M H q t u i j = W+(M:ℂ)*(G₀-G₁)+(M:ℂ)*(G₁-G₂) := by
    unfold residual W
    ring
  have hW : ‖W‖ ≤ A*(d/M)*r^P := by
    refine (ha a M H q t u i j hM hq ht hu hi hj hp hm).trans ?_
    change A*(d/M)*(d/(((H+1:ℕ):ℝ)*M))^P ≤ _
    unfold r
    gcongr
    linarith
  have hG₁ : ‖(M:ℂ)*(G₀-G₁)‖ ≤ B*r^P := by
    rw [norm_mul, norm_sub_rev, Complex.norm_natCast]
    refine (mul_le_mul_of_nonneg_left (hb a H M q t u i j hH hM hq ht hu) (by positivity)).trans_eq ?_
    change (M:ℝ)*(B/(M:ℝ)*r^P) = _
    field_simp
  have hG₂ : ‖(M:ℂ)*(G₁-G₂)‖ ≤ C*(a:ℝ)/((M:ℝ)*i) := by
    rw [norm_mul, Complex.norm_natCast]
    refine (mul_le_mul_of_nonneg_left (hc a M H q t u i j hM hq ht hu hi) (by positivity)).trans_eq ?_
    field_simp
  rw [hdecomp]
  refine ((norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add hW hG₁)) hG₂)).trans ?_
  let X := (1+d/M)*r^P
  let Y := (a:ℝ)/((M:ℝ)*i)
  have hR : 0 ≤ r^P := by unfold r d; positivity
  have hD : 0 ≤ d/M := by unfold d; positivity
  have hX : 0 ≤ X := mul_nonneg (by linarith) hR
  have hY : 0 ≤ Y := by unfold Y; positivity
  have h1 : A*(d/M)*r^P ≤ A*X := by
    unfold X
    rw [mul_assoc A]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hR) hA.le
    linarith
  have h2 : B*r^P ≤ B*X := by
    unfold X
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hR (by linarith)) hB.le
  have h3 : C*(a:ℝ)/((M:ℝ)*i) = C*Y := by unfold Y; ring
  calc
    A*(d/M)*r^P+B*r^P+C*(a:ℝ)/((M:ℝ)*i) ≤ A*X+B*X+C*Y :=
      (add_le_add) (add_le_add h1 h2) h3.le
    _ ≤ A*(X+Y)+B*(X+Y)+C*(X+Y) := by
      exact add_le_add
        (add_le_add (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hY) hA.le)
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hY) hB.le))
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hX) hC.le)
    _ = _ := by change _ = (A+B+C)*(X+Y); ring

theorem pairCount_swap (a M q t u i j : ℕ) :
    pairCount a M q t u i j = pairCount a M q u t j i := by
  simp only [pairCount, and_comm]

theorem zero_swap (M q t u : ℕ) :
    jointZero M q t u = jointZero M q u t := by
  unfold jointZero
  rw [mul_right_comm (q:ℂ)]

end

end Pascal.Poisson

end SourcePoissonPoint

section SourcePoissonCount

namespace Pascal.Poisson

noncomputable section
open Finset SwitchSqrt DistributionSwitch TwinSwitch.Disp TwinSwitch.ETwo
open scoped Classical ComplexConjugate

private theorem card_row {N Q q i : ℕ} (hQ : 0 < Q) (hq : Q ≤ q) (hQN : Q ≤ N) :
    (((Ioc N (2*N)).filter (fun j => j % q = i % q)).card:ℝ) ≤ 3*(N:ℝ)/Q := by
  let T := (Ioc N (2*N)).filter (fun j => j % q = i % q)
  have hc : T.card ≤ 2*N/q+1 := by
    rw [← card_range (2*N/q+1)]
    refine card_le_card_of_injOn (fun j => j/q) ?_ ?_
    · intro j hj
      exact mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right (mem_Ioc.mp (mem_filter.mp hj).1).2))
    · intro j hj k hk h
      change j/q = k/q at h
      have hmod : j % q = k % q := (mem_filter.mp hj).2.trans (mem_filter.mp hk).2.symm
      calc
        j = j % q + q*(j/q) := (Nat.mod_add_div j q).symm
        _ = k % q + q*(k/q) := by rw [hmod, h]
        _ = k := Nat.mod_add_div k q
  have hqp : 0 < q := hQ.trans_le hq
  have hqr : (0:ℝ) < q := Nat.cast_pos.mpr hqp
  have hQR : (0:ℝ) < Q := Nat.cast_pos.mpr hQ
  calc
    _ ≤ ((2*N/q+1:ℕ):ℝ) := Nat.cast_le.mpr hc
    _ ≤ 2*(N:ℝ)/q+1 := by
      rw [Nat.cast_add, Nat.cast_one]
      exact add_le_add_left (show ((2*N/q:ℕ):ℝ) ≤ 2*(N:ℝ)/q from
        by simpa only [Nat.cast_mul, Nat.cast_ofNat] using
          (Nat.cast_div_le (m := 2*N) (n := q) : ((2*N/q:ℕ):ℝ) ≤ ((2*N:ℕ):ℝ)/q)) 1
    _ ≤ 2*(N:ℝ)/Q+(N:ℝ)/Q := add_le_add
      (div_le_div_of_nonneg_left (by positivity) hQR (Nat.cast_le.mpr hq))
      ((le_div_iff₀ hQR).mpr (by have h : (Q:ℝ) ≤ N := Nat.cast_le.mpr hQN; linarith only [h]))
    _ = _ := by ring

theorem orientedPairs_norm_bound {N Q q : ℕ} {T : Finset ℕ}
    (β : ℕ → ℂ) (F : ℕ → ℝ) (g : ℕ → ℕ → ℕ → ℕ → ℕ → ℂ)
    {A B E : ℝ} (hQ : 0 < Q) (hq : Q ≤ q) (hQN : Q ≤ N)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hE : 0 ≤ E)
    (hF : ∀ i ∈ Ioc N (2*N), |F i| ≤ A) (hβ : ∀ t ∈ T, ‖β t‖ ≤ B)
    (hg : ∀ i ∈ Ioc N (2*N), ∀ j ∈ Ioc N (2*N), ∀ t ∈ T, ∀ u ∈ T,
      pairCond q i j → modCond i j t u → ‖g q t u i j‖ ≤ E) :
    ‖orientedPairs N T β F q g‖ ≤ (3*(N:ℝ)^2/Q) * (T.card:ℝ)^2*A^2*B^2*E := by
  let I := Ioc N (2*N)
  let G (i j : ℕ) : ℂ :=
    if pairCond q i j then (F i:ℂ)*(F j:ℂ)*∑ t ∈ T, ∑ u ∈ T,
      if modCond i j t u then β t * conj (β u) * (if j < i then g q t u i j else 0) else 0
    else 0
  let D := (T.card:ℝ)^2*A^2*B^2*E
  have hD : 0 ≤ D := by unfold D; positivity
  have hpoint (i : ℕ) (hi : i ∈ I) (j : ℕ) (hj : j ∈ I) : ‖G i j‖ ≤ D := by
    unfold G
    by_cases hp : pairCond q i j
    · rw [ite_eq_left hp]
      have hinner (t : ℕ) (ht : t ∈ T) (u : ℕ) (hu : u ∈ T) :
          ‖if modCond i j t u then β t*conj (β u)*(if j < i then g q t u i j else 0) else 0‖ ≤ B^2*E := by
        split_ifs with hm
        · rw [norm_mul, norm_mul, Complex.norm_conj, sq]
          exact mul_le_mul (mul_le_mul (hβ t ht) (hβ u hu) (norm_nonneg _) hB)
            (hg i hi j hj t ht u hu hp hm) (norm_nonneg _) (mul_nonneg hB hB)
        all_goals simp only [mul_zero, norm_zero]; positivity
      have hsum : ‖∑ t ∈ T, ∑ u ∈ T, if modCond i j t u then
          β t*conj (β u)*(if j < i then g q t u i j else 0) else 0‖ ≤
          (T.card:ℝ)^2*(B^2*E) := by
        refine ((norm_sum_le _ _).trans (sum_le_sum fun t ht =>
           (norm_sum_le _ _).trans (sum_le_sum fun u hu => hinner t ht u hu))).trans_eq ?_
        simp only [sum_const, nsmul_eq_mul]
        ring
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      refine (mul_le_mul (mul_le_mul (hF i hi) (hF j hj) (abs_nonneg _) hA) hsum
        (norm_nonneg _) (by positivity)).trans_eq ?_
      unfold D
      ring
    · simpa only [ite_eq_right hp, norm_zero] using hD
  have hrows (i : ℕ) (hi : i ∈ I) : ‖∑ j ∈ I, G i j‖ ≤ (3*(N:ℝ)/Q)*D := by
    let T₀ := I.filter (fun j => j % q = i % q)
    have he : (∑ j ∈ I, G i j) = ∑ j ∈ T₀, G i j := by
      symm
      apply sum_subset (filter_subset _ _)
      intro j hj hj'
      have hn : ¬ j % q = i % q := fun h => hj' (mem_filter.mpr ⟨hj,h⟩)
      have hp : ¬ pairCond q i j := fun h => hn h.2.2.symm
      simp [G, hp]
    rw [he]
    refine ((norm_sum_le _ _).trans
      (sum_le_sum fun j hj => hpoint i hi j (mem_filter.mp hj).1)).trans ?_
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (card_row hQ hq hQN) hD
  change ‖∑ i ∈ I, ∑ j ∈ I, G i j‖ ≤ _
  refine ((norm_sum_le _ _).trans (sum_le_sum hrows)).trans_eq ?_
  have hc : I.card = N := by unfold I; rw [Nat.card_Ioc]; omega
  simp only [sum_const, nsmul_eq_mul, hc, D]
  ring

theorem oriented_poisson (a M H N : ℕ) (T : Finset ℕ) (β : ℕ → ℂ) (F : ℕ → ℝ) (q : ℕ) :
    weightedPairs N T β F q (pairCount a M) - Pascal.Zero.goodZero M N T β F q =
      (M:ℂ)*(orientedRaw a M H N T β F q + conj (orientedRaw a M H N T β F q)) +
        (orientedPairs N T β F q (residual a M H) +
          conj (orientedPairs N T β F q (residual a M H))) := by
  rw [pair_base_orient]
  have h (q t u i j : ℕ) :
      pairCount a M q t u i j - jointZero M q t u =
        residual a M H q t u i j + (M:ℂ)*kernel a M H q t u i j := by
    unfold residual
    ring
  have hE :
      orientedPairs N T β F q (fun q t u i j => pairCount a M q t u i j - jointZero M q t u) =
        orientedPairs N T β F q (residual a M H) + (M:ℂ)*orientedRaw a M H N T β F q := by
    have h' (q t u i j : ℕ) :
        residual a M H q t u i j =
          (pairCount a M q t u i j - jointZero M q t u) - (M:ℂ)*kernel a M H q t u i j := by
      unfold residual
      ring
    have ht := congrArg (orientedPairs N T β F q)
      (show residual a M H = _ from funext fun q => funext fun t => funext fun u =>
         funext fun i => funext fun j => h' q t u i j)
    rw [orientedPairs_sub, orientedPairs_mul, ← orientedRaw_eq] at ht
    rw [ht]
    ring
  rw [hE]
  simp only [map_add, map_mul, Complex.conj_natCast]
  ring

theorem oriented_error_of_bound (a M H N : ℕ) (T : Finset ℕ) (β : ℕ → ℂ) (F : ℕ → ℝ) (q : ℕ)
    {D : ℝ} (hD : ‖orientedPairs N T β F q (residual a M H)‖ ≤ D) :
    ‖weightedPairs N T β F q (pairCount a M) - Pascal.Zero.goodZero M N T β F q -
      (M:ℂ)*(orientedRaw a M H N T β F q + conj (orientedRaw a M H N T β F q))‖ ≤ 2*D := by
  rw [oriented_poisson, add_sub_cancel_left]
  exact (norm_add_le _ _).trans
    (by rw [Complex.norm_conj, two_mul]; exact add_le_add hD hD)

end

end Pascal.Poisson

end SourcePoissonCount
