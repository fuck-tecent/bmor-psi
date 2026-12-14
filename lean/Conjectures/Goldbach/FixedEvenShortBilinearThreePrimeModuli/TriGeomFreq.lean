import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.ProfileArrayDefs
import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriData
import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriScale
import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriFiber

/- TriMellinDefs -/
section

/-!
Real modulus scale and arbitrary coefficients in the mixed completion.
The normalization adapts Goldbach-Proofs, PortWangSieveSbbSameBandPairLowerPremise
MixRange and ProfileArrayDefs (Apache-2.0).
-/

open Finset BB.Profile
open Goldbach.Dyadic2k.HighModulus.BilateralLocal
noncomputable section
namespace Tri

def mixD (M N C : ℝ) (L r : ℕ) : ℝ :=
  4*Real.pi*Real.sqrt (M*L*N)/(C*Real.sqrt r)

def mixCost (H r s L : ℕ) (δ M N C R Z : ℝ) : ℝ :=
  R * ((H:ℝ)^δ * max ((H:ℝ)^(1/4:ℝ)) (Real.sqrt ((r*s:ℕ):ℝ))) *
    (Real.sqrt r * (max 1 (mixD M N C L r)⁻¹ * Real.sqrt (M*N/((r:ℝ)*s)) *
      (Z + Real.sqrt (N/((r:ℝ)*s)) * Real.sqrt (2*M) * Z)))

def MellinAt (H : ℕ) (δ : ℝ) : Prop :=
  ∀ (r s L : ℕ), Odd r → Odd s → r.Coprime s →
    0 < L → L ≤ H → ((r*s:ℕ):ℝ) ≤ (H:ℝ) → L.Coprime (r*s) →
    ∀ ε : ℤ, |ε| = 1 → ∀ M N C : ℝ, 0 < C →
    (H:ℝ)^(-(9:ℝ)) ≤ mixD M N C L r → mixD M N C L r ≤ (H:ℝ)^(δ/160:ℝ) →
    M ≤ (H:ℝ)^10 → N ≤ (H:ℝ)^10 →
    ∀ S T : Finset ℕ, freqBox S M → freqBox T N →
    ∀ (W V : ℝ → ℂ) (R : ℝ), (∀ x, W x ≠ 0 → x ≤ 4) → 0 ≤ R →
    (∀ x μ : ℝ, 1/100 ≤ |x| → |x| ≤ 100 →
      Regular (fun h : ℝ => W (x * Real.exp (-h)) * V (μ / (x * Real.exp (-h)))) R) →
    ∀ (a : ℕ → ℕ → ℂ) (Z : ℝ), 0 ≤ Z → (∀ m ∈ S, ∀ n ∈ T, ‖a m n‖ ≤ Z) →
    ∀ (μ : ℕ → ℝ) (Y : ℕ), 4*C ≤ (s:ℝ)*Y →
      ‖(Real.sqrt r:ℂ) * ∑ m ∈ S, ∑ n ∈ T, a m n *
        ∑ c ∈ Icc 1 Y, W (((s*c:ℕ):ℝ)/C) * V (μ m / (((s*c:ℕ):ℝ)/C)) *
          geomTerm r s c ε (fun _ => 1) m (L*n)‖ ≤ mixCost H r s L δ M N C R Z

end Tri
end

end

/- TriMellinKloDefs -/
section

/-!
Unnormalized complete sums. The unit guard and the second frequency
match Goldbach-Proofs, Dyadic2kLitHighModulusGhClosure.Part003.geomTerm
(Apache-2.0).
-/

open Finset
open Goldbach.Dyadic2k.HighModulus Goldbach.Dyadic2k.HighModulus.BilateralLocal
noncomputable section
namespace Tri

def kloTerm (r s L : ℕ) (ε : ℤ) (C : ℝ) (μ : ℕ → ℝ) (m n c : ℕ) : ℂ :=
  if h : r.Coprime (s*c) ∧ s*c ≠ 0 then
    letI : NeZero (s*c) := ⟨h.2⟩
    Wc (((s*c:ℕ):ℝ)/C) * Wh (μ m / ((s*c:ℕ):ℝ)) *
      kloostermanSum (s*c) m
        ((↑(ZMod.unitOfCoprime r h.1)⁻¹ : ZMod (s*c)) * ((ε:ZMod (s*c))*((L*n:ℕ):ZMod (s*c)))) /
      ((s*c:ℕ):ℂ)
  else 0

def KloAt (H : ℕ) (δ R : ℝ) : Prop :=
  ∀ (r s L : ℕ), Odd r → Odd s → r.Coprime s →
    0 < L → L ≤ H → ((r*s:ℕ):ℝ) ≤ (H:ℝ) → L.Coprime (r*s) →
    ∀ ε : ℤ, |ε| = 1 → ∀ M N C : ℝ, 0 < C →
    (H:ℝ)^(-(9:ℝ)) ≤ mixD M N C L r → mixD M N C L r ≤ (H:ℝ)^(δ/160:ℝ) →
    M ≤ (H:ℝ)^10 → N ≤ (H:ℝ)^10 →
    ∀ S T : Finset ℕ, freqBox S M → freqBox T N →
    ∀ (a : ℕ → ℕ → ℂ) (Z : ℝ), 0 ≤ Z → (∀ m ∈ S, ∀ n ∈ T, ‖a m n‖ ≤ Z) →
    ∀ (μ : ℕ → ℝ) (Y : ℕ), 4*C ≤ (s:ℝ)*Y →
      ‖∑ m ∈ S, ∑ n ∈ T, a m n * ∑ c ∈ Icc 1 Y, kloTerm r s L ε C μ m n c‖ ≤
        mixCost H r s L δ M N C R Z

end Tri
end

end

/- TriGeomDefs -/
section

/-! Signed frequencies after removing the coprimality with the shift.
For equal primes we cancel one copy of the prime in both the numerator
and the inverse modulus before grouping the frequencies. -/

open Finset Goldbach.Dyadic2k.HighModulus
noncomputable section
namespace Tri
namespace Geom

def level (s s' : ℕ) : ℕ := if s = s' then s else s*s'

def diff (s s' : ℕ) (z : ℤ × ℤ) : ℤ :=
  if s = s' then z.1 - z.2 else z.1 * s' - z.2 * s

def twist (t j : ℕ) (m : ℤ) : ℂ :=
  if h : 0 < t then
    letI : NeZero t := ⟨h.ne'⟩
    ZMod.stdAddChar ((m : ZMod t) * (j : ZMod t)⁻¹)
  else 0

def kernel (r q A : ℕ) (m k : ℤ) : ℂ :=
  if hc : r.Coprime q ∧ q ≠ 0 then
    letI : NeZero q := ⟨hc.2⟩
    kloostermanSum q (-(m : ZMod q))
      ((↑(ZMod.unitOfCoprime r hc.1)⁻¹ : ZMod q) * ((k : ZMod q) * A))
  else 0

def supported (s s' b : ℕ) (A : Finset (ℤ × ℤ)) : Prop :=
  ∀ z ∈ A, z.1 ∈ Slope.freq b ∧ z.2 ∈ Slope.freq b ∧ z.1 * s' - z.2 * s ≠ 0

def freqPairs (A : Finset (ℤ × ℤ)) (s s' : ℕ) (k : ℤ) : Finset (ℤ × ℤ) :=
  A.filter (fun z => diff s s' z = k)

def ceiling (s s' b : ℕ) : ℕ := if s = s' then 2*b else b*(s + s')

def cost (D s s' : ℕ) : ℝ := if s = s' then (D:ℝ) else 1

theorem twist_norm {t : ℕ} (ht : 0 < t) (j : ℕ) (m : ℤ) : ‖twist t j m‖ = 1 := by
  let : NeZero t := ⟨ht.ne'⟩
  rw [twist, dite_eq_left ht]
  exact (ZMod.toCircle _).norm_coe

theorem level_dvd (s s' : ℕ) : level s s' ∣ s*s' := by
  unfold level
  split
  · exact dvd_mul_right _ _
  · exact dvd_refl _

theorem level_coprime {s s' n : ℕ} :
    (level s s').Coprime n ↔ (s*s').Coprime n := by
  unfold level
  split
  · subst s'
    simp [Nat.coprime_mul_iff_left]
  · rfl

end Geom

def geomOne (A s s' t n j : ℕ) (h h' m : ℤ) : ℂ :=
  Geom.twist t j m * Geom.kernel (Geom.level s s') (n*t) A m (Geom.diff s s' (h,h'))

theorem geomOne_eq {s s' t n : ℕ} [NeZero n] [NeZero t]
    (A j : ℕ) (h h' m : ℤ) (hr : (if s=s' then s else s*s').Coprime (n*t)) :
    geomOne A s s' t n j h h' m =
      ZMod.stdAddChar ((m:ZMod t)*(j:ZMod t)⁻¹) *
        kloostermanSum (n*t) (-(m:ZMod (n*t)))
          ((↑(ZMod.unitOfCoprime _ hr)⁻¹:ZMod (n*t)) *
          (((if s=s' then h-h' else h*s'-h'*s : ℤ) : ZMod (n*t)) * A)) := by
  rw [geomOne, Geom.twist, dite_eq_left (NeZero.pos t), Geom.kernel, Geom.level,
    dite_eq_left (And.intro hr (NeZero.ne (n*t)))]
  rfl

end Tri
end

end

/- TriGeomFreq -/
section

/-! Group the two signed source frequencies by their determinant.
For unequal primes the short ranges make this map injective. -/

open Finset
noncomputable section
namespace Tri.Geom

def signs : Finset ℤ := {1, -1}

theorem sign_abs {σ : ℤ} (h : σ ∈ signs) : |σ| = 1 := by
  simp [signs] at h
  rcases h with rfl | rfl <;> norm_num

theorem signed_mem {M m : ℕ} (hm : m ∈ Icc 1 M) {σ : ℤ} (hσ : σ ∈ signs) :
    σ * (m:ℤ) ∈ Slope.freq M := by
  simp [signs] at hσ
  rw [mem_Icc] at hm
  rcases hσ with rfl | rfl <;> simp [Slope.freq] <;> omega

theorem sum_freq (M : ℕ) (f : ℤ → ℂ) :
    (∑ z ∈ Slope.freq M, f z) = ∑ σ ∈ signs, ∑ m ∈ Icc 1 M, f (σ * m) := by
  symm
  rw [← sum_product (f := fun z : ℤ × ℕ => f (z.1 * z.2))]
  refine sum_bij (fun z _ => z.1 * (z.2:ℤ)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro z hz
    exact signed_mem (mem_product.mp hz).2 (mem_product.mp hz).1
  · rintro ⟨σ,m⟩ h ⟨τ,n⟩ h' he
    simp [signs] at h h'
    rcases h.1 with rfl | rfl <;> rcases h'.1 with rfl | rfl <;> simp at he ⊢ <;> omega
  · intro z hz
    simp only [Slope.freq, mem_erase, mem_Icc] at hz
    rcases le_total 0 z with hp | hn
    · refine ⟨(1,z.toNat), ?_, ?_⟩ <;> simp [signs] <;> omega
    · refine ⟨(-1,(-z).toNat), ?_, ?_⟩ <;> simp [signs] <;> omega

variable {b D s s' : ℕ} {A : Finset (ℤ × ℤ)}

theorem diff_mem (ha : supported s s' b A) (z : ℤ × ℤ) (hz : z ∈ A) :
    diff s s' z ∈ Slope.freq (ceiling s s' b) := by
  obtain ⟨h,h',hn⟩ := ha z hz
  simp only [Slope.freq, mem_erase, mem_Icc] at h h' ⊢
  by_cases he : s = s'
  · subst s'
    simp only [diff, ceiling, ite_true]
    constructor
    · intro he
      exact hn (by rw [sub_eq_zero.mp he, sub_self])
    · omega
  · simp only [diff, ceiling, ite_eq_right he]
    refine ⟨hn, ?_⟩
    push_cast
    have h1 := mul_le_mul_of_nonneg_right h.2.1 (Int.natCast_nonneg s')
    have h2 := mul_le_mul_of_nonneg_right h.2.2 (Int.natCast_nonneg s')
    have h3 := mul_le_mul_of_nonneg_right h'.2.1 (Int.natCast_nonneg s)
    have h4 := mul_le_mul_of_nonneg_right h'.2.2 (Int.natCast_nonneg s)
    constructor <;> linarith

theorem pairs_card (hd : 0 < D) (hs : s.Prime) (hs' : s'.Prime) (hds : D ≤ s)
    (hb : 4*b ≤ D) (ha : supported s s' b A) (k : ℤ) :
    ((freqPairs A s s' k).card:ℝ) ≤ cost D s s' := by
  by_cases he : s = s'
  · subst s'
    rw [cost, ite_eq_left rfl]
    have hsub : (freqPairs A s s k).card ≤ (Icc (-(b:ℤ)) b).card := by
      apply card_le_card_of_injOn Prod.fst
      · intro z hz
        exact (mem_erase.mp (ha z (mem_filter.mp hz).1).1).2
      · intro z hz y hy heq
        have h1 := (mem_filter.mp hz).2
        have h2 := (mem_filter.mp hy).2
        simp [diff] at h1 h2
        exact Prod.ext heq (by linarith)
    rw [Int.card_Icc] at hsub
    exact_mod_cast (show (freqPairs A s s k).card ≤ D by omega)
  · rw [cost, ite_eq_right he]
    have hc : (freqPairs A s s' k).card ≤ 1 := by
      apply card_le_one.mpr
      intro z hz y hy
      obtain ⟨hz,h1⟩ := mem_filter.mp hz
      obtain ⟨hy,h2⟩ := mem_filter.mp hy
      simp only [diff, ite_eq_right he] at h1 h2
      have hm : (z.1-y.1) * (s':ℤ) = (z.2-y.2) * (s:ℤ) := by linarith only [h1, h2]
      have hm' := congrArg Int.natAbs hm
      simp only [Int.natAbs_mul, Int.natAbs_natCast] at hm'
      have hdiv : s ∣ (z.1-y.1).natAbs :=
        ((Nat.coprime_primes hs hs').mpr he).dvd_of_dvd_mul_right
          (by rw [hm']; exact dvd_mul_left _ _)
      have hz' := mem_Icc.mp (mem_erase.mp (ha z hz).1).2
      have hy' := mem_Icc.mp (mem_erase.mp (ha y hy).1).2
      have heq : z.1 = y.1 := by
        by_contra hne
        have := Nat.le_of_dvd (by omega) hdiv
        omega
      rw [heq, sub_self, zero_mul] at hm
      exact Prod.ext heq (sub_eq_zero.mp ((mul_eq_zero.mp hm.symm).resolve_right
        (by exact_mod_cast hs.ne_zero)))
    exact_mod_cast hc

def grouped (A : Finset (ℤ × ℤ)) (s s' t j : ℕ) (a : ℤ → ℤ → ℤ → ℂ) (m k : ℤ) : ℂ :=
  ∑ z ∈ freqPairs A s s' k, a z.1 z.2 m * twist t j m

theorem grouped_norm {t : ℕ} (ht : 0 < t) (hd : 0 < D)
    (hs : s.Prime) (hs' : s'.Prime) (hds : D ≤ s) (hb : 4*b ≤ D)
    (ha : supported s s' b A) (j : ℕ) (a : ℤ → ℤ → ℤ → ℂ) (m k : ℤ)
    (hw : ∀ z ∈ A, ‖a z.1 z.2 m‖ ≤ 1) :
    ‖grouped A s s' t j a m k‖ ≤ cost D s s' := by
  unfold grouped
  refine (norm_sum_le _ _).trans ?_
  apply le_trans _ (pairs_card hd hs hs' hds hb ha k)
  calc
    _ ≤ ∑ _z ∈ freqPairs A s s' k, (1 : ℝ) := by
      refine sum_le_sum fun z hz => ?_
      rw [norm_mul, twist_norm ht, mul_one]
      exact hw z (mem_filter.mp hz).1
    _ = _ := by simp

theorem reindex (ha : supported s s' b A) (t j M : ℕ) (a : ℤ → ℤ → ℤ → ℂ)
    (g : ℤ → ℤ → ℂ) :
    (∑ z ∈ A, ∑ m ∈ Slope.freq M, a z.1 z.2 m * twist t j m * g m (diff s s' z)) =
      ∑ σ ∈ signs, ∑ τ ∈ signs, ∑ i ∈ Icc 1 M, ∑ k ∈ Icc 1 (ceiling s s' b),
        grouped A s s' t j a (σ*i) (τ*k) * g (σ*i) (τ*k) := by
  rw [sum_comm, sum_freq]
  refine sum_congr rfl fun σ _ => ?_
  rw [sum_comm (s := signs)]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_freq _ (fun k => grouped A s s' t j a (σ*i) k * g (σ*i) k),
      ← sum_fiberwise_of_maps_to (diff_mem ha)]
  refine sum_congr rfl fun k _ => ?_
  rw [grouped, sum_mul]
  refine sum_congr rfl fun z hz => ?_
  rw [(mem_filter.mp hz).2]

end Tri.Geom
end

end
