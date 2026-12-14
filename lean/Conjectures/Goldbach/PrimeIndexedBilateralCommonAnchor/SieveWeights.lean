import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.SieveModel
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.SieveTransfer
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.BlockSieve
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.Sieve

open Finset MeasureTheory
open scoped Classical
namespace BilateralAnchor

noncomputable def atomTailSet (R z : ℝ) (n : ℕ) :=
  (range n).biUnion (atomBlock (atomPrimes R) R z)

theorem atomTailSet_sub {R z : ℝ} {n : ℕ} :
    atomTailSet R z n ⊆ atomPrimes R := by
  intro p h
  obtain ⟨i,_,hp⟩ := mem_biUnion.mp h
  exact (mem_filter.mp hp).1

theorem atomTailSet_gt {R z : ℝ} {n p : ℕ} (hp : p ∈ atomTailSet R z n) : z < (p:ℝ) := by
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hp
  exact (max_lt_iff.mp (mem_filter.mp hi).2.1).1

theorem atomTailSet_disjoint (R z : ℝ) (n : ℕ) :
    Disjoint (atomPrimes z) (atomTailSet R z n) :=
  disjoint_left.mpr fun _ h h' => (atomTailSet_gt h').not_ge (mem_atomPrimes.mp h).2

def atomColumns (Q : ℕ) (b : Fin 20 → ℤ) (F : Finset (Fin 20)) (p : ℕ) (j : ↥F) :=
  atomLocalHit Q b p j.val

noncomputable def atomFamily (Q : ℕ) (R z : ℝ) (n : ℕ)
    (b : Fin 20 → ℤ) (F : Finset (Fin 20)) :=
  atomLargeWeight (atomBlock (atomPrimes R) R z) n (atomColumns Q b F)

variable {Q : ℕ} [NeZero Q] {R z : ℝ} {n : ℕ}

theorem atomColumns_depends (hT : sievePrimes Q (atomTailSet R z n))
    (b : Fin 20 → ℤ) (F : Finset (Fin 20)) (p : ℕ) (hp : p ∈ atomTailSet R z n)
    (j : ↥F) : sieveDepends {p} (fun x => x ∈ atomColumns Q b F p j) := by
  let : Fact p.Prime := ⟨(hT p hp).1⟩
  exact atomLocalHit_depends (hT p hp).2 b j.val

omit [NeZero Q] in
theorem atomFamily_nonneg (b : Fin 20 → ℤ) (F : Finset (Fin 20)) (x : Fin 6 → ZMod Q) :
    0 ≤ atomFamily Q R z n b F x :=
  atomLargeWeight_nonneg _ _ _ x

theorem atomFamily_depends (hT : sievePrimes Q (atomTailSet R z n))
    (b : Fin 20 → ℤ) (F : Finset (Fin 20)) :
    sieveDepends (atomTailSet R z n) (atomFamily Q R z n b F) :=
  atomLargeWeight_depends _ _ _ (atomColumns_depends hT b F)

theorem atomFamily_cost (hT : sievePrimes Q (atomTailSet R z n))
    (b : Fin 20 → ℤ) (F : Finset (Fin 20)) (hR : 1 ≤ R) (hF : F.card ≤ 12) :
    sieveCost (Fin 6) Q (atomFamily Q R z n b F) (R^192) := by
  apply (atomLargeWeight_cost _ R z hR n _ hT (atomColumns_depends hT b F)).mono
  apply pow_le_pow_right₀ hR
  rw [Fintype.card_coe]
  omega

noncomputable def atomBulk (Q : ℕ) [NeZero Q] (R z : ℝ) (n : ℕ)
    (b : Fin 20 → ℤ) (F : Finset (Fin 20)) : ℝ :=
  sieveMean (atomFamily Q R z n b F) * atomNorm (atomTailSet R z n)^F.card

theorem atomBulk_bounds (hT : sievePrimes Q (atomTailSet R z n))
    (b : Fin 20 → ℤ) (F : Finset (Fin 20)) (hR : 1 ≤ R) (hz : 50 ≤ z) :
    0 ≤ atomBulk Q R z n b F ∧
    atomBulk Q R z n b F ≤ Real.exp (20 + blockSieveError F.card) := by
  constructor
  · exact mul_nonneg (sieveMean_nonneg (atomFamily_nonneg b F))
      (pow_nonneg (zero_le_one.trans (atomNorm_one _ fun p h => (hT p h).1)) _)
  let : MeasurableSpace (Fin 6 → ZMod Q) := ⊤
  let : MeasurableSingletonClass (Fin 6 → ZMod Q) := ⟨fun _ => trivial⟩
  have hp (p : ℕ) (h : p ∈ atomTailSet R z n) : 3 < p := by
    have hh : (3:ℝ) < p := (show (3:ℝ) < 50 by norm_num).trans_le hz |>.trans (atomTailSet_gt h)
    exact_mod_cast hh
  have hm : Fintype.card (↥F) ≤ 20 := by
    simpa using card_le_univ F
  unfold atomBulk
  rw [← Fintype.card_coe]
  refine atomLargeWeight_bound _ R z hR hz n _ hm hT (atomColumns_depends hT b F) ?_ ?_
  · intro p h j
    let : Fact p.Prime := ⟨(hT p h).1⟩
    exact atomLocalHit_mass (hT p h).2 (hp p h) b j.val
  · intro p h i j hne
    let : Fact p.Prime := ⟨(hT p h).1⟩
    exact (atomLocalHit_pair (hT p h).2 (hp p h) b i.val j.val
      (fun he => hne (Subtype.ext he))).le

end BilateralAnchor

open Finset MeasureTheory
open scoped Classical
namespace BilateralAnchor

noncomputable def atomSmallNorm (z : ℝ) (J : ℕ → Finset (Fin 20)) : ℝ :=
  ∏ p ∈ atomPrimes z, ((p:ℝ)/(p-1))^(J p).card

noncomputable def atomLocalSum (Q : ℕ) [NeZero Q] (R z : ℝ) (n : ℕ)
    (b : Fin 20 → ℤ) (F : Finset (Fin 20)) (J : ℕ → Finset (Fin 20))
    (K : Finset (Fin 6 → ℤ)) : ℝ :=
  atomNorm (atomTailSet R z n)^F.card * atomSmallNorm z J *
    sieveSum K (fun x => atomFamily Q R z n b F x *
      (if ((atomPrimes z).filter fun p => x ∈ atomUnion Q b p (J p)) = ∅ then 1 else 0))

theorem atomPrimes_mono {R z : ℝ} (h : z ≤ R) : atomPrimes z ⊆ atomPrimes R :=
  fun _ hp => mem_atomPrimes.mpr ⟨(mem_atomPrimes.mp hp).1,(mem_atomPrimes.mp hp).2.trans h⟩

theorem atomNorm_ge_one (R : ℝ) (hR : 6 ≤ R) : 1 ≤ 60 * Real.log R :=
  (atomNorm_one (atomPrimes R) fun _ hp => (mem_atomPrimes.mp hp).1).trans
    (atomNorm_bounds R hR).2

theorem atomSmallNorm_bounds (R z : ℝ) (hR : 6 ≤ R) (hz : z ≤ R) (J : ℕ → Finset (Fin 20)) :
    0 ≤ atomSmallNorm z J ∧ atomSmallNorm z J ≤ (60 * Real.log R)^20 := by
  constructor
  · apply prod_nonneg
    intro p hp
    have ht : 1 < (p:ℝ) := by exact_mod_cast (mem_atomPrimes.mp hp).1.one_lt
    exact pow_nonneg (div_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr ht.le)) _
  · apply atomNorm_pow R hR _ (atomPrimes_mono hz)
    intro p _
    simpa using card_le_univ (J p)

theorem atomTailNorm_bounds (R z : ℝ) (hR : 6 ≤ R) (n m : ℕ) (hm : m ≤ 12) :
    0 ≤ atomNorm (atomTailSet R z n)^m ∧
      atomNorm (atomTailSet R z n)^m ≤ (60 * Real.log R)^12 := by
  have hl := atomNorm_one (atomTailSet R z n)
    (fun _ hp => (mem_atomPrimes.mp (atomTailSet_sub hp)).1)
  exact ⟨pow_nonneg (zero_le_one.trans hl) _,
    (pow_le_pow_right₀ hl hm).trans (pow_le_pow_left₀ (zero_le_one.trans hl)
      (atomNorm_subset R hR _ atomTailSet_sub) 12)⟩

theorem atom_error_normalize
    (a b v w M t e c h L E : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t)
    (he : 0 ≤ e) (hc : 0 ≤ c) (hh : 0 ≤ h) (_hL : 0 ≤ L) (hE : 0 ≤ E)
    (ha' : a ≤ L^12) (hb' : b ≤ L^20) (ht' : t ≤ L^40)
    (hv' : v*a ≤ E)
    (hw : |w - c * (v * M)| ≤ e + 2 * c * (h * (v * t))) :
    |a * b * w - c * (v*a * (M*b))| ≤
      L^32 * e + 2 * c * (h * (E * L^60)) := by
  have hl : a * b ≤ L^32 := by
    rw [show 32 = 12+20 by rfl, pow_add]
    exact mul_le_mul ha' hb' hb (by positivity)
  have hl' : t * b ≤ L^60 := by
    rw [show 60 = 40+20 by rfl, pow_add]
    exact mul_le_mul ht' hb' hb (by positivity)
  rw [show a * b * w - c * (v*a * (M*b)) = a*b*(w - c*(v*M)) by ring,
    abs_mul,abs_of_nonneg (mul_nonneg ha hb)]
  refine (mul_le_mul_of_nonneg_left hw (mul_nonneg ha hb)).trans ?_
  rw [show a*b*(e+2*c*(h*(v*t))) = a*b*e + 2*c*(h*(v*a*(t*b))) by ring]
  exact add_le_add (mul_le_mul_of_nonneg_right hl he)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul hv' hl' (mul_nonneg ht hb) hE) hh) (by positivity))

end BilateralAnchor

open Finset MeasureTheory
open scoped Classical
namespace BilateralAnchor

noncomputable def atomRemainder (R z : ℝ) (k : ℕ) (D c E : ℝ) : ℝ :=
  (60 * Real.log R)^32 * (2 * R^192 * (z^k)^2 * D) +
    2 * c * ((2:ℝ)⁻¹^k * (E * (60 * Real.log R)^60))

theorem sievePrimes.mono {S T : Finset ℕ} {Q : ℕ} (hs : sievePrimes Q S)
    (ht : T ⊆ S) : sievePrimes Q T := fun p h => hs p (ht h)

theorem atomEstimate {Q : ℕ} [NeZero Q] [MeasurableSpace (Fin 6 → ZMod Q)]
    [MeasurableSingletonClass (Fin 6 → ZMod Q)]
    (R z : ℝ) (n k : ℕ) (hk : Even k) (hz : 50 ≤ z) (hR : z ≤ R)
    (hQ : sievePrimes Q (atomPrimes R)) (b : Fin 20 → ℤ)
    (F : Finset (Fin 20)) (hF : F.card ≤ 12)
    (J : ℕ → Finset (Fin 20)) (hj : ∀ p, p ≤ 3 → ∀ i ∈ J p, 12 ≤ i.val)
    (K : Finset (Fin 6 → ℤ)) (D : ℝ) (hD : 0 ≤ D)
    (hd : ∀ {w : (Fin 6 → ZMod Q) → ℝ} {c : ℝ}, sieveCost (Fin 6) Q w c →
      |sieveSum K w - K.card * sieveMean w| ≤ c * D) :
    |atomLocalSum Q R z n b F J K - K.card *
      (atomBulk Q R z n b F * ∏ p ∈ atomPrimes z, atomDensity Q b p (J p))| ≤
    atomRemainder R z k D K.card (Real.exp (20 + blockSieveError F.card)) := by
  have hs := hQ.mono (atomPrimes_mono hR)
  have ht : sievePrimes Q (atomTailSet R z n) := hQ.mono atomTailSet_sub
  have hR₀ : 1 ≤ R := by linarith
  have hR₁ : 6 ≤ R := by linarith
  let A := fun p => atomUnion Q b p (J p)
  let a := fun p => (blockProb (Fin 6 → ZMod Q)).real (A p)
  have ha (p : ℕ) (hp : p ∈ atomPrimes z) : sieveDepends {p} (fun x => x ∈ A p) := by
    let : Fact p.Prime := ⟨(hs p hp).1⟩
    exact atomUnion_depends (hs p hp).2 b (J p)
  have ht' := atomNorm_twenty R hR₁ _ (atomPrimes_mono hR) a (by
    intro p hp
    let : Fact p.Prime := ⟨(hs p hp).1⟩
    exact ⟨measureReal_nonneg,atomUnion_mass (hs p hp).2 b (J p) (hj p)⟩)
  have hx := sieve_local_model _ _ hs ht (atomTailSet_disjoint _ _ _) k hk z
    (by linarith) (fun p hp => (mem_atomPrimes.mp hp).2) A ha (atomFamily Q R z n b F)
    (atomFamily_nonneg _ _) (atomFamily_depends ht b F) K _ D (atomFamily_cost ht b F hR₀ hF) hd
  have h₁ := atomTailNorm_bounds R z hR₁ n F.card hF
  have h₂ := atomSmallNorm_bounds R z hR₁ hR J
  have h₃ := atomBulk_bounds ht b F hR₀ hz
  have ht₀ : 0 ≤ ∏ p ∈ atomPrimes z, (1 + 2 * a p) :=
    prod_nonneg fun _ _ => add_nonneg zero_le_one (mul_nonneg (by positivity) measureReal_nonneg)
  have he : (∏ p ∈ atomPrimes z, atomDensity Q b p (J p)) =
      (∏ p ∈ atomPrimes z, (1 - a p)) * atomSmallNorm z J := by
    simp only [atomDensity,prod_mul_distrib,atomSmallNorm,a,A]
  rw [he]
  exact atom_error_normalize _ _ _ _ _ _ _ _ _ _ _ h₁.1 h₂.1 ht₀
    (by positivity) (by positivity) (by positivity) (zero_le_one.trans (atomNorm_ge_one _ hR₁))
    (Real.exp_pos _).le h₁.2 h₂.2 ht' h₃.2 hx

end BilateralAnchor

open Finset
open scoped Classical
namespace BilateralAnchor

variable {Q : ℕ} [NeZero Q]

theorem atomLocalHit_int {p : ℕ} (hp : p.Prime) (hd : p ∣ Q) (b : Fin 20 → ℤ)
    (x : Fin 6 → ℤ) (j : Fin 20) :
    (fun i => (x i : ZMod Q)) ∈ atomLocalHit Q b p j ↔
      (p:ℤ) ∣ b j + ∑ i, boxCoeffs j i * x i := by
  let : Fact p.Prime := ⟨hp⟩
  rw [atomLocalHit_project hd,← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [Set.mem_preimage,cubeHit,Set.mem_ofPred_eq,map_intCast,
    Int.cast_add,Int.cast_sum,Int.cast_mul]

theorem atomUnion_int {S : Finset ℕ} (hs : sievePrimes Q S) (b : Fin 20 → ℤ)
    (J : ℕ → Finset (Fin 20)) (x : Fin 6 → ℤ) :
    (S.filter fun p => (fun i => (x i : ZMod Q)) ∈ atomUnion Q b p (J p)) =
      (S.filter fun p => ∃ j ∈ J p, (p:ℤ) ∣ b j + ∑ i, boxCoeffs j i * x i) := by
  refine filter_congr fun p hp => ?_
  simp only [atomUnion, Set.mem_iUnion, atomLocalHit_int (hs p hp).1 (hs p hp).2,
    Subtype.exists,exists_prop]

theorem atomFamily_int (R z : ℝ) (n : ℕ) (hQ : sievePrimes Q (atomPrimes R))
    (b : Fin 20 → ℤ) (F : Finset (Fin 20)) (x : Fin 6 → ℤ) :
    atomFamily Q R z n b F (fun i => (x i : ZMod Q)) =
      ∏ j ∈ F, ∏ r ∈ range n, E (2*(r+1)) ((atomBlock (atomPrimes R) R z r).filter
        fun p => (p:ℤ) ∣ b j + ∑ i, boxCoeffs j i * x i) := by
  unfold atomFamily atomLargeWeight atomBunch
  rw [prod_comm]
  conv_rhs => rw [← prod_attach]
  apply prod_congr rfl
  intro j _
  apply prod_congr rfl
  intro r _
  apply congrArg (E (2*(r+1)))
  refine filter_congr fun p hp => ?_
  have hv := hQ p (mem_filter.mp hp).1
  exact atomLocalHit_int hv.1 hv.2 b x j.val

end BilateralAnchor

open Finset MeasureTheory

namespace BilateralAnchor

def atomIndex (j : Fin 8) : Fin 20 := ⟨12 + j.val, by omega⟩

theorem atomIndex_injective : Function.Injective atomIndex := by
  intro i j h
  have he := congrArg Fin.val h
  simp only [atomIndex] at he
  omega

/-- For the primes two and three only the step conditions are imposed. -/
noncomputable def atomRows (F : Finset (Fin 20)) (d : Fin 8 → ℝ) (p : ℕ) :
    Finset (Fin 20) :=
  (if 3 < p then F else ∅) ∪ (univ.filter fun j : Fin 8 => (p : ℝ) ≤ d j).image atomIndex

noncomputable def atomChoice (z : ℝ) (P : ℕ) (V : Finset (Fin 8)) (j : Fin 8) : ℝ :=
  if j ∈ V then z else (P : ℝ)

theorem atomRows_small (F : Finset (Fin 20)) (d : Fin 8 → ℝ) (p : ℕ) (hp : p ≤ 3) :
    ∀ i ∈ atomRows F d p, 12 ≤ i.val := by
  intro i hi
  rw [atomRows, ite_eq_right (not_lt.mpr hp), empty_union, mem_image] at hi
  obtain ⟨j, _, rfl⟩ := hi
  exact Nat.le_add_right _ _

theorem atomRows_card (F : Finset (Fin 20)) (d : Fin 8 → ℝ) (p : ℕ)
    (hF : ∀ i ∈ F, i.val < 12) :
    (atomRows F d p).card = (if 3 < p then F.card else 0) +
      (univ.filter fun j : Fin 8 => (p : ℝ) ≤ d j).card := by
  unfold atomRows
  have hd : Disjoint (if 3 < p then F else ∅)
      ((univ.filter fun j : Fin 8 => (p : ℝ) ≤ d j).image atomIndex) := by
    refine disjoint_left.mpr fun i hi hj => ?_
    obtain ⟨j, _, rfl⟩ := mem_image.mp hj
    split at hi
    · exact (not_lt.mpr (Nat.le_add_right 12 j.val)) (hF _ hi)
    · exact notMem_empty _ hi
  rw [card_union_of_disjoint hd, card_image_of_injective _ atomIndex_injective]
  split <;> simp

theorem atomRows_choice_le (F : Finset (Fin 20)) (z : ℝ) (P : ℕ) (V : Finset (Fin 8))
    (p : ℕ) (hp : p ≤ P) (hPz : (P : ℝ) ≤ z) :
    atomRows F (atomChoice z P V) p = atomRows F (fun _ => z) p := by
  have hp' : (p : ℝ) ≤ P := by exact_mod_cast hp
  have h : ∀ j, (p : ℝ) ≤ atomChoice z P V j := by
    intro j
    unfold atomChoice
    split
    · exact hp'.trans hPz
    · exact hp'
  simp [atomRows, h, hp'.trans hPz]

theorem atomRows_choice_gt (z : ℝ) (P : ℕ) (V : Finset (Fin 8))
    (p : ℕ) (hP : 50 < P) (hp : P < p) (hz : (p : ℝ) ≤ z) :
    atomRows (cubeRows ∅) (atomChoice z P V) p = cubeRows V := by
  have hflt : (univ.filter fun j : Fin 8 => (p : ℝ) ≤ atomChoice z P V j) = V := by
    ext i
    have hp' : (P : ℝ) < p := by exact_mod_cast hp
    rw [mem_filter, and_iff_right (mem_univ i)]
    by_cases hi : i ∈ V <;> simp [atomChoice, hi, hz, not_le.mpr hp']
  rw [atomRows, ite_eq_left (by omega : 3 < p), hflt]
  ext i
  simp only [cubeRows, mem_union, mem_filter, mem_univ, true_and, notMem_empty, false_and,
    exists_false, or_false, mem_image]
  refine or_congr Iff.rfl (exists_congr fun j => and_congr_right fun _ => ?_)
  rw [Fin.ext_iff]
  simp only [atomIndex]
  omega

/-- All primes at most P give a common factor. At larger primes the rows
are exactly those of the alternating cube density. -/
theorem atomDensity_vary {Q : ℕ} [NeZero Q]
    [MeasurableSpace (Fin 6 → ZMod Q)] [MeasurableSingletonClass (Fin 6 → ZMod Q)]
    {S : Finset ℕ} (hs : sievePrimes Q S) (b : Fin 20 → ℤ) (z : ℝ) (P : ℕ)
    (hz : ∀ p ∈ S, (p : ℝ) ≤ z) (hP : 50 < P) (hPz : (P : ℝ) ≤ z) :
    |∑ V ∈ (univ : Finset (Fin 8)).powerset, (-1 : ℝ)^V.card *
        ∏ p ∈ S, atomDensity Q b p (atomRows (cubeRows ∅) (atomChoice z P V) p)| ≤
      ((2 : ℝ)^(50*20) * Real.exp 20) * ((256 * 1000 * Real.exp 20) / P) := by
  let T := S.filter fun p => p ≤ P
  let U := S.filter fun p => ¬p ≤ P
  let J := atomRows (cubeRows ∅) (fun _ => z)
  let D := ∏ p ∈ T, atomDensity Q b p (J p)
  have ht : sievePrimes Q T := fun p hp => hs p (mem_filter.mp hp).1
  have hu : ∀ p ∈ U, P < p := fun p hp => lt_of_not_ge (mem_filter.mp hp).2
  have hD := atomDensity_prod ht b J
  have hsplit (V : Finset (Fin 8)) :
      (-1 : ℝ)^V.card * (∏ p ∈ S,
        atomDensity Q b p (atomRows (cubeRows ∅) (atomChoice z P V) p)) =
      D * ((-1 : ℝ)^V.card * ∏ p ∈ U, cubeDensity b V p) := by
    rw [← prod_filter_mul_prod_filter_not S (fun p => p ≤ P), mul_left_comm D]
    congr 1
    apply congrArg₂ (· * ·)
    · refine prod_congr rfl fun p hp => ?_
      rw [atomRows_choice_le _ _ _ _ _ (mem_filter.mp hp).2 hPz]
    · refine prod_congr rfl fun p hp => ?_
      obtain ⟨hprime,hd⟩ := hs p (mem_filter.mp hp).1
      let : Fact p.Prime := ⟨hprime⟩
      rw [atomRows_choice_gt z P V p hP (hu p hp) (hz p (mem_filter.mp hp).1),
        atomDensity_cube hd]
  simp_rw [hsplit, ← mul_sum, abs_mul, abs_of_nonneg (show 0 ≤ D from hD.1)]
  exact mul_le_mul hD.2 (cubeDensity_cancel b P hP U hu) (abs_nonneg _) (by positivity)

end BilateralAnchor

open Finset

namespace BilateralAnchor

/-- Sieve weight for a prime position. The factors at two and three are omitted. -/
noncomputable def atomWeight (R z : ℝ) (n : ℕ) (v : ℤ) : ℝ :=
  atomNorm ((atomPrimes R).filter fun p => 3 < p) *
    (if ((atomPrimes z).filter fun p : ℕ => 3 < p ∧ (p : ℤ) ∣ v) = ∅ then (1 : ℝ) else 0) *
    ∏ i ∈ range n, E (2*(i+1)) ((atomBlock (atomPrimes R) R z i).filter
      fun p : ℕ => (p : ℤ) ∣ v)

theorem atomWeight_nonneg (R z : ℝ) (n : ℕ) (v : ℤ) : 0 ≤ atomWeight R z n v := by
  unfold atomWeight
  refine mul_nonneg (mul_nonneg ?_ ?_) (prod_nonneg ?_)
  · exact zero_le_one.trans (atomNorm_one _ fun _ hp =>
      (mem_atomPrimes.mp (mem_filter.mp hp).1).1)
  · split <;> norm_num
  · intro i _
    refine le_trans ?_ (E_lower _ (even_two_mul (i+1)) _)
    split <;> norm_num

@[simp] theorem atomWeight_neg (R z : ℝ) (n : ℕ) (v : ℤ) :
    atomWeight R z n (-v) = atomWeight R z n v := by
  simp only [atomWeight, dvd_neg]

theorem atomWeight_prime (R z : ℝ) (n : ℕ) (v : ℤ) (hz : z ≤ R)
    (hp : v.natAbs.Prime) (hv : R < (v.natAbs : ℝ)) :
    atomWeight R z n v = atomNorm ((atomPrimes R).filter fun p => 3 < p) := by
  have hav (p : ℕ) (hprime : p.Prime) (hle : (p : ℝ) ≤ R) : ¬ (p : ℤ) ∣ v := by
    intro hd
    have he : p = v.natAbs := (Nat.prime_dvd_prime_iff_eq hprime hp).mp (Int.natCast_dvd.mp hd)
    exact hv.not_ge (he ▸ hle)
  have hsmall : ((atomPrimes z).filter fun p : ℕ => 3 < p ∧ (p : ℤ) ∣ v) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun p h => ?_
    obtain ⟨hmem,_,hd⟩ := mem_filter.mp h
    obtain ⟨hprime,hle⟩ := mem_atomPrimes.mp hmem
    exact hav p hprime (hle.trans hz) hd
  have hblock (i : ℕ) : ((atomBlock (atomPrimes R) R z i).filter
      fun p : ℕ => (p : ℤ) ∣ v) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun p h => ?_
    obtain ⟨hmem,hd⟩ := mem_filter.mp h
    obtain ⟨hprime,hle⟩ := mem_atomPrimes.mp (mem_filter.mp hmem).1
    exact hav p hprime hle hd
  simp [atomWeight, hsmall, hblock, E_empty]

theorem atomWeight_log (R z : ℝ) (n : ℕ) (v : ℤ) (hR : 6 ≤ R) (hz : z ≤ R)
    (hp : v.natAbs.Prime) (hv : R < (v.natAbs : ℝ)) :
    Real.log R ≤ 3 * atomWeight R z n v := by
  rw [atomWeight_prime R z n v hz hp hv]
  exact atom_normal R hR

theorem atomWeight_dominates (R z : ℝ) (n : ℕ) (v : ℤ) (A : ℝ)
    (hR : 6 ≤ R) (hz : z ≤ R) (hA : 0 ≤ A) (hv : R < (v : ℝ))
    (hlog : Real.log (v : ℝ) ≤ A * Real.log R) :
    w v.toNat ≤ 3 * A * atomWeight R z n v := by
  have hv0 : 0 ≤ v := by exact_mod_cast (show (0 : ℝ) ≤ v by linarith)
  have he : (v.toNat : ℝ) = (v : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hv0
  have he' : v.natAbs = v.toNat := by omega
  unfold w
  split
  · next h =>
      have ht := atomWeight_log R z n v hR hz (he'.symm ▸ h) (by rwa [he', he])
      rw [he]
      linarith only [hlog, mul_le_mul_of_nonneg_left ht hA]
  · exact mul_nonneg (by positivity) (atomWeight_nonneg R z n v)

theorem atomWeight_dominates_height (H : ℕ) (z : ℝ) (n : ℕ) (v : ℤ) (A : ℝ)
    (hR : 6 ≤ (H : ℝ)^(1/10000 : ℝ)) (hz : z ≤ (H : ℝ)^(1/10000 : ℝ))
    (hA : 0 ≤ A) (hv : (H : ℝ)^(1/10000 : ℝ) < (v : ℝ))
    (hlog : Real.log (v : ℝ) ≤ A * Real.log H) :
    w v.toNat ≤ 30000 * A * atomWeight ((H : ℝ)^(1/10000 : ℝ)) z n v := by
  rw [show (30000 : ℝ)*A = 3 * (10000*A) by ring]
  refine atomWeight_dominates _ z n v _ hR hz (by positivity) hv ?_
  have hh : 0 < H := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, Nat.cast_zero, Real.zero_rpow (by norm_num : (1/10000:ℝ) ≠ 0)] at hR
    norm_num at hR
  rw [Real.log_rpow (by positivity : (0 : ℝ) < H)]
  linarith

/-- The step position retains all small prime factors, including two and three. -/
noncomputable def atomStepWeight (z : ℝ) (v : ℤ) : ℝ :=
  atomNorm (atomPrimes z) *
    (if ((atomPrimes z).filter fun p : ℕ => (p : ℤ) ∣ v) = ∅ then (1 : ℝ) else 0)

theorem atomPrimes_eq_primesTo (z : ℝ) : atomPrimes z = primesTo ⌊z⌋₊ := by
  ext p
  simp only [atomPrimes, Nat.mem_primesBelow, Nat.lt_succ_iff, primesTo, mem_filter, mem_Icc]
  exact ⟨fun h => ⟨⟨h.2.two_le, h.1⟩,h.2⟩, fun h => ⟨h.1.2,h.2⟩⟩

theorem atomStepWeight_eq_rough (z : ℝ) (v : ℤ) :
    atomStepWeight z v = roughWeight ⌊z⌋₊ v.natAbs := by
  have he : ((primesTo ⌊z⌋₊).filter fun p : ℕ => (p : ℤ) ∣ v) = ∅ ↔
      ∀ p ∈ primesTo ⌊z⌋₊, (v.natAbs : ZMod p) ≠ 0 := by
    simp only [eq_empty_iff_forall_notMem, mem_filter, not_and, Int.natCast_dvd, Ne,
      ZMod.natCast_eq_zero_iff]
  rw [atomStepWeight, atomPrimes_eq_primesTo, roughWeight, mul_ite, mul_one, mul_zero]
  exact if_congr he rfl rfl

@[simp] theorem atomStepWeight_neg (z : ℝ) (v : ℤ) :
    atomStepWeight z (-v) = atomStepWeight z v := by
  simp only [atomStepWeight, dvd_neg]

theorem atomStepWeight_nonneg (z : ℝ) (v : ℤ) : 0 ≤ atomStepWeight z v := by
  unfold atomStepWeight
  refine mul_nonneg (zero_le_one.trans (atomNorm_one _ fun _ hp =>
    (mem_atomPrimes.mp hp).1)) ?_
  split <;> norm_num

end BilateralAnchor

open Finset

namespace BilateralAnchor

theorem atomTailSet_split (R z : ℝ) (n : ℕ) (hz : 50 ≤ z) (hR : z ≤ R)
    (hn : R ^ ((1/2 : ℝ)^n) ≤ z) :
    ((atomPrimes R).filter fun p => 3 < p) =
      atomTailSet R z n ∪ ((atomPrimes z).filter fun p => 3 < p) := by
  have h1 : 1 ≤ R := by linarith
  rw [atomTailSet, atomBlock_union _ R z h1 n hn]
  ext p
  simp only [mem_union, mem_filter, mem_atomPrimes]
  constructor
  · rintro ⟨⟨hp,hpR⟩,hp3⟩
    rcases lt_or_ge z (p : ℝ) with h | h
    · exact Or.inl ⟨⟨hp,hpR⟩,h,hpR⟩
    · exact Or.inr ⟨⟨hp,h⟩,hp3⟩
  · rintro (⟨h,hp,_⟩|⟨⟨hp,hpz⟩,hp3⟩)
    · exact ⟨h, by exact_mod_cast (show (3 : ℝ) < p by linarith)⟩
    · exact ⟨⟨hp,hpz.trans hR⟩,hp3⟩

private theorem atomNorm_prime_part (R z : ℝ) (n k : ℕ)
    (hz : 50 ≤ z) (hR : z ≤ R) (hn : R ^ ((1/2 : ℝ)^n) ≤ z) :
    atomNorm ((atomPrimes R).filter fun p => 3 < p)^k =
      atomNorm (atomTailSet R z n)^k *
        ∏ p ∈ atomPrimes z, ((p : ℝ)/(p-1 : ℝ))^(if 3 < p then k else 0) := by
  have hdis : Disjoint (atomTailSet R z n) ((atomPrimes z).filter fun p => 3 < p) :=
    (atomTailSet_disjoint R z n).symm.mono_right (filter_subset _ _)
  rw [atomTailSet_split R z n hz hR hn]
  unfold atomNorm
  rw [prod_union hdis, mul_pow, ← prod_pow, ← prod_pow, prod_filter]
  congr 1
  refine prod_congr rfl fun p _ => ?_
  split <;> simp

private theorem atomNorm_step_part (z : ℝ) (d : Fin 8 → ℝ) (hd : ∀ j, d j ≤ z) :
    (∏ j, atomNorm (atomPrimes (d j))) =
      ∏ p ∈ atomPrimes z, ((p : ℝ)/(p-1 : ℝ))^
        (univ.filter fun j => (p : ℝ) ≤ d j).card := by
  have hs (j : Fin 8) : atomPrimes (d j) =
      (atomPrimes z).filter fun p : ℕ => (p : ℝ) ≤ d j := by
    ext p
    simp only [mem_filter, mem_atomPrimes]
    exact ⟨fun h => ⟨⟨h.1,h.2.trans (hd j)⟩, h.2⟩, fun h => ⟨h.1.1,h.2⟩⟩
  simp only [atomNorm, hs, prod_filter]
  rw [prod_comm]
  refine prod_congr rfl fun p _ => ?_
  rw [← prod_filter, prod_const]

/-- Separate the normalization of the tail blocks from the local factors
at small primes. At two and three only the step rows contribute. -/
theorem atomWeight_norm (R z : ℝ) (n : ℕ) (hz : 50 ≤ z) (hR : z ≤ R)
    (hn : R ^ ((1/2 : ℝ)^n) ≤ z) (F : Finset (Fin 20)) (hF : ∀ i ∈ F, i.val < 12)
    (d : Fin 8 → ℝ) (hd : ∀ j, d j ≤ z) :
    atomNorm ((atomPrimes R).filter fun p => 3 < p)^F.card *
      (∏ j, atomNorm (atomPrimes (d j))) =
    atomNorm (atomTailSet R z n)^F.card *
      ∏ p ∈ atomPrimes z, ((p : ℝ)/(p-1 : ℝ))^(atomRows F d p).card := by
  rw [atomNorm_prime_part R z n F.card hz hR hn, atomNorm_step_part z d hd,
    mul_assoc, ← prod_mul_distrib]
  congr 1
  exact prod_congr rfl fun p _ => by rw [atomRows_card F d p hF, pow_add]

end BilateralAnchor

open Finset

namespace BilateralAnchor

noncomputable def atomIntSum (R z : ℝ) (n : ℕ) (b : Fin 20 → ℤ) (F : Finset (Fin 20))
    (d : Fin 8 → ℝ) (K : Finset (Fin 6 → ℤ)) : ℝ :=
  ∑ x ∈ K, (∏ j ∈ F, atomWeight R z n (b j + ∑ i, boxCoeffs j i * x i)) *
    ∏ j : Fin 8, atomStepWeight (d j) (atomStep j x)

end BilateralAnchor

open Finset Filter
open scoped Topology

namespace BilateralAnchor

set_option maxRecDepth 4096 in
/-- After normalization by the volume, the contribution from each boundary
and the contribution from the truncated layers tend to zero. -/
theorem atom_remainder_small (C E ε : ℝ) (hC : 0 ≤ C) (hE : 0 ≤ E) (he : 0 < ε) :
    ∀ᶠ H : ℕ in atTop, ∀ D c : ℝ, 0 ≤ D → D ≤ C * (H : ℝ)^5 →
      0 ≤ c → c ≤ C * (H : ℝ)^6 →
      atomRemainder (atomRadius H) (atomCut H) (atomOrder H) D c E ≤ ε * (H : ℝ)^6 := by
  let A : ℝ := 60 * (1/10000)
  let b (H : ℕ) := (Real.log H)^32 * (atomRadius H)^192 *
    (atomCut H : ℝ)^(2*atomOrder H) / H
  let t (H : ℕ) := (Real.log H)^60 * ((2 : ℝ)⁻¹)^(atomOrder H)
  have hlim : Tendsto (fun H => (2*C*A^32)*b H + (2*C*E*A^60)*t H) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      ((atom_boundary_small 32).const_mul (2*C*A^32)).add
        ((atom_tail_small 60).const_mul (2*C*E*A^60))
  filter_upwards [hlim.eventually (gt_mem_nhds he), eventually_ge_atTop 1] with H h hH
  intro D c _ hd _ hc'
  have hp : (0 : ℝ) < H := by exact_mod_cast hH
  have hr : 0 < atomRadius H := Real.rpow_pos_of_pos hp _
  have hlog : 60 * Real.log (atomRadius H) = A * Real.log H := by
    rw [atomRadius, Real.log_rpow hp, ← mul_assoc]
  calc
    _ ≤ atomRemainder (atomRadius H) (atomCut H) (atomOrder H)
        (C * (H : ℝ)^5) (C * (H : ℝ)^6) E := by
      unfold atomRemainder
      have hL : 0 ≤ 60 * Real.log (atomRadius H) := by
        rw [hlog]
        exact mul_nonneg (by unfold A; norm_num) (Real.log_natCast_nonneg H)
      refine add_le_add ?_ ?_
      · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd (by positivity))
          (pow_nonneg hL _)
      · exact mul_le_mul (mul_le_mul_of_nonneg_left hc' (by norm_num)) le_rfl
          (by positivity) (by positivity)
    _ = ((2*C*A^32)*b H + (2*C*E*A^60)*t H) * (H : ℝ)^6 := by
      unfold atomRemainder b t
      rw [hlog, ← pow_mul, Nat.mul_comm (atomOrder H) 2]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right h.le (by positivity)

/-- The same threshold works simultaneously for every number of prime
positions that occurs in the cube. -/
theorem atom_remainder_cube (C ε : ℝ) (hC : 0 ≤ C) (he : 0 < ε) :
    ∀ᶠ H : ℕ in atTop, ∀ m : ℕ, m ≤ 12 → ∀ D c : ℝ, 0 ≤ D → D ≤ C * (H : ℝ)^5 →
      0 ≤ c → c ≤ C * (H : ℝ)^6 →
      atomRemainder (atomRadius H) (atomCut H) (atomOrder H) D c
        (Real.exp (20 + blockSieveError m)) ≤ ε * (H : ℝ)^6 := by
  have hall := (eventually_all_finset (range 13)).mpr (fun m _ =>
    atom_remainder_small C (Real.exp (20 + blockSieveError m)) ε hC (Real.exp_pos _).le he)
  filter_upwards [hall] with H hH
  exact fun m hm => hH m (mem_range.mpr (by omega))

end BilateralAnchor
