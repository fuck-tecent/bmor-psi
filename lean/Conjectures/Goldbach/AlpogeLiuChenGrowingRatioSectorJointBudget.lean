import Mathlib
import Conjectures.Goldbach.RosserSchoenfeld1962ExplicitPiBounds
import Conjectures.TwinPrimes.CofactorTwoLinearSieve
import Conjectures.Goldbach.AlpogeLiuChenTwinLocalSelbergDenominatorFloor
import Conjectures.Goldbach.AlpogeLiuChenVariableRatioSourceJointBudget

namespace GrowingRatioSector

open Finset
open Conjectures.TwinPrimes.CofactorTwoLinearSieve_aux
open Conjectures.TwinPrimes.CofactorTwoLinearSieve_aux.OAI.Problem337

noncomputable section

def g2 (p : ℕ) : ℝ :=
  if p = 2 then 1 else 2 / ((p : ℝ) - 2)

def gN (N p : ℕ) : ℝ :=
  if p ∣ N then 1 / ((p : ℝ) - 1) else 2 / ((p : ℝ) - 2)

def oddPrimes (N : ℕ) : Finset ℕ :=
  N.primeFactors.filter (fun p => 2 < p)

def sing (N : ℕ) : ℝ :=
  ∏ p ∈ oddPrimes N, ((p : ℝ) - 1) / ((p : ℝ) - 2)

def levelQ (N : ℕ) : ℕ :=
  ⌊(N : ℝ) ^ (19 / 100 : ℝ)⌋₊

def den (N : ℕ) : ℝ :=
  GoldbachSelberg.denominator N (primorial (levelQ N)) (levelQ N)

def Yval (N : ℕ) (w : ℝ) : ℝ :=
  Real.sqrt ((N : ℝ) / w)

def shellCount (w : ℝ) : ℕ :=
  ⌊Real.log w / (2 * Real.log 2)⌋₊ + 1

def rowsLow (N : ℕ) (w : ℝ) : Finset ℕ :=
  (Icc 2 ⌊Yval N w⌋₊).filter (fun r => r.Prime ∧ levelQ N < r)

def widthLow (N : ℕ) (w : ℝ) : ℕ :=
  ⌊w * Yval N w⌋₊ + 1

def fiberLow (N : ℕ) (w : ℝ) (r : ℕ) : Finset ℕ :=
  (Ioc (r - 1) (r - 1 + widthLow N w)).filter fun q =>
    q.Prime ∧ levelQ N < q ∧ (N - r * q).Prime ∧ levelQ N < N - r * q ∧ r * q ≤ N

def rowsShell (N : ℕ) (w : ℝ) (k : ℕ) : Finset ℕ :=
  (Icc (⌊(2 : ℝ) ^ k * Yval N w⌋₊ + 1)
    (min ⌊(2 : ℝ) ^ (k + 1) * Yval N w⌋₊ ⌊Real.sqrt (N : ℝ)⌋₊)).filter
      (fun r => r.Prime ∧ levelQ N < r)

def widthShell (N : ℕ) (w : ℝ) (k : ℕ) : ℕ :=
  ⌊(N : ℝ) / ((2 : ℝ) ^ k * Yval N w)⌋₊ + 1

def fiberShell (N : ℕ) (w : ℝ) (k r : ℕ) : Finset ℕ :=
  (Ioc (r - 1) (r - 1 + widthShell N w k)).filter fun q =>
    q.Prime ∧ levelQ N < q ∧ (N - r * q).Prime ∧ levelQ N < N - r * q ∧ r * q ≤ N

def sources (N : ℕ) (w : ℝ) : Finset ℕ := by
  classical
  exact (Ico 2 N).filter fun p =>
    p.Prime ∧ ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ r ≤ q ∧ p + r * q = N ∧ (q : ℝ) ≤ w * (r : ℝ)

private lemma prod_add_expand (s : Finset ℕ) (f g : ℕ → ℝ) :
    ∏ p ∈ s, (f p + g p) =
      ∑ T ∈ s.powerset, (∏ p ∈ T, f p) * (∏ p ∈ s \ T, g p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, ih, Finset.powerset_insert, Finset.sum_union]
    · have h1 :
          (f a) * ∑ T ∈ s.powerset, (∏ p ∈ T, f p) * (∏ p ∈ s \ T, g p) =
            ∑ T ∈ s.powerset.image (insert a), (∏ p ∈ T, f p) * (∏ p ∈ insert a s \ T, g p) := by
        have hinj_ins : Set.InjOn (insert a) (s.powerset : Set (Finset ℕ)) := by
          intro T₁ hT₁ T₂ hT₂ heq
          have ha₁ : a ∉ T₁ := fun h => ha (Finset.mem_powerset.mp hT₁ h)
          have ha₂ : a ∉ T₂ := fun h => ha (Finset.mem_powerset.mp hT₂ h)
          have := congrArg (fun u => u.erase a) heq
          simpa only [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using this
        rw [Finset.sum_image hinj_ins, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro T hT
        have haT : a ∉ T := fun h => ha (Finset.mem_powerset.mp hT h)
        have hsdiff : insert a s \ insert a T = s \ T := by
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hxs, hxn⟩
            · exact absurd (Or.inl rfl) hxn
            · exact ⟨hxs, fun h => hxn (Or.inr h)⟩
          · rintro ⟨hxs, hxT⟩
            refine ⟨Or.inr hxs, ?_⟩
            rintro (rfl | hxT')
            · exact ha hxs
            · exact hxT hxT'
        rw [Finset.prod_insert haT, hsdiff]
        ring
      have h2 :
          (g a) * ∑ T ∈ s.powerset, (∏ p ∈ T, f p) * (∏ p ∈ s \ T, g p) =
            ∑ T ∈ s.powerset, (∏ p ∈ T, f p) * (∏ p ∈ insert a s \ T, g p) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro T hT
        have haT : a ∉ T := fun h => ha (Finset.mem_powerset.mp hT h)
        have haS : a ∉ s \ T := fun h => ha (Finset.mem_sdiff.mp h).1
        have hsdiff : insert a s \ T = insert a (s \ T) := Finset.insert_sdiff_of_notMem _ haT
        rw [hsdiff, Finset.prod_insert haS]
        ring
      rw [add_mul, add_comm, h2, h1]
    · rw [Finset.disjoint_left]
      intro T hT₁ hT₂
      obtain ⟨U, _, rfl⟩ := Finset.mem_image.mp hT₂
      exact ha (Finset.mem_powerset.mp hT₁ (Finset.mem_insert_self a U))

private lemma prod_one_add_eq (s : Finset ℕ) (f : ℕ → ℝ) :
    ∏ p ∈ s, (1 + f p) = ∑ T ∈ s.powerset, ∏ p ∈ T, f p := by
  have h := prod_add_expand s f (fun _ => (1 : ℝ))
  simp only [Finset.prod_const_one, mul_one] at h
  simpa only [add_comm] using h

private lemma gN_nonneg {N p : ℕ} (hN : 2 ∣ N) (hp : p.Prime) : 0 ≤ gN N p := by
  unfold gN
  by_cases h : p ∣ N
  · rw [if_pos h]
    have h1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    have : 0 < (p : ℝ) - 1 := by linarith
    positivity
  · rw [if_neg h]
    have hp2 : p ≠ 2 := fun h2 => h (h2 ▸ hN)
    have hgt : 2 < p := by
      have := hp.two_le
      omega
    have hgtR : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hgt
    have : 0 < (p : ℝ) - 2 := by linarith
    positivity

private lemma g2_nonneg {p : ℕ} (hp : p.Prime) : 0 ≤ g2 p := by
  unfold g2
  by_cases hp2 : p = 2
  · rw [if_pos hp2]
    norm_num
  · rw [if_neg hp2]
    have hgt : 2 < p := by
      have := hp.two_le
      omega
    have hgtR : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hgt
    have : 0 < (p : ℝ) - 2 := by linarith
    positivity

private lemma term_eq_prod_gN {N d : ℕ} (hN : 2 ∣ N) (hd : Squarefree d) :
    goldbachSieveDensity N d * (∏ p ∈ d.primeFactors, (1 - goldbachSieveDensity N p)⁻¹) =
      ∏ p ∈ d.primeFactors, gN N p := by
  have hD : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) := by
    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hd]
  rw [goldbachSieveDensity_apply, goldbachSieveRootCount_squarefree N d hd, Nat.cast_prod,
    hD, ← Finset.prod_div_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have hP : p.Prime := (Nat.mem_primeFactors.mp hp).1
  have hpPos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hP.pos
  have hpNe : (p : ℝ) ≠ 0 := hpPos.ne'
  rw [goldbachSieveDensity_prime N p hP]
  by_cases h : p ∣ N
  · have h1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hP.one_lt
    have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
    simp only [gN, if_pos h, Nat.cast_one]
    rw [one_sub_div hpNe, inv_div]
    field_simp [hpNe, hp1]
    try ring
  · have hp2 : p ≠ 2 := fun h2 => h (h2 ▸ hN)
    have h2 : 2 < p := by
      have := hP.two_le
      omega
    have h2R : (2 : ℝ) < (p : ℝ) := by exact_mod_cast h2
    have hp2R : (p : ℝ) - 2 ≠ 0 := by linarith
    simp only [gN, if_neg h, Nat.cast_ofNat]
    rw [one_sub_div hpNe, inv_div]
    field_simp [hpNe, hp2R]
    try ring

private lemma den_eq_sum {N Q : ℕ} (hN : 2 ∣ N) :
    GoldbachSelberg.denominator N (primorial Q) Q =
      ∑ d ∈ (Icc 1 Q).filter Squarefree, ∏ p ∈ d.primeFactors, gN N p := by
  rw [GoldbachSelberg.denominator_primorial, ← Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro d hd
  exact term_eq_prod_gN hN (Finset.mem_filter.mp hd).2

private lemma den_ge_one {N Q : ℕ} (hN : 2 ∣ N) (hQ : 1 ≤ Q) :
    1 ≤ GoldbachSelberg.denominator N (primorial Q) Q := by
  rw [den_eq_sum hN]
  have h1mem : (1 : ℕ) ∈ (Icc 1 Q).filter Squarefree :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hQ⟩, squarefree_one⟩
  have hnn : ∀ d ∈ (Icc 1 Q).filter Squarefree, 0 ≤ ∏ p ∈ d.primeFactors, gN N p := by
    intro d _
    exact Finset.prod_nonneg (fun p hp => gN_nonneg hN (Nat.mem_primeFactors.mp hp).1)
  have hs := Finset.single_le_sum hnn h1mem
  simpa only [Nat.primeFactors_one, Finset.prod_empty] using hs

private lemma sing_eq_sum (N : ℕ) :
    sing N = ∑ T ∈ (oddPrimes N).powerset, ∏ p ∈ T, (1 / ((p : ℝ) - 2)) := by
  unfold sing
  have hcongr :
      (∏ p ∈ oddPrimes N, ((p : ℝ) - 1) / ((p : ℝ) - 2)) =
        ∏ p ∈ oddPrimes N, (1 + 1 / ((p : ℝ) - 2)) := by
    apply Finset.prod_congr rfl
    intro p hp
    have h2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
    have h2ne : (p : ℝ) - 2 ≠ 0 := by linarith
    field_simp [h2ne]
    ring
  rw [hcongr, prod_one_add_eq]

private lemma sing_nonneg (N : ℕ) : 0 ≤ sing N := by
  unfold sing
  apply Finset.prod_nonneg
  intro p hp
  have h2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
  have h1 : 0 ≤ (p : ℝ) - 1 := by linarith
  have h2pos : 0 ≤ (p : ℝ) - 2 := by linarith
  positivity

private lemma sieveMass_le_sing_mul_den {N Q : ℕ} (hN : 2 ∣ N) (hN0 : N ≠ 0) :
    (∑ m ∈ (Icc 1 Q).filter Squarefree, ∏ p ∈ m.primeFactors, g2 p) ≤
      sing N * GoldbachSelberg.denominator N (primorial Q) Q := by
  classical
  let U : Finset ℕ := (Icc 1 Q).filter Squarefree
  let P : Finset ℕ := oddPrimes N
  let J : Finset ((m : ℕ) × (T : Finset ℕ) × Finset ℕ) :=
    U.sigma (fun m => ((m.primeFactors ∩ P).powerset).sigma (fun T => T.powerset))
  let phi : ((m : ℕ) × (T : Finset ℕ) × Finset ℕ) → Finset ℕ × ℕ :=
    fun x => (x.2.1, ∏ p ∈ (x.1.primeFactors \ P) ∪ (((x.1.primeFactors ∩ P) \ x.2.1) ∪ x.2.2), p)
  let wPair : Finset ℕ × ℕ → ℝ :=
    fun y => (∏ p ∈ y.1, (1 / ((p : ℝ) - 2))) * (∏ p ∈ y.2.primeFactors, gN N p)
  have hg2_out : ∀ {p : ℕ}, p.Prime → p ∉ P → g2 p = gN N p := by
    intro p hp hpNot
    unfold g2 gN
    by_cases hp2 : p = 2
    · have hdvd : p ∣ N := hp2 ▸ hN
      rw [if_pos hp2, if_pos hdvd, hp2]
      norm_num
    · have hgt : 2 < p := by
        have := hp.two_le
        omega
      have hndvd : ¬ p ∣ N := by
        intro hdvd
        exact hpNot (Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hdvd, hN0⟩, hgt⟩)
      rw [if_neg hp2, if_neg hndvd]
  have hg2_in : ∀ {p : ℕ}, p ∈ P →
      g2 p = (1 / ((p : ℝ) - 2)) * (1 + gN N p) + gN N p := by
    intro p hp
    have hpf := (Finset.mem_filter.mp hp).1
    have hgtN : 2 < p := (Finset.mem_filter.mp hp).2
    have hdvd : p ∣ N := Nat.dvd_of_mem_primeFactors hpf
    have hp2 : p ≠ 2 := by omega
    have hgtR : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hgtN
    have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
    have hp2R : (p : ℝ) - 2 ≠ 0 := by linarith
    unfold g2 gN
    rw [if_neg hp2, if_pos hdvd]
    field_simp [hp1, hp2R]
    ring
  have hLHS : (∑ m ∈ U, ∏ p ∈ m.primeFactors, g2 p) = ∑ x ∈ J, wPair (phi x) := by
    rw [Finset.sum_sigma]
    apply Finset.sum_congr rfl
    intro m hm
    let A : Finset ℕ := m.primeFactors \ P
    let B : Finset ℕ := m.primeFactors ∩ P
    have hdisjAB : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro p hpA hpB
      exact (Finset.mem_sdiff.mp hpA).2 (Finset.mem_inter.mp hpB).2
    have hunionAB : m.primeFactors = A ∪ B := by
      ext p
      simp only [A, B, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
      tauto
    have hprodA : (∏ p ∈ A, g2 p) = ∏ p ∈ A, gN N p := by
      apply Finset.prod_congr rfl
      intro p hp
      have hpS := Finset.mem_sdiff.mp hp
      exact hg2_out (Nat.mem_primeFactors.mp hpS.1).1 hpS.2
    have hprodB :
        (∏ p ∈ B, g2 p) =
          ∑ T ∈ B.powerset,
            (∏ p ∈ T, (1 / ((p : ℝ) - 2))) *
              (∑ E ∈ T.powerset, ∏ p ∈ E, gN N p) * (∏ p ∈ B \ T, gN N p) := by
      calc (∏ p ∈ B, g2 p)
          = ∏ p ∈ B, ((1 / ((p : ℝ) - 2)) * (1 + gN N p) + gN N p) := by
              apply Finset.prod_congr rfl
              intro p hp
              exact hg2_in (Finset.mem_inter.mp hp).2
        _ = ∑ T ∈ B.powerset,
              (∏ p ∈ T, (1 / ((p : ℝ) - 2)) * (1 + gN N p)) * (∏ p ∈ B \ T, gN N p) :=
              prod_add_expand B _ _
        _ = ∑ T ∈ B.powerset,
              (∏ p ∈ T, (1 / ((p : ℝ) - 2))) *
                (∑ E ∈ T.powerset, ∏ p ∈ E, gN N p) * (∏ p ∈ B \ T, gN N p) := by
              apply Finset.sum_congr rfl
              intro T _
              rw [Finset.prod_mul_distrib, prod_one_add_eq T (gN N)]
    have hABP : (A ∪ B) ∩ P = B := by
      ext p
      simp only [A, B, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
      tauto
    rw [hunionAB, Finset.prod_union hdisjAB, hprodA, hprodB, Finset.mul_sum, Finset.sum_sigma, hABP]
    apply Finset.sum_congr rfl
    intro T hT
    have hTB : T ⊆ B := Finset.mem_powerset.mp hT
    rw [Finset.mul_sum]
    have hrhs :
        (∑ E ∈ T.powerset,
            (∏ p ∈ T, (1 / ((p : ℝ) - 2))) * (∏ p ∈ E, gN N p) *
              ((∏ p ∈ A, gN N p) * (∏ p ∈ B \ T, gN N p))) =
          ∑ E ∈ T.powerset, wPair (phi ⟨m, ⟨T, E⟩⟩) := by
      apply Finset.sum_congr rfl
      intro E hE
      have hET : E ⊆ T := Finset.mem_powerset.mp hE
      have hdisj2 : Disjoint (B \ T) E := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        exact (Finset.mem_sdiff.mp hp1).2 (hET hp2)
      have hdisj1 : Disjoint A ((B \ T) ∪ E) := by
        rw [Finset.disjoint_left]
        intro p hpA hpU
        have hpNotP := (Finset.mem_sdiff.mp hpA).2
        rcases Finset.mem_union.mp hpU with hpBT | hpE
        · exact hpNotP (Finset.mem_inter.mp (Finset.mem_sdiff.mp hpBT).1).2
        · exact hpNotP (Finset.mem_inter.mp (hTB (hET hpE))).2
      have hSprime : ∀ p ∈ A ∪ ((B \ T) ∪ E), p.Prime := by
        intro p hpS
        rcases Finset.mem_union.mp hpS with hpA | hpU
        · exact (Nat.mem_primeFactors.mp (Finset.mem_sdiff.mp hpA).1).1
        · rcases Finset.mem_union.mp hpU with hpBT | hpE
          · exact (Nat.mem_primeFactors.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp hpBT).1).1).1
          · exact (Nat.mem_primeFactors.mp (Finset.mem_inter.mp (hTB (hET hpE))).1).1
      have hpf :
          (∏ p ∈ A ∪ ((B \ T) ∪ E), p).primeFactors = A ∪ ((B \ T) ∪ E) :=
        Nat.primeFactors_prod hSprime
      change _ = (∏ p ∈ T, (1 / ((p : ℝ) - 2))) *
          (∏ p ∈ (∏ p ∈ A ∪ ((B \ T) ∪ E), p).primeFactors, gN N p)
      rw [hpf, Finset.prod_union hdisj1, Finset.prod_union hdisj2]
      ring
    rw [← hrhs, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro E _
    ring
  have hmaps : ∀ x ∈ J, phi x ∈ P.powerset ×ˢ U := by
    intro x hx
    rcases x with ⟨m, ⟨T, E⟩⟩
    obtain ⟨hmU, hxTE⟩ := Finset.mem_sigma.mp hx
    obtain ⟨hTm, hET⟩ := Finset.mem_sigma.mp hxTE
    have hTB : T ⊆ m.primeFactors ∩ P := Finset.mem_powerset.mp hTm
    have hET' : E ⊆ T := Finset.mem_powerset.mp hET
    have hTP : T ⊆ P := hTB.trans Finset.inter_subset_right
    have hmIcc := (Finset.mem_filter.mp hmU).1
    have hmSq : Squarefree m := (Finset.mem_filter.mp hmU).2
    have hmPos : 1 ≤ m := (Finset.mem_Icc.mp hmIcc).1
    have hmQ : m ≤ Q := (Finset.mem_Icc.mp hmIcc).2
    let S : Finset ℕ := (m.primeFactors \ P) ∪ (((m.primeFactors ∩ P) \ T) ∪ E)
    have hSm : S ⊆ m.primeFactors := by
      intro p hpS
      rcases Finset.mem_union.mp hpS with hpA | hpU
      · exact (Finset.mem_sdiff.mp hpA).1
      · rcases Finset.mem_union.mp hpU with hpBT | hpE
        · exact (Finset.mem_inter.mp (Finset.mem_sdiff.mp hpBT).1).1
        · exact (Finset.mem_inter.mp (hTB (hET' hpE))).1
    have hd_dvd : (∏ p ∈ S, p) ∣ m := by
      calc (∏ p ∈ S, p)
          ∣ ∏ p ∈ m.primeFactors, p := Finset.prod_dvd_prod_of_subset _ _ _ hSm
        _ = m := Nat.prod_primeFactors_of_squarefree hmSq
    have hd_pos : 1 ≤ ∏ p ∈ S, p :=
      Finset.one_le_prod (fun p hp => (Nat.mem_primeFactors.mp (hSm hp)).1.one_lt.le)
    have hd_le : ∏ p ∈ S, p ≤ Q := (Nat.le_of_dvd (by omega : 0 < m) hd_dvd).trans hmQ
    have hd_sq : Squarefree (∏ p ∈ S, p) := hmSq.squarefree_of_dvd hd_dvd
    exact Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr hTP,
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd_pos, hd_le⟩, hd_sq⟩⟩
  have hinj : ∀ x₁ ∈ J, ∀ x₂ ∈ J, phi x₁ = phi x₂ → x₁ = x₂ := by
    rintro ⟨m₁, ⟨T₁, E₁⟩⟩ hx₁ ⟨m₂, ⟨T₂, E₂⟩⟩ hx₂ heq
    have hTeq : T₁ = T₂ := congrArg Prod.fst heq
    subst hTeq
    have hdeq : (phi ⟨m₁, ⟨T₁, E₁⟩⟩).2 = (phi ⟨m₂, ⟨T₁, E₂⟩⟩).2 := congrArg Prod.snd heq
    have getProps : ∀ {m : ℕ} {T E : Finset ℕ},
        (⟨m, ⟨T, E⟩⟩ : (m : ℕ) × (T : Finset ℕ) × Finset ℕ) ∈ J →
        Squarefree m ∧
        ((m.primeFactors \ P) ∪ (((m.primeFactors ∩ P) \ T) ∪ E)) ∪ T = m.primeFactors ∧
        ((m.primeFactors \ P) ∪ (((m.primeFactors ∩ P) \ T) ∪ E)) ∩ T = E ∧
        (∏ p ∈ (m.primeFactors \ P) ∪ (((m.primeFactors ∩ P) \ T) ∪ E), p).primeFactors =
          (m.primeFactors \ P) ∪ (((m.primeFactors ∩ P) \ T) ∪ E) := by
      intro m T E hx
      obtain ⟨hmU, hxTE⟩ := Finset.mem_sigma.mp hx
      obtain ⟨hTm, hET⟩ := Finset.mem_sigma.mp hxTE
      have hTB : T ⊆ m.primeFactors ∩ P := Finset.mem_powerset.mp hTm
      have hET' : E ⊆ T := Finset.mem_powerset.mp hET
      have hSq := (Finset.mem_filter.mp hmU).2
      refine ⟨hSq, ?_, ?_, Nat.primeFactors_prod ?_⟩
      · ext p
        simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
        constructor
        · rintro ((⟨hpm, _⟩ | (⟨⟨hpm, _⟩, _⟩ | hpE)) | hpT)
          · exact hpm
          · exact hpm
          · exact (Finset.mem_inter.mp (hTB (hET' hpE))).1
          · exact (Finset.mem_inter.mp (hTB hpT)).1
        · intro hpm
          by_cases hpP : p ∈ P
          · by_cases hpT : p ∈ T
            · exact Or.inr hpT
            · exact Or.inl (Or.inr (Or.inl ⟨⟨hpm, hpP⟩, hpT⟩))
          · exact Or.inl (Or.inl ⟨hpm, hpP⟩)
      · ext p
        simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
        constructor
        · rintro ⟨(⟨_, hpNotP⟩ | (⟨_, hpNotT⟩ | hpE)), hpT⟩
          · exact absurd (Finset.mem_inter.mp (hTB hpT)).2 hpNotP
          · exact absurd hpT hpNotT
          · exact hpE
        · intro hpE
          exact ⟨Or.inr (Or.inr hpE), hET' hpE⟩
      · intro p hpS
        rcases Finset.mem_union.mp hpS with hpA | hpU
        · exact (Nat.mem_primeFactors.mp (Finset.mem_sdiff.mp hpA).1).1
        · rcases Finset.mem_union.mp hpU with hpBT | hpE
          · exact (Nat.mem_primeFactors.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp hpBT).1).1).1
          · exact (Nat.mem_primeFactors.mp (Finset.mem_inter.mp (hTB (hET' hpE))).1).1
    obtain ⟨hm1sq, hu1, hi1, hpf1⟩ := getProps hx₁
    obtain ⟨hm2sq, hu2, hi2, hpf2⟩ := getProps hx₂
    have hdpf : (phi ⟨m₁, ⟨T₁, E₁⟩⟩).2.primeFactors = (phi ⟨m₂, ⟨T₁, E₂⟩⟩).2.primeFactors :=
      congrArg Nat.primeFactors hdeq
    change (∏ p ∈ (m₁.primeFactors \ P) ∪ (((m₁.primeFactors ∩ P) \ T₁) ∪ E₁), p).primeFactors =
      (∏ p ∈ (m₂.primeFactors \ P) ∪ (((m₂.primeFactors ∩ P) \ T₁) ∪ E₂), p).primeFactors at hdpf
    rw [hpf1, hpf2] at hdpf
    have hm_pf : m₁.primeFactors = m₂.primeFactors := by
      rw [← hu1, ← hu2, hdpf]
    have hm_eq : m₁ = m₂ := by
      rw [← Nat.prod_primeFactors_of_squarefree hm1sq,
        ← Nat.prod_primeFactors_of_squarefree hm2sq, hm_pf]
    have hE_eq : E₁ = E₂ := by
      rw [← hi1, ← hi2, hdpf]
    subst hm_eq
    subst hE_eq
    rfl
  have hRHS :
      (∑ y ∈ P.powerset ×ˢ U, wPair y) =
        sing N * GoldbachSelberg.denominator N (primorial Q) Q := by
    rw [Finset.sum_product]
    simp only [wPair, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [← sing_eq_sum N, ← den_eq_sum hN]
  have himg : ∑ x ∈ J, wPair (phi x) = ∑ y ∈ J.image phi, wPair y := by
    rw [Finset.sum_image]
    intro x₁ hx₁ x₂ hx₂ heq
    exact hinj x₁ hx₁ x₂ hx₂ heq
  have hsub : J.image phi ⊆ P.powerset ×ˢ U := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact hmaps x hx
  have hbound : ∑ x ∈ J, wPair (phi x) ≤ ∑ y ∈ P.powerset ×ˢ U, wPair y := by
    rw [himg]
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub ?_
    intro y hy _
    obtain ⟨hy1, _⟩ := Finset.mem_product.mp hy
    have hy1P : y.1 ⊆ P := Finset.mem_powerset.mp hy1
    apply mul_nonneg
    · apply Finset.prod_nonneg
      intro p hp
      have hgt : (2 : ℝ) < (p : ℝ) := by
        exact_mod_cast (Finset.mem_filter.mp (hy1P hp)).2
      have : 0 < (p : ℝ) - 2 := by linarith
      positivity
    · exact Finset.prod_nonneg (fun p hp => gN_nonneg hN (Nat.mem_primeFactors.mp hp).1)
  rw [hLHS, ← hRHS]
  exact hbound

private lemma nat_pos_of_log_ge {N : ℕ} (hL : (10 : ℝ)^6 ≤ Real.log (N : ℝ)) : 0 < N := by
  by_contra h0
  have hN0 : N = 0 := by omega
  rw [hN0, Nat.cast_zero, Real.log_zero] at hL
  norm_num at hL

private lemma exp_le_nat {N : ℕ} (hL : (10 : ℝ)^6 ≤ Real.log (N : ℝ)) :
    Real.exp ((10 : ℝ)^6) ≤ (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast nat_pos_of_log_ge hL
  simpa only [Real.exp_log hNpos] using Real.exp_le_exp.mpr hL

def u (N : ℕ) : ℝ :=
  (N : ℝ) ^ (1 / 100 : ℝ)

private lemma u_pow100 {N : ℕ} : (u N)^100 = (N : ℝ) := by
  rw [u, ← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  norm_num

private lemma u_pow19_eq {N : ℕ} : (u N)^19 = (N : ℝ) ^ (19 / 100 : ℝ) := by
  rw [u, ← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  norm_num

private lemma u_pow50_eq {N : ℕ} : (u N)^50 = Real.sqrt (N : ℝ) := by
  apply (sq_eq_sq₀ (by positivity : 0 ≤ (u N)^50) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (Nat.cast_nonneg _)]
  have h100 : (N : ℝ) = (u N)^100 := u_pow100.symm
  rw [h100]
  ring

private lemma u_ge_six {N : ℕ} (hL : (10 : ℝ)^6 ≤ Real.log (N : ℝ)) : 6 ≤ u N := by
  apply le_of_pow_le_pow_left₀ (n := 100) (by decide) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  change (6 : ℝ)^100 ≤ (u N)^100
  rw [u_pow100]
  have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have he3 : (6 : ℝ) ≤ Real.exp 3 := by
    have hpow : (2 : ℝ)^3 ≤ (Real.exp 1)^3 := pow_le_pow_left₀ (by norm_num) he1 3
    have h3 : (Real.exp 1)^3 = Real.exp 3 := by
      rw [← Real.exp_nat_mul]
      norm_num
    linarith [show (6 : ℝ) ≤ (2 : ℝ)^3 by norm_num]
  have hpow100 : (6 : ℝ)^100 ≤ (Real.exp 3)^100 := pow_le_pow_left₀ (by norm_num) he3 100
  have h300 : (Real.exp 3)^100 = Real.exp 300 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have h300_le : Real.exp 300 ≤ Real.exp ((10 : ℝ)^6) :=
    Real.exp_le_exp.mpr (by norm_num)
  exact hpow100.trans (h300.trans_le (h300_le.trans (exp_le_nat hL)))

private lemma levelQ_ge_two {N : ℕ} (hL : (10 : ℝ)^6 ≤ Real.log (N : ℝ)) :
    2 ≤ levelQ N := by
  have hu : 6 ≤ u N := u_ge_six hL
  have h19 : (2 : ℝ) ≤ (u N)^19 := by
    have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 6) hu 19
    linarith [show (2 : ℝ) ≤ (6 : ℝ)^19 by norm_num]
  rw [u_pow19_eq] at h19
  exact (Nat.le_floor_iff (Real.rpow_nonneg (Nat.cast_nonneg _) _)).2 (by simpa using h19)

private lemma log_levelQ_ge {N : ℕ} (hL : (10 : ℝ)^6 ≤ Real.log (N : ℝ)) :
    (1899 / 10000 : ℝ) * Real.log (N : ℝ) ≤ Real.log (levelQ N : ℝ) := by
  have hQ2 : (2 : ℝ) ≤ (levelQ N : ℝ) := by exact_mod_cast levelQ_ge_two hL
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast nat_pos_of_log_ge hL
  let X19 : ℝ := (N : ℝ) ^ (19 / 100 : ℝ)
  have hX19_pos : 0 < X19 := Real.rpow_pos_of_pos hNpos _
  have hfloor : X19 < (levelQ N : ℝ) + 1 := Nat.lt_floor_add_one X19
  have hdiv : X19 / 2 ≤ (levelQ N : ℝ) := by linarith
  have hlog_div : Real.log (X19 / 2) ≤ Real.log (levelQ N : ℝ) :=
    Real.log_le_log (by positivity) hdiv
  have heq : Real.log (X19 / 2) = (19 / 100 : ℝ) * Real.log (N : ℝ) - Real.log 2 := by
    rw [Real.log_div hX19_pos.ne' (by norm_num), Real.log_rpow hNpos]
  have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hlog2 : Real.log 2 ≤ 1 := by
    simpa only [Real.log_exp] using Real.log_le_log (by norm_num) he1
  linarith

private lemma den_log {N : ℕ} (hL : (10 : ℝ)^6 ≤ Real.log (N : ℝ)) (he : Even N) :
    (Real.log (N : ℝ))^2 ≤ 278 * sing N * den N := by
  have hQ2 : 2 ≤ levelQ N := levelQ_ge_two hL
  have hlogQ := log_levelQ_ge hL
  have hLnonneg : 0 ≤ (1899 / 10000 : ℝ) * Real.log (N : ℝ) := by linarith
  have hsq : ((1899 / 10000 : ℝ) * Real.log (N : ℝ))^2 ≤ (Real.log (levelQ N : ℝ))^2 :=
    pow_le_pow_left₀ hLnonneg hlogQ 2
  have hfloor := Conjectures.Goldbach.AlpogeLiuChenTwinLocalSelbergDenominatorFloor (levelQ N) hQ2
  have h0 := sieveMass_le_sing_mul_den (Q := levelQ N)
    (even_iff_two_dvd.mp he) (nat_pos_of_log_ge hL).ne'
  dsimp only [g2] at h0
  have hfl :
      (Real.log (levelQ N : ℝ))^2 / 10 ≤
        ∑ d ∈ (Finset.Icc 1 (levelQ N)).filter Squarefree,
          ∏ p ∈ d.primeFactors, if p = 2 then (1 : ℝ) else 2 / ((p : ℝ) - 2) := by
    refine hfloor.trans_eq (Finset.sum_congr ?_ (fun _ _ => rfl))
    ext x
    simp only [Finset.mem_filter]
  have hsm :
      (∑ d ∈ (Finset.Icc 1 (levelQ N)).filter Squarefree,
          ∏ p ∈ d.primeFactors, if p = 2 then (1 : ℝ) else 2 / ((p : ℝ) - 2)) ≤
        sing N * den N := by
    dsimp only [den]
    refine le_trans (le_of_eq (Finset.sum_congr ?_ (fun _ _ => rfl))) h0
    ext x
    simp only [Finset.mem_filter]
  have h10 : ((1899 / 10000 : ℝ)^2 / 10) * (Real.log (N : ℝ))^2 ≤ sing N * den N := by
    have hcalc : ((1899 / 10000 : ℝ) * Real.log (N : ℝ))^2 / 10 =
        ((1899 / 10000 : ℝ)^2 / 10) * (Real.log (N : ℝ))^2 := by ring
    linarith [hcalc, hsq, hfl, hsm]
  have hmul := mul_le_mul_of_nonneg_left h10 (by norm_num : (0 : ℝ) ≤ 278)
  have hnum : (1 : ℝ) ≤ 278 * ((1899 / 10000 : ℝ)^2 / 10) := by norm_num
  have hL2 : (Real.log (N : ℝ))^2 ≤ 278 * (((1899 / 10000 : ℝ)^2 / 10) * (Real.log (N : ℝ))^2) := by
    have : 278 * (((1899 / 10000 : ℝ)^2 / 10) * (Real.log (N : ℝ))^2) =
        (278 * ((1899 / 10000 : ℝ)^2 / 10)) * (Real.log (N : ℝ))^2 := by ring
    rw [this]
    exact le_mul_of_one_le_left (sq_nonneg _) hnum
  have hassoc : 278 * (sing N * den N) = 278 * sing N * den N := by ring
  exact hL2.trans (hmul.trans_eq hassoc)

private lemma log_two_ge_half : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have he : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]
      norm_num
    have he1 : Real.exp 1 ≤ 4 := le_trans Real.exp_one_lt_d9.le (by norm_num)
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  calc (1 / 2 : ℝ) = Real.log (Real.exp (1 / 2)) := (Real.log_exp _).symm
    _ ≤ Real.log 2 := Real.log_le_log (Real.exp_pos _) he

private lemma shellCount_le {w : ℝ} (hw1 : 1 ≤ w) : (shellCount w : ℝ) ≤ 1 + Real.log w := by
  have hlogw : 0 ≤ Real.log w := Real.log_nonneg hw1
  have h2log2 : 1 ≤ 2 * Real.log 2 := by linarith [log_two_ge_half]
  have hdiv : Real.log w / (2 * Real.log 2) ≤ Real.log w := div_le_self hlogw h2log2
  have hfl : (⌊Real.log w / (2 * Real.log 2)⌋₊ : ℝ) ≤ Real.log w / (2 * Real.log 2) :=
    Nat.floor_le (div_nonneg hlogw (by linarith))
  simp only [shellCount, Nat.cast_add, Nat.cast_one]
  linarith

private lemma sqrt_le_two_pow_shellCount_mul_Y {N : ℕ} {w : ℝ} (hw1 : 1 ≤ w) :
    Real.sqrt (N : ℝ) ≤ (2 : ℝ) ^ (shellCount w) * Yval N w := by
  let K : ℕ := shellCount w
  have hwPos : 0 < w := by linarith
  have h2log2 : 0 < 2 * Real.log 2 := by linarith [log_two_ge_half]
  have hlt : Real.log w / (2 * Real.log 2) < (K : ℝ) := by
    dsimp only [K, shellCount]
    push_cast
    exact Nat.lt_floor_add_one _
  have hmul : Real.log w < (K : ℝ) * (2 * Real.log 2) := (div_lt_iff₀ h2log2).mp hlt
  have hlogpow : (K : ℝ) * (2 * Real.log 2) = Real.log (((2 : ℝ) ^ K) ^ 2) := by
    rw [Real.log_pow, Real.log_pow]
    push_cast
    ring
  have hwle : w ≤ ((2 : ℝ) ^ K) ^ 2 := by
    rw [hlogpow] at hmul
    exact (Real.log_le_log_iff hwPos (by positivity)).mp hmul.le
  have hsqrtw : Real.sqrt w ≤ (2 : ℝ) ^ K := Real.sqrt_le_iff.mpr ⟨by positivity, hwle⟩
  have hprod : Real.sqrt (N : ℝ) = Real.sqrt w * Yval N w := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by dsimp [Yval]; positivity)).mp
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt hwPos.le,
      Yval, Real.sq_sqrt (div_nonneg (Nat.cast_nonneg _) hwPos.le)]
    field_simp [hwPos.ne']
    try ring
  rw [hprod]
  exact mul_le_mul_of_nonneg_right hsqrtw (Real.sqrt_nonneg _)

private lemma exists_shell_of_lt_le (K : ℕ) (f : ℕ → ℕ) (r : ℕ)
    (h0 : f 0 < r) (hK : r ≤ f K) : ∃ k < K, f k < r ∧ r ≤ f (k + 1) := by
  induction K with
  | zero => omega
  | succ K ih =>
    by_cases hle : r ≤ f K
    · obtain ⟨k, hkK, hk1, hk2⟩ := ih hle
      exact ⟨k, Nat.lt_succ_of_lt hkK, hk1, hk2⟩
    · exact ⟨K, Nat.lt_succ_self K, Nat.lt_of_not_ge hle, hK⟩

private lemma u_pow2_eq {N : ℕ} : (u N) ^ 2 = (N : ℝ) ^ (1 / 50 : ℝ) := by
  rw [u, ← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  norm_num

private lemma Yval_ge_u49 {N : ℕ} {w : ℝ} (hL : (10 : ℝ)^6 ≤ Real.log (N : ℝ))
    (hw1 : 1 ≤ w) (hwU : w ≤ (N : ℝ) ^ (1 / 50 : ℝ)) :
    (u N) ^ 49 ≤ Yval N w := by
  have hu : 6 ≤ u N := u_ge_six hL
  have hwPos : 0 < w := by linarith
  have hw_le_u2 : w ≤ (u N) ^ 2 := by simpa only [u_pow2_eq] using hwU
  have hdiv : (u N) ^ 98 ≤ (N : ℝ) / w := by
    rw [le_div_iff₀ hwPos, ← u_pow100 (N := N)]
    calc (u N) ^ 98 * w
        ≤ (u N) ^ 98 * (u N) ^ 2 := mul_le_mul_of_nonneg_left hw_le_u2 (by positivity)
      _ = (u N) ^ 100 := by ring
  exact (Real.le_sqrt (by positivity) (div_nonneg (Nat.cast_nonneg _) hwPos.le)).mpr
    (by simpa only [show ((u N) ^ 49) ^ 2 = (u N) ^ 98 by ring] using hdiv)

private lemma floor_Yval_ge17 {N : ℕ} {w : ℝ} (hL : (10 : ℝ)^6 ≤ Real.log (N : ℝ))
    (hw1 : 1 ≤ w) (hwU : w ≤ (N : ℝ) ^ (1 / 50 : ℝ)) :
    17 ≤ ⌊Yval N w⌋₊ := by
  have hu : 6 ≤ u N := u_ge_six hL
  have hY : (17 : ℝ) ≤ Yval N w := by
    have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 6) hu 49
    have h49 := Yval_ge_u49 hL hw1 hwU
    linarith [show (17 : ℝ) ≤ (6 : ℝ) ^ 49 by norm_num]
  have hY' : ((17 : ℕ) : ℝ) ≤ Yval N w := by
    norm_num
    exact hY
  exact (Nat.le_floor_iff (Real.sqrt_nonneg _)).2 hY'

private lemma Yval_le_sqrt {N : ℕ} {w : ℝ} (hw1 : 1 ≤ w) :
    Yval N w ≤ Real.sqrt (N : ℝ) :=
  Real.sqrt_le_sqrt (div_le_self (Nat.cast_nonneg _) hw1)

private lemma log_floor_Yval_ge {N : ℕ} {w : ℝ} (hL : (10 : ℝ)^6 ≤ Real.log (N : ℝ))
    (hw1 : 1 ≤ w) (hwU : w ≤ (N : ℝ) ^ (1 / 50 : ℝ)) :
    (4899 / 10000 : ℝ) * Real.log (N : ℝ) ≤ Real.log (⌊Yval N w⌋₊ : ℝ) := by
  have hM17 : 17 ≤ ⌊Yval N w⌋₊ := floor_Yval_ge17 hL hw1 hwU
  have hM2 : (2 : ℝ) ≤ (⌊Yval N w⌋₊ : ℝ) := by exact_mod_cast (show 2 ≤ ⌊Yval N w⌋₊ by omega)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast nat_pos_of_log_ge hL
  have hwPos : 0 < w := by linarith
  have hYpos : 0 < Yval N w := Real.sqrt_pos.mpr (div_pos hNpos hwPos)
  have hfloor : Yval N w < (⌊Yval N w⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have hdiv : Yval N w / 2 ≤ (⌊Yval N w⌋₊ : ℝ) := by linarith
  have hlog_div : Real.log (Yval N w / 2) ≤ Real.log (⌊Yval N w⌋₊ : ℝ) :=
    Real.log_le_log (by positivity) hdiv
  have hlogY : Real.log (Yval N w) = (Real.log (N : ℝ) - Real.log w) / 2 := by
    rw [Yval, Real.log_sqrt (div_nonneg hNpos.le hwPos.le), Real.log_div hNpos.ne' hwPos.ne']
  have hlogw : Real.log w ≤ (1 / 50 : ℝ) * Real.log (N : ℝ) := by
    have h1 := Real.log_le_log hwPos hwU
    rwa [Real.log_rpow hNpos] at h1
  have heq : Real.log (Yval N w / 2) =
      (Real.log (N : ℝ) - Real.log w) / 2 - Real.log 2 := by
    rw [Real.log_div hYpos.ne' (by norm_num), hlogY]
  have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hlog2 : Real.log 2 ≤ 1 := by
    simpa only [Real.log_exp] using Real.log_le_log (by norm_num) he1
  linarith

private lemma rowsLow_le_rs {N : ℕ} {w : ℝ} (hL : (10 : ℝ)^6 ≤ Real.log (N : ℝ))
    (hw1 : 1 ≤ w) (hwU : w ≤ (N : ℝ) ^ (1 / 50 : ℝ)) :
    ((rowsLow N w).card : ℝ) ≤ (257 / 100 : ℝ) * Yval N w / Real.log (N : ℝ) := by
  classical
  let M : ℕ := ⌊Yval N w⌋₊
  have hM17 : 17 ≤ M := floor_Yval_ge17 hL hw1 hwU
  have hMY : (M : ℝ) ≤ Yval N w := Nat.floor_le (Real.sqrt_nonneg _)
  have hlogM_ge : (4899 / 10000 : ℝ) * Real.log (N : ℝ) ≤ Real.log (M : ℝ) :=
    log_floor_Yval_ge hL hw1 hwU
  have hLpos : 0 < (4899 / 10000 : ℝ) * Real.log (N : ℝ) := by linarith
  have hlogMpos : 0 < Real.log (M : ℝ) := by linarith
  have hdiv : (M : ℝ) / Real.log (M : ℝ) ≤ Yval N w / ((4899 / 10000 : ℝ) * Real.log (N : ℝ)) := by
    rw [div_le_div_iff₀ hlogMpos hLpos]
    exact mul_le_mul hMY hlogM_ge hLpos.le (Real.sqrt_nonneg _)
  have hrs := (Conjectures.Goldbach.RosserSchoenfeld1962ExplicitPiBounds M hM17).2
  have hcard_le :
      ((rowsLow N w).card : ℝ) ≤ ((125506 : ℝ) / 100000) * ((M : ℝ) / Real.log (M : ℝ)) := by
    refine le_trans ?_ hrs.le
    norm_cast
    apply Finset.card_le_card
    intro a ha
    simp only [rowsLow, M, Finset.mem_filter] at ha ⊢
    exact ⟨ha.1, ha.2.1⟩
  have hscaled :
      ((rowsLow N w).card : ℝ) ≤
        (((125506 : ℝ) / 100000) / (4899 / 10000 : ℝ)) * Yval N w / Real.log (N : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hdiv (by norm_num : (0 : ℝ) ≤ (125506 : ℝ) / 100000)
    have hring :
        ((125506 : ℝ) / 100000) * (Yval N w / ((4899 / 10000 : ℝ) * Real.log (N : ℝ))) =
          (((125506 : ℝ) / 100000) / (4899 / 10000 : ℝ)) * Yval N w / Real.log (N : ℝ) := by
      ring
    exact hcard_le.trans (hmul.trans_eq hring)
  have hconst : ((125506 : ℝ) / 100000) / (4899 / 10000 : ℝ) ≤ (257 / 100 : ℝ) := by
    norm_num
  have hYnn : 0 ≤ Yval N w := Real.sqrt_nonneg _
  have hLogPos : 0 < Real.log (N : ℝ) := by linarith
  exact hscaled.trans (by gcongr)

private lemma rowsShell_le_rs {N : ℕ} {w : ℝ} (hL : (10 : ℝ)^6 ≤ Real.log (N : ℝ))
    (hw1 : 1 ≤ w) (hwU : w ≤ (N : ℝ) ^ (1 / 50 : ℝ)) (k : ℕ) :
    ((rowsShell N w k).card : ℝ) ≤
      (257 / 100 : ℝ) * ((2 : ℝ) ^ (k + 1) * Yval N w) / Real.log (N : ℝ) := by
  classical
  let M : ℕ := ⌊(2 : ℝ) ^ (k + 1) * Yval N w⌋₊
  have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := one_le_pow₀ (by norm_num)
  have hYle : Yval N w ≤ (2 : ℝ) ^ (k + 1) * Yval N w :=
    le_mul_of_one_le_left (Real.sqrt_nonneg _) hpow1
  have hMlow_le : ⌊Yval N w⌋₊ ≤ M := Nat.floor_mono hYle
  have hMlow17 : 17 ≤ ⌊Yval N w⌋₊ := floor_Yval_ge17 hL hw1 hwU
  have hM17 : 17 ≤ M := le_trans hMlow17 hMlow_le
  have hMY : (M : ℝ) ≤ (2 : ℝ) ^ (k + 1) * Yval N w :=
    Nat.floor_le (mul_nonneg (by positivity) (Real.sqrt_nonneg _))
  have hMlowPos : (0 : ℝ) < (⌊Yval N w⌋₊ : ℝ) := by exact_mod_cast (by omega : 0 < ⌊Yval N w⌋₊)
  have hlogMono : Real.log (⌊Yval N w⌋₊ : ℝ) ≤ Real.log (M : ℝ) :=
    Real.log_le_log hMlowPos (by exact_mod_cast hMlow_le)
  have hlogM_ge : (4899 / 10000 : ℝ) * Real.log (N : ℝ) ≤ Real.log (M : ℝ) :=
    (log_floor_Yval_ge hL hw1 hwU).trans hlogMono
  have hLpos : 0 < (4899 / 10000 : ℝ) * Real.log (N : ℝ) := by linarith
  have hlogMpos : 0 < Real.log (M : ℝ) := by linarith
  have hdiv :
      (M : ℝ) / Real.log (M : ℝ) ≤
        ((2 : ℝ) ^ (k + 1) * Yval N w) / ((4899 / 10000 : ℝ) * Real.log (N : ℝ)) := by
    rw [div_le_div_iff₀ hlogMpos hLpos]
    exact mul_le_mul hMY hlogM_ge hLpos.le (mul_nonneg (by positivity) (Real.sqrt_nonneg _))
  have hrs := (Conjectures.Goldbach.RosserSchoenfeld1962ExplicitPiBounds M hM17).2
  have hcard_le :
      ((rowsShell N w k).card : ℝ) ≤ ((125506 : ℝ) / 100000) * ((M : ℝ) / Real.log (M : ℝ)) := by
    refine le_trans ?_ hrs.le
    norm_cast
    apply Finset.card_le_card
    intro r hr
    simp only [rowsShell, M, Finset.mem_filter, Finset.mem_Icc] at hr ⊢
    exact ⟨⟨hr.2.1.two_le, le_trans hr.1.2 (min_le_left _ _)⟩, hr.2.1⟩
  have hscaled :
      ((rowsShell N w k).card : ℝ) ≤
        (((125506 : ℝ) / 100000) / (4899 / 10000 : ℝ)) *
          ((2 : ℝ) ^ (k + 1) * Yval N w) / Real.log (N : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hdiv (by norm_num : (0 : ℝ) ≤ (125506 : ℝ) / 100000)
    have hring :
        ((125506 : ℝ) / 100000) *
            (((2 : ℝ) ^ (k + 1) * Yval N w) / ((4899 / 10000 : ℝ) * Real.log (N : ℝ))) =
          (((125506 : ℝ) / 100000) / (4899 / 10000 : ℝ)) *
            ((2 : ℝ) ^ (k + 1) * Yval N w) / Real.log (N : ℝ) := by
      ring
    exact hcard_le.trans (hmul.trans_eq hring)
  have hconst : ((125506 : ℝ) / 100000) / (4899 / 10000 : ℝ) ≤ (257 / 100 : ℝ) := by
    norm_num
  have hLogPos : 0 < Real.log (N : ℝ) := by linarith
  have hYnn : 0 ≤ (2 : ℝ) ^ (k + 1) * Yval N w := mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  exact hscaled.trans (by gcongr)

private lemma rowsLow_le_sqrt (N : ℕ) (w : ℝ) (hw1 : 1 ≤ w) :
    ((rowsLow N w).card : ℝ) ≤ Real.sqrt (N : ℝ) := by
  have hle : ⌊Yval N w⌋₊ ≤ ⌊Real.sqrt (N : ℝ)⌋₊ := Nat.floor_mono (Yval_le_sqrt hw1)
  have h : (rowsLow N w).card ≤ ⌊Real.sqrt (N : ℝ)⌋₊ := by
    refine (Finset.card_filter_le ..).trans ?_
    simp only [Nat.card_Icc]
    omega
  exact (Nat.cast_le.mpr h).trans (Nat.floor_le (Real.sqrt_nonneg _))

private lemma sum_rowsShell_le_sqrt (N : ℕ) (w : ℝ) :
    (∑ k ∈ Finset.range (shellCount w), ((rowsShell N w k).card : ℝ)) ≤ Real.sqrt (N : ℝ) := by
  have hdisj_lt : ∀ {k₁ k₂ : ℕ}, k₁ < k₂ → Disjoint (rowsShell N w k₁) (rowsShell N w k₂) := by
    intro k₁ k₂ hlt
    rw [Finset.disjoint_left]
    intro r hr₁ hr₂
    have hr₁_le : r ≤ ⌊(2 : ℝ) ^ (k₁ + 1) * Yval N w⌋₊ :=
      le_trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hr₁).1).2 (min_le_left _ _)
    have hr₂_ge : ⌊(2 : ℝ) ^ k₂ * Yval N w⌋₊ + 1 ≤ r :=
      (Finset.mem_Icc.mp (Finset.mem_filter.mp hr₂).1).1
    have hpow : (2 : ℝ) ^ (k₁ + 1) ≤ (2 : ℝ) ^ k₂ :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hlt
    have hfloor : ⌊(2 : ℝ) ^ (k₁ + 1) * Yval N w⌋₊ ≤ ⌊(2 : ℝ) ^ k₂ * Yval N w⌋₊ :=
      Nat.floor_mono (mul_le_mul_of_nonneg_right hpow (Real.sqrt_nonneg _))
    omega
  have hpair : Set.PairwiseDisjoint (Finset.range (shellCount w) : Set ℕ) (rowsShell N w) := by
    intro k₁ _ k₂ _ hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact hdisj_lt hlt
    · exact (hdisj_lt hgt).symm
  have hcard_eq :
      (∑ k ∈ Finset.range (shellCount w), (rowsShell N w k).card) =
        ((Finset.range (shellCount w)).biUnion (rowsShell N w)).card :=
    (Finset.card_biUnion hpair).symm
  have hsub :
      (Finset.range (shellCount w)).biUnion (rowsShell N w) ⊆
        Finset.Icc 2 ⌊Real.sqrt (N : ℝ)⌋₊ := by
    intro r hr
    obtain ⟨k, _, hrk⟩ := Finset.mem_biUnion.mp hr
    have hmem := Finset.mem_filter.mp hrk
    exact Finset.mem_Icc.mpr ⟨hmem.2.1.two_le, le_trans (Finset.mem_Icc.mp hmem.1).2 (min_le_right _ _)⟩
  have hcard_le :
      ((Finset.range (shellCount w)).biUnion (rowsShell N w)).card ≤ ⌊Real.sqrt (N : ℝ)⌋₊ := by
    refine (Finset.card_le_card hsub).trans ?_
    simp only [Nat.card_Icc]
    omega
  have hNat : ∑ k ∈ Finset.range (shellCount w), (rowsShell N w k).card ≤ ⌊Real.sqrt (N : ℝ)⌋₊ :=
    hcard_eq ▸ hcard_le
  have hReal : (∑ k ∈ Finset.range (shellCount w), ((rowsShell N w k).card : ℝ)) ≤
      (⌊Real.sqrt (N : ℝ)⌋₊ : ℝ) := by
    exact_mod_cast hNat
  exact hReal.trans (Nat.floor_le (Real.sqrt_nonneg _))

private lemma coverage {N : ℕ} {w : ℝ} (hw1 : 1 ≤ w) :
    (sources N w).card ≤
      (levelQ N + 1) + (⌊w * (levelQ N : ℝ)^2⌋₊ + 1) +
        (∑ r ∈ rowsLow N w, (fiberLow N w r).card) +
        (∑ k ∈ Finset.range (shellCount w), ∑ r ∈ rowsShell N w k, (fiberShell N w k r).card) := by
  classical
  let Q := levelQ N
  let Bbound : ℕ := ⌊w * (Q : ℝ)^2⌋₊ + 1
  let A := range (Q + 1)
  let B := (range Bbound).image (fun k => N - k)
  let Clow := (rowsLow N w).biUnion fun r => (fiberLow N w r).image (fun q => N - r * q)
  let Chigh := (Finset.range (shellCount w)).biUnion fun k =>
    (rowsShell N w k).biUnion fun r => (fiberShell N w k r).image (fun q => N - r * q)
  have sub : sources N w ⊆ ((A ∪ B) ∪ Clow) ∪ Chigh := by
    intro p hp
    obtain ⟨_, hp, r, q, hr, hq, hrq, heq, hclose⟩ := mem_filter.mp hp
    by_cases hpQ : p ≤ Q
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_range.mpr (by omega))))
    have hN : r * q ≤ N := by omega
    have hsub : N - r * q = p := by omega
    by_cases hrQ : r ≤ Q
    · apply mem_union_left _ (mem_union_left _ (mem_union_right _ ?_))
      apply mem_image.mpr
      refine ⟨r * q, mem_range.mpr ?_, hsub⟩
      have hrQ_R : (r : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hrQ
      have hq_R : (q : ℝ) ≤ w * (Q : ℝ) :=
        hclose.trans (mul_le_mul_of_nonneg_left hrQ_R (by linarith))
      have hrq_R : ((r * q : ℕ) : ℝ) ≤ w * (Q : ℝ)^2 := by
        rw [Nat.cast_mul]
        calc (r : ℝ) * (q : ℝ)
            ≤ (Q : ℝ) * (w * (Q : ℝ)) :=
              mul_le_mul hrQ_R hq_R (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          _ = w * (Q : ℝ)^2 := by ring
      have hfl : w * (Q : ℝ)^2 < (⌊w * (Q : ℝ)^2⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      have hltR : ((r * q : ℕ) : ℝ) < (Bbound : ℝ) := by
        dsimp only [Bbound]
        push_cast at hrq_R ⊢
        exact lt_of_le_of_lt hrq_R hfl
      exact_mod_cast hltR
    have hrsq : (r : ℝ)^2 ≤ N := by
      exact_mod_cast (show r^2 ≤ N by
        calc r^2 = r * r := sq _
             _ ≤ r * q := Nat.mul_le_mul_left _ hrq
             _ ≤ N := hN)
    have hrX : r ≤ ⌊Real.sqrt (N : ℝ)⌋₊ :=
      (Nat.le_floor_iff (Real.sqrt_nonneg _)).2
        ((Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)).2 hrsq)
    by_cases hrLow : r ≤ ⌊Yval N w⌋₊
    · have hrow : r ∈ rowsLow N w :=
        mem_filter.mpr ⟨mem_Icc.mpr ⟨hr.two_le, hrLow⟩, hr, by omega⟩
      apply mem_union_left _ (mem_union_right _ ?_)
      apply mem_biUnion.mpr
      refine ⟨r, hrow, mem_image.mpr ⟨q, ?_, hsub⟩⟩
      apply mem_filter.mpr
      refine ⟨mem_Ioc.mpr ⟨by have := hr.pos; omega, ?_⟩, hq, by omega, hsub ▸ hp, by omega, hN⟩
      have hrY : (r : ℝ) ≤ Yval N w :=
        (Nat.cast_le.mpr hrLow).trans (Nat.floor_le (Real.sqrt_nonneg _))
      have hqR : (q : ℝ) < (widthLow N w : ℝ) := by
        have h1 : (q : ℝ) ≤ w * Yval N w :=
          hclose.trans (mul_le_mul_of_nonneg_left hrY (by linarith))
        have h2 : w * Yval N w < (⌊w * Yval N w⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
        dsimp only [widthLow]
        push_cast
        exact lt_of_le_of_lt h1 h2
      have hqNat : q < widthLow N w := by exact_mod_cast hqR
      omega
    · let f : ℕ → ℕ := fun k => ⌊(2 : ℝ) ^ k * Yval N w⌋₊
      have hf0 : f 0 < r := by
        have : f 0 = ⌊Yval N w⌋₊ := by simp [f]
        rw [this]
        exact Nat.lt_of_not_ge hrLow
      have hfK : r ≤ f (shellCount w) := by
        have hsqrt := sqrt_le_two_pow_shellCount_mul_Y (N := N) hw1
        exact le_trans hrX (Nat.floor_mono hsqrt)
      obtain ⟨k, hkK, hk_lo, hk_hi⟩ := exists_shell_of_lt_le (shellCount w) f r hf0 hfK
      have hrow : r ∈ rowsShell N w k :=
        mem_filter.mpr ⟨mem_Icc.mpr ⟨hk_lo, le_min hk_hi hrX⟩, hr, by omega⟩
      apply mem_union_right _
      apply mem_biUnion.mpr
      refine ⟨k, Finset.mem_range.mpr hkK, mem_biUnion.mpr ?_⟩
      refine ⟨r, hrow, mem_image.mpr ⟨q, ?_, hsub⟩⟩
      apply mem_filter.mpr
      refine ⟨mem_Ioc.mpr ⟨by have := hr.pos; omega, ?_⟩, hq, by omega, hsub ▸ hp, by omega, hN⟩
      have hr_gt : (2 : ℝ) ^ k * Yval N w < (r : ℝ) := by
        have hfl : (2 : ℝ) ^ k * Yval N w < (f k : ℝ) + 1 := Nat.lt_floor_add_one _
        have hle : (f k : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast hk_lo
        exact lt_of_lt_of_le hfl hle
      have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr.pos
      have hden_pos : (0 : ℝ) < (2 : ℝ) ^ k * Yval N w := by
        have hNpos : (0 : ℝ) < (N : ℝ) := by
          exact_mod_cast (show 0 < N by nlinarith [hr.pos, hq.pos, hN])
        exact mul_pos (by positivity) (Real.sqrt_pos.mpr (div_pos hNpos (by linarith)))
      have hq_le_div : (q : ℝ) ≤ (N : ℝ) / ((2 : ℝ) ^ k * Yval N w) := by
        have hN_R : (r : ℝ) * (q : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        have h1 : (q : ℝ) ≤ (N : ℝ) / (r : ℝ) := (le_div_iff₀ hr_pos).mpr (by linarith)
        have h2 : (N : ℝ) / (r : ℝ) ≤ (N : ℝ) / ((2 : ℝ) ^ k * Yval N w) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) hden_pos hr_gt.le
        exact h1.trans h2
      have hfl_q : (N : ℝ) / ((2 : ℝ) ^ k * Yval N w) <
          (⌊(N : ℝ) / ((2 : ℝ) ^ k * Yval N w)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      have hqR : (q : ℝ) < (widthShell N w k : ℝ) := by
        dsimp only [widthShell]
        push_cast
        exact lt_of_le_of_lt hq_le_div hfl_q
      have hqNat : q < widthShell N w k := by exact_mod_cast hqR
      omega
  have hClow : Clow.card ≤ ∑ r ∈ rowsLow N w, (fiberLow N w r).card :=
    (Finset.card_biUnion_le).trans (Finset.sum_le_sum fun _ _ => Finset.card_image_le)
  have hChigh :
      Chigh.card ≤
        ∑ k ∈ Finset.range (shellCount w),
          ∑ r ∈ rowsShell N w k, (fiberShell N w k r).card := by
    refine (Finset.card_biUnion_le).trans (Finset.sum_le_sum fun k _ => ?_)
    exact (Finset.card_biUnion_le).trans (Finset.sum_le_sum fun _ _ => Finset.card_image_le)
  have hB : B.card ≤ Bbound := by
    simpa only [Finset.card_range] using
      (Finset.card_image_le (s := range Bbound) (f := fun k => N - k))
  have hA : A.card = Q + 1 := Finset.card_range _
  calc (sources N w).card
      ≤ (((A ∪ B) ∪ Clow) ∪ Chigh).card := card_le_card sub
    _ ≤ ((A ∪ B) ∪ Clow).card + Chigh.card := card_union_le _ _
    _ ≤ ((A ∪ B).card + Clow.card) + Chigh.card := by gcongr; exact card_union_le _ _
    _ ≤ ((A.card + B.card) + Clow.card) + Chigh.card := by gcongr; exact card_union_le _ _
    _ ≤ _ := by
      rw [hA]
      dsimp only [Q, Bbound] at *
      omega

private lemma scales_error {N : ℕ} {w : ℝ} (hL : (10 : ℝ)^6 ≤ Real.log (N : ℝ))
    (hw0 : 0 ≤ w) (hwU : w ≤ (N : ℝ) ^ (1 / 50 : ℝ)) :
    (levelQ N : ℝ) + w * (levelQ N : ℝ)^2 + 2 +
        2 * Real.sqrt (N : ℝ) * (1 + 2 * (levelQ N : ℝ)^2) ≤
      (N : ℝ) ^ (9 / 10 : ℝ) := by
  let v := u N
  have hv : 6 ≤ v := u_ge_six hL
  have hv1 : 1 ≤ v := by linarith
  have hw_le : w ≤ v ^ 2 := by
    dsimp only [v]
    rw [u_pow2_eq]
    exact hwU
  have hQ19 : (levelQ N : ℝ) ≤ v ^ 19 := by
    dsimp only [levelQ]
    change (⌊(N : ℝ) ^ (19 / 100 : ℝ)⌋₊ : ℝ) ≤ (u N)^19
    rw [u_pow19_eq]
    exact Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hQ38 : (levelQ N : ℝ)^2 ≤ v ^ 38 := by
    have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) hQ19 2
    have hpow : (v^19)^2 = v^38 := by ring
    linarith
  have hwQ38 : w * (levelQ N : ℝ)^2 ≤ v ^ 40 := by
    have hmul := mul_le_mul hw_le hQ38 (sq_nonneg _) (by positivity)
    linarith [show v^2 * v^38 = v^40 by ring]
  have hX : Real.sqrt (N : ℝ) = v ^ 50 := u_pow50_eq.symm
  have hE : (N : ℝ) ^ (9 / 10 : ℝ) = v ^ 90 := by
    dsimp [v, u]
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    norm_num
  have hv2 : 10 ≤ v ^ 2 := (by norm_num : (10 : ℝ) ≤ 6^2).trans (pow_le_pow_left₀ (by norm_num) hv 2)
  have hbig : 10 * v^88 ≤ v^90 := by
    have hmul := mul_le_mul_of_nonneg_right hv2 (by positivity : 0 ≤ v^88)
    linarith [show v^2 * v^88 = v^90 by ring]
  have h1 : 1 ≤ v^88 := one_le_pow₀ hv1
  have h19 : v^19 ≤ v^88 := pow_le_pow_right₀ hv1 (by decide)
  have h40 : v^40 ≤ v^88 := pow_le_pow_right₀ hv1 (by decide)
  have h50 : v^50 ≤ v^88 := pow_le_pow_right₀ hv1 (by decide)
  have hmul : v^50 * (levelQ N : ℝ)^2 ≤ v^50 * v^38 :=
    mul_le_mul_of_nonneg_left hQ38 (by positivity)
  have hv88eq : v^50 * v^38 = v^88 := by ring
  have hexp :
      2 * v^50 * (1 + 2 * (levelQ N : ℝ)^2) =
        2 * v^50 + 4 * (v^50 * (levelQ N : ℝ)^2) := by ring
  rw [hX, hE]
  linarith only [h1, h19, h40, h50, hQ19, hwQ38, hmul, hbig, hv88eq, hexp]

private lemma combine {N : ℕ} {w : ℝ} (hL : (10 : ℝ)^6 ≤ Real.log (N : ℝ))
    (he : Even N) (hw1 : 1 ≤ w) (hwU : w ≤ (N : ℝ) ^ (1 / 50 : ℝ)) :
    ((sources N w).card : ℝ) ≤
      4000 * sing N * (N : ℝ) * (1 + Real.log w) / (Real.log (N : ℝ))^3 +
        (N : ℝ) ^ (9 / 10 : ℝ) := by
  let L := Real.log (N : ℝ)
  let S := sing N
  let Q : ℝ := levelQ N
  let D := den N
  let E := 1 + 2 * Q^2
  let Y := Yval N w
  have hwPos : 0 < w := by linarith
  have hLpos : 0 < L := by dsimp [L]; linarith
  have hS : 0 ≤ S := sing_nonneg N
  have hQ2 : 2 ≤ levelQ N := levelQ_ge_two hL
  have hQ1 : 1 ≤ levelQ N := by omega
  have hD : 1 ≤ D := den_ge_one (even_iff_two_dvd.mp he) hQ1
  have hDp : 0 < D := by linarith
  have hDen : L^2 ≤ 278 * S * D := den_log hL he
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hcoef : 1 ≤ (278 * S / L^2) * D := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < L^2), one_mul]
    exact hDen
  let Alow := (w * Y) * (278 * S / L^2)
  have hAlow : 0 ≤ Alow := by dsimp [Alow, Y, Yval]; positivity
  have hwLow : (widthLow N w : ℝ) ≤ w * Y + 1 := by
    simp only [widthLow, Nat.cast_add, Nat.cast_one]
    gcongr
    exact Nat.floor_le (mul_nonneg hwPos.le (Real.sqrt_nonneg _))
  have hrowsLow : ∀ r ∈ rowsLow N w, ((fiberLow N w r).card : ℝ) ≤ Alow + E := by
    intro r hr
    have hrmem := Finset.mem_filter.mp hr
    have hrb := RatioSieve.row_bound N r (levelQ N) (levelQ N) (r - 1) (widthLow N w)
      (even_iff_two_dvd.mp he) hrmem.2.1 hrmem.2.2 hQ1 (fiberLow N w r)
      (fun _ hq => (Finset.mem_filter.mp hq).1)
      (fun _ hq => (Finset.mem_filter.mp hq).2)
    apply le_of_mul_le_mul_right (a := D) _ hDp
    have hmain := mul_le_mul_of_nonneg_left hcoef (a := w * Y) (by dsimp [Y, Yval]; positivity)
    have herr := mul_le_mul_of_nonneg_left hD (a := E) hE
    simp only [mul_one] at hmain herr
    change ((fiberLow N w r).card : ℝ) * D ≤ (widthLow N w : ℝ) + 2 * Q^2 at hrb
    change ((fiberLow N w r).card : ℝ) * D ≤ (w * Y * (278 * S / L^2) + E) * D
    rw [add_mul, mul_assoc]
    have hEdef : 1 + 2 * Q^2 = E := rfl
    linarith only [hrb, hwLow, hmain, herr, hEdef]
  have hsumLow := Finset.sum_le_sum hrowsLow
  rw [Finset.sum_const, nsmul_eq_mul, mul_add] at hsumLow
  have hrsLow : ((rowsLow N w).card : ℝ) ≤ (257 / 100 : ℝ) * Y / L :=
    rowsLow_le_rs hL hw1 hwU
  have htrivLow : ((rowsLow N w).card : ℝ) ≤ Real.sqrt (N : ℝ) := rowsLow_le_sqrt N w hw1
  have hsumLow' := hsumLow.trans (add_le_add (mul_le_mul_of_nonneg_right hrsLow hAlow)
    (mul_le_mul_of_nonneg_right htrivLow hE))
  have hmainLow : (257 / 100 : ℝ) * Y / L * Alow =
      (71446 / 100 : ℝ) * S * (N : ℝ) / L^3 := by
    have hY2 : w * Y ^ 2 = (N : ℝ) := by
      dsimp [Y, Yval]
      rw [Real.sq_sqrt (div_nonneg (Nat.cast_nonneg _) hwPos.le)]
      field_simp [hwPos.ne']
      try ring
    dsimp only [Alow]
    calc (257 / 100 : ℝ) * Y / L * (w * Y * (278 * S / L^2))
        = (71446 / 100 : ℝ) * S * (w * Y ^ 2) / L^3 := by ring
      _ = (71446 / 100 : ℝ) * S * (N : ℝ) / L^3 := by rw [hY2]
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast nat_pos_of_log_ge hL
  have hYpos : 0 < Y := Real.sqrt_pos.mpr (div_pos hNpos hwPos)
  let Ashell : ℕ → ℝ := fun k => ((N : ℝ) / ((2 : ℝ)^k * Y)) * (278 * S / L^2)
  have hshell_k : ∀ k : ℕ,
      (∑ r ∈ rowsShell N w k, ((fiberShell N w k r).card : ℝ)) ≤
        (142892 / 100 : ℝ) * S * (N : ℝ) / L^3 + ((rowsShell N w k).card : ℝ) * E := by
    intro k
    have hAk : 0 ≤ Ashell k := by dsimp [Ashell, Y, Yval]; positivity
    have hwShell : (widthShell N w k : ℝ) ≤ (N : ℝ) / ((2 : ℝ)^k * Y) + 1 := by
      simp only [widthShell, Nat.cast_add, Nat.cast_one]
      gcongr
      exact Nat.floor_le (by dsimp [Y, Yval]; positivity)
    have hrows_k : ∀ r ∈ rowsShell N w k, ((fiberShell N w k r).card : ℝ) ≤ Ashell k + E := by
      intro r hr
      have hrmem := Finset.mem_filter.mp hr
      have hrb := RatioSieve.row_bound N r (levelQ N) (levelQ N) (r - 1) (widthShell N w k)
        (even_iff_two_dvd.mp he) hrmem.2.1 hrmem.2.2 hQ1 (fiberShell N w k r)
        (fun _ hq => (Finset.mem_filter.mp hq).1)
        (fun _ hq => (Finset.mem_filter.mp hq).2)
      apply le_of_mul_le_mul_right (a := D) _ hDp
      have hmain := mul_le_mul_of_nonneg_left hcoef (a := (N : ℝ) / ((2 : ℝ)^k * Y))
        (by dsimp [Y, Yval]; positivity)
      have herr := mul_le_mul_of_nonneg_left hD (a := E) hE
      simp only [mul_one] at hmain herr
      change ((fiberShell N w k r).card : ℝ) * D ≤ (widthShell N w k : ℝ) + 2 * Q^2 at hrb
      change ((fiberShell N w k r).card : ℝ) * D ≤
        ((N : ℝ) / ((2 : ℝ)^k * Y) * (278 * S / L^2) + E) * D
      rw [add_mul, mul_assoc]
      have hEdef : 1 + 2 * Q^2 = E := rfl
      linarith only [hrb, hwShell, hmain, herr, hEdef]
    have hsum_k := Finset.sum_le_sum hrows_k
    rw [Finset.sum_const, nsmul_eq_mul, mul_add] at hsum_k
    have hrs_k :
        ((rowsShell N w k).card : ℝ) ≤ (257 / 100 : ℝ) * ((2 : ℝ)^(k + 1) * Y) / L :=
      rowsShell_le_rs hL hw1 hwU k
    have hsum_k' := hsum_k.trans (add_le_add (mul_le_mul_of_nonneg_right hrs_k hAk) le_rfl)
    have hmain_k :
        ((257 / 100 : ℝ) * ((2 : ℝ)^(k + 1) * Y) / L) * Ashell k =
          (142892 / 100 : ℝ) * S * (N : ℝ) / L^3 := by
      have h2pow : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by ring
      have hden_ne : (2 : ℝ) ^ k * Y ≠ 0 := by dsimp [Y, Yval]; positivity
      dsimp only [Ashell]
      rw [h2pow]
      field_simp [hden_ne, hLpos.ne']
      try ring
    linarith only [hsum_k', hmain_k]
  have hsumShell :
      (∑ k ∈ Finset.range (shellCount w),
          ∑ r ∈ rowsShell N w k, ((fiberShell N w k r).card : ℝ)) ≤
        (shellCount w : ℝ) * ((142892 / 100 : ℝ) * S * (N : ℝ) / L^3) +
          Real.sqrt (N : ℝ) * E := by
    have h1 := Finset.sum_le_sum (s := Finset.range (shellCount w)) (fun k _ => hshell_k k)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.sum_mul] at h1
    have h2 := mul_le_mul_of_nonneg_right (sum_rowsShell_le_sqrt N w) hE
    linarith only [h1, h2]
  have hcov :
      ((sources N w).card : ℝ) ≤
        Q + 1 + (w * Q^2 + 1) +
          (∑ r ∈ rowsLow N w, ((fiberLow N w r).card : ℝ)) +
          (∑ k ∈ Finset.range (shellCount w),
            ∑ r ∈ rowsShell N w k, ((fiberShell N w k r).card : ℝ)) := by
    have hnat : ((sources N w).card : ℝ) ≤
        ((levelQ N + 1 + (⌊w * (levelQ N : ℝ)^2⌋₊ + 1) +
          (∑ r ∈ rowsLow N w, (fiberLow N w r).card) +
          (∑ k ∈ Finset.range (shellCount w),
            ∑ r ∈ rowsShell N w k, (fiberShell N w k r).card) : ℕ) : ℝ) := by
      exact_mod_cast coverage (N := N) hw1
    push_cast at hnat
    have hfl : (⌊w * (levelQ N : ℝ)^2⌋₊ : ℝ) ≤ w * (levelQ N : ℝ)^2 :=
      Nat.floor_le (by positivity)
    dsimp only [Q]
    linarith
  have hlog1 : 1 ≤ 1 + Real.log w := by linarith [Real.log_nonneg hw1]
  have hshell_le : (shellCount w : ℝ) ≤ 1 + Real.log w := shellCount_le hw1
  have hMainTermPos : 0 ≤ S * (N : ℝ) / L^3 := by positivity
  have hM1 :
      (71446 / 100 : ℝ) * S * (N : ℝ) / L^3 ≤
        (71446 / 100 : ℝ) * (S * (N : ℝ) / L^3) * (1 + Real.log w) := by
    have : (71446 / 100 : ℝ) * S * (N : ℝ) / L^3 =
        (71446 / 100 : ℝ) * (S * (N : ℝ) / L^3) := by ring
    rw [this]
    exact le_mul_of_one_le_right (by positivity) hlog1
  have hM2 :
      (shellCount w : ℝ) * ((142892 / 100 : ℝ) * S * (N : ℝ) / L^3) ≤
        (142892 / 100 : ℝ) * (S * (N : ℝ) / L^3) * (1 + Real.log w) := by
    have hmul := mul_le_mul_of_nonneg_right hshell_le
      (show 0 ≤ (142892 / 100 : ℝ) * S * (N : ℝ) / L^3 by positivity)
    linarith [show (1 + Real.log w) * ((142892 / 100 : ℝ) * S * (N : ℝ) / L^3) =
      (142892 / 100 : ℝ) * (S * (N : ℝ) / L^3) * (1 + Real.log w) by ring]
  have hMsum :
      (71446 / 100 : ℝ) * (S * (N : ℝ) / L^3) * (1 + Real.log w) +
        (142892 / 100 : ℝ) * (S * (N : ℝ) / L^3) * (1 + Real.log w) ≤
      4000 * S * (N : ℝ) * (1 + Real.log w) / L^3 := by
    have hring :
        (71446 / 100 : ℝ) * (S * (N : ℝ) / L^3) * (1 + Real.log w) +
          (142892 / 100 : ℝ) * (S * (N : ℝ) / L^3) * (1 + Real.log w) =
        (214338 / 100 : ℝ) * (S * (N : ℝ) * (1 + Real.log w) / L^3) := by ring
    have hrhs :
        4000 * S * (N : ℝ) * (1 + Real.log w) / L^3 =
          4000 * (S * (N : ℝ) * (1 + Real.log w) / L^3) := by ring
    rw [hring, hrhs]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have herr := scales_error hL hwPos.le hwU
  have herr_eq :
      Q + 1 + (w * Q^2 + 1) + Real.sqrt (N : ℝ) * E + Real.sqrt (N : ℝ) * E =
        (levelQ N : ℝ) + w * (levelQ N : ℝ)^2 + 2 +
          2 * Real.sqrt (N : ℝ) * (1 + 2 * (levelQ N : ℝ)^2) := by
    dsimp only [Q, E]
    ring
  linarith only [hcov, hsumLow', hmainLow, hsumShell, hM1, hM2, hMsum, herr, herr_eq]

end

end GrowingRatioSector

theorem Conjectures.Goldbach.AlpogeLiuChenGrowingRatioSectorJointBudget : (by
  classical
  exact
    ∀ (N : ℕ) (w : ℝ), (10 : ℝ)^6 ≤ Real.log (N : ℝ) → Even N →
      1 ≤ w → w ≤ (N : ℝ)^(1/50 : ℝ) →
      let S := ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2)
      let bad := (Finset.Ico 2 N).filter fun p =>
        p.Prime ∧ ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ r ≤ q ∧ p+r*q = N ∧ (q : ℝ) ≤ w*(r : ℝ)
      (bad.card : ℝ) ≤
        4000*S*(N : ℝ)*(1+Real.log w)/(Real.log (N : ℝ))^3 + (N : ℝ)^(9/10 : ℝ)) := by
  classical
  intro N w hL he hw1 hwU
  dsimp only
  have hbad :
      ((Finset.Ico 2 N).filter fun p =>
        p.Prime ∧ ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ r ≤ q ∧ p+r*q = N ∧ (q : ℝ) ≤ w*(r : ℝ)) =
      GrowingRatioSector.sources N w := by
    ext p
    simp only [GrowingRatioSector.sources, Finset.mem_filter]
  rw [hbad]
  exact GrowingRatioSector.combine hL he hw1 hwU
