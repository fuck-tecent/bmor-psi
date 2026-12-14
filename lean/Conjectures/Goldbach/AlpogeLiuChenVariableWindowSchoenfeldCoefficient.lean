import Mathlib
import Conjectures.Goldbach.RosserSchoenfeld1962ExplicitPiBounds
import Conjectures.TwinPrimes.CofactorTwoLinearSieve
import Conjectures.Goldbach.AlpogeLiuChenTwinLocalSelbergDenominatorFloor
import Conjectures.Goldbach.AlpogeLiuChenVariableRatioSourceJointBudget

namespace SchoenfeldVariableWindow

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

def rows (N : ℕ) : Finset ℕ :=
  (Icc 2 ⌊Real.sqrt (N : ℝ)⌋₊).filter (fun r => r.Prime ∧ levelQ N < r)

def width (N d : ℕ) : ℕ :=
  ⌊Real.sqrt (N : ℝ)⌋₊ / d + 1

def fiber (N d r : ℕ) : Finset ℕ :=
  (Ioc (r - 1) (r - 1 + width N d)).filter fun q =>
    q.Prime ∧ levelQ N < q ∧ (N - r * q).Prime ∧ levelQ N < N - r * q ∧ r * q ≤ N

def sources (N d : ℕ) : Finset ℕ := by
  classical
  exact (Ico 2 N).filter fun p =>
    p.Prime ∧ ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ r ≤ q ∧ p + r * q = N ∧ d * q ≤ (d + 1) * r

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

private lemma rows_le_sqrt (N : ℕ) : ((rows N).card : ℝ) ≤ Real.sqrt (N : ℝ) := by
  have h : (rows N).card ≤ ⌊Real.sqrt (N : ℝ)⌋₊ := by
    refine (Finset.card_filter_le ..).trans ?_
    simp only [Nat.card_Icc]
    omega
  exact (Nat.cast_le.mpr h).trans (Nat.floor_le (Real.sqrt_nonneg _))

private lemma rows_le_rs {N : ℕ} (hL : (10 : ℝ)^6 ≤ Real.log (N : ℝ)) :
    ((rows N).card : ℝ) ≤ (2511 / 1000 : ℝ) * Real.sqrt (N : ℝ) / Real.log (N : ℝ) := by
  classical
  have hu : 6 ≤ u N := u_ge_six hL
  let X := Real.sqrt (N : ℝ)
  let M : ℕ := ⌊X⌋₊
  have hXeq : X = (u N)^50 := u_pow50_eq.symm
  have hX17 : (17 : ℝ) ≤ X := by
    rw [hXeq]
    have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 6) hu 50
    linarith [show (17 : ℝ) ≤ (6 : ℝ)^50 by norm_num]
  have hM17 : 17 ≤ M := (Nat.le_floor_iff (Real.sqrt_nonneg _)).2 (by simpa using hX17)
  have hMX : (M : ℝ) ≤ X := Nat.floor_le (Real.sqrt_nonneg _)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast nat_pos_of_log_ge hL
  have hXpos : 0 < X := Real.sqrt_pos.mpr hNpos
  have hXfloor : X < (M : ℝ) + 1 := Nat.lt_floor_add_one X
  have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show 2 ≤ M by omega)
  have hXdiv : X / 2 ≤ (M : ℝ) := by linarith
  have hlogXdiv : Real.log (X / 2) ≤ Real.log (M : ℝ) :=
    Real.log_le_log (by positivity) hXdiv
  have heq : Real.log (X / 2) = Real.log (N : ℝ) / 2 - Real.log 2 := by
    rw [Real.log_div hXpos.ne' (by norm_num), Real.log_sqrt hNpos.le]
  have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hlog2 : Real.log 2 ≤ 1 := by
    simpa only [Real.log_exp] using Real.log_le_log (by norm_num) he1
  have hlogM_ge : (4999 / 10000 : ℝ) * Real.log (N : ℝ) ≤ Real.log (M : ℝ) := by
    linarith
  have hLpos : 0 < (4999 / 10000 : ℝ) * Real.log (N : ℝ) := by linarith
  have hlogMpos : 0 < Real.log (M : ℝ) := by linarith
  have hdiv : (M : ℝ) / Real.log (M : ℝ) ≤ X / ((4999 / 10000 : ℝ) * Real.log (N : ℝ)) := by
    rw [div_le_div_iff₀ hlogMpos hLpos]
    exact mul_le_mul hMX hlogM_ge hLpos.le (Real.sqrt_nonneg _)
  have hrs := (Conjectures.Goldbach.RosserSchoenfeld1962ExplicitPiBounds M hM17).2
  have hcard_le :
      ((rows N).card : ℝ) ≤ ((125506 : ℝ) / 100000) * ((M : ℝ) / Real.log (M : ℝ)) := by
    refine le_trans ?_ hrs.le
    norm_cast
    apply Finset.card_le_card
    intro a ha
    simp only [rows, M, Finset.mem_filter] at ha ⊢
    exact ⟨ha.1, ha.2.1⟩
  have hscaled :
      ((rows N).card : ℝ) ≤
        (((125506 : ℝ) / 100000) / (4999 / 10000 : ℝ)) * X / Real.log (N : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hdiv (by norm_num : (0 : ℝ) ≤ (125506 : ℝ) / 100000)
    have hring :
        ((125506 : ℝ) / 100000) * (X / ((4999 / 10000 : ℝ) * Real.log (N : ℝ))) =
          (((125506 : ℝ) / 100000) / (4999 / 10000 : ℝ)) * X / Real.log (N : ℝ) := by
      ring
    exact hcard_le.trans (hmul.trans_eq hring)
  have hconst : ((125506 : ℝ) / 100000) / (4999 / 10000 : ℝ) ≤ (2511 / 1000 : ℝ) := by
    norm_num
  have hLogPos : 0 < Real.log (N : ℝ) := by linarith
  have hfinal :
      (((125506 : ℝ) / 100000) / (4999 / 10000 : ℝ)) * X / Real.log (N : ℝ) ≤
        (2511 / 1000 : ℝ) * X / Real.log (N : ℝ) := by
    gcongr
  exact hscaled.trans hfinal

private lemma scales_error {N : ℕ} (hL : (10 : ℝ)^6 ≤ Real.log (N : ℝ)) :
    (levelQ N : ℝ) + 2 * (levelQ N : ℝ)^2 + 2 + Real.sqrt (N : ℝ) * (1 + 2 * (levelQ N : ℝ)^2) ≤
      (N : ℝ) ^ (9 / 10 : ℝ) := by
  let w := u N
  have hw : 6 ≤ w := u_ge_six hL
  have hw1 : 1 ≤ w := by linarith
  have hQ19 : (levelQ N : ℝ) ≤ w^19 := by
    dsimp only [levelQ]
    change (⌊(N : ℝ) ^ (19 / 100 : ℝ)⌋₊ : ℝ) ≤ (u N)^19
    rw [u_pow19_eq]
    exact Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hQ38 : (levelQ N : ℝ)^2 ≤ w^38 := by
    have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) hQ19 2
    have hpow : (w^19)^2 = w^38 := by ring
    linarith
  have hX : Real.sqrt (N : ℝ) = w^50 := u_pow50_eq.symm
  have hE : (N : ℝ) ^ (9 / 10 : ℝ) = w^90 := by
    dsimp [w, u]
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    norm_num
  have hw2 : 8 ≤ w^2 := (by norm_num : (8 : ℝ) ≤ 6^2).trans (pow_le_pow_left₀ (by norm_num) hw 2)
  have hbig : 8 * w^88 ≤ w^90 := by
    have hmul := mul_le_mul_of_nonneg_right hw2 (by positivity : 0 ≤ w^88)
    linarith [show w^2 * w^88 = w^90 by ring]
  have h1 : 1 ≤ w^88 := one_le_pow₀ hw1
  have h19 : w^19 ≤ w^88 := pow_le_pow_right₀ hw1 (by decide)
  have h38 : w^38 ≤ w^88 := pow_le_pow_right₀ hw1 (by decide)
  have h50 : w^50 ≤ w^88 := pow_le_pow_right₀ hw1 (by decide)
  have hmul := mul_le_mul_of_nonneg_left hQ38 (by positivity : 0 ≤ w^50)
  have hw88eq : w^50 * w^38 = w^88 := by ring
  have hexp : w^50 * (1 + 2 * (levelQ N : ℝ)^2) = w^50 + 2 * (w^50 * (levelQ N : ℝ)^2) := by ring
  rw [hX, hE]
  linarith only [h1, h19, h38, h50, hQ19, hQ38, hmul, hbig, hw88eq, hexp]

private lemma coverage {N d : ℕ} (hd : 40 ≤ d) :
    (sources N d).card ≤ levelQ N + 1 + (2 * (levelQ N)^2 + 1) +
      ∑ r ∈ rows N, (fiber N d r).card := by
  classical
  let Q := levelQ N
  let A := range (Q + 1)
  let B := (range (2 * Q^2 + 1)).image (fun k => N - k)
  let C := (rows N).biUnion fun r => (fiber N d r).image (fun q => N - r * q)
  have sub : sources N d ⊆ (A ∪ B) ∪ C := by
    intro p hp
    obtain ⟨_, hp, r, q, hr, hq, hrq, heq, hclose⟩ := mem_filter.mp hp
    by_cases hpQ : p ≤ Q
    · exact mem_union_left _ (mem_union_left _ (mem_range.mpr (by omega)))
    have hdelta : q - r ≤ r / d := by
      apply (Nat.le_div_iff_mul_le (by omega : 0 < d)).2
      rw [Nat.sub_mul]
      have hmul : q * d ≤ r * d + r := by
        simpa only [Nat.add_mul, Nat.one_mul, Nat.mul_comm d] using hclose
      omega
    have hq2 : q ≤ 2 * r := by
      have := Nat.div_le_self r d
      omega
    have hN : r * q ≤ N := by omega
    have hsub : N - r * q = p := by omega
    by_cases hrQ : r ≤ Q
    · apply mem_union_left _ (mem_union_right _ ?_)
      apply mem_image.mpr
      refine ⟨r * q, mem_range.mpr ?_, hsub⟩
      have hmul := Nat.mul_le_mul hrQ (Nat.le_trans hq2 (Nat.mul_le_mul_left 2 hrQ))
      change r * q < 2 * Q^2 + 1
      nlinarith only [hmul]
    have hrsq : (r : ℝ)^2 ≤ N := by
      exact_mod_cast (show r^2 ≤ N by
        calc r^2 = r * r := sq _
             _ ≤ r * q := Nat.mul_le_mul_left _ hrq
             _ ≤ N := hN)
    have hrX : r ≤ ⌊Real.sqrt (N : ℝ)⌋₊ :=
      (Nat.le_floor_iff (Real.sqrt_nonneg _)).2
        ((Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)).2 hrsq)
    have hrow : r ∈ rows N :=
      mem_filter.mpr ⟨mem_Icc.mpr ⟨hr.two_le, hrX⟩, hr, by omega⟩
    apply mem_union_right _
    apply mem_biUnion.mpr
    refine ⟨r, hrow, mem_image.mpr ⟨q, ?_, hsub⟩⟩
    apply mem_filter.mpr
    refine ⟨mem_Ioc.mpr ⟨by have := hr.pos; omega, ?_⟩, hq, by omega, hsub ▸ hp, by omega, hN⟩
    have h := hdelta.trans (Nat.div_le_div_right (c := d) hrX)
    dsimp only [width]
    have := hr.pos
    omega
  have hC : C.card ≤ ∑ r ∈ rows N, (fiber N d r).card :=
    (Finset.card_biUnion_le).trans (Finset.sum_le_sum fun _ _ => Finset.card_image_le)
  have hB : B.card ≤ 2 * Q^2 + 1 := by
    simpa only [Finset.card_range] using
      (Finset.card_image_le (s := range (2 * Q^2 + 1)) (f := fun k => N - k))
  have hA : A.card = Q + 1 := Finset.card_range _
  calc (sources N d).card
      ≤ ((A ∪ B) ∪ C).card := card_le_card sub
    _ ≤ (A ∪ B).card + C.card := card_union_le _ _
    _ ≤ (A.card + B.card) + C.card := by gcongr; exact card_union_le _ _
    _ ≤ _ := by rw [hA]; dsimp only [Q] at *; omega

private lemma combine {N d : ℕ} (hL : (10 : ℝ)^6 ≤ Real.log (N : ℝ))
    (he : Even N) (hd : 40 ≤ d) :
    ((sources N d).card : ℝ) ≤
      700 * sing N * (N : ℝ) / ((d : ℝ) * (Real.log (N : ℝ))^3) + (N : ℝ) ^ (9 / 10 : ℝ) := by
  let X := Real.sqrt (N : ℝ)
  let L := Real.log (N : ℝ)
  let S := sing N
  let Q : ℝ := levelQ N
  let D := den N
  let A := X / (d : ℝ) * (278 * S / L^2)
  let E := 1 + 2 * Q^2
  have hX : 0 ≤ X := Real.sqrt_nonneg _
  have hd0 : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hLpos : 0 < L := by dsimp [L]; linarith
  have hS : 0 ≤ S := sing_nonneg N
  have hQ2 : 2 ≤ levelQ N := levelQ_ge_two hL
  have hQ1 : 1 ≤ levelQ N := by omega
  have hD : 1 ≤ D := den_ge_one (even_iff_two_dvd.mp he) hQ1
  have hDp : 0 < D := by linarith
  have hDen : L^2 ≤ 278 * S * D := den_log hL he
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hwidth : (width N d : ℝ) ≤ X / (d : ℝ) + 1 := by
    simp only [width, Nat.cast_add, Nat.cast_one]
    gcongr
    rw [le_div_iff₀ hd0, ← Nat.cast_mul]
    exact (Nat.cast_le.mpr (Nat.div_mul_le_self _ _)).trans (Nat.floor_le hX)
  have hcoef : 1 ≤ (278 * S / L^2) * D := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < L^2), one_mul]
    exact hDen
  have hrows : ∀ r ∈ rows N, ((fiber N d r).card : ℝ) ≤ A + E := by
    intro r hr
    have hrmem := Finset.mem_filter.mp hr
    have hrb := RatioSieve.row_bound N r (levelQ N) (levelQ N) (r - 1) (width N d)
      (even_iff_two_dvd.mp he) hrmem.2.1 hrmem.2.2 hQ1 (fiber N d r)
      (fun _ hq => (Finset.mem_filter.mp hq).1)
      (fun _ hq => (Finset.mem_filter.mp hq).2)
    apply le_of_mul_le_mul_right (a := D) _ hDp
    have hmain := mul_le_mul_of_nonneg_left hcoef (a := X / (d : ℝ)) (by positivity)
    have herr := mul_le_mul_of_nonneg_left hD (a := E) hE
    simp only [mul_one] at hmain herr
    change ((fiber N d r).card : ℝ) * D ≤ (width N d : ℝ) + 2 * Q^2 at hrb
    change ((fiber N d r).card : ℝ) * D ≤ (X / (d : ℝ) * (278 * S / L^2) + E) * D
    rw [add_mul, mul_assoc]
    have hEdef : 1 + 2 * Q^2 = E := rfl
    linarith only [hrb, hwidth, hmain, herr, hEdef]
  have hsum := Finset.sum_le_sum hrows
  rw [Finset.sum_const, nsmul_eq_mul, mul_add] at hsum
  have hprime : ((rows N).card : ℝ) ≤ (2511 / 1000 : ℝ) * X / L := rows_le_rs hL
  have htriv : ((rows N).card : ℝ) ≤ X := rows_le_sqrt N
  have hsum' := hsum.trans (add_le_add (mul_le_mul_of_nonneg_right hprime hA)
    (mul_le_mul_of_nonneg_right htriv hE))
  have hcov : ((sources N d).card : ℝ) ≤ Q + 1 + (2 * Q^2 + 1) +
      ∑ r ∈ rows N, ((fiber N d r).card : ℝ) := by
    dsimp only [Q]
    exact_mod_cast coverage (N := N) hd
  have hmain : (2511 / 1000 : ℝ) * X / L * A =
      (698058 / 1000 : ℝ) * S * (N : ℝ) / ((d : ℝ) * L^3) := by
    have hx2 : X^2 = (N : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
    dsimp only [A]
    rw [← hx2]
    ring
  have herr : Q + 2 * Q^2 + 2 + X * E ≤ (N : ℝ) ^ (9 / 10 : ℝ) := scales_error hL
  have hconst : (698058 / 1000 : ℝ) * S * (N : ℝ) / ((d : ℝ) * L^3) ≤
      700 * S * (N : ℝ) / ((d : ℝ) * L^3) := by
    gcongr
    norm_num
  change ((sources N d).card : ℝ) ≤ 700 * S * (N : ℝ) / ((d : ℝ) * L^3) + (N : ℝ) ^ (9 / 10 : ℝ)
  linarith only [hcov, hsum', hmain, herr, hconst]

end

end SchoenfeldVariableWindow

theorem Conjectures.Goldbach.AlpogeLiuChenVariableWindowSchoenfeldCoefficient : (by
  classical
  exact
    ∀ (N d : ℕ), (10 : ℝ)^6 ≤ Real.log (N : ℝ) → Even N → 40 ≤ d →
      let S := ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2)
      let bad := (Finset.Ico 2 N).filter fun p =>
        p.Prime ∧ ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ r ≤ q ∧ p+r*q = N ∧ d*q ≤ (d+1)*r
      (bad.card : ℝ) ≤ 700*S*(N : ℝ)/((d : ℝ)*(Real.log (N : ℝ))^3) +
        (N : ℝ)^(9/10 : ℝ)) := by
  classical
  intro N d hL he hd
  dsimp only
  have hbad :
      ((Finset.Ico 2 N).filter fun p =>
        p.Prime ∧ ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ r ≤ q ∧ p+r*q = N ∧ d*q ≤ (d+1)*r) =
      SchoenfeldVariableWindow.sources N d := by
    ext p
    simp only [SchoenfeldVariableWindow.sources, Finset.mem_filter]
  rw [hbad]
  exact SchoenfeldVariableWindow.combine hL he hd
