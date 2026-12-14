import Mathlib

noncomputable section
open Finset Polynomial UniqueFactorizationMonoid
open scoped Classical

namespace FqtShort

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

def low (F : Type) [Field F] [Fintype F] [DecidableEq F] (n : ℕ) : Finset F[X] :=
  univ.image fun c : Fin n → F => ∑ i : Fin n, C (c i) * X ^ i.val

def mon (F : Type) [Field F] [Fintype F] [DecidableEq F] (n : ℕ) : Finset F[X] :=
  (low F n).image fun f => X ^ n + f

def upto (F : Type) [Field F] [Fintype F] [DecidableEq F] (n : ℕ) : Finset F[X] :=
  (range (n + 1)).biUnion (mon F)

def sel (s : Finset F[X]) (p : F[X] → Prop) :=
  @Finset.filter _ p (fun x => Classical.propDecidable (p x)) s

theorem mem_sel {s : Finset F[X]} {p : F[X] → Prop} {f : F[X]} :
    f ∈ sel s p ↔ f ∈ s ∧ p f := mem_filter

theorem low_eq (n : ℕ) : low F n = univ.image (fun c : Fin n → F =>
    ((degreeLTEquiv F n).symm c : F[X])) := by
  unfold low
  simp only [C_mul_X_pow_eq_monomial]
  rfl

theorem mem_low {f : F[X]} {n : ℕ} : f ∈ low F n ↔ f.degree < n := by
  rw [low_eq, mem_image]
  constructor
  · rintro ⟨c, _, rfl⟩
    exact mem_degreeLT.mp ((degreeLTEquiv F n).symm c).property
  · intro hf
    refine ⟨degreeLTEquiv F n ⟨f, mem_degreeLT.mpr hf⟩, mem_univ _, ?_⟩
    rw [LinearEquiv.symm_apply_apply]

theorem card_low (n : ℕ) : (low F n).card = Fintype.card F ^ n := by
  rw [low_eq, card_image_of_injective]
  · simp [Fintype.card_fun]
  · exact Subtype.val_injective.comp (degreeLTEquiv F n).symm.injective

theorem mem_mon {f : F[X]} {n : ℕ} : f ∈ mon F n ↔ f.Monic ∧ f.natDegree = n := by
  rw [mon, mem_image]
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact ((monicEquivDegreeLT (R := F) n).symm ⟨g, mem_degreeLT.mpr (mem_low.mp hg)⟩).property
  · intro hf
    let g := monicEquivDegreeLT (R := F) n ⟨f, hf⟩
    exact ⟨g.val, mem_low.mpr (mem_degreeLT.mp g.property),
      congrArg Subtype.val ((monicEquivDegreeLT (R := F) n).symm_apply_apply ⟨f, hf⟩)⟩

theorem card_mon (n : ℕ) : (mon F n).card = Fintype.card F ^ n := by
  rw [mon, card_image_of_injective _ (fun _ _ => add_left_cancel), card_low]

theorem mem_upto {f : F[X]} {n : ℕ} : f ∈ upto F n ↔ f.Monic ∧ f.natDegree ≤ n := by
  simp [upto, mem_biUnion, mem_mon, and_comm]

theorem sum_upto (w : F[X] → ℝ) (n : ℕ) :
    ∑ f ∈ upto F n, w f = ∑ j ∈ range (n + 1), ∑ f ∈ mon F j, w f := by
  apply sum_biUnion
  intro i _ j _ hij
  exact disjoint_left.mpr fun _ hi hj => hij ((mem_mon.mp hi).2.symm.trans (mem_mon.mp hj).2)

theorem mul_mem_mon {p g : F[X]} (hp : p.Monic) (n : ℕ) :
    p * g ∈ mon F (n + p.natDegree) ↔ g ∈ mon F n := by
  rw [mem_mon, mem_mon]
  constructor
  · rintro ⟨hm, hd⟩
    have hg := Monic.of_mul_monic_left hp hm
    rw [natDegree_mul hp.ne_zero hg.ne_zero] at hd
    exact ⟨hg, by omega⟩
  · rintro ⟨hg, hd⟩
    exact ⟨hp.mul hg, by rw [natDegree_mul hp.ne_zero hg.ne_zero, hd, add_comm]⟩

theorem mul_mem_low {p g : F[X]} (hp : p.Monic) (n : ℕ) :
    p * g ∈ low F (n + p.natDegree) ↔ g ∈ low F n := by
  rw [mem_low, mem_low]
  by_cases hg : g = 0
  · simp [hg]
  rw [← natDegree_lt_iff_degree_lt (mul_ne_zero hp.ne_zero hg),
    ← natDegree_lt_iff_degree_lt hg, natDegree_mul hp.ne_zero hg]
  omega

def pr (f : F[X]) := (normalizedFactors f).toFinset

def Good (s : Finset F[X]) : Prop := ∀ p ∈ s, p.Monic ∧ Irreducible p

def rad (s : Finset F[X]) := ∏ p ∈ s, p

theorem mem_pr {f p : F[X]} (hf : f ≠ 0) :
    p ∈ pr f ↔ (p.Monic ∧ Irreducible p) ∧ p ∣ f := by
  rw [pr, Multiset.mem_toFinset, Polynomial.mem_normalizedFactors_iff hf]
  tauto

theorem good_pr (f : F[X]) : Good (pr f) := by
  by_cases hf : f = 0
  · simp [Good, hf, pr]
  exact fun _ hp => ((mem_pr hf).mp hp).1

theorem pr_eq (f : F[X]) : sel ((Icc 1 f.natDegree).biUnion (mon F))
    (fun p => Irreducible p ∧ p ∣ f) = pr f := by
  by_cases hf : f = 0
  · simp [hf, sel, pr]
  ext p
  rw [mem_sel, mem_biUnion, mem_pr hf]
  constructor
  · rintro ⟨⟨n, _, hn⟩, hi, hd⟩
    exact ⟨⟨(mem_mon.mp hn).1, hi⟩, hd⟩
  · rintro ⟨⟨hm, hi⟩, hd⟩
    exact ⟨⟨p.natDegree, mem_Icc.mpr ⟨hm.natDegree_pos_of_not_isUnit hi.not_isUnit,
      natDegree_le_of_dvd hd hf⟩, mem_mon.mpr ⟨hm, rfl⟩⟩, hi, hd⟩

theorem Good.mono {s t : Finset F[X]} (hs : Good s) (ht : t ⊆ s) : Good t :=
  fun p hp => hs p (ht hp)

theorem Good.monic {s : Finset F[X]} (hs : Good s) : (rad s).Monic :=
  monic_prod_of_monic s id fun p hp => (hs p hp).1

theorem Good.degree {s : Finset F[X]} (hs : Good s) :
    (rad s).natDegree = ∑ p ∈ s, p.natDegree :=
  natDegree_prod_of_monic s id fun p hp => (hs p hp).1

theorem Good.factors {s : Finset F[X]} (hs : Good s) : normalizedFactors (rad s) = s.val := by
  change normalizedFactors (s.prod id) = s.val
  rw [← prod_val, normalizedFactors_prod_eq s.val (fun p hp => (hs p hp).2)]
  exact (Multiset.map_congr rfl (fun p hp => (hs p hp).1.normalize_eq_self)).trans
    (Multiset.map_id _)

theorem Good.pr_rad {s : Finset F[X]} (hs : Good s) : pr (rad s) = s := by
  ext p
  simp [pr, hs.factors]

theorem Good.sq {s : Finset F[X]} (hs : Good s) : Squarefree (rad s) := by
  rw [squarefree_iff_nodup_normalizedFactors hs.monic.ne_zero, hs.factors]
  exact s.nodup

theorem rad_pr {f : F[X]} (hm : f.Monic) (hs : Squarefree f) : rad (pr f) = f := by
  change (pr f).prod id = f
  rw [← prod_val, pr, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr
    ((squarefree_iff_nodup_normalizedFactors hm.ne_zero).mp hs),
    prod_normalizedFactors_eq hm.ne_zero, hm.normalize_eq_self]

theorem rad_dvd {f : F[X]} {s : Finset F[X]} (hf : f ≠ 0) (hs : s ⊆ pr f) : rad s ∣ f := by
  have hg := (good_pr f).mono hs
  rw [dvd_iff_normalizedFactors_le_normalizedFactors hg.monic.ne_zero hf, hg.factors,
    Multiset.le_iff_subset s.nodup]
  exact fun _ hp => Multiset.mem_toFinset.mp (hs hp)

theorem pr_mono {f g : F[X]} (hf : f ≠ 0) (hg : g ≠ 0) (hd : g ∣ f) : pr g ⊆ pr f := by
  intro p hp
  obtain ⟨hi, hpg⟩ := (mem_pr hg).mp hp
  exact (mem_pr hf).mpr ⟨hi, hpg.trans hd⟩

theorem split_pr {f : F[X]} (hf : f ≠ 0) (k : ℕ) :
    (k + 1) * (pr f).card ≤
      (k + 1) * (∑ j ∈ Icc 1 k, Fintype.card F ^ j) + f.natDegree := by
  let small := (pr f).filter fun p => p.natDegree ≤ k
  have hsmall : small ⊆ (Icc 1 k).biUnion (mon F) := by
    intro p hp
    obtain ⟨hp, hk⟩ := mem_filter.mp hp
    obtain ⟨hm, hi⟩ := good_pr f p hp
    exact mem_biUnion.mpr ⟨p.natDegree, mem_Icc.mpr
      ⟨hm.natDegree_pos_of_not_isUnit hi.not_isUnit, hk⟩, mem_mon.mpr ⟨hm, rfl⟩⟩
  have hcard : small.card ≤ ∑ j ∈ Icc 1 k, Fintype.card F ^ j := by
    simpa only [card_mon] using (card_le_card hsmall).trans card_biUnion_le
  have hdeg : ∑ p ∈ pr f, p.natDegree ≤ f.natDegree := by
    rw [← (good_pr f).degree]
    exact natDegree_le_of_dvd (rad_dvd hf (Subset.refl _)) hf
  calc
    _ = ∑ _p ∈ pr f, (k + 1) := by simp [mul_comm]
    _ ≤ ∑ p ∈ pr f, ((if p.natDegree ≤ k then k + 1 else 0) + p.natDegree) := by
      exact sum_le_sum fun p _ => by split <;> omega
    _ = (k + 1) * small.card + ∑ p ∈ pr f, p.natDegree := by
      rw [sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul, mul_comm]
    _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_left _ hcard) hdeg

end FqtShort
