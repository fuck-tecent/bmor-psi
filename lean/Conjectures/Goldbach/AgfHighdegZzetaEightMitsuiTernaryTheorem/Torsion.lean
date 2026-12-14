import Conjectures.Goldbach.AgfHighdegZzetaEightMitsuiTernaryTheorem.Torus

/- Adapted for conductor eight from Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.Torsion (Apache-2.0). -/

/- Finite grids of additive characters. -/
open NumberField
open scoped Classical
noncomputable section
namespace CMGold

variable {K : Type} [Field K] [NumberField K]

def gridFr {P : ℕ} [NeZero P] (v : Idx K → ZMod P) : Fr K :=
  frOfBasis fun i => ZMod.toAddCircle (v i)

theorem gridFr_basis {P : ℕ} [NeZero P] (v : Idx K → ZMod P) (i : Idx K) :
    gridFr v (RingOfIntegers.basis K i) = ZMod.toAddCircle (v i) :=
  frOfBasis_apply _ _

theorem gridFr_injective (K : Type) [Field K] [NumberField K] (P : ℕ) [NeZero P] :
    Function.Injective (gridFr (K := K) (P := P)) := by
  intro f g h
  funext i
  apply (ZMod.toAddCircle_injective P)
  rw [← gridFr_basis f, ← gridFr_basis g, h]

/-- The finite grid of characters of period dividing a positive integer.
Period zero is excluded. -/
def tors (K : Type) [Field K] [NumberField K] (P : ℕ) : Finset (Fr K) :=
  if h : 0 < P then
    letI : NeZero P := ⟨h.ne'⟩
    Finset.univ.image (gridFr (K := K) (P := P))
  else ∅

theorem mem_tors {P : ℕ} {t : Fr K} (hP : 0 < P) : t ∈ tors K P ↔ P • t = 0 := by
  let : NeZero P := ⟨hP.ne'⟩
  rw [tors, dite_eq_left hP]
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨v, rfl⟩
    apply fr_ext
    intro i
    rw [AddMonoidHom.nsmul_apply, gridFr_basis, ← map_nsmul, nsmul_eq_mul]
    simp
  · intro ht
    have hs (i : Idx K) : ∃ j : ZMod P, ZMod.toAddCircle j = t (RingOfIntegers.basis K i) := by
      have hi : P • t (RingOfIntegers.basis K i) = 0 :=
        DFunLike.congr_fun ht (RingOfIntegers.basis K i)
      obtain ⟨m, _, hm⟩ := (AddCircle.nsmul_eq_zero_iff hP).mp hi
      exact ⟨m, by rw [ZMod.toAddCircle_natCast]; simpa only [mul_one] using hm⟩
    choose v hv using hs
    exact ⟨v, fr_ext fun i => (gridFr_basis v i).trans (hv i)⟩

theorem card_tors (K : Type) [Field K] [NumberField K] {P : ℕ} (hP : 0 < P) :
    (tors K P).card = P ^ deg K := by
  let : NeZero P := ⟨hP.ne'⟩
  rw [tors, dite_eq_left hP, Finset.card_image_of_injective _ (gridFr_injective K P),
    Finset.card_univ, Fintype.card_fun, ZMod.card]

theorem mem_tors_iff_dvd {P : ℕ} {t : Fr K} (hP : 0 < P) :
    t ∈ tors K P ↔ addOrderOf t ∣ P := by
  rw [mem_tors hP, addOrderOf_dvd_iff_nsmul_eq_zero]

theorem zero_mem_tors (K : Type) [Field K] [NumberField K] {P : ℕ} (hP : 0 < P) :
    (0 : Fr K) ∈ tors K P := (mem_tors hP).mpr (smul_zero _)

theorem add_mem_tors {P : ℕ} {t u : Fr K} (ht : t ∈ tors K P) (hu : u ∈ tors K P) :
    t + u ∈ tors K P := by
  by_cases hP : 0 < P
  · rw [mem_tors hP, smul_add, (mem_tors hP).mp ht, (mem_tors hP).mp hu, add_zero]
  · simp [tors, hP] at ht

theorem neg_mem_tors {P : ℕ} {t : Fr K} (ht : t ∈ tors K P) : -t ∈ tors K P := by
  by_cases hP : 0 < P
  · rw [mem_tors hP, smul_neg, (mem_tors hP).mp ht, neg_zero]
  · simp [tors, hP] at ht

theorem sub_mem_tors {P : ℕ} {t u : Fr K} (ht : t ∈ tors K P) (hu : u ∈ tors K P) :
    t - u ∈ tors K P := by
  rw [sub_eq_add_neg]
  exact add_mem_tors ht (neg_mem_tors hu)

theorem exists_round_fr {q : ℕ} (hq : 0 < q) (t : Fr K) :
    ∃ r : Fr K, 0 < addOrderOf r ∧ addOrderOf r ≤ q ∧ width (t - r) ≤ width (q • t) / q := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  let v : Idx K → AddCircle (1 : ℝ) := fun i => ((liftFr (q • t) i / q : ℝ) : AddCircle (1 : ℝ))
  let u := frOfBasis v
  have he : q • u = q • t := by
    apply fr_ext
    intro i
    rw [AddMonoidHom.nsmul_apply, show u = frOfBasis v from rfl, frOfBasis_apply]
    dsimp only [v]
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ hq'.ne', liftFr_coe]
  have hd : addOrderOf (t - u) ∣ q :=
    addOrderOf_dvd_iff_nsmul_eq_zero.mpr (by rw [smul_sub, he, sub_self])
  refine ⟨t - u, Nat.pos_of_dvd_of_pos hd hq, Nat.le_of_dvd hq hd, ?_⟩
  rw [sub_sub_cancel]
  apply (width_le_iff (div_nonneg (width_nonneg _) hq'.le)).mpr
  intro i
  rw [show u = frOfBasis v from rfl, frOfBasis_apply]
  have hi : |liftFr (q • t) i / q| ≤ width (q • t) / q := by
    rw [abs_div, abs_liftFr, abs_of_pos hq']
    exact div_le_div_of_nonneg_right (norm_fr_basis_le_width _ i) hq'.le
  have hh : |liftFr (q • t) i / q| ≤ |(1 : ℝ)| / 2 := by
    rw [abs_one]
    exact hi.trans ((div_le_self (width_nonneg _) hq1).trans (width_le_half _))
  exact ((AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr hh).le.trans hi

theorem major_of_width_nsmul_le {q Q X : ℕ} {t : Fr K} (hq : 0 < q) (hqQ : q ≤ Q)
    (hw : width (q • t) ≤ (Q : ℝ) / X) : major Q X t := by
  obtain ⟨r, h₁, h₂, h₃⟩ := exists_round_fr hq t
  exact ⟨r, h₁, h₂.trans hqQ,
    h₃.trans ((div_le_self (width_nonneg _) (by exact_mod_cast hq)).trans hw)⟩

end CMGold
end
