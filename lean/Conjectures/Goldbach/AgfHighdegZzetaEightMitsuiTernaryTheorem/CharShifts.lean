import Conjectures.Goldbach.AgfHighdegZzetaEightMitsuiTernaryTheorem.QCharBasic
import Conjectures.Goldbach.AgfHighdegZzetaEightMitsuiTernaryTheorem.Coordinates

/- Adapted for conductor eight from Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.CharShifts (Apache-2.0). -/

open NumberField
open scoped Classical
noncomputable section
namespace CMGold

variable {K : Type} [Field K] [NumberField K]

/-- A rational multiple of the modulus gives coordinate bounds for a
complete system of representatives, by reducing each integral coordinate. -/
lemma exists_qRep_le {d : 𝓞 K} {k : ℕ} (hk : 0 < k) (hdk : d ∣ (k : 𝓞 K))
    (a : QMod d) : ∃ x : 𝓞 K, qModMk d x = a ∧ ht x ≤ (k : ℝ) := by
  obtain ⟨x,rfl⟩ := qModMk_surjective d a
  let y := (RingOfIntegers.basis K).equivFun.symm (fun i => coord x i / (k : ℤ))
  have hy (i : Idx K) : coord y i = coord x i / (k : ℤ) := by
    rw [coord, ← Module.Basis.equivFun_apply]
    exact congrFun ((RingOfIntegers.basis K).equivFun.apply_symm_apply _) i
  refine ⟨x - (k : ℤ) • y, qModMk_eq_iff.mpr ?_, ?_⟩
  · rw [sub_right_comm, sub_self, zero_sub, zsmul_eq_mul, Int.cast_natCast]
    exact dvd_neg.mpr (dvd_mul_of_dvd_left hdk _)
  · rw [ht_le_iff (by positivity)]
    intro i
    have hmod : coord x i - (k : ℤ) * (coord x i / (k : ℤ)) = coord x i % (k : ℤ) := by
      linarith [Int.mul_ediv_add_emod (coord x i) (k : ℤ)]
    rw [coord_sub, coord_zsmul, hy, hmod]
    have hk' : (0 : ℤ) < (k : ℤ) := by exact_mod_cast hk
    have h0 := Int.emod_nonneg (coord x i) hk'.ne'
    have h1 := Int.emod_lt_of_pos (coord x i) hk'
    rw [abs_of_nonneg (by exact_mod_cast h0)]
    exact_mod_cast h1.le

lemma dvd_natCast_nrm (d : 𝓞 K) : d ∣ (nrm d : 𝓞 K) := by
  rw [← absNorm_spanI, ← Ideal.mem_span_singleton]
  exact Ideal.absNorm_mem (spanI d)

/-- Representatives of height at most the modulus norm. -/
def qRep {d : 𝓞 K} (hd : d ≠ 0) (a : QMod d) : 𝓞 K :=
  (exists_qRep_le (Nat.pos_of_ne_zero (mt nrm_eq_zero.mp hd)) (dvd_natCast_nrm d) a).choose

lemma qModMk_qRep {d : 𝓞 K} (hd : d ≠ 0) (a : QMod d) : qModMk d (qRep hd a) = a :=
  (exists_qRep_le (Nat.pos_of_ne_zero (mt nrm_eq_zero.mp hd)) (dvd_natCast_nrm d) a).choose_spec.1

lemma ht_qRep_le {d : 𝓞 K} (hd : d ≠ 0) (a : QMod d) : ht (qRep hd a) ≤ (nrm d : ℝ) :=
  (exists_qRep_le (Nat.pos_of_ne_zero (mt nrm_eq_zero.mp hd)) (dvd_natCast_nrm d) a).choose_spec.2

/-- For a rational modulus, reduce coordinates by the modulus itself. -/
def qRepNat (K : Type) [Field K] [NumberField K] {k : ℕ} (hk : 0 < k)
    (a : QMod (k : 𝓞 K)) : 𝓞 K :=
  (exists_qRep_le hk (dvd_refl (k : 𝓞 K)) a).choose

lemma qModMk_qRepNat (K : Type) [Field K] [NumberField K] {k : ℕ} (hk : 0 < k)
    (a : QMod (k : 𝓞 K)) : qModMk (k : 𝓞 K) (qRepNat K hk a) = a :=
  (exists_qRep_le hk (dvd_refl (k : 𝓞 K)) a).choose_spec.1

lemma ht_qRepNat_le (K : Type) [Field K] [NumberField K] {k : ℕ} (hk : 0 < k)
    (a : QMod (k : 𝓞 K)) : ht (qRepNat K hk a) ≤ (k : ℝ) :=
  (exists_qRep_le hk (dvd_refl (k : 𝓞 K)) a).choose_spec.2

/-- The character sum vanishes on every complete translated residue system. -/
lemma sum_qCharEval_add_qRep {d : 𝓞 K} (hd : d ≠ 0) [Fintype (QMod d)] {χ : QChar d}
    (hχ : χ ≠ 1) (x : 𝓞 K) : ∑ a : QMod d, qCharEval χ (x + qRep hd a) = 0 := by
  simp only [qCharEval, map_add, qModMk_qRep]
  exact (Equiv.sum_comp (Equiv.addLeft (qModMk d x)) χ).trans (sum_qChar_apply_eq_zero_of_ne_one hχ)

omit [NumberField K] in
lemma qModMk_mul_add_rep {d : 𝓞 K} {rep : QMod d → 𝓞 K}
    (hrep : ∀ a, qModMk d (rep a) = a) (a : QMod d) (y : 𝓞 K) :
    qModMk d (d * y + rep a) = a := by
  rw [map_add, qModMk_eq_zero_iff.mpr (dvd_mul_right d y), zero_add, hrep]

/-- Unique expression as the sum of a multiple of a nonzero modulus and
a chosen representative of its residue class. -/
def qFiberEquiv {d : 𝓞 K} (hd : d ≠ 0) (rep : QMod d → 𝓞 K)
    (hrep : ∀ a, qModMk d (rep a) = a) : QMod d × 𝓞 K ≃ 𝓞 K :=
  Equiv.ofBijective (fun p => d * p.2 + rep p.1) (by
    constructor
    · rintro ⟨a,y⟩ ⟨b,z⟩ h
      change d * y + rep a = d * z + rep b at h
      have h' := congrArg (qModMk d) h
      rw [qModMk_mul_add_rep hrep, qModMk_mul_add_rep hrep] at h'
      subst b
      exact Prod.ext rfl (mul_left_cancel₀ hd (add_right_cancel h))
    · intro x
      have h : d ∣ x - rep (qModMk d x) := qModMk_eq_iff.mp (hrep _).symm
      obtain ⟨y, hy⟩ := h
      exact ⟨(qModMk d x, y), (sub_eq_iff_eq_add.mp hy).symm⟩)

omit [NumberField K] in
lemma qFiberEquiv_apply {d : 𝓞 K} (hd : d ≠ 0) (rep : QMod d → 𝓞 K)
    (hrep : ∀ a, qModMk d (rep a) = a) (a : QMod d) (y : 𝓞 K) :
    qFiberEquiv hd rep hrep (a,y) = d * y + rep a := rfl

omit [NumberField K] in
/-- Split a finitely supported sum into residue classes, with any choice of lifts. -/
theorem finsum_qMod {d : 𝓞 K} (hd : d ≠ 0) [Fintype (QMod d)] (rep : QMod d → 𝓞 K)
    (hrep : ∀ a, qModMk d (rep a) = a) {M : Type*} [AddCommMonoid M]
    (F : 𝓞 K → M) (hF : (Function.support F).Finite) :
    ∑ᶠ x : 𝓞 K, F x = ∑ a : QMod d, ∑ᶠ y : 𝓞 K, F (d*y + rep a) := by
  let e := qFiberEquiv hd rep hrep
  have hT : (Function.support (F ∘ e)).Finite := hF.preimage e.injective.injOn
  let T := (hT.image Prod.snd).toFinset
  have hmem (p : QMod d × 𝓞 K) (hp : F (e p) ≠ 0) : p.2 ∈ T :=
    Set.Finite.mem_toFinset _ |>.mpr ⟨p, hp, rfl⟩
  rw [← finsum_comp_equiv e (f := F)]
  have hsub : Function.support (fun p => F (e p)) ⊆
      ↑((Finset.univ : Finset (QMod d)) ×ˢ T) := by
    intro p hp
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _, hmem p hp⟩
  rw [finsum_eq_sum_of_support_subset _ hsub, Finset.sum_product]
  refine Finset.sum_congr rfl fun a _ => ?_
  exact (finsum_eq_sum_of_support_subset _ (s := T) fun y hy => hmem (a,y) hy).symm

private lemma qWeightedDifference {α : Type} (A F G : α → ℂ)
    (hA : ∀ x, ‖A x‖ ≤ 1) (hF : Function.HasFiniteSupport F) (hG : Function.HasFiniteSupport G) :
    ‖(∑ᶠ x, A x * F x) - (∑ᶠ x, A x * G x)‖ ≤ ∑ᶠ x, ‖F x - G x‖ := by
  have hAF : Function.HasFiniteSupport (fun x => A x * F x) := hF.mul_right A
  have hAG : Function.HasFiniteSupport (fun x => A x * G x) := hG.mul_right A
  have hD : (Function.support (fun x => F x - G x)).Finite := hF.sub hG
  have hnum : Function.support (fun x => A x * (F x - G x)) ⊆ ↑hD.toFinset := by
    intro x hx
    exact hD.mem_toFinset.mpr (right_ne_zero_of_mul hx)
  have hden : Function.support (fun x => ‖F x - G x‖) ⊆ ↑hD.toFinset := by
    intro x hx
    exact hD.mem_toFinset.mpr (norm_ne_zero_iff.mp hx)
  rw [← finsum_sub_distrib hAF hAG]
  simp_rw [← mul_sub]
  rw [finsum_eq_sum_of_support_subset _ hnum, finsum_eq_sum_of_support_subset _ hden]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hA x)

private lemma qChar_shift_error {d : 𝓞 K} (hd : d ≠ 0) [Fintype (QMod d)]
    (χ : QChar d) (F : 𝓞 K → ℂ) (hF : (Function.support F).Finite)
    {L : ℝ} (hL : ∀ t : 𝓞 K, ht t ≤ (nrm d : ℝ) → ∑ᶠ x, ‖F (x+t) - F x‖ ≤ L) :
    ‖(nrm d : ℂ) * (∑ᶠ x, qCharEval χ x * F x) - (∑ u : QMod d, χ u) * ∑ᶠ x, F x‖ ≤
      (nrm d : ℝ) * L := by
  let S := ∑ᶠ x, qCharEval χ x * F x
  let V (u : QMod d) := ∑ᶠ x, qCharEval χ (x + qRep hd u) * F x
  have hV : ∑ u, V u = (∑ u : QMod d, χ u) * ∑ᶠ x, F x := by
    have hfin (u : QMod d) : Function.HasFiniteSupport
        (fun x => qCharEval χ (x + qRep hd u) * F x) :=
      Function.HasFiniteSupport.mul_right (fun x => qCharEval χ (x + qRep hd u)) hF
    unfold V
    rw [sum_finsum_comm _ _ (fun u _ => hfin u), mul_finsum]
    refine finsum_congr (fun x => ?_)
    rw [← Finset.sum_mul]
    apply congrArg (· * F x)
    simp only [qCharEval, map_add, qModMk_qRep]
    exact Equiv.sum_comp (Equiv.addLeft (qModMk d x)) χ
  have hD (u : QMod d) : ‖S - V u‖ ≤ L := by
    let t := qRep hd u
    have hFt : Function.HasFiniteSupport (fun x => F (x+t)) :=
      Function.HasFiniteSupport.comp_of_injective (Equiv.addRight t).injective hF
    unfold S
    rw [← finsum_comp_equiv (Equiv.addRight t)]
    exact (qWeightedDifference (fun x => qCharEval χ (x+t)) (fun x => F (x+t)) F
      (fun x => norm_qCharEval_le_one hd χ (x+t)) hFt hF).trans (hL t (ht_qRep_le hd u))
  have htot : ‖∑ u, (S - V u)‖ ≤ (nrm d : ℝ) * L := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _u : QMod d, L := Finset.sum_le_sum fun u _ => hD u
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, card_qMod hd, nsmul_eq_mul]
  rw [Finset.sum_sub_distrib, hV, Finset.sum_const, Finset.card_univ, card_qMod hd,
    nsmul_eq_mul] at htot
  exact htot

/-- Cancellation of a nonprincipal finite character reduces the weighted
sum to a bound for first differences over bounded translations. -/
theorem norm_finsum_qCharEval_mul_le {d : 𝓞 K} (hd : d ≠ 0)
    {χ : QChar d} (hχ : χ ≠ 1) (F : 𝓞 K → ℂ) (hF : (Function.support F).Finite)
    {L : ℝ} (hL : ∀ t : 𝓞 K, ht t ≤ (nrm d : ℝ) → ∑ᶠ x, ‖F (x+t) - F x‖ ≤ L) :
    ‖∑ᶠ x, qCharEval χ x * F x‖ ≤ L := by
  let _ : Fintype (QMod d) := fintypeQMod hd
  have h := qChar_shift_error hd χ F hF hL
  rw [sum_qChar_apply_eq_zero_of_ne_one hχ, zero_mul, sub_zero, norm_mul,
    Complex.norm_natCast] at h
  exact le_of_mul_le_mul_left h
    (by exact_mod_cast Nat.pos_of_ne_zero (mt nrm_eq_zero.mp hd))

/-- For any finite character, the translated average contributes at most the
norm of the unweighted sum. -/
theorem norm_finsum_qCharEval_mul_le_add {d : 𝓞 K} (hd : d ≠ 0)
    (χ : QChar d) (F : 𝓞 K → ℂ) (hF : (Function.support F).Finite)
    {L : ℝ} (hL : ∀ t : 𝓞 K, ht t ≤ (nrm d : ℝ) → ∑ᶠ x, ‖F (x+t) - F x‖ ≤ L) :
    ‖∑ᶠ x, qCharEval χ x * F x‖ ≤ ‖∑ᶠ x, F x‖ + L := by
  let _ : Fintype (QMod d) := fintypeQMod hd
  have hsum : ‖∑ u : QMod d, χ u‖ ≤ (nrm d : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _u : QMod d, (1 : ℝ) := Finset.sum_le_sum fun u _ => norm_qChar_le_one hd χ u
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, card_qMod hd, nsmul_eq_mul, mul_one]
  have h := qChar_shift_error hd χ F hF hL
  have hmain := norm_le_norm_sub_add ((nrm d : ℂ) * (∑ᶠ x, qCharEval χ x * F x))
    ((∑ u : QMod d, χ u) * ∑ᶠ x, F x)
  rw [norm_mul, Complex.norm_natCast, norm_mul (∑ u : QMod d, χ u)] at hmain
  apply le_of_mul_le_mul_left _ (by exact_mod_cast Nat.pos_of_ne_zero (mt nrm_eq_zero.mp hd) :
    (0 : ℝ) < nrm d)
  rw [mul_add, add_comm]
  exact hmain.trans (add_le_add h (mul_le_mul_of_nonneg_right hsum (norm_nonneg _)))

/-- Comparison of a sum over the full lattice with a sum over a sublattice.
Any system of representatives with the stated difference bound suffices. -/
theorem norm_finsum_sub_nrm_mul_le {a : 𝓞 K} (ha : a ≠ 0)
    (rep : QMod a → 𝓞 K) (hrep : ∀ u, qModMk a (rep u) = u)
    (F : 𝓞 K → ℂ) (hF : (Function.support F).Finite)
    {L : ℝ} (hL : ∀ u : QMod a, ∑ᶠ y, ‖F (a*y + rep u) - F (a*y)‖ ≤ L) :
    ‖(∑ᶠ x, F x) - (nrm a : ℂ) * ∑ᶠ y, F (a*y)‖ ≤ (nrm a : ℝ) * L := by
  let _ : Fintype (QMod a) := fintypeQMod ha
  have hmain : (nrm a : ℂ) * ∑ᶠ y, F (a*y) = ∑ _u : QMod a, ∑ᶠ y, F (a*y) := by
    rw [Finset.sum_const, Finset.card_univ, card_qMod ha, nsmul_eq_mul]
  rw [finsum_qMod ha rep hrep F hF, hmain, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _u : QMod a, L := by
      refine Finset.sum_le_sum fun u _ => ?_
      have hmul : Function.Injective (fun y => a*y) := fun _ _ h => mul_left_cancel₀ ha h
      have htrans : Function.Injective (fun y => a*y + rep u) :=
        fun _ _ h => hmul (add_right_cancel h)
      have h := qWeightedDifference (fun _ => (1 : ℂ)) (fun y => F (a*y + rep u)) (fun y => F (a*y))
        (fun _ => norm_one.le) (Function.HasFiniteSupport.comp_of_injective htrans hF)
        (Function.HasFiniteSupport.comp_of_injective hmul hF)
      simpa only [one_mul] using h.trans (hL u)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, card_qMod ha, nsmul_eq_mul]

end CMGold
end
