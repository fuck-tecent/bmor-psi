import Mathlib
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.CMPart1
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.CMPart2
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.CMPart4

/-
Bundled number-field lattice, character, and Hecke L-function helpers
from Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary in
https://github.com/CGandGameEngineLearner/goldbach-proofs (Apache-2.0).
Modules included: CharIdeal, CharShifts, SmPartial, Dilation, ArchLogs, FejerBase, ArchDirection, ArchModes.
-/

section
-- Bundled module CharIdeal
open NumberField
open scoped Classical
noncomputable section
namespace CMGold

variable {K : Type} [Field K]

lemma isCoprime_spanI_iff (x d : 𝓞 K) : IsCoprime (spanI x) (spanI d) ↔ IsCoprime x d :=
  Ideal.isCoprime_span_singleton_iff x d

variable [NumberField K] [IsPrincipalIdealRing (𝓞 K)]

/-- A finite character multiplied by a compatible archimedean character
is a multiplicative function on ideals. Only the nonzero coordinates of
archimedean points are used. -/
theorem exists_charIdeal {d : 𝓞 K} (hd : d ≠ 0) (χ : QChar d) (ψ : Arch K → ℂ)
    (hnorm : ∀ x : Arch K, (∀ v, x v ≠ 0) → ‖ψ x‖ = 1)
    (hmul : ∀ {x y : Arch K}, (∀ v, x v ≠ 0) → (∀ v, y v ≠ 0) → ψ (x*y) = ψ x * ψ y)
    (hu : ∀ u : (𝓞 K)ˣ, qCharEval χ (u : 𝓞 K) * ψ (emb (u : 𝓞 K)) = 1) :
    ∃ ξ : Ideal (𝓞 K) →*₀ ℂ, (∀ I, ‖ξ I‖ ≤ 1) ∧
      ∀ x : 𝓞 K, x ≠ 0 → ξ (spanI x) = qCharEval χ x * ψ (emb x) := by
  let f : 𝓞 K → ℂ := fun x => qCharEval χ x * ψ (emb x)
  have hfmul {x y : 𝓞 K} (hx : x ≠ 0) (hy : y ≠ 0) : f (x*y) = f x * f y := by
    dsimp only [f]
    rw [qCharEval_mul, emb_mul, hmul (emb_ne_zero hx) (emb_ne_zero hy), mul_mul_mul_comm]
  let g : Ideal (𝓞 K) → ℂ := fun I => if I = 0 then 0 else f (gen I)
  have hdesc (x : 𝓞 K) (hx : x ≠ 0) : g (spanI x) = f x := by
    have hs := mt spanI_eq_zero.mp hx
    have hgen := gen_ne_zero hs
    obtain ⟨u, hu'⟩ := gen_span x
    have hfu : f (u : 𝓞 K) = 1 := hu u
    have h := hfmul hgen u.ne_zero
    rw [hu', hfu, mul_one] at h
    exact (ite_eq_right hs).trans h.symm
  have hg0 : g 0 = 0 := ite_eq_left rfl
  have hg1 : g 1 = 1 := by
    have hs : spanI (1 : 𝓞 K) = 1 := by simp [spanI]
    rw [← hs, hdesc 1 one_ne_zero]
    exact hu 1
  have hgmul (I J : Ideal (𝓞 K)) : g (I * J) = g I * g J := by
    by_cases hi : I = 0
    · rw [hi, zero_mul, hg0, zero_mul]
    by_cases hj : J = 0
    · rw [hj, mul_zero, hg0, mul_zero]
    have hx := gen_ne_zero hi
    have hy := gen_ne_zero hj
    rw [← spanI_gen I, ← spanI_gen J, ← spanI_mul, hdesc _ (mul_ne_zero hx hy),
      hfmul hx hy, hdesc _ hx, hdesc _ hy]
  let ξ : Ideal (𝓞 K) →*₀ ℂ :=
    { toFun := g, map_zero' := hg0, map_one' := hg1, map_mul' := hgmul }
  refine ⟨ξ, ?_, hdesc⟩
  intro I
  change ‖g I‖ ≤ 1
  by_cases hi : I = 0
  · rw [hi, hg0, norm_zero]
    exact zero_le_one
  have hx := gen_ne_zero hi
  rw [← spanI_gen I, hdesc _ hx]
  dsimp only [f]
  rw [norm_mul, hnorm _ (emb_ne_zero hx), mul_one]
  exact norm_qCharEval_le_one hd χ _

end CMGold
end
end

section
-- Bundled module CharShifts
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
end

section
-- Bundled module SmPartial
open NumberField Filter Topology
open scoped Classical
noncomputable section
namespace CMGold

variable {K : Type} [Field K] [NumberField K]

theorem qDirSum_idealOne (K : Type) [Field K] [NumberField K] (N : ℕ) :
    qDirSum (idealOne K) N = ((idealBall K N).card : ℂ) := by
  unfold qDirSum
  calc
    _ = ∑ _ ∈ idealBall K N, (1 : ℂ) :=
      Finset.sum_congr rfl fun _ h => idealOne_apply (mem_idealBall.mp h).1
    _ = _ := by simp

private theorem tri_mul_eq_card {n N : ℕ} (hn : n ≤ N) :
    (N : ℂ) * (tri N n : ℂ) = (((Finset.range N).filter fun k => n ≤ k).card : ℂ) := by
  have he : ((Finset.range N).filter fun k => n ≤ k) = Finset.Ico n N := by
    ext k
    simp [and_comm]
  rw [he, Nat.card_Ico, Nat.cast_sub hn, tri_of_le hn]
  by_cases hN : N = 0
  · have h := Nat.eq_zero_of_le_zero (hn.trans_eq hN)
    simp [hN, h]
  · push_cast
    field_simp

/-- Summing the sharp cutoffs gives the triangular smoothing exactly,
also at the zero endpoint. -/
theorem sm_partial (ξ : Ideal (𝓞 K) →*₀ ℂ) (N : ℕ) :
    (N : ℂ) * smCount ξ N = ∑ n ∈ Finset.range N, qDirSum ξ n := by
  have hf (n : ℕ) (hn : n ∈ Finset.range N) :
      qDirSum ξ n = ∑ I ∈ idealBall K N, if Ideal.absNorm I ≤ n then ξ I else 0 := by
    have hi : (idealBall K N).filter (fun I => Ideal.absNorm I ≤ n) = idealBall K n := by
      ext I
      simp only [Finset.mem_filter, mem_idealBall]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans (Finset.mem_range.mp hn).le⟩, h.2⟩⟩
    rw [← Finset.sum_filter, hi, qDirSum]
  rw [Finset.sum_congr rfl hf, Finset.sum_comm, smCount, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I hI => ?_
  rw [← mul_assoc, tri_mul_eq_card (mem_idealBall.mp hI).2, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul]

theorem smRatio_eq_partial (ξ : Ideal (𝓞 K) →*₀ ℂ) (N : ℕ) :
    smRatio ξ N = (∑ n ∈ Finset.range N, qDirSum ξ n) / (N : ℂ) ^ 2 := by
  rw [smRatio, ← sm_partial]
  by_cases hN : N = 0
  · simp [hN]
  · field_simp

end CMGold
end
end

section
-- Bundled module Dilation
open NumberField Filter Topology
open scoped Classical
noncomputable section
namespace CMGold

variable {K : Type} [Field K] [NumberField K]

variable {ξ : Ideal (𝓞 K) →*₀ ℂ} {δ D : ℝ}

private theorem ball_zero (K : Type) [Field K] [NumberField K] :
    idealBall K 0 = ∅ := by
  refine Finset.eq_empty_iff_forall_notMem.mpr (fun I hI => ?_)
  obtain ⟨hi, hn⟩ := mem_idealBall.mp hI
  exact hi (Ideal.absNorm_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hn))

private theorem partial_linear_bound (hξ : ∀ I, ‖ξ I‖ ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖qDirSum ξ n‖ ≤ C * n := by
  obtain ⟨C, hC⟩ := (tendsto_card_idealBall_div K).bddAbove_range
  refine ⟨max C 0, le_max_right _ _, fun n => ?_⟩
  by_cases hn : n = 0
  · simp [hn, qDirSum, ball_zero]
  have hc : ((idealBall K n).card : ℝ) / n ≤ C := hC (Set.mem_range_self n)
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ idealBall K n, (1 : ℝ) := Finset.sum_le_sum fun I _ => hξ I
    _ = ((idealBall K n).card : ℝ) := by simp
    _ ≤ max C 0 * (n : ℝ) := (div_le_iff₀ (by positivity : (0 : ℝ) < n)).mp
      (hc.trans (le_max_left _ _))

private theorem sq_mul_smRatio (ξ : Ideal (𝓞 K) →*₀ ℂ) (N : ℕ) :
    (N : ℂ) ^ 2 * smRatio ξ N = ∑ i ∈ Finset.range N, qDirSum ξ i := by
  rw [smRatio_eq_partial]
  by_cases hN : N = 0
  · simp [hN]
  · exact mul_div_cancel₀ _ (by positivity)

private theorem smRatio_scaled_sub {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ n : ℕ, ‖qDirSum ξ n‖ ≤ C * n) {m n : ℕ} (hmn : m ≤ n) :
    ‖(n : ℂ) ^ 2 * smRatio ξ n - (m : ℂ) ^ 2 * smRatio ξ m‖ ≤
      C * ((n : ℝ) ^ 2 - (m : ℝ) ^ 2) := by
  rw [sq_mul_smRatio, sq_mul_smRatio, ← Finset.sum_Ico_eq_sub _ hmn]
  calc
    _ ≤ ∑ i ∈ Finset.Ico m n, ‖qDirSum ξ i‖ := norm_sum_le _ _
    _ ≤ ∑ _ ∈ Finset.Ico m n, C * (n : ℝ) := by
      refine Finset.sum_le_sum fun i hi => (hb i).trans ?_
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.mem_Ico.mp hi).2.le) hC
    _ = ((n : ℝ) - m) * (C * n) := by
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hmn]
    _ ≤ C * ((n : ℝ) ^ 2 - (m : ℝ) ^ 2) := by
      have hn : (m : ℝ) ≤ n := by exact_mod_cast hmn
      linarith only [mul_nonneg (sub_nonneg.mpr hn) (mul_nonneg hC (Nat.cast_nonneg m))]

private theorem smRatio_norm_bound {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ n : ℕ, ‖qDirSum ξ n‖ ≤ C * n) (n : ℕ) : ‖smRatio ξ n‖ ≤ C := by
  by_cases hn : n = 0
  · simpa [hn, smRatio] using hC
  have h := smRatio_scaled_sub hC hb (Nat.zero_le n)
  simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_mul, sub_zero, norm_mul, norm_pow, Complex.norm_natCast] at h
  rw [mul_comm C] at h
  exact le_of_mul_le_mul_left h (by positivity)

private theorem smRatio_variation {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ n : ℕ, ‖qDirSum ξ n‖ ≤ C * n) {m n : ℕ} (hmn : m ≤ n) (hn : 0 < n) :
    ‖smRatio ξ n - smRatio ξ m‖ ≤ 2 * C * (1 - ((m : ℝ) / n) ^ 2) := by
  have hs : (m : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by gcongr
  have hnorm : ‖(n : ℂ) ^ 2 - (m : ℂ) ^ 2‖ = (n : ℝ) ^ 2 - (m : ℝ) ^ 2 := by
    rw [← Complex.ofReal_natCast n, ← Complex.ofReal_natCast m, ← Complex.ofReal_pow,
      ← Complex.ofReal_pow, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.mpr hs)]
  apply le_of_mul_le_mul_left _ (show 0 < (n : ℝ) ^ 2 by positivity)
  calc
    _ = ‖(n : ℂ) ^ 2 * (smRatio ξ n - smRatio ξ m)‖ := by
      rw [norm_mul, norm_pow, Complex.norm_natCast]
    _ = ‖((n : ℂ) ^ 2 * smRatio ξ n - (m : ℂ) ^ 2 * smRatio ξ m) -
        ((n : ℂ) ^ 2 - (m : ℂ) ^ 2) * smRatio ξ m‖ := by congr 1; ring
    _ ≤ _ := norm_sub_le _ _
    _ ≤ C * ((n : ℝ) ^ 2 - (m : ℝ) ^ 2) + ((n : ℝ) ^ 2 - (m : ℝ) ^ 2) * C := by
      rw [norm_mul, hnorm]
      exact add_le_add (smRatio_scaled_sub hC hb hmn)
        (mul_le_mul_of_nonneg_left (smRatio_norm_bound hC hb _) (sub_nonneg.mpr hs))
    _ = _ := by field_simp; ring

/-- The multiples of a fixed index by perfect powers have relative gaps
tending to zero. -/
private theorem dilation_grid {d m : ℕ} (hd : 0 < d) (hm : 1 ≤ m) :
    ∃ k : ℕ → ℕ, (∀ᶠ n : ℕ in atTop, 1 ≤ k n ∧ k n ^ d * m ≤ n) ∧
      Tendsto (fun n : ℕ => ((k n ^ d * m : ℕ) : ℝ) / n) atTop (𝓝 1) := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  let t (n : ℕ) : ℝ := ((n : ℝ) / m) ^ (d : ℝ)⁻¹
  let k (n : ℕ) := ⌊t n⌋₊
  have ht : Tendsto t atTop atTop :=
    (tendsto_rpow_atTop (inv_pos.mpr hd')).comp
      (tendsto_natCast_atTop_atTop.atTop_div_const hm')
  have hp (n : ℕ) : t n ^ d = (n : ℝ) / m :=
    Real.rpow_inv_natCast_pow (by positivity) hd.ne'
  refine ⟨k, ?_, ?_⟩
  · filter_upwards [(tendsto_nat_floor_atTop.comp ht).eventually (eventually_ge_atTop 1)]
      with n hn
    refine ⟨hn, ?_⟩
    have hk : (k n : ℝ) ≤ t n := Nat.floor_le (by unfold t; positivity)
    have hk' := pow_le_pow_left₀ (Nat.cast_nonneg _) hk d
    rw [hp] at hk'
    exact_mod_cast (le_div_iff₀ hm').mp hk'
  · have h : Tendsto (fun n => ((k n : ℝ) / t n) ^ d) atTop (𝓝 1) := by
      simpa only [Function.comp_def, one_pow] using
        ((tendsto_nat_floor_div_atTop (R := ℝ)).comp ht).pow d
    apply h.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [div_pow, hp, Nat.cast_mul, Nat.cast_pow]
    field_simp

private theorem smRatio_dilate (hd : DilationBound ξ δ D) {N k : ℕ}
    (hN : 1 ≤ N) (hk : 1 ≤ k) :
    ‖smRatio ξ (k ^ deg K * N) - smRatio ξ N‖ ≤ D * (N : ℝ) ^ (-δ) := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  have hkp : 0 < (k : ℝ) := by exact_mod_cast hk
  have he : smRatio ξ (k ^ deg K * N) - smRatio ξ N =
      (smCount ξ (k ^ deg K * N) - (k : ℂ) ^ deg K * smCount ξ N) /
        ((k : ℂ) ^ deg K * N) := by
    rw [smRatio, smRatio, Nat.cast_mul, Nat.cast_pow]
    have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
    field_simp
  rw [he, norm_div, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_natCast]
  apply (div_le_iff₀ (by positivity)).mpr
  refine (hd N k hN hk).trans_eq ?_
  rw [Real.rpow_sub hn, Real.rpow_one, Real.rpow_neg hn.le]
  ring

private theorem smRatio_limit_bound {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ n : ℕ, ‖qDirSum ξ n‖ ≤ C * n) (hd : DilationBound ξ δ D)
    {b : ℂ} {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (ht : Tendsto (smRatio ξ ∘ φ) atTop (𝓝 b)) {m : ℕ} (hm : 1 ≤ m) :
    ‖smRatio ξ m - b‖ ≤ D * (m : ℝ) ^ (-δ) := by
  obtain ⟨k, hk, hl⟩ := dilation_grid (deg_pos K) hm
  have hl' : Tendsto (fun n : ℕ =>
      2 * C * (1 - (((k n ^ deg K * m : ℕ) : ℝ) / n) ^ 2) + D * (m : ℝ) ^ (-δ))
      atTop (𝓝 (D * (m : ℝ) ^ (-δ))) := by
    simpa only [one_pow, sub_self, mul_zero, zero_add] using
      (((hl.pow 2).const_sub 1).const_mul (2 * C)).add_const (D * (m : ℝ) ^ (-δ))
  rw [norm_sub_rev]
  apply le_of_tendsto_of_tendsto (ht.sub_const (smRatio ξ m)).norm (hl'.comp hφ)
  filter_upwards [hφ.eventually hk, hφ.eventually (eventually_gt_atTop 0)] with n hkn hn
  let j := k (φ n) ^ deg K * m
  calc
    _ = ‖(smRatio ξ (φ n) - smRatio ξ j) + (smRatio ξ j - smRatio ξ m)‖ := by
      rw [sub_add_sub_cancel, Function.comp_apply]
    _ ≤ _ := norm_add_le _ _
    _ ≤ _ := add_le_add (smRatio_variation hC hb hkn.2 hn) (smRatio_dilate hd hm hkn.1)

/-- A bound at all positive integral dilates already determines a unique
main term, with no increase of the error constant. -/
theorem sm_limit {ξ : Ideal (𝓞 K) →*₀ ℂ} (hξ : ∀ I, ‖ξ I‖ ≤ 1) {δ D : ℝ}
    (hδ : 0 < δ) (_hD : 1 ≤ D) (hd : DilationBound ξ δ D) :
    ∃ b : ℂ, SmError ξ δ D b ∧ Tendsto (smRatio ξ) atTop (𝓝 b) := by
  obtain ⟨C, hC, hb⟩ := partial_linear_bound hξ
  have hmem (n : ℕ) : smRatio ξ n ∈ Metric.closedBall (0 : ℂ) C := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact smRatio_norm_bound hC hb n
  obtain ⟨b, _, φ, hφ, ht⟩ := (isCompact_closedBall (0 : ℂ) C).tendsto_subseq hmem
  have h (m : ℕ) (hm : 1 ≤ m) : ‖smRatio ξ m - b‖ ≤ D * (m : ℝ) ^ (-δ) :=
    smRatio_limit_bound hC hb hd hφ.tendsto_atTop ht hm
  refine ⟨b, ?_, ?_⟩
  · intro N hN
    have hn : 0 < (N : ℝ) := by exact_mod_cast hN
    have he : smCount ξ N - (N : ℂ) * b = (N : ℂ) * (smRatio ξ N - b) := by
      rw [smRatio, mul_sub, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN))]
    rw [he, norm_mul, Complex.norm_natCast]
    refine (mul_le_mul_of_nonneg_left (h N hN) hn.le).trans_eq ?_
    rw [Real.rpow_sub hn, Real.rpow_one, Real.rpow_neg hn.le]
    ring
  · have he : Tendsto (fun n : ℕ => D * (n : ℝ) ^ (-δ)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero] using
        ((tendsto_rpow_neg_atTop hδ).comp tendsto_natCast_atTop_atTop).const_mul D
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero' _ _ he
    · exact Eventually.of_forall fun _ => norm_nonneg _
    · exact (eventually_ge_atTop 1).mono fun n hn => h n hn

/-- The triangular average of a function with linear growth has half
its leading coefficient. Bound the normalized errors by their Cesaro means. -/
private theorem triangular_mean {u : ℕ → ℝ} {r : ℝ} (hu0 : u 0 = 0)
    (hu : Tendsto (fun n : ℕ => u n / n) atTop (𝓝 r)) :
    Tendsto (fun N : ℕ => (∑ n ∈ Finset.range N, u n) / (N : ℝ) ^ 2) atTop (𝓝 (r / 2)) := by
  let e (n : ℕ) := u n / n - r
  have he : Tendsto (fun n => ‖e n‖) atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero] using (hu.sub_const r).norm
  have haux (n : ℕ) : u n - (n : ℝ) * r = (n : ℝ) * e n := by
    by_cases hn : n = 0
    · simp [hn, hu0]
    · unfold e
      rw [mul_sub, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn)]
  have herr : Tendsto (fun N : ℕ =>
      (∑ n ∈ Finset.range N, (u n - (n : ℝ) * r)) / (N : ℝ) ^ 2) atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ he.cesaro
    filter_upwards [eventually_gt_atTop 0] with N hN
    rw [sub_zero, norm_div, norm_pow, Real.norm_of_nonneg (Nat.cast_nonneg N)]
    calc
      _ ≤ (∑ n ∈ Finset.range N, (N : ℝ) * ‖e n‖) / (N : ℝ) ^ 2 := by
        refine div_le_div_of_nonneg_right ((norm_sum_le _ _).trans ?_) (sq_nonneg _)
        refine Finset.sum_le_sum fun n hn => ?_
        rw [haux, norm_mul, Real.norm_of_nonneg (Nat.cast_nonneg _)]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.mem_range.mp hn).le)
          (norm_nonneg _)
      _ = _ := by rw [← Finset.mul_sum]; field_simp
  have hmain : Tendsto (fun N : ℕ =>
      (∑ n ∈ Finset.range N, (n : ℝ) * r) / (N : ℝ) ^ 2) atTop (𝓝 (r / 2)) := by
    have hi : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have ht : Tendsto (fun n : ℕ => (1 - (n : ℝ)⁻¹) * (r / 2)) atTop (𝓝 (r / 2)) := by
      simpa only [sub_zero, one_mul] using (hi.const_sub 1).mul_const (r / 2)
    apply ht.congr'
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hs : (∑ i ∈ Finset.range N, (i : ℝ)) * 2 = (N : ℝ) * (N - 1 : ℝ) := by
      have h := congrArg (fun n : ℕ => (n : ℝ)) (Finset.sum_range_id_mul_two N)
      simpa only [Nat.cast_mul, Nat.cast_sub hN, Nat.cast_sum, Nat.cast_ofNat, Nat.cast_one] using h
    have hs' := (eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)).mpr hs
    rw [← Finset.sum_mul, hs']
    have hn : 0 < (N : ℝ) := by exact_mod_cast hN
    field_simp
  have h := herr.add hmain
  rw [zero_add] at h
  exact h.congr (fun N => by rw [Finset.sum_sub_distrib, ← add_div, sub_add_cancel])

theorem sm_limit_idealOne (K : Type) [Field K] [NumberField K] :
    Tendsto (smRatio (idealOne K)) atTop (𝓝 ((dedekindZeta_residue K : ℂ) / 2)) := by
  have h := triangular_mean (u := fun n => ((idealBall K n).card : ℝ))
    (by simp [ball_zero]) (tendsto_card_idealBall_div K)
  rw [show smRatio (idealOne K) = _ from funext (smRatio_eq_partial (idealOne K))]
  simpa only [smRatio_eq_partial, qDirSum_idealOne, Complex.ofReal_div, Complex.ofReal_sum,
    Complex.ofReal_natCast, Complex.ofReal_pow, Complex.ofReal_ofNat] using h.ofReal

/-- An additional twisted dilation with nontrivial multiplier forces the
limit of the normalized means to vanish. -/
theorem sm_limit_zero_of_twist {b z : ℂ} {m : ℕ} {E : ℝ}
    (ht : Tendsto (smRatio ξ) atTop (𝓝 b)) (hm : 1 ≤ m)
    (hz : z ≠ 1) (hδ : 0 < δ)
    (h : ∀ N : ℕ, 1 ≤ N →
      ‖smCount ξ (m * N) - (m : ℂ) * z * smCount ξ N‖ ≤ E * (N : ℝ) ^ (1 - δ)) :
    b = 0 := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  have hs : Tendsto (fun n : ℕ => m * n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hm) tendsto_id
  have he : Tendsto (fun n : ℕ => E * (n : ℝ) ^ (-δ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      ((tendsto_rpow_neg_atTop hδ).comp tendsto_natCast_atTop_atTop).const_mul E
  have hlim : ‖(m : ℂ) * b - (m : ℂ) * z * b‖ ≤ 0 := by
    apply le_of_tendsto_of_tendsto
      (((ht.comp hs).const_mul (m : ℂ)).sub (ht.const_mul ((m : ℂ) * z))).norm he
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
    have hn : 0 < (N : ℝ) := by exact_mod_cast hN
    have hid : (m : ℂ) * smRatio ξ (m * N) - (m : ℂ) * z * smRatio ξ N =
        (smCount ξ (m * N) - (m : ℂ) * z * smCount ξ N) / (N : ℂ) := by
      rw [smRatio, smRatio, Nat.cast_mul]
      field_simp
    rw [Function.comp_apply, hid, norm_div, Complex.norm_natCast]
    apply (div_le_iff₀ hn).mpr
    refine (h N hN).trans_eq ?_
    rw [Real.rpow_sub hn, Real.rpow_one, Real.rpow_neg hn.le]
    ring
  have heq := sub_eq_zero.mp (norm_le_zero_iff.mp hlim)
  rw [mul_assoc] at heq
  have hb := mul_left_cancel₀ hm0 heq
  by_contra hb'
  exact hz (mul_right_cancel₀ hb' (hb.symm.trans (one_mul b).symm))

end CMGold
end
end

section
-- Bundled module ArchLogs
/- Radial and logarithmic coordinates at infinity. -/
open NumberField NumberField.Units
open NumberField.Units.dirichletUnitTheorem
open scoped Classical
noncomputable section
namespace CMGold

abbrev DIdx (K : Type) [Field K] [NumberField K] :=
  Fin (NumberField.Units.rank K) ⊕ InfinitePlace K

variable {K : Type} [Field K] [NumberField K]

def meanLog (x : Arch K) : ℝ :=
  (∑ v, Real.log ‖x v‖) / (Fintype.card (InfinitePlace K) : ℝ)

def archRadius (x : Arch K) : ℝ :=
  if ∀ v, x v ≠ 0 then Real.exp (meanLog x) else 0

def logBasis (K : Type) [Field K] [NumberField K] :
    Module.Basis (Fin (NumberField.Units.rank K)) ℝ (logSpace K) :=
  basisOfIsMaxRank (isMaxRank_fundSystem K)

def logCoord (x : Arch K) : Fin (NumberField.Units.rank K) → ℝ :=
  (logBasis K).equivFun (fun w => 2 * (Real.log ‖x w.val‖ - meanLog x))

def logLin (t : Fin (NumberField.Units.rank K) → ℝ) (v : InfinitePlace K) : ℝ :=
  ∑ i, t i * Real.log ‖emb (fundSystem K i : 𝓞 K) v‖

theorem arch_emb_ne_zero {x : 𝓞 K} (hx : x ≠ 0) (v : InfinitePlace K) : emb x v ≠ 0 := by
  exact (map_ne_zero_iff _ v.embedding.injective).mpr
    (mt RingOfIntegers.coe_eq_zero_iff.mp hx)

theorem arch_emb_unit_ne_zero (u : (𝓞 K)ˣ) (v : InfinitePlace K) :
    emb (u : 𝓞 K) v ≠ 0 := arch_emb_ne_zero u.ne_zero v

theorem arch_emb_mul (x y : 𝓞 K) : emb (x * y) = emb x * emb y := by
  ext v : 1
  simp [emb]

theorem arch_emb_one : emb (1 : 𝓞 K) = 1 := by
  ext v : 1
  simp [emb]

theorem arch_mul_ne_zero {x y : Arch K} (hx : ∀ v, x v ≠ 0) (hy : ∀ v, y v ≠ 0)
    (v : InfinitePlace K) : (x * y) v ≠ 0 := mul_ne_zero (hx v) (hy v)

theorem arch_smul_ne_zero {x : Arch K} (hx : ∀ v, x v ≠ 0) {r : ℝ} (hr : 0 < r)
    (v : InfinitePlace K) : (r • x) v ≠ 0 := smul_ne_zero hr.ne' (hx v)

theorem meanLog_mul {x y : Arch K} (hx : ∀ v, x v ≠ 0) (hy : ∀ v, y v ≠ 0) :
    meanLog (x * y) = meanLog x + meanLog y := by
  simp only [meanLog, Pi.mul_apply, norm_mul,
    Real.log_mul (norm_ne_zero_iff.mpr (hx _)) (norm_ne_zero_iff.mpr (hy _)),
    Finset.sum_add_distrib, add_div]

theorem meanLog_smul {x : Arch K} (hx : ∀ v, x v ≠ 0) {r : ℝ} (hr : 0 < r) :
    meanLog (r • x) = Real.log r + meanLog x := by
  have hn : (Fintype.card (InfinitePlace K) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [meanLog, Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
    Real.log_mul hr.ne' (norm_ne_zero_iff.mpr (hx _)), Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, add_div, mul_div_cancel_left₀ _ hn]

theorem logCoord_mul {x y : Arch K} (hx : ∀ v, x v ≠ 0) (hy : ∀ v, y v ≠ 0) :
    logCoord (x * y) = logCoord x + logCoord y := by
  rw [logCoord, logCoord, logCoord, ← map_add, meanLog_mul hx hy]
  congr 1
  funext w
  rw [Pi.add_apply, Pi.mul_apply, norm_mul,
    Real.log_mul (norm_ne_zero_iff.mpr (hx w.val)) (norm_ne_zero_iff.mpr (hy w.val))]
  ring

theorem logCoord_smul {x : Arch K} (hx : ∀ v, x v ≠ 0) {r : ℝ} (hr : 0 < r) :
    logCoord (r • x) = logCoord x := by
  rw [logCoord, logCoord, meanLog_smul hx hr]
  congr 1
  funext w
  rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
    Real.log_mul hr.ne' (norm_ne_zero_iff.mpr (hx w.val))]
  ring

theorem archRadius_pos {x : Arch K} (hx : ∀ v, x v ≠ 0) : 0 < archRadius x := by
  rw [archRadius, ite_eq_left hx]
  exact Real.exp_pos _

theorem archRadius_smul {r : ℝ} (hr : 0 < r) (x : Arch K) :
    archRadius (r • x) = r * archRadius x := by
  by_cases hx : ∀ v, x v ≠ 0
  · rw [archRadius, archRadius, ite_eq_left hx, ite_eq_left (arch_smul_ne_zero hx hr),
      meanLog_smul hx hr, Real.exp_add, Real.exp_log hr]
  · have hn : ¬ ∀ v, (r • x) v ≠ 0 := fun h =>
      hx fun v hv => h v (by rw [Pi.smul_apply, hv, smul_zero])
    rw [archRadius, archRadius, ite_eq_right hx, ite_eq_right hn, mul_zero]

variable [IsTotallyComplex K]

theorem arch_sum_log_unit (u : (𝓞 K)ˣ) :
    ∑ v, Real.log ‖emb (u : 𝓞 K) v‖ = 0 := by
  have h := sum_mult_mul_log u
  simp only [IsTotallyComplex.mult_eq, Nat.cast_ofNat, ← Finset.mul_sum] at h
  simp only [emb, InfinitePlace.norm_embedding_eq]
  exact (mul_eq_zero.mp h).resolve_left (by norm_num)

theorem meanLog_unit (u : (𝓞 K)ˣ) : meanLog (emb (u : 𝓞 K)) = 0 := by
  rw [meanLog, arch_sum_log_unit, zero_div]

theorem archRadius_unit_mul (u : (𝓞 K)ˣ) (x : Arch K) :
    archRadius (emb (u : 𝓞 K) * x) = archRadius x := by
  by_cases hx : ∀ v, x v ≠ 0
  · rw [archRadius, archRadius, ite_eq_left hx,
      ite_eq_left (arch_mul_ne_zero (arch_emb_unit_ne_zero u) hx),
      meanLog_mul (arch_emb_unit_ne_zero u) hx, meanLog_unit, zero_add]
  · have hn : ¬ ∀ v, (emb (u : 𝓞 K) * x) v ≠ 0 := fun h =>
      hx fun v hv => h v (by rw [Pi.mul_apply, hv, mul_zero])
    rw [archRadius, archRadius, ite_eq_right hx, ite_eq_right hn]

theorem logCoord_unit (u : (𝓞 K)ˣ) :
    logCoord (emb (u : 𝓞 K)) = (logBasis K).equivFun (logEmbedding K (Additive.ofMul u)) := by
  rw [logCoord, meanLog_unit]
  congr 1
  funext w
  simp only [emb, InfinitePlace.norm_embedding_eq, sub_zero, logEmbedding_component,
    IsTotallyComplex.mult_eq, Nat.cast_ofNat]

theorem logCoord_fund (i j : Fin (NumberField.Units.rank K)) :
    logCoord (emb (fundSystem K i : 𝓞 K)) j = if i = j then 1 else 0 := by
  rw [logCoord_unit, logBasis, ← basisOfIsMaxRank_apply (isMaxRank_fundSystem K),
    Module.Basis.equivFun_self]

theorem logCoord_torsion {u : (𝓞 K)ˣ} (hu : u ∈ torsion K) :
    logCoord (emb (u : 𝓞 K)) = 0 := by
  rw [logCoord_unit, logEmbedding_eq_zero_iff.mpr hu, map_zero]

theorem sum_logLin (t : Fin (NumberField.Units.rank K) → ℝ) :
    ∑ v, logLin t v = 0 := by
  unfold logLin
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, arch_sum_log_unit, mul_zero, Finset.sum_const_zero]

theorem logLin_apply (t : Fin (NumberField.Units.rank K) → ℝ)
    (w : {v : InfinitePlace K // v ≠ w₀}) :
    (logBasis K).equivFun.symm t w = 2 * logLin t w.val := by
  rw [Module.Basis.equivFun_symm_apply, Finset.sum_apply, logLin, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, logBasis, basisOfIsMaxRank_apply, logEmbedding_component,
    IsTotallyComplex.mult_eq, emb, InfinitePlace.norm_embedding_eq]
  push_cast
  ring

theorem logLin_logCoord (x : Arch K) (v : InfinitePlace K) :
    logLin (logCoord x) v = Real.log ‖x v‖ - meanLog x := by
  have hother : ∀ w : InfinitePlace K, w ≠ w₀ →
      logLin (logCoord x) w = Real.log ‖x w‖ - meanLog x := by
    intro w hw
    have h := logLin_apply (logCoord x) ⟨w, hw⟩
    rw [logCoord, LinearEquiv.symm_apply_apply] at h
    exact (mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) h.symm)
  by_cases hv : v = w₀
  · subst v
    let f : InfinitePlace K → ℝ := fun w => Real.log ‖x w‖ - meanLog x
    have hf : ∑ w, f w = 0 := by
      have hn : (Fintype.card (InfinitePlace K) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      simp only [f, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, meanLog, mul_div_cancel₀ _ hn, sub_self]
    have he : (∑ w, logLin (logCoord x) w) = ∑ w, f w := (sum_logLin _).trans hf.symm
    rw [Fintype.sum_eq_add_sum_subtype_ne _ w₀, Fintype.sum_eq_add_sum_subtype_ne f w₀] at he
    have he' : ∑ w : {v : InfinitePlace K // v ≠ w₀}, logLin (logCoord x) w.val =
        ∑ w : {v : InfinitePlace K // v ≠ w₀}, f w.val :=
      Finset.sum_congr rfl fun w _ => hother w.val w.prop
    rw [he'] at he
    exact add_right_cancel he
  · exact hother _ hv

theorem archRadius_emb (x : 𝓞 K) :
    archRadius (emb x) = (nrm x : ℝ) ^ (1 / (deg K : ℝ)) := by
  have hd : 0 < (deg K : ℝ) := by exact_mod_cast deg_pos K
  by_cases hx : x = 0
  · subst x
    have h : ¬ ∀ v, emb (0 : 𝓞 K) v ≠ 0 := fun hn => hn w₀ (by simp [emb])
    rw [archRadius, ite_eq_right h, nrm_eq_zero.mpr rfl, Nat.cast_zero,
      Real.zero_rpow (by positivity : (1 : ℝ) / (deg K : ℝ) ≠ 0)]
  have hn : 0 < (nrm x : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt nrm_eq_zero.mp hx))
  have hp : (nrm x : ℝ) = ∏ w : InfinitePlace K, ‖emb x w‖ ^ 2 := by
    have hp := InfinitePlace.prod_eq_abs_norm (x : K)
    rw [← Algebra.coe_norm_int] at hp
    simp only [IsTotallyComplex.mult_eq, Rat.cast_abs, Rat.cast_intCast] at hp
    rw [nrm, ← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    simp only [emb, InfinitePlace.norm_embedding_eq]
    exact hp.symm
  have hdeg : (deg K : ℝ) = (Fintype.card (InfinitePlace K) : ℝ) * 2 := by
    rw [deg_eq, ← InfinitePlace.sum_mult_eq]
    simp [IsTotallyComplex.mult_eq]
  rw [archRadius, ite_eq_left (arch_emb_ne_zero hx), Real.rpow_def_of_pos hn, hp,
    Real.log_prod (fun w _ => pow_ne_zero _ (norm_ne_zero_iff.mpr (arch_emb_ne_zero hx w)))]
  simp only [Real.log_pow, Nat.cast_ofNat, ← Finset.mul_sum, hdeg, meanLog]
  congr 1
  ring

end CMGold
end
end

section
-- Bundled module FejerBase
open scoped Classical
noncomputable section
namespace CMGold

def circleE (t : ℝ) : ℂ := (AddCircle.toCircle (t : AddCircle (1 : ℝ)) : ℂ)

def freqBox (ι : Type) [Fintype ι] (M : ℕ) : Finset (ι → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-(M : ℤ)) (M : ℤ)

def fourierWave {ι : Type} [Fintype ι] (m : ι → ℤ) (s : ι → ℝ) : ℂ :=
  circleE (∑ i, (m i : ℝ) * s i)

theorem card_freqBox (ι : Type) [Fintype ι] (M : ℕ) :
    (freqBox ι M).card = (2 * M + 1) ^ Fintype.card ι := by
  simp only [freqBox, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const,
    Finset.card_univ]
  congr 1
  omega

theorem circleE_add (x y : ℝ) : circleE (x+y) = circleE x * circleE y := by
  simp [circleE, AddCircle.toCircle_add]

theorem circleE_zero : circleE 0 = 1 := by
  simp [circleE]

theorem norm_circleE (x : ℝ) : ‖circleE x‖ = 1 := Circle.norm_coe _

theorem norm_fourierWave {ι : Type} [Fintype ι] (m : ι → ℤ) (s : ι → ℝ) :
    ‖fourierWave m s‖ = 1 := norm_circleE _

end CMGold
end
end

section
-- Bundled module ArchDirection
/- Logarithmic coordinates and the phases left after removing the unit action. -/
open NumberField NumberField.Units
open scoped Classical
noncomputable section
namespace CMGold

def unitPhase (z : ℂ) : ℝ := z.arg / (2 * Real.pi)

theorem dirE_exp (t : ℝ) :
    circleE t = Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) := by
  rw [circleE, AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp]

theorem dirE_ne_zero (t : ℝ) : circleE t ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [norm_circleE]; norm_num)

theorem dirE_one : circleE 1 = 1 := by
  rw [circleE, AddCircle.coe_period]
  simp

theorem dirE_neg (t : ℝ) : circleE (-t) = (circleE t)⁻¹ := by
  apply mul_left_cancel₀ (dirE_ne_zero t)
  rw [← circleE_add, add_neg_cancel, circleE_zero, mul_inv_cancel₀ (dirE_ne_zero t)]

theorem dirE_sub (s t : ℝ) : circleE (s - t) = circleE s / circleE t := by
  rw [sub_eq_add_neg, circleE_add, dirE_neg, div_eq_mul_inv]

theorem dirE_int_mul (n : ℤ) (t : ℝ) :
    circleE (n * t) = circleE t ^ n := by
  rw [← zsmul_eq_mul, circleE, circleE, AddCircle.coe_zsmul,
    AddCircle.toCircle_zsmul, Circle.coe_zpow]

theorem dirE_sum {ι : Type} (s : Finset ι) (f : ι → ℝ) :
    circleE (∑ i ∈ s, f i) = ∏ i ∈ s, circleE (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [circleE_zero]
  | @insert a t ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, circleE_add, ih]

theorem dirE_unitPhase (z : ℂ) :
    (‖z‖ : ℂ) * circleE (unitPhase z) = z := by
  rw [dirE_exp, unitPhase, mul_div_cancel₀ _ Real.two_pi_pos.ne',
    Complex.norm_mul_exp_arg_mul_I]

theorem unitPhase_abs_le (z : ℂ) : |unitPhase z| ≤ 1 := by
  rw [unitPhase, abs_div, abs_of_pos Real.two_pi_pos, div_le_iff₀ Real.two_pi_pos]
  linarith only [Complex.abs_arg_le_pi z, Real.pi_pos]

theorem dirE_unitPhase_mul {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    circleE (unitPhase (z * w)) = circleE (unitPhase z) * circleE (unitPhase w) := by
  apply mul_left_cancel₀ (a := (‖z * w‖ : ℂ))
    (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (mul_ne_zero hz hw)))
  rw [dirE_unitPhase, norm_mul, Complex.ofReal_mul, mul_mul_mul_comm,
    dirE_unitPhase, dirE_unitPhase]

variable {K : Type} [Field K] [NumberField K]

def phaseLin (t : Fin (NumberField.Units.rank K) → ℝ) (v : InfinitePlace K) : ℝ :=
  ∑ i, t i * unitPhase (emb (fundSystem K i : 𝓞 K) v)

def archPoint (s : DIdx K → ℝ) : Arch K := fun v =>
  (Real.exp (logLin (fun i => s (Sum.inl i)) v) : ℂ) *
    circleE (s (Sum.inr v) + phaseLin (fun i => s (Sum.inl i)) v)

def archDir (x : Arch K) : DIdx K → ℝ :=
  Sum.elim (logCoord x) (fun v => unitPhase (x v) - phaseLin (logCoord x) v)

theorem phaseLin_add (s t : Fin (NumberField.Units.rank K) → ℝ) (v : InfinitePlace K) :
    phaseLin (s + t) v = phaseLin s v + phaseLin t v := by
  simp only [phaseLin, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem logLin_add (s t : Fin (NumberField.Units.rank K) → ℝ) (v : InfinitePlace K) :
    logLin (s + t) v = logLin s v + logLin t v := by
  simp only [logLin, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem norm_archPoint (s : DIdx K → ℝ) (v : InfinitePlace K) :
    ‖archPoint s v‖ = Real.exp (logLin (fun i => s (Sum.inl i)) v) := by
  rw [archPoint, norm_mul, norm_circleE, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]

theorem archPoint_ne_zero (s : DIdx K → ℝ) (v : InfinitePlace K) : archPoint s v ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [norm_archPoint]; exact (Real.exp_pos _).ne')

theorem archPoint_add (s t : DIdx K → ℝ) :
    archPoint (s + t) = archPoint s * archPoint t := by
  funext v
  let f (x : DIdx K → ℝ) := fun i : Fin (NumberField.Units.rank K) => x (Sum.inl i)
  have h : f (s + t) = f s + f t := rfl
  change (Real.exp (logLin (f (s + t)) v) : ℂ) *
    circleE ((s (Sum.inr v) + t (Sum.inr v)) + phaseLin (f (s+t)) v) = _
  rw [h, logLin_add, Real.exp_add, Complex.ofReal_mul, phaseLin_add, add_add_add_comm,
    circleE_add, mul_mul_mul_comm]
  rfl

theorem archPoint_basis_unit (j : Fin (NumberField.Units.rank K)) :
    archPoint (Pi.single (Sum.inl j) 1 : DIdx K → ℝ) = emb (fundSystem K j : 𝓞 K) := by
  funext v
  simp [archPoint, logLin, phaseLin, Pi.single_apply, ite_mul,
    Real.exp_log (norm_pos_iff.mpr (arch_emb_unit_ne_zero (fundSystem K j) v)),
    dirE_unitPhase]

theorem archPoint_basis_phase (w : InfinitePlace K) :
    archPoint (Pi.single (Sum.inr w) 1 : DIdx K → ℝ) = 1 := by
  funext v
  by_cases h : v = w <;>
    simp [archPoint, logLin, phaseLin, h, circleE_zero, dirE_one]

theorem archDir_smul {x : Arch K} (hx : ∀ v, x v ≠ 0) {r : ℝ} (hr : 0 < r) :
    archDir (r • x) = archDir x := by
  simp only [archDir, logCoord_smul hx hr, Pi.smul_apply, Complex.real_smul,
    unitPhase, Complex.arg_real_mul _ hr]

theorem dirE_archDir_mul {x y : Arch K} (hx : ∀ v, x v ≠ 0) (hy : ∀ v, y v ≠ 0)
    (i : DIdx K) :
    circleE (archDir (x * y) i) = circleE (archDir x i) * circleE (archDir y i) := by
  cases i with
  | inl j => simp [archDir, logCoord_mul hx hy, circleE_add]
  | inr v =>
    simp only [archDir, Sum.elim_inr, Pi.mul_apply, logCoord_mul hx hy, phaseLin_add,
      dirE_sub, dirE_unitPhase_mul (hx v) (hy v), circleE_add]
    ring

theorem dirWave_mul (m : DIdx K → ℤ) {x y : Arch K} (hx : ∀ v, x v ≠ 0)
    (hy : ∀ v, y v ≠ 0) :
    fourierWave m (archDir (x * y)) = fourierWave m (archDir x) * fourierWave m (archDir y) := by
  simp only [fourierWave, dirE_sum, dirE_int_mul, dirE_archDir_mul hx hy,
    mul_zpow, Finset.prod_mul_distrib]

variable [IsTotallyComplex K]

theorem archDir_fund (j : Fin (NumberField.Units.rank K)) :
    archDir (emb (fundSystem K j : 𝓞 K)) = Pi.single (Sum.inl j) 1 := by
  funext i
  cases i with
  | inl i => simp [archDir, logCoord_fund, Pi.single_apply, eq_comm]
  | inr v => simp [archDir, phaseLin, logCoord_fund, ite_mul]

theorem meanLog_archPoint (s : DIdx K → ℝ) : meanLog (archPoint s) = 0 := by
  simp only [meanLog, norm_archPoint, Real.log_exp, sum_logLin, zero_div]

theorem archRadius_archPoint (s : DIdx K → ℝ) : archRadius (archPoint s) = 1 := by
  rw [archRadius, ite_eq_left (archPoint_ne_zero s), meanLog_archPoint, Real.exp_zero]

theorem archPoint_archDir {x : Arch K} (hx : ∀ v, x v ≠ 0) :
    archPoint (archDir x) = Real.exp (-meanLog x) • x := by
  funext v
  simp only [archPoint, archDir, Sum.elim_inl, Sum.elim_inr, sub_add_cancel,
    logLin_logCoord, Pi.smul_apply, Complex.real_smul]
  rw [sub_eq_add_neg, Real.exp_add, Real.exp_log (norm_pos_iff.mpr (hx v)), Complex.ofReal_mul,
    mul_comm (‖x v‖ : ℂ), mul_assoc, dirE_unitPhase]

end CMGold
end
end

section
-- Bundled module ArchModes
/- The finite character fixes the shifts of the logarithmic frequencies.
Twisting by those shifts removes the action of the free units. Averaging
over roots of unity then selects the compatible frequencies. -/
open NumberField NumberField.Units
open scoped Classical
noncomputable section
namespace CMGold

variable {K : Type} [Field K] [NumberField K] {d : 𝓞 K}

def charLin (χ : QChar d) (t : Fin (NumberField.Units.rank K) → ℝ) : ℝ :=
  ∑ i, t i * unitPhase (qCharEval χ (fundSystem K i : 𝓞 K))

def mode (χ : QChar d) (m : DIdx K → ℤ) (x : Arch K) : ℂ :=
  fourierWave m (archDir x) * circleE (-charLin χ (logCoord x))

def ModeCompat (χ : QChar d) (m : DIdx K → ℤ) : Prop :=
  ∀ u : (𝓞 K)ˣ, qCharEval χ (u : 𝓞 K) * mode χ m (emb (u : 𝓞 K)) = 1

theorem charLin_add (χ : QChar d) (s t : Fin (NumberField.Units.rank K) → ℝ) :
    charLin χ (s + t) = charLin χ s + charLin χ t := by
  simp only [charLin, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem charLin_basis (hd : d ≠ 0) (χ : QChar d) (j : Fin (NumberField.Units.rank K)) :
    circleE (charLin χ (Pi.single j 1)) = qCharEval χ (fundSystem K j : 𝓞 K) := by
  have h := dirE_unitPhase (qCharEval χ (fundSystem K j : 𝓞 K))
  rw [norm_qCharEval_unit hd, Complex.ofReal_one, one_mul] at h
  simpa [charLin, Pi.single_apply, ite_mul] using h

theorem charLin_one (d : 𝓞 K) (s : Fin (NumberField.Units.rank K) → ℝ) :
    charLin (1 : QChar d) s = 0 := by
  unfold charLin
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [qCharEval_one_apply, ite_eq_left (qIsCoprime_unit d (fundSystem K i))]
  simp [unitPhase]

theorem mode_norm (χ : QChar d) (m : DIdx K → ℤ) (x : Arch K) :
    ‖mode χ m x‖ = 1 := by
  rw [mode, norm_mul, norm_fourierWave, norm_circleE, one_mul]

theorem mode_ne_zero (χ : QChar d) (m : DIdx K → ℤ) (x : Arch K) :
    mode χ m x ≠ 0 := norm_ne_zero_iff.mp (by rw [mode_norm]; norm_num)

theorem mode_mul (χ : QChar d) (m : DIdx K → ℤ) {x y : Arch K}
    (hx : ∀ v, x v ≠ 0) (hy : ∀ v, y v ≠ 0) :
    mode χ m (x*y) = mode χ m x * mode χ m y := by
  rw [mode, mode, mode, dirWave_mul m hx hy, logCoord_mul hx hy,
    charLin_add, neg_add, circleE_add, mul_mul_mul_comm]

theorem mode_scale (χ : QChar d) (m : DIdx K → ℤ) {x : Arch K}
    (hx : ∀ v, x v ≠ 0) {r : ℝ} (hr : 0 < r) :
    mode χ m (r • x) = mode χ m x := by
  rw [mode, mode, archDir_smul hx hr, logCoord_smul hx hr]

theorem mode_apply_one (χ : QChar d) (m : DIdx K → ℤ) : mode χ m 1 = 1 := by
  have h : ∀ v, (1 : Arch K) v ≠ 0 := fun _ => one_ne_zero
  apply mul_left_cancel₀ (mode_ne_zero χ m 1)
  rw [← mode_mul χ m h h, mul_one, mul_one]

theorem mode_changeLevel {e : 𝓞 K} (h : d ∣ e) (χ : QChar d) (m : DIdx K → ℤ)
    (x : Arch K) : mode (qChangeLevel h χ) m x = mode χ m x := by
  simp only [mode, charLin, qChangeLevel_eval_of_isCoprime h χ (qIsCoprime_unit e _)]

theorem mode_one_eq (m : DIdx K → ℤ) (x : Arch K) :
    mode (1 : QChar d) m x = mode (1 : QChar (1:𝓞 K)) m x := by
  rw [mode, mode, charLin_one, charLin_one]

theorem mode_one_zero (d : 𝓞 K) (x : Arch K) : mode (1 : QChar d) 0 x = 1 := by
  simp [mode, charLin_one, fourierWave, circleE_zero]

theorem mode_compat_one_iff (m : DIdx K → ℤ) :
    ModeCompat (1 : QChar d) m ↔ ModeCompat (1 : QChar (1:𝓞 K)) m := by
  unfold ModeCompat
  apply forall_congr'
  intro u
  rw [mode_one_eq (d := d), qCharEval_one_apply, qCharEval_one_apply,
    ite_eq_left (qIsCoprime_unit d u), ite_eq_left (qIsCoprime_unit (1 : 𝓞 K) u)]

def modeUnit (χ : QChar d) (m : DIdx K → ℤ) : (𝓞 K)ˣ →* ℂ where
  toFun u := qCharEval χ (u : 𝓞 K) * mode χ m (emb (u : 𝓞 K))
  map_one' := by rw [Units.val_one, qCharEval_one, arch_emb_one, mode_apply_one, one_mul]
  map_mul' u v := by
    rw [Units.val_mul, qCharEval_mul, arch_emb_mul,
      mode_mul χ m (arch_emb_unit_ne_zero u) (arch_emb_unit_ne_zero v), mul_mul_mul_comm]

theorem modeUnit_apply (χ : QChar d) (m : DIdx K → ℤ) (u : (𝓞 K)ˣ) :
    modeUnit χ m u = qCharEval χ (u : 𝓞 K) * mode χ m (emb (u : 𝓞 K)) := rfl

variable [IsTotallyComplex K]

theorem modeUnit_fund (hd : d ≠ 0) (χ : QChar d) (m : DIdx K → ℤ)
    (j : Fin (NumberField.Units.rank K)) : modeUnit χ m (fundSystem K j) = 1 := by
  have he : fourierWave m (Pi.single (Sum.inl j) 1) = 1 := by
    have hi (n : ℤ) : circleE (n : ℝ) = 1 := by
      simpa [dirE_one] using dirE_int_mul n 1
    simp [fourierWave, Pi.single_apply, mul_ite, hi]
  have hlog : logCoord (emb (fundSystem K j : 𝓞 K)) = Pi.single j 1 := by
    funext i
    simp [logCoord_fund, Pi.single_apply, eq_comm]
  rw [modeUnit_apply, mode, archDir_fund, he, one_mul, hlog, dirE_neg, charLin_basis hd,
    mul_inv_cancel₀ ((qCharEval_ne_zero_iff χ _).mpr (qIsCoprime_unit d (fundSystem K j)))]

theorem modeCompat_iff_torsion (hd : d ≠ 0) (χ : QChar d) (m : DIdx K → ℤ) :
    ModeCompat χ m ↔ ∀ ζ : torsion K, modeUnit χ m ζ.val = 1 := by
  refine ⟨fun h ζ => h ζ.val, fun h => ?_⟩
  have hk : ⊤ ≤ (modeUnit χ m).ker := by
    rw [← closure_fundSystem_sup_torsion_eq_top K, sup_le_iff, Subgroup.closure_le]
    refine ⟨?_, fun u hu => MonoidHom.mem_ker.mpr (h ⟨u, hu⟩)⟩
    rintro _ ⟨i, rfl⟩
    exact MonoidHom.mem_ker.mpr (modeUnit_fund hd χ m i)
  intro u
  exact MonoidHom.mem_ker.mp (hk (Subgroup.mem_top u))

theorem sum_modeUnit_torsion [Fintype (torsion K)] (hd : d ≠ 0) (χ : QChar d) (m : DIdx K → ℤ) :
    ∑ ζ : torsion K, modeUnit χ m ζ.val =
      if ModeCompat χ m then (Fintype.card (torsion K) : ℂ) else 0 := by
  by_cases h : ModeCompat χ m
  · rw [ite_eq_left h]
    simp only [(modeCompat_iff_torsion hd χ m).mp h, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one]
  rw [ite_eq_right h]
  obtain ⟨ζ, hζ⟩ := not_forall.mp (mt (modeCompat_iff_torsion hd χ m).mpr h)
  have hm : modeUnit χ m ζ.val * ∑ w : torsion K, modeUnit χ m w.val =
      ∑ w : torsion K, modeUnit χ m w.val := by
    rw [Finset.mul_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft ζ) _ _ fun w => (map_mul _ _ _).symm
  exact (mul_eq_zero.mp (show (modeUnit χ m ζ.val - 1) *
      (∑ w : torsion K, modeUnit χ m w.val) = 0 by rw [sub_mul, hm, one_mul, sub_self])).resolve_left
        (sub_ne_zero.mpr hζ)

end CMGold
end
end
