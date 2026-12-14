import Conjectures.Goldbach.Nesterenko1996TranscendenceExpPiAndPiPlusExpPi.ChowForm.Basic
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.Algebra.MvPolynomial.Equiv

/-!
# Symmetry, Multi-Homogeneity, and Leading Coefficient of Chow Forms

For an admissible prime `𝔭 ⊂ R₀[X₀, X₁, X₂, X₃]` of dimension `m` over a char-0 PID `R₀`, we prove:
1. Row-permutation invariance of `chowForm` (up to `R₀ˣ`).
2. Multi-homogeneity of `chowForm` of equal degree `d = chowDeg h𝔭 hdim` in every row `u^{(j)}`.
3. Row-shear invariance `u^{(j)} ↦ u^{(j)} + u^{(m)}` (`j < m`), which implies that the leading
   coefficient `chowLead` (obtained by setting `u^{(m)} = (1, 0, 0, 0)`) does NOT depend on
   `u_{j, 0}` for any `j < m`.
-/

namespace Nesterenko1996.ChowForm

universe u

open MvPolynomial

section WeightedHelpers

private lemma isWeightedHomogeneous_prod {R σ ι : Type*} [CommSemiring R]
    (w : σ → ℕ) (s : Finset ι) (f : ι → MvPolynomial σ R) (d : ι → ℕ)
    (hf : ∀ i ∈ s, (f i).IsWeightedHomogeneous w (d i)) :
    (∏ i ∈ s, f i).IsWeightedHomogeneous w (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using MvPolynomial.isWeightedHomogeneous_one R w
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma sum_weightedHomogeneousComponent_range {R σ : Type*} [CommSemiring R]
    (w : σ → ℕ) (f : MvPolynomial σ R) (N : ℕ)
    (hN : ∀ e ∈ f.support, Finsupp.weight w e ≤ N) :
    ∑ k ∈ Finset.range (N + 1), MvPolynomial.weightedHomogeneousComponent w k f = f := by
  classical
  ext e
  change (MvPolynomial.lcoeff R e) (∑ k ∈ Finset.range (N + 1), _) = f.coeff e
  rw [map_sum]
  simp only [MvPolynomial.lcoeff_apply, MvPolynomial.coeff_weightedHomogeneousComponent]
  by_cases he : e ∈ f.support
  · have hle : Finsupp.weight w e ∈ Finset.range (N + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (hN e he))
    rw [Finset.sum_eq_single (Finsupp.weight w e)]
    · simp
    · intro k _ hne; exact ite_eq_right_iff.mpr fun h => (hne h.symm).elim
    · intro hnot; exact (hnot hle).elim
  · rw [Finset.sum_eq_zero]
    · exact (Finsupp.notMem_support_iff.mp he).symm
    · intro k _
      split_ifs
      · exact Finsupp.notMem_support_iff.mp he
      · rfl

private lemma weightedComponent_of_isWeightedHomogeneous {R σ : Type*} [CommSemiring R]
    (w : σ → ℕ) {k m : ℕ} {f : MvPolynomial σ R} (hf : f.IsWeightedHomogeneous w m) :
    MvPolynomial.weightedHomogeneousComponent w k f = if m = k then f else 0 := by
  classical
  ext e
  rw [MvPolynomial.coeff_weightedHomogeneousComponent]
  by_cases hmk : m = k
  · subst hmk
    simp only [↓reduceIte]
    by_cases he : e ∈ f.support
    · simp [hf (Finsupp.mem_support_iff.mp he)]
    · have h0 := Finsupp.notMem_support_iff.mp he
      split_ifs
      · rfl
      · exact h0.symm
  · simp only [hmk, ↓reduceIte, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    split_ifs with he
    · by_contra hc
      exact hmk ((hf hc).symm.trans he)
    · rfl

private lemma weightedComponent_mul_max {R σ : Type*} [CommRing R]
    (w : σ → ℕ) (f g : MvPolynomial σ R) (a b : ℕ)
    (hf : ∀ e ∈ f.support, Finsupp.weight w e ≤ a)
    (hg : ∀ e ∈ g.support, Finsupp.weight w e ≤ b) :
    MvPolynomial.weightedHomogeneousComponent w (a + b) (f * g) =
      MvPolynomial.weightedHomogeneousComponent w a f *
      MvPolynomial.weightedHomogeneousComponent w b g := by
  classical
  conv_lhs =>
    rw [← sum_weightedHomogeneousComponent_range w f a hf,
      ← sum_weightedHomogeneousComponent_range w g b hg]
  rw [Finset.sum_mul, map_sum]
  rw [Finset.sum_eq_single a]
  · rw [Finset.mul_sum, map_sum]
    rw [Finset.sum_eq_single b]
    · have hhom := (MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous (w := w) a f).mul
        (MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous (w := w) b g)
      rw [weightedComponent_of_isWeightedHomogeneous w hhom]
      simp
    · intro j hj hne
      have hjle : j ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hhom := (MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous (w := w) a f).mul
        (MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous (w := w) j g)
      rw [weightedComponent_of_isWeightedHomogeneous w hhom]
      exact ite_eq_right_iff.mpr fun h => (hne (by omega)).elim
    · intro hnot; exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_self b))).elim
  · intro i hi hne
    have hile : i ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [Finset.mul_sum, map_sum]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hjle : j ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hhom := (MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous (w := w) i f).mul
      (MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous (w := w) j g)
    rw [weightedComponent_of_isWeightedHomogeneous w hhom]
    exact ite_eq_right_iff.mpr fun h => (hne (by omega)).elim
  · intro hnot; exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_self a))).elim

private lemma weightedComponent_mul_min {R σ : Type*} [CommRing R]
    (w : σ → ℕ) (f g : MvPolynomial σ R) (a b N : ℕ)
    (hf_min : ∀ e ∈ f.support, a ≤ Finsupp.weight w e)
    (hg_min : ∀ e ∈ g.support, b ≤ Finsupp.weight w e)
    (hf_max : ∀ e ∈ f.support, Finsupp.weight w e ≤ N)
    (hg_max : ∀ e ∈ g.support, Finsupp.weight w e ≤ N)
    (haN : a ≤ N) (hbN : b ≤ N) :
    MvPolynomial.weightedHomogeneousComponent w (a + b) (f * g) =
      MvPolynomial.weightedHomogeneousComponent w a f *
      MvPolynomial.weightedHomogeneousComponent w b g := by
  classical
  have hf_zero : ∀ i < a, MvPolynomial.weightedHomogeneousComponent w i f = 0 := by
    intro i hi
    ext e
    simp only [MvPolynomial.coeff_weightedHomogeneousComponent, AddMonoidAlgebra.coeff_zero,
      Finsupp.zero_apply]
    split_ifs with he
    · by_contra hc
      have := hf_min e (Finsupp.mem_support_iff.mpr hc)
      omega
    · rfl
  have hg_zero : ∀ j < b, MvPolynomial.weightedHomogeneousComponent w j g = 0 := by
    intro j hj
    ext e
    simp only [MvPolynomial.coeff_weightedHomogeneousComponent, AddMonoidAlgebra.coeff_zero,
      Finsupp.zero_apply]
    split_ifs with he
    · by_contra hc
      have := hg_min e (Finsupp.mem_support_iff.mpr hc)
      omega
    · rfl
  conv_lhs =>
    rw [← sum_weightedHomogeneousComponent_range w f N hf_max,
      ← sum_weightedHomogeneousComponent_range w g N hg_max]
  rw [Finset.sum_mul, map_sum]
  rw [Finset.sum_eq_single a]
  · rw [Finset.mul_sum, map_sum]
    rw [Finset.sum_eq_single b]
    · have hhom := (MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous (w := w) a f).mul
        (MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous (w := w) b g)
      rw [weightedComponent_of_isWeightedHomogeneous w hhom]
      simp
    · intro j hj hne
      by_cases hjb : j < b
      · rw [hg_zero j hjb, mul_zero, map_zero]
      · have hhom := (MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous (w := w) a f).mul
          (MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous (w := w) j g)
        rw [weightedComponent_of_isWeightedHomogeneous w hhom]
        exact ite_eq_right_iff.mpr fun h => (hne (by omega)).elim
    · intro hnot; exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hbN))).elim
  · intro i hi hne
    by_cases hia : i < a
    · rw [hf_zero i hia, zero_mul, map_zero]
    · rw [Finset.mul_sum, map_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hjb : j < b
      · rw [hg_zero j hjb, mul_zero, map_zero]
      · have hhom := (MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous (w := w) i f).mul
          (MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous (w := w) j g)
        rw [weightedComponent_of_isWeightedHomogeneous w hhom]
        exact ite_eq_right_iff.mpr fun h => (hne (by omega)).elim
  · intro hnot; exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le haN))).elim

private lemma weightedComponent_ne_zero_of_mem_support {R σ : Type*} [CommRing R]
    (w : σ → ℕ) {f : MvPolynomial σ R} {e : σ →₀ ℕ} (he : e ∈ f.support) :
    MvPolynomial.weightedHomogeneousComponent w (Finsupp.weight w e) f ≠ 0 := by
  intro h0
  have h1 := congr_arg (fun g : MvPolynomial σ R => g.coeff e) h0
  simp only [MvPolynomial.coeff_weightedHomogeneousComponent, ↓reduceIte,
    AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h1
  exact (Finsupp.mem_support_iff.mp he) h1

/-- Any unit in `MvPolynomial σ R` over an integral domain `R` is a constant `C c`. -/
lemma mvPoly_eq_C_of_isUnit {R σ : Type*} [CommRing R] [IsDomain R]
    {u : MvPolynomial σ R} (hu : IsUnit u) :
    ∃ c : R, IsUnit c ∧ u = MvPolynomial.C c := by
  classical
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  have hu0 : u ≠ 0 := hu.ne_zero
  have hv0 : v ≠ 0 := fun h => by rw [h, mul_zero] at hv; exact zero_ne_one hv
  let w1 : σ → ℕ := fun _ => 1
  obtain ⟨eu, heu, heu_max⟩ := Finset.exists_max_image u.support (Finsupp.weight w1)
    (MvPolynomial.support_nonempty.mpr hu0)
  obtain ⟨ev, hev, hev_max⟩ := Finset.exists_max_image v.support (Finsupp.weight w1)
    (MvPolynomial.support_nonempty.mpr hv0)
  set a := Finsupp.weight w1 eu
  set b := Finsupp.weight w1 ev
  have hne : MvPolynomial.weightedHomogeneousComponent w1 (a + b) (u * v) ≠ 0 := by
    rw [weightedComponent_mul_max w1 u v a b heu_max hev_max]
    exact mul_ne_zero (weightedComponent_ne_zero_of_mem_support w1 heu)
      (weightedComponent_ne_zero_of_mem_support w1 hev)
  rw [hv] at hne
  have h1hom : (1 : MvPolynomial σ R).IsWeightedHomogeneous w1 0 :=
    MvPolynomial.isWeightedHomogeneous_one R w1
  rw [weightedComponent_of_isWeightedHomogeneous w1 h1hom] at hne
  have hab0 : a + b = 0 := by
    by_contra hne0
    exact hne (ite_eq_right_iff.mpr fun h => (hne0 h.symm).elim)
  have ha0 : a = 0 := by omega
  have hu_eq : u = MvPolynomial.C (u.coeff 0) := by
    ext e
    rw [MvPolynomial.coeff_C]
    by_cases he0 : e = 0
    · subst he0; simp
    · rw [ite_eq_right_iff.mpr fun h => (he0 h.symm).elim]
      by_contra hne_c
      have hle : Finsupp.weight w1 e ≤ 0 := ha0 ▸ heu_max e (Finsupp.mem_support_iff.mpr hne_c)
      have hpos : 0 < Finsupp.weight w1 e := by
        obtain ⟨x, hx⟩ : ∃ x, e x ≠ 0 := by
          by_contra hall
          push Not at hall
          exact he0 (Finsupp.ext hall)
        have hxmem : x ∈ e.support := Finsupp.mem_support_iff.mpr hx
        have hsum : Finsupp.weight w1 e = ∑ y ∈ e.support, e y * 1 := by
          simp [Finsupp.weight_apply, Finsupp.sum, w1]
        rw [hsum]
        exact lt_of_lt_of_le (Nat.pos_of_ne_zero (by simpa using hx))
          (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hxmem)
      omega
  refine ⟨u.coeff 0, ?_, hu_eq⟩
  have hcv : v.coeff 0 * u.coeff 0 = 1 := by
    have h0 := congr_arg (fun g : MvPolynomial σ R => g.coeff 0) hv
    rw [hu_eq, MvPolynomial.C_mul', MvPolynomial.coeff_smul, smul_eq_mul,
      MvPolynomial.coeff_one] at h0
    simpa [mul_comm] using h0
  exact isUnit_iff_exists_inv.mpr ⟨v.coeff 0, by rw [mul_comm]; exact hcv⟩

/-- If `F ≠ 0` divides every `w`-weighted homogeneous component of itself over a domain, then
`F` is `w`-weighted homogeneous. -/
lemma isWeightedHomogeneous_of_dvd_components {R σ : Type*} [CommRing R] [IsDomain R]
    (w : σ → ℕ) {F : MvPolynomial σ R} (hF0 : F ≠ 0)
    (hdvd : ∀ k : ℕ, F ∣ MvPolynomial.weightedHomogeneousComponent w k F) :
    ∃ d : ℕ, F.IsWeightedHomogeneous w d := by
  classical
  have hsup : F.support.Nonempty := MvPolynomial.support_nonempty.mpr hF0
  obtain ⟨e_max, he_max, hmax⟩ := Finset.exists_max_image F.support (Finsupp.weight w) hsup
  obtain ⟨e_min, he_min, hmin⟩ := Finset.exists_min_image F.support (Finsupp.weight w) hsup
  set d_max := Finsupp.weight w e_max
  set d_min := Finsupp.weight w e_min
  set H := MvPolynomial.weightedHomogeneousComponent w d_max F
  have hH0 : H ≠ 0 := weightedComponent_ne_zero_of_mem_support w he_max
  obtain ⟨Q, hHQ⟩ := hdvd d_max
  change H = F * Q at hHQ
  have hQ0 : Q ≠ 0 := fun h => hH0 (by rw [hHQ, h, mul_zero])
  have hQsup : Q.support.Nonempty := MvPolynomial.support_nonempty.mpr hQ0
  obtain ⟨u_max, hu_max, hQmax⟩ := Finset.exists_max_image Q.support (Finsupp.weight w) hQsup
  obtain ⟨u_min, hu_min, hQmin⟩ := Finset.exists_min_image Q.support (Finsupp.weight w) hQsup
  set q_max := Finsupp.weight w u_max
  set q_min := Finsupp.weight w u_min
  have hH_hom : H.IsWeightedHomogeneous w d_max :=
    MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous (w := w) d_max F
  -- Top product `F_max * Q_max ≠ 0` lies at weight `d_max + q_max`, so `d_max + q_max = d_max`
  have htop_ne : MvPolynomial.weightedHomogeneousComponent w (d_max + q_max) H ≠ 0 := by
    rw [hHQ, weightedComponent_mul_max w F Q d_max q_max hmax hQmax]
    exact mul_ne_zero (weightedComponent_ne_zero_of_mem_support w he_max)
      (weightedComponent_ne_zero_of_mem_support w hu_max)
  rw [weightedComponent_of_isWeightedHomogeneous w hH_hom] at htop_ne
  have hqmax0 : q_max = 0 := by
    by_contra hq
    exact htop_ne (ite_eq_right_iff.mpr fun h => (hq (by omega)).elim)
  have hqmin0 : q_min = 0 := by
    have : q_min ≤ q_max := hQmax u_min hu_min
    omega
  -- Bottom product `F_min * Q_min ≠ 0` lies at weight `d_min + q_min`, so `d_min + q_min = d_max`
  set N := max d_max q_max
  have hbot_ne : MvPolynomial.weightedHomogeneousComponent w (d_min + q_min) H ≠ 0 := by
    rw [hHQ, weightedComponent_mul_min w F Q d_min q_min N hmin hQmin
      (fun e he => (hmax e he).trans (le_max_left _ _))
      (fun u hu => (hQmax u hu).trans (le_max_right _ _))
      ((hmax e_min he_min).trans (le_max_left _ _))
      ((hQmax u_min hu_min).trans (le_max_right _ _))]
    exact mul_ne_zero (weightedComponent_ne_zero_of_mem_support w he_min)
      (weightedComponent_ne_zero_of_mem_support w hu_min)
  rw [weightedComponent_of_isWeightedHomogeneous w hH_hom] at hbot_ne
  have hminmax : d_min = d_max := by
    by_contra hne
    exact hbot_ne (ite_eq_right_iff.mpr fun h => (hne (by omega)).elim)
  refine ⟨d_max, fun e hc => ?_⟩
  have h1 : Finsupp.weight w e ≤ d_max := hmax e (Finsupp.mem_support_iff.mpr hc)
  have h2 : d_min ≤ Finsupp.weight w e := hmin e (Finsupp.mem_support_iff.mpr hc)
  omega

end WeightedHelpers

section RowProperties

variable {R₀ : Type u} [CommRing R₀] [IsDomain R₀] [IsPrincipalIdealRing R₀]

/-- Row permutation automorphism on `R₀[u^{(0)}, ..., u^{(m)}]`. -/
noncomputable def permRow (R₀ : Type u) [CommRing R₀] {m : ℕ}
    (σ : Equiv.Perm (Fin (m + 1))) :
    MvPolynomial (Fin (m + 1) × Fin 4) R₀ ≃ₐ[R₀] MvPolynomial (Fin (m + 1) × Fin 4) R₀ :=
  MvPolynomial.renameEquiv R₀ (Equiv.prodCongr σ (Equiv.refl (Fin 4)))

/-- Row permutation automorphism on `L[u_{j, i}]`. -/
noncomputable def permRowAff (L : Type u) [CommRing L] {m : ℕ}
    (σ : Equiv.Perm (Fin (m + 1))) :
    MvPolynomial (Fin (m + 1) × Fin 3) L ≃ₐ[L] MvPolynomial (Fin (m + 1) × Fin 3) L :=
  MvPolynomial.renameEquiv L (Equiv.prodCongr σ (Equiv.refl (Fin 3)))

omit [IsDomain R₀] [IsPrincipalIdealRing R₀] in
lemma phiChow_permRow {𝔭 : Ideal (MvPolynomial (Fin 4) R₀)} {m : ℕ}
    (σ : Equiv.Perm (Fin (m + 1))) (G : MvPolynomial (Fin (m + 1) × Fin 4) R₀) :
    phiChow 𝔭 m (permRow R₀ σ G) = permRowAff (FuncField 𝔭) σ (phiChow 𝔭 m G) := by
  have hcomp : (phiChow 𝔭 m).toRingHom.comp (permRow R₀ σ).toAlgHom.toRingHom =
      (permRowAff (FuncField 𝔭) σ).toAlgHom.toRingHom.comp (phiChow 𝔭 m).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [permRow, permRowAff, phiChow]
    · intro p
      rcases p with ⟨j, k⟩
      refine Fin.cases ?_ (fun i => ?_) k
      · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          AlgEquiv.coe_toAlgHom, permRow, permRowAff, MvPolynomial.renameEquiv_apply,
          MvPolynomial.rename_X, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply,
          phiChow, MvPolynomial.aeval_X, Fin.cases_zero, linForm, map_neg, map_sum, map_mul,
          MvPolynomial.rename_C]
      · simp [permRow, permRowAff, phiChow]
  exact RingHom.congr_fun hcomp G

/-- Permuting rows preserves `chowForm` up to associates. -/
theorem chowForm_permRow_associated {𝔭 : Ideal (MvPolynomial (Fin 4) R₀)}
    (h𝔭 : AdmissiblePrime 𝔭) {m : ℕ} (hdim : HasDim h𝔭 m)
    (σ : Equiv.Perm (Fin (m + 1))) :
    Associated (chowForm h𝔭 hdim) (permRow R₀ σ (chowForm h𝔭 hdim)) := by
  have h0 : phiChow 𝔭 m (permRow R₀ σ (chowForm h𝔭 hdim)) = 0 := by
    rw [phiChow_permRow, (phiChow_eq_zero_iff_dvd h𝔭 hdim _).mpr (dvd_refl _), map_zero]
  have hirr : Irreducible (permRow R₀ σ (chowForm h𝔭 hdim)) :=
    (MulEquiv.irreducible_iff (permRow R₀ σ).toMulEquiv).mpr (chowForm_irreducible h𝔭 hdim)
  exact chowForm_unique h𝔭 hdim hirr h0

/-- Weight function picking out row `j` of `Fin (m + 1) × Fin 4`. -/
def rowWeight {m : ℕ} (j : Fin (m + 1)) (p : Fin (m + 1) × Fin 4) : ℕ :=
  if p.1 = j then 1 else 0

/-- Weight function picking out row `j` of `Fin (m + 1) × Fin 3`. -/
def rowWeightAff {m : ℕ} (j : Fin (m + 1)) (p : Fin (m + 1) × Fin 3) : ℕ :=
  if p.1 = j then 1 else 0

omit [IsDomain R₀] [IsPrincipalIdealRing R₀] in
lemma phiChow_isWeightedHomogeneous {𝔭 : Ideal (MvPolynomial (Fin 4) R₀)} {m : ℕ}
    (j : Fin (m + 1)) {d : ℕ} {G : MvPolynomial (Fin (m + 1) × Fin 4) R₀}
    (hG : G.IsWeightedHomogeneous (rowWeight j) d) :
    (phiChow 𝔭 m G).IsWeightedHomogeneous (rowWeightAff j) d := by
  classical
  rw [G.as_sum, map_sum]
  refine (MvPolynomial.weightedHomogeneousSubmodule (FuncField 𝔭) (rowWeightAff j) d).sum_mem
    fun e he => ?_
  have hed : Finsupp.weight (rowWeight j) e = d := hG (Finsupp.mem_support_iff.mp he)
  rw [MvPolynomial.monomial_eq, map_mul]
  have hC : (phiChow 𝔭 m (MvPolynomial.C (G.coeff e))).IsWeightedHomogeneous (rowWeightAff j) 0 := by
    rw [phiChow, MvPolynomial.aeval_C]
    change (MvPolynomial.C (algebraMap R₀ (FuncField 𝔭) (G.coeff e))).IsWeightedHomogeneous
      (rowWeightAff j) 0
    exact MvPolynomial.isWeightedHomogeneous_C (rowWeightAff j) _
  have hprod : (phiChow 𝔭 m (e.prod fun p k => MvPolynomial.X p ^ k)).IsWeightedHomogeneous
      (rowWeightAff j) (Finsupp.weight (rowWeight j) e) := by
    rw [Finsupp.prod, map_prod]
    have hsum : Finsupp.weight (rowWeight j) e = ∑ p ∈ e.support, e p * rowWeight j p := by
      simp [Finsupp.weight_apply, Finsupp.sum]
    rw [hsum]
    refine isWeightedHomogeneous_prod (rowWeightAff j) e.support _ _ fun p _ => ?_
    rw [map_pow]
    have hX : (phiChow 𝔭 m (MvPolynomial.X p)).IsWeightedHomogeneous
        (rowWeightAff j) (rowWeight j p) := by
      rcases p with ⟨j', k⟩
      refine Fin.cases ?_ (fun i => ?_) k
      · simp only [phiChow, MvPolynomial.aeval_X, Fin.cases_zero, linForm]
        refine (MvPolynomial.weightedHomogeneousSubmodule (FuncField 𝔭) (rowWeightAff j) _).neg_mem ?_
        refine (MvPolynomial.weightedHomogeneousSubmodule (FuncField 𝔭) (rowWeightAff j) _).sum_mem
          fun i _ => ?_
        have h1 : (MvPolynomial.X (j', i) : MvPolynomial (Fin (m + 1) × Fin 3) (FuncField 𝔭)).IsWeightedHomogeneous
            (rowWeightAff j) (rowWeight j (j', 0)) := by
          simpa [rowWeight, rowWeightAff] using
            MvPolynomial.isWeightedHomogeneous_X (FuncField 𝔭) (rowWeightAff j) (j', i)
        have h2 := MvPolynomial.isWeightedHomogeneous_C (rowWeightAff j) (xiAff 𝔭 i)
        simpa using h1.mul h2
      · simp only [phiChow, MvPolynomial.aeval_X, Fin.cases_succ]
        simpa [rowWeight, rowWeightAff] using
          MvPolynomial.isWeightedHomogeneous_X (FuncField 𝔭) (rowWeightAff j) (j', i)
    simpa [smul_eq_mul] using hX.pow (e p)
  have hmul := hC.mul hprod
  rwa [zero_add, hed] at hmul

omit [IsDomain R₀] [IsPrincipalIdealRing R₀] in
lemma phiChow_weightedHomogeneousComponent {𝔭 : Ideal (MvPolynomial (Fin 4) R₀)} {m : ℕ}
    (j : Fin (m + 1)) (k : ℕ) (G : MvPolynomial (Fin (m + 1) × Fin 4) R₀) :
    phiChow 𝔭 m (MvPolynomial.weightedHomogeneousComponent (rowWeight j) k G) =
      MvPolynomial.weightedHomogeneousComponent (rowWeightAff j) k (phiChow 𝔭 m G) := by
  classical
  set N := max k G.totalDegree
  have hN : ∀ e ∈ G.support, Finsupp.weight (rowWeight j) e ≤ N := by
    intro e he
    have h1 : Finsupp.weight (rowWeight j) e ≤ ∑ p ∈ e.support, e p := by
      simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
      refine Finset.sum_le_sum fun p _ => ?_
      unfold rowWeight
      split_ifs <;> omega
    have h2 : ∑ p ∈ e.support, e p ≤ G.totalDegree := MvPolynomial.le_totalDegree he
    exact (h1.trans h2).trans (le_max_right _ _)
  conv_rhs => rw [← sum_weightedHomogeneousComponent_range (rowWeight j) G N hN]
  rw [map_sum, map_sum]
  rw [Finset.sum_eq_single k]
  · have hhom := phiChow_isWeightedHomogeneous (𝔭 := 𝔭) j
      (MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous k G)
    rw [weightedComponent_of_isWeightedHomogeneous (rowWeightAff j) hhom]
    simp
  · intro i _ hne
    have hhom := phiChow_isWeightedHomogeneous (𝔭 := 𝔭) j
      (MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous i G)
    rw [weightedComponent_of_isWeightedHomogeneous (rowWeightAff j) hhom]
    exact ite_eq_right_iff.mpr fun h => (hne h).elim
  · intro hnot
    exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le (le_max_left k G.totalDegree)))).elim

/-- The Chow form is homogeneous in the last row `Fin.last m`. -/
lemma exists_chowForm_isWeightedHomogeneous_last {𝔭 : Ideal (MvPolynomial (Fin 4) R₀)}
    (h𝔭 : AdmissiblePrime 𝔭) {m : ℕ} (hdim : HasDim h𝔭 m) :
    ∃ d : ℕ, (chowForm h𝔭 hdim).IsWeightedHomogeneous (rowWeight (Fin.last m)) d := by
  refine isWeightedHomogeneous_of_dvd_components (rowWeight (Fin.last m))
    (chowForm_ne_zero h𝔭 hdim) fun k => ?_
  rw [← phiChow_eq_zero_iff_dvd h𝔭 hdim, phiChow_weightedHomogeneousComponent,
    (phiChow_eq_zero_iff_dvd h𝔭 hdim _).mpr (dvd_refl _), map_zero]

/-- The common degree `d = deg_X(𝔭)` of `chowForm h𝔭 hdim` in each row `u^{(j)}`. -/
noncomputable def chowDeg {𝔭 : Ideal (MvPolynomial (Fin 4) R₀)}
    (h𝔭 : AdmissiblePrime 𝔭) {m : ℕ} (hdim : HasDim h𝔭 m) : ℕ :=
  Classical.choose (exists_chowForm_isWeightedHomogeneous_last h𝔭 hdim)

/-- `chowForm h𝔭 hdim` is homogeneous of the SAME degree `chowDeg h𝔭 hdim` in EVERY row `j`. -/
theorem chowForm_isWeightedHomogeneous {𝔭 : Ideal (MvPolynomial (Fin 4) R₀)}
    (h𝔭 : AdmissiblePrime 𝔭) {m : ℕ} (hdim : HasDim h𝔭 m) (j : Fin (m + 1)) :
    (chowForm h𝔭 hdim).IsWeightedHomogeneous (rowWeight j) (chowDeg h𝔭 hdim) := by
  classical
  have hlast : (chowForm h𝔭 hdim).IsWeightedHomogeneous (rowWeight (Fin.last m)) (chowDeg h𝔭 hdim) :=
    Classical.choose_spec (exists_chowForm_isWeightedHomogeneous_last h𝔭 hdim)
  let σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap j (Fin.last m)
  obtain ⟨u, hu⟩ := chowForm_permRow_associated h𝔭 hdim σ
  obtain ⟨c, hc_unit, hc_eq⟩ := mvPoly_eq_C_of_isUnit u.isUnit
  -- `permRow R₀ σ F = C c * F` (up to `u⁻¹`), wait: `F * u = permRow R₀ σ F`
  have hperm_eq : permRow R₀ σ (chowForm h𝔭 hdim) = MvPolynomial.C c * chowForm h𝔭 hdim := by
    rw [← hu, hc_eq, mul_comm]
  have hperm_hom : (permRow R₀ σ (chowForm h𝔭 hdim)).IsWeightedHomogeneous
      (rowWeight j) (chowDeg h𝔭 hdim) := by
    rw [(chowForm h𝔭 hdim).as_sum, map_sum]
    refine (MvPolynomial.weightedHomogeneousSubmodule R₀ (rowWeight j) (chowDeg h𝔭 hdim)).sum_mem
      fun e he => ?_
    have hed : Finsupp.weight (rowWeight (Fin.last m)) e = chowDeg h𝔭 hdim :=
      hlast (Finsupp.mem_support_iff.mp he)
    rw [permRow, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_monomial]
    have hwt : Finsupp.weight (rowWeight j)
        (Finsupp.mapDomain (Equiv.prodCongr σ (Equiv.refl (Fin 4))) e) = chowDeg h𝔭 hdim := by
      rw [← hed]
      simp only [Finsupp.weight_apply]
      rw [Finsupp.sum_mapDomain_index_inj (Equiv.prodCongr σ (Equiv.refl (Fin 4))).injective]
      refine Finsupp.sum_congr fun p _ => ?_
      rcases p with ⟨j', k⟩
      simp only [Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, rowWeight]
      have hiff : σ j' = j ↔ j' = Fin.last m := by
        simp [σ, Equiv.swap_apply_eq_iff]
      by_cases h : j' = Fin.last m
      · subst h; simp [σ]
      · simp [h, mt hiff.mp h]
    intro e' hc'
    rw [MvPolynomial.coeff_monomial] at hc'
    split_ifs at hc' with heq
    · subst heq; exact hwt
    · exact (hc' rfl).elim
  rw [hperm_eq] at hperm_hom
  intro e he
  have hce : (MvPolynomial.C c * chowForm h𝔭 hdim).coeff e ≠ 0 := by
    rw [MvPolynomial.coeff_C_mul]
    exact mul_ne_zero hc_unit.ne_zero he
  exact hperm_hom hce

/-- Row-shear automorphism `u^{(j)} ↦ u^{(j)} + u^{(m)}` on `R₀[u^{(0)}, ..., u^{(m)}]`. -/
noncomputable def shearRow (R₀ : Type u) [CommRing R₀] {m : ℕ} (j : Fin m) :
    MvPolynomial (Fin (m + 1) × Fin 4) R₀ ≃ₐ[R₀] MvPolynomial (Fin (m + 1) × Fin 4) R₀ :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval fun p : Fin (m + 1) × Fin 4 =>
      if p.1 = j.castSucc then MvPolynomial.X p + MvPolynomial.X (Fin.last m, p.2)
      else MvPolynomial.X p)
    (MvPolynomial.aeval fun p : Fin (m + 1) × Fin 4 =>
      if p.1 = j.castSucc then MvPolynomial.X p - MvPolynomial.X (Fin.last m, p.2)
      else MvPolynomial.X p)
    (by
      ext ⟨j', k⟩
      simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.id_apply, MvPolynomial.aeval_X]
      split_ifs with h
      · have hne : Fin.last m ≠ j.castSucc := (Fin.castSucc_lt_last j).ne'
        simp [h, hne]
      · simp [h])
    (by
      ext ⟨j', k⟩
      simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.id_apply, MvPolynomial.aeval_X]
      split_ifs with h
      · have hne : Fin.last m ≠ j.castSucc := (Fin.castSucc_lt_last j).ne'
        simp [h, hne]
      · simp [h])

/-- Corresponding row-shear automorphism on `L[u_{k, i}]`. -/
noncomputable def shearRowAff (L : Type u) [CommRing L] {m : ℕ} (j : Fin m) :
    MvPolynomial (Fin (m + 1) × Fin 3) L →ₐ[L] MvPolynomial (Fin (m + 1) × Fin 3) L :=
  MvPolynomial.aeval fun p : Fin (m + 1) × Fin 3 =>
    if p.1 = j.castSucc then MvPolynomial.X p + MvPolynomial.X (Fin.last m, p.2)
    else MvPolynomial.X p

omit [IsDomain R₀] [IsPrincipalIdealRing R₀] in
lemma phiChow_shearRow {𝔭 : Ideal (MvPolynomial (Fin 4) R₀)} {m : ℕ} (j : Fin m)
    (G : MvPolynomial (Fin (m + 1) × Fin 4) R₀) :
    phiChow 𝔭 m (shearRow R₀ j G) = shearRowAff (FuncField 𝔭) j (phiChow 𝔭 m G) := by
  have hcomp : (phiChow 𝔭 m).toRingHom.comp (shearRow R₀ j).toAlgHom.toRingHom =
      (shearRowAff (FuncField 𝔭) j).toRingHom.comp (phiChow 𝔭 m).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [shearRow, shearRowAff, phiChow]
    · intro p
      rcases p with ⟨j', k⟩
      refine Fin.cases ?_ (fun i => ?_) k
      · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          AlgEquiv.coe_toAlgHom, shearRow, AlgEquiv.ofAlgHom_apply, MvPolynomial.aeval_X,
          phiChow, Fin.cases_zero]
        split_ifs with h
        · subst h
          simp only [map_add, MvPolynomial.aeval_X, Fin.cases_zero, linForm, map_neg, map_sum,
            map_mul, shearRowAff, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, ↓reduceIte]
          rw [← neg_add, ← Finset.sum_add_distrib]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
        · simp only [MvPolynomial.aeval_X, Fin.cases_zero, linForm, map_neg, map_sum, map_mul,
            shearRowAff, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, h, ↓reduceIte]
      · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          AlgEquiv.coe_toAlgHom, shearRow, AlgEquiv.ofAlgHom_apply, MvPolynomial.aeval_X,
          phiChow, Fin.cases_succ, shearRowAff]
        split_ifs with h
        · simp [h]
        · simp
  exact RingHom.congr_fun hcomp G

theorem chowForm_shearRow_associated {𝔭 : Ideal (MvPolynomial (Fin 4) R₀)}
    (h𝔭 : AdmissiblePrime 𝔭) {m : ℕ} (hdim : HasDim h𝔭 m) (j : Fin m) :
    Associated (chowForm h𝔭 hdim) (shearRow R₀ j (chowForm h𝔭 hdim)) := by
  have h0 : phiChow 𝔭 m (shearRow R₀ j (chowForm h𝔭 hdim)) = 0 := by
    rw [phiChow_shearRow, (phiChow_eq_zero_iff_dvd h𝔭 hdim _).mpr (dvd_refl _), map_zero]
  have hirr : Irreducible (shearRow R₀ j (chowForm h𝔭 hdim)) :=
    (MulEquiv.irreducible_iff (shearRow R₀ j).toMulEquiv).mpr (chowForm_irreducible h𝔭 hdim)
  exact chowForm_unique h𝔭 hdim hirr h0

/-- Evaluation of the last row `u^{(m)}` at `(1, 0, 0, 0)`, extracting the `u_{m, 0}^d`-coefficient
`c_𝔭 ∈ R₀[u^{(0)}, ..., u^{(m-1)}]`. -/
noncomputable def evalLastAtE0 (R₀ : Type u) [CommRing R₀] (m : ℕ) :
    MvPolynomial (Fin (m + 1) × Fin 4) R₀ →ₐ[R₀] MvPolynomial (Fin m × Fin 4) R₀ :=
  MvPolynomial.aeval fun p : Fin (m + 1) × Fin 4 =>
    Fin.lastCases
      (Fin.cases 1 (fun _ => 0) p.2)
      (fun j => MvPolynomial.X (j, p.2))
      p.1

/-- The leading coefficient `c_𝔭 ∈ R₀[u^{(0)}, ..., u^{(m-1)}]` of `u_{m, 0}^d` in `chowForm`. -/
noncomputable def chowLead {𝔭 : Ideal (MvPolynomial (Fin 4) R₀)}
    (h𝔭 : AdmissiblePrime 𝔭) {m : ℕ} (hdim : HasDim h𝔭 m) :
    MvPolynomial (Fin m × Fin 4) R₀ :=
  evalLastAtE0 R₀ m (chowForm h𝔭 hdim)

/-- A univariate polynomial over a char-0 integral domain invariant under `X ↦ X + 1` up to a
scalar factor `c` must be constant. -/
private lemma poly_natDegree_eq_zero_of_comp_X_add_one {A : Type*} [CommRing A] [IsDomain A]
    [CharZero A] {p : Polynomial A} {c : A} (hp : p ≠ 0)
    (h : p.comp (Polynomial.X + 1) = Polynomial.C c * p) : p.natDegree = 0 := by
  by_contra hpos
  set n := p.natDegree
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hpos
  have hX1_eq : (Polynomial.X + 1 : Polynomial A) = Polynomial.X + Polynomial.C 1 := by simp
  have hX1_deg : (Polynomial.X + 1 : Polynomial A).natDegree = 1 := by
    rw [hX1_eq, Polynomial.natDegree_X_add_C]
  have hX1_monic : (Polynomial.X + 1 : Polynomial A).Monic := by
    rw [hX1_eq]; exact Polynomial.monic_X_add_C 1
  -- Compare `X^n` coefficient: `p.leadingCoeff = c * p.leadingCoeff`, so `c = 1`
  have hlead_comp : (p.comp (Polynomial.X + 1)).coeff n = p.coeff n := by
    have hdeg_comp : (p.comp (Polynomial.X + 1)).natDegree = n := by
      rw [Polynomial.natDegree_comp, hX1_deg, mul_one]
    have hlc := Polynomial.leadingCoeff_comp (by omega : (Polynomial.X + 1 : Polynomial A).natDegree ≠ 0) (p := p)
    rw [Polynomial.leadingCoeff, hdeg_comp] at hlc
    rw [hlc, hX1_monic.leadingCoeff, one_pow, mul_one, Polynomial.leadingCoeff]
  have hcn := congr_arg (fun q : Polynomial A => q.coeff n) h
  rw [hlead_comp, Polynomial.coeff_C_mul] at hcn
  have hlc_ne : p.coeff n ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
  have hc1 : c = 1 := mul_right_cancel₀ hlc_ne (by rw [one_mul]; exact hcn.symm)
  rw [hc1, map_one, one_mul] at h
  -- Compare `X^(n-1)` coefficient of `p(X + 1) = p(X)`: LHS = p.coeff (n-1) + n * p.coeff n
  have hsub : (p.comp (Polynomial.X + 1)).coeff (n - 1) =
      p.coeff (n - 1) + (n : A) * p.coeff n := by
    have hp_sum : (p.comp (Polynomial.X + 1)).coeff (n - 1) =
        ∑ i ∈ Finset.range (n + 1), p.coeff i * ((Polynomial.X + 1 : Polynomial A) ^ i).coeff (n - 1) := by
      conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
      simp only [Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
        Polynomial.X_comp]
      change (Polynomial.lcoeff A (n - 1)) (∑ i ∈ Finset.range (n + 1), _) = _
      rw [map_sum]
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul]
    rw [hp_sum]
    have hlow : ∑ i ∈ Finset.range (n - 1),
        p.coeff i * ((Polynomial.X + 1 : Polynomial A) ^ i).coeff (n - 1) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hilt : i < n - 1 := Finset.mem_range.mp hi
      have hdeg_i : ((Polynomial.X + 1 : Polynomial A) ^ i).natDegree ≤ i :=
        (Polynomial.natDegree_pow_le).trans (by rw [hX1_deg, mul_one])
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg_i hilt), mul_zero]
    have hn_eq : n - 1 + 1 = n := Nat.sub_add_cancel hn1
    have hcoeff_n1 : ((Polynomial.X + 1 : Polynomial A) ^ (n - 1)).coeff (n - 1) = 1 := by
      have hmon : ((Polynomial.X + 1 : Polynomial A) ^ (n - 1)).Monic := hX1_monic.pow (n - 1)
      have hdeg : ((Polynomial.X + 1 : Polynomial A) ^ (n - 1)).natDegree = n - 1 := by
        rw [Polynomial.natDegree_pow, hX1_deg, mul_one]
      simpa [Polynomial.leadingCoeff, hdeg] using hmon.leadingCoeff
    have hcoeff_n : ((Polynomial.X + 1 : Polynomial A) ^ n).coeff (n - 1) = (n : A) := by
      rw [add_pow]
      change (Polynomial.lcoeff A (n - 1)) (∑ k ∈ Finset.range (n + 1), _) = _
      rw [map_sum]
      simp only [Polynomial.lcoeff_apply, one_pow, mul_one]
      rw [Finset.sum_eq_single (n - 1)]
      · rw [mul_comm, ← Polynomial.C_eq_natCast, Polynomial.coeff_C_mul_X_pow]
        simp [Nat.choose_symm_of_eq_add (show n = (n - 1) + 1 by omega)]
      · intro k _ hne
        rw [mul_comm, ← Polynomial.C_eq_natCast, Polynomial.coeff_C_mul_X_pow]
        exact ite_eq_right_iff.mpr fun h => (hne h.symm).elim
      · intro hnot
        exact (hnot (Finset.mem_range.mpr (by omega))).elim
    have hprev : ∑ i ∈ Finset.range n,
        p.coeff i * ((Polynomial.X + 1 : Polynomial A) ^ i).coeff (n - 1) =
        p.coeff (n - 1) := by
      have hr : Finset.range n = Finset.range ((n - 1) + 1) := congr_arg Finset.range hn_eq.symm
      rw [hr, Finset.sum_range_succ, hlow, zero_add, hcoeff_n1, mul_one]
    rw [Finset.sum_range_succ, hprev, hcoeff_n, mul_comm]
  have h1 := congr_arg (fun q : Polynomial A => q.coeff (n - 1)) h
  rw [hsub] at h1
  have h0 : (n : A) * p.coeff n = 0 := by linear_combination h1
  rcases mul_eq_zero.mp h0 with hn0 | hlc0
  · exact (Nat.cast_ne_zero.mpr (by omega : n ≠ 0)) hn0
  · exact hlc_ne hlc0

/-- Key theorem: over a char-0 PID `R₀`, the leading coefficient `chowLead h𝔭 hdim` does NOT
depend on `u_{j, 0}` for ANY `j : Fin m`! -/
theorem chowLead_indep_u0 [CharZero R₀] {𝔭 : Ideal (MvPolynomial (Fin 4) R₀)}
    (h𝔭 : AdmissiblePrime 𝔭) {m : ℕ} (hdim : HasDim h𝔭 m) (j : Fin m) :
    ∀ e ∈ (chowLead h𝔭 hdim).support, e (j, 0) = 0 := by
  classical
  by_cases hlead0 : chowLead h𝔭 hdim = 0
  · intro e he; rw [hlead0, MvPolynomial.support_zero] at he; exact (Finset.notMem_empty e he).elim
  obtain ⟨u, hu⟩ := chowForm_shearRow_associated h𝔭 hdim j
  obtain ⟨c, _, hc_eq⟩ := mvPoly_eq_C_of_isUnit u.isUnit
  have hshear_eq : shearRow R₀ j (chowForm h𝔭 hdim) = MvPolynomial.C c * chowForm h𝔭 hdim := by
    rw [← hu, hc_eq, mul_comm]
  have heval_C : ∀ a : R₀, evalLastAtE0 R₀ m (MvPolynomial.C a) = MvPolynomial.C a := fun a => by
    rw [evalLastAtE0, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
  have heval := congr_arg (evalLastAtE0 R₀ m) hshear_eq
  rw [map_mul, heval_C] at heval
  -- Define `shiftJ` shifting ONLY `X (j, 0) ↦ X (j, 0) + 1`, and `polyU0` sending `X (j, 0) ↦ Polynomial.X`
  let shiftJ : MvPolynomial (Fin m × Fin 4) R₀ →ₐ[R₀] MvPolynomial (Fin m × Fin 4) R₀ :=
    MvPolynomial.aeval fun q : Fin m × Fin 4 =>
      if q = (j, 0) then MvPolynomial.X q + 1 else MvPolynomial.X q
  let polyU0 : MvPolynomial (Fin m × Fin 4) R₀ →ₐ[R₀]
      Polynomial (MvPolynomial (Fin m × Fin 4) R₀) :=
    MvPolynomial.aeval fun q : Fin m × Fin 4 =>
      if q = (j, 0) then Polynomial.X else Polynomial.C (MvPolynomial.X q)
  have hcomm : (evalLastAtE0 R₀ m).comp (shearRow R₀ j).toAlgHom =
      shiftJ.comp (evalLastAtE0 R₀ m) := by
    ext ⟨j', k⟩
    simp only [AlgHom.coe_comp, Function.comp_apply, AlgEquiv.coe_toAlgHom, shearRow,
      AlgEquiv.ofAlgHom_apply, MvPolynomial.aeval_X]
    refine Fin.lastCases ?_ (fun j'' => ?_) j'
    · have hne : Fin.last m ≠ j.castSucc := (Fin.castSucc_lt_last j).ne'
      simp only [hne, ↓reduceIte, evalLastAtE0, MvPolynomial.aeval_X, Fin.lastCases_last]
      refine Fin.cases (by simp) (fun _ => by simp) k
    · by_cases hj : j'' = j
      · subst hj
        simp only [↓reduceIte, map_add, evalLastAtE0, MvPolynomial.aeval_X, Fin.lastCases_castSucc,
          Fin.lastCases_last, shiftJ]
        refine Fin.cases (by simp) (fun i => by simp) k
      · have hne : j''.castSucc ≠ j.castSucc := fun h => hj (Fin.castSucc_injective m h)
        simp only [hne, ↓reduceIte, evalLastAtE0, MvPolynomial.aeval_X, Fin.lastCases_castSucc,
          shiftJ]
        have hqne : (j'', k) ≠ (j, 0) := fun h => hj (congr_arg Prod.fst h)
        simp [hqne]
  have hshift_lead : shiftJ (chowLead h𝔭 hdim) = MvPolynomial.C c * chowLead h𝔭 hdim := by
    have h1 := AlgHom.congr_fun hcomm (chowForm h𝔭 hdim)
    change evalLastAtE0 R₀ m (shearRow R₀ j (chowForm h𝔭 hdim)) = shiftJ (chowLead h𝔭 hdim) at h1
    rw [← h1]
    exact heval
  have hpolyU0_C : ∀ a : R₀, polyU0 (MvPolynomial.C a) = Polynomial.C (MvPolynomial.C a) := fun a => by
    change MvPolynomial.aeval _ (MvPolynomial.C a) = _
    rw [MvPolynomial.aeval_C, IsScalarTower.algebraMap_apply R₀ (MvPolynomial (Fin m × Fin 4) R₀),
      Polynomial.algebraMap_eq, MvPolynomial.algebraMap_eq]
  have hpolyU0_shift : ∀ g : MvPolynomial (Fin m × Fin 4) R₀,
      polyU0 (shiftJ g) = (polyU0 g).comp (Polynomial.X + 1) := by
    intro g
    induction g using MvPolynomial.induction_on with
    | C a =>
      have h1 : shiftJ (MvPolynomial.C a) = MvPolynomial.C a := by
        change MvPolynomial.aeval _ (MvPolynomial.C a) = _
        rw [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
      rw [h1, hpolyU0_C, Polynomial.C_comp]
    | add g₁ g₂ ih₁ ih₂ =>
      rw [map_add, map_add, map_add, Polynomial.add_comp, ih₁, ih₂]
    | mul_X g q ih =>
      rw [map_mul, map_mul, map_mul, Polynomial.mul_comp, ih]
      refine congr_arg ((polyU0 g).comp (Polynomial.X + 1) * ·) ?_
      by_cases hq : q = (j, 0)
      · subst hq
        have hs : shiftJ (MvPolynomial.X (j, (0 : Fin 4))) = MvPolynomial.X (j, 0) + 1 := by
          change MvPolynomial.aeval _ _ = _; simp
        have hp : polyU0 (MvPolynomial.X (j, (0 : Fin 4))) = Polynomial.X := by
          change MvPolynomial.aeval _ _ = _; simp
        rw [hs, map_add, map_one, hp, Polynomial.X_comp]
      · have hs : shiftJ (MvPolynomial.X q) = MvPolynomial.X q := by
          change MvPolynomial.aeval _ _ = _; simp [hq]
        have hp : polyU0 (MvPolynomial.X q) = Polynomial.C (MvPolynomial.X q) := by
          change MvPolynomial.aeval _ _ = _; simp [hq]
        rw [hs, hp, Polynomial.C_comp]
  have hpolyU0_eval : ∀ g : MvPolynomial (Fin m × Fin 4) R₀,
      (polyU0 g).eval (MvPolynomial.X (j, 0)) = g := by
    intro g
    induction g using MvPolynomial.induction_on with
    | C a => rw [hpolyU0_C, Polynomial.eval_C]
    | add g₁ g₂ ih₁ ih₂ => rw [map_add, Polynomial.eval_add, ih₁, ih₂]
    | mul_X g q ih =>
      rw [map_mul, Polynomial.eval_mul, ih]
      refine congr_arg (g * ·) ?_
      by_cases hq : q = (j, 0)
      · subst hq
        have hp : polyU0 (MvPolynomial.X (j, (0 : Fin 4))) = Polynomial.X := by
          change MvPolynomial.aeval _ _ = _; simp
        rw [hp, Polynomial.eval_X]
      · have hp : polyU0 (MvPolynomial.X q) = Polynomial.C (MvPolynomial.X q) := by
          change MvPolynomial.aeval _ _ = _; simp [hq]
        rw [hp, Polynomial.eval_C]
  set p := polyU0 (chowLead h𝔭 hdim)
  have hp0 : p ≠ 0 := fun h => hlead0 (by
    rw [← hpolyU0_eval (chowLead h𝔭 hdim)]
    change p.eval (MvPolynomial.X (j, 0)) = 0
    rw [h, Polynomial.eval_zero])
  have hp_comp : p.comp (Polynomial.X + 1) = Polynomial.C (MvPolynomial.C c) * p := by
    rw [← hpolyU0_shift, hshift_lead, map_mul, hpolyU0_C]
  have hp_deg0 : p.natDegree = 0 := poly_natDegree_eq_zero_of_comp_X_add_one hp0 hp_comp
  -- Compute `polyU0` on each monomial: `polyU0 (monomial u a) = C (monomial (u.erase (j, 0)) a) * X ^ (u (j, 0))`
  have hpolyU0_mon : ∀ (u : (Fin m × Fin 4) →₀ ℕ) (a : R₀),
      polyU0 (MvPolynomial.monomial u a) =
        Polynomial.C (MvPolynomial.monomial (u.erase (j, 0)) a) * Polynomial.X ^ (u (j, 0)) := by
    intro u a
    rw [MvPolynomial.monomial_eq, map_mul, hpolyU0_C, Finsupp.prod, map_prod]
    rw [MvPolynomial.monomial_eq, Polynomial.C_mul, mul_assoc]
    congr 1
    rw [Finsupp.prod]
    have hsup_eq : (u.erase (j, 0)).support = u.support.erase (j, 0) := Finsupp.support_erase
    rw [hsup_eq, map_prod]
    by_cases hmem : (j, (0 : Fin 4)) ∈ u.support
    · rw [← Finset.mul_prod_erase u.support _ hmem, mul_comm]
      congr 1
      · refine Finset.prod_congr rfl fun q hq => ?_
        have hqne : q ≠ (j, 0) := (Finset.mem_erase.mp hq).1
        have hp : polyU0 (MvPolynomial.X q) = Polynomial.C (MvPolynomial.X q) := by
          change MvPolynomial.aeval _ _ = _; simp [hqne]
        rw [map_pow, hp, ← map_pow, Finsupp.erase_ne hqne]
      · have hp : polyU0 (MvPolynomial.X (j, (0 : Fin 4))) = Polynomial.X := by
          change MvPolynomial.aeval _ _ = _; simp
        rw [map_pow, hp]
    · have hu0 : u (j, 0) = 0 := Finsupp.notMem_support_iff.mp hmem
      rw [hu0, pow_zero, mul_one, Finset.erase_eq_of_notMem hmem]
      refine Finset.prod_congr rfl fun q hq => ?_
      have hqne : q ≠ (j, 0) := fun h => hmem (h ▸ hq)
      have hp : polyU0 (MvPolynomial.X q) = Polynomial.C (MvPolynomial.X q) := by
        change MvPolynomial.aeval _ _ = _; simp [hqne]
      rw [map_pow, hp, ← map_pow, Finsupp.erase_ne hqne]
  -- Now if `e ∈ (chowLead).support` had `e (j, 0) > 0`, `p.coeff (e (j, 0)) = 0`, contradicting
  -- that the `(e.erase (j, 0))`-coeff of `p.coeff (e (j, 0))` equals `(chowLead).coeff e ≠ 0`!
  intro e he
  by_contra hej
  have hgt : p.natDegree < e (j, 0) := by rw [hp_deg0]; exact Nat.pos_of_ne_zero hej
  have hp_k0 : p.coeff (e (j, 0)) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hgt
  have hcoeff_k : p.coeff (e (j, 0)) =
      ∑ u ∈ (chowLead h𝔭 hdim).support,
        if u (j, 0) = e (j, 0) then
          MvPolynomial.monomial (u.erase (j, 0)) ((chowLead h𝔭 hdim).coeff u)
        else 0 := by
    change (Polynomial.lcoeff _ (e (j, 0))) (polyU0 (chowLead h𝔭 hdim)) = _
    conv_lhs => rw [(chowLead h𝔭 hdim).as_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Polynomial.lcoeff_apply, hpolyU0_mon, Polynomial.coeff_C_mul_X_pow]
    by_cases hu : u (j, 0) = e (j, 0)
    · simp [hu]
    · simp [hu, Ne.symm hu]
  have h0 : (p.coeff (e (j, 0))).coeff (e.erase (j, 0)) = 0 := by
    rw [hp_k0, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  rw [hcoeff_k] at h0
  change (MvPolynomial.lcoeff R₀ (e.erase (j, 0))) (∑ u ∈ _, _) = 0 at h0
  rw [map_sum] at h0
  rw [Finset.sum_eq_single e] at h0
  · simp [MvPolynomial.lcoeff_apply] at h0
    exact (Finsupp.mem_support_iff.mp he) h0
  · intro u _ hne
    rw [MvPolynomial.lcoeff_apply]
    split_ifs with hu
    · rw [MvPolynomial.coeff_monomial]
      refine ite_eq_right_iff.mpr fun herase => (hne ?_).elim
      ext q
      by_cases hq : q = (j, 0)
      · subst hq; exact hu
      · have := DFunLike.congr_fun herase q
        simpa [Finsupp.erase_ne hq] using this
    · simp
  · intro hnot; exact (hnot he).elim

end RowProperties

end Nesterenko1996.ChowForm
