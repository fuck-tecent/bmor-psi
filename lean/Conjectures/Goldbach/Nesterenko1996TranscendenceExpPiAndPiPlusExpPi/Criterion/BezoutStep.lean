import Conjectures.Goldbach.Nesterenko1996TranscendenceExpPiAndPiPlusExpPi.Criterion.ArchimedeanBezout

/-!
# Archimedean Bézout Step Theorems & Lower Bound from Ideal Membership

Completes the elementary (zero-integral!) archimedean Bézout framework:
1. Continuous perturbation `u_ε = (1 - ε) u + ε v` removing the `chowLead(u) ≠ 0` hypothesis
   from `pointwise_fischer_and_resultant_at_good_u` and `pointwise_eval_mul_delta_at_good_u`.
2. `chowSkewNorm_ge_of_mem`: lower bound on `chowSkewNorm ω h𝔭 hdim` from any homogeneous
   `B ∈ 𝔭` with `B(ω) ≠ 0` (also proving `0 < chowSkewNorm ω h𝔭 hdim`).
3. `archimedean_bezout_step` (`m = m' + 1`) and `archimedean_bezout_dim0` (`m = 0`), combining
   discrete Parseval on roots of unity with `l1Norm_prod_le_of_eq_C_mul_prod` and
   `resultant_factorization` / `resultant_dim0_eq_C`.
-/

namespace Nesterenko1996.Criterion

open MvPolynomial Nesterenko1996.ChowForm

section ContinuousPerturbation

/-- Linear interpolation `u_ε = (1 - ε) u + ε v` in `ℂ^{m × 4}`. -/
def interpVec {m : ℕ} (u v : Fin m × Fin 4 → ℂ) (ε : ℝ) : Fin m × Fin 4 → ℂ :=
  fun p => ((1 - ε : ℝ) : ℂ) * u p + (ε : ℂ) * v p

lemma interpVec_zero {m : ℕ} (u v : Fin m × Fin 4 → ℂ) : interpVec u v 0 = u := by
  funext p; simp [interpVec]

lemma interpVec_one {m : ℕ} (u v : Fin m × Fin 4 → ℂ) : interpVec u v 1 = v := by
  funext p; simp [interpVec]

lemma continuous_interpVec {m : ℕ} (u v : Fin m × Fin 4 → ℂ) (p : Fin m × Fin 4) :
    Continuous fun ε : ℝ => interpVec u v ε p := by
  dsimp only [interpVec]
  fun_prop

/-- Existence of a perturbation direction `v` and radius `ε₀ > 0` such that `chowLead(u_ε) ≠ 0`
for all `ε ∈ (0, ε₀)`. -/
lemma exists_perturbation_lead_ne_zero {𝔭 : Ideal (MvPolynomial (Fin 4) ℤ)}
    (h𝔭 : AdmissiblePrime 𝔭) {m : ℕ} (hdim : HasDim h𝔭 m) (u : Fin m × Fin 4 → ℂ) :
    ∃ (v : Fin m × Fin 4 → ℂ) (ε₀ : ℝ), 0 < ε₀ ∧
      ∀ ε : ℝ, 0 < ε → ε < ε₀ →
        MvPolynomial.eval₂ (Int.castRingHom ℂ) (interpVec u v ε) (chowLead h𝔭 hdim) ≠ 0 := by
  classical
  have hne : (chowLead h𝔭 hdim).map (Int.castRingHom ℂ) ≠ 0 := fun h0 =>
    chowLead_ne_zero h𝔭 hdim
      (MvPolynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective (h0.trans (map_zero _).symm))
  obtain ⟨v, hv⟩ : ∃ v : Fin m × Fin 4 → ℂ,
      MvPolynomial.eval₂ (Int.castRingHom ℂ) v (chowLead h𝔭 hdim) ≠ 0 := by
    by_contra hall; push Not at hall
    apply hne
    refine mvPoly_eq_zero_of_eval_eq_zero fun x => ?_
    rw [MvPolynomial.eval_map]; exact hall x
  let poly : Polynomial ℂ :=
    MvPolynomial.eval₂ (Polynomial.C.comp (Int.castRingHom ℂ))
      (fun p => (1 - Polynomial.X) * Polynomial.C (u p) + Polynomial.X * Polynomial.C (v p))
      (chowLead h𝔭 hdim)
  have hpoly_eval : ∀ ε : ℝ, poly.eval (ε : ℂ) =
      MvPolynomial.eval₂ (Int.castRingHom ℂ) (interpVec u v ε) (chowLead h𝔭 hdim) := fun ε => by
    have hcomp : (Polynomial.evalRingHom (ε : ℂ)).comp
        (MvPolynomial.eval₂Hom (Polynomial.C.comp (Int.castRingHom ℂ))
          (fun p : Fin m × Fin 4 =>
            (1 - Polynomial.X) * Polynomial.C (u p) + Polynomial.X * Polynomial.C (v p))) =
        MvPolynomial.eval₂Hom (Int.castRingHom ℂ) (interpVec u v ε) := by
      apply MvPolynomial.ringHom_ext
      · intro n; simp
      · intro p; simp [interpVec]; ring
    exact RingHom.congr_fun hcomp (chowLead h𝔭 hdim)
  have hpoly_ne : poly ≠ 0 := by
    intro h0
    have h1 := hpoly_eval 1
    rw [h0, Polynomial.eval_zero, interpVec_one] at h1
    exact hv h1.symm
  let posRoots : Finset ℂ := poly.roots.toFinset.filter fun z : ℂ => 0 < z.re
  by_cases hne_pos : posRoots.Nonempty
  · set ε₀ : ℝ := posRoots.inf' hne_pos (fun z : ℂ => z.re)
    have hε₀_pos : 0 < ε₀ := by
      rw [Finset.lt_inf'_iff]
      intro z hz
      exact (Finset.mem_filter.mp hz).2
    refine ⟨v, ε₀, hε₀_pos, fun ε hε0 hεlt hzero => ?_⟩
    have hrt : (ε : ℂ) ∈ poly.roots :=
      (Polynomial.mem_roots hpoly_ne).mpr ((hpoly_eval ε).trans hzero)
    have hmem : (ε : ℂ) ∈ posRoots :=
      Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hrt, by simpa using hε0⟩
    have hle : ε₀ ≤ ((ε : ℂ)).re := Finset.inf'_le (fun z : ℂ => z.re) hmem
    simp only [Complex.ofReal_re] at hle
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hne_pos
    refine ⟨v, 1, zero_lt_one, fun ε hε0 _ hzero => ?_⟩
    have hrt : (ε : ℂ) ∈ poly.roots :=
      (Polynomial.mem_roots hpoly_ne).mpr ((hpoly_eval ε).trans hzero)
    have hmem : (ε : ℂ) ∈ posRoots :=
      Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hrt, by simpa using hε0⟩
    rw [hne_pos] at hmem
    exact Finset.notMem_empty _ hmem

private lemma cont_finset_sum {ι α : Type*} [TopologicalSpace α] [AddCommMonoid α] [ContinuousAdd α]
    (s : Finset ι) (f : ι → ℝ → α) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun ε => ∑ i ∈ s, f i ε := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuous_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma cont_finset_prod {ι α : Type*} [TopologicalSpace α] [CommMonoid α] [ContinuousMul α]
    (s : Finset ι) (f : ι → ℝ → α) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun ε => ∏ i ∈ s, f i ε := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact continuous_const
  | @insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma continuous_eval₂_interpVec {m : ℕ} (u v : Fin m × Fin 4 → ℂ) (P : R1 ℤ m) :
    Continuous fun ε : ℝ => MvPolynomial.eval₂ (Int.castRingHom ℂ) (interpVec u v ε) P := by
  have heq : (fun ε : ℝ => MvPolynomial.eval₂ (Int.castRingHom ℂ) (interpVec u v ε) P) =
      fun ε => ∑ e ∈ P.support, ((P.coeff e : ℤ) : ℂ) * ∏ p : Fin m × Fin 4, (interpVec u v ε p) ^ e p := by
    funext ε; rw [MvPolynomial.eval₂_eq']; rfl
  rw [heq]
  refine cont_finset_sum _ _ fun e _ => Continuous.mul continuous_const ?_
  refine cont_finset_prod _ _ fun p _ => (continuous_interpVec u v p).pow _

/-- Generic continuity of `ε ↦ l1Norm (evalLast L (interpVec u v ε) F)` for linear forms `L`. -/
lemma continuous_l1Norm_lastRow {n m d : ℕ} (L : Fin 4 → MvPolynomial (Fin n) ℂ)
    (hL : ∀ k, (L k).IsHomogeneous 1)
    {F : MvPolynomial (Fin (m + 1) × Fin 4) ℤ}
    (hF_last : ∀ e ∈ F.support, ∑ k : Fin 4, e (Fin.last m, k) = d)
    (u v : Fin m × Fin 4 → ℂ) :
    Continuous fun ε : ℝ =>
      l1Norm (MvPolynomial.eval₂ (MvPolynomial.C.comp (Int.castRingHom ℂ))
        (fun p => Fin.lastCases (L p.2) (fun j => MvPolynomial.C (interpVec u v ε (j, p.2))) p.1) F) := by
  classical
  let box : Finset (Fin n →₀ ℕ) :=
    (Fintype.piFinset fun _ : Fin n => Finset.range (d + 1)).image Finsupp.equivFunOnFinite.symm
  let P : ℝ → MvPolynomial (Fin n) ℂ := fun ε =>
    MvPolynomial.eval₂ (MvPolynomial.C.comp (Int.castRingHom ℂ))
      (fun p => Fin.lastCases (L p.2) (fun j => MvPolynomial.C (interpVec u v ε (j, p.2))) p.1) F
  have hP_hom : ∀ ε : ℝ, (P ε).IsHomogeneous d := fun ε => by
    dsimp only [P]
    rw [MvPolynomial.eval₂_eq']
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun e he => ?_
    have hprod_split :
        (∏ p : Fin (m + 1) × Fin 4,
          Fin.lastCases (L p.2) (fun j => MvPolynomial.C (interpVec u v ε (j, p.2))) p.1 ^ e p) =
        (∏ j : Fin m, ∏ k : Fin 4, MvPolynomial.C (interpVec u v ε (j, k)) ^ e (j.castSucc, k)) *
        (∏ k : Fin 4, L k ^ e (Fin.last m, k)) := by
      rw [Fintype.prod_prod_type, Fin.prod_univ_castSucc]; simp
    rw [hprod_split, ← mul_assoc]
    have hC0 : (((MvPolynomial.C.comp (Int.castRingHom ℂ)) (F.coeff e) : MvPolynomial (Fin n) ℂ) *
        ∏ j : Fin m, ∏ k : Fin 4, (MvPolynomial.C (interpVec u v ε (j, k)) : MvPolynomial (Fin n) ℂ) ^
          e (j.castSucc, k)).IsHomogeneous 0 := by
      have h1 : ∀ j : Fin m, (∏ k : Fin 4,
          (MvPolynomial.C (interpVec u v ε (j, k)) : MvPolynomial (Fin n) ℂ) ^ e (j.castSucc, k)).IsHomogeneous 0 := fun j => by
        have hgen : ∀ s : Finset (Fin 4),
            (∏ k ∈ s, (MvPolynomial.C (interpVec u v ε (j, k)) : MvPolynomial (Fin n) ℂ) ^ e (j.castSucc, k)).IsHomogeneous 0 := by
          intro s; induction s using Finset.induction_on with
          | empty => simpa using MvPolynomial.isHomogeneous_one _ ℂ
          | @insert k s hk ih =>
            rw [Finset.prod_insert hk]
            have hk0 : ((MvPolynomial.C (interpVec u v ε (j, k)) : MvPolynomial (Fin n) ℂ) ^ e (j.castSucc, k)).IsHomogeneous 0 := by
              simpa using (MvPolynomial.isHomogeneous_C (Fin n) _).pow (e (j.castSucc, k))
            simpa using hk0.mul ih
        exact hgen Finset.univ
      have h2 : (∏ j : Fin m, ∏ k : Fin 4,
          (MvPolynomial.C (interpVec u v ε (j, k)) : MvPolynomial (Fin n) ℂ) ^ e (j.castSucc, k)).IsHomogeneous 0 := by
        have hgen : ∀ s : Finset (Fin m),
            (∏ j ∈ s, ∏ k : Fin 4, (MvPolynomial.C (interpVec u v ε (j, k)) : MvPolynomial (Fin n) ℂ) ^ e (j.castSucc, k)).IsHomogeneous 0 := by
          intro s; induction s using Finset.induction_on with
          | empty => simpa using MvPolynomial.isHomogeneous_one _ ℂ
          | @insert j s hj ih =>
            rw [Finset.prod_insert hj]; simpa using (h1 j).mul ih
        exact hgen Finset.univ
      have hCc : ((MvPolynomial.C.comp (Int.castRingHom ℂ)) (F.coeff e) : MvPolynomial (Fin n) ℂ).IsHomogeneous 0 :=
        MvPolynomial.isHomogeneous_C (Fin n) ((F.coeff e : ℤ) : ℂ)
      simpa using hCc.mul h2
    have hLd : (∏ k : Fin 4, L k ^ e (Fin.last m, k)).IsHomogeneous d := by
      rw [← hF_last e he]
      have hgen : ∀ s : Finset (Fin 4),
          (∏ k ∈ s, L k ^ e (Fin.last m, k)).IsHomogeneous (∑ k ∈ s, e (Fin.last m, k)) := by
        intro s; induction s using Finset.induction_on with
        | empty => simpa using MvPolynomial.isHomogeneous_one _ ℂ
        | @insert k s hk ih =>
          rw [Finset.prod_insert hk, Finset.sum_insert hk]
          have hpow : (L k ^ e (Fin.last m, k)).IsHomogeneous (e (Fin.last m, k)) := by
            simpa using (hL k).pow (e (Fin.last m, k))
          exact hpow.mul ih
      exact hgen Finset.univ
    simpa using hC0.mul hLd
  have hsub : ∀ ε : ℝ, (P ε).support ⊆ box := fun ε a ha => by
    have hdeg : ∑ i : Fin n, a i = d := by
      have hw := hP_hom ε (MvPolynomial.mem_support_iff.mp ha)
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hw
    refine Finset.mem_image.mpr ⟨fun i => a i, Fintype.mem_piFinset.mpr fun i => ?_, by ext i; simp⟩
    have hi : a i ≤ d := hdeg ▸ Finset.single_le_sum (f := fun j => a j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hi)
  have hl1_eq : (fun ε : ℝ => l1Norm (P ε)) = fun ε => ∑ a ∈ box, ‖(P ε).coeff a‖ := by
    funext ε
    exact Finset.sum_subset (hsub ε) fun a _ hnot => by
      rw [Finsupp.notMem_support_iff.mp hnot, norm_zero]
  change Continuous fun ε : ℝ => l1Norm (P ε)
  rw [hl1_eq]
  refine cont_finset_sum _ _ fun a _ => Continuous.norm ?_
  have hcoeff_eq : (fun ε : ℝ => (P ε).coeff a) =
      fun ε => ∑ e ∈ F.support,
        ((F.coeff e : ℤ) : ℂ) * (∏ j : Fin m, ∏ k : Fin 4, (interpVec u v ε (j, k)) ^ e (j.castSucc, k)) *
          (∏ k : Fin 4, L k ^ e (Fin.last m, k)).coeff a := by
    funext ε
    change (MvPolynomial.lcoeff ℂ a) (P ε) = _
    dsimp only [P]
    rw [MvPolynomial.eval₂_eq', map_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hprod_split :
        (∏ p : Fin (m + 1) × Fin 4,
          Fin.lastCases (L p.2) (fun j => MvPolynomial.C (interpVec u v ε (j, p.2))) p.1 ^ e p) =
        MvPolynomial.C (∏ j : Fin m, ∏ k : Fin 4, (interpVec u v ε (j, k)) ^ e (j.castSucc, k)) *
        (∏ k : Fin 4, L k ^ e (Fin.last m, k)) := by
      rw [Fintype.prod_prod_type, Fin.prod_univ_castSucc]
      simp only [Fin.lastCases_castSucc, Fin.lastCases_last, map_prod, map_pow]
    rw [hprod_split, ← mul_assoc, RingHom.comp_apply, ← map_mul MvPolynomial.C,
      MvPolynomial.lcoeff_apply, MvPolynomial.coeff_C_mul]
    rfl
  rw [hcoeff_eq]
  refine cont_finset_sum _ _ fun e _ => Continuous.mul (Continuous.mul continuous_const ?_) continuous_const
  refine cont_finset_prod _ _ fun j _ => cont_finset_prod _ _ fun k _ =>
    (continuous_interpVec u v (j, k)).pow _

private lemma skewLinPoly_rename_isHomogeneous (ω : Fin 4 → ℂ) (k : Fin 4) :
    (MvPolynomial.rename (fun q : Fin 1 × Fin 6 => q.2) (skewLinPoly ω (0 : Fin 1) k)).IsHomogeneous 1 := by
  have hXC : ∀ (t : Fin 6) (c : ℂ),
      (MvPolynomial.X t * MvPolynomial.C c : MvPolynomial (Fin 6) ℂ).IsHomogeneous 1 := fun t c => by
    simpa using (MvPolynomial.isHomogeneous_X ℂ t).mul (MvPolynomial.isHomogeneous_C (Fin 6) c)
  fin_cases k
  · simp only [skewLinPoly, map_add, map_mul, MvPolynomial.rename_X, MvPolynomial.rename_C]
    exact ((hXC 0 (ω 1)).add (hXC 1 (ω 2))).add (hXC 2 (ω 3))
  · simp only [skewLinPoly, map_add, map_neg, map_mul, MvPolynomial.rename_X, MvPolynomial.rename_C]
    exact ((hXC 0 (ω 0)).neg.add (hXC 3 (ω 2))).add (hXC 4 (ω 3))
  · simp only [skewLinPoly, map_add, map_sub, map_neg, map_mul, MvPolynomial.rename_X, MvPolynomial.rename_C]
    exact ((hXC 1 (ω 0)).neg.sub (hXC 3 (ω 1))).add (hXC 5 (ω 3))
  · simp only [skewLinPoly, map_sub, map_neg, map_mul, MvPolynomial.rename_X, MvPolynomial.rename_C]
    exact ((hXC 2 (ω 0)).neg.sub (hXC 4 (ω 1))).sub (hXC 5 (ω 2))

/-- Pointwise resultant bounds extended by continuity to ALL `u : Fin m × Fin 4 → ℂ`
(no `chowLead(u) ≠ 0` hypothesis required!). -/
theorem pointwise_resultant_bounds_all_u {ω : Fin 4 → ℂ} (hω0 : ω 0 = 1)
    {𝔭 : Ideal (MvPolynomial (Fin 4) ℤ)} (h𝔭 : AdmissiblePrime 𝔭) {m : ℕ} (hdim : HasDim h𝔭 m)
    {D : ℕ} (hD : 1 ≤ D) {Q : MvPolynomial (Fin 4) ℤ} (hQ_hom : Q.IsHomogeneous D)
    (u : Fin m × Fin 4 → ℂ) :
    let d := chowDeg h𝔭 hdim
    let QC := Q.map (Int.castRingHom ℂ)
    let P_u := chowLastPoly h𝔭 hdim u
    let Q_u := chowLastSkewPoly ω h𝔭 hdim u
    let q₀ : ℝ :=
      if l1Norm QC = 0 then 0
      else min 1 (‖MvPolynomial.eval ω QC‖ / (Real.sqrt 2 * (D : ℝ) * l1Norm QC * (vecNorm ω) ^ D))
    ‖MvPolynomial.eval₂ (Int.castRingHom ℂ) u (resultant h𝔭 hdim hQ_hom)‖ ≤
      (Real.sqrt 2 * (D : ℝ) * l1Norm QC) ^ d * (Real.sqrt (d.factorial : ℝ)) ^ D *
        (l1Norm P_u) ^ (D - 1) * ((2 : ℝ) ^ d * q₀ * l1Norm P_u + l1Norm Q_u) ∧
    ‖MvPolynomial.eval₂ (Int.castRingHom ℂ) u (resultant h𝔭 hdim hQ_hom)‖ ≤
      (2 * Real.sqrt 2 * (D : ℝ) * l1Norm QC) ^ d * (Real.sqrt (d.factorial : ℝ)) ^ D *
        (l1Norm P_u) ^ D := by
  intro d QC P_u Q_u q₀
  obtain ⟨v, ε₀, hε₀, hlead⟩ := exists_perturbation_lead_ne_zero h𝔭 hdim u
  have hF_last : ∀ e ∈ (chowForm h𝔭 hdim).support, ∑ k : Fin 4, e (Fin.last m, k) = d := fun e he => by
    have hw := chowForm_isWeightedHomogeneous h𝔭 hdim (Fin.last m) (MvPolynomial.mem_support_iff.mp he)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at hw
    simp only [rowWeight, smul_eq_mul, mul_ite, mul_one, mul_zero] at hw
    rw [Fintype.sum_prod_type] at hw
    have hinner : ∀ x : Fin (m + 1), (∑ k : Fin 4, if x = Fin.last m then e (x, k) else 0) =
        if x = Fin.last m then ∑ k : Fin 4, e (x, k) else 0 := fun x => by split_ifs <;> simp
    simp_rw [hinner] at hw
    simpa [Finset.sum_ite_eq'] using hw
  have hcont_R : Continuous fun ε : ℝ =>
      ‖MvPolynomial.eval₂ (Int.castRingHom ℂ) (interpVec u v ε) (resultant h𝔭 hdim hQ_hom)‖ :=
    (continuous_eval₂_interpVec u v _).norm
  have hcont_P : Continuous fun ε : ℝ => l1Norm (chowLastPoly h𝔭 hdim (interpVec u v ε)) :=
    continuous_l1Norm_lastRow (fun k => MvPolynomial.X k) (fun k => MvPolynomial.isHomogeneous_X ℂ k)
      hF_last u v
  have hcont_Q : Continuous fun ε : ℝ => l1Norm (chowLastSkewPoly ω h𝔭 hdim (interpVec u v ε)) :=
    continuous_l1Norm_lastRow _ (skewLinPoly_rename_isHomogeneous ω) hF_last u v
  have _ : Filter.NeBot (nhdsWithin (0 : ℝ) (Set.Ioi 0)) := nhdsWithin_Ioi_neBot le_rfl
  have hev_mem : Set.Ioo (0 : ℝ) ε₀ ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
    Ioo_mem_nhdsGT hε₀
  constructor
  · have hcont_RHS : Continuous fun ε : ℝ =>
        (Real.sqrt 2 * (D : ℝ) * l1Norm QC) ^ d * (Real.sqrt (d.factorial : ℝ)) ^ D *
          (l1Norm (chowLastPoly h𝔭 hdim (interpVec u v ε))) ^ (D - 1) *
          ((2 : ℝ) ^ d * q₀ * l1Norm (chowLastPoly h𝔭 hdim (interpVec u v ε)) +
            l1Norm (chowLastSkewPoly ω h𝔭 hdim (interpVec u v ε))) := by
      exact Continuous.mul
        (Continuous.mul continuous_const (hcont_P.pow (D - 1)))
        (Continuous.add (Continuous.mul continuous_const hcont_P) hcont_Q)
    have hle := le_of_tendsto_of_tendsto
      (hcont_R.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (hcont_RHS.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (Filter.eventually_of_mem hev_mem fun ε hε =>
        (pointwise_fischer_and_resultant_at_good_u hω0 h𝔭 hdim hD hQ_hom (interpVec u v ε)
          (hlead ε hε.1 hε.2)).1)
    simpa [interpVec_zero] using hle
  · have hcont_RHS : Continuous fun ε : ℝ =>
        (2 * Real.sqrt 2 * (D : ℝ) * l1Norm QC) ^ d * (Real.sqrt (d.factorial : ℝ)) ^ D *
          (l1Norm (chowLastPoly h𝔭 hdim (interpVec u v ε))) ^ D :=
      Continuous.mul continuous_const (hcont_P.pow D)
    have hle := le_of_tendsto_of_tendsto
      (hcont_R.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (hcont_RHS.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (Filter.eventually_of_mem hev_mem fun ε hε =>
        (pointwise_fischer_and_resultant_at_good_u hω0 h𝔭 hdim hD hQ_hom (interpVec u v ε)
          (hlead ε hε.1 hε.2)).2)
    simpa [interpVec_zero] using hle

/-- Pointwise ideal-membership lower bound extended by continuity to ALL `u : Fin m × Fin 4 → ℂ`. -/
theorem pointwise_eval_mul_delta_all_u {ω : Fin 4 → ℂ} (hω0 : ω 0 = 1)
    {𝔭 : Ideal (MvPolynomial (Fin 4) ℤ)} (h𝔭 : AdmissiblePrime 𝔭) {m : ℕ} (hdim : HasDim h𝔭 m)
    {DB : ℕ} (hDB : 1 ≤ DB) {B : MvPolynomial (Fin 4) ℤ} (hB_hom : B.IsHomogeneous DB)
    (hB_mem : B ∈ 𝔭) (hB_ne : MvPolynomial.eval₂ (Int.castRingHom ℂ) ω B ≠ 0)
    (u : Fin m × Fin 4 → ℂ) (x : Fin 4 → ℂ) (hx : ∀ k : Fin 4, ‖x k‖ ≤ 1) :
    let d := chowDeg h𝔭 hdim
    let BC := B.map (Int.castRingHom ℂ)
    let δ_B := ‖MvPolynomial.eval ω BC‖ / (Real.sqrt 2 * (DB : ℝ) * l1Norm BC * (vecNorm ω) ^ DB)
    ‖MvPolynomial.eval x (chowLastPoly h𝔭 hdim u)‖ * δ_B ^ d ≤
      (2 : ℝ) ^ d * Real.sqrt (d.factorial : ℝ) * l1Norm (chowLastSkewPoly ω h𝔭 hdim u) := by
  intro d BC δ_B
  obtain ⟨v, ε₀, hε₀, hlead⟩ := exists_perturbation_lead_ne_zero h𝔭 hdim u
  have hF_last : ∀ e ∈ (chowForm h𝔭 hdim).support, ∑ k : Fin 4, e (Fin.last m, k) = d := fun e he => by
    have hw := chowForm_isWeightedHomogeneous h𝔭 hdim (Fin.last m) (MvPolynomial.mem_support_iff.mp he)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at hw
    simp only [rowWeight, smul_eq_mul, mul_ite, mul_one, mul_zero] at hw
    rw [Fintype.sum_prod_type] at hw
    have hinner : ∀ y : Fin (m + 1), (∑ k : Fin 4, if y = Fin.last m then e (y, k) else 0) =
        if y = Fin.last m then ∑ k : Fin 4, e (y, k) else 0 := fun y => by split_ifs <;> simp
    simp_rw [hinner] at hw
    simpa [Finset.sum_ite_eq'] using hw
  have hcont_L : Continuous fun ε : ℝ =>
      ‖MvPolynomial.eval x (chowLastPoly h𝔭 hdim (interpVec u v ε))‖ * δ_B ^ d := by
    have hev : (fun ε : ℝ => MvPolynomial.eval x (chowLastPoly h𝔭 hdim (interpVec u v ε))) =
        fun ε => ∑ e ∈ (chowForm h𝔭 hdim).support, (((chowForm h𝔭 hdim).coeff e : ℤ) : ℂ) *
          (∏ j : Fin m, ∏ k : Fin 4, (interpVec u v ε (j, k)) ^ e (j.castSucc, k)) *
          (∏ k : Fin 4, x k ^ e (Fin.last m, k)) := by
      funext ε
      rw [eval_chowLastPoly, MvPolynomial.eval₂_eq']
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Fintype.prod_prod_type, Fin.prod_univ_castSucc]
      simp only [Fin.lastCases_castSucc, Fin.lastCases_last, mul_assoc]; rfl
    have hc : Continuous fun ε : ℝ => MvPolynomial.eval x (chowLastPoly h𝔭 hdim (interpVec u v ε)) := by
      rw [hev]
      refine cont_finset_sum _ _ fun e _ => Continuous.mul (Continuous.mul continuous_const ?_) continuous_const
      refine cont_finset_prod _ _ fun j _ => cont_finset_prod _ _ fun k _ =>
        (continuous_interpVec u v (j, k)).pow _
    exact Continuous.mul hc.norm continuous_const
  have hcont_Q : Continuous fun ε : ℝ =>
      (2 : ℝ) ^ d * Real.sqrt (d.factorial : ℝ) * l1Norm (chowLastSkewPoly ω h𝔭 hdim (interpVec u v ε)) :=
    Continuous.mul continuous_const (continuous_l1Norm_lastRow _ (skewLinPoly_rename_isHomogeneous ω) hF_last u v)
  have _ : Filter.NeBot (nhdsWithin (0 : ℝ) (Set.Ioi 0)) := nhdsWithin_Ioi_neBot le_rfl
  have hev_mem : Set.Ioo (0 : ℝ) ε₀ ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) := Ioo_mem_nhdsGT hε₀
  have hle := le_of_tendsto_of_tendsto
    (hcont_L.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (hcont_Q.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (Filter.eventually_of_mem hev_mem fun ε hε =>
      pointwise_eval_mul_delta_at_good_u hω0 h𝔭 hdim hDB hB_hom hB_mem hB_ne
        (interpVec u v ε) (hlead ε hε.1 hε.2) x hx)
  simpa [interpVec_zero] using hle

end ContinuousPerturbation

section NormBoundsAndMembershipLowerBound

/-- Helper: substituting polynomials of bounded `l1Norm` into a homogeneous polynomial. -/
lemma l1Norm_eval₂_le {σ τ : Type*} [Fintype σ] {d : ℕ} {F : MvPolynomial σ ℤ}
    (hF : F.IsHomogeneous d) (g : σ → MvPolynomial τ ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hg : ∀ i : σ, l1Norm (g i) ≤ M) :
    l1Norm (MvPolynomial.eval₂ (MvPolynomial.C.comp (Int.castRingHom ℂ)) g F) ≤
      M ^ d * l1Norm (F.map (Int.castRingHom ℂ)) := by
  have hmap_supp : (F.map (Int.castRingHom ℂ)).support = F.support := by
    ext e; simp [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map]
  have hmap_norm : l1Norm (F.map (Int.castRingHom ℂ)) = ∑ e ∈ F.support, ‖((F.coeff e : ℤ) : ℂ)‖ := by
    rw [l1Norm, hmap_supp]
    refine Finset.sum_congr rfl fun e _ => by rw [MvPolynomial.coeff_map]; rfl
  rw [hmap_norm, Finset.mul_sum, MvPolynomial.eval₂_eq']
  refine (l1Norm_sum_le _ _).trans (Finset.sum_le_sum fun e he => ?_)
  rw [RingHom.comp_apply, l1Norm_C_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have hdeg : ∑ i : σ, e i = d := by
    have hw := hF (MvPolynomial.mem_support_iff.mp he)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hw
  have hprod_le : ∀ s : Finset σ, l1Norm (∏ i ∈ s, g i ^ e i) ≤ ∏ i ∈ s, M ^ e i := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty]
      have h1 : (1 : MvPolynomial τ ℂ) = MvPolynomial.C 1 := by simp
      rw [h1, l1Norm_C, norm_one]
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi]
      have hgi : l1Norm (g i ^ e i) ≤ M ^ e i :=
        (l1Norm_pow_le _ _).trans (pow_le_pow_left₀ (l1Norm_nonneg _) (hg i) _)
      exact (l1Norm_mul_le _ _).trans
        (mul_le_mul hgi ih (l1Norm_nonneg _) (pow_nonneg hM _))
  exact (hprod_le Finset.univ).trans (by rw [Finset.prod_pow_eq_pow_sum, hdeg])

/-- Helper: substituting scalars of norm `≤ M` into the first `m` rows of `chowForm`. -/
lemma l1Norm_chowLastPoly_le {𝔭 : Ideal (MvPolynomial (Fin 4) ℤ)}
    (h𝔭 : AdmissiblePrime 𝔭) {m : ℕ} (hdim : HasDim h𝔭 m)
    {u : Fin m × Fin 4 → ℂ} {M : ℝ} (hM : 0 ≤ M) (hu : ∀ p, ‖u p‖ ≤ M) :
    l1Norm (chowLastPoly h𝔭 hdim u) ≤ M ^ (m * chowDeg h𝔭 hdim) * chowNorm h𝔭 hdim := by
  set F := chowForm h𝔭 hdim
  set d := chowDeg h𝔭 hdim
  have hmap_supp : (F.map (Int.castRingHom ℂ)).support = F.support := by
    ext e; simp [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map]
  have hmap_norm : chowNorm h𝔭 hdim = ∑ e ∈ F.support, ‖((F.coeff e : ℤ) : ℂ)‖ := by
    rw [chowNorm, l1Norm, hmap_supp]
    refine Finset.sum_congr rfl fun e _ => by rw [MvPolynomial.coeff_map]; rfl
  rw [hmap_norm, Finset.mul_sum, chowLastPoly, MvPolynomial.eval₂_eq']
  refine (l1Norm_sum_le _ _).trans (Finset.sum_le_sum fun e he => ?_)
  have hrow : ∀ j : Fin (m + 1), ∑ k : Fin 4, e (j, k) = d := fun j => by
    have hw := chowForm_isWeightedHomogeneous h𝔭 hdim j (MvPolynomial.mem_support_iff.mp he)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at hw
    simp only [rowWeight, smul_eq_mul, mul_ite, mul_one, mul_zero] at hw
    rw [Fintype.sum_prod_type] at hw
    have hinner : ∀ x : Fin (m + 1), (∑ k : Fin 4, if x = j then e (x, k) else 0) =
        if x = j then ∑ k : Fin 4, e (x, k) else 0 := fun x => by split_ifs <;> simp
    simp_rw [hinner] at hw
    simpa [Finset.sum_ite_eq'] using hw
  have hsplit : (∏ p : Fin (m + 1) × Fin 4,
      (Fin.lastCases (MvPolynomial.X p.2) (fun j => MvPolynomial.C (u (j, p.2))) p.1 : MvPolynomial (Fin 4) ℂ) ^ e p) =
      MvPolynomial.C (∏ j : Fin m, ∏ k : Fin 4, (u (j, k)) ^ e (j.castSucc, k)) *
      (∏ k : Fin 4, (MvPolynomial.X k : MvPolynomial (Fin 4) ℂ) ^ e (Fin.last m, k)) := by
    rw [Fintype.prod_prod_type, Fin.prod_univ_castSucc]
    simp only [Fin.lastCases_castSucc, Fin.lastCases_last, map_prod, map_pow]
  rw [hsplit, ← mul_assoc, RingHom.comp_apply, ← map_mul MvPolynomial.C, l1Norm_C_mul, norm_mul]
  have hXprod : l1Norm (∏ k : Fin 4, (MvPolynomial.X k : MvPolynomial (Fin 4) ℂ) ^ e (Fin.last m, k)) ≤ 1 := by
    refine (l1Norm_prod_le _ _).trans ?_
    have h1 : ∀ k : Fin 4, l1Norm ((MvPolynomial.X k : MvPolynomial (Fin 4) ℂ) ^ e (Fin.last m, k)) ≤ 1 := fun k =>
      (l1Norm_pow_le _ _).trans (by rw [l1Norm_X, one_pow])
    have hgen : ∀ s : Finset (Fin 4),
        ∏ k ∈ s, l1Norm ((MvPolynomial.X k : MvPolynomial (Fin 4) ℂ) ^ e (Fin.last m, k)) ≤ 1 := by
      intro s; classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert k s hk ih =>
        rw [Finset.prod_insert hk]
        exact (mul_le_mul_of_nonneg_right (h1 k) (Finset.prod_nonneg fun _ _ => l1Norm_nonneg _)).trans
          (by simpa using ih)
    exact hgen Finset.univ
  have huprod : ‖∏ j : Fin m, ∏ k : Fin 4, (u (j, k)) ^ e (j.castSucc, k)‖ ≤ M ^ (m * d) := by
    rw [norm_prod]
    have hrow_le : ∀ j : Fin m, ‖∏ k : Fin 4, (u (j, k)) ^ e (j.castSucc, k)‖ ≤ M ^ d := fun j => by
      rw [norm_prod]
      have hgen : ∀ s : Finset (Fin 4),
          ∏ k ∈ s, ‖(u (j, k)) ^ e (j.castSucc, k)‖ ≤ ∏ k ∈ s, M ^ e (j.castSucc, k) := by
        intro s; classical
        induction s using Finset.induction_on with
        | empty => simp
        | @insert k s hk ih =>
          rw [Finset.prod_insert hk, Finset.prod_insert hk, norm_pow]
          exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hu (j, k)) _) ih
            (Finset.prod_nonneg fun _ _ => norm_nonneg _) (pow_nonneg hM _)
      exact (hgen Finset.univ).trans (by rw [Finset.prod_pow_eq_pow_sum, hrow j.castSucc])
    have hgen : ∀ s : Finset (Fin m),
        ∏ j ∈ s, ‖∏ k : Fin 4, (u (j, k)) ^ e (j.castSucc, k)‖ ≤ (M ^ d) ^ s.card := by
      intro s; classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert j s hj ih =>
        rw [Finset.prod_insert hj, Finset.card_insert_of_notMem hj, pow_succ, mul_comm ((M ^ d) ^ s.card)]
        exact mul_le_mul (hrow_le j) ih (Finset.prod_nonneg fun _ _ => norm_nonneg _) (pow_nonneg hM d)
    have hfin := hgen Finset.univ
    simp only [Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm d m] at hfin
    exact hfin
  calc ‖((F.coeff e : ℤ) : ℂ)‖ * ‖∏ j : Fin m, ∏ k : Fin 4, (u (j, k)) ^ e (j.castSucc, k)‖ *
        l1Norm (∏ k : Fin 4, (MvPolynomial.X k : MvPolynomial (Fin 4) ℂ) ^ e (Fin.last m, k))
      ≤ ‖((F.coeff e : ℤ) : ℂ)‖ * M ^ (m * d) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left huprod (norm_nonneg _)) hXprod (l1Norm_nonneg _)
          (mul_nonneg (norm_nonneg _) (pow_nonneg hM _))
    _ = M ^ (m * d) * ‖((F.coeff e : ℤ) : ℂ)‖ := by ring

lemma norm_skewVec_le (ω : Fin 4 → ℂ) (s : Fin 6 → ℂ) (hs : ∀ t : Fin 6, ‖s t‖ ≤ 1) (k : Fin 4) :
    ‖skewVec ω s k‖ ≤ 3 * vecNorm ω := by
  have hterm : ∀ (t : Fin 6) (r : Fin 4), ‖s t * ω r‖ ≤ vecNorm ω := fun t r => by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (hs t) (norm_nonneg _)).trans
      (by rw [one_mul]; exact norm_coord_le_vecNorm ω r)
  have h3a : ∀ a b c : ℂ, ‖a‖ ≤ vecNorm ω → ‖b‖ ≤ vecNorm ω → ‖c‖ ≤ vecNorm ω →
      ‖a + b + c‖ ≤ 3 * vecNorm ω := fun a b c ha hb hc => by
    have h1 := norm_add_le (a + b) c; have h2 := norm_add_le a b; linarith
  have h3s : ∀ a b c : ℂ, ‖a‖ ≤ vecNorm ω → ‖b‖ ≤ vecNorm ω → ‖c‖ ≤ vecNorm ω →
      ‖a - b + c‖ ≤ 3 * vecNorm ω := fun a b c ha hb hc => by
    have h1 := norm_add_le (a - b) c; have h2 := norm_sub_le a b; linarith
  have h3ss : ∀ a b c : ℂ, ‖a‖ ≤ vecNorm ω → ‖b‖ ≤ vecNorm ω → ‖c‖ ≤ vecNorm ω →
      ‖a - b - c‖ ≤ 3 * vecNorm ω := fun a b c ha hb hc => by
    have h1 := norm_sub_le (a - b) c; have h2 := norm_sub_le a b; linarith
  fin_cases k
  · exact h3a _ _ _ (hterm 0 1) (hterm 1 2) (hterm 2 3)
  · exact h3a _ _ _ (by rw [neg_mul, norm_neg]; exact hterm 0 0) (hterm 3 2) (hterm 4 3)
  · exact h3s _ _ _ (by rw [neg_mul, norm_neg]; exact hterm 1 0) (hterm 3 1) (hterm 5 3)
  · exact h3ss _ _ _ (by rw [neg_mul, norm_neg]; exact hterm 2 0) (hterm 4 1) (hterm 5 2)

/-- For `u = skewVec ω s` with `‖s p‖ ≤ 1`, `l1Norm (chowLastSkewPoly ω u) ≤ chowSkewNorm ω h𝔭 hdim`. -/
lemma l1Norm_chowLastSkewPoly_skew_le (ω : Fin 4 → ℂ) {𝔭 : Ideal (MvPolynomial (Fin 4) ℤ)}
    (h𝔭 : AdmissiblePrime 𝔭) {m : ℕ} (hdim : HasDim h𝔭 m)
    {s : Fin m × Fin 6 → ℂ} (hs : ∀ p, ‖s p‖ ≤ 1) :
    l1Norm (chowLastSkewPoly ω h𝔭 hdim (fun p => skewVec ω (fun t => s (p.1, t)) p.2)) ≤
      chowSkewNorm ω h𝔭 hdim := by
  let fixLt : MvPolynomial (Fin (m + 1) × Fin 6) ℂ →ₐ[ℂ] MvPolynomial (Fin 6) ℂ :=
    MvPolynomial.aeval fun p : Fin (m + 1) × Fin 6 =>
      Fin.lastCases (MvPolynomial.X p.2) (fun j => MvPolynomial.C (s (j, p.2))) p.1
  have hcompat : fixLt (evalSkewC ω (m + 1) (chowForm h𝔭 hdim)) =
      chowLastSkewPoly ω h𝔭 hdim (fun p => skewVec ω (fun t => s (p.1, t)) p.2) := by
    apply sub_eq_zero.mp
    refine mvPoly_eq_zero_of_eval_eq_zero fun sLast => ?_
    rw [map_sub, eval_chowLastSkewPoly]
    have hlhs : MvPolynomial.eval sLast (fixLt (evalSkewC ω (m + 1) (chowForm h𝔭 hdim))) =
        MvPolynomial.eval (fun p => Fin.lastCases sLast (fun j t => s (j, t)) p.1 p.2)
          (evalSkewC ω (m + 1) (chowForm h𝔭 hdim)) := by
      have hcomp : (MvPolynomial.eval sLast).comp fixLt.toRingHom =
          MvPolynomial.eval (fun p => Fin.lastCases sLast (fun j t => s (j, t)) p.1 p.2) := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp [fixLt]
        · rintro ⟨j, t⟩
          refine Fin.lastCases ?_ (fun j' => ?_) j <;> simp [fixLt]
      exact RingHom.congr_fun hcomp _
    rw [hlhs, eval_evalSkewC]
    have harg : (fun p : Fin (m + 1) × Fin 4 =>
        skewVec ω (fun t => Fin.lastCases (motive := fun _ => Fin 6 → ℂ) sLast
          (fun j t' => s (j, t')) p.1 t) p.2) =
        (fun p => Fin.lastCases (motive := fun _ => Fin 4 → ℂ) (skewVec ω sLast)
          (fun j k => skewVec ω (fun t => s (j, t)) k) p.1 p.2) := by
      funext ⟨j, k⟩
      refine Fin.lastCases (motive := fun j =>
        skewVec ω (fun t => Fin.lastCases (motive := fun _ => Fin 6 → ℂ) sLast
          (fun j' t' => s (j', t')) j t) k =
        Fin.lastCases (motive := fun _ => Fin 4 → ℂ) (skewVec ω sLast)
          (fun j' k' => skewVec ω (fun t => s (j', t)) k') j k) ?_ (fun j' => ?_) j <;> simp
    rw [harg, sub_self]
  rw [← hcompat, chowSkewNorm]
  set G := evalSkewC ω (m + 1) (chowForm h𝔭 hdim)
  conv_lhs => rw [G.as_sum, map_sum]
  refine (l1Norm_sum_le _ _).trans ?_
  rw [l1Norm]
  refine Finset.sum_le_sum fun e _ => ?_
  rw [MvPolynomial.monomial_eq, map_mul, map_finsuppProd,
    Finsupp.prod_fintype _ _ (fun _ => by simp)]
  simp_rw [map_pow]
  have hC : fixLt (MvPolynomial.C (G.coeff e)) = MvPolynomial.C (G.coeff e) := by simp [fixLt]
  rw [hC, l1Norm_C_mul]
  have hprod1 : l1Norm (∏ p : Fin (m + 1) × Fin 6, fixLt (MvPolynomial.X p) ^ e p) ≤ 1 := by
    refine (l1Norm_prod_le _ _).trans ?_
    have hfac : ∀ p : Fin (m + 1) × Fin 6, l1Norm (fixLt (MvPolynomial.X p) ^ e p) ≤ 1 := fun p => by
      refine (l1Norm_pow_le _ _).trans (pow_le_one₀ (l1Norm_nonneg _) ?_)
      rcases p with ⟨j, t⟩
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · simp [fixLt, l1Norm_X]
      · simp only [fixLt, MvPolynomial.aeval_X, Fin.lastCases_castSucc, l1Norm_C]
        exact hs (j', t)
    have hgen : ∀ s0 : Finset (Fin (m + 1) × Fin 6),
        ∏ p ∈ s0, l1Norm (fixLt (MvPolynomial.X p) ^ e p) ≤ 1 := by
      intro s0; classical
      induction s0 using Finset.induction_on with
      | empty => simp
      | @insert p s0 hp ih =>
        rw [Finset.prod_insert hp]
        exact (mul_le_mul_of_nonneg_right (hfac p) (Finset.prod_nonneg fun _ _ => l1Norm_nonneg _)).trans
          (by simpa using ih)
    exact hgen Finset.univ
  exact (mul_le_mul_of_nonneg_left hprod1 (norm_nonneg _)).trans (by rw [mul_one])

/-- Plücker polynomial `X(m, b) * X(j, a) - X(m, a) * X(j, b)` corresponding to `plucker v u_j`. -/
noncomputable def pluckerPoly {m : ℕ} (j : Fin m) : Fin 6 → MvPolynomial (Fin (m + 1) × Fin 4) ℂ
  | 0 => MvPolynomial.X (Fin.last m, 1) * MvPolynomial.X (j.castSucc, 0) -
         MvPolynomial.X (Fin.last m, 0) * MvPolynomial.X (j.castSucc, 1)
  | 1 => MvPolynomial.X (Fin.last m, 2) * MvPolynomial.X (j.castSucc, 0) -
         MvPolynomial.X (Fin.last m, 0) * MvPolynomial.X (j.castSucc, 2)
  | 2 => MvPolynomial.X (Fin.last m, 3) * MvPolynomial.X (j.castSucc, 0) -
         MvPolynomial.X (Fin.last m, 0) * MvPolynomial.X (j.castSucc, 3)
  | 3 => MvPolynomial.X (Fin.last m, 2) * MvPolynomial.X (j.castSucc, 1) -
         MvPolynomial.X (Fin.last m, 1) * MvPolynomial.X (j.castSucc, 2)
  | 4 => MvPolynomial.X (Fin.last m, 3) * MvPolynomial.X (j.castSucc, 1) -
         MvPolynomial.X (Fin.last m, 1) * MvPolynomial.X (j.castSucc, 3)
  | 5 => MvPolynomial.X (Fin.last m, 3) * MvPolynomial.X (j.castSucc, 2) -
         MvPolynomial.X (Fin.last m, 2) * MvPolynomial.X (j.castSucc, 3)

lemma l1Norm_pluckerPoly_le {m : ℕ} (j : Fin m) (t : Fin 6) : l1Norm (pluckerPoly j t) ≤ 2 := by
  have hXX : ∀ a b : Fin (m + 1) × Fin 4,
      l1Norm (MvPolynomial.X a * MvPolynomial.X b : MvPolynomial (Fin (m + 1) × Fin 4) ℂ) ≤ 1 := fun a b =>
    (l1Norm_mul_le _ _).trans (by rw [l1Norm_X, l1Norm_X, mul_one])
  have hsub : ∀ p q : MvPolynomial (Fin (m + 1) × Fin 4) ℂ,
      l1Norm p ≤ 1 → l1Norm q ≤ 1 → l1Norm (p - q) ≤ 2 := fun p q hp hq => by
    have := l1Norm_sub_le p q; linarith
  fin_cases t <;> exact hsub _ _ (hXX _ _) (hXX _ _)

/-- Lower bound on `chowSkewNorm ω h𝔭 hdim` from any homogeneous `B ∈ 𝔭` with `B(ω) ≠ 0`.
In particular, any prime `𝔭` containing such `B` has strictly positive `chowSkewNorm`. -/
theorem chowSkewNorm_ge_of_mem {ω : Fin 4 → ℂ} (hω0 : ω 0 = 1)
    {𝔭 : Ideal (MvPolynomial (Fin 4) ℤ)} (h𝔭 : AdmissiblePrime 𝔭) {m : ℕ} (hdim : HasDim h𝔭 m)
    {DB : ℕ} (hDB : 1 ≤ DB) {B : MvPolynomial (Fin 4) ℤ} (hB_hom : B.IsHomogeneous DB)
    (hB_mem : B ∈ 𝔭) (hB_ne : MvPolynomial.eval₂ (Int.castRingHom ℂ) ω B ≠ 0) :
    let d := chowDeg h𝔭 hdim
    let BC := B.map (Int.castRingHom ℂ)
    let δ_B := ‖MvPolynomial.eval ω BC‖ / (Real.sqrt 2 * (DB : ℝ) * l1Norm BC * (vecNorm ω) ^ DB)
    chowNorm h𝔭 hdim * δ_B ^ d ≤
      (((2 ^ (4 * (m + 1)) * (4 * (m + 1)) * ((2 * m + 1) * d + 1)) ^ ((2 * m + 1) * d) : ℕ) : ℝ) *
        (2 : ℝ) ^ ((m + 2) * d) * (((m + 1) * d + 1 : ℝ) ^ (6 * m + 4)) *
        Real.sqrt (d.factorial : ℝ) * chowSkewNorm ω h𝔭 hdim ∧
    0 < chowSkewNorm ω h𝔭 hdim := by
  classical
  intro d BC δ_B
  set F := chowForm h𝔭 hdim
  set FC := F.map (Int.castRingHom ℂ)
  have hω_ge1 : 1 ≤ vecNorm ω := by
    have h := norm_coord_le_vecNorm ω 0; rwa [hω0, norm_one] at h
  have hω_pos : 0 < vecNorm ω := lt_of_lt_of_le zero_lt_one hω_ge1
  have hB0 : B ≠ 0 := fun h0 => hB_ne (by rw [h0, MvPolynomial.eval₂_zero])
  have hBC_pos : 0 < l1Norm BC := lt_of_lt_of_le zero_lt_one (l1Norm_ge_one_of_int_ne_zero hB0)
  have hBω_pos : 0 < ‖MvPolynomial.eval ω BC‖ := by
    rw [norm_pos_iff]; dsimp only [BC]; rwa [MvPolynomial.eval_map]
  have hδ_pos : 0 < δ_B := by dsimp only [δ_B]; positivity
  -- Define `P_mid : MvPolynomial (Fin m × Fin 6 ⊕ Fin 4) ℂ` and `L_ω`
  let P_mid : MvPolynomial (Fin m × Fin 6 ⊕ Fin 4) ℂ :=
    MvPolynomial.eval₂ (MvPolynomial.C.comp (Int.castRingHom ℂ))
      (fun p : Fin (m + 1) × Fin 4 =>
        Fin.lastCases (MvPolynomial.X (Sum.inr p.2))
          (fun j => MvPolynomial.rename Sum.inl (skewLinPoly ω j p.2)) p.1) F
  let subPluck : MvPolynomial (Fin m × Fin 6 ⊕ Fin 4) ℂ →ₐ[ℂ] MvPolynomial (Fin (m + 1) × Fin 4) ℂ :=
    MvPolynomial.aeval fun v =>
      match v with
      | Sum.inl (j, t) => pluckerPoly j t
      | Sum.inr k => MvPolynomial.X (Fin.last m, k)
  let L_ω : MvPolynomial (Fin (m + 1) × Fin 4) ℂ :=
    ∑ k : Fin 4, MvPolynomial.C (ω k) * MvPolynomial.X (Fin.last m, k)
  -- Step 1: Polynomial identity `L_ω ^ (m * d) * FC = subPluck P_mid` from `chowForm_row_shear_invariant`
  have hpoly_id : L_ω ^ (m * d) * FC = subPluck P_mid := by
    apply sub_eq_zero.mp
    refine mvPoly_eq_zero_of_eval_eq_zero fun U => ?_
    set v : Fin 4 → ℂ := fun k => U (Fin.last m, k)
    set u : Fin m × Fin 4 → ℂ := fun p => U (p.1.castSucc, p.2)
    have hU_eq : U = fun p => Fin.lastCases v (fun j k => u (j, k)) p.1 p.2 := by
      funext ⟨j, k⟩; refine Fin.lastCases ?_ (fun j' => ?_) j <;> simp [v, u]
    have hL_ev : MvPolynomial.eval U L_ω = ∑ k : Fin 4, v k * ω k := by
      dsimp only [L_ω]; rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => by
        rw [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, mul_comm]
    have hFC_ev : MvPolynomial.eval U FC =
        MvPolynomial.eval₂ (Int.castRingHom ℂ) (fun p => Fin.lastCases v (fun j k => u (j, k)) p.1 p.2) F := by
      dsimp only [FC]; rw [MvPolynomial.eval_map, ← hU_eq]
    have hsub_ev : MvPolynomial.eval U (subPluck P_mid) =
        MvPolynomial.eval₂ (Int.castRingHom ℂ)
          (fun p => Fin.lastCases v (fun j k => skewVec ω (plucker v (fun r => u (j, r))) k) p.1 p.2) F := by
      dsimp only [P_mid]
      have hcomp : ((MvPolynomial.eval U).comp subPluck.toRingHom).comp
          (MvPolynomial.eval₂Hom (MvPolynomial.C.comp (Int.castRingHom ℂ))
            (fun p : Fin (m + 1) × Fin 4 =>
              Fin.lastCases (MvPolynomial.X (Sum.inr p.2))
                (fun j => MvPolynomial.rename Sum.inl (skewLinPoly ω j p.2)) p.1)) =
          MvPolynomial.eval₂Hom (Int.castRingHom ℂ)
            (fun p => Fin.lastCases v (fun j k => skewVec ω (plucker v (fun r => u (j, r))) k) p.1 p.2) := by
        apply MvPolynomial.ringHom_ext
        · intro n; simp [subPluck]
        · rintro ⟨j, k⟩
          refine Fin.lastCases ?_ (fun j' => ?_) j
          · simp [subPluck, v]
          · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
              MvPolynomial.eval₂Hom_X', Fin.lastCases_castSucc]
            have hren : MvPolynomial.eval U (subPluck (MvPolynomial.rename Sum.inl (skewLinPoly ω j' k))) =
                MvPolynomial.eval (fun q : Fin m × Fin 6 => plucker v (fun r => u (q.1, r)) q.2)
                  (skewLinPoly ω j' k) := by
              have hcomp2 : ((MvPolynomial.eval U).comp subPluck.toRingHom).comp
                  (MvPolynomial.rename Sum.inl).toRingHom =
                  MvPolynomial.eval (fun q : Fin m × Fin 6 => plucker v (fun r => u (q.1, r)) q.2) := by
                apply MvPolynomial.ringHom_ext
                · intro c; simp [subPluck]
                · rintro ⟨j₂, t⟩
                  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
                    MvPolynomial.rename_X, subPluck, MvPolynomial.aeval_X, MvPolynomial.eval_X]
                  fin_cases t <;> simp [pluckerPoly, plucker, v, u]
              exact RingHom.congr_fun hcomp2 _
            rw [hren, eval_skewLinPoly]
      exact RingHom.congr_fun hcomp F
    rw [map_sub, map_mul, map_pow, hL_ev, hFC_ev, hsub_ev, chowForm_row_shear_invariant h𝔭 hdim ω v u,
      sub_self]
  -- Step 2: Lower bound `l1Norm (subPluck P_mid)` via `l1Norm_prod_le_of_eq_C_mul_prod`!
  have hL_hom : L_ω.IsHomogeneous 1 := MvPolynomial.IsHomogeneous.sum _ _ _ fun k _ => by
    simpa using (MvPolynomial.isHomogeneous_C _ (ω k)).mul (MvPolynomial.isHomogeneous_X ℂ (Fin.last m, k))
  have hL_ge1 : 1 ≤ l1Norm L_ω := by
    have hcoeff0 : L_ω.coeff (Finsupp.single (Fin.last m, 0) 1) = ω 0 := by
      change (MvPolynomial.lcoeff ℂ (Finsupp.single (Fin.last m, 0) 1)) L_ω = ω 0
      dsimp only [L_ω]; rw [map_sum, Finset.sum_eq_single (0 : Fin 4)]
      · rw [MvPolynomial.lcoeff_apply, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, ite_eq_left rfl, mul_one]
      · intro k _ hne
        rw [MvPolynomial.lcoeff_apply, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
        have hns : Finsupp.single (Fin.last m, k) 1 ≠ Finsupp.single (Fin.last m, (0 : Fin 4)) 1 := fun h => by
          have := DFunLike.congr_fun h (Fin.last m, k)
          simp [hne] at this
        simp [hns]
      · intro hnot; exact (hnot (Finset.mem_univ 0)).elim
    calc (1 : ℝ) = ‖ω 0‖ := by rw [hω0, norm_one]
      _ = ‖L_ω.coeff (Finsupp.single (Fin.last m, 0) 1)‖ := by rw [hcoeff0]
      _ ≤ l1Norm L_ω := norm_coeff_le_l1Norm L_ω _
  have hFC_hom : FC.IsHomogeneous ((m + 1) * d) := (chowForm_isHomogeneous_total h𝔭 hdim).map _
  have hlower_sub : chowNorm h𝔭 hdim ≤
      (((2 ^ (4 * (m + 1)) * (4 * (m + 1)) * ((2 * m + 1) * d + 1)) ^ ((2 * m + 1) * d) : ℕ) : ℝ) *
        l1Norm (subPluck P_mid) := by
    let fac : Option (Fin (m * d)) → MvPolynomial (Fin (m + 1) × Fin 4) ℂ
      | none => FC
      | some _ => L_ω
    let deg : Option (Fin (m * d)) → ℕ
      | none => (m + 1) * d
      | some _ => 1
    have hfac_hom : ∀ i ∈ (Finset.univ : Finset (Option (Fin (m * d)))), (fac i).IsHomogeneous (deg i) := by
      rintro (i | _) _
      · exact hFC_hom
      · exact hL_hom
    have hprod_eq : MvPolynomial.C (1 : ℂ) * ∏ i : Option (Fin (m * d)), fac i = subPluck P_mid := by
      rw [map_one, one_mul, Fintype.prod_option, ← hpoly_id, mul_comm]
      congr 1
      simp [fac]
    have hdeg_sum : ∑ i : Option (Fin (m * d)), deg i = (2 * m + 1) * d := by
      rw [Fintype.sum_option]; simp [deg]; ring
    have hcard_eq : Fintype.card (Fin (m + 1) × Fin 4) = 4 * (m + 1) := by
      simp [mul_comm]
    have hmax_eq : max (4 * (m + 1)) 1 = 4 * (m + 1) := max_eq_left (by omega)
    have hbound := l1Norm_prod_le_of_eq_C_mul_prod Finset.univ (1 : ℂ) fac deg hfac_hom
    rw [hprod_eq, hdeg_sum, hcard_eq, hmax_eq, norm_one, one_mul, Fintype.prod_option] at hbound
    have hL_prod : (1 : ℝ) ≤ ∏ _i : Fin (m * d), l1Norm L_ω := by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact one_le_pow₀ hL_ge1
    calc chowNorm h𝔭 hdim
        = l1Norm FC * 1 := (mul_one _).symm
      _ ≤ l1Norm FC * ∏ _i : Fin (m * d), l1Norm L_ω :=
          mul_le_mul_of_nonneg_left hL_prod (l1Norm_nonneg _)
      _ ≤ _ := by simpa [fac] using hbound
  -- Step 3: Upper bound `l1Norm (subPluck P_mid) ≤ 2 ^ ((m + 1) * d) * l1Norm P_mid`
  have hPmid_hom : P_mid.IsHomogeneous ((m + 1) * d) := by
    dsimp only [P_mid]
    rw [MvPolynomial.eval₂_eq']
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun e he => ?_
    have hdeg : ∑ p : Fin (m + 1) × Fin 4, e p = (m + 1) * d := by
      have hw := chowForm_isHomogeneous_total h𝔭 hdim (MvPolynomial.mem_support_iff.mp he)
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hw
    have hgen : ∀ s : Finset (Fin (m + 1) × Fin 4),
        (∏ p ∈ s, (Fin.lastCases (MvPolynomial.X (Sum.inr p.2))
          (fun j => MvPolynomial.rename Sum.inl (skewLinPoly ω j p.2)) p.1 :
          MvPolynomial (Fin m × Fin 6 ⊕ Fin 4) ℂ) ^ e p).IsHomogeneous (∑ p ∈ s, e p) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using MvPolynomial.isHomogeneous_one _ ℂ
      | @insert p s hp ih =>
        rw [Finset.prod_insert hp, Finset.sum_insert hp]
        have hp1 : (Fin.lastCases (MvPolynomial.X (Sum.inr p.2))
            (fun j => MvPolynomial.rename Sum.inl (skewLinPoly ω j p.2)) p.1 :
            MvPolynomial (Fin m × Fin 6 ⊕ Fin 4) ℂ).IsHomogeneous 1 := by
          rcases p with ⟨j, k⟩
          refine Fin.lastCases ?_ (fun j' => ?_) j
          · simpa using MvPolynomial.isHomogeneous_X ℂ (Sum.inr k)
          · simp only [Fin.lastCases_castSucc]
            have h1 : ∀ (t : Fin 6) (c : ℂ),
                (MvPolynomial.X (Sum.inl (j', t)) * MvPolynomial.C c :
                  MvPolynomial (Fin m × Fin 6 ⊕ Fin 4) ℂ).IsHomogeneous 1 := fun t c => by
              simpa using (MvPolynomial.isHomogeneous_X ℂ (Sum.inl (j', t))).mul
                (MvPolynomial.isHomogeneous_C _ c)
            fin_cases k
            · simp only [skewLinPoly, map_add, map_mul, MvPolynomial.rename_X, MvPolynomial.rename_C]
              exact ((h1 0 (ω 1)).add (h1 1 (ω 2))).add (h1 2 (ω 3))
            · simp only [skewLinPoly, map_add, map_neg, map_mul, MvPolynomial.rename_X, MvPolynomial.rename_C]
              exact ((h1 0 (ω 0)).neg.add (h1 3 (ω 2))).add (h1 4 (ω 3))
            · simp only [skewLinPoly, map_add, map_sub, map_neg, map_mul, MvPolynomial.rename_X, MvPolynomial.rename_C]
              exact ((h1 1 (ω 0)).neg.sub (h1 3 (ω 1))).add (h1 5 (ω 3))
            · simp only [skewLinPoly, map_sub, map_neg, map_mul, MvPolynomial.rename_X, MvPolynomial.rename_C]
              exact ((h1 2 (ω 0)).neg.sub (h1 4 (ω 1))).sub (h1 5 (ω 2))
        have hpow : ((Fin.lastCases (MvPolynomial.X (Sum.inr p.2))
            (fun j => MvPolynomial.rename Sum.inl (skewLinPoly ω j p.2)) p.1 :
            MvPolynomial (Fin m × Fin 6 ⊕ Fin 4) ℂ) ^ e p).IsHomogeneous (e p) := by
          simpa using hp1.pow (e p)
        exact hpow.mul ih
    have hCc : ((MvPolynomial.C.comp (Int.castRingHom ℂ)) (F.coeff e) :
        MvPolynomial (Fin m × Fin 6 ⊕ Fin 4) ℂ).IsHomogeneous 0 :=
      MvPolynomial.isHomogeneous_C _ _
    have hprod := hgen Finset.univ
    rw [hdeg] at hprod
    simpa using hCc.mul hprod
  have hsub_le : l1Norm (subPluck P_mid) ≤ (2 : ℝ) ^ ((m + 1) * d) * l1Norm P_mid := by
    conv_lhs => rw [P_mid.as_sum, map_sum]
    conv_rhs => rw [l1Norm, Finset.mul_sum]
    refine (l1Norm_sum_le _ _).trans (Finset.sum_le_sum fun e he => ?_)
    rw [MvPolynomial.monomial_eq, map_mul, map_finsuppProd,
      Finsupp.prod_fintype _ _ (fun _ => by simp)]
    simp_rw [map_pow]
    have hC : subPluck (MvPolynomial.C (P_mid.coeff e)) = MvPolynomial.C (P_mid.coeff e) := by
      simp [subPluck]
    rw [hC, l1Norm_C_mul, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have hdeg : ∑ v : Fin m × Fin 6 ⊕ Fin 4, e v = (m + 1) * d := by
      have hw := hPmid_hom (MvPolynomial.mem_support_iff.mp he)
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hw
    have hfac : ∀ v : Fin m × Fin 6 ⊕ Fin 4, l1Norm (subPluck (MvPolynomial.X v) ^ e v) ≤ (2 : ℝ) ^ e v := fun v => by
      refine (l1Norm_pow_le _ _).trans (pow_le_pow_left₀ (l1Norm_nonneg _) ?_ _)
      rcases v with ⟨j, t⟩ | k
      · simp only [subPluck, MvPolynomial.aeval_X]; exact l1Norm_pluckerPoly_le j t
      · simp only [subPluck, MvPolynomial.aeval_X, l1Norm_X]; norm_num
    have hgen : ∀ s : Finset (Fin m × Fin 6 ⊕ Fin 4),
        ∏ v ∈ s, l1Norm (subPluck (MvPolynomial.X v) ^ e v) ≤ ∏ v ∈ s, (2 : ℝ) ^ e v := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert v s hv ih =>
        rw [Finset.prod_insert hv, Finset.prod_insert hv]
        exact mul_le_mul (hfac v) ih (Finset.prod_nonneg fun _ _ => l1Norm_nonneg _) (by positivity)
    exact (l1Norm_prod_le _ _).trans ((hgen Finset.univ).trans (by rw [Finset.prod_pow_eq_pow_sum, hdeg]))
  -- Step 4: Discrete Parseval upper bound on `l1Norm P_mid * δ_B ^ d`
  set B_ord : ℕ := (m + 1) * d + 1
  have hPmid_deg : ∀ e ∈ P_mid.support, ∀ v : Fin m × Fin 6 ⊕ Fin 4, e v < B_ord := fun e he v => by
    have hdeg : ∑ w : Fin m × Fin 6 ⊕ Fin 4, e w = (m + 1) * d := by
      have hw := hPmid_hom (MvPolynomial.mem_support_iff.mp he)
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hw
    have hle : e v ≤ (m + 1) * d :=
      hdeg ▸ Finset.single_le_sum (f := fun w => e w) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
    omega
  set M_val : ℝ := (2 : ℝ) ^ d * Real.sqrt (d.factorial : ℝ) * chowSkewNorm ω h𝔭 hdim / δ_B ^ d
  have hM_nn : 0 ≤ M_val := by
    dsimp only [M_val, chowSkewNorm]; have := l1Norm_nonneg (evalSkewC ω (m + 1) F); positivity
  have hPmid_sup : ∀ r : (Fin m × Fin 6 ⊕ Fin 4) → Fin B_ord,
      ‖MvPolynomial.eval (fun v => rootOfUnity B_ord ^ (r v : ℕ)) P_mid‖ ≤ M_val := by
    intro r
    set s : Fin m × Fin 6 → ℂ := fun p => rootOfUnity B_ord ^ (r (Sum.inl p) : ℕ)
    set x : Fin 4 → ℂ := fun k => rootOfUnity B_ord ^ (r (Sum.inr k) : ℕ)
    set u : Fin m × Fin 4 → ℂ := fun p => skewVec ω (fun t => s (p.1, t)) p.2
    have hs1 : ∀ p, ‖s p‖ ≤ 1 := fun p => by dsimp only [s]; rw [norm_rootOfUnity_pow]
    have hx1 : ∀ k, ‖x k‖ ≤ 1 := fun k => by dsimp only [x]; rw [norm_rootOfUnity_pow]
    have hev_eq : MvPolynomial.eval (fun v => rootOfUnity B_ord ^ (r v : ℕ)) P_mid =
        MvPolynomial.eval x (chowLastPoly h𝔭 hdim u) := by
      rw [eval_chowLastPoly]
      dsimp only [P_mid]
      have hcomp : (MvPolynomial.eval (fun v => rootOfUnity B_ord ^ (r v : ℕ))).comp
          (MvPolynomial.eval₂Hom (MvPolynomial.C.comp (Int.castRingHom ℂ))
            (fun p : Fin (m + 1) × Fin 4 =>
              Fin.lastCases (MvPolynomial.X (Sum.inr p.2))
                (fun j => MvPolynomial.rename Sum.inl (skewLinPoly ω j p.2)) p.1)) =
          MvPolynomial.eval₂Hom (Int.castRingHom ℂ)
            (fun p => Fin.lastCases x (fun j k => u (j, k)) p.1 p.2) := by
        apply MvPolynomial.ringHom_ext
        · intro n; simp
        · rintro ⟨j, k⟩
          refine Fin.lastCases ?_ (fun j' => ?_) j
          · simp [x]
          · simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_X', Fin.lastCases_castSucc,
              MvPolynomial.eval_rename]
            exact eval_skewLinPoly ω s j' k
      exact RingHom.congr_fun hcomp F
    rw [hev_eq, show M_val = (2 : ℝ) ^ d * Real.sqrt (d.factorial : ℝ) * chowSkewNorm ω h𝔭 hdim / δ_B ^ d from rfl,
      le_div_iff₀ (pow_pos hδ_pos d)]
    have hpt := pointwise_eval_mul_delta_all_u hω0 h𝔭 hdim hDB hB_hom hB_mem hB_ne u x hx1
    have hQle := l1Norm_chowLastSkewPoly_skew_le ω h𝔭 hdim hs1
    exact hpt.trans (mul_le_mul_of_nonneg_left hQle (by positivity))
  have hPmid_le : l1Norm P_mid ≤ ((B_ord : ℝ) ^ (6 * m + 4)) * M_val := by
    have hcard_sum : Fintype.card (Fin m × Fin 6 ⊕ Fin 4) = 6 * m + 4 := by
      simp [Fintype.card_sum, Fintype.card_prod]; ring
    have h1 := l1Norm_le_of_sup_rootsOfUnity (B := B_ord) (by omega) P_mid hPmid_deg hM_nn hPmid_sup
    rwa [hcard_sum] at h1
  -- Combine Steps 2, 3, 4!
  have hmain : chowNorm h𝔭 hdim * δ_B ^ d ≤
      (((2 ^ (4 * (m + 1)) * (4 * (m + 1)) * ((2 * m + 1) * d + 1)) ^ ((2 * m + 1) * d) : ℕ) : ℝ) *
        (2 : ℝ) ^ ((m + 2) * d) * (((m + 1) * d + 1 : ℝ) ^ (6 * m + 4)) *
        Real.sqrt (d.factorial : ℝ) * chowSkewNorm ω h𝔭 hdim := by
    have hB_cast : (B_ord : ℝ) = (m + 1) * d + 1 := by dsimp only [B_ord]; push_cast; ring
    have hstep : l1Norm P_mid * δ_B ^ d ≤
        (((m + 1) * d + 1 : ℝ) ^ (6 * m + 4)) * (2 : ℝ) ^ d * Real.sqrt (d.factorial : ℝ) *
          chowSkewNorm ω h𝔭 hdim := by
      have h1 := mul_le_mul_of_nonneg_right hPmid_le (pow_nonneg hδ_pos.le d)
      have hden : δ_B ^ d ≠ 0 := (pow_pos hδ_pos d).ne'
      dsimp only [M_val] at h1
      rw [mul_div_assoc', div_mul_cancel₀ _ hden, hB_cast] at h1
      linarith
    have hpow2 : (2 : ℝ) ^ ((m + 1) * d) * (2 : ℝ) ^ d = (2 : ℝ) ^ ((m + 2) * d) := by
      rw [← pow_add]; congr 1; ring
    calc chowNorm h𝔭 hdim * δ_B ^ d
        ≤ ((((2 ^ (4 * (m + 1)) * (4 * (m + 1)) * ((2 * m + 1) * d + 1)) ^ ((2 * m + 1) * d) : ℕ) : ℝ) *
            l1Norm (subPluck P_mid)) * δ_B ^ d :=
          mul_le_mul_of_nonneg_right hlower_sub (pow_nonneg hδ_pos.le d)
      _ ≤ ((((2 ^ (4 * (m + 1)) * (4 * (m + 1)) * ((2 * m + 1) * d + 1)) ^ ((2 * m + 1) * d) : ℕ) : ℝ) *
            ((2 : ℝ) ^ ((m + 1) * d) * l1Norm P_mid)) * δ_B ^ d :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsub_le (Nat.cast_nonneg _))
            (pow_nonneg hδ_pos.le d)
      _ = (((2 ^ (4 * (m + 1)) * (4 * (m + 1)) * ((2 * m + 1) * d + 1)) ^ ((2 * m + 1) * d) : ℕ) : ℝ) *
            (2 : ℝ) ^ ((m + 1) * d) * (l1Norm P_mid * δ_B ^ d) := by ring
      _ ≤ (((2 ^ (4 * (m + 1)) * (4 * (m + 1)) * ((2 * m + 1) * d + 1)) ^ ((2 * m + 1) * d) : ℕ) : ℝ) *
            (2 : ℝ) ^ ((m + 1) * d) *
            ((((m + 1) * d + 1 : ℝ) ^ (6 * m + 4)) * (2 : ℝ) ^ d * Real.sqrt (d.factorial : ℝ) *
              chowSkewNorm ω h𝔭 hdim) :=
          mul_le_mul_of_nonneg_left hstep (by positivity)
      _ = (((2 ^ (4 * (m + 1)) * (4 * (m + 1)) * ((2 * m + 1) * d + 1)) ^ ((2 * m + 1) * d) : ℕ) : ℝ) *
            ((2 : ℝ) ^ ((m + 1) * d) * (2 : ℝ) ^ d) * (((m + 1) * d + 1 : ℝ) ^ (6 * m + 4)) *
            Real.sqrt (d.factorial : ℝ) * chowSkewNorm ω h𝔭 hdim := by ring
      _ = _ := by rw [hpow2]
  have hpos : 0 < chowSkewNorm ω h𝔭 hdim := by
    by_contra hle; push Not at hle
    have h0 : chowSkewNorm ω h𝔭 hdim = 0 := le_antisymm hle (l1Norm_nonneg _)
    rw [h0, mul_zero] at hmain
    have hLpos : 0 < chowNorm h𝔭 hdim * δ_B ^ d :=
      mul_pos (lt_of_lt_of_le zero_lt_one (chowNorm_ge_one h𝔭 hdim)) (pow_pos hδ_pos d)
    linarith
  exact ⟨hmain, hpos⟩

end NormBoundsAndMembershipLowerBound

section BezoutSteps

/-- Dimension-0 archimedean Bézout inequality (`m = 0`): for `Q ∉ 𝔭` homogeneous of degree `D ≥ 1`,
`1 ≤ (√2 * D * l1Norm QC)^d * (√(d!))^D * (chowNorm 𝔭)^(D - 1) * (2^d * q₀ * chowNorm 𝔭 + chowSkewNorm ω 𝔭)`. -/
theorem archimedean_bezout_dim0 {ω : Fin 4 → ℂ} (hω0 : ω 0 = 1)
    {𝔭 : Ideal (MvPolynomial (Fin 4) ℤ)} (h𝔭 : AdmissiblePrime 𝔭) (hdim : HasDim h𝔭 0)
    {D : ℕ} (hD : 1 ≤ D) {Q : MvPolynomial (Fin 4) ℤ} (hQ_hom : Q.IsHomogeneous D) (hQ : Q ∉ 𝔭) :
    let d := chowDeg h𝔭 hdim
    let QC := Q.map (Int.castRingHom ℂ)
    let q₀ : ℝ :=
      if l1Norm QC = 0 then 0
      else min 1 (‖MvPolynomial.eval ω QC‖ / (Real.sqrt 2 * (D : ℝ) * l1Norm QC * (vecNorm ω) ^ D))
    1 ≤ (Real.sqrt 2 * (D : ℝ) * l1Norm QC) ^ d * (Real.sqrt (d.factorial : ℝ)) ^ D *
          (chowNorm h𝔭 hdim) ^ (D - 1) * ((2 : ℝ) ^ d * q₀ * chowNorm h𝔭 hdim + chowSkewNorm ω h𝔭 hdim) := by
  intro d QC q₀
  obtain ⟨a, ha0, hReq⟩ := resultant_dim0_eq_C h𝔭 hdim hQ_hom hQ
  set u0 : Fin 0 × Fin 4 → ℂ := fun p => Fin.elim0 p.1
  have h1_le : (1 : ℝ) ≤ ‖MvPolynomial.eval₂ (Int.castRingHom ℂ) u0 (resultant h𝔭 hdim hQ_hom)‖ := by
    rw [hReq, MvPolynomial.eval₂_C]
    change (1 : ℝ) ≤ ‖(a : ℂ)‖
    rw [Complex.norm_intCast]
    have hge : (1 : ℤ) ≤ |a| := Int.one_le_abs ha0
    exact_mod_cast hge
  have hpt := (pointwise_resultant_bounds_all_u hω0 h𝔭 hdim hD hQ_hom u0).1
  have hPu : l1Norm (chowLastPoly h𝔭 hdim u0) ≤ chowNorm h𝔭 hdim := by
    have h := l1Norm_chowLastPoly_le h𝔭 hdim (u := u0) (M := 1) zero_le_one (fun p => Fin.elim0 p.1)
    simpa using h
  have hQu : l1Norm (chowLastSkewPoly ω h𝔭 hdim u0) ≤ chowSkewNorm ω h𝔭 hdim := by
    have hu0 : u0 = fun p => skewVec ω (fun t => (fun q : Fin 0 × Fin 6 => Fin.elim0 q.1) (p.1, t)) p.2 := by
      funext p; exact Fin.elim0 p.1
    rw [hu0]
    exact l1Norm_chowLastSkewPoly_skew_le ω h𝔭 hdim (s := fun q => Fin.elim0 q.1) (fun q => Fin.elim0 q.1)
  have hq0_nn : 0 ≤ q₀ := by
    dsimp only [q₀]; split_ifs with h0
    · exact le_rfl
    · have := l1Norm_nonneg QC; have := vecNorm_nonneg ω; exact le_min zero_le_one (by positivity)
  have hP_nn := l1Norm_nonneg (chowLastPoly h𝔭 hdim u0)
  have hQ_nn := l1Norm_nonneg (chowLastSkewPoly ω h𝔭 hdim u0)
  have hC_nn : 0 ≤ (Real.sqrt 2 * (D : ℝ) * l1Norm QC) ^ d * (Real.sqrt (d.factorial : ℝ)) ^ D := by
    have := l1Norm_nonneg QC; positivity
  refine h1_le.trans (hpt.trans ?_)
  have hpow : (l1Norm (chowLastPoly h𝔭 hdim u0)) ^ (D - 1) ≤ (chowNorm h𝔭 hdim) ^ (D - 1) :=
    pow_le_pow_left₀ hP_nn hPu _
  have hsum : (2 : ℝ) ^ d * q₀ * l1Norm (chowLastPoly h𝔭 hdim u0) +
      l1Norm (chowLastSkewPoly ω h𝔭 hdim u0) ≤
      (2 : ℝ) ^ d * q₀ * chowNorm h𝔭 hdim + chowSkewNorm ω h𝔭 hdim :=
    (add_le_add (mul_le_mul_of_nonneg_left hPu (by positivity)) hQu)
  have hmul := mul_le_mul hpow hsum (by positivity) (pow_nonneg (by linarith [chowNorm_ge_one h𝔭 hdim]) _)
  have hfinal := mul_le_mul_of_nonneg_left hmul hC_nn
  linarith

private lemma resultant_isHomogeneous_total {𝔭 : Ideal (MvPolynomial (Fin 4) ℤ)}
    (h𝔭 : AdmissiblePrime 𝔭) {m : ℕ} (hdim : HasDim h𝔭 m)
    {D : ℕ} {Q : MvPolynomial (Fin 4) ℤ} (hQ_hom : Q.IsHomogeneous D) :
    (resultant h𝔭 hdim hQ_hom).IsHomogeneous (m * (chowDeg h𝔭 hdim * D)) := by
  intro e he
  have hrow : ∀ j : Fin m, ∑ k : Fin 4, e (j, k) = chowDeg h𝔭 hdim * D := fun j => by
    have hw := resultant_isWeightedHomogeneous h𝔭 hdim hQ_hom j he
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at hw
    simp only [rowWeightLt, smul_eq_mul, mul_ite, mul_one, mul_zero] at hw
    rw [Fintype.sum_prod_type] at hw
    have hinner : ∀ x : Fin m, (∑ k : Fin 4, if x = j then e (x, k) else 0) =
        if x = j then ∑ k : Fin 4, e (x, k) else 0 := fun x => by split_ifs <;> simp
    simp_rw [hinner] at hw
    simpa [Finset.sum_ite_eq'] using hw
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
  simp only [Pi.one_apply, smul_eq_mul, mul_one, Fintype.sum_prod_type, hrow, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin]

/-- Dimension-drop archimedean Bézout step (`m' + 1 → m'`): given an admissible prime `𝔭` of
dimension `m' + 1` and homogeneous `Q ∉ 𝔭` of degree `D ≥ 1`, produces primes `𝔮_k ≥ 𝔭` of
dimension `m'` containing `Q` with multiplicities `e_k ≥ 1` satisfying:
1. Degree Bézout: `∑ k, e k * deg(𝔮_k) ≤ deg(𝔭) * D`,
2. Height Bézout on `∏ k, chowNorm(𝔮_k)^(e k)`,
3. Skew-value Bézout on `∏ k, chowSkewNorm(ω, 𝔮_k)^(e k)`. -/
theorem archimedean_bezout_step {ω : Fin 4 → ℂ} (hω0 : ω 0 = 1)
    {𝔭 : Ideal (MvPolynomial (Fin 4) ℤ)} (h𝔭 : AdmissiblePrime 𝔭) {m' : ℕ} (hdim : HasDim h𝔭 (m' + 1))
    {D : ℕ} (hD : 1 ≤ D) {Q : MvPolynomial (Fin 4) ℤ} (hQ_hom : Q.IsHomogeneous D) (hQ : Q ∉ 𝔭) :
    let d := chowDeg h𝔭 hdim
    let m := m' + 1
    let QC := Q.map (Int.castRingHom ℂ)
    let q₀ : ℝ :=
      if l1Norm QC = 0 then 0
      else min 1 (‖MvPolynomial.eval ω QC‖ / (Real.sqrt 2 * (D : ℝ) * l1Norm QC * (vecNorm ω) ^ D))
    let Fmax : ℝ := (3 * vecNorm ω) ^ (m * d) * chowNorm h𝔭 hdim
    let TD : ℕ := m * (d * D)
    ∃ (n : ℕ) (𝔮 : Fin n → Ideal (MvPolynomial (Fin 4) ℤ))
      (h𝔮 : ∀ k, AdmissiblePrime (𝔮 k))
      (hdim_q : ∀ k, HasDim (h𝔮 k) m')
      (e : Fin n → ℕ),
      (∀ k, 𝔭 ≤ 𝔮 k ∧ Q ∈ 𝔮 k ∧ 1 ≤ e k) ∧
      (∑ k : Fin n, e k * chowDeg (h𝔮 k) (hdim_q k) ≤ d * D) ∧
      (∏ k : Fin n, (chowNorm (h𝔮 k) (hdim_q k)) ^ (e k) ≤
        (((2 ^ (4 * m) * (4 * m) * (TD + 1)) ^ TD : ℕ) : ℝ) *
        ((TD + 1 : ℝ) ^ (4 * m)) *
        (2 * Real.sqrt 2 * (D : ℝ) * l1Norm QC) ^ d * (Real.sqrt (d.factorial : ℝ)) ^ D *
        (chowNorm h𝔭 hdim) ^ D) ∧
      (∏ k : Fin n, (chowSkewNorm ω (h𝔮 k) (hdim_q k)) ^ (e k) ≤
        (((2 ^ (6 * m) * (6 * m) * (TD + 1)) ^ TD : ℕ) : ℝ) *
        ((TD + 1 : ℝ) ^ (6 * m)) *
        (Real.sqrt 2 * (D : ℝ) * l1Norm QC) ^ d * (Real.sqrt (d.factorial : ℝ)) ^ D *
        Fmax ^ (D - 1) * ((2 : ℝ) ^ d * q₀ * Fmax + chowSkewNorm ω h𝔭 hdim)) := by
  classical
  intro d m QC q₀ Fmax TD
  obtain ⟨a, H_lead, n, 𝔮, h𝔮, hdim_q, e, ha0, hH0, hHindep, _, hq_prop, hR_eq, hbez⟩ :=
    resultant_factorization h𝔭 hdim hQ_hom hQ
  set R := resultant h𝔭 hdim hQ_hom
  have hR_hom : R.IsHomogeneous TD := resultant_isHomogeneous_total h𝔭 hdim hQ_hom
  have hprod_hom : (∏ k : Fin n, (chowForm (h𝔮 k) (hdim_q k)) ^ (e k)).IsHomogeneous
      (∑ k : Fin n, e k * (m * chowDeg (h𝔮 k) (hdim_q k))) := by
    have hgen : ∀ s : Finset (Fin n),
        (∏ k ∈ s, (chowForm (h𝔮 k) (hdim_q k)) ^ (e k)).IsHomogeneous
          (∑ k ∈ s, e k * (m * chowDeg (h𝔮 k) (hdim_q k))) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using MvPolynomial.isHomogeneous_one _ ℤ
      | @insert k s hk ih =>
        rw [Finset.prod_insert hk, Finset.sum_insert hk]
        have hpow : ((chowForm (h𝔮 k) (hdim_q k)) ^ (e k)).IsHomogeneous
            (e k * (m * chowDeg (h𝔮 k) (hdim_q k))) := by
          have h1 := (chowForm_isHomogeneous_total (h𝔮 k) (hdim_q k)).pow (e k)
          simpa [smul_eq_mul, mul_comm, m] using h1
        exact hpow.mul ih
    exact hgen Finset.univ
  have hCa0 : (MvPolynomial.C a : R1 ℤ m) ≠ 0 := fun h0 => ha0 (MvPolynomial.C_eq_zero.mp h0)
  have hprod0 : (∏ k : Fin n, (chowForm (h𝔮 k) (hdim_q k)) ^ (e k)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _ (chowForm_ne_zero (h𝔮 k) (hdim_q k))
  have hH_hom_ex : ∃ dH : ℕ, H_lead.IsHomogeneous dH ∧
      dH + ∑ k : Fin n, e k * (m * chowDeg (h𝔮 k) (hdim_q k)) = TD := by
    have hR_hom' := hR_hom
    rw [hR_eq] at hR_hom'
    obtain ⟨d1, d2, hd1, hd2, hsum1⟩ := isWeightedHomogeneous_of_mul (mul_ne_zero (mul_ne_zero hCa0 hH0) hprod0) hR_hom'
    have hd2_eq : d2 = ∑ k : Fin n, e k * (m * chowDeg (h𝔮 k) (hdim_q k)) :=
      isWeightedHomogeneous_unique hprod0 hd2 hprod_hom
    obtain ⟨dCa, dH, hdCa, hdH, hsum2⟩ := isWeightedHomogeneous_of_mul (mul_ne_zero hCa0 hH0) hd1
    have hdCa_eq : dCa = 0 := isWeightedHomogeneous_unique hCa0 hdCa (MvPolynomial.isHomogeneous_C _ a)
    exact ⟨dH, hdH, by omega⟩
  obtain ⟨dH, hdH, hdeg_tot⟩ := hH_hom_ex
  have ha_ge1 : (1 : ℝ) ≤ ‖(a : ℂ)‖ := by
    rw [Complex.norm_intCast]; exact_mod_cast Int.one_le_abs ha0
  let idx := Option ((k : Fin n) × Fin (e k))
  let deg : idx → ℕ
    | none => dH
    | some ⟨k, _⟩ => m * chowDeg (h𝔮 k) (hdim_q k)
  have hdeg_sum : ∑ i : idx, deg i = TD := by
    rw [Fintype.sum_option, Fintype.sum_sigma]
    simpa [deg] using hdeg_tot
  refine ⟨n, 𝔮, h𝔮, hdim_q, e, hq_prop, hbez, ?_, ?_⟩
  · -- 1. Height Bézout via un-skewed discrete Parseval + `l1Norm_prod_le_of_eq_C_mul_prod`!
    set RC := R.map (Int.castRingHom ℂ)
    have hRC_hom : RC.IsHomogeneous TD := hR_hom.map _
    let fac : idx → MvPolynomial (Fin m × Fin 4) ℂ
      | none => H_lead.map (Int.castRingHom ℂ)
      | some ⟨k, _⟩ => (chowForm (h𝔮 k) (hdim_q k)).map (Int.castRingHom ℂ)
    have hfac_hom : ∀ i ∈ (Finset.univ : Finset idx), (fac i).IsHomogeneous (deg i) := by
      intro i _
      rcases i with _ | ⟨k, _⟩
      · exact hdH.map _
      · exact (chowForm_isHomogeneous_total (h𝔮 k) (hdim_q k)).map _
    have hRC_fac : MvPolynomial.C (a : ℂ) * ∏ i : idx, fac i = RC := by
      have hinner : ∏ i : idx, fac i =
          H_lead.map (Int.castRingHom ℂ) * ∏ k : Fin n, ((chowForm (h𝔮 k) (hdim_q k)).map (Int.castRingHom ℂ)) ^ (e k) := by
        rw [Fintype.prod_option, Fintype.prod_sigma]
        refine congrArg (H_lead.map (Int.castRingHom ℂ) * ·) (Finset.prod_congr rfl fun k _ => ?_)
        simp [fac]
      rw [hinner]
      dsimp only [RC]
      rw [hR_eq, map_mul, map_mul, MvPolynomial.map_C, map_prod, mul_assoc]
      have hpow_eq : (∏ k : Fin n, ((chowForm (h𝔮 k) (hdim_q k)) ^ (e k)).map (Int.castRingHom ℂ)) =
          ∏ k : Fin n, ((chowForm (h𝔮 k) (hdim_q k)).map (Int.castRingHom ℂ)) ^ (e k) :=
        Finset.prod_congr rfl fun k _ => map_pow _ _ _
      rw [hpow_eq]; rfl
    have hcard_eq : Fintype.card (Fin m × Fin 4) = 4 * m := by simp [mul_comm]
    have hmax_eq : max (4 * m) 1 = 4 * m := max_eq_left (by omega)
    have hprod_bound := l1Norm_prod_le_of_eq_C_mul_prod Finset.univ (a : ℂ) fac deg hfac_hom
    rw [hRC_fac, hdeg_sum, hcard_eq, hmax_eq, Fintype.prod_option, Fintype.prod_sigma] at hprod_bound
    have hH_ge1 : (1 : ℝ) ≤ l1Norm (H_lead.map (Int.castRingHom ℂ)) :=
      l1Norm_ge_one_of_int_ne_zero hH0
    have hLHS_le : ∏ k : Fin n, (chowNorm (h𝔮 k) (hdim_q k)) ^ (e k) ≤
        ‖(a : ℂ)‖ * (l1Norm (fac none) * ∏ k : Fin n, ∏ _r : Fin (e k), l1Norm (fac (some ⟨k, _r⟩))) := by
      have heq_prod : ∏ k : Fin n, ∏ _r : Fin (e k), l1Norm (fac (some ⟨k, _r⟩)) =
          ∏ k : Fin n, (chowNorm (h𝔮 k) (hdim_q k)) ^ (e k) :=
        Finset.prod_congr rfl fun k _ => by simp [fac, chowNorm]
      rw [heq_prod]
      have hP_nn : 0 ≤ ∏ k : Fin n, (chowNorm (h𝔮 k) (hdim_q k)) ^ (e k) :=
        Finset.prod_nonneg fun k _ => pow_nonneg (l1Norm_nonneg _) _
      have h1 : 1 ≤ ‖(a : ℂ)‖ * l1Norm (fac none) := by
        have hH1 : 1 ≤ l1Norm (fac none) := hH_ge1
        exact one_mul (1 : ℝ) ▸ mul_le_mul ha_ge1 hH1 zero_le_one (norm_nonneg _)
      calc ∏ k : Fin n, (chowNorm (h𝔮 k) (hdim_q k)) ^ (e k)
          = 1 * ∏ k : Fin n, (chowNorm (h𝔮 k) (hdim_q k)) ^ (e k) := (one_mul _).symm
        _ ≤ (‖(a : ℂ)‖ * l1Norm (fac none)) * ∏ k : Fin n, (chowNorm (h𝔮 k) (hdim_q k)) ^ (e k) :=
            mul_le_mul_of_nonneg_right h1 hP_nn
        _ = _ := by ring
    set B : ℕ := TD + 1
    have hRC_deg : ∀ u ∈ RC.support, ∀ p : Fin m × Fin 4, u p < B := fun u hu p => by
      have hdeg : ∑ q : Fin m × Fin 4, u q = TD := by
        have hw := hRC_hom (MvPolynomial.mem_support_iff.mp hu)
        simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hw
      have hle : u p ≤ TD :=
        hdeg ▸ Finset.single_le_sum (f := fun q => u q) (fun _ _ => Nat.zero_le _) (Finset.mem_univ p)
      omega
    set M_R : ℝ := (2 * Real.sqrt 2 * (D : ℝ) * l1Norm QC) ^ d *
      (Real.sqrt (d.factorial : ℝ)) ^ D * (chowNorm h𝔭 hdim) ^ D
    have hMR_nn : 0 ≤ M_R := by
      dsimp only [M_R]; have := l1Norm_nonneg QC; have := chowNorm_ge_one h𝔭 hdim; positivity
    have hRC_sup : ∀ r : (Fin m × Fin 4) → Fin B,
        ‖MvPolynomial.eval (fun p => rootOfUnity B ^ (r p : ℕ)) RC‖ ≤ M_R := fun r => by
      set u : Fin m × Fin 4 → ℂ := fun p => rootOfUnity B ^ (r p : ℕ)
      have hev : MvPolynomial.eval u RC = MvPolynomial.eval₂ (Int.castRingHom ℂ) u R := by
        dsimp only [RC]; rw [MvPolynomial.eval_map]
      rw [hev]
      have hpt := (pointwise_resultant_bounds_all_u hω0 h𝔭 hdim hD hQ_hom u).2
      have hPu : l1Norm (chowLastPoly h𝔭 hdim u) ≤ chowNorm h𝔭 hdim := by
        have h := l1Norm_chowLastPoly_le h𝔭 hdim (u := u) (M := 1) zero_le_one
          (fun p => by dsimp only [u]; rw [norm_rootOfUnity_pow])
        simpa using h
      have hpow : (l1Norm (chowLastPoly h𝔭 hdim u)) ^ D ≤ (chowNorm h𝔭 hdim) ^ D :=
        pow_le_pow_left₀ (l1Norm_nonneg _) hPu D
      refine hpt.trans (mul_le_mul_of_nonneg_left hpow ?_)
      have := l1Norm_nonneg QC; positivity
    have hRC_le : l1Norm RC ≤ ((TD + 1 : ℝ) ^ (4 * m)) * M_R := by
      have h1 := l1Norm_le_of_sup_rootsOfUnity (B := B) (by omega) RC hRC_deg hMR_nn hRC_sup
      rw [hcard_eq] at h1
      simpa [B] using h1
    calc ∏ k : Fin n, (chowNorm (h𝔮 k) (hdim_q k)) ^ (e k)
        ≤ (((2 ^ (4 * m) * (4 * m) * (TD + 1)) ^ TD : ℕ) : ℝ) * l1Norm RC := hLHS_le.trans hprod_bound
      _ ≤ (((2 ^ (4 * m) * (4 * m) * (TD + 1)) ^ TD : ℕ) : ℝ) * (((TD + 1 : ℝ) ^ (4 * m)) * M_R) :=
          mul_le_mul_of_nonneg_left hRC_le (Nat.cast_nonneg _)
      _ = _ := by dsimp only [M_R]; ring
  · -- 2. Skew-Value Bézout via skewed discrete Parseval + `l1Norm_evalSkewC_Hlead_ge`!
    set RS := evalSkewC ω m R
    have hRS_hom : RS.IsHomogeneous TD := evalSkewC_isHomogeneous ω hR_hom
    let fac : idx → MvPolynomial (Fin m × Fin 6) ℂ
      | none => evalSkewC ω m H_lead
      | some ⟨k, _⟩ => evalSkewC ω m (chowForm (h𝔮 k) (hdim_q k))
    have hfac_hom : ∀ i ∈ (Finset.univ : Finset idx), (fac i).IsHomogeneous (deg i) := by
      intro i _
      rcases i with _ | ⟨k, _⟩
      · exact evalSkewC_isHomogeneous ω hdH
      · exact evalSkewC_isHomogeneous ω (chowForm_isHomogeneous_total (h𝔮 k) (hdim_q k))
    have hRS_fac : MvPolynomial.C (a : ℂ) * ∏ i : idx, fac i = RS := by
      have hinner : ∏ i : idx, fac i =
          evalSkewC ω m H_lead * ∏ k : Fin n, (evalSkewC ω m (chowForm (h𝔮 k) (hdim_q k))) ^ (e k) := by
        rw [Fintype.prod_option, Fintype.prod_sigma]
        refine congrArg (evalSkewC ω m H_lead * ·) (Finset.prod_congr rfl fun k _ => ?_)
        simp [fac]
      rw [hinner]
      dsimp only [RS]
      rw [hR_eq, map_mul, map_mul, map_prod, mul_assoc]
      have hCa : evalSkewC ω m (MvPolynomial.C a) = MvPolynomial.C (a : ℂ) := by simp [evalSkewC]
      have hpow_eq : (∏ k : Fin n, evalSkewC ω m ((chowForm (h𝔮 k) (hdim_q k)) ^ (e k))) =
          ∏ k : Fin n, (evalSkewC ω m (chowForm (h𝔮 k) (hdim_q k))) ^ (e k) :=
        Finset.prod_congr rfl fun k _ => map_pow _ _ _
      rw [hCa, hpow_eq]
    have hcard_eq : Fintype.card (Fin m × Fin 6) = 6 * m := by simp [mul_comm]
    have hmax_eq : max (6 * m) 1 = 6 * m := max_eq_left (by omega)
    have hprod_bound := l1Norm_prod_le_of_eq_C_mul_prod Finset.univ (a : ℂ) fac deg hfac_hom
    rw [hRS_fac, hdeg_sum, hcard_eq, hmax_eq, Fintype.prod_option, Fintype.prod_sigma] at hprod_bound
    have hH_ge1 : (1 : ℝ) ≤ l1Norm (evalSkewC ω m H_lead) :=
      (l1Norm_ge_one_of_int_ne_zero hH0).trans (l1Norm_evalSkewC_Hlead_ge hω0 hHindep)
    have hLHS_le : ∏ k : Fin n, (chowSkewNorm ω (h𝔮 k) (hdim_q k)) ^ (e k) ≤
        ‖(a : ℂ)‖ * (l1Norm (fac none) * ∏ k : Fin n, ∏ _r : Fin (e k), l1Norm (fac (some ⟨k, _r⟩))) := by
      have heq_prod : ∏ k : Fin n, ∏ _r : Fin (e k), l1Norm (fac (some ⟨k, _r⟩)) =
          ∏ k : Fin n, (chowSkewNorm ω (h𝔮 k) (hdim_q k)) ^ (e k) :=
        Finset.prod_congr rfl fun k _ => by simp [fac, chowSkewNorm, m]
      rw [heq_prod]
      have hP_nn : 0 ≤ ∏ k : Fin n, (chowSkewNorm ω (h𝔮 k) (hdim_q k)) ^ (e k) :=
        Finset.prod_nonneg fun k _ => pow_nonneg (l1Norm_nonneg _) _
      have h1 : 1 ≤ ‖(a : ℂ)‖ * l1Norm (fac none) := by
        have hH1 : 1 ≤ l1Norm (fac none) := hH_ge1
        exact one_mul (1 : ℝ) ▸ mul_le_mul ha_ge1 hH1 zero_le_one (norm_nonneg _)
      calc ∏ k : Fin n, (chowSkewNorm ω (h𝔮 k) (hdim_q k)) ^ (e k)
          = 1 * ∏ k : Fin n, (chowSkewNorm ω (h𝔮 k) (hdim_q k)) ^ (e k) := (one_mul _).symm
        _ ≤ (‖(a : ℂ)‖ * l1Norm (fac none)) * ∏ k : Fin n, (chowSkewNorm ω (h𝔮 k) (hdim_q k)) ^ (e k) :=
            mul_le_mul_of_nonneg_right h1 hP_nn
        _ = _ := by ring
    set B : ℕ := TD + 1
    have hRS_deg : ∀ u ∈ RS.support, ∀ p : Fin m × Fin 6, u p < B := fun u hu p => by
      have hdeg : ∑ q : Fin m × Fin 6, u q = TD := by
        have hw := hRS_hom (MvPolynomial.mem_support_iff.mp hu)
        simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hw
      have hle : u p ≤ TD :=
        hdeg ▸ Finset.single_le_sum (f := fun q => u q) (fun _ _ => Nat.zero_le _) (Finset.mem_univ p)
      omega
    have hq0_nn : 0 ≤ q₀ := by
      dsimp only [q₀]; split_ifs with h0
      · exact le_rfl
      · have := l1Norm_nonneg QC; have := vecNorm_nonneg ω; exact le_min zero_le_one (by positivity)
    set M_S : ℝ := (Real.sqrt 2 * (D : ℝ) * l1Norm QC) ^ d * (Real.sqrt (d.factorial : ℝ)) ^ D *
      Fmax ^ (D - 1) * ((2 : ℝ) ^ d * q₀ * Fmax + chowSkewNorm ω h𝔭 hdim)
    have hFmax_nn : 0 ≤ Fmax := by
      dsimp only [Fmax]; have := vecNorm_nonneg ω; have := chowNorm_ge_one h𝔭 hdim; positivity
    have hMS_nn : 0 ≤ M_S := by
      dsimp only [M_S]; have := l1Norm_nonneg QC
      have := l1Norm_nonneg (evalSkewC ω (m + 1) (chowForm h𝔭 hdim)); dsimp only [chowSkewNorm]; positivity
    have hRS_sup : ∀ r : (Fin m × Fin 6) → Fin B,
        ‖MvPolynomial.eval (fun p => rootOfUnity B ^ (r p : ℕ)) RS‖ ≤ M_S := fun r => by
      set s : Fin m × Fin 6 → ℂ := fun p => rootOfUnity B ^ (r p : ℕ)
      set u : Fin m × Fin 4 → ℂ := fun p => skewVec ω (fun t => s (p.1, t)) p.2
      have hs1 : ∀ p, ‖s p‖ ≤ 1 := fun p => by dsimp only [s]; rw [norm_rootOfUnity_pow]
      have hu_le : ∀ p, ‖u p‖ ≤ 3 * vecNorm ω := fun p =>
        norm_skewVec_le ω (fun t => s (p.1, t)) (fun t => hs1 (p.1, t)) p.2
      have hev : MvPolynomial.eval s RS = MvPolynomial.eval₂ (Int.castRingHom ℂ) u R :=
        eval_evalSkewC ω s R
      rw [hev]
      have hpt := (pointwise_resultant_bounds_all_u hω0 h𝔭 hdim hD hQ_hom u).1
      have hPu : l1Norm (chowLastPoly h𝔭 hdim u) ≤ Fmax :=
        l1Norm_chowLastPoly_le h𝔭 hdim (mul_nonneg (by norm_num) (vecNorm_nonneg ω)) hu_le
      have hQu : l1Norm (chowLastSkewPoly ω h𝔭 hdim u) ≤ chowSkewNorm ω h𝔭 hdim :=
        l1Norm_chowLastSkewPoly_skew_le ω h𝔭 hdim hs1
      have hP_nn := l1Norm_nonneg (chowLastPoly h𝔭 hdim u)
      have hQ_nn := l1Norm_nonneg (chowLastSkewPoly ω h𝔭 hdim u)
      have hC_nn : 0 ≤ (Real.sqrt 2 * (D : ℝ) * l1Norm QC) ^ d * (Real.sqrt (d.factorial : ℝ)) ^ D := by
        have := l1Norm_nonneg QC; positivity
      have hpow : (l1Norm (chowLastPoly h𝔭 hdim u)) ^ (D - 1) ≤ Fmax ^ (D - 1) :=
        pow_le_pow_left₀ hP_nn hPu _
      have hsum : (2 : ℝ) ^ d * q₀ * l1Norm (chowLastPoly h𝔭 hdim u) +
          l1Norm (chowLastSkewPoly ω h𝔭 hdim u) ≤
          (2 : ℝ) ^ d * q₀ * Fmax + chowSkewNorm ω h𝔭 hdim :=
        (add_le_add (mul_le_mul_of_nonneg_left hPu (by positivity)) hQu)
      have hmul := mul_le_mul hpow hsum (by positivity) (pow_nonneg hFmax_nn _)
      have hfinal := mul_le_mul_of_nonneg_left hmul hC_nn
      dsimp only [M_S]
      linarith
    have hRS_le : l1Norm RS ≤ ((TD + 1 : ℝ) ^ (6 * m)) * M_S := by
      have h1 := l1Norm_le_of_sup_rootsOfUnity (B := B) (by omega) RS hRS_deg hMS_nn hRS_sup
      rw [hcard_eq] at h1
      simpa [B] using h1
    calc ∏ k : Fin n, (chowSkewNorm ω (h𝔮 k) (hdim_q k)) ^ (e k)
        ≤ (((2 ^ (6 * m) * (6 * m) * (TD + 1)) ^ TD : ℕ) : ℝ) * l1Norm RS := hLHS_le.trans hprod_bound
      _ ≤ (((2 ^ (6 * m) * (6 * m) * (TD + 1)) ^ TD : ℕ) : ℝ) * (((TD + 1 : ℝ) ^ (6 * m)) * M_S) :=
          mul_le_mul_of_nonneg_left hRS_le (Nat.cast_nonneg _)
      _ = _ := by dsimp only [M_S]; ring

end BezoutSteps

end Nesterenko1996.Criterion
