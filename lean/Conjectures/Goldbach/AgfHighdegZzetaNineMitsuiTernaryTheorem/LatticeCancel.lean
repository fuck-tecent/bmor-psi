import Conjectures.Goldbach.AgfHighdegZzetaNineMitsuiTernaryTheorem.Desmooth
import Conjectures.Goldbach.AgfHighdegZzetaNineMitsuiTernaryTheorem.CharIdeal
import Conjectures.Goldbach.AgfHighdegZzetaNineMitsuiTernaryTheorem.LatticePure

open NumberField Filter Topology
open scoped Classical
noncomputable section
namespace CMGoldNine

variable {K : Type} [Field K] [NumberField K]

private lemma goodMode_const_one (K : Type) [Field K] [NumberField K] :
    GoodMode (fun _ : Arch K => (1 : ℂ)) 1 where
  one_le := le_rfl
  norm _ _ := norm_one
  mul _ _ := (one_mul _).symm
  scale _ _ _ _ := rfl
  lip x y r hr _ _ := by
    rw [sub_self, norm_zero]
    positivity

/-- A principal finite character imposes no constraint on units. Hence its
angular factor alone already defines an ideal character at level one. -/
private lemma pure_ideal_of_principal [IsPrincipalIdealRing (𝓞 K)] {d : 𝓞 K}
    {ψ : Arch K → ℂ} {L : ℝ} (hψ : GoodMode ψ L)
    (ξ : Ideal (𝓞 K) →*₀ ℂ)
    (hξ : ∀ x : 𝓞 K, x ≠ 0 → ξ (spanI x) = qCharEval (1 : QChar d) x * ψ (emb x)) :
    ∃ η : Ideal (𝓞 K) →*₀ ℂ, ∀ x : 𝓞 K, x ≠ 0 → η (spanI x) = ψ (emb x) := by
  have hu (u : (𝓞 K)ˣ) :
      qCharEval (1 : QChar (1 : 𝓞 K)) (u : 𝓞 K) * ψ (emb (u : 𝓞 K)) = 1 := by
    have h := hξ u u.ne_zero
    have hs : spanI (u : 𝓞 K) = 1 := by
      rw [spanI, Ideal.span_singleton_eq_top.mpr u.isUnit, Ideal.one_eq_top]
    rw [hs, map_one, qCharEval_one_apply, ite_eq_left (qIsCoprime_unit d u)] at h
    rw [qCharEval_one_apply, ite_eq_left (qIsCoprime_unit 1 u)]
    exact h.symm
  obtain ⟨η, _, hη⟩ := exists_charIdeal one_ne_zero 1 ψ hψ.norm hψ.mul hu
  refine ⟨η, fun x hx => ?_⟩
  rw [hη x hx, qCharEval_one_apply, ite_eq_left isCoprime_one_right, one_mul]

variable [IsTotallyComplex K] [IsPrincipalIdealRing (𝓞 K)]

/-- The finite residue average kills nonprincipal characters. In the principal
case the remaining average is controlled by the pure angular estimate. -/
theorem lattice_cancel {δ C : ℝ} {k : ℕ}
    (hδ : 0 < δ) (hC : 1 ≤ C) (hg : GridBound K δ C k) :
    SmoothLatticeBound K δ (2*C) k := by
  constructor
  · have hξ (x : 𝓞 K) (hx : x ≠ 0) : idealOne K (spanI x) = 1 :=
      idealOne_apply (mt spanI_eq_zero.mp hx)
    obtain ⟨b, hmain, ht, _⟩ := pure_sm_error hδ hC hg (goodMode_const_one K) (idealOne K) hξ
    rw [tendsto_nhds_unique ht (sm_limit_idealOne K), mul_one] at hmain
    intro N hN
    exact (hmain N hN).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  intro d hd χ ψ L hψ hmode ξ _ hξ N hN
  have hn : 1 ≤ (nrm d : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero (mt nrm_eq_zero.mp hd))
  have hL := hψ.one_le
  let E := C * L * (nrm d : ℝ) ^ k * (N : ℝ) ^ (1-δ)
  have hshift (t : 𝓞 K) (ht : ht t ≤ (nrm d : ℝ)) :
      ∑ᶠ y, ‖smWeight ψ N (y+t) - smWeight ψ N y‖ ≤ E := by
    have hreg (v : InfinitePlace K) :
        1 ≤ ‖emb (1 : 𝓞 K) v‖ ∧ ‖emb (1 : 𝓞 K) v‖ ≤ (nrm d : ℝ) * 1 := by
      simpa only [emb_one, Pi.one_apply, norm_one, mul_one] using And.intro le_rfl hn
    simpa only [show nrm (1 : 𝓞 K) = 1 by simp [nrm], one_mul, E] using
      hg hψ zero_lt_one hn hreg (t := t) (by rwa [mul_one]) N hN
  rw [mul_zero, sub_zero, ← sm_orbit hψ hN hd χ ξ hξ,
    show 2*C*L*(nrm d : ℝ)^k*(N : ℝ)^(1-δ) = E + E by unfold E; ring]
  have hf := smWeight_finite hψ hN
  by_cases hχ : χ = 1
  · subst χ
    obtain ⟨η, hη⟩ := pure_ideal_of_principal hψ ξ hξ
    obtain ⟨b, hb, _, hz⟩ := pure_sm_error hδ hC hg hψ η hη
    have hp := hb N hN
    rw [hz (hmode.resolve_left (fun h => h rfl)), mul_zero, sub_zero] at hp
    refine (norm_finsum_qCharEval_mul_le_add hd 1 _ hf hshift).trans ?_
    rw [sm_orbit_pure hψ hN η hη]
    have hpow : C * L ≤ C * L * (nrm d : ℝ) ^ k :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ hn)
    exact add_le_add (hp.trans (mul_le_mul_of_nonneg_right hpow (by positivity))) le_rfl
  · exact (norm_finsum_qCharEval_mul_le hd hχ _ hf hshift).trans
      (le_add_of_nonneg_right (by unfold E; positivity))

/-- The triangular and sharp counts obey the same uniform bound in the
finite level and the angular complexity, with half the saving exponent. -/
theorem lattice_bound_of_grid {δ C : ℝ} {k : ℕ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1/2) (hC : 1 ≤ C) (hg : GridBound K δ C k) :
    ∃ E : ℝ, 1 ≤ E ∧ LatticeBound K (δ/2) E k := by
  obtain ⟨hmain, hcancel⟩ := lattice_cancel hδ hC hg
  have h2C : 1 ≤ 2*C := by linarith
  obtain ⟨E, hE, hcount, hsharp⟩ := desmooth K hδ hδ' h2C hmain
  refine ⟨E*(2*C), one_le_mul_of_one_le_of_one_le hE h2C, ?_, ?_⟩
  · intro N hN
    exact (hcount N hN).trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (by positivity) h2C) (by positivity))
  intro d hd χ ψ L hψ hmode ξ hnorm hξ
  have hn : 1 ≤ (nrm d : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero (mt nrm_eq_zero.mp hd))
  have hD := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le h2C hψ.one_le) (one_le_pow₀ (n := k) hn)
  simpa only [mul_assoc] using
    hsharp ξ hnorm _ hD (hcancel hd hψ hmode ξ hnorm hξ)

omit [IsTotallyComplex K] in
/-- In a principal ideal ring the value on a generator determines the value
on the ideal. Thus the finite real modes satisfy the same estimate. -/
theorem LatticeBound.ray {δ C : ℝ} {k : ℕ} (hl : LatticeBound K δ C k) :
    RayBound K δ C k := by
  intro d hd χ hχ _ ξ hξ
  have hnorm (I : Ideal (𝓞 K)) : ‖ξ I‖ ≤ 1 := by
    by_cases hI : I = 0
    · rw [hI, map_zero, norm_zero]
      exact zero_le_one
    rw [← spanI_gen I, hξ _ (gen_ne_zero hI)]
    exact norm_qCharEval_le_one hd χ _
  have h := hl.2 hd (goodMode_const_one K) (Or.inl hχ) ξ hnorm
    (fun x hx => by rw [hξ _ hx, mul_one])
  rwa [mul_one] at h

end CMGoldNine
end
