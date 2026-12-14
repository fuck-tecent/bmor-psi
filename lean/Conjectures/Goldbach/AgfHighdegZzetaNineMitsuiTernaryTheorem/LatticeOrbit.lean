import Conjectures.Goldbach.AgfHighdegZzetaNineMitsuiTernaryTheorem.LatticeDefs
import Conjectures.Goldbach.AgfHighdegZzetaNineMitsuiTernaryTheorem.QCharBasic

/- Passing from compactly supported lattice sums to ideal sums.
The unit orbit of a generator is counted with total weight one.
Dilation of the argument translates the unit partition but does not change its mass. -/

open NumberField
open scoped Classical
noncomputable section
namespace CMGoldNine

variable {K : Type} [Field K] [NumberField K]

private lemma sm_zero (ψ : Arch K → ℂ) (N : ℕ) : smWeight ψ N 0 = 0 := by
  rw [smWeight, emb_zero, shape_zero, Complex.ofReal_zero, mul_zero, zero_mul]

variable [IsTotallyComplex K] [IsPrincipalIdealRing (𝓞 K)]

/-- There are finitely many relevant ideals and only finitely many relevant
generators of each ideal. -/
theorem smWeight_finite {ψ : Arch K → ℂ} {L : ℝ} (_hψ : GoodMode ψ L)
    {N : ℕ} (hN : 1 ≤ N) : (Function.support (smWeight ψ N)).Finite := by
  let U (I : Ideal (𝓞 K)) :=
    Function.support (fun u : (𝓞 K)ˣ => shape (emb (u : 𝓞 K) * emb (gen I)))
  let S (I : Ideal (𝓞 K)) := (fun u : (𝓞 K)ˣ => gen I * (u : 𝓞 K)) '' U I
  have hS (I : Ideal (𝓞 K)) : (S I).Finite := (shape_finite (gen I)).image _
  refine ((idealBall K N).finite_toSet.biUnion (t := S) (fun I _ => hS I)).subset ?_
  intro x hx
  change smWeight ψ N x ≠ 0 at hx
  have hx0 : x ≠ 0 := by rintro rfl; exact hx (sm_zero _ _)
  have hn : nrm x ≤ N := by
    by_contra! h
    exact hx (by rw [smWeight, tri_of_lt hN h, Complex.ofReal_zero, zero_mul, zero_mul])
  have hs : shape (emb x) ≠ 0 := by
    intro h
    exact hx (by rw [smWeight, h, Complex.ofReal_zero, mul_zero, zero_mul])
  have hi : spanI x ∈ idealBall K N :=
    mem_idealBall.mpr ⟨mt spanI_eq_zero.mp hx0, by rwa [absNorm_spanI]⟩
  obtain ⟨u, hu⟩ := spanI_eq_iff_exists_unit.mp (show spanI x = spanI x from rfl)
  refine Set.mem_iUnion₂.mpr ⟨spanI x, hi, u, ?_, hu.symm⟩
  change shape (emb (u : 𝓞 K) * emb (gen (spanI x))) ≠ 0
  rwa [← emb_mul, mul_comm, ← hu]

/-- An affine change with nonzero slope preserves finite support. -/
theorem smWeight_finite_affine {ψ : Arch K → ℂ} {L : ℝ} (hψ : GoodMode ψ L)
    {N : ℕ} (hN : 1 ≤ N) {a : 𝓞 K} (ha : a ≠ 0) (t : 𝓞 K) :
    (Function.support (fun y : 𝓞 K => smWeight ψ N (a * y + t))).Finite := by
  have hinj : Function.Injective (fun y => a*y+t) := fun _ _ h =>
    mul_left_cancel₀ ha (add_right_cancel h)
  exact (smWeight_finite hψ hN).preimage hinj.injOn

theorem smWeight_finite_diff {ψ : Arch K → ℂ} {L : ℝ} (hψ : GoodMode ψ L)
    {N : ℕ} (hN : 1 ≤ N) {a : 𝓞 K} (ha : a ≠ 0) (t : 𝓞 K) :
    (Function.support (fun y : 𝓞 K => smWeight ψ N (a * y + t) - smWeight ψ N (a * y))).Finite := by
  have h₀ := smWeight_finite_affine hψ hN ha 0
  simp only [add_zero] at h₀
  exact Function.HasFiniteSupport.sub (smWeight_finite_affine hψ hN ha t) h₀

omit [IsTotallyComplex K] in
private def generatorEquiv {I : Ideal (𝓞 K)} (hI : I ≠ 0) :
    (𝓞 K)ˣ ≃ {z : 𝓞 K // spanI z = I} :=
  Equiv.ofBijective (fun u => ⟨gen I * (u : 𝓞 K), spanI_eq_iff_exists_unit.mpr ⟨u, rfl⟩⟩) (by
    constructor
    · intro u v h
      exact Units.ext (mul_left_cancel₀ (gen_ne_zero hI) (congrArg Subtype.val h))
    · intro z
      obtain ⟨u, hu⟩ := spanI_eq_iff_exists_unit.mp z.property
      exact ⟨u, Subtype.ext hu.symm⟩)

/-- The argument of the shape may be multiplied by any fixed nonzero integer
of the field. All the other factors must depend only on the generated ideal. -/
private theorem sum_shape_orbits {N : ℕ} (hN : 1 ≤ N) {a : 𝓞 K} (ha : a ≠ 0)
    (ξ : Ideal (𝓞 K) →*₀ ℂ) (b : ℂ) (F : 𝓞 K → ℂ)
    (hf : (Function.support F).Finite) (hzero : F 0 = 0)
    (he : ∀ x, x ≠ 0 → F x =
      b * ((tri N (nrm x) : ℂ) * ξ (spanI x)) * (shape (emb (a*x)) : ℂ)) :
    (∑ᶠ x, F x) = b * smCount ξ N := by
  have hsum : Summable F := summable_of_hasFiniteSupport hf
  have hpart := hsum.hasSum.tsum_fiberwise spanI
  change HasSum (fun I : Ideal (𝓞 K) => ∑' x : {z : 𝓞 K // spanI z = I}, F x.val)
    (∑' x, F x) at hpart
  calc
    _ = ∑' x, F x := (tsum_eq_finsum hf).symm
    _ = ∑' I : Ideal (𝓞 K), ∑' x : {z : 𝓞 K // spanI z = I}, F x.val := hpart.tsum_eq.symm
    _ = ∑ I ∈ idealBall K N, ∑' x : {z : 𝓞 K // spanI z = I}, F x.val := by
      refine tsum_eq_sum fun I hI => ?_
      refine (tsum_congr (g := fun _ => (0 : ℂ)) fun x => ?_).trans tsum_zero
      by_cases hx : x.val = 0
      · rw [hx, hzero]
      have hlarge : N < nrm x.val := by
        by_contra! hn
        have hm := mem_idealBall.mpr
          ⟨mt spanI_eq_zero.mp hx, (absNorm_spanI x.val).le.trans hn⟩
        exact hI (x.property ▸ hm)
      rw [he _ hx, tri_of_lt hN hlarge, Complex.ofReal_zero, zero_mul, mul_zero, zero_mul]
    _ = _ := by
      rw [smCount, Finset.mul_sum]
      refine Finset.sum_congr rfl fun I hI => ?_
      have hI0 := (mem_idealBall.mp hI).1
      have hg := gen_ne_zero hI0
      rw [← (generatorEquiv hI0).tsum_eq]
      have hunit (u : (𝓞 K)ˣ) :
          F (gen I * (u : 𝓞 K)) =
            b * ((tri N (Ideal.absNorm I) : ℂ) * ξ I) *
              (shape (emb (u : 𝓞 K) * emb (a * gen I)) : ℂ) := by
        have hu : spanI (gen I * (u : 𝓞 K)) = I := spanI_eq_iff_exists_unit.mpr ⟨u, rfl⟩
        rw [he _ (mul_ne_zero hg u.ne_zero), ← absNorm_spanI, hu,
          show a * (gen I * (u : 𝓞 K)) = (u : 𝓞 K) * (a * gen I) by ring,
          emb_mul (u : 𝓞 K)]
      change (∑' u : (𝓞 K)ˣ, F (gen I * (u : 𝓞 K))) = _
      simp_rw [hunit]
      rw [tsum_mul_left, ← Complex.ofReal_tsum, (shape_hasSum (mul_ne_zero ha hg)).tsum_eq,
        Complex.ofReal_one, mul_one]

theorem sm_orbit {ψ : Arch K → ℂ} {L : ℝ} (hψ : GoodMode ψ L) {N : ℕ} (hN : 1 ≤ N)
    {d : 𝓞 K} (_hd : d ≠ 0) (χ : QChar d) (ξ : Ideal (𝓞 K) →*₀ ℂ)
    (hξ : ∀ x : 𝓞 K, x ≠ 0 → ξ (spanI x) = qCharEval χ x * ψ (emb x)) :
    (∑ᶠ x : 𝓞 K, qCharEval χ x * smWeight ψ N x) = smCount ξ N := by
  have hf := (smWeight_finite hψ hN).subset
    (Function.support_mul_subset_right (qCharEval χ) (smWeight ψ N))
  refine (sum_shape_orbits hN (one_ne_zero : (1 : 𝓞 K) ≠ 0) ξ 1
    (fun x => qCharEval χ x * smWeight ψ N x) hf ?_ ?_).trans (one_mul _)
  · rw [sm_zero, mul_zero]
  · intro x hx
    rw [smWeight, hξ x hx, one_mul, one_mul]
    ring

theorem sm_orbit_mul {ψ : Arch K → ℂ} {L : ℝ} (hψ : GoodMode ψ L)
    {N : ℕ} (hN : 1 ≤ N) {a : 𝓞 K} (ha : a ≠ 0) (ξ : Ideal (𝓞 K) →*₀ ℂ)
    (hξ : ∀ x : 𝓞 K, x ≠ 0 → ξ (spanI x) = ψ (emb x)) :
    (∑ᶠ y : 𝓞 K, smWeight ψ (nrm a * N) (a*y)) = ψ (emb a) * smCount ξ N := by
  have hna : 0 < nrm a := Nat.pos_of_ne_zero (mt nrm_eq_zero.mp ha)
  have hinj : Function.Injective (fun y => a*y) := fun _ _ h => mul_left_cancel₀ ha h
  have hf := (smWeight_finite hψ (Nat.mul_pos hna hN)).preimage hinj.injOn
  refine sum_shape_orbits hN ha ξ (ψ (emb a)) (fun y => smWeight ψ (nrm a * N) (a*y)) hf ?_ ?_
  · rw [mul_zero, sm_zero]
  · intro x hx
    have ht : tri (nrm a * N) (nrm (a*x)) = tri N (nrm x) := by
      rw [nrm_mul, tri, tri, Nat.cast_mul, Nat.cast_mul,
        mul_div_mul_left _ _ (by positivity : (nrm a : ℝ) ≠ 0)]
    rw [smWeight, ht, hξ x hx, emb_mul, hψ.mul (emb_ne_zero ha) (emb_ne_zero hx)]
    ring

theorem sm_orbit_pure {ψ : Arch K → ℂ} {L : ℝ} (hψ : GoodMode ψ L)
    {N : ℕ} (hN : 1 ≤ N) (ξ : Ideal (𝓞 K) →*₀ ℂ)
    (hξ : ∀ x : 𝓞 K, x ≠ 0 → ξ (spanI x) = ψ (emb x)) :
    (∑ᶠ y : 𝓞 K, smWeight ψ N y) = smCount ξ N := by
  have h1 : ψ (emb (1 : 𝓞 K)) = 1 := by
    rw [← hξ _ one_ne_zero, show spanI (1 : 𝓞 K) = 1 by simp [spanI, Ideal.one_eq_top], map_one]
  simpa only [show nrm (1 : 𝓞 K) = 1 by simp [nrm], one_mul, h1] using
    sm_orbit_mul hψ hN one_ne_zero ξ hξ

end CMGoldNine
end
