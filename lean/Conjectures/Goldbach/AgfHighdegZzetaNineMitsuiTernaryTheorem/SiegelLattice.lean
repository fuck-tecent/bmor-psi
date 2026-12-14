import Conjectures.Goldbach.AgfHighdegZzetaNineMitsuiTernaryTheorem.SiegelDiff
import Conjectures.Goldbach.AgfHighdegZzetaNineMitsuiTernaryTheorem.ArchLattice
import Conjectures.Goldbach.AgfHighdegZzetaNineMitsuiTernaryTheorem.QCharBasic

/- A zero mean character annihilates the sum of all translations over
a complete system of residues. Repeating the identity as often as the
degree gives enough decay for local normal convergence. -/

open NumberField Filter Topology Finset
open scoped ContDiff Classical
noncomputable section
namespace CMGoldNine

variable {K : Type} [Field K] [NumberField K]

/-- The mixed embedding lattice has rank equal to the degree. -/
lemma summable_one_add_norm_emb_rpow (K : Type) [Field K] [NumberField K] {r : ℝ}
    (hr : r < -(deg K : ℝ)) :
    Summable (fun x : 𝓞 K => (1 + ‖emb x‖) ^ r) := by
  let j : 𝓞 K → mixedEmbedding.integerLattice K :=
    fun x => ⟨mixedEmbedding K (x : K), x, rfl⟩
  have hj : Function.Injective j := by
    intro x y h
    exact RingOfIntegers.coe_injective (mixedEmbedding_injective K (congrArg Subtype.val h))
  have h0 : r < - (Module.finrank ℤ (mixedEmbedding.integerLattice K) : ℝ) := by
    rw [ZLattice.rank ℝ, mixedEmbedding.finrank, ← deg_eq]
    exact hr
  refine Summable.of_norm_bounded_eventually
    ((ZLattice.summable_norm_rpow (mixedEmbedding.integerLattice K) r h0).comp_injective hj) ?_
  filter_upwards [Filter.eventually_cofinite_ne (0 : 𝓞 K)] with x hx
  have hn : 0 < ‖emb x‖ := by
    obtain ⟨v⟩ := (inferInstance : Nonempty (InfinitePlace K))
    exact (norm_pos_iff.mpr (emb_ne_zero hx v)).trans_le (norm_le_pi_norm _ v)
  change ‖(1 + ‖emb x‖) ^ r‖ ≤ ‖mixedEmbedding K (x : K)‖ ^ r
  rw [norm_mixedEmbedding_eq, Real.norm_of_nonneg (by positivity)]
  exact Real.rpow_le_rpow_of_nonpos hn (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) (deg K)])

variable {d : 𝓞 K}

private lemma summable_char_factor (hd : d ≠ 0) (χ : QChar d)
    {f : 𝓞 K → ℂ} (hf : Summable f) :
    Summable fun x : 𝓞 K => qCharEval χ x * f x := by
  refine Summable.of_norm_bounded hf.norm fun x => ?_
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (norm_qCharEval_le_one hd χ x)

omit [NumberField K] in
private lemma zero_sum_translated (χ : QChar d) [Fintype (QMod d)] (hχ : χ ≠ 1)
    (rep : QMod d → 𝓞 K) (hrep : ∀ i, qModMk d (rep i) = i) (x : 𝓞 K) :
    ∑ i, qCharEval χ (x - rep i) = 0 := by
  refine (Fintype.sum_equiv (Equiv.subLeft (qModMk d x)) _ (fun j => χ j) ?_).trans
    (sum_qChar_apply_eq_zero_of_ne_one hχ)
  intro i
  simp only [qCharEval, map_sub, hrep, Equiv.subLeft_apply]

private lemma sum_translates_zero (hd : d ≠ 0) (χ : QChar d) [Fintype (QMod d)]
    (hχ : χ ≠ 1) (rep : QMod d → 𝓞 K) (hrep : ∀ i, qModMk d (rep i) = i)
    {f : 𝓞 K → ℂ} (hf : Summable f) :
    ∑ i, ∑' x : 𝓞 K, qCharEval χ x * f (x + rep i) = 0 := by
  have he (i : QMod d) :
      ∑' x : 𝓞 K, qCharEval χ x * f (x + rep i) =
      ∑' x : 𝓞 K, qCharEval χ (x - rep i) * f x := by
    simpa using
      (Equiv.addRight (rep i)).tsum_eq (fun x => qCharEval χ (x - rep i) * f x)
  have hs (i : QMod d) : Summable fun x => qCharEval χ (x - rep i) * f x := by
    refine Summable.of_norm_bounded hf.norm fun x => ?_
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_qCharEval_le_one hd χ _)
  simp_rw [he]
  rw [← Summable.tsum_finsetSum fun i _ => hs i]
  simp_rw [← Finset.sum_mul, zero_sum_translated χ hχ rep hrep, zero_mul, tsum_zero]

private lemma sum_shiftDiff (hd : d ≠ 0) (χ : QChar d) [Fintype (QMod d)] (hχ : χ ≠ 1)
    (rep : QMod d → 𝓞 K) (hrep : ∀ i, qModMk d (rep i) = i)
    {g : Arch K → ℂ} (hg : Summable (fun x => g (emb x))) :
    Summable (fun x => shiftDiff (fun i => emb (rep i)) g (emb x)) ∧
    ∑' x, qCharEval χ x * shiftDiff (fun i => emb (rep i)) g (emb x) =
      (Fintype.card (QMod d) : ℂ) * ∑' x, qCharEval χ x * g (emb x) := by
  have hs (i : QMod d) : Summable fun x => g (emb (x + rep i)) :=
    hg.comp_injective (Equiv.addRight (rep i)).injective
  simp only [shiftDiff, ← emb_add]
  refine ⟨summable_sum fun i _ => hg.sub (hs i), ?_⟩
  have hc := summable_char_factor hd χ hg
  have hc' (i : QMod d) := summable_char_factor hd χ (hs i)
  simp_rw [Finset.mul_sum, mul_sub]
  rw [Summable.tsum_finsetSum fun i _ => hc.sub (hc' i)]
  simp_rw [fun i => hc.tsum_sub (hc' i)]
  rw [Finset.sum_sub_distrib, sum_translates_zero hd χ hχ rep hrep hg, sub_zero,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private lemma sum_manyDiff (hd : d ≠ 0) (χ : QChar d) [Fintype (QMod d)] (hχ : χ ≠ 1)
    (rep : QMod d → 𝓞 K) (hrep : ∀ i, qModMk d (rep i) = i)
    {g : Arch K → ℂ} (hg : Summable (fun x => g (emb x))) (n : ℕ) :
    ∑' x, qCharEval χ x * manyDiff (fun i => emb (rep i)) n g (emb x) =
      (Fintype.card (QMod d) : ℂ) ^ n * ∑' x, qCharEval χ x * g (emb x) := by
  induction n generalizing g with
  | zero => simp [manyDiff]
  | succ n ih =>
    obtain ⟨hs,he⟩ := sum_shiftDiff hd χ hχ rep hrep hg
    rw [manyDiff, ih hs, he, pow_succ, mul_assoc]

/-- A smooth holomorphic family on the archimedean vector space gives
a holomorphic continuation of the lattice sum against a nontrivial character.
Only a bound on the derivative of order equal to the degree is required
outside the half-plane of absolute convergence. -/
theorem analytic_lattice_sum (hd : d ≠ 0) {χ : QChar d} (hχ : χ ≠ 1)
    (g : ℂ → Arch K → ℂ) (hhol : ∀ x, Differentiable ℂ fun s => g s x)
    (hsm : ∀ s, ContDiff ℝ ∞ (g s))
    (hbound : ∀ S : Set ℂ, IsCompact S → (∀ s ∈ S, 0 < s.re) →
      ∃ C σ : ℝ, 0 < C ∧ 0 < σ ∧ ∀ s ∈ S, ∀ x : Arch K,
        ‖iteratedFDeriv ℝ (deg K) (g s) x‖ ≤ C * (1 + ‖x‖)^(-(deg K : ℝ) - σ))
    (hsum : ∀ s : ℂ, 1 < s.re → Summable (fun z : 𝓞 K => g s (emb z))) :
    ∃ Lext : ℂ → ℂ, DifferentiableOn ℂ Lext {s : ℂ | 0 < s.re} ∧
      ∀ s : ℂ, 1 < s.re → Lext s = ∑' z : 𝓞 K, qCharEval χ z * g s (emb z) := by
  let : Fintype (QMod d) := fintypeQMod hd
  choose rep hrep using (qModMk_surjective d)
  let u : QMod d → Arch K := fun i => emb (rep i)
  let N := (Fintype.card (QMod d) : ℂ) ^ deg K
  have hN : N ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
  let term : 𝓞 K → ℂ → ℂ := fun z s => qCharEval χ z * manyDiff u (deg K) (g s) (emb z)
  have hterm (z : 𝓞 K) : Differentiable ℂ (term z) :=
    (differentiable_const _).mul (differentiable_manyDiff u (deg K) hhol (emb z))
  have hdiff : DifferentiableOn ℂ (fun s => ∑' z, term z s) {s : ℂ | 0 < s.re} := by
    intro s₀ hs₀
    change 0 < s₀.re at hs₀
    let S := Metric.closedBall s₀ (s₀.re / 2)
    have hS : ∀ s ∈ S, 0 < s.re := by
      intro s hs
      have h := Complex.re_le_norm (s₀ - s)
      rw [Complex.sub_re, norm_sub_rev, ← dist_eq_norm_sub] at h
      linarith only [h, Metric.mem_closedBall.mp hs, hs₀]
    obtain ⟨C,σ,hC,hσ,hb⟩ := hbound S (isCompact_closedBall _ _) hS
    have hr : -(deg K : ℝ) - σ < -(deg K : ℝ) := by linarith only [hσ]
    obtain ⟨B,_,hB⟩ := manyDiff_bound u (deg K)
      (hr.le.trans (neg_nonpos.mpr (Nat.cast_nonneg _))) hC.le
    let U := Metric.ball s₀ (s₀.re / 2)
    have hu : IsOpen U := Metric.isOpen_ball
    have hsumB := (summable_one_add_norm_emb_rpow K hr).mul_left B
    have hle : ∀ z : 𝓞 K, ∀ s ∈ U, ‖term z s‖ ≤ B * (1 + ‖emb z‖) ^ (-(deg K : ℝ) - σ) := by
      intro z s hs
      dsimp only [term]
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (norm_qCharEval_le_one hd χ z)).trans
        (hB _ (hsm s) (hb s (Metric.ball_subset_closedBall hs)) (emb z))
    have H := Complex.differentiableOn_tsum_of_summable_norm hsumB
      (fun z => (hterm z).differentiableOn) hu hle
    exact (H.differentiableAt (Metric.ball_mem_nhds _ (half_pos hs₀))).differentiableWithinAt
  refine ⟨fun s => N⁻¹ * ∑' z, term z s, (differentiableOn_const _).mul hdiff, ?_⟩
  intro s hs
  have he : ∑' z, term z s = N * ∑' z : 𝓞 K, qCharEval χ z * g s (emb z) :=
    sum_manyDiff hd χ hχ rep hrep (hsum s hs) (deg K)
  exact (congrArg (N⁻¹ * ·) he).trans (inv_mul_cancel_left₀ hN _)

end CMGoldNine
end
