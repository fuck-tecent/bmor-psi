import Conjectures.Goldbach.Shimura1975BoundaryNonvanishing.Euler
import Conjectures.Goldbach.Shimura1975BoundaryNonvanishing.Order

open Filter Topology Complex
open scoped ComplexOrder
namespace ShimBoundary

lemma regular (L : ℂ → ℂ) (hL : Differentiable ℂ L) :
    ∃ H : ℂ → ℂ, Differentiable ℂ H ∧ H 1 = L 1 ∧
      ∀ z, z ≠ 1 → H z = (z-1)*(riemannZeta z * L z) := by
  classical
  let H := Function.update (fun z => (z-1)*riemannZeta z*L z) 1 (L 1)
  have he (z : ℂ) (hz : z ≠ 1) : H z = (z-1)*(riemannZeta z * L z) := by
    simp [H, hz, mul_assoc]
  refine ⟨H, ?_, by simp [H], he⟩
  rw [← differentiableOn_univ, ← differentiableOn_compl_singleton_and_continuousAt_iff
    (c := (1:ℂ)) Filter.univ_mem]
  constructor
  · intro z hz
    have h : z ≠ 1 := hz.2
    have heq : H =ᶠ[𝓝 z] fun w => (w-1)*(riemannZeta w * L w) := by
      filter_upwards [isOpen_ne.mem_nhds h] with w hw using he w hw
    exact (((differentiableAt_id.sub_const 1).mul
      ((differentiableAt_riemannZeta h).mul (hL z))).congr_of_eventuallyEq heq).differentiableWithinAt
  · apply continuousAt_update_same.mpr
    simpa using riemannZeta_residue_one.mul ((hL 1).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := {(1:ℂ)}ᶜ)))

lemma atOne {L H : ℂ → ℂ} (hp : ∀ s : ℂ, 1 < s.re → HasProd (fac s) (L s))
    (hH : Differentiable ℂ H) (he : ∀ z, z ≠ 1 → H z = (z-1)*(riemannZeta z * L z)) :
    H 1 ≠ 0 := by
  intro h0
  have hd : Differentiable ℂ (dslope H 1) := differentiableOn_univ.mp
    ((differentiableOn_dslope Filter.univ_mem).mpr hH.differentiableOn)
  have hF (z : ℂ) (hz : z ≠ 1) : dslope H 1 z = riemannZeta z * L z := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hz)
    rw [← smul_eq_mul, sub_smul_dslope, h0, sub_zero, he _ hz]
  obtain ⟨X,hX,hg,hp'⟩ := goodEuler hp hF
  have hneg : dslope H 1 (-2) = 0 := by
    rw [hF _ (by norm_num)]
    have h : riemannZeta (-2) = 0 := by simpa using riemannZeta_neg_two_mul_nat_add_one 0
    rw [h, zero_mul]
  have hx : (-2:ℂ) ≤ ↑(X+1) := by
    rw [show (-2:ℂ) = ↑(-2:ℝ) by norm_num, real_le_real]; linarith
  have hle := hd.apply_le_of_iteratedDeriv_alternating
    (fun n _ => (hg.alt hd n).nonneg _ (lt_add_one X)) hx
  have hbad := (hp' _ (lt_add_one X)).trans hle
  rw [hneg] at hbad
  exact (not_le_of_gt (zero_lt_one : (0:ℂ) < 1)) hbad

lemma excludeZero {H F : ℂ → ℂ} (hH : Differentiable ℂ H) (h1 : H 1 ≠ 0)
    (he : ∀ z, z ≠ 1 → H z = (z-1)*F z)
    (hsign : ∀ σ t : ℝ, 1 < σ →
      0 ≤ 3 * -(logDeriv F σ).re + 4 * -(logDeriv F ((σ:ℂ) + t * I)).re +
        -(logDeriv F ((σ:ℂ) + 2 * t * I)).re)
    (s : ℂ) (hs : 1 ≤ s.re) : H s ≠ 0 := by
  intro hz
  have hne : s ≠ 1 := by rintro rfl; contradiction
  let w := (s.re:ℂ) + 2 * s.im * I
  have hw : w ≠ 1 := by
    intro e
    apply hne
    have hr := congrArg Complex.re e
    have hi := congrArg Complex.im e
    simp [w] at hr hi
    apply Complex.ext <;> simp <;> linarith
  obtain ⟨a,ha,_,_,ta⟩ := scaled hH h1 he s.re
  obtain ⟨b,_,_,hb,tb⟩ := scaled hH h1 he s
  obtain ⟨c,_,hc,_,tc⟩ := scaled hH h1 he w
  have hle : 0 ≤ 3*a + 4*b + c := by
    apply ge_of_tendsto (((ta.const_mul 3).add (tb.const_mul 4)).add tc)
    filter_upwards [self_mem_nhdsWithin] with d hd
    have hd' : 0 < d := hd
    have Hs := mul_nonneg hd'.le (hsign (s.re+d) s.im (by linarith))
    rw [ofReal_add, show (s.re:ℂ) + d + s.im * I = s+d by
      rw [add_right_comm, re_add_im], show (s.re:ℂ) + d + 2 * s.im * I = w+d by
      unfold w; ring] at Hs
    linarith
  linarith [hb hz, hc hw]

end ShimBoundary

theorem Conjectures.Goldbach.Shimura1975BoundaryNonvanishing : (by
  classical
  exact
    let tau (n : ℕ) : ℤ :=
      (Finset.prod (Finset.Icc 1 n) (fun m => (1 - (Polynomial.X : Polynomial ℤ) ^ m) ^ 24)).coeff (n - 1)
    let fac := fun (s : ℂ) (p : ℕ) =>
      if Nat.Prime p then
        let u := (p : ℂ) ^ (-s)
        ((1 - u) * (1 - ((tau p : ℂ)^2 / (p : ℂ)^11 - 2) * u + u^2))⁻¹
      else (1 : ℂ)
    ∀ L : ℂ → ℂ, Differentiable ℂ L → (∀ s : ℂ, 1 < s.re → HasProd (fac s) (L s)) →
    let F := fun s : ℂ => riemannZeta s * L s
    let A := fun s : ℂ => -(deriv F s / F s).re
    (∀ σ t : ℝ, 1 < σ →
        0 ≤ 3 * A σ + 4 * A ((σ : ℂ) + t * Complex.I) + A ((σ : ℂ) + 2 * t * Complex.I)) →
    (∀ s : ℂ, 1 ≤ s.re → L s ≠ 0)) := by
  intro tau fac L hL hp F A hsign s hs
  obtain ⟨H,hH,hv,he⟩ := ShimBoundary.regular L hL
  have h1 := ShimBoundary.atOne hp hH he
  have hn := ShimBoundary.excludeZero (F := F) hH h1 he hsign s hs
  intro hz
  apply hn
  by_cases h : s = 1
  · rwa [h, hv, ← h]
  rw [he _ h, hz, mul_zero, mul_zero]
