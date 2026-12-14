import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.ArithmeticFamily

open Finset ArithmeticFunction
namespace SignedRamanujan

theorem infiniteAbsoluteCutoffSplit (n Q : ℕ) (hn : n ≠ 0) :
    (∑' q : {q : ℕ // Squarefree q ∧ Q < q}, ‖coeff n q.val‖) =
      ∑ d ∈ outerDivisors n, (∑' e : AdmissibleRest n Q d,
        ‖(ArithmeticFunction.moebius e.val : ℝ) / (e.val.totient : ℝ)^2‖) /
          (d.totient : ℝ) := by
  classical
  let G := fun z : (Σ d : outerDivisors n, AdmissibleRest n Q d.val) =>
    ‖(ArithmeticFunction.moebius z.2.val : ℝ) /
      ((z.1.val.totient : ℝ) * (z.2.val.totient : ℝ)^2)‖
  have hnorm : ∀ d : outerDivisors n, Summable (fun e : AdmissibleRest n Q d.val =>
      G ⟨d,e⟩) := by
    intro d
    have hh := summable_absolute_moebius_totient.subtype
      (fun e : ℕ => Squarefree e ∧ e.Coprime n ∧ Q < d.val*e)
    convert hh.div_const (d.val.totient : ℝ) using 1
    funext e
    simp only [G, Function.comp_apply, norm_div, norm_mul, norm_pow, Real.norm_eq_abs,
      abs_of_nonneg (Nat.cast_nonneg _ : 0 ≤ (d.val.totient : ℝ)),
      abs_of_nonneg (Nat.cast_nonneg _ : 0 ≤ (e.val.totient : ℝ))]
    ring
  have hG : Summable G :=
    (summable_sigma_of_nonneg (fun z => norm_nonneg _)).2 ⟨hnorm, (hasSum_fintype _).summable⟩
  calc
    _ = ∑' z, G z := by
      rw [← (splitIndex n Q hn).symm.tsum_eq (fun q => ‖coeff n q.val‖)]
      apply tsum_congr
      intro z
      have hd := (mem_filter.mp z.1.property)
      unfold G
      congr 1
      exact coeff_multiply
        (Nat.squarefree_mul_iff.mpr ⟨z.2.property.2.1.symm.coprime_dvd_left
          (Nat.mem_divisors.mp hd.1).1, hd.2, z.2.property.1⟩)
        (Nat.mem_divisors.mp hd.1).1 z.2.property.2.1
    _ = ∑' d : outerDivisors n, ∑' e, G ⟨d,e⟩ := hG.tsum_sigma' hnorm
    _ = _ := by
      let F := fun d : ℕ => (∑' e : AdmissibleRest n Q d,
        ‖(ArithmeticFunction.moebius e.val : ℝ)/(e.val.totient : ℝ)^2‖)/(d.totient:ℝ)
      have he (d : outerDivisors n) : (∑' e, G ⟨d,e⟩) = F d.val := by
        unfold F
        rw [← tsum_div_const]
        apply tsum_congr
        intro e
        simp only [G, norm_div, norm_mul, norm_pow, Real.norm_eq_abs,
          abs_of_nonneg (Nat.cast_nonneg _ : 0 ≤ (d.val.totient : ℝ)),
          abs_of_nonneg (Nat.cast_nonneg _ : 0 ≤ (e.val.totient : ℝ))]
        ring
      simp_rw [he]
      exact Finset.tsum_subtype (outerDivisors n) F

theorem absolute_rest_tail_bound (n Q d R : ℕ) (hR : 0<R)
    (hsmall : ∀ e≤R, d*e≤Q) :
    (∑' e : AdmissibleRest n Q d,
      ‖(ArithmeticFunction.moebius e.val : ℝ)/(e.val.totient : ℝ)^2‖) ≤
      16*(R:ℝ)^(-(1/2:ℝ)) := by
  let f : ℕ → ℝ := fun e => ‖(ArithmeticFunction.moebius e : ℝ)/(e.totient : ℝ)^2‖
  let g : AdmissibleRest n Q d → ℕ := fun e => e.val-(R+1)
  have hG (e : AdmissibleRest n Q d) : R<e.val := by
    by_contra! h
    exact (not_lt_of_ge (hsmall _ h)) e.property.2.2
  have he (e : AdmissibleRest n Q d) : g e+R+1=e.val := by
    have h := hG e
    dsimp [g]
    omega
  have hginj : Function.Injective g := by
    intro x y h
    apply Subtype.ext
    rw [← he x,← he y,h]
  have hshift : Summable (fun j : ℕ => f (j+R+1)) :=
    summable_absolute_moebius_totient.comp_injective (by intro i j h; change i+R+1=j+R+1 at h; omega)
  calc
    _ = ∑' e : AdmissibleRest n Q d, f (g e+R+1) := by simp_rw [he]; rfl
    _ ≤ ∑' j : ℕ, f (j+R+1) := (hshift.comp_injective hginj).tsum_le_tsum_of_inj g hginj (fun _ _ => norm_nonneg _) (fun _ => le_rfl) hshift
    _ ≤ _ := moebius_totient_tail_bound R hR

end SignedRamanujan
