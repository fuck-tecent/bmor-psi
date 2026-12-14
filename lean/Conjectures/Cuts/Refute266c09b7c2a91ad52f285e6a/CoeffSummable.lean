import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.AbsoluteRamanujan

open Finset ArithmeticFunction
namespace SignedRamanujan

theorem summable_absolute_coeff_subtype (n Q : ℕ) (hn : n≠0) :
    Summable (fun q : {q : ℕ // Squarefree q ∧ Q<q} => ‖coeff n q.val‖) := by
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
  let e := (splitIndex n Q hn).symm
  apply (e.summable_iff).1
  refine hG.congr ?_
  intro z
  have hd := mem_filter.mp z.1.property
  have he := coeff_multiply
    (n:=n) (d:=z.1.val) (e:=z.2.val)
    (Nat.squarefree_mul_iff.mpr ⟨z.2.property.2.1.symm.coprime_dvd_left
      (Nat.mem_divisors.mp hd.1).1,hd.2,z.2.property.1⟩)
    (Nat.mem_divisors.mp hd.1).1 z.2.property.2.1
  change G z = ‖coeff n (z.1.val*z.2.val)‖
  rw [he]

set_option maxHeartbeats 800000 in
theorem summable_absolute_coeff (n : ℕ) (hn : n≠0) :
    Summable (fun q : ℕ => ‖coeff n q‖) := by
  let S : Set ℕ := {q | Squarefree q ∧ 0<q}
  let f : ℕ → ℝ := fun q => ‖coeff n q‖
  have hs : Summable (f ∘ (Subtype.val : S → ℕ)) := summable_absolute_coeff_subtype n 0 hn
  have h := (summable_subtype_iff_indicator (s:=S) (f:=f)).mp hs
  refine h.congr (fun q => ?_)
  by_cases hs : Squarefree q
  · simp [Set.indicator,S,f,hs,Nat.pos_of_ne_zero hs.ne_zero]
  · simp [Set.indicator,S,f,hs,coeff]

theorem cutoff_indic_tsum_eq_shift {F : ℝ → ℝ} (hF : F 0=0)
    (n Q : ℕ) (hs : Summable (fun q => F (coeff n q))) :
    (∑' q : {q : ℕ // Squarefree q ∧ Q<q}, F (coeff n q.val)) =
      ∑' j : ℕ, F (coeff n (j+Q+1)) := by
  classical
  let g : ℕ → ℝ := fun q => if Q<q then F (coeff n q) else 0
  have huneq : Set.indicator {q : ℕ | Squarefree q ∧ Q<q} (fun q => F (coeff n q)) = g := by
    funext q
    by_cases hq : Squarefree q <;> by_cases hQ : Q<q <;> simp [Set.indicator,g,hq,hQ,coeff,hF]
  have hg : Summable g := by
    rw [← huneq]
    exact summable_subtype_iff_indicator.mp (hs.subtype (fun q : ℕ => Squarefree q ∧ Q<q))
  let T : Set ℕ := {q | Squarefree q ∧ Q<q}
  let f : ℕ → ℝ := fun q => F (coeff n q)
  change (∑' q : T, f q.val) = _
  rw [tsum_subtype T f]
  change (∑' q : ℕ, ({q : ℕ | Squarefree q ∧ Q<q}).indicator f q) = _
  unfold f
  rw [huneq]
  have h := hg.sum_add_tsum_nat_add (Q+1)
  have hz : ∑ q∈range (Q+1), g q = 0 := by
    apply sum_eq_zero
    intro q hq
    have hq' := mem_range.mp hq
    simp [g,show ¬ (Q<q) from by omega]
  rw [hz,zero_add] at h
  rw [← h]
  apply tsum_congr
  intro j
  simp [g,show Q<j+(Q+1) from by omega,← Nat.add_assoc]

end SignedRamanujan
