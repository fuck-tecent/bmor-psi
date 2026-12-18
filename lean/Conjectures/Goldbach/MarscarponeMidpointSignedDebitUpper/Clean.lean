import Conjectures.Goldbach.MarscarponeMidpointSignedDebitUpper.PrimeCells

namespace SignedDebit
open Finset Filter
open scoped Topology Classical
noncomputable section

def clean (X : ℝ) (D : ℕ) (cl : ℝ → Prop) (x y : ℝ) :=
  (cell X cl x y).filter (fun p => p.Coprime D)

theorem clean_split {X x y z : ℝ} (h : 1 < X) (hxy : x < y) (hyz : y < z)
    (D : ℕ) (cl : ℝ → Prop) :
    clean X D cl x z = clean X D cl x y ∪ clean X D cl y z ∧
    Disjoint (clean X D cl x y) (clean X D cl y z) := by
  obtain ⟨e,hd⟩ := cell_split h hxy hyz cl
  unfold clean
  rw [e,filter_union]
  exact ⟨rfl,hd.mono (filter_subset _ _) (filter_subset _ _)⟩

theorem lost_bound {X M x y : ℝ} {D : ℕ} (hX : 1 < X) (hx : 0 < x)
    (hD : 0 < D) (hM : (D:ℝ) ≤ X^M) (cl : ℝ → Prop)
    (w : ℕ → ℝ) (hw : ∀ p ∈ cell X cl x y, |w p| ≤ 1/(p:ℝ)) :
    |(∑ p ∈ cell X cl x y, w p) - ∑ p ∈ clean X D cl x y, w p| ≤ (M/x)/(X^x) := by
  let T := cell X cl x y \ clean X D cl x y
  have hs (p : ℕ) (hp : p ∈ T) := (mem_sdiff.mp hp).1
  have hd : T ⊆ D.primeFactors := by
    intro p hp
    have hp' := (cell_iff.mp (hs p hp)).1
    exact Nat.mem_primeFactors.mpr ⟨hp',by
      by_contra h
      exact (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨hs p hp,hp'.coprime_iff_not_dvd.mpr h⟩),
      hD.ne'⟩
  have h₀ : 0 < X := by linarith
  have hcard : (T.card:ℝ) ≤ M/x := by
    have hpow : X^(x*T.card) ≤ X^M := by
      rw [Real.rpow_mul h₀.le,Real.rpow_natCast,← Finset.prod_const]
      refine (Finset.prod_le_prod₀ (g := fun p : ℕ => (p:ℝ))
        (fun _ _ => by positivity) (fun p hp => (cell_bounds hX (hs p hp)).1)).trans ?_
      have hdvd := (prod_dvd_prod_of_subset T D.primeFactors id hd).trans (Nat.prod_primeFactors_dvd D)
      apply le_trans _ hM
      rw [← Nat.cast_prod]
      exact_mod_cast Nat.le_of_dvd hD hdvd
    rw [le_div_iff₀ hx,mul_comm]
    exact (Real.rpow_le_rpow_left_iff hX).mp hpow
  have he := sum_sdiff (f := w) (show clean X D cl x y ⊆ cell X cl x y from filter_subset _ _)
  rw [← he,add_sub_cancel_right]
  calc
    _ ≤ ∑ p ∈ T, |w p| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ T, 1/(X^x) := sum_le_sum fun p hp =>
      (hw p (hs p hp)).trans (one_div_le_one_div_of_le (by positivity) (cell_bounds hX (hs p hp)).1)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]
      exact div_le_div_of_nonneg_right hcard (by positivity)

variable {ι : Type} {F : Filter ι} {X : ι → ℝ} {D : ι → ℕ} {M x y : ℝ}

theorem clean_limit (hX : Tendsto X F atTop)
    (hD : ∀ᶠ i in F, 0 < D i ∧ (D i:ℝ) ≤ X i ^ M)
    (hx : 0 < x) (cl : ℝ → Prop) (w : ι → ℕ → ℝ)
    (hw : ∀ᶠ i in F, ∀ p ∈ cell (X i) cl x y, |w i p| ≤ 1/(p:ℝ))
    {A : ℝ} (h : Tendsto (fun i => ∑ p ∈ cell (X i) cl x y, w i p) F (𝓝 A)) :
    Tendsto (fun i => ∑ p ∈ clean (X i) (D i) cl x y, w i p) F (𝓝 A) := by
  have ht : Tendsto (fun i => (∑ p ∈ cell (X i) cl x y, w i p) -
      ∑ p ∈ clean (X i) (D i) cl x y, w i p) F (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (((tendsto_rpow_atTop hx).comp hX).const_div_atTop (M/x))
    filter_upwards [hX.eventually_gt_atTop 1,hD,hw] with i hi hd hwi
    rw [Real.norm_eq_abs]
    exact lost_bound hi hx hd.1 hd.2 cl (w i) hwi
  simpa only [sub_zero,sub_sub_cancel] using h.sub ht

def position (X : ℝ) (p : ℕ) := Real.log p / Real.log X

theorem cell_loc {X x y : ℝ} {p : ℕ} {cl : ℝ → Prop} (h : 1 < X)
    (hp : p ∈ cell X cl x y) : position X p ∈ Set.Icc x y := by
  obtain ⟨hl,hu⟩ := cell_bounds h hp
  have h₀ : 0 < X := by linarith
  have h₁ := Real.log_le_log (by positivity) hl
  have h₂ := Real.log_le_log ((Real.rpow_pos_of_pos h₀ _).trans_le hl) hu
  rw [Real.log_rpow h₀] at h₁ h₂
  exact ⟨(le_div_iff₀ (Real.log_pos h)).mpr h₁,(div_le_iff₀ (Real.log_pos h)).mpr h₂⟩

def primeBands {a b : ℝ} (ha : 0 < a) (cl : ℝ → Prop) (hX : Tendsto X F atTop)
    (hD : ∀ᶠ i in F, 0 < D i ∧ (D i:ℝ) ≤ X i ^ M) : Bands ι F a b where
  cells i := clean (X i) (D i) cl
  pos i := position (X i)
  wt _ p := 1/(p:ℝ)
  nonneg _ _ := by positivity
  loc _ _ _ _ _ := by
    filter_upwards [hX.eventually_gt_atTop 1] with i hi
    exact fun p hp => cell_loc hi (mem_filter.mp hp).1
  split _ _ _ _ hxy hyz _ := by
    filter_upwards [hX.eventually_gt_atTop 1] with i hi
    exact clean_split hi hxy hyz _ _
  law x y h₁ h₂ _ := by
    apply clean_limit hX hD (ha.trans_le h₁) cl (fun _ p => 1/(p:ℝ))
    · exact Eventually.of_forall fun _ _ _ => le_of_eq (abs_of_nonneg (by positivity))
    · exact (cell_limit (ha.trans_le h₁) h₂ cl).comp hX

end
end SignedDebit
