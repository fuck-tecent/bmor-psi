import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.Projection

/-! Rectangular products of arbitrarily many prime ideals.
Each coordinate carries its own interval and prescribed ideal class.
Repeated prime ideals are allowed, as required by the exact product identity. -/
open NumberField CMGold Finset MaynardFiniteRay MaynardClassOrbit Filter
open scoped Classical nonZeroDivisors
noncomputable section
namespace Disc35

def band (C : Cl) (l u : ℕ) :=
  thetaSet u (fun I => idealClass I = C) \ thetaSet l (fun I => idealClass I = C)

theorem band_twist (A : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∀ l u : ℕ, M ≤ l → l ≤ u → ∀ d : Idl, d ≠ 0 → (d.absNorm:ℝ) ≤ (l:ℝ)^A →
      ∀ χ : MulChar (O ⧸ d) ℂ, χ ≠ 1 → ∀ ξ, Realizes χ ξ → ∀ C : Cl,
        ‖∑ I ∈ band C l u, (Real.log (I.absNorm:ℝ):ℂ)*ξ I‖ ≤ 4 * (u:ℝ)^(1/2+ε) := by
  obtain ⟨M,hM⟩ := eventually_atTop.1 (ray_class_theta A hε)
  refine ⟨M,?_⟩
  intro l u hl hu d hd hdx χ hχ ξ hξ C
  have hs : thetaSet l (fun I => idealClass I = C) ⊆ thetaSet u (fun I => idealClass I = C) :=
    filter_subset_filter _ (filter_subset_filter _ (idealBall_mono hu))
  rw [band,sum_sdiff_eq_sub hs]
  have hdx' : (d.absNorm:ℝ) ≤ (u:ℝ)^A := hdx.trans (by gcongr)
  have he : (l:ℝ)^(1/2+ε) ≤ (u:ℝ)^(1/2+ε) := by gcongr
  apply (norm_sub_le ..).trans
  exact (add_le_add (hM u (hl.trans hu) d hd hdx' χ hχ ξ hξ C)
    (hM l hl d hd hdx χ hχ ξ hξ C)).trans (by linarith)

variable {n : ℕ} {d : Idl}

def box (c : Fin n → Cl) (l u : Fin n → ℕ) :=
  Fintype.piFinset (fun i => band (c i) (l i) (u i))

def logProduct (x : Fin n → Idl) : ℝ := ∏ i, Real.log ((x i).absNorm:ℝ)
def idealProduct (x : Fin n → Idl) : Idl := ∏ i, x i

theorem box_class {c : Fin n → Cl} {l u : Fin n → ℕ} (hc : ∏ i, c i = 1)
    (x : Fin n → Idl) (hx : x ∈ box c l u) :
    idealProduct x ≠ 0 ∧ cl (idealProduct x) = 1 := by
  have hn (i) : x i ≠ 0 ∧ cl (x i) = c i := by
    obtain ⟨h,hp⟩ := mem_filter.mp (mem_sdiff.mp (Fintype.mem_piFinset.mp hx i)).1
    have he := (mem_filter.mp h).2
    rw [idealClass_eq hp.ne_zero] at he
    exact ⟨hp.ne_zero,by rw [cl_eq hp.ne_zero];exact he⟩
  have he (s : Finset (Fin n)) : (∏ i ∈ s, x i) ≠ 0 ∧ cl (∏ i ∈ s, x i) = ∏ i ∈ s, c i := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [prod_empty]
      exact ⟨one_ne_zero,by simpa using cl_span 1⟩
    | @insert i s hi ih =>
      rw [prod_insert hi,prod_insert hi,cl_mul (hn i).1 ih.1,ih.2,(hn i).2]
      exact ⟨mul_ne_zero (hn i).1 ih.1,rfl⟩
  exact ⟨(he univ).1,(he univ).2.trans hc⟩

theorem box_twist (c : Fin n → Cl) (l u : Fin n → ℕ) (ξ : Idl →*₀ ℂ) (σ : ℝ)
    (h : ∀ i, ‖∑ I ∈ band (c i) (l i) (u i), (Real.log (I.absNorm:ℝ):ℂ)*ξ I‖ ≤
      4 * (u i:ℝ)^σ) :
    ‖∑ x ∈ box c l u, (logProduct x:ℂ)*ξ (idealProduct x)‖ ≤
      4^n * (∏ i, (u i:ℝ))^σ := by
  have he (s : Finset (Fin n)) : (∏ i ∈ s, (u i:ℝ)^σ) = (∏ i ∈ s, (u i:ℝ))^σ := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [prod_insert hi,prod_insert hi,ih,Real.mul_rpow (by positivity) (by positivity)]
  have hh := prod_univ_sum (fun i => band (c i) (l i) (u i))
    (fun _ I => (Real.log (I.absNorm:ℝ):ℂ)*ξ I)
  simp only [prod_mul_distrib,← Complex.ofReal_prod,← map_prod] at hh
  unfold box logProduct idealProduct
  rw [← hh,Complex.norm_prod]
  apply (Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => h i)).trans
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,he]

theorem box_projection (A : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∀ (c : Fin n → Cl) (l u : Fin n → ℕ), (∏ i, c i) = 1 →
    (∀ i, M ≤ l i) → (∀ i, l i ≤ u i) → ∀ d : Idl, d ≠ 0 →
    (∀ i, (d.absNorm:ℝ) ≤ (l i:ℝ)^A) → ∀ a : (O ⧸ d)ˣ,
      rayError (box c l u) logProduct idealProduct a ≤
        4^n * (∏ i, (u i:ℝ))^(1/2+ε) := by
  obtain ⟨M,h⟩ := band_twist A hε
  refine ⟨M,?_⟩
  intro c l u hc hl hu d hd hx a
  apply project_ray hd _ _ _ (box_class hc) a (by positivity)
  exact fun χ hχ ξ hξ => box_twist _ _ _ _ _
    (fun i => h _ _ (hl i) (hu i) d hd (hx i) χ hχ ξ hξ (c i))

/-- Uniform summed discrepancy for each multiplicative box. -/
theorem box_bv_4999 (n A : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ (c : Fin n → Cl) (l u : Fin n → ℕ), (∏ i, c i) = 1 →
    (∀ i, (X:ℝ) ≤ (l i:ℝ)^A) → (∀ i, l i ≤ u i) → (∏ i, (u i:ℝ)) ≤ 2*X →
    ∀ a : (d : Idl) → (O ⧸ d)ˣ,
      ∑ d ∈ moduli X (4999/10000), rayError (box c l u) logProduct idealProduct (a d) ≤
        (X:ℝ)^(19999/20000:ℝ) := by
  let ε : ℝ := 1/40000
  let σ : ℝ := 1/2+ε
  obtain ⟨M,h⟩ := box_projection (n:=n) A (ε:=ε) (by unfold ε;norm_num)
  filter_upwards [eventually_gt_atTop (M^A),sum_below_level (t:=4999/10000)
    (σ:=σ) (b:=19999/20000) (C:=4^n*2^σ) (by norm_num)
    (by unfold σ ε;norm_num) (by positivity)] with X hx hs
  intro c l u hc hl hu hw a
  have hm (i) : M ≤ l i := by
    by_contra! hn
    have hh : (X:ℝ) ≤ (M:ℝ)^A := (hl i).trans (by gcongr)
    exact hx.not_ge (by exact_mod_cast hh)
  apply hs
  intro d hd hdx
  refine (h c l u hc hm hu d hd (fun i => (Nat.cast_le.mpr hdx).trans (hl i)) (a d)).trans ?_
  rw [mul_assoc,← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (Nat.cast_nonneg X)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hw (by unfold ε;norm_num))
    (by positivity)

end Disc35
end
