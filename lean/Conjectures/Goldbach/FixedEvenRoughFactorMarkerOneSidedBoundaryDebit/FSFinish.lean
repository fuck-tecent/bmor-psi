import Conjectures.Goldbach.FixedEvenRoughFactorMarkerOneSidedBoundaryDebit.FSJoin
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace PrimeSimplex
open Upper
variable {k m : ℕ} {δ C : ℝ} {A : Fin m → Fin (k+1) → ℝ} {c : Fin m → ℝ}

theorem slice_upper (hk : 1 ≤ k) (hd : 0 < δ) (hs : Sym (S δ A c)) (hC : 4 < C) :
    let P := S δ A c
    ∀ᶠ x : ℕ in atTop,
      slice P x (a x) ≤ C * score P x (fun _ => 1) + (8*C+18)/log x := by
  intro P
  have hC' : 0 ≤ C := by linarith
  filter_upwards [eventually_ge_atTop 2,Boundary.log_inf.eventually_ge_atTop 1,
    rectangle (by positivity : 0 < δ/4) hC, rows_good (A:=A) (c:=c) hk hd]
    with x hx hl ⟨R,hR⟩ hrows
  have hx' : 1 ≤ x := by omega
  have hz := Z_pos hx
  have h := weighted_raw hx' hl hC' hR hrows (w:=β P x) (fun _ h => β_bounds h)
  rw [show score P x (fun _ => 1) = slice P x (fun _ => 1) from exact_slice hs _ _]
  unfold slice
  apply (div_le_div_of_nonneg_right h (by positivity : 0 ≤ ((k+1:ℕ):ℝ)*Z x)).trans
  rw [add_div,mul_div_assoc]
  simp only [sum_const,nsmul_eq_mul,mul_one,prim]
  exact add_le_add le_rfl (waste_le hx' hl hC' k)

theorem last_conclusion : PrimeBound := by
  intro k m δ A c hk hd hs P μ hμ ε he
  let C := 4 + ε / (2 * μ)
  have hC : 4 < C := lt_add_of_pos_right _ (by positivity)
  have h₁ : Tendsto (fun x : ℕ => (8*C+18)/log x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Boundary.log_inf
  have ht := ((ordered_limit (A:=A) (c:=c) hd).const_mul C).add h₁
  have h₂ : C * μ + 0 < 4*μ + ε := by
    unfold C
    rw [add_mul,div_mul_eq_mul_div]
    field_simp
    linarith
  filter_upwards [slice_upper hk hd hs hC, ht.eventually (gt_mem_nhds h₂)] with x hu ht
  exact hu.trans ht.le

theorem complete : Statement := prime_iff.mpr last_conclusion

end PrimeSimplex
end
