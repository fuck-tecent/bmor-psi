import Mathlib
open Filter
namespace ChenMoving

theorem small_scale_budget {A B η C V:ℝ} (hA:0<A) (hB:0≤B) (hη:0<η) (hC:0<C) (hV:0<V) :
    ∃ C':ℝ,0<C' ∧ ∀ᶠ X:ℝ in atTop, ∀ U K R Z:ℝ,
      X^η≤U → 0≤K → K*U≤V*X → 0≤R → R≤(Real.log X)^B →
      Z≤2*Real.log X/Real.log 2 →
      K*(2*R*(C*U*(Real.log U)^(-(A+B)))+R*Z)≤C'*X*(Real.log X)^(-A) := by
  let c:=η^(-(A+B))
  have hc:0<c := Real.rpow_pos_of_pos hη _
  have ht:0<Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨2*C*c*V+2/Real.log 2*V,by positivity,?_⟩
  have hh := (isLittleO_log_rpow_rpow_atTop (A+B+1) hη).bound zero_lt_one
  filter_upwards [hh,eventually_gt_atTop (1:ℝ)] with X hx hX
  intro U K R Z hU hK hKU hR hRB hZ
  let L:=Real.log X
  have hL:0<L := Real.log_pos hX
  have hXp:0<X := zero_lt_one.trans hX
  have hUp:0<U := (Real.rpow_pos_of_pos hXp _).trans_le hU
  have hlog:η*L≤Real.log U := by
    have := Real.log_le_log (Real.rpow_pos_of_pos hXp η) hU
    simpa [L,Real.log_rpow hXp] using this
  have hlogpos:0<Real.log U := (mul_pos hη hL).trans_le hlog
  have he:-(A+B)≤0 := by linarith
  have hneg:(Real.log U)^(-(A+B))≤c*L^(-(A+B)) := by
    rw [show c*L^(-(A+B))=(η*L)^(-(A+B)) by rw [Real.mul_rpow hη.le hL.le]]
    exact Real.rpow_le_rpow_of_nonpos (mul_pos hη hL) hlog he
  have hlogs:L^(A+B+1)≤X^η := by
    simpa [L,Real.norm_of_nonneg (Real.rpow_nonneg hL.le _),Real.norm_of_nonneg (Real.rpow_nonneg hXp.le _)] using hx
  have mainTerm:K*(2*R*(C*U*(Real.log U)^(-(A+B)))) ≤ 2*C*c*V*X*L^(-A) := by
    calc
      _ ≤ K*(2*(L^B)*(C*U*(c*L^(-(A+B))))) := by gcongr
      _ = 2*C*c*(K*U)*(L^B*L^(-(A+B))) := by ring
      _ = 2*C*c*(K*U)*L^(-A) := by rw [←Real.rpow_add hL]; ring_nf
      _ ≤ 2*C*c*(V*X)*L^(-A) := by gcongr
      _ = _ := by ring
  have htlog : L^B*L ≤ U*L^(-A) := by
    calc
      _ = L^(A+B+1)*L^(-A) := by rw [←Real.rpow_add hL,show A+B+1+-A=B+1 by ring,Real.rpow_add_one hL.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right (hlogs.trans hU) (Real.rpow_nonneg hL.le _)
  have tail:K*(R*Z)≤(2/Real.log 2)*V*X*L^(-A) := by
    calc
      _ ≤ K*(L^B*(2*L/Real.log 2)) := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left hZ hR).trans (mul_le_mul_of_nonneg_right hRB (by positivity))) hK
      _ = (2/Real.log 2)*K*(L^B*L) := by ring
      _ ≤ (2/Real.log 2)*K*(U*L^(-A)) := mul_le_mul_of_nonneg_left htlog (by positivity)
      _ = (2/Real.log 2)*(K*U)*L^(-A) := by ring
      _ ≤ (2/Real.log 2)*(V*X)*L^(-A) := by gcongr
      _ = _ := by ring
  rw [mul_add]
  exact (add_le_add mainTerm tail).trans_eq (by ring)

end ChenMoving
