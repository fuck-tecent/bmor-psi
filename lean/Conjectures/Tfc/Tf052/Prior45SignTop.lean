import Conjectures.Tfc.Tf052.Prior45Radial
import Conjectures.Tfc.Tf039.AlphaZeroCorrelation
noncomputable section
open Set Filter Topology
namespace TF45
open Spectral079.Gal
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T : E →L[ℝ] E}

theorem maximize (hs : T.toLinearMap.IsSymmetric) (hc : IsCompactOperator T)
    (u : E) (hi : ∀ x, inner ℝ u x = 0 → inner ℝ u (T x) = 0)
    (hp : ∃ x, inner ℝ u x = 0 ∧ 0 < inner ℝ x (T x)) :
    ∃ (s : ℝ) (v : E), 0<s ∧ ‖v‖=1 ∧ inner ℝ u v=0 ∧ T v = s • v ∧
      ∀ x, inner ℝ u x=0 → inner ℝ x (T x) ≤ s*‖x‖^2 := by
  let A := {z : ℝ | ∃ x, inner ℝ u x = 0 ∧ ‖x‖ = 1 ∧ z = inner ℝ x (T x)}
  have ba : BddAbove A := by
    refine ⟨‖T‖, ?_⟩
    rintro _ ⟨x,-,hx,rfl⟩
    simpa only [quad,hx,one_pow,mul_one] using upper T x
  let s := sSup A
  have bound (x : E) (h : inner ℝ u x=0) : inner ℝ x (T x) ≤ s*‖x‖^2 := by
    by_cases e : x=0
    · simp [e]
    have n := norm_pos_iff.mpr e
    have hh : inner ℝ (‖x‖⁻¹ • x) (T (‖x‖⁻¹ • x)) ≤ s := by
      refine le_csSup ba ⟨_,?_,?_,rfl⟩
      · rw [real_inner_smul_right,h,mul_zero]
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr n.le),inv_mul_cancel₀ n.ne']
    rw [map_smul,real_inner_smul_left,real_inner_smul_right] at hh
    field_simp at hh
    linarith
  obtain ⟨x,hx,hxp⟩ := hp
  have nx : x ≠ 0 := by rintro rfl; simp at hxp
  have sp : 0 < s := pos_of_mul_pos_left (hxp.trans_le (bound x hx)) (sq_nonneg _)
  have ne : A.Nonempty := by
    refine ⟨_,‖x‖⁻¹ • x, ?_, ?_, rfl⟩
    · rw [real_inner_smul_right,hx,mul_zero]
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr nx)]
  have near (n : ℕ) : ∃ y : E, inner ℝ u y=0 ∧ ‖y‖=1 ∧ s-1/((n:ℝ)+1) < inner ℝ y (T y) := by
    obtain ⟨z,⟨y,hu,hy,eq⟩,hz⟩ := exists_lt_of_lt_csSup ne (show s-1/((n:ℝ)+1)<s by
      exact sub_lt_self _ (by positivity))
    exact ⟨y,hu,hy,eq ▸ hz⟩
  choose y hy hn hey using near
  let D : E →L[ℝ] E := s • ContinuousLinearMap.id ℝ E - T
  have d (x : E) : D x=s • x-T x := rfl
  have sym (x y : E) : inner ℝ y (D x) = inner ℝ x (D y) := by
    rw [d,d,inner_sub_right,inner_sub_right,real_inner_smul_right,real_inner_smul_right,
      real_inner_comm y x,symmetric hs y x]
  have en (x : E) : inner ℝ x (D x) = s*‖x‖^2-inner ℝ x (T x) := by
    rw [d,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
  let M := ‖D‖+1
  have mp : 0<M := by unfold M; positivity
  have est (n : ℕ) : ‖D (y n)‖^2 ≤ M * (1/((n:ℝ)+1)) := by
    have z : inner ℝ u (M • y n - D (y n))=0 := by
      rw [inner_sub_right,real_inner_smul_right,d,inner_sub_right,real_inner_smul_right,
        hi _ (hy n),hy n]; ring
    have q := sub_nonneg.mpr (bound _ z)
    rw [←en,map_sub,map_smul,inner_sub_left,inner_sub_right,inner_sub_right,
      real_inner_smul_left,real_inner_smul_left,real_inner_smul_right,real_inner_smul_right,sym (D (y n)) (y n),
      real_inner_self_eq_norm_sq,en, hn n,one_pow,mul_one] at q
    have up : inner ℝ (D (y n)) (D (D (y n))) ≤ M*‖D (y n)‖^2 :=
      (upper D _).trans (mul_le_mul_of_nonneg_right (by unfold M;linarith) (sq_nonneg _))
    apply le_of_mul_le_mul_left _ mp
    nlinarith only [q,up,mul_le_mul_of_nonneg_left (show s-inner ℝ (y n) (T (y n)) ≤ 1/((n:ℝ)+1)
      by linarith [hey n]) (sq_nonneg M)]
  have lim : Tendsto (fun n => D (y n)) atTop (𝓝 0) := by
    have lim' := squeeze_zero (fun n => sq_nonneg _) est
      (by simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul M))
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa using lim'.sqrt)
  obtain ⟨S,hS,hsub⟩ := IsCompactOperator.image_closedBall_subset_compact
    (f := T.toLinearMap) hc 1
  obtain ⟨v,-,φ,hφ,hlim⟩ := hS.tendsto_subseq (x := fun i => T (y i))
    (fun i => hsub ⟨y i,by simp [hn],rfl⟩)
  have yl : Tendsto (fun n => y (φ n)) atTop (𝓝 (s⁻¹ • v)) := by
    have l := ((lim.comp hφ.tendsto_atTop).add hlim).const_smul s⁻¹
    simpa only [Function.comp_def,d,sub_add_cancel,zero_add,inv_smul_smul₀ sp.ne'] using l
  refine ⟨s,s⁻¹ • v,sp,tendsto_nhds_unique yl.norm ?_,?_,?_,bound⟩
  · simp only [hn]; exact tendsto_const_nhds
  · exact tendsto_nhds_unique (tendsto_const_nhds.inner yl) (by simp only [hy]; exact tendsto_const_nhds)
  rw [smul_inv_smul₀ sp.ne']
  exact tendsto_nhds_unique (T.continuous.continuousAt.tendsto.comp yl) hlim
end TF45
