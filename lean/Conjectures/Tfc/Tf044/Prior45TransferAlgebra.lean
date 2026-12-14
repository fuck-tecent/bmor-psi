import Conjectures.Tfc.Tf044.Prior45Radial
import Conjectures.Tfc.Tf039.AlphaZeroCorrelation

-- Adapted from Goldbach Proofs Tf045.SignTop (Apache-2.0).
section Prior45SignTop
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
end
end Prior45SignTop

-- Adapted from Goldbach Proofs Tf045.SignPair (Apache-2.0).
section Prior45SignPair
noncomputable section
namespace TF45
open Spectral079.Gal
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T : E →L[ℝ] E} {b c : ℝ}

lemma test_two (x y : E) (h : ∀ a b:ℝ, a≠0 ∨ b≠0 →
    (a • x + b • y)≠0 ∧ c*‖a • x + b • y‖^2 ≤ inner ℝ (a • x + b • y) (T (a • x + b • y))) :
    ∀ u:E, ∃ z:E, z≠0 ∧ inner ℝ u z=0 ∧ c*‖z‖^2 ≤ inner ℝ z (T z) := by
  intro u
  by_cases e : inner ℝ u x=0
  · have hx := h 1 0 (Or.inl one_ne_zero)
    simp only [one_smul,zero_smul,add_zero] at hx
    exact ⟨x,hx.1,e,hx.2⟩
  have hx := h (-inner ℝ u y) (inner ℝ u x) (Or.inr e)
  refine ⟨_,hx.1,?_,hx.2⟩
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
  ring

theorem sandwich (hs : T.toLinearMap.IsSymmetric) (hc : IsCompactOperator T)
    (cp : 0<c) (test : ∀ u:E, ∃ x:E, x≠0 ∧ inner ℝ u x=0 ∧ c*‖x‖^2 ≤ inner ℝ x (T x))
    (low : ∃ u:E, ∀ x, inner ℝ u x=0 → inner ℝ x (T x) ≤ b*‖x‖^2)
    (top : ∃ x,b*‖x‖^2 < inner ℝ x (T x)) :
    ∃ l : ℝ, c≤l ∧ l≤b ∧ Negative (ContinuousLinearMap.id ℝ E-l⁻¹ • T) ∧
      ∃ x:E, T x=l • x ∧ x≠0 := by
  have pos (u:E) : ∃ x:E, inner ℝ u x=0 ∧ 0 < inner ℝ x (T x) := by
    obtain ⟨x,hx,e,h⟩ := test u
    exact ⟨x,e,(mul_pos cp (sq_pos_of_pos (norm_pos_iff.mpr hx))).trans_le h⟩
  obtain ⟨s,v,_,vn,_,vt,vm⟩ := maximize hs hc 0 (by simp) (pos 0)
  obtain ⟨z,hz⟩ := top
  have sb : b<s := lt_of_mul_lt_mul_right (hz.trans_le (vm z (inner_zero_left _))) (sq_nonneg _)
  have vd (x:E) : inner ℝ v (T x)=s*inner ℝ v x := by
    rw [←hs.apply_clm,vt,real_inner_smul_left]
  obtain ⟨l,w,lp,wn,vw,wt,wm⟩ := maximize hs hc v
    (fun x h => by rw [vd,h,mul_zero]) (pos v)
  obtain ⟨x,hx,ex,h⟩ := test v
  have cl := le_of_mul_le_mul_right (h.trans (wm _ ex)) (sq_pos_of_pos (norm_pos_iff.mpr hx))
  have lb : l≤b := by
    by_contra! bl
    obtain ⟨u,hu⟩ := low
    have m := lt_min sb bl
    have t (a b : ℝ) (ne : a≠0 ∨ b≠0) :
        a • v + b • w ≠ 0 ∧ min s l * ‖a • v + b • w‖^2 ≤
          inner ℝ (a • v + b • w) (T (a • v + b • w)) := by
      have n : ‖a • v + b • w‖^2=a^2+b^2 := by
        rw [norm_add_sq_real,norm_smul,norm_smul,vn,wn,mul_one,mul_one,real_inner_smul_left,
          real_inner_smul_right,vw,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs]; ring
      constructor
      · intro eq
        rw [eq,norm_zero] at n
        rcases ne with e|e
        · nlinarith [sq_pos_of_ne_zero e]
        nlinarith [sq_pos_of_ne_zero e]
      rw [n,map_add,map_smul,map_smul,vt,wt,inner_add_left,inner_add_right,inner_add_right]
      simp only [real_inner_smul_left,real_inner_smul_right,vw,show inner ℝ w v = 0 by rw [real_inner_comm,vw],
        real_inner_self_eq_norm_sq,vn,wn]
      nlinarith only [mul_le_mul_of_nonneg_right (min_le_left s l) (sq_nonneg a),
        mul_le_mul_of_nonneg_right (min_le_right s l) (sq_nonneg b)]
    obtain ⟨y,hy,ey,hh⟩ := test_two v w t u
    exact m.not_ge (le_of_mul_le_mul_right (hh.trans (hu y ey)) (sq_pos_of_pos (norm_pos_iff.mpr hy)))
  have ls := lb.trans_lt sb
  refine ⟨l,cl,lb,⟨v,?_,?_⟩,w,wt,norm_ne_zero_iff.mp (by rw [wn];norm_num)⟩
  · change inner ℝ v (v - l⁻¹ • T v) < 0
    rw [inner_sub_right,real_inner_smul_right,vd,real_inner_self_eq_norm_sq,vn,one_pow,
      mul_one,inv_mul_eq_div,sub_neg]
    exact (one_lt_div lp).mpr ls
  intro y hy
  change inner ℝ v (y - l⁻¹ • T y)=0 at hy
  rw [inner_sub_right,real_inner_smul_right,vd,inv_mul_eq_div] at hy
  have hyy : inner ℝ v y=0 := by
    field_simp at hy
    exact (mul_eq_zero.mp (show (l-s)*inner ℝ v y=0 by linarith)).resolve_left (sub_ne_zero.mpr ls.ne)
  change 0 ≤ inner ℝ y (y-l⁻¹ • T y)
  rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,inv_mul_eq_div,sub_nonneg]
  exact (div_le_iff₀ lp).mpr ((wm y hyy).trans_eq (mul_comm _ _))
end TF45
end
end Prior45SignPair

-- Adapted from Goldbach Proofs Tf045.Sign (Apache-2.0).
section Prior45Sign
noncomputable section
namespace TF45
open N11 Spectral079.Gal MeasureTheory TfcTf000
variable {N : ℕ} {T : N11.Op N} {a b c : ℝ} {w : ℝ → ℝ}

private theorem scaleActs (hw : Wt N a w) (ht : Acts a w T) (hc : 0<c) :
    Wt N a (fun r => c*w r) ∧ Acts a (fun r => c*w r) (c • T) := by
  obtain ⟨p,hp,hpa,hpw⟩ := hw.lp
  refine ⟨⟨hw.dim,hw.ap,hw.alt,fun r hr => mul_pos hc (hw.pos r hr),
    fun _ hx _ hy h => mul_lt_mul_of_pos_left (hw.anti hx hy h) hc,
    continuousOn_const.mul hw.cont,p,hp,hpa,hpw.const_mul c⟩,?_,ht.cp.smul c,?_⟩
  · intro x y
    change inner ℝ (c • T x) y = inner ℝ x (c • T y)
    exact (real_inner_smul_left _ _ _).trans ((congrArg (c* ·) (ht.sym x y)).trans (real_inner_smul_right _ _ _).symm)
  intro f
  filter_upwards [ht.act f,N11.lps c (T f).val] with x hx he
  change ((c • (T f).val : Lp ℝ 2 (volume : Measure (X N))) x) = _
  rw [he,Pi.smul_apply,smul_eq_mul,hx]
  simp_rw [Real.sqrt_mul hc.le]
  simp_rw [show ∀ k v u:ℝ, k*(Real.sqrt c*v)*u=Real.sqrt c*(k*v*u) from fun k v u => by ring]
  rw [integral_const_mul]
  linear_combination - (Real.sqrt (w ‖x‖) * (∫ y : X N, rieszKernel N a (x-y) *
    Real.sqrt (w ‖y‖)*f.val y)) * Real.sq_sqrt hc.le

theorem second (hw : Wt N a w) (ht : Acts a w T) (hc : 0<c)
    (test : ∀ u:N11.H N, ∃ x:N11.H N, x≠0 ∧ inner ℝ u x=0 ∧ c*‖x‖^2 ≤ inner ℝ x (T x))
    (low : ∃ u:N11.H N, ∀ x, inner ℝ u x=0 → inner ℝ x (T x) ≤ b*‖x‖^2)
    (top : ∃ x,b*‖x‖^2 < inner ℝ x (T x)) :
    ∃ l : ℝ, c≤l ∧ l≤b ∧ N11.Neg (l⁻¹ • T) ∧ ∃ x, ‖x‖=1 ∧ T x=l • x ∧ N11.One x := by
  obtain ⟨l,cl,lb,hn,y,hy,hy'⟩ := sandwich ht.sym ht.cp hc test low top
  have lp := hc.trans_le cl
  obtain ⟨ww,wt⟩ := scaleActs hw ht (inv_pos.mpr lp)
  have yy : (l⁻¹ • T) y=y := by
    change l⁻¹ • T y=y
    rw [hy,inv_smul_smul₀ lp.ne']
  obtain ⟨x,hx,hx',ho⟩ := N11.sign ww wt hn (N11.shift hw.dim hw.ap hw.alt) ⟨y, yy, hy'⟩
  have xe : T x=l • x := by
    change l⁻¹ • T x = x at hx
    exact (smul_inv_smul₀ lp.ne' (T x)).symm.trans (congrArg (l • ·) hx)
  have xp := norm_pos_iff.mpr hx'
  refine ⟨l,cl,lb,hn,‖x‖⁻¹ • x,?_,?_,N11.scaleOne (inv_pos.mpr xp) ho⟩
  · rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr xp.le),inv_mul_cancel₀ xp.ne']
  rw [map_smul,xe,smul_comm]
end TF45
end
end Prior45Sign

-- Adapted from Goldbach Proofs Tf045.TransferAlgebra (Apache-2.0).
section Prior45TransferAlgebra
noncomputable section
namespace TF45
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T : E →L[ℝ] E}

theorem overlap {a ε δ l : ℝ} {u x y : E} (ha : 0<a) (_ep : 0<ε) (de : ε<δ/8)
    (hs : T.toLinearMap.IsSymmetric) (he : T x=l • x) (cl : 1-a*ε ≤ l) (lb : l ≤ 1+a*ε)
    (uy : inner ℝ u y=1) (hy : ‖y‖^2≤2)
    (low : ∀ z, inner ℝ u z=0 → inner ℝ z (T z) ≤ (1+a*ε)*‖z‖^2)
    (top : (1+a*ε)*‖y‖^2+a*δ ≤ inner ℝ y (T y)) :
    δ*(inner ℝ u x)^2 ≤ 8*ε*‖x‖^2 := by
  let t := inner ℝ u x
  let b := 1+a*ε
  have z : inner ℝ u (x-t • y)=0 := by
    rw [inner_sub_right,real_inner_smul_right,uy,mul_one]
    exact sub_self _
  have neg := low _ z
  have eq : inner ℝ x (T y)=l*inner ℝ x y := by rw [←hs.apply_clm,he,real_inner_smul_left]
  have e : inner ℝ y x=inner ℝ x y := real_inner_comm _ _
  rw [map_sub,map_smul,he,inner_sub_left,inner_sub_right,inner_sub_right,norm_sub_sq_real] at neg
  simp only [real_inner_smul_left,real_inner_smul_right,eq,e,real_inner_self_eq_norm_sq,
    norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at neg
  have one : a*δ*t^2 ≤ (b-l)*(‖x‖^2-2*t*inner ℝ x y) := by
    unfold b
    linear_combination neg + t^2*top
  have two : ‖x‖^2-2*t*inner ℝ x y ≤ 2*‖x‖^2+2*t^2 := by
    have h := sq_nonneg ‖x + t • y‖
    rw [norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at h
    nlinarith only [h,mul_le_mul_of_nonneg_left hy (sq_nonneg t)]
  have three := one.trans ((mul_le_mul_of_nonneg_left two (show 0≤b-l from sub_nonneg.mpr lb)).trans
    (mul_le_mul_of_nonneg_right (show b-l≤2*a*ε by unfold b;linarith) (by positivity)))
  apply le_of_mul_le_mul_left _ ha
  change a*(δ*t^2) ≤ _
  have dd : 8*ε≤δ := by linarith
  linear_combination 2*three + (a*t^2)*dd

lemma lift_lower {u:E} {b:ℝ} (low : ∀ x : E, inner ℝ u x=0 → x≠0 →
    ∃ c:ℝ,0<c ∧ inner ℝ (c • x) (T (c • x)) ≤ b*‖c • x‖^2) :
    ∀ x, inner ℝ u x=0 → inner ℝ x (T x) ≤ b*‖x‖^2 := by
  intro x hx
  by_cases e:x=0
  · simp [e]
  obtain ⟨c,hc,hh⟩ := low x hx e
  rw [map_smul,real_inner_smul_left,real_inner_smul_right,norm_smul,
    Real.norm_of_nonneg hc.le,mul_pow] at hh
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hc)
  linear_combination hh

lemma test_ind {x y u v : E} (ux : inner ℝ u x=1) (uy : inner ℝ u y=0)
    (vx : inner ℝ v x=0) (vy : inner ℝ v y=1) (a b : ℝ) (h : a≠0 ∨ b≠0) :
    a • x + b • y ≠ 0 := by
  intro he
  have e1 := congrArg (inner ℝ u) he
  have e2 := congrArg (inner ℝ v) he
  simp only [inner_add_right,real_inner_smul_right,ux,uy,vx,vy,mul_zero,mul_one,zero_add,
    inner_zero_right] at e1 e2
  rcases h with h|h
  · exact h (by linarith)
  exact h (by linarith)
end TF45
end
end Prior45TransferAlgebra
