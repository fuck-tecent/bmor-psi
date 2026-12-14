import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.ProjDelta
import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.WindowTent
import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.ProjRays

/- ProjPoissonBasic -/
section SourceProjPoissonBasic

namespace WangSieve.RPoint
open Finset
noncomputable section

variable {P q : ℕ} [NeZero P] [NeZero q]

lemma lower_period {W : ZMod P → ℝ} {M : ℕ} (hq : q ∣ P)
    (hw : ∀ a : ZMod P, (∑ x : ZMod P, (W x : ℂ) * ZMod.stdAddChar (x*a)) =
        ((M:ℝ)*tent3 ((M:ℝ)*(a.valMinAbs:ℝ)/P) : ℝ)) (a : ZMod q) :
    (∑ x : ZMod P, (W x:ℂ)*ZMod.stdAddChar ((ZMod.castHom hq (ZMod q) x)*a)) =
       (M:ℂ)*(tent3 ((M:ℝ)*(a.valMinAbs:ℝ)/q) : ℂ) := by
  have ⟨d,hd⟩ := hq
  have hP := NeZero.pos P
  have hQ := NeZero.pos q
  have hD : 0 < d := Nat.pos_of_mul_pos_left (hd ▸ hP : 0 < q*d)
  let b : ZMod P := ↑(a.valMinAbs * (d:ℤ))
  have hb : b.valMinAbs = a.valMinAbs * (d:ℤ) := by
    refine (ZMod.valMinAbs_spec _ _).mpr ⟨rfl,?_⟩
    obtain ⟨h₁,h₂⟩ := a.valMinAbs_mem_Ioc
    have hD' : (0:ℤ) < d := by positivity
    rw [Set.mem_Ioc,hd,Nat.cast_mul,← neg_mul,mul_right_comm]
    exact ⟨mul_lt_mul_of_pos_right h₁ hD',mul_le_mul_of_nonneg_right h₂ hD'.le⟩
  have e (x : ZMod P) :
      ZMod.stdAddChar ((ZMod.castHom hq (ZMod q) x)*a) = ZMod.stdAddChar (x*b) := by
    have h : (ZMod.castHom hq (ZMod q) x)*a = (↑(x.valMinAbs * a.valMinAbs) : ZMod q) := by
      rw [Int.cast_mul,ZMod.coe_valMinAbs]
      have hz := congrArg (ZMod.castHom hq (ZMod q)) (ZMod.coe_valMinAbs x)
      rw [map_intCast] at hz
      rw [hz]
    have k : x*b = (↑(x.valMinAbs * (a.valMinAbs * (d:ℤ))) : ZMod P) := by
      rw [Int.cast_mul,ZMod.coe_valMinAbs]
    rw [h,k,ZMod.stdAddChar_coe,ZMod.stdAddChar_coe]
    congr 1
    rw [show (P:ℂ) = ↑(q*d) from congrArg Nat.cast hd]
    push_cast
    have hD0 : (d:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
    have hQ0 : (q:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hQ.ne'
    field_simp
  simp_rw [e,hw,hb,Complex.ofReal_mul,Complex.ofReal_natCast]
  congr 3
  rw [hd]
  push_cast
  field_simp

lemma separated_sum {R S : Type} [Fintype R] [Fintype S] (f : R → ℂ) (g : S → ℂ) :
    (∑ v : R × S, f v.1 * g v.2) = (∑ x, f x) * (∑ y, g y) := by
  rw [Fintype.sum_prod_type,sum_mul]
  simp only [mul_sum]

lemma symplectic_orthogonality (u v : RPoint q) :
    (∑ w : RPoint q, ZMod.stdAddChar (crossP u w) * ZMod.stdAddChar (crossP w v)) =
      if u = v then (q:ℂ)^2 else 0 := by
  have h (z : ZMod q) : (∑ x, ZMod.stdAddChar (x*z)) =
      if z = 0 then (q:ℂ) else 0 := by
    rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q),ZMod.card]
    simp [Nat.cast_ite]
  let f := fun x : ZMod q => ZMod.stdAddChar (x*(v.2-u.2))
  let g := fun y : ZMod q => ZMod.stdAddChar (y*(u.1-v.1))
  have e (w : RPoint q) :
      ZMod.stdAddChar (crossP u w) * ZMod.stdAddChar (crossP w v) = f w.1 * g w.2 := by
    unfold f g
    rw [← AddChar.map_add_eq_mul,← AddChar.map_add_eq_mul]
    congr 1
    unfold crossP
    ring
  simp_rw [e]
  rw [separated_sum f g]
  unfold f g
  simp only [h,Prod.ext_iff,sub_eq_zero]
  by_cases hu : u.1 = v.1 <;> by_cases hv : v.2 = u.2 <;> simp [hu,hv,eq_comm (a:=u.2),sq]

lemma fft_twice (F : RPoint q → ℂ) (v : RPoint q) :
    fft (fft F) v = (q:ℂ)^2 * F v := by
  unfold fft
  simp_rw [sum_mul,mul_assoc]
  rw [sum_comm]
  simp_rw [← mul_sum,symplectic_orthogonality,mul_ite,mul_zero]
  rw [sum_ite_eq',ite_eq_left (mem_univ _),mul_comm]

end
end WangSieve.RPoint

end SourceProjPoissonBasic

/- ProjPoissonDual -/
section SourceProjPoissonDual

namespace WangSieve.RPoint
open Finset
noncomputable section

def dualBox (q : ℕ) : Finset ZPoint :=
  Icc (-(q:ℤ)) (q:ℤ) ×ˢ Icc (-(q:ℤ)) (q:ℤ)

def dualWeight (q M L : ℕ) (w : ZPoint) : ℝ :=
  tent3 ((L:ℝ)*w.1/q) * tent3 ((M:ℝ)*w.2/q)

def center {q : ℕ} (x : RPoint q) : ZPoint := (x.1.valMinAbs,x.2.valMinAbs)

@[simp] lemma red_center {q : ℕ} (x : RPoint q) : red q (center x) = x := by
  simp [red,center]

lemma center_injective (q : ℕ) : Function.Injective (@center q) :=
  Function.LeftInverse.injective (g:=red q) red_center

lemma mem_dualBox {q : ℕ} {w : ZPoint} :
    w ∈ dualBox q ↔ w.1.natAbs ≤ q ∧ w.2.natAbs ≤ q := by
  rw [dualBox,mem_product,mem_Icc,mem_Icc]
  omega

variable {q M L : ℕ} [NeZero q]

lemma center_mem (x : RPoint q) : center x ∈ dualBox q := by
  have h₁ := ZMod.natAbs_valMinAbs_le x.1
  have h₂ := ZMod.natAbs_valMinAbs_le x.2
  rw [mem_dualBox,center]
  dsimp
  omega

lemma center_red {w : ZPoint} (hw : 2*w.1.natAbs < q ∧ 2*w.2.natAbs < q) :
    center (red q w) = w := by
  apply Prod.ext
  · exact (ZMod.valMinAbs_spec _ _).mpr ⟨rfl,by rw [Set.mem_Ioc]; omega⟩
  · exact (ZMod.valMinAbs_spec _ _).mpr ⟨rfl,by rw [Set.mem_Ioc]; omega⟩

lemma tent3_support {n : ℤ} (h : tent3 ((M:ℝ)*n/q) ≠ 0) : M*n.natAbs < q := by
  have ht : |(M:ℝ)*n/q| < 1 := by
    by_contra! hn
    rw [tent3,max_eq_left (sub_nonpos.mpr hn)] at h
    norm_num at h
  have hq := NeZero.pos q
  rw [abs_div,abs_mul,abs_of_nonneg (show (0:ℝ) ≤ M by positivity),
    abs_of_nonneg (show (0:ℝ) ≤ q by positivity),← Int.cast_abs,← Nat.cast_natAbs,
    div_lt_one (by positivity : (0:ℝ)<q)] at ht
  exact_mod_cast ht

lemma dualWeight_support {w : ZPoint} (h : dualWeight q M L w ≠ 0) :
    L*w.1.natAbs < q ∧ M*w.2.natAbs < q :=
  ⟨tent3_support (left_ne_zero_of_mul h),tent3_support (right_ne_zero_of_mul h)⟩

lemma sum_dual_center (hm : 2 ≤ M) (hl : 2 ≤ L) (G : RPoint q → ℂ) :
    (∑ w ∈ dualBox q, (dualWeight q M L w:ℂ)*G (red q w)) =
      ∑ x : RPoint q, (dualWeight q M L (center x):ℂ)*G x := by
  have hi : univ.image (@center q) ⊆ dualBox q := by
    intro w hw
    obtain ⟨x,_,rfl⟩ := mem_image.mp hw
    exact center_mem x
  rw [← sum_subset hi, sum_image (center_injective q).injOn]
  · simp only [red_center]
  · intro w _ hw
    suffices dualWeight q M L w = 0 by rw [this,Complex.ofReal_zero,zero_mul]
    by_contra hn
    obtain ⟨h₁,h₂⟩ := dualWeight_support hn
    exact hw (mem_image.mpr ⟨red q w,mem_univ _,center_red
      ⟨lt_of_le_of_lt (Nat.mul_le_mul_right _ hl) h₁,
       lt_of_le_of_lt (Nat.mul_le_mul_right _ hm) h₂⟩⟩)

end
end WangSieve.RPoint

end SourceProjPoissonDual

/- ProjRayDual -/
section SourceProjRayDual

namespace WangSieve

open Finset RPoint
open scoped Classical
noncomputable section

variable {T : ℝ} {M L P q m n : ℕ} {u v : ZPoint}

lemma rayLength_nat (M L : ℕ) (u : ZPoint) :
    rayLength M L u = (↑(max (L*u.1.natAbs) (M*u.2.natAbs)) : ℝ) := by
  simp only [rayLength,Nat.cast_max,Nat.cast_mul,Nat.cast_natAbs,Int.cast_abs]

lemma rayLength_timesZ (M L m : ℕ) (u : ZPoint) :
    rayLength M L (timesZ m u) = (m:ℝ)*rayLength M L u := by
  rw [rayLength_nat,rayLength_nat,← Nat.cast_mul]
  congr 1
  simp only [timesZ,Int.natAbs_mul,Int.natAbs_natCast]
  rw [mul_max,mul_left_comm L m,mul_left_comm M m]

lemma oriented.rayLength_ge_one (hu : oriented u) (hm : 0 < M) (hl : 0 < L) :
    1 ≤ rayLength M L u := by
  rw [rayLength_nat]
  apply Nat.one_le_cast.mpr
  rcases hu with h|⟨_,h⟩
  · exact le_max_of_le_right (Nat.mul_pos hm (Int.natAbs_pos.mpr h.ne'))
  · exact le_max_of_le_left (Nat.mul_pos hl (Int.natAbs_pos.mpr h.ne'))

lemma dualWeight_neg (q M L : ℕ) (v : ZPoint) :
    dualWeight q M L (-v) = dualWeight q M L v := by
  simp only [dualWeight,tent3,Prod.fst_neg,Prod.snd_neg,Int.cast_neg,mul_neg,neg_div,abs_neg]

@[simp] lemma dualWeight_zero (q M L : ℕ) : dualWeight q M L 0 = 1 := by
  simp [dualWeight,tent3]

variable [NeZero q]

lemma dualWeight_rayLength (h : dualWeight q M L v ≠ 0) : rayLength M L v < q := by
  rw [rayLength_nat,Nat.cast_lt,max_lt_iff]
  exact dualWeight_support h

lemma dualWeight_mem_box (hm : 0 < M) (hl : 0 < L) (h : dualWeight q M L v ≠ 0) :
    v ∈ dualBox q := by
  obtain ⟨h₁,h₂⟩ := dualWeight_support h
  exact mem_dualBox.mpr ⟨(Nat.le_mul_of_pos_left _ hl).trans h₁.le,
    (Nat.le_mul_of_pos_left _ hm).trans h₂.le⟩

lemma oriented.mem_dual_rays (hv : oriented v) (hm : 0 < M) (hl : 0 < L) (ht : (q:ℝ) ≤ T)
    (h : dualWeight q M L v ≠ 0) :
    v ∈ rayPoints T M L (fun _ => Icc 1 q) := by
  obtain ⟨u,m,hp,ho,h₀,rfl⟩ := hv.primitive_decomp
  have hq := dualWeight_rayLength h
  rw [rayLength_timesZ] at hq
  have hh := ho.rayLength_ge_one hm hl
  have h₁ : (1:ℝ) ≤ m := Nat.one_le_cast.mpr h₀
  have hu := le_mul_of_one_le_left (zero_le_one.trans hh) h₁
  have hk := le_mul_of_one_le_right (Nat.cast_nonneg m) hh
  refine mem_rayPoints.mpr ⟨u,(mem_rays_iff ((Nat.cast_nonneg q).trans ht) hm hl).mpr
    ⟨hp,ho,hu.trans (hq.le.trans ht)⟩,m,mem_Icc.mpr ⟨h₀,?_⟩,rfl⟩
  exact Nat.cast_le.mp (hk.trans hq.le)

lemma dualWeight_mem_folded (hm : 0 < M) (hl : 0 < L) (ht : (q:ℝ) ≤ T)
    (h : dualWeight q M L v ≠ 0) :
    v ∈ insert 0 (folded (rayPoints T M L (fun _ => Icc 1 q))) := by
  rw [mem_insert,mem_folded]
  by_cases hz : v = 0
  · exact Or.inl hz
  rcases oriented.or_neg hz with hv|hv
  · exact Or.inr (Or.inl (hv.mem_dual_rays hm hl ht h))
  · exact Or.inr (Or.inr (hv.mem_dual_rays hm hl ht (by rwa [dualWeight_neg])))

lemma equal_sums_by_support {R : Type} [AddCommMonoid R] {A B : Finset ZPoint}
    (f : ZPoint → R) (ha : ∀ v, f v ≠ 0 → v ∈ A) (hb : ∀ v, f v ≠ 0 → v ∈ B) :
    (∑ v ∈ A, f v) = ∑ v ∈ B, f v := by
  rw [← sum_subset (inter_subset_left (s₁:=A) (s₂:=B)) (f:=f),
      ← sum_subset (inter_subset_right (s₁:=A) (s₂:=B)) (f:=f)]
  · intro v hv h
    by_contra hn
    exact h (mem_inter.mpr ⟨ha v hn,hv⟩)
  · intro v hv h
    by_contra hn
    exact h (mem_inter.mpr ⟨hv,hb v hn⟩)

theorem sum_dual_rays (hm : 0 < M) (hl : 0 < L) (ht : (q:ℝ) ≤ T)
    (G : RPoint q → ℂ) (he : ∀ v, G (-v) = G v) :
    (∑ w ∈ dualBox q, (dualWeight q M L w:ℂ)*G (red q w)) =
      G 0 + 2 * ∑ u ∈ rays T M L, ∑ m ∈ Icc 1 q,
        (dualWeight q M L (timesZ m u):ℂ) * G (scaleP (m:ZMod q) (red q u)) := by
  let A := rayPoints T M L (fun _ => Icc 1 q)
  let f := fun v => (dualWeight q M L v:ℂ)*G (red q v)
  have hu (v) (hv : f v ≠ 0) : dualWeight q M L v ≠ 0 :=
    fun h => hv (by simp [f,h])
  have ha (v) (hv : v ∈ A) : oriented v :=
    oriented_of_mem_rayPoints (fun _ _ h => (mem_Icc.mp h).1) hv
  have hn : (0:ZPoint) ∉ folded A := by
    rw [mem_folded,neg_zero,or_self]
    exact fun h => (ha 0 h).ne_zero rfl
  have hf : ∀ v, f (-v) = f v := by
    intro v
    simp only [f,dualWeight_neg,red_neg,he]
  have hz : f 0 = G 0 := by simp [f,red]; rfl
  rw [equal_sums_by_support (B:=insert 0 (folded A)) f
        (fun v hv => dualWeight_mem_box hm hl (hu v hv))
        (fun v hv => dualWeight_mem_folded hm hl ht (hu v hv)),
    sum_insert hn,hz,sum_folded f hf ha]
  unfold A
  rw [sum_rayPoints f (fun _ _ h => (mem_Icc.mp h).1)]
  simp only [f,timesZ_red]

end
end WangSieve

end SourceProjRayDual

/- ProjRayPrimal -/
section SourceProjRayPrimal

namespace WangSieve

open Finset RPoint
open scoped Classical
noncomputable section

variable {T : ℝ} {M L P q m n : ℕ} {u v : ZPoint}

lemma centerBox.neg (hv : centerBox P v) : centerBox P (-v) := by
  simpa [centerBox] using hv

lemma centerBox.red_inj [NeZero P] (hu : centerBox P u) (hv : centerBox P v)
    (he : red P u = red P v) : u = v := by
  have h (w : ZPoint) (hw : centerBox P w) : center (red P w) = w := by
    have := NeZero.pos P
    unfold centerBox at hw
    exact center_red (by omega)
  exact (h u hu).symm.trans ((congrArg center he).trans (h v hv))

lemma centerBox.sum_le [NeZero P] {A : Finset ZPoint} (ha : ∀ v ∈ A, centerBox P v)
    (G : RPoint P → ℝ) (hg : ∀ x, 0 ≤ G x) :
    (∑ v ∈ A, G (red P v)) ≤ ∑ x, G x := by
  have h : Set.InjOn (red P) A := fun x hx y hy => (ha x hx).red_inj (ha y hy)
  rw [← sum_image h]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => hg x)

lemma lineRange_pos (P : ℕ) (u : ZPoint) (m : ℕ) (h : m ∈ lineRange P u) :
    0 < m := (mem_Icc.mp (mem_filter.mp h).1).1

lemma rayPoints_centerBox (hv : v ∈ rayPoints T M L (lineRange P)) : centerBox P v := by
  obtain ⟨u,_,m,hm,rfl⟩ := mem_rayPoints.mp hv
  exact (mem_filter.mp hm).2

lemma rayPoints_disjoint {A : Finset ZPoint} (ha : ∀ v ∈ A, prim v ∧ oriented v) :
    Disjoint (A \ rays T M L) (folded (rayPoints T M L (lineRange P))) := by
  refine disjoint_left.mpr ?_
  intro v hv hw
  obtain ⟨hA,hr⟩ := mem_sdiff.mp hv
  rcases mem_folded.mp hw with h|h
  · exact hr (ray_of_prim_mem_rayPoints h (ha v hA).1)
  · exact (ha v hA).2.not_neg (oriented_of_mem_rayPoints (lineRange_pos P) h)

theorem sum_primal_rays [NeZero P] (T : ℝ) (M L : ℕ) {A : Finset ZPoint}
    (ha : ∀ v ∈ A, prim v ∧ oriented v ∧ centerBox P v) (G : RPoint P → ℝ)
    (hg : ∀ x, 0 ≤ G x) (he : ∀ x, G (-x) = G x) :
    (∑ v ∈ A \ rays T M L, G (red P v)) +
      2 * (∑ u ∈ rays T M L, ∑ m ∈ lineRange P u,
        G (scaleP (m:ZMod P) (red P u))) ≤ ∑ x, G x := by
  let S := rayPoints T M L (lineRange P)
  let R := A \ rays T M L
  have hS : ∀ v ∈ S, oriented v := fun _ hv => oriented_of_mem_rayPoints (lineRange_pos P) hv
  have hd : Disjoint R (folded S) :=
    rayPoints_disjoint (fun v hv => ⟨(ha v hv).1,(ha v hv).2.1⟩)
  have hc (v) (hv : v ∈ R ∪ folded S) : centerBox P v := by
    rcases mem_union.mp hv with h|h
    · exact (ha v (mem_sdiff.mp h).1).2.2
    rcases mem_folded.mp h with h|h
    · exact rayPoints_centerBox h
    · simpa only [neg_neg] using (rayPoints_centerBox h).neg
  have h := centerBox.sum_le hc G hg
  have hf (v) : G (red P (-v)) = G (red P v) := by rw [red_neg,he]
  rw [sum_union hd,sum_folded (fun v => G (red P v)) hf hS] at h
  unfold S at h
  rw [sum_rayPoints _ (lineRange_pos P)] at h
  simpa only [timesZ_red] using h

end
end WangSieve

end SourceProjRayPrimal

/- ProjPoisson -/
section SourceProjPoisson

namespace WangSieve.RPoint
open Finset
noncomputable section

variable {P q M L : ℕ} [NeZero P] [NeZero q]
    {W Z : ZMod P → ℝ}

lemma separated_transform (hq : q ∣ P)
    (hW : ∀ a : ZMod P, (∑ x : ZMod P, (W x : ℂ) * ZMod.stdAddChar (x*a)) =
        ((M:ℝ)*tent3 ((M:ℝ)*(a.valMinAbs:ℝ)/P) : ℝ))
    (hZ : ∀ a : ZMod P, (∑ x : ZMod P, (Z x : ℂ) * ZMod.stdAddChar (x*a)) =
        ((L:ℝ)*tent3 ((L:ℝ)*(a.valMinAbs:ℝ)/P) : ℝ)) (x : RPoint q) :
    (∑ v : RPoint P, (W v.1:ℂ)*(Z v.2:ℂ) *
      ZMod.stdAddChar (crossP x (shrink hq v))) =
      (M:ℂ)*L*(dualWeight q M L (center x):ℂ) := by
  let ρ := ZMod.castHom hq (ZMod q)
  let f := fun a => (W a:ℂ)*ZMod.stdAddChar (ρ a * (-x.2))
  let g := fun b => (Z b:ℂ)*ZMod.stdAddChar (ρ b * x.1)
  have e (v : RPoint P) : (W v.1:ℂ)*(Z v.2:ℂ) *
      ZMod.stdAddChar (crossP x (shrink hq v)) = f v.1 * g v.2 := by
    have h : crossP x (shrink hq v) = ρ v.1 * (-x.2) + ρ v.2 * x.1 := by
      unfold crossP shrink ρ
      dsimp
      ring
    rw [h,AddChar.map_add_eq_mul]
    unfold f g
    ring
  simp_rw [e]
  rw [separated_sum f g]
  unfold f g ρ
  rw [lower_period hq hW,lower_period hq hZ,← Window.freq_eq,Window.freq_neg,Window.freq_eq]
  simp only [dualWeight,center,Complex.ofReal_mul]
  ring

/-- Exact symplectic finite Poisson summation with a separable cubic-tent
spectrum. The test function need not be primitive, even, or an eigenfunction. -/
theorem finite_poisson (hq : q ∣ P) (hm : 2 ≤ M) (hl : 2 ≤ L)
    (hW : ∀ a : ZMod P, (∑ x : ZMod P, (W x : ℂ) * ZMod.stdAddChar (x*a)) =
        ((M:ℝ)*tent3 ((M:ℝ)*(a.valMinAbs:ℝ)/P) : ℝ))
    (hZ : ∀ a : ZMod P, (∑ x : ZMod P, (Z x : ℂ) * ZMod.stdAddChar (x*a)) =
        ((L:ℝ)*tent3 ((L:ℝ)*(a.valMinAbs:ℝ)/P) : ℝ)) (F : RPoint q → ℂ) :
    (∑ v : RPoint P, (W v.1:ℂ)*(Z v.2:ℂ)*F (shrink hq v)) =
      ((M:ℂ)*L/q^2) * ∑ w ∈ dualBox q, (dualWeight q M L w:ℂ)*fft F (red q w) := by
  have hr (G : RPoint q → ℂ) :
      (∑ v : RPoint P, (W v.1:ℂ)*(Z v.2:ℂ)*fft G (shrink hq v)) =
        (M:ℂ)*L * ∑ x : RPoint q, (dualWeight q M L (center x):ℂ)*G x := by
    unfold fft
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [← mul_assoc,← separated_transform hq hW hZ,sum_mul]
    refine sum_congr rfl fun v _ => ?_
    ring
  have h := hr (fft F)
  have hz : (q:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  rw [sum_dual_center hm hl]
  field_simp
  simp only [fft_twice] at h
  rw [← h,sum_mul]
  refine sum_congr rfl fun v _ => ?_
  ring

end
end WangSieve.RPoint

end SourceProjPoisson

/- ProjLineDef -/
section SourceProjLineDef

namespace WangSieve

open Finset RPoint
open scoped Classical
noncomputable section

def rayRatio (M L : ℕ) (u : ZPoint) : ℝ :=
  min ((L:ℝ) * |(u.1:ℝ)|) ((M:ℝ) * |(u.2:ℝ)|) / rayLength M L u

def rayIntegral (c : ℝ) : ℝ := 1/2 - 3*c/10 + c^2/10 - c^3/70

def lineMass {P : ℕ} (W Z : ZMod P → ℝ) (u : ZPoint) (e : ℕ) : ℝ :=
  2 * ∑ m ∈ lineRange P u with e ∣ m, W (↑m * ↑u.1) * Z (↑m * ↑u.2)

structure LineWindow {P : ℕ} [NeZero P] (M : ℕ) (W : ZMod P → ℝ) : Prop where
  bounds : ∀ x, 0 ≤ W x ∧ W x ≤ 10
  decay : ∀ x, W x * ((x.valMinAbs : ℝ)^2) ≤ 100 * (M:ℝ)^2
  spectrum : ∀ a : ZMod P, (∑ x : ZMod P, (W x : ℂ) * ZMod.stdAddChar (x*a)) =
        ((M:ℝ)*tent3 ((M:ℝ)*(a.valMinAbs:ℝ)/P) : ℝ)

def LineEstimate : Prop :=
  ∀ {P M L e : ℕ} [NeZero P] {T : ℝ} {W Z : ZMod P → ℝ} {u : ZPoint},
    2 ≤ M → 2 ≤ L → e ∣ P →
    (16 * ((M:ℝ)*L) * max 1 T)^4 ≤ P →
    u ∈ rays T M L → LineWindow M W → LineWindow L Z →
    |lineMass W Z u e - ((M:ℝ)*L / ((e:ℝ)*rayLength M L u)) * rayIntegral (rayRatio M L u)| ≤
      100000 * min 1 ((M:ℝ)*L / ((e:ℝ)*rayLength M L u))

end
end WangSieve

end SourceProjLineDef

/- ProjLineRatio -/
section SourceProjLineRatio

namespace WangSieve
open Finset RPoint
noncomputable section

variable {c x y : ℝ} {P q m e M L : ℕ} {u : ZPoint}

lemma rayRatio_bounds (M L : ℕ) (u : ZPoint) :
    0 ≤ rayRatio M L u ∧ rayRatio M L u ≤ 1 := by
  unfold rayRatio rayLength
  constructor
  · positivity
  · exact div_le_one_of_le₀ ((min_le_left _ _).trans (le_max_left _ _)) (by positivity)

lemma rayIntegral_bounds (hc : 0 ≤ c) (hc' : c ≤ 1) :
    0 ≤ rayIntegral c ∧ rayIntegral c ≤ 1 := by
  have hc₂ := pow_le_one₀ hc hc' (n:=2)
  have hc₃ := pow_le_one₀ hc hc' (n:=3)
  unfold rayIntegral
  constructor <;> linarith only [hc,hc',hc₂,hc₃,pow_nonneg hc 2,pow_nonneg hc 3]

lemma tent3_nonneg (x : ℝ) : 0 ≤ tent3 x := by unfold tent3; positivity

lemma tent3_antitone (hx : 0 ≤ x) (h : x ≤ y) : tent3 y ≤ tent3 x := by
  rw [tent3,tent3,abs_of_nonneg (hx.trans h),abs_of_nonneg hx]
  exact pow_le_pow_left₀ (le_max_left _ _) (max_le_max_left _ (sub_le_sub_left h _)) _

lemma tent3_vanish (h : 1 ≤ x) : tent3 x = 0 := by
  rw [tent3,abs_of_nonneg (zero_le_one.trans h),max_eq_left (sub_nonpos.mpr h)]
  norm_num

@[simp] lemma tent3_zero : tent3 0 = 1 := by norm_num [tent3]

lemma tent3_at (hx : 0 ≤ x) (hx' : x ≤ 1) : tent3 x = (1-x)^3 := by
  rw [tent3,abs_of_nonneg hx,max_eq_right (sub_nonneg.mpr hx')]

lemma dualWeight_nonneg (q M L : ℕ) (u : ZPoint) : 0 ≤ dualWeight q M L u :=
  mul_nonneg (tent3_nonneg _) (tent3_nonneg _)

lemma dualWeight_rayRatio (q M L m : ℕ) (u : ZPoint) (hv : 0 < rayLength M L u) :
    dualWeight q M L (timesZ m u) = tent3 ((m:ℝ)*rayLength M L u/q) *
      tent3 (rayRatio M L u * ((m:ℝ)*rayLength M L u/q)) := by
  have ht (D : ℕ) (n : ℤ) :
      tent3 ((D:ℝ)*((↑(m:ℤ):ℝ)*↑n)/q) = tent3 ((m:ℝ)*(D*|(n:ℝ)|)/q) := by
    rw [Int.cast_natCast,tent3,tent3,abs_div,abs_mul,abs_mul,
      abs_of_nonneg (show (0:ℝ) ≤ D by positivity),abs_of_nonneg (show (0:ℝ) ≤ m by positivity),
      abs_of_nonneg (show (0:ℝ) ≤ q by positivity),abs_of_nonneg (show (0:ℝ) ≤ (m:ℝ)*(D*|(n:ℝ)|)/q by positivity)]
    ring_nf
  simp only [dualWeight,timesZ,Int.cast_mul,ht]
  have he : rayRatio M L u * ((m:ℝ)*rayLength M L u/q) =
      (m:ℝ)*min ((L:ℝ) * |(u.1:ℝ)|) ((M:ℝ) * |(u.2:ℝ)|)/q := by
    unfold rayRatio
    rw [← mul_div_assoc, mul_comm (m:ℝ),← mul_assoc,div_mul_cancel₀ _ hv.ne',mul_comm]
  rw [he,rayLength]
  rcases le_total ((L:ℝ) * |(u.1:ℝ)|) ((M:ℝ) * |(u.2:ℝ)|) with h|h
  · rw [max_eq_right h,min_eq_left h,mul_comm]
  · rw [max_eq_left h,min_eq_right h]

namespace Line

def profile (c x : ℝ) := tent3 x * tent3 (c*x)

lemma profile_nonneg (c x : ℝ) : 0 ≤ profile c x :=
  mul_nonneg (tent3_nonneg _) (tent3_nonneg _)

lemma profile_mono (hc : 0 ≤ c) (hx : 0 ≤ x) (h : x ≤ y) : profile c y ≤ profile c x :=
  mul_le_mul (tent3_antitone hx h)
    (tent3_antitone (mul_nonneg hc hx) (mul_le_mul_of_nonneg_left h hc))
    (tent3_nonneg _) (tent3_nonneg _)

lemma profile_zero (h : 1 ≤ x) (c : ℝ) : profile c x = 0 := by
  rw [profile,tent3_vanish h,zero_mul]

@[simp] lemma profile_at_zero (c : ℝ) : profile c 0 = 1 := by simp [profile]

end Line
end
end WangSieve

end SourceProjLineRatio
