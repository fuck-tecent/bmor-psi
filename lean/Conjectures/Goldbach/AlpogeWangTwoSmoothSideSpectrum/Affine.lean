import Mathlib
import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.TransformLip

/- Affine -/
section SourceAffine

namespace WangSieve

open Finset
open scoped ComplexConjugate

noncomputable section

variable {q : ℕ} [NeZero q]

def symFourier (f : ZMod q → ZMod q → ℂ) (m n : ZMod q) : ℂ :=
  ∑ y : ZMod q, ∑ x : ZMod q,
    f x y * ZMod.stdAddChar (x * n - y * m)

def affine (a : (ZMod q)ˣ) (x y : ZMod q) : ℂ :=
  ∑ u : (ZMod q)ˣ, if ↑u = y then
    ZMod.stdAddChar ((a : ZMod q) * x * (↑(u⁻¹) : ZMod q)) else 0

lemma affine_unit (a u : (ZMod q)ˣ) (x : ZMod q) :
    affine a x ↑u = ZMod.stdAddChar ((a : ZMod q) * x * (↑(u⁻¹) : ZMod q)) := by
  have he (v : (ZMod q)ˣ) : (↑v : ZMod q) = ↑u ↔ v = u :=
    ⟨fun h => Units.ext h, fun h => congrArg Units.val h⟩
  simp [affine, he]

lemma affine_nonunit (a : (ZMod q)ˣ) (x y : ZMod q) (hy : ¬ IsUnit y) :
    affine a x y = 0 := by
  refine sum_eq_zero fun u _ => ite_eq_right ?_
  rintro rfl
  exact hy u.isUnit

lemma affine_scale (a u : (ZMod q)ˣ) (x y : ZMod q) :
    affine a ((u : ZMod q) * x) ((u : ZMod q) * y) = affine a x y := by
  by_cases hy : IsUnit y
  · obtain ⟨v,rfl⟩ := hy
    rw [← Units.val_mul,affine_unit,affine_unit]
    congr 1
    rw [mul_inv_rev,Units.val_mul]
    calc
      _ = (a : ZMod q) * x * (↑(v⁻¹) : ZMod q) * (↑u * (↑(u⁻¹) : ZMod q)) := by ring
      _ = _ := by simp
  · have hn : ¬ IsUnit ((u : ZMod q) * y) := fun h => hy (isUnit_of_mul_isUnit_right h)
    rw [affine_nonunit a x y hy,affine_nonunit a _ _ hn]

lemma affine_fourier (a : (ZMod q)ˣ) (m n : ZMod q) :
    symFourier (affine a) m n = (q : ℂ) * affine a m n := by
  classical
  have hcollapse (y : ZMod q) (hy : IsUnit y) (x : ZMod q) :
      affine a x y * ZMod.stdAddChar (x * n - y * m) =
        ZMod.stdAddChar (x * ((a : ZMod q) * y⁻¹ + n)) * ZMod.stdAddChar (-(y*m)) := by
    obtain ⟨u,rfl⟩ := hy
    rw [affine_unit,ZMod.inv_coe_unit,← AddChar.map_add_eq_mul,← AddChar.map_add_eq_mul]
    congr 1
    ring
  have hcomp (u : (ZMod q)ˣ) :
      (∑ x : ZMod q, affine a x u * ZMod.stdAddChar (x * n - (u : ZMod q) * m)) =
      if (a : ZMod q) * (↑(u⁻¹) : ZMod q) + n = 0 then
        (q : ℂ) * ZMod.stdAddChar (-((u : ZMod q)*m)) else 0 := by
    simp_rw [hcollapse _ u.isUnit, ZMod.inv_coe_unit]
    rw [← Finset.sum_mul, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q)]
    simp only [ZMod.card]
    split_ifs <;> simp
  unfold symFourier
  rw [← Finset.sum_filter_of_ne (fun y (_ : y ∈ univ) h => show IsUnit y from by
    by_contra hn
    simp [affine_nonunit a _ y hn] at h)]
  rw [show (∑ y ∈ univ.filter IsUnit, ∑ x : ZMod q, affine a x y *
      ZMod.stdAddChar (x * n - y * m)) =
      ∑ u : (ZMod q)ˣ, ∑ x : ZMod q, affine a x u *
      ZMod.stdAddChar (x * n - (u : ZMod q) * m) by
    symm
    apply sum_bij (fun (u : (ZMod q)ˣ) _ => (u : ZMod q))
    · exact fun u _ => mem_filter.mpr ⟨mem_univ _,u.isUnit⟩
    · exact fun _ _ _ _ h => Units.ext h
    · intro y hy
      obtain ⟨u,hu⟩ := (mem_filter.mp hy).2
      exact ⟨u,mem_univ _,hu⟩
    · exact fun _ _ => rfl]
  simp_rw [hcomp]
  unfold affine
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv ((Equiv.inv _).trans (Equiv.mulLeft (-a))) _ _ ?_
  intro u
  rw [show ((Equiv.inv _).trans (Equiv.mulLeft (-a))) u = (-a) * u⁻¹ by rfl]
  simp only [Units.val_mul,Units.val_neg]
  have he : (a : ZMod q) * (↑(u⁻¹) : ZMod q) + n = 0 ↔
      -(a : ZMod q) * (↑(u⁻¹) : ZMod q) = n := by
    rw [neg_mul]
    exact ⟨fun h => neg_eq_of_add_eq_zero_right h, fun h => by rw [← h,add_neg_cancel]⟩
  simp only [he]
  split_ifs
  · congr 2
    rw [mul_inv_rev, inv_inv, Units.val_mul, inv_neg, Units.val_neg]
    calc
      _ = -((u : ZMod q)*m) * ((a : ZMod q) * (↑(a⁻¹) : ZMod q)) := by simp
      _ = _ := by ring
  · simp

end

end WangSieve

end SourceAffine

/- Projective -/
section SourceProjective

namespace WangSieve

open Finset
open scoped ComplexConjugate

noncomputable section

variable {q : ℕ} [NeZero q]

def unitSum (c : (ZMod q)ˣ → ℂ) (x y : ZMod q) : ℂ :=
  ∑ a, c a * affine a x y

def IsNew (F : ZMod q → ZMod q → ℂ) : Prop :=
  (∀ (u : (ZMod q)ˣ) (x y : ZMod q), F (↑u * x) (↑u * y) = F x y) ∧
  (∀ x y : ZMod q, F x y ≠ 0 → ∃ r s : ZMod q, x*r + y*s = 1) ∧
  ∀ m n : ZMod q, symFourier F m n = (q : ℂ) * F m n

def projSq (F : ZMod q → ZMod q → ℂ) : ℝ :=
  (∑ y, ∑ x, ‖F x y‖ ^ 2) / ((q : ℝ) * q.totient)

lemma unitSum_nonunit (c : (ZMod q)ˣ → ℂ) (x y : ZMod q) (hy : ¬ IsUnit y) :
    unitSum c x y = 0 := by
  simp [unitSum,affine_nonunit _ _ _ hy]

lemma unitSum_new (c : (ZMod q)ˣ → ℂ) : IsNew (unitSum c) := by
  refine ⟨?_,?_,?_⟩
  · intro u x y
    simp [unitSum,affine_scale]
  · intro x y h
    have hy : IsUnit y := by
      by_contra h'
      exact h (unitSum_nonunit c _ _ h')
    obtain ⟨u,rfl⟩ := hy
    exact ⟨0,↑(u⁻¹),by simp⟩
  · intro m n
    unfold unitSum symFourier
    simp_rw [Finset.sum_mul]
    rw [Finset.mul_sum]
    conv_lhs =>
      arg 2
      ext y
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun a _ => ?_
    simp_rw [mul_assoc, ← Finset.mul_sum]
    change c a * symFourier (affine a) m n = _
    rw [affine_fourier,mul_left_comm]

lemma unitChar_orth (u a b : (ZMod q)ˣ) :
    (∑ x : ZMod q, affine a x u * conj (affine b x u)) =
      if b = a then (q : ℂ) else 0 := by
  have he : (↑a - ↑b : ZMod q) * (↑(u⁻¹) : ZMod q) = 0 ↔ b = a := by
    constructor
    · intro h
      have h' := congrArg (· * (u : ZMod q)) h
      rw [mul_assoc,Units.inv_mul, mul_one,zero_mul] at h'
      exact Units.ext (sub_eq_zero.mp h').symm
    · rintro rfl
      simp
  simp_rw [affine_unit, ← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul,
    show ∀ x : ZMod q, (↑a * x * ↑(u⁻¹) + -(↑b * x * ↑(u⁻¹)) : ZMod q) =
      x * ((↑a - ↑b) * ↑(u⁻¹)) from fun _ => by ring]
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q)]
  simp [ZMod.card,he,apply_ite Nat.cast]

lemma unitSum_parseval (c : (ZMod q)ˣ → ℂ) (u : (ZMod q)ˣ) :
    (∑ x : ZMod q, ‖unitSum c x u‖ ^ 2) = (q : ℝ) * ∑ a, ‖c a‖^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast,
    Complex.sq_norm, ← Complex.mul_conj]
  unfold unitSum
  simp only [map_sum,map_mul,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  have hsplit (b : (ZMod q)ˣ) :
      (∑ x : ZMod q, c b * affine b x u * (conj (c a) * conj (affine a x u))) =
        c b * conj (c a) * (if a = b then (q : ℂ) else 0) := by
    rw [← unitChar_orth u,Finset.mul_sum]
    exact sum_congr rfl fun _ _ => by ring

  simp_rw [hsplit]
  simp [mul_ite]
  ring

lemma projSq_unitSum (c : (ZMod q)ˣ → ℂ) :
    projSq (unitSum c) = ∑ a, ‖c a‖ ^ 2 := by
  classical
  unfold projSq
  rw [← Finset.sum_filter_of_ne (fun y (_ : y ∈ univ) h => show IsUnit y from by
    by_contra hn
    simp [unitSum_nonunit c _ y hn] at h)]
  rw [show (∑ y ∈ univ.filter IsUnit, ∑ x : ZMod q, ‖unitSum c x y‖ ^ 2) =
      ∑ u : (ZMod q)ˣ, ∑ x : ZMod q, ‖unitSum c x u‖ ^ 2 by
    symm
    apply sum_bij (fun (u : (ZMod q)ˣ) _ => (u : ZMod q))
    · exact fun u _ => mem_filter.mpr ⟨mem_univ _,u.isUnit⟩
    · exact fun _ _ _ _ h => Units.ext h
    · intro y hy
      obtain ⟨u,hu⟩ := (mem_filter.mp hy).2
      exact ⟨u,mem_univ _,hu⟩
    · exact fun _ _ => rfl]
  simp_rw [unitSum_parseval]
  rw [Finset.sum_const,card_univ,ZMod.card_units_eq_totient,nsmul_eq_mul]
  have hp := NeZero.pos q
  have ht := Nat.totient_pos.mpr hp
  rw [div_eq_iff (by positivity)]
  ring

lemma affine_rat (a : (ZMod q)ˣ) (x : ℚ) :
    affine a (x.num : ZMod q) (x.den : ZMod q) =
      if x.den.Coprime q then phase q a x else 0 := by
  by_cases h : x.den.Coprime q
  · let u := ZMod.unitOfCoprime x.den h
    change affine a _ u = _
    rw [affine_unit,ite_eq_left h]
    unfold phase
    rw [show (x.den : ZMod q) = (u : ZMod q) by rfl,ZMod.inv_coe_unit]
  · rw [ite_eq_right h]
    exact affine_nonunit a _ _ (mt (ZMod.isUnit_iff_coprime _ _).mp h)

end

end WangSieve

end SourceProjective

/- ProjDual -/
section SourceProjDual

namespace WangSieve

open Finset
open scoped ComplexConjugate

noncomputable section

def ProjectiveSieve : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ Q M L : ℕ, 1 ≤ Q → 1 ≤ M → 1 ≤ L →
    ∀ (A : Finset ℚ) (F : (i : ℕ) → ZMod (i+1) → ZMod (i+1) → ℂ),
    (∀ x ∈ A, x.num.natAbs ≤ M ∧ x.den ≤ L) →
    (∀ i ∈ range Q, IsNew (F i)) →
    (∑ x ∈ A, ‖∑ i ∈ range Q, F i (x.num : ZMod (i+1)) (x.den : ZMod (i+1))‖^2) ≤
      C * ((Q:ℝ) * M * L)^ε * ((Q:ℝ)^2 + (M:ℝ)*L) * ∑ i ∈ range Q, projSq (F i)

lemma dual_row (A : Finset ℚ) (b : ℚ → ℂ) (q : ℕ) [NeZero q] :
    (∑ x ∈ A, b x * unitSum (fun t => conj (transform A b q t)) (x.num : ZMod q)
      (x.den : ZMod q)) = ((∑ t : (ZMod q)ˣ, ‖transform A b q t‖ ^ 2 : ℝ) : ℂ) := by
  unfold unitSum
  simp_rw [mul_sum]
  rw [sum_comm, Complex.ofReal_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [Complex.sq_norm,Complex.normSq_eq_conj_mul_self]
  conv_rhs =>
    arg 2
    unfold transform
    rw [sum_filter]
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [affine_rat]
  split_ifs <;> ring

lemma energy_of_dual_bound {A : Finset ℚ} (b G : ℚ → ℂ) {S D : ℝ}
    (hD : 0 ≤ D) (hs : 0 ≤ S) (he : ∑ x ∈ A, b x * G x = (S : ℂ))
    (hbound : (∑ x ∈ A, ‖G x‖^2) ≤ D * S) : S ≤ D * ∑ x ∈ A, ‖b x‖^2 := by
  have hn : S ≤ ∑ x ∈ A, ‖b x‖ * ‖G x‖ := by
    have h := norm_sum_le A (fun x => b x * G x)
    rw [he, Complex.norm_real, Real.norm_eq_abs,abs_of_nonneg hs] at h
    simpa only [norm_mul] using h
  have hsquare : S^2 ≤ (D * ∑ x ∈ A, ‖b x‖^2) * S := calc
    _ ≤ (∑ x ∈ A, ‖b x‖ * ‖G x‖)^2 := pow_le_pow_left₀ hs hn _
    _ ≤ (∑ x ∈ A, ‖b x‖^2) * ∑ x ∈ A, ‖G x‖^2 :=
      Finset.sum_mul_sq_le_sq_mul_sq A _ _
    _ ≤ (∑ x ∈ A, ‖b x‖^2) * (D * S) := mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = _ := by ring
  by_cases hpos : 0 < S
  · rw [sq] at hsquare
    exact le_of_mul_le_mul_right hsquare hpos
  have hnon : 0 ≤ ∑ x ∈ A, ‖b x‖^2 := by positivity
  have hz : S = 0 := le_antisymm (not_lt.mp hpos) hs
  rw [hz]
  exact mul_nonneg hD hnon

theorem rationalSieve_of_projective (h : ProjectiveSieve) : RationalSieve := by
  intro ε hε
  obtain ⟨C,hC,H⟩ := h ε hε
  refine ⟨C,hC,?_⟩
  intro Q M L hQ hM hL A b hA
  let F := fun i : ℕ => unitSum (fun t => conj (transform A b (i+1) t))
  have hi := H Q M L hQ hM hL A F hA (fun i _ => unitSum_new _)
  have hF (i : ℕ) : projSq (F i) = ∑ t : (ZMod (i+1))ˣ, ‖transform A b (i+1) t‖^2 := by
    simp [F,projSq_unitSum]
  simp_rw [hF] at hi
  refine energy_of_dual_bound b (fun x => ∑ i ∈ range Q, F i x.num x.den) (by positivity) (by positivity) ?_ hi
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm, Complex.ofReal_sum]
  exact sum_congr rfl fun i _ => dual_row A b (i+1)

end

end WangSieve

end SourceProjDual

/- ProjVec -/
section SourceProjVec

namespace WangSieve

noncomputable section

abbrev RPoint (q : ℕ) := ZMod q × ZMod q

namespace RPoint

variable {q d e : ℕ}

def crossP (v w : RPoint q) : ZMod q := v.1 * w.2 - v.2 * w.1

def scaleP (a : ZMod q) (v : RPoint q) : RPoint q := (a * v.1, a * v.2)

def Primitive (v : RPoint q) : Prop := IsCoprime v.1 v.2

def shrink (h : d ∣ q) (v : RPoint q) : RPoint d :=
  (ZMod.castHom h (ZMod d) v.1, ZMod.castHom h (ZMod d) v.2)

@[simp] lemma shrink_self (v : RPoint q) : shrink (dvd_refl q) v = v := by
  simp [shrink,ZMod.castHom_self]

lemma shrink_comp (h : d ∣ q) (k : e ∣ d) (v : RPoint q) :
    shrink k (shrink h v) = shrink (dvd_trans k h) v := by
  simp only [shrink, ← RingHom.comp_apply, ZMod.castHom_comp]

lemma shrink_add (h : d ∣ q) (v w : RPoint q) :
    shrink h (v + w) = shrink h v + shrink h w := by simp [shrink,-ZMod.castHom_apply]

lemma shrink_scaleP (h : d ∣ q) (a : ZMod q) (v : RPoint q) :
    shrink h (scaleP a v) = scaleP (ZMod.castHom h (ZMod d) a) (shrink h v) := by
  simp [shrink,scaleP,-ZMod.castHom_apply]

lemma shrink_crossP (h : d ∣ q) (v w : RPoint q) :
    crossP (shrink h v) (shrink h w) = ZMod.castHom h (ZMod d) (crossP v w) := by
  simp [shrink,crossP,-ZMod.castHom_apply]

lemma shrink_surjective (h : d ∣ q) : Function.Surjective (shrink h) := by
  rintro ⟨x,y⟩
  obtain ⟨a,ha⟩ := ZMod.castHom_surjective h x
  obtain ⟨b,hb⟩ := ZMod.castHom_surjective h y
  exact ⟨(a,b), Prod.ext ha hb⟩

lemma Primitive.reduce {v : RPoint q} (hv : Primitive v) (h : d ∣ q) :
    Primitive (RPoint.shrink h v) :=
  IsCoprime.map hv (ZMod.castHom h (ZMod d))

@[simp] lemma scaleP_one (v : RPoint q) : scaleP 1 v = v := by simp [scaleP]

lemma scaleP_mul (a b : ZMod q) (v : RPoint q) :
    scaleP (a * b) v = scaleP a (scaleP b v) := by simp [scaleP,mul_assoc]

lemma crossP_scaleP_left (a : ZMod q) (v w : RPoint q) :
    crossP (scaleP a v) w = a * crossP v w := by unfold scaleP crossP; dsimp; ring

lemma crossP_scaleP_right (a : ZMod q) (v w : RPoint q) :
    crossP v (scaleP a w) = a * crossP v w := by unfold scaleP crossP; dsimp; ring

lemma crossP_add_left (u v w : RPoint q) :
    crossP (u + v) w = crossP u w + crossP v w := by simp [crossP]; ring

lemma crossP_swap (v w : RPoint q) : crossP v w = -crossP w v := by unfold crossP; ring

@[simp] lemma crossP_self (v : RPoint q) : crossP v v = 0 := by unfold crossP; ring

lemma Primitive.scalar_inj {v : RPoint q} (hv : Primitive v) :
    Function.Injective (fun a : ZMod q => scaleP a v) := by
  obtain ⟨r,s,h⟩ := hv
  intro a b hab
  have ha : a * v.1 = b * v.1 := congrArg Prod.fst hab
  have hb : a * v.2 = b * v.2 := congrArg Prod.snd hab
  calc
    a = r * (a * v.1) + s * (a * v.2) := by linear_combination -a * h
    _ = _ := by rw [ha,hb]; linear_combination b * h

lemma Primitive.of_scaleP {v : RPoint q} {a : ZMod q} (hv : Primitive (scaleP a v)) :
    IsUnit a ∧ Primitive v := by
  obtain ⟨r,s,h⟩ := hv
  simp only [scaleP] at h
  exact ⟨IsUnit.of_mul_eq_one (r * v.1 + s * v.2) (by linear_combination h),
    ⟨r * a,s * a,by linear_combination h⟩⟩

lemma primitive_scaleP_iff (u : (ZMod q)ˣ) (v : RPoint q) :
    Primitive (scaleP ↑u v) ↔ Primitive v := by
  refine ⟨fun h => h.of_scaleP.2,fun h => ?_⟩
  have hh : Primitive (scaleP (↑(u⁻¹) : ZMod q) (scaleP ↑u v)) := by
    rw [← scaleP_mul,Units.inv_mul,scaleP_one]
    exact h
  exact hh.of_scaleP.2

lemma Primitive.crossP_zero_iff {v w : RPoint q} (hv : Primitive v) (hw : Primitive w) :
    crossP v w = 0 ↔ ∃ u : (ZMod q)ˣ, scaleP ↑u v = w := by
  constructor
  · intro h
    obtain ⟨r,s,hr⟩ := hv
    let a := r*w.1+s*w.2
    have he : scaleP a v = w := by
      unfold crossP at h
      apply Prod.ext
      · simp only [scaleP,a]; linear_combination w.1 * hr + s * h
      · simp only [scaleP,a]; linear_combination w.2 * hr - r * h
    have ha := Primitive.of_scaleP (show Primitive (scaleP a v) by rw [he]; exact hw)
    exact ⟨ha.1.unit, by rw [ha.1.unit_spec,he]⟩
  · rintro ⟨u,rfl⟩
    simp [crossP_scaleP_right]

lemma primitive_natCast_iff (a b q : ℕ) :
    Primitive ((a : ZMod q),(b : ZMod q)) ↔ (a.gcd b).Coprime q := by
  rw [← ZMod.isUnit_iff_coprime]
  constructor
  · intro h
    obtain ⟨x,hx⟩ := Nat.gcd_dvd_left a b
    obtain ⟨y,hy⟩ := Nat.gcd_dvd_right a b
    have he : scaleP ((a.gcd b : ℕ) : ZMod q) (x,y) = ((a : ZMod q),(b : ZMod q)) := by
      simp [scaleP, ← Nat.cast_mul, ← hx, ← hy]
    rw [← he] at h
    exact h.of_scaleP.1
  · intro h
    refine ⟨(↑(h.unit⁻¹) : ZMod q) * (a.gcdA b : ℤ), (↑(h.unit⁻¹) : ZMod q) * (a.gcdB b : ℤ), ?_⟩
    have he := congrArg (Int.cast : ℤ → ZMod q) (Nat.gcd_eq_gcd_ab a b)
    push_cast at he
    dsimp
    calc
      _ = (↑(h.unit⁻¹) : ZMod q) * (↑a * ↑(a.gcdA b) + ↑b * ↑(a.gcdB b)) := by ring
      _ = _ := by rw [← he]; exact Units.inv_mul h.unit

def scalePerm (u : (ZMod q)ˣ) : Equiv.Perm (RPoint q) where
  toFun := scaleP ↑u
  invFun := scaleP ↑(u⁻¹)
  left_inv x := by simp [← scaleP_mul]
  right_inv x := by simp [← scaleP_mul]

def eOne (q : ℕ) : RPoint q := (1,0)

lemma primitive_eOne (q : ℕ) : Primitive (eOne q) := ⟨1,0,by simp [eOne]⟩

lemma Primitive.lift [NeZero q] [NeZero d] {v : RPoint d} (hv : Primitive v) (h : d ∣ q) :
    ∃ w : RPoint q, Primitive w ∧ shrink h w = v := by
  let a := v.1.val
  let b := v.2.val
  have he : ((a : ZMod d), (b : ZMod d)) = v := by simp [a,b]
  rw [← he,primitive_natCast_iff] at hv
  by_cases hz : a.gcd b = 0
  · rw [hz, Nat.coprime_zero_left] at hv
    subst d
    exact ⟨eOne q,primitive_eOne q,Subsingleton.elim _ _⟩
  have hg := Nat.coprime_div_gcd_div_gcd (Nat.pos_of_ne_zero hz)
  let u := ZMod.unitOfCoprime _ hv
  obtain ⟨u',hu'⟩ := ZMod.unitsMap_surjective h u
  refine ⟨scaleP ↑u' ((↑(a / a.gcd b) : ZMod q), (↑(b / a.gcd b) : ZMod q)), ?_, ?_⟩
  · rw [primitive_scaleP_iff,primitive_natCast_iff,hg.gcd_eq_one]
    exact Nat.coprime_one_left _
  · rw [shrink_scaleP]
    have hu : ZMod.castHom h (ZMod d) (u' : ZMod q) = ↑(a.gcd b) :=
      congrArg Units.val hu'
    rw [hu]
    have h1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
    have h2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
    simpa [scaleP,shrink,-ZMod.castHom_apply,← Nat.cast_mul,h1,h2] using he

def basisPerm (v : RPoint q) (r s : ZMod q) (h : r*v.1 + s*v.2 = 1) :
    Equiv.Perm (RPoint q) where
  toFun w := (v.1*w.1-s*w.2, v.2*w.1+r*w.2)
  invFun w := (r*w.1+s*w.2, -v.2*w.1+v.1*w.2)
  left_inv w := by
    apply Prod.ext <;> dsimp
    · linear_combination w.1 * h
    · linear_combination w.2 * h
  right_inv w := by
    apply Prod.ext <;> dsimp
    · linear_combination w.1 * h
    · linear_combination w.2 * h

lemma primitive_basisPerm_iff (v : RPoint q) (r s : ZMod q) (h : r*v.1 + s*v.2 = 1)
    (w : RPoint q) : Primitive (basisPerm v r s h w) ↔ Primitive w := by
  constructor
  · rintro ⟨a,b,ha⟩
    simp only [basisPerm,Equiv.coe_fn_mk] at ha
    exact ⟨a*v.1+b*v.2,-a*s+b*r, by linear_combination ha⟩
  · rintro ⟨a,b,ha⟩
    refine ⟨a*r-b*v.2,a*s+b*v.1, ?_⟩
    simp only [basisPerm,Equiv.coe_fn_mk]
    linear_combination ha + (a*w.1 + b*w.2) * h

lemma shrink_basisPerm (k : d ∣ q) (v : RPoint q) (r s : ZMod q)
    (h : r*v.1 + s*v.2 = 1) (w : RPoint q) :
    shrink k (basisPerm v r s h w) =
      basisPerm (shrink k v) (ZMod.castHom k (ZMod d) r) (ZMod.castHom k (ZMod d) s)
        (by simpa [shrink,-ZMod.castHom_apply] using congrArg (ZMod.castHom k (ZMod d)) h)
        (shrink k w) := by
  simp [shrink,basisPerm,-ZMod.castHom_apply]

lemma primitive_fiberPerm [NeZero q] [NeZero d] (k : d ∣ q)
    {v : RPoint d} (hv : Primitive v) :
    ∃ σ : Equiv.Perm (RPoint q), (∀ w, Primitive (σ w) ↔ Primitive w) ∧
      ∀ w, shrink k (σ w) = v ↔ shrink k w = eOne d := by
  obtain ⟨u,⟨r,s,h⟩,rfl⟩ := hv.lift k
  refine ⟨basisPerm u r s h,primitive_basisPerm_iff u r s h,?_⟩
  intro w
  rw [shrink_basisPerm]
  let τ := basisPerm (shrink k u) (ZMod.castHom k (ZMod d) r) (ZMod.castHom k (ZMod d) s)
      (by simpa [shrink,-ZMod.castHom_apply] using congrArg (ZMod.castHom k (ZMod d)) h)
  have hτ : τ (eOne d) = shrink k u := by simp [τ,basisPerm,eOne]
  exact ⟨fun hh => τ.injective (hh.trans hτ.symm), fun hh => hh.symm ▸ hτ⟩

end RPoint

end

end WangSieve

end SourceProjVec
