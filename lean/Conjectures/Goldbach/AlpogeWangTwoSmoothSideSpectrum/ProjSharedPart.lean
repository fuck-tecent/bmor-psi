import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.ProjDualLine
import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.ProjRays
import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.ProjRamUnit

/- ProjSharedPart -/
section SourceProjSharedPart

namespace WangSieve

open Finset RPoint
open scoped Classical
noncomputable section

variable {g a h n x y : ℕ}

/-- The complementary factor is the largest divisor of g coprime to a. -/
theorem good_part_exists (hg : 0 < g) (ha : a ∣ g) : ∃ h, GoodPart g a h := by
  let S := cleanDivs g a
  have hs : S.Nonempty := by
    exact ⟨1, mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd _,hg.ne'⟩,Nat.coprime_one_left a⟩⟩
  let l := S.max' hs
  have hmem : l ∈ S := S.max'_mem hs
  have hl := Nat.pos_of_mem_divisors (mem_filter.mp hmem).1
  have hlg := (Nat.mem_divisors.mp (mem_filter.mp hmem).1).1
  have hla : l.Coprime a := (mem_filter.mp hmem).2
  let h := g/l
  have hhl : h*l = g := Nat.div_mul_cancel hlg
  have hhg : h ∣ g := Nat.div_dvd_of_dvd hlg
  have hh := Nat.pos_of_dvd_of_pos hhg hg
  have hpres (n : ℕ) (hc : a.Coprime n) : h.Coprime n := by
    refine Nat.coprime_of_dvd fun p hp hph hpn => ?_
    have hpc : p.Coprime a := (hc.symm.of_dvd_left hpn)
    have hpg : p*l ∣ g := hhl ▸ Nat.mul_dvd_mul_right hph l
    have hmax : p*l ≤ l := Finset.le_max' S _
      (mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hpg,hg.ne'⟩,hpc.mul_left hla⟩)
    exact (not_lt_of_ge hmax) (lt_mul_of_one_lt_left hl hp.one_lt)
  refine ⟨h,hh,hhg,hla.symm.dvd_of_dvd_mul_right (hhl.symm ▸ ha),?_,hpres⟩
  have he : g/h = l := Nat.div_eq_of_eq_mul_right hh hhl.symm
  exact he.symm ▸ hpres l hla.symm

theorem good_sharedPart (hg : 0 < g) (ha : a ∣ g) : GoodPart g a (sharedPart g a) := by
  have hh := good_part_exists hg ha
  rw [sharedPart,dite_eq_left hh]
  exact Classical.choose_spec hh

namespace DualMath

lemma sharedLevel_eq (hg : 0 < g) (ha : a ∣ g) : sharedPart g a * sharedLevel g a = g :=
  Nat.mul_div_cancel' (good_sharedPart hg ha).2.1

lemma sharedLine_eq (hg : 0 < g) (ha : a ∣ g) :
    sharedLine g a * sharedLevel g a = g/a := by
  obtain ⟨_,_,hah,_,_⟩ := good_sharedPart hg ha
  have hap := Nat.pos_of_dvd_of_pos ha hg
  apply Nat.eq_of_mul_eq_mul_left hap
  rw [Nat.mul_div_cancel' ha,← mul_assoc,sharedLine,Nat.mul_div_cancel' hah,sharedLevel_eq hg ha]

lemma sharedLevel_pos (hg : 0 < g) (ha : a ∣ g) : 0 < sharedLevel g a :=
  Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd (good_sharedPart hg ha).2.1) hg

lemma sharedLine_pos (hg : 0 < g) (ha : a ∣ g) : 0 < sharedLine g a :=
  Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd (good_sharedPart hg ha).2.2.1) (NeZero.pos _)

lemma sharedCoprime (hg : 0 < g) (ha : a ∣ g) (hc : a.Coprime n) :
    (sharedPart g a).Coprime (sharedLevel g a*n) :=
  (good_sharedPart hg ha).2.2.2.1.mul_right ((good_sharedPart hg ha).2.2.2.2 _ hc)

end DualMath

end
end WangSieve

end SourceProjSharedPart

/- ProjSliceCRT -/
section SourceProjSliceCRT

namespace WangSieve.RPoint

open Finset
open scoped Classical ComplexConjugate
noncomputable section

variable {h m k j : ℕ} [NeZero h] [NeZero m]

lemma split_scalar (hc : h.Coprime m) (a : ZMod (h*m)) :
    ZMod.chineseRemainder hc a =
      (ZMod.castHom (dvd_mul_right h m) (ZMod h) a,
       ZMod.castHom (dvd_mul_left m h) (ZMod m) a) := by
  rw [← ZMod.natCast_zmod_val a,map_natCast,map_natCast,map_natCast]
  rfl

lemma split_scalar_join (hc : h.Coprime m) (x : ZMod h) (y : ZMod m) :
    ZMod.castHom (dvd_mul_right h m) (ZMod h) ((ZMod.chineseRemainder hc).symm (x,y)) = x ∧
    ZMod.castHom (dvd_mul_left m h) (ZMod m) ((ZMod.chineseRemainder hc).symm (x,y)) = y :=
  Prod.mk.inj ((split_scalar hc _).symm.trans ((ZMod.chineseRemainder hc).apply_symm_apply (x,y)))

lemma shrink_join_left (hc : h.Coprime m) (x : RPoint h) (y : RPoint m) :
    shrink (dvd_mul_right h m) (join h m x y) = x := by
  unfold join
  rw [dite_eq_left hc]
  exact Prod.ext (split_scalar_join hc _ _).1 (split_scalar_join hc _ _).1

lemma shrink_join_right (hc : h.Coprime m) (x : RPoint h) (y : RPoint m) :
    shrink (dvd_mul_left m h) (join h m x y) = y := by
  unfold join
  rw [dite_eq_left hc]
  exact Prod.ext (split_scalar_join hc _ _).2 (split_scalar_join hc _ _).2

lemma join_shrink (hc : h.Coprime m) (v : RPoint (h*m)) :
    join h m (shrink (dvd_mul_right h m) v) (shrink (dvd_mul_left m h) v) = v := by
  unfold join
  rw [dite_eq_left hc]
  have he (a : ZMod (h*m)) :
      (ZMod.chineseRemainder hc).symm
        (ZMod.castHom (dvd_mul_right h m) (ZMod h) a,
         ZMod.castHom (dvd_mul_left m h) (ZMod m) a) = a := by
    rw [← split_scalar hc, RingEquiv.symm_apply_apply]
  exact Prod.ext (he v.1) (he v.2)

lemma crt_ext (hc : h.Coprime m) {v w : RPoint (h*m)}
    (hl : shrink (dvd_mul_right h m) v = shrink (dvd_mul_right h m) w)
    (hr : shrink (dvd_mul_left m h) v = shrink (dvd_mul_left m h) w) : v = w := by
  calc
    _ = _ := (join_shrink hc v).symm
    _ = _ := by rw [hl,hr,join_shrink hc]

lemma shrink_join [NeZero j] [NeZero k] (hc : h.Coprime m) (hj : j ∣ h) (hk : k ∣ m)
    (x : RPoint h) (y : RPoint m) :
    shrink (Nat.mul_dvd_mul hj hk) (join h m x y) =
      join j k (shrink hj x) (shrink hk y) := by
  have hjk := hc.of_dvd hj hk
  apply crt_ext hjk
  · rw [shrink_join_left hjk,shrink_comp,← shrink_comp (dvd_mul_right h m) hj,shrink_join_left hc]
  · rw [shrink_join_right hjk,shrink_comp,← shrink_comp (dvd_mul_left m h) hk,shrink_join_right hc]

def splitEquiv (hc : h.Coprime m) : RPoint (h*m) ≃ RPoint h × RPoint m where
  toFun v := (shrink (dvd_mul_right h m) v,shrink (dvd_mul_left m h) v)
  invFun p := join h m p.1 p.2
  left_inv := join_shrink hc
  right_inv _ := Prod.ext (shrink_join_left hc _ _) (shrink_join_right hc _ _)

lemma sum_join {A : Type*} [AddCommMonoid A] (hc : h.Coprime m)
    (F : RPoint (h*m) → A) :
    ∑ v, F v = ∑ x : RPoint h, ∑ y : RPoint m, F (join h m x y) := by
  calc
    _ = ∑ p : RPoint h × RPoint m, F (join h m p.1 p.2) :=
      Fintype.sum_equiv (splitEquiv hc) _ _ (fun v => congrArg F (join_shrink hc v).symm)
    _ = _ := Fintype.sum_prod_type _

lemma primitive_join_iff (hc : h.Coprime m) (x : RPoint h) (y : RPoint m) :
    Primitive (join h m x y) ↔ Primitive x ∧ Primitive y := by
  constructor
  · intro hv
    have hl := hv.reduce (dvd_mul_right h m)
    have hr := hv.reduce (dvd_mul_left m h)
    rw [shrink_join_left hc] at hl
    rw [shrink_join_right hc] at hr
    exact ⟨hl,hr⟩
  · rintro ⟨hx,hy⟩
    refine primitive_of_joint (dvd_mul_right h m) (dvd_mul_left m h) (dvd_refl _) ?_ ?_
    · rwa [shrink_join_left hc]
    · rwa [shrink_join_right hc]

lemma mass_join (hc : h.Coprime m) : mass (h*m) = mass h * mass m := by
  rw [mass_def,mass_def,mass_def, sum_join hc, Finset.sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun y _ => ?_
  by_cases hx : Primitive x <;> simp [primitive_join_iff hc,hx]

lemma pavg_join (hc : h.Coprime m) (F : RPoint (h*m) → ℂ) :
    pavg F = pavg (fun x : RPoint h => pavg (slice F x)) := by
  unfold pavg
  rw [sum_join hc,mass_join hc,Complex.ofReal_mul,mul_comm (mass h:ℂ),← div_div,Finset.sum_div]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : Primitive x <;> simp [cutoff,slice,primitive_join_iff hc,hx]

lemma arc_crt (hc : h.Coprime m) (v x : RPoint (h*m)) :
    arc v x =
      arc (shrink (dvd_mul_right h m) v) (shrink (dvd_mul_right h m) x) *
      arc (shrink (dvd_mul_left m h) v) (shrink (dvd_mul_left m h) x) := by
  have he (a : ZMod (h*m)) :
      a = 0 ↔ ZMod.castHom (dvd_mul_right h m) (ZMod h) a = 0 ∧
              ZMod.castHom (dvd_mul_left m h) (ZMod m) a = 0 := by
    rw [← (ZMod.chineseRemainder hc).injective.eq_iff,map_zero,split_scalar hc,Prod.ext_iff]
    rfl
  unfold arc
  rw [shrink_crossP,shrink_crossP,psi_mul hc,Complex.ofReal_mul]
  simp only [he (crossP v x)]
  split_ifs <;> simp_all

end
end WangSieve.RPoint

end SourceProjSliceCRT

/- ProjSliceNew -/
section SourceProjSliceNew

namespace WangSieve
open Finset RPoint
open scoped Classical ComplexConjugate
noncomputable section

namespace RPoint

variable {h m : ℕ} [NeZero h] [NeZero m] {F : RPoint (h*m) → ℂ}

lemma Layer.slice_layer (hf : Layer F) (hc : h.Coprime m) (x : RPoint h) :
    Layer (slice F x) := by
  constructor
  · intro a v
    have hu : IsUnit ((1:ZMod h),(a:ZMod m)) := Prod.isUnit_iff.mpr ⟨isUnit_one,a.isUnit⟩
    obtain ⟨w,hw⟩ := hu.map (ZMod.chineseRemainder hc).symm
    have hw₁ := (split_scalar_join hc 1 (a:ZMod m)).1
    have hw₂ := (split_scalar_join hc 1 (a:ZMod m)).2
    rw [← hw] at hw₁ hw₂
    have he : join h m x (scaleP (a:ZMod m) v) = scaleP (w:ZMod (h*m)) (join h m x v) := by
      apply crt_ext hc
      · rw [shrink_join_left hc,shrink_scaleP,shrink_join_left hc,hw₁,scaleP_one]
      · rw [shrink_join_right hc,shrink_scaleP,shrink_join_right hc,hw₂]
    unfold slice
    rw [he,hf.invariant]
  · intro y hy
    exact ((primitive_join_iff hc x y).mp (hf.support _ hy)).2

lemma Top.slice_orth (hf : Top F) (hc : h.Coprime m) (x : RPoint h)
    (d : ℕ) (k : d ∣ m) (hne : ¬ m ∣ d) (G : RPoint d → ℂ) :
    (∑ v : RPoint m, slice F x v * G (shrink k v)) = 0 := by
  let : NeZero d := ⟨(Nat.pos_of_dvd_of_pos k (NeZero.pos m)).ne'⟩
  let K (w : RPoint (h*d)) :=
    if shrink (dvd_mul_right h d) w = x then G (shrink (dvd_mul_left d h) w) else 0
  have hn : ¬ h*m ∣ h*d := fun ha => hne ((Nat.mul_dvd_mul_iff_left (NeZero.pos h)).mp ha)
  have hs := hf.sum_orth (dvd_refl _) (Nat.mul_dvd_mul_left h k) hn K
  have he (y : RPoint h) (v : RPoint m) :
      K (shrink (Nat.mul_dvd_mul_left h k) (join h m y v)) =
        if y = x then G (shrink k v) else 0 := by
    unfold K
    rw [shrink_join hc (dvd_refl h) k, shrink_self, shrink_join_left (hc.of_dvd_right k),
      shrink_join_right (hc.of_dvd_right k)]
  rw [sum_join hc] at hs
  simp only [shrink_self,he] at hs
  rw [Finset.sum_eq_single x] at hs
  · simpa only [ite_true,slice] using hs
  · intro y _ hy
    simp [hy]
  · simp

end RPoint

theorem slice_new : SliceNew := by
  intro h m _ _ hc F hf x
  have hL := hf.toLayer.slice_layer hc x
  apply hL.top_of_orth
  intro d k hn G
  rw [hL.pavg_mul,hf.slice_orth hc x d k hn G,zero_div]

theorem slice_energy : SliceEnergy := by
  intro h m _ _ hc F hf
  rw [hf.toLayer.energy_eq,pavg_join hc]
  refine pavg_congr (fun x _ => ?_)
  exact (slice_new hc F hf x).toLayer.energy_eq

end
end WangSieve

end SourceProjSliceNew

/- ProjSlice -/
section SourceProjSlice

namespace WangSieve

open Finset RPoint
open scoped Classical ComplexConjugate
noncomputable section

lemma pair_reproduce {m n k : ℕ} [NeZero k] (hm : m ∣ k) (hn : n ∣ k)
    {F : RPoint m → ℂ} {G : RPoint n → ℂ} (hf : Layer F) (hg : Layer G)
    (u : ZPoint) (hu : prim u) :
    pavg (fun y => pairProd hm hn F G y * arc (red k u) y) =
      F (red m u) * conj (G (red n u)) := by
  have hp := hu.red_primitive k
  have he := (pairProd_cut hm hn hf hg).reproduce hp
  change pavg (fun y => cutoff (pairProd hm hn F G) y * arc (red k u) y) =
    cutoff (pairProd hm hn F G) (red k u) at he
  refine Eq.trans (pavg_congr ?_) (he.trans ?_)
  · intro y hy
    rw [cutoff,ite_eq_left hy]
  · simp only [cutoff,ite_eq_left hp,pairProd,red_shrink]

lemma pair_join {h m n k : ℕ} [NeZero h] [NeZero m] [NeZero n] [NeZero k]
    (hc : h.Coprime k) (hm : m ∣ k) (hn : n ∣ k)
    (F : RPoint (h*m) → ℂ) (G : RPoint (h*n) → ℂ) (x : RPoint h) (y : RPoint k) :
    pairProd (Nat.mul_dvd_mul_left h hm) (Nat.mul_dvd_mul_left h hn) F G (RPoint.join h k x y) =
      pairProd hm hn (RPoint.slice F x) (RPoint.slice G x) y := by
  unfold pairProd RPoint.slice
  rw [shrink_join hc (dvd_refl h) hm,shrink_join hc (dvd_refl h) hn,shrink_self]

lemma arc_join {h k j : ℕ} [NeZero h] [NeZero k] [NeZero j] (hc : h.Coprime k)
    (hj : j ∣ h) (u : ZPoint) (x : RPoint h) (y : RPoint k) :
    arc (red (j*k) u) (shrink (Nat.mul_dvd_mul hj (dvd_refl k)) (RPoint.join h k x y)) =
      arc (red j u) (shrink hj x) * arc (red k u) y := by
  have hjk := hc.of_dvd_left hj
  rw [shrink_join hc hj (dvd_refl k),shrink_self,arc_crt hjk,
    red_shrink,red_shrink,shrink_join_left hjk,shrink_join_right hjk]

/-- An arc condition fixing the whole right CRT factor leaves a single
    weighted average on the left factor. -/
theorem pair_slice : PairSlice := by
  intro h m n k j _ _ _ _ hc hm hn hj F G hf hg u hu
  let : NeZero j := ⟨(Nat.pos_of_dvd_of_pos hj (NeZero.pos h)).ne'⟩
  rw [meanArc_arc (Nat.mul_dvd_mul hj (dvd_refl k)),pavg_join hc]
  refine pavg_congr fun x _ => ?_
  have he := pair_reproduce hm hn
    (hf.toLayer.slice_layer (hc.of_dvd_right hm) x)
    (hg.toLayer.slice_layer (hc.of_dvd_right hn) x) u hu
  rw [← he, ← pavg_smul]
  refine pavg_congr fun y _ => ?_
  dsimp only [RPoint.slice]
  rw [pair_join hc hm hn,arc_join hc hj]
  unfold RPoint.slice
  ring

end
end WangSieve

end SourceProjSlice

/- ProjGroupTransfer -/
section SourceProjGroupTransfer

namespace WangSieve.DualMath

open Finset RPoint
open scoped Classical ArithmeticFunction.Moebius ComplexConjugate
noncomputable section

variable {t s q d h k j m n g a x y : ℕ} {F : Family} {u : ZPoint}

lemma mean_transfer [NeZero q] [NeZero h] [NeZero k] [NeZero m] [NeZero n]
    (ht : t ∣ q) (hs : s ∣ q) (hc : h.Coprime k)
    (hm : m ∣ k) (hn : n ∣ k) (hj : j ∣ h)
    (ht' : t = h*m) (hs' : s = h*n) (hq' : q = h*k) (hd' : d = j*k)
    (hf : ∀ [NeZero t], Top (F t)) (hg : ∀ [NeZero s], Top (F s)) (hu : prim u) :
    meanArc (pairProd ht hs (F t) (F s)) u d =
    meanArc (q:=h) (fun z => sliced F z m (red m u) * conj (sliced F z n (red n u))) u j := by
  subst t s q d
  rw [meanArc_arc hj]
  refine (pair_slice hc hm hn hj (F _) (F _) hf hg u hu).trans ?_
  refine pavg_congr fun z _ => ?_
  exact mul_comm _ _

lemma frame_right (g x y : ℕ) : g*y ∣ g*x*y :=
  Nat.mul_dvd_mul_right (dvd_mul_right g x) y

def framePair (F : Family) (g x y : ℕ) : RPoint (g*x*y) → ℂ :=
  pairProd (dvd_mul_right _ _) (frame_right g x y) (F (g*x)) (F (g*y))

lemma shared_mean [NeZero (g*x*y)] (hg : 0 < g) (hx : 0 < x) (hy : 0 < y)
    (ha : a ∣ g) (hc : a.Coprime (x*y)) (hu : prim u)
    (hf : ∀ [NeZero (g*x)], Top (F (g*x))) (hf' : ∀ [NeZero (g*y)], Top (F (g*y))) :
    meanArc (framePair F g x y) u (g/a*x*y) = sharedMean F g a x y u := by
  let l := sharedLevel g a
  let : NeZero l := ⟨(sharedLevel_pos hg ha).ne'⟩
  let : NeZero x := ⟨hx.ne'⟩
  let : NeZero y := ⟨hy.ne'⟩
  have hhl : sharedPart g a * l = g := sharedLevel_eq hg ha
  have hjl : sharedLine g a * l = g/a := sharedLine_eq hg ha
  have hj : sharedLine g a ∣ sharedPart g a := Nat.div_dvd_of_dvd (good_sharedPart hg ha).2.2.1
  refine mean_transfer (dvd_mul_right _ _) (frame_right g x y) (sharedCoprime hg ha hc)
    (m:=l*x) (n:=l*y) ?_ ?_ hj ?_ ?_ ?_ ?_ hf hf' hu
  · exact Nat.mul_dvd_mul_left l (dvd_mul_right x y)
  · exact Nat.mul_dvd_mul_left l (dvd_mul_left y x)
  · rw [← mul_assoc,hhl]
  · rw [← mul_assoc,hhl]
  · change g*x*y = sharedPart g a * (l*(x*y))
    rw [← mul_assoc (sharedPart g a),hhl,mul_assoc]
  · change g/a*x*y = sharedLine g a * (l*(x*y))
    rw [← mul_assoc (sharedLine g a),hjl,mul_assoc]

lemma shared_ratio (hg : 0 < g) (hx : 0 < x) (hy : 0 < y)
    (ha : a ∣ g) (hc : a.Coprime (x*y)) :
    psi (g*x*y) / psi (g/a*x*y) = psi (sharedPart g a) / psi (sharedLine g a) := by
  let k := sharedLevel g a * (x*y)
  have hq : g*x*y = sharedPart g a * k := by
    unfold k
    rw [mul_assoc,← mul_assoc (sharedPart g a),sharedLevel_eq hg ha]
  have hd : g/a*x*y = sharedLine g a * k := by
    unfold k
    rw [mul_assoc,← mul_assoc (sharedLine g a),sharedLine_eq hg ha]

  have hhk : (sharedPart g a).Coprime k := sharedCoprime hg ha hc
  have hj : sharedLine g a ∣ sharedPart g a := Nat.div_dvd_of_dvd (good_sharedPart hg ha).2.2.1
  have hkp : 0 < k := Nat.mul_pos (sharedLevel_pos hg ha) (Nat.mul_pos hx hy)
  let : NeZero k := ⟨hkp.ne'⟩
  rw [hq,hd,psi_mul hhk,psi_mul (hhk.of_dvd_left hj),mul_div_mul_right _ _ (psi_pos k).ne']

lemma quotient_frame (hg : 0 < g) (hx : 0 < x) (hy : 0 < y) (ha : a ∣ g) :
    g*x*y / (g/a*x*y) = a := by
  have hp := Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd ha) hg
  apply Nat.div_eq_of_eq_mul_left (by positivity)
  rw [← mul_assoc,← mul_assoc,Nat.mul_div_cancel' ha]

lemma coeff_frame (hg : 0 < g) (hx : 0 < x) (hy : 0 < y) (ha : a ∣ g)
    (hc : a.Coprime (x*y)) (b : ℕ) :
    ramCoef (g*x*y) (g/a*x*y) b =
      (μ (a/b):ℝ) * ((g:ℝ)/a*x*y) * b * (psi (sharedPart g a) / psi (sharedLine g a)) := by
  rw [ramCoef, ← Nat.div_div_eq_div_mul, quotient_frame hg hx hy ha,
    mul_div_assoc,shared_ratio hg hx hy ha hc,Nat.cast_mul,Nat.cast_mul,Nat.cast_div_charZero ha]

end
end WangSieve.DualMath

end SourceProjGroupTransfer

/- ProjMobiusSplit -/
section SourceProjMobiusSplit

namespace WangSieve.DualMath

open Finset
open scoped Classical ArithmeticFunction.Moebius
noncomputable section

variable {n m x y : ℕ}

lemma clean_product_gcd {i j : ℕ} (hi : i ∣ n) (hj : j.Coprime n) :
    (i*j).gcd n = i := by
  rw [mul_comm,Nat.gcd_mul_of_coprime_of_dvd hj hi]

lemma mobius_clean (hn : 0 < n) (hm : 0 < m) (f : ℕ → ℝ) :
    (∑ e ∈ (n*m).divisors, (μ e:ℝ)*f e) =
      ∑ i ∈ n.divisors, ∑ j ∈ cleanDivs m n, (μ i:ℝ) * (μ j:ℝ) * f (i*j) := by
  have keep (e : ℕ) (_ : e ∈ (n*m).divisors) (he : (μ e:ℝ)*f e ≠ 0) :
      (e/e.gcd n).Coprime n := by
    have hnz : μ e ≠ 0 := fun hz => he (by rw [hz,Int.cast_zero,zero_mul])
    exact Nat.coprime_div_gcd_of_squarefree
      (ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp hnz)
  rw [← sum_filter_of_ne keep, ← Finset.sum_product']
  refine sum_nbij' (fun e => (e.gcd n, e/e.gcd n)) (fun p => p.1*p.2)
    ?_ ?_ ?_ ?_ ?_
  · intro e he
    obtain ⟨he',hc⟩ := mem_filter.mp he
    have hem : e/e.gcd n ∣ n*m :=
      (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left e n)).trans (Nat.mem_divisors.mp he').1
    exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _,hn.ne'⟩,
      mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hc.dvd_of_dvd_mul_left hem,hm.ne'⟩,hc⟩⟩
  · rintro ⟨i,j⟩ hp
    obtain ⟨hi,hj⟩ := mem_product.mp hp
    obtain ⟨hmj,hc⟩ := mem_filter.mp hj
    have hin : i ∣ n := (Nat.mem_divisors.mp hi).1
    refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul hin
      (Nat.mem_divisors.mp hmj).1,(Nat.mul_pos hn hm).ne'⟩,?_⟩
    change ((i*j)/(i*j).gcd n).Coprime n
    rw [clean_product_gcd hin hc, Nat.mul_div_cancel_left _ (Nat.pos_of_mem_divisors hi)]
    exact hc
  · exact fun e _ => Nat.mul_div_cancel' (Nat.gcd_dvd_left e n)
  · rintro ⟨i,j⟩ hp
    obtain ⟨hi,hj⟩ := mem_product.mp hp
    have he := clean_product_gcd (Nat.mem_divisors.mp hi).1 (mem_filter.mp hj).2
    simp only [he, Nat.mul_div_cancel_left j (Nat.pos_of_mem_divisors hi)]
  · intro e he
    have hc := (mem_filter.mp he).2
    have hc' : (e.gcd n).Coprime (e/e.gcd n) :=
      (hc.of_dvd_right (Nat.gcd_dvd_right e n)).symm
    have hm' := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hc'
    rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left e n)] at hm'
    simp only [Nat.mul_div_cancel' (Nat.gcd_dvd_left e n),hm',Int.cast_mul]

lemma clean_right (n : ℕ) (h : x.Coprime y) : cleanDivs y (n*x) = cleanDivs y n := by
  ext u
  simp only [cleanDivs,mem_filter,Nat.coprime_mul_iff_right]
  exact ⟨fun ha => ⟨ha.1,ha.2.1⟩,
    fun ha => ⟨ha.1,ha.2,h.symm.of_dvd_left (Nat.mem_divisors.mp ha.1).1⟩⟩

lemma mobius_three (hn : 0 < n) (hx : 0 < x) (hy : 0 < y) (hc : x.Coprime y) (f : ℕ → ℝ) :
    (∑ e ∈ (n*x*y).divisors, (μ e:ℝ) * f e) =
      ∑ i ∈ n.divisors, ∑ j ∈ cleanDivs x n, ∑ k ∈ cleanDivs y n,
        (μ i:ℝ) * (μ j:ℝ) * (μ k:ℝ) * f (i*j*k) := by
  rw [mobius_clean (Nat.mul_pos hn hx) hy, clean_right n hc]
  calc
    _ = ∑ d ∈ (n*x).divisors, (μ d:ℝ) * ∑ k ∈ cleanDivs y n, (μ k:ℝ) * f (d*k) := by
      refine sum_congr rfl fun d _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun k _ => mul_assoc _ _ _
    _ = _ := by
      rw [mobius_clean hn hx]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun k _ => (mul_assoc _ _ _).symm

end
end WangSieve.DualMath

end SourceProjMobiusSplit

/- ProjGroupTerm -/
section SourceProjGroupTerm

namespace WangSieve.DualMath

open Finset RPoint
open scoped Classical ArithmeticFunction.Moebius
noncomputable section

variable {T : ℝ} {g a b x y t s q : ℕ} {F : Family} {u : ZPoint}

def residuePiece {q : ℕ} [NeZero q] (K M L : ℕ) (H : RPoint q → ℂ)
    (u : ZPoint) (d : ℕ) : ℝ :=
  ∑ b ∈ (q/d).divisors, (M:ℝ)*L / (q:ℝ)^2 *
    (ramCoef q d b * ∑ e ∈ d.divisors, (μ e:ℝ) *
      rayRem K (rayRatio M L u) ((q:ℝ) / ((b:ℝ)*e*rayLength M L u))) *
        (meanArc H u d).re

lemma cost_sum [NeZero q] (K M L : ℕ) (F : Family) (u : ZPoint)
    (ht : t ∣ q) (hs : s ∣ q) (hl : t.lcm s = q) :
    dualCost K M L F t s u =
      ∑ d ∈ q.divisors, residuePiece K M L (pairProd ht hs (F t) (F s)) u d := by
  subst q
  rw [dualCost,dite_eq_right (NeZero.ne _)]
  simp only [dualResidual,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero]
  rw [Finset.mul_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [residuePiece,Finset.mul_sum]
  simp only [levelPair,mul_assoc]

lemma piece_zero [NeZero g] [NeZero x] [NeZero y] (K M L : ℕ)
    (hf : Top (F (g*x))) (hf' : Top (F (g*y))) (u : ZPoint)
    (d : ℕ) (hd : d ∈ (g*x*y).divisors)
    (hn : ¬ g*x ∣ (g*y).lcm d ∨ ¬ g*y ∣ (g*x).lcm d) :
    residuePiece K M L (framePair F g x y) u d = 0 := by
  have he : meanArc (framePair F g x y) u d = 0 :=
    pair_zero (dvd_mul_right _ _) (frame_right g x y) (Nat.mem_divisors.mp hd).1 hn _ _ hf hf' u
  simp [residuePiece,he]

lemma scale_identity (hT : 0 < T) (hg : 0 < g) (x y b e0 e1 e2 : ℕ) (V : ℝ) :
    shareY T V g b e0 e1 e2 * shareX T g x y =
      ((g*x*y:ℕ):ℝ) / ((b:ℝ)*((e0*e1*e2:ℕ):ℝ)*V) := by
  simp only [shareY,shareX,Nat.cast_mul,div_eq_mul_inv,mul_inv]
  field_simp

private lemma term_scale {T g x y a J : ℝ} (hT : 0 < T) (hg : 0 < g) (hx : 0 < x)
    (hy : 0 < y) (ha : 0 < a) (hJ : 0 < J) (W A b H P Q R U V : ℝ) :
    W / (g*x*y)^2 * (A * (g/a*x*y) * b * (H/J) * (P*Q*R*U)) * V =
      Q * R * (W/T^2 * (A*P*g*b*H/(a*J))) * (U / ((g*x/T)*(g*y/T))) * V := by
  field_simp

lemma term_identity (hT : 0 < T) (hg : 0 < g) (hx : 0 < x) (hy : 0 < y)
    (ha : a ∣ g) (hc : a.Coprime (x*y)) (b e0 e1 e2 K M L : ℕ) (F : Family) (u : ZPoint) :
    (M:ℝ) * L / ((g*x*y:ℕ):ℝ)^2 *
      (ramCoef (g*x*y) (g/a*x*y) b * ((μ e0:ℝ) * (μ e1:ℝ) * (μ e2:ℝ) *
        rayRem K (rayRatio M L u) (((g*x*y:ℕ):ℝ)/((b:ℝ)*((e0*e1*e2:ℕ):ℝ)*rayLength M L u)))) *
      (sharedMean F g a x y u).re = groupTerm T M L K F g a b e0 e1 e2 x y u := by
  have hap := Nat.pos_of_dvd_of_pos ha hg
  let : NeZero (sharedLine g a) := ⟨(sharedLine_pos hg ha).ne'⟩
  have hj := psi_pos (sharedLine g a)
  simp only [groupTerm]
  rw [scale_identity hT hg]
  simp only [coeff_frame hg hx hy ha hc,shareFactor,
    shareX,Nat.cast_mul]
  exact term_scale hT (Nat.cast_pos.mpr hg) (Nat.cast_pos.mpr hx) (Nat.cast_pos.mpr hy)
    (Nat.cast_pos.mpr hap) hj _ _ _ _ _ _ _ _ _

lemma piece_group [NeZero g] [NeZero x] [NeZero y] (K M L : ℕ) (hT : 0 < T)
    (hxy : x.Coprime y) (ha : a ∈ cleanDivs g (x*y)) (hu : prim u)
    (hf : ∀ [NeZero (g*x)], Top (F (g*x))) (hf' : ∀ [NeZero (g*y)], Top (F (g*y))) :
    residuePiece K M L (framePair F g x y) u (g/a*x*y) =
      ∑ b ∈ a.divisors, ∑ e0 ∈ (g/a).divisors, ∑ e1 ∈ cleanDivs x (g/a),
        ∑ e2 ∈ cleanDivs y (g/a), groupTerm T M L K F g a b e0 e1 e2 x y u := by
  have hg := NeZero.pos g
  have hx := NeZero.pos x
  have hy := NeZero.pos y
  have hd := (Nat.mem_divisors.mp (mem_filter.mp ha).1).1
  have hc := (mem_filter.mp ha).2
  have hn := Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd hd) hg
  rw [residuePiece, quotient_frame hg hx hy hd]
  refine sum_congr rfl fun b _ => ?_
  rw [mobius_three hn hx hy hxy,shared_mean hg hx hy hd hc hu hf hf']
  simp_rw [Finset.mul_sum,Finset.sum_mul]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  exact term_identity hT hg hx hy hd hc b i j k K M L F u

end
end WangSieve.DualMath

end SourceProjGroupTerm

/- ProjGrouping -/
section SourceProjGrouping

namespace WangSieve
open Finset RPoint DualMath
open scoped Classical

/-- Exact reorganization of a pair of levels. The parameter g contains
    their common part. All remaining radial dependence is through x*y. -/
theorem pair_grouping : PairGrouping := by
  intro T M L K F g x y u hT _ _ hg hx hy hc hu hf hf'
  let : NeZero g := ⟨hg.ne'⟩
  let : NeZero x := ⟨hx.ne'⟩
  let : NeZero y := ⟨hy.ne'⟩
  have he : dualCost K M L F (g*x) (g*y) u =
      ∑ d ∈ (g*x*y).divisors, residuePiece K M L (framePair F g x y) u d :=
    cost_sum K M L F u (dvd_mul_right _ _) (frame_right g x y) (lcm_frame hc)
  rw [he, sum_active hg hx hy hc _ (piece_zero K M L hf hf' u)]
  exact sum_congr rfl fun a ha => piece_group K M L hT hc ha hu hf hf'

end WangSieve

end SourceProjGrouping

/- ProjAggregateDef -/
section SourceProjAggregateDef

namespace WangSieve
open Finset
open scoped Classical ArithmeticFunction.Moebius
noncomputable section

def innerSet (T : ℝ) (I : Finset ℕ) (g a k e : ℕ) :=
  (Icc 1 ⌊2*T⌋₊).filter fun x => g*x ∈ I ∧ a.Coprime x ∧ k ∣ x ∧ e ∣ x ∧ e.Coprime (g/a)

def grouped (T : ℝ) (M L : ℕ) (I : Finset ℕ) (F : Family) (g a b e0 k e1 e2 : ℕ)
    (u : ZPoint) : ℝ :=
  ∑ x ∈ innerSet T I g a k e1, ∑ y ∈ innerSet T I g a k e2,
    groupTerm T M L ⌈64*T^2⌉₊ F g a b e0 e1 e2 x y u

def Aggregate : Prop :=
  ∀ (T : ℝ) (M L : ℕ), 1 ≤ T → 0 < M → 0 < L →
    ∀ I : Finset ℕ, (∀ t ∈ I, T ≤ (t:ℝ) ∧ (t:ℝ) ≤ 2*T) →
    ∀ F : Family, NewOn I F →
    dualError T M L I F =
      ∑ g ∈ Icc 1 ⌊2*T⌋₊, ∑ a ∈ g.divisors, ∑ b ∈ a.divisors, ∑ e0 ∈ (g/a).divisors,
        ∑ k ∈ Icc 1 ⌊2*T⌋₊, ∑ e1 ∈ Icc 1 ⌊2*T⌋₊, ∑ e2 ∈ Icc 1 ⌊2*T⌋₊, (μ k:ℝ) *
          ∑ u ∈ rays (4*T^2) M L, grouped T M L I F g a b e0 k e1 e2 u

end
end WangSieve

end SourceProjAggregateDef

/- ProjGcdOrder -/
section SourceProjGcdOrder

namespace WangSieve.DualMath
open Finset
open scoped Classical ArithmeticFunction.Moebius
noncomputable section

variable {B : ℕ} {I J : Finset ℕ}

def afterGcd (B : ℕ) (I : Finset ℕ) (g : ℕ) : Finset ℕ :=
  (Icc 1 B).filter (fun x => g*x ∈ I)

def copPairs (J : Finset ℕ) : Finset (ℕ × ℕ) :=
  (J ×ˢ J).filter (fun p => p.1.Coprime p.2)

lemma copPairs_mem {x y : ℕ} :
    (x,y) ∈ copPairs J ↔ x ∈ J ∧ y ∈ J ∧ x.Coprime y := by
  simp only [copPairs,mem_filter,mem_product,and_assoc]

lemma sum_gcd (hI : I ⊆ Icc 1 B) (f : ℕ → ℕ → ℝ) :
    (∑ t ∈ I, ∑ s ∈ I, f t s) =
      ∑ g ∈ Icc 1 B, ∑ p ∈ copPairs (afterGcd B I g), f (g*p.1) (g*p.2) := by
  rw [← Finset.sum_product', Finset.sum_sigma']
  symm
  refine sum_bij (fun p _ => (p.1*p.2.1,p.1*p.2.2)) ?_ ?_ ?_ ?_
  · rintro ⟨g,x,y⟩ hp
    obtain ⟨hx,hy,_⟩ := copPairs_mem.mp (mem_sigma.mp hp).2
    exact mem_product.mpr ⟨(mem_filter.mp hx).2,(mem_filter.mp hy).2⟩
  · rintro ⟨g,x,y⟩ hp ⟨g',x',y'⟩ hp' he
    have hg : 0 < g := (mem_Icc.mp (mem_sigma.mp hp).1).1
    obtain ⟨_,_,hxy⟩ := copPairs_mem.mp (mem_sigma.mp hp).2
    obtain ⟨_,_,hxy'⟩ := copPairs_mem.mp (mem_sigma.mp hp').2
    change (g*x,g*y) = (g'*x',g'*y') at he
    have hh := congrArg (fun p : ℕ × ℕ => p.1.gcd p.2) he
    simp only [Nat.gcd_mul_left,hxy.gcd_eq_one,hxy'.gcd_eq_one,mul_one] at hh
    subst g'
    obtain ⟨hxx,hyy⟩ := Prod.mk.inj he
    rw [Nat.eq_of_mul_eq_mul_left hg hxx, Nat.eq_of_mul_eq_mul_left hg hyy]
  · rintro ⟨t,s⟩ hp
    obtain ⟨ht,hs⟩ := mem_product.mp hp
    obtain ⟨ht0,htB⟩ := mem_Icc.mp (hI ht)
    let g := t.gcd s
    have hg : 0 < g := Nat.gcd_pos_of_pos_left s ht0
    have hgt : g ∣ t := Nat.gcd_dvd_left _ _
    have hgs : g ∣ s := Nat.gcd_dvd_right _ _
    have hm {a : ℕ} (ha : a ∈ I) (hd : g ∣ a) : a/g ∈ afterGcd B I g := by
      obtain ⟨ha0,haB⟩ := mem_Icc.mp (hI ha)
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd ha0 hd) hg,
        (Nat.div_le_self _ _).trans haB⟩,by rwa [Nat.mul_div_cancel' hd]⟩
    refine ⟨⟨g,t/g,s/g⟩, mem_sigma.mpr ⟨mem_Icc.mpr ⟨hg,
      (Nat.le_of_dvd ht0 hgt).trans htB⟩,copPairs_mem.mpr
        ⟨hm ht hgt,hm hs hgs,Nat.coprime_div_gcd_div_gcd hg⟩⟩, ?_⟩
    exact Prod.ext (Nat.mul_div_cancel' hgt) (Nat.mul_div_cancel' hgs)
  · exact fun _ _ => rfl

lemma divisor_range {n : ℕ} (hn : n ∈ Icc 1 B) :
    (Icc 1 B).filter (fun k => k ∣ n) = n.divisors := by
  have hn0 : 0 < n := (mem_Icc.mp hn).1
  ext k
  rw [mem_filter,Nat.mem_divisors]
  refine ⟨fun h => ⟨h.2,hn0.ne'⟩,fun h => ⟨mem_Icc.mpr ⟨?_,?_⟩,h.1⟩⟩
  · exact Nat.pos_of_dvd_of_pos h.1 hn0
  · exact (Nat.le_of_dvd hn0 h.1).trans (mem_Icc.mp hn).2

lemma pair_sieve (hJ : J ⊆ Icc 1 B) (f : ℕ → ℕ → ℝ) :
    (∑ p ∈ copPairs J, f p.1 p.2) =
      ∑ k ∈ Icc 1 B, (μ k:ℝ) * ∑ x ∈ J with k ∣ x, ∑ y ∈ J with k ∣ y, f x y := by
  have hi (x y : ℕ) (hx : x ∈ J) :
      (if x.Coprime y then f x y else 0) =
        ∑ k ∈ Icc 1 B, if k ∣ x ∧ k ∣ y then (μ k:ℝ)*f x y else 0 := by
    obtain ⟨hx0,hxB⟩ := mem_Icc.mp (hJ hx)
    have hg : x.gcd y ∈ Icc 1 B := mem_Icc.mpr ⟨Nat.gcd_pos_of_pos_left y hx0,
      (Nat.le_of_dvd hx0 (Nat.gcd_dvd_left x y)).trans hxB⟩
    simp only [← Nat.dvd_gcd_iff]
    rw [← Finset.sum_filter,divisor_range hg,← Finset.sum_mul,Ram.mobius_sum]
    simp only [Nat.coprime_iff_gcd_eq_one,ite_mul,one_mul,zero_mul]
  rw [copPairs,Finset.sum_filter]
  calc
    _ = ∑ p ∈ J ×ˢ J, ∑ k ∈ Icc 1 B,
          if k ∣ p.1 ∧ k ∣ p.2 then (μ k:ℝ)*f p.1 p.2 else 0 :=
      sum_congr rfl fun p hp => hi _ _ (mem_product.mp hp).1
    _ = _ := by
      rw [Finset.sum_comm]
      refine sum_congr rfl fun k _ => ?_
      rw [← Finset.sum_filter]
      have he : (J ×ˢ J).filter (fun p => k ∣ p.1 ∧ k ∣ p.2) =
          (J.filter (k ∣ ·)) ×ˢ (J.filter (k ∣ ·)) := by
        ext p
        simp only [mem_filter,mem_product]
        tauto
      rw [he,← Finset.mul_sum,Finset.sum_product]

end
end WangSieve.DualMath

end SourceProjGcdOrder

/- ProjCleanOrder -/
section SourceProjCleanOrder

namespace WangSieve.DualMath
open Finset
open scoped Classical ArithmeticFunction.Moebius
noncomputable section

variable {B : ℕ} {J : Finset ℕ}

lemma sum_outer_clean (g : ℕ) (J : Finset ℕ) (f : ℕ → ℕ → ℕ → ℝ) :
    (∑ p ∈ copPairs J, ∑ a ∈ cleanDivs g (p.1*p.2), f a p.1 p.2) =
      ∑ a ∈ g.divisors, ∑ p ∈ copPairs (J.filter (a.Coprime ·)), f a p.1 p.2 := by
  simp only [cleanDivs,Finset.sum_filter]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_filter]
  have he : (copPairs J).filter (fun p => a.Coprime (p.1*p.2)) =
      copPairs (J.filter (a.Coprime ·)) := by
    ext p
    simp only [copPairs,mem_filter,mem_product,Nat.coprime_mul_iff_right]
    tauto
  rw [he]

lemma clean_switch (hJ : J ⊆ Icc 1 B) (n : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ x ∈ J, ∑ e ∈ cleanDivs x n, f x e) =
      ∑ e ∈ Icc 1 B, ∑ x ∈ J with e ∣ x ∧ e.Coprime n, f x e := by
  have hset (x : ℕ) (hx : x ∈ J) :
      cleanDivs x n = (Icc 1 B).filter (fun e => e ∣ x ∧ e.Coprime n) := by
    rw [cleanDivs, ← divisor_range (hJ hx),filter_filter]
  calc
    _ = ∑ x ∈ J, ∑ e ∈ Icc 1 B with e ∣ x ∧ e.Coprime n, f x e := by
      exact sum_congr rfl fun x hx => by rw [hset x hx]
    _ = _ := by simp only [sum_filter]; exact Finset.sum_comm

lemma clean_pair (hJ : J ⊆ Icc 1 B) (n : ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℝ) :
    (∑ x ∈ J, ∑ y ∈ J, ∑ e ∈ cleanDivs x n, ∑ r ∈ cleanDivs y n, f e r x y) =
      ∑ e ∈ Icc 1 B, ∑ r ∈ Icc 1 B, ∑ x ∈ J with e ∣ x ∧ e.Coprime n,
        ∑ y ∈ J with r ∣ y ∧ r.Coprime n, f e r x y := by
  calc
    _ = ∑ x ∈ J, ∑ e ∈ cleanDivs x n, ∑ y ∈ J, ∑ r ∈ cleanDivs y n, f e r x y := by
      refine sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
    _ = _ := by
      rw [clean_switch hJ n]
      refine sum_congr rfl fun e _ => ?_
      rw [Finset.sum_comm (s := Icc 1 B)]
      exact sum_congr rfl fun x _ => clean_switch hJ n fun y r => f e r x y

lemma innerSet_eq (T : ℝ) (I : Finset ℕ) (g a k e : ℕ) :
    (((afterGcd ⌊2*T⌋₊ I g).filter (a.Coprime ·)).filter (k ∣ ·)).filter
      (fun x => e ∣ x ∧ e.Coprime (g/a)) = innerSet T I g a k e := by
  ext x
  simp only [afterGcd,innerSet,mem_filter,and_assoc]

lemma inner_order {ι : Type*} (T : ℝ) (I : Finset ℕ) (g a : ℕ) (U : Finset ι)
    (f : ℕ → ℕ → ℕ → ℕ → ι → ℝ) :
    (∑ p ∈ copPairs ((afterGcd ⌊2*T⌋₊ I g).filter (a.Coprime ·)),
      ∑ e ∈ cleanDivs p.1 (g/a), ∑ r ∈ cleanDivs p.2 (g/a), ∑ u ∈ U, f e r p.1 p.2 u) =
    ∑ k ∈ Icc 1 ⌊2*T⌋₊, ∑ e ∈ Icc 1 ⌊2*T⌋₊, ∑ r ∈ Icc 1 ⌊2*T⌋₊, (μ k:ℝ) *
      ∑ u ∈ U, ∑ x ∈ innerSet T I g a k e, ∑ y ∈ innerSet T I g a k r, f e r x y u := by
  have hJ : (afterGcd ⌊2*T⌋₊ I g).filter (a.Coprime ·) ⊆ Icc 1 ⌊2*T⌋₊ :=
    (filter_subset _ _).trans (filter_subset _ _)
  rw [pair_sieve hJ (fun x y => ∑ e ∈ cleanDivs x (g/a), ∑ r ∈ cleanDivs y (g/a),
    ∑ u ∈ U, f e r x y u)]
  refine sum_congr rfl fun k _ => ?_
  have hk := (filter_subset (k ∣ ·) _).trans hJ
  rw [clean_pair hk (g/a) (fun e r x y => ∑ u ∈ U, f e r x y u),Finset.mul_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [innerSet_eq,innerSet_eq]
  congr 1
  rw [Finset.sum_comm (s := U)]
  exact sum_congr rfl fun _ _ => Finset.sum_comm

end
end WangSieve.DualMath

end SourceProjCleanOrder

/- ProjAggregate -/
section SourceProjAggregate

namespace WangSieve

open Finset RPoint DualMath
open scoped Classical ArithmeticFunction.Moebius
noncomputable section

namespace DualMath

variable {T : ℝ} {g M L : ℕ} {I : Finset ℕ} {F : Family}

lemma grouped_row (hT : 0 < T) (hM : 0 < M) (hL : 0 < L) (hF : NewOn I F)
    (hg : 0 < g) (p : ℕ × ℕ) (hp : p ∈ copPairs (afterGcd ⌊2*T⌋₊ I g)) :
    (∑ u ∈ rays (4*T^2) M L, dualCost ⌈64*T^2⌉₊ M L F (g*p.1) (g*p.2) u) =
      ∑ a ∈ cleanDivs g (p.1*p.2), ∑ b ∈ a.divisors, ∑ e0 ∈ (g/a).divisors,
        ∑ e1 ∈ cleanDivs p.1 (g/a), ∑ e2 ∈ cleanDivs p.2 (g/a), ∑ u ∈ rays (4*T^2) M L,
          groupTerm T M L ⌈64*T^2⌉₊ F g a b e0 e1 e2 p.1 p.2 u := by
  obtain ⟨x,y⟩ := p
  obtain ⟨hx,hy,hxy⟩ := copPairs_mem.mp hp
  obtain ⟨hx0,hxI⟩ := mem_filter.mp hx
  obtain ⟨hy0,hyI⟩ := mem_filter.mp hy
  have he (u : ZPoint) (hu : u ∈ rays (4*T^2) M L) :=
    pair_grouping T M L ⌈64*T^2⌉₊ F g x y u hT hM hL hg (mem_Icc.mp hx0).1
      (mem_Icc.mp hy0).1 hxy ((mem_rays_iff (by positivity) hM hL).mp hu).1
      (hF _ hxI) (hF _ hyI)
  rw [sum_congr rfl he,Finset.sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine sum_congr rfl fun r _ => ?_
  rw [Finset.sum_comm]
  exact sum_congr rfl fun _ _ => Finset.sum_comm

end DualMath

/-- Reorder by the gcd, then by the missing congruence factor and
    finally by the common divisor introduced through Möbius inversion. -/
theorem aggregate : Aggregate := by
  intro T M L hT hM hL I hI F hF
  have hB : I ⊆ Icc 1 ⌊2*T⌋₊ := by
    intro t ht
    obtain ⟨ht1,ht2⟩ := hI t ht
    exact mem_Icc.mpr ⟨Nat.one_le_cast.mp (hT.trans ht1),Nat.le_floor ht2⟩
  rw [dualError,sum_gcd hB (fun t s => ∑ u ∈ rays (4*T^2) M L,
    dualCost ⌈64*T^2⌉₊ M L F t s u)]
  refine sum_congr rfl fun g hg => ?_
  rw [sum_congr rfl (grouped_row (zero_lt_one.trans_le hT) hM hL hF (mem_Icc.mp hg).1),
    sum_outer_clean g _ (fun a x y => ∑ b ∈ a.divisors, ∑ e0 ∈ (g/a).divisors,
      ∑ e1 ∈ cleanDivs x (g/a), ∑ e2 ∈ cleanDivs y (g/a), ∑ u ∈ rays (4*T^2) M L,
        groupTerm T M L ⌈64*T^2⌉₊ F g a b e0 e1 e2 x y u)]
  refine sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine sum_congr rfl fun e0 _ => ?_
  exact inner_order T I g a (rays (4*T^2) M L) (groupTerm T M L ⌈64*T^2⌉₊ F g a b e0)

end
end WangSieve

end SourceProjAggregate
