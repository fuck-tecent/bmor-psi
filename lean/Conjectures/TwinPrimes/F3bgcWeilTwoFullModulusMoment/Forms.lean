import Conjectures.Goldbach.TgfqtLong.ChainMaps
import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.Wedge
import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace FullMoment
alias linearFamilySum_apply := sum_apply
end FullMoment

namespace FullMoment.Forms
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Action Dwork Finset
open scoped Classical
noncomputable section
variable {p : ℕ} [Fact p.Prime] {r : Radius}
    {I J : Type} [Fintype I] [Fintype J]
    {a : J → ℂ_[p]} {W : J → Index I} {T : Finset I}

lemma shift_comm (p : ℕ) [Fact p.Prime] (r : Radius) (T : Finset I) (i j : I) :
    Commute (shiftE p r T i) (shiftE p r T j) := by
  have he : Commute (E p r i) (E p r j) := by
    change _ * _ = _ * _
    apply on_basis
    intro v
    change E p r i (E p r j (basic p r v)) = E p r j (E p r i (basic p r v))
    rw [E_basic,E_basic,map_smul,map_smul,E_basic,E_basic,smul_comm]
  exact (he.add_right ((Commute.one_right _).smul_right _)).add_left
    ((Commute.one_left _).smul_left _)

abbrev added (r : Radius) (a : J → ℂ_[p]) (W : J → Index I) (i : I) : Op p I r :=
  ∑ l, (W l i : ℂ_[p]) • point r (a l) (W l)

lemma added_raise {G : Op p I r} {i : I} (h : raising G i)
    (a : J → ℂ_[p]) (W : J → Index I) (j : I) :
    G * added r a W j = added r a W j * G +
      ∑ l, (W l j : ℂ_[p]) • (W l i : ℂ_[p]) • point r (a l) (W l) := by
  rw [added, mul_sum, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun l _ => ?_
  rw [point,mul_smul_comm,mul_smul_comm,smul_mul_assoc,smul_mul_assoc,
    h (W l),smul_add,smul_add,smul_comm (dworkGamma p * _)]

lemma plain_comm (r : Radius) (T : Finset I) (a : J → ℂ_[p]) (W : J → Index I) (i j : I) :
    Commute (plain r T a W i) (plain r T a W j) := by
  have he : plain r T a W i * shiftE p r T j +
      (∑ l, (W l j : ℂ_[p]) • (W l i : ℂ_[p]) • point r (a l) (W l)) =
      shiftE p r T j * plain r T a W i := by
    change (shiftE p r T i + added r a W i) * _ + _ =
      _ * (shiftE p r T i + added r a W i)
    rw [add_mul,mul_add,(shift_comm p r T i j).eq,
      added_raise (base_raise p r T j) a W i,add_assoc]
    exact congrArg (_ + ·) (congrArg (_ + ·) (sum_congr rfl fun _ _ => smul_comm ..))
  change plain r T a W i * (shiftE p r T j + added r a W j) =
    (shiftE p r T j + added r a W j) * plain r T a W i
  rw [mul_add,add_mul,added_raise (plain_raising r T a W i) a W j,← he,add_assoc,add_comm
    (added r a W j * _)]

def scale (p : ℕ) [Fact p.Prime] (r : Radius) (T : Finset I) (i : I) : Op p I r :=
  if i ∈ T then 1 else mov p r (coord i)

lemma scale_cancel (i : I) {A B : Op p I r}
    (h : scale p r T i * A = scale p r T i * B) : A = B := by
  rw [scale] at h
  split at h
  · simpa using h
  · exact mov_inj i h

lemma scale_comm (p : ℕ) [Fact p.Prime] (r : Radius) (T : Finset I) (i j : I) :
    Commute (scale p r T i) (scale p r T j) := by
  unfold scale
  split
  · exact Commute.one_left _
  split
  · exact Commute.one_right _
  exact mov_comm ..

lemma scale_of_raise {G : Op p I r} {i j : I} (h : raising G i) (hne : i ≠ j) :
    Commute G (scale p r T j) := by
  unfold scale
  split
  · exact Commute.one_right _
  change _ * _ = _ * _
  rw [h]
  simp [coord,hne]

lemma scale_simple (r : Radius) (T : Finset I) (a : J → ℂ_[p]) (W : J → Index I) (i : I) :
    scale p r T i * simple r T a W i = plain r T a W i := by
  rw [scale, simple]
  split
  · rw [one_mul]
  next hi => rw [← mul_assoc, keep_plain a W r hi]

lemma simple_comm (r : Radius) (T : Finset I) (a : J → ℂ_[p]) (W : J → Index I) (i j : I) :
    Commute (simple r T a W i) (simple r T a W j) := by
  by_cases hij : i = j
  · subst j; exact Commute.refl _
  change _ * _ = _ * _
  apply scale_cancel (T := T) i
  apply scale_cancel (T := T) j
  rw [← mul_assoc (scale p r T i),scale_simple,
    ← mul_assoc (scale p r T j) (plain ..),
    (scale_of_raise (T := T) (plain_raising r T a W i) hij).symm.eq,
    mul_assoc,scale_simple,
    ← mul_assoc (scale p r T j) (scale p r T i),(scale_comm p r T j i).eq,
    mul_assoc,← mul_assoc (scale p r T j),scale_simple,
    ← mul_assoc (scale p r T i) (plain ..),
    (scale_of_raise (T := T) (plain_raising r T a W j) (Ne.symm hij)).symm.eq,
    mul_assoc,scale_simple,(plain_comm r T a W i j).eq]

end
end FullMoment.Forms

namespace FullMoment.Forms
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Action Dwork Finset
open scoped Classical
noncomputable section
variable {r : Radius}
    {I J : Type} [Fintype I] [Fintype J]

abbrev Order (I : Type) [Fintype I] := I ≃ Fin (Fintype.card I)

-- Comparable to the exterior signs in TgfqtLong/Exterior.lean, with a chosen ordering.
def sign (e : Order I) (S : Finset I) (i : I) : ℂ_[3] :=
  (-1)^((S.filter fun j => e j < e i).card)

lemma sign_add (e : Order I) {S : Finset I} {i : I} (hi : i ∉ S) (j : I) :
    sign e (insert i S) j = (if e i < e j then -1 else 1) * sign e S j := by
  rw [sign,sign,filter_insert]
  split
  · rw [card_insert_of_notMem (by simp [hi]),pow_succ']
  · rw [one_mul]

lemma sign_swap (e : Order I) {S : Finset I} {i j : I}
    (hi : i ∉ S) (hj : j ∉ S) (hne : i ≠ j) :
    sign e (insert i S) j * sign e S i = -(sign e (insert j S) i * sign e S j) := by
  rw [sign_add e hi, sign_add e hj]
  rcases lt_or_gt_of_ne (e.injective.ne hne) with h|h
  · rw [ite_eq_left h,ite_eq_right h.not_gt]; ring
  · rw [ite_eq_right h.not_gt,ite_eq_left h]; ring

abbrev IndexAt (I : Type) (d : ℕ) := {s : Finset I // s.card = d}

variable {p : ℕ} [Fact p.Prime]

def mixed (r : Radius) (T R : Finset I) (a : J → ℂ_[p]) (W : J → Index I) (i : I) :
    Op p I r :=
  if i ∈ R then plain r T a W i else simple r T a W i

lemma scale_mixed (r : Radius) (T R : Finset I) (a : J → ℂ_[p]) (W : J → Index I) (i : I) :
    scale p r (T ∪ R) i * mixed r T R a W i = plain r T a W i := by
  by_cases hi : i ∈ R
  · simp [scale,mixed,hi]
  · have hs : scale p r (T ∪ R) i = scale p r T i := by simp [scale,hi]
    rw [hs,mixed,ite_eq_right hi,scale_simple]

lemma mixed_comm (r : Radius) (T R : Finset I) (a : J → ℂ_[p]) (W : J → Index I) (i j : I) :
    Commute (mixed r T R a W i) (mixed r T R a W j) := by
  by_cases hij : i = j
  · subst j; exact Commute.refl _
  change _ * _ = _ * _
  apply scale_cancel (T := T ∪ R) i
  apply scale_cancel (T := T ∪ R) j
  rw [← mul_assoc (scale p r (T ∪ R) i),scale_mixed,
    ← mul_assoc (scale p r (T ∪ R) j) (plain ..),
    (scale_of_raise (T := T ∪ R) (plain_raising r T a W i) hij).symm.eq,
    mul_assoc,scale_mixed,
    ← mul_assoc (scale p r (T ∪ R) j) (scale p r (T ∪ R) i),(scale_comm p r (T ∪ R) j i).eq,
    mul_assoc,← mul_assoc (scale p r (T ∪ R) j),scale_mixed,
    ← mul_assoc (scale p r (T ∪ R) i) (plain ..),
    (scale_of_raise (T := T ∪ R) (plain_raising r T a W j) (Ne.symm hij)).symm.eq,
    mul_assoc,scale_mixed,(plain_comm r T a W i j).eq]

abbrev coeff (r : Radius) (T R : Finset I) (a : J → ℂ_[3]) (W : J → Index I)
    (e : Order I) (U S : Finset I) : Op 3 I r :=
  ∑ i, if i ∉ S ∧ U = insert i S then sign e S i • mixed r T R a W i else 0

lemma coeff_empty (r : Radius) (T : Finset I) (a : J → ℂ_[3]) (W : J → Index I)
    (e : Order I) (U S : Finset I) :
    coeff r T ∅ a W e U S = chainMap r a W T (sign e) U S := by
  simp [coeff,chainMap,mixed]

abbrev pairTerm (r : Radius) (T R : Finset I) (a : J → ℂ_[3]) (W : J → Index I)
    (e : Order I) (U S : Finset I) (i j : I) : Op 3 I r :=
  if i ∉ S ∧ j ∉ insert i S ∧ U = insert j (insert i S) then
    (sign e (insert i S) j • mixed r T R a W j) * (sign e S i • mixed r T R a W i)
  else 0

lemma pair_swap (r : Radius) (T R : Finset I) (a : J → ℂ_[3]) (W : J → Index I)
    (e : Order I) (U S : Finset I) (i j : I) :
    pairTerm r T R a W e U S i j = -pairTerm r T R a W e U S j i := by
  have h : (i ∉ S ∧ j ∉ insert i S ∧ U = insert j (insert i S)) ↔
      (j ∉ S ∧ i ∉ insert j S ∧ U = insert i (insert j S)) := by
    simp only [mem_insert, not_or, insert_comm j i, show (¬j = i) ↔ (¬i = j) from ne_comm]
    tauto
  rw [pairTerm,pairTerm]
  by_cases hh : i ∉ S ∧ j ∉ insert i S ∧ U = insert j (insert i S)
  · have hh' := h.mp hh
    have hn : i ≠ j := fun he => hh'.2.1 (he ▸ mem_insert_self _ _)
    rw [ite_eq_left hh,ite_eq_left hh',smul_mul_assoc,smul_mul_assoc,mul_smul_comm,mul_smul_comm,
      smul_smul,smul_smul,sign_swap e hh.1 hh'.1 hn,neg_smul,(mixed_comm r T R a W i j).eq]
  · rw [ite_eq_right hh,ite_eq_right (mt h.mpr hh),neg_zero]

lemma expand_pair (r : Radius) (T R : Finset I) (a : J → ℂ_[3]) (W : J → Index I)
    (e : Order I) (U S : Finset I) :
    (∑ V : IndexAt I (S.card+1), coeff r T R a W e U V.val * coeff r T R a W e V.val S) =
      ∑ i, ∑ j, pairTerm r T R a W e U S i j := by
  let A := coeff r T R a W e
  have ha (V : IndexAt I (S.card+1)) : A V.val S =
      ∑ i, if i ∉ S ∧ V.val = insert i S then sign e S i • mixed r T R a W i else 0 := rfl
  change (∑ V : IndexAt I (S.card+1), A U V.val * A V.val S) = _
  simp_rw [ha,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i ∉ S
  · let V : IndexAt I (S.card+1) := ⟨insert i S, card_insert_of_notMem hi⟩
    rw [sum_eq_single_of_mem V (mem_univ V), ite_eq_left (show i ∉ S ∧ V.val = insert i S from ⟨hi,rfl⟩)]
    · change coeff r T R a W e U (insert i S) * _ = _
      rw [coeff,sum_mul]
      refine sum_congr rfl fun j _ => ?_
      simp only [pairTerm,hi,not_false_eq_true,true_and,ite_mul,zero_mul]
    · intro V' _ hn
      rw [ite_eq_right (fun h => hn (Subtype.ext h.2)),mul_zero]
  · simp [hi,pairTerm]

lemma coeff_squared (r : Radius) (T R : Finset I) (a : J → ℂ_[3]) (W : J → Index I)
    (e : Order I) (U S : Finset I) :
    (∑ V : IndexAt I (S.card+1), coeff r T R a W e U V.val * coeff r T R a W e V.val S) = 0 := by
  rw [expand_pair]
  let f := pairTerm r T R a W e U S
  have h : (∑ i, ∑ j, f i j) = -(∑ i, ∑ j, f i j) := by
    refine sum_comm.trans ?_
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun j _ => pair_swap r T R a W e U S j i
  have h' : (2 : ℂ_[3]) • (∑ i, ∑ j, f i j) = 0 := by
    rw [two_smul,← eq_neg_iff_add_eq_zero]
    exact h
  exact (smul_eq_zero.mp h').resolve_left (by norm_num)

end
end FullMoment.Forms

namespace FullMoment.Germ
open Dwork Finset
open scoped Classical
noncomputable section
variable {I : Type} [Fintype I]

section Matrix
variable {A B : Finset I → Type} [∀ s, AddCommGroup (A s)] [∀ s, Module K (A s)]
    [∀ s, AddCommGroup (B s)] [∀ s, Module K (B s)]

abbrev Level (I : Type) (d : ℕ) := {s : Finset I // s.card = d}

def levelMap (f : ∀ s, A s →ₗ[K] B s) (d : ℕ) : Coh.graded A d →ₗ[K] Coh.graded B d :=
  LinearMap.pi fun s => (f s.val).comp (LinearMap.proj s)

def matrixD (M : ∀ t s, A s →ₗ[K] A t) (d : ℕ) :
    Coh.graded A d →ₗ[K] Coh.graded A (d+1) :=
  LinearMap.pi fun t => ∑ s : Level I d, (M t.val s.val).comp (LinearMap.proj s)

omit [Fintype I] in
lemma levelMap_apply (f : ∀ s, A s →ₗ[K] B s) (d : ℕ) (x : Coh.graded A d) (s : Level I d) :
    levelMap f d x s = f s.val (x s) := rfl

lemma matrixD_apply (M : ∀ t s, A s →ₗ[K] A t) (d : ℕ)
    (x : Coh.graded A d) (t : Level I (d+1)) :
    matrixD M d x t = ∑ s : Level I d, M t.val s.val (x s) := by
  simp only [matrixD,LinearMap.pi_apply,LinearMap.sum_apply,LinearMap.comp_apply,
    LinearMap.proj_apply]

lemma matrix_natural {M : ∀ t s, A s →ₗ[K] A t} {N : ∀ t s, B s →ₗ[K] B t}
    (f : ∀ s, A s →ₗ[K] B s)
    (hf : ∀ t s x, f t (M t s x) = N t s (f s x)) (d : ℕ) (x : Coh.graded A d) :
    levelMap f (d+1) (matrixD M d x) = matrixD N d (levelMap f d x) := by
  funext t
  rw [levelMap_apply,matrixD_apply,matrixD_apply,map_sum]
  exact sum_congr rfl fun s _ => hf _ _ _

lemma matrix_squared {M : ∀ t s, A s →ₗ[K] A t}
    (h : ∀ u s x, ∑ t : Level I (s.card+1), M u t.val (M t.val s x) = 0) :
    Coh.SquareZero (matrixD M) := by
  intro d x
  funext u
  rw [matrixD_apply]
  simp_rw [matrixD_apply,map_sum]
  rw [sum_comm]
  refine sum_eq_zero fun s _ => ?_
  have hs := h u.val s.val (x s)
  rw [s.property] at hs
  exact hs

end Matrix

section Spectral
variable {X : Finset I → Type} {w : ∀ s, X s → PosReal}
    {U : FredFamily w} {z : K} {k : ℕ}

abbrev space (w : ∀ s, X s → PosReal) (s : Finset I) := WeightedC0 3 (X s) (w s)
abbrev Entries (w : ∀ s, X s → PosReal) := ∀ t s, space w s →ₗ[K] space w t

def Commutes (U : FredFamily w) (M : Entries w) : Prop :=
  ∀ t s x, M t s (U s x) = U t (M t s x)

omit [Fintype I] in
lemma Commutes.on_part {M : Entries w} (h : Commutes U M) (t s : Finset I)
    (x : space w s) (hx : x ∈ genEigenspace (U s) z k) :
    M t s x ∈ genEigenspace (U t) z k := by
  have he : ∀ x, M t s (((1 - z • U s)^k) x) = ((1 - z • U t)^k) (M t s x) := by
    clear hx
    induction k with
    | zero => simp
    | succ k ih =>
      intro y
      rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,
        sub_apply,sub_apply,one_apply_eq_self,one_apply_eq_self,
        smul_apply,smul_apply,map_sub,map_smul,h _ _,ih]
  change ((1 - z • U s)^k) x = 0 at hx
  change ((1 - z • U t)^k) (M t s x) = 0
  rw [← he,hx,map_zero]

def restrictEntry {M : Entries w} (h : Commutes U M) (z : K) (k : ℕ) (t s : Finset I) :
    genEigenspace (U s) z k →ₗ[K] genEigenspace (U t) z k :=
  (M t s).restrict (h.on_part t s)

def restrictD {M : Entries w} (h : Commutes U M) (z : K) (k : ℕ) : wedgeDiff U z k :=
  matrixD (restrictEntry h z k)

def toSpace (U : FredFamily w) (z : K) (k d : ℕ) :
    spectralWedge U z k d →ₗ[K] Coh.graded (space w) d :=
  levelMap (fun s => (genEigenspace (U s) z k).subtype) d

omit [Fintype I] in
lemma toSpace_injective (U : FredFamily w) (z : K) (k d : ℕ) :
    Function.Injective (toSpace U z k d) := by
  intro x y h
  exact funext fun s => Subtype.ext (congrFun h s)

lemma restrict_natural {M : Entries w} (h : Commutes U M) (d : ℕ)
    (x : spectralWedge U z k d) :
    toSpace U z k (d+1) (restrictD h z k d x) = matrixD M d (toSpace U z k d x) :=
  matrix_natural (M := restrictEntry h z k) (N := M)
    (fun s => (genEigenspace (U s) z k).subtype) (fun _ _ _ => rfl) d x

lemma restrict_squared {M : Entries w} (h : Commutes U M) (z : K) (k : ℕ)
    (hm : Coh.SquareZero (matrixD M)) : Coh.SquareZero (restrictD h z k) := by
  intro d x
  apply toSpace_injective U z k (d+1+1)
  rw [restrict_natural,restrict_natural,hm d,map_zero]

end Spectral
end
end FullMoment.Germ

namespace FullMoment.Forms
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Action Dwork Finset FullMoment.Germ
open scoped Classical
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J] {r l : Radius}

abbrev weights (I : Type) [Fintype I] (r : Radius) :=
  fun _ : Finset I => rad (I := I) 3 r

abbrev entries (r : Radius) (T R : Finset I) (a : J → K) (W : J → Index I)
    (e : Order I) : Entries (weights I r) :=
  fun U S => (coeff r T R a W e U S).toLinearMap

abbrev diff (r : Radius) (T R : Finset I) (a : J → K) (W : J → Index I)
    (e : Order I) := matrixD (entries r T R a W e)

lemma diff_squared (r : Radius) (T R : Finset I) (a : J → K) (W : J → Index I)
    (e : Order I) : Coh.SquareZero (diff r T R a W e) := by
  refine matrix_squared fun U S x => ?_
  have hh := DFunLike.congr_fun (coeff_squared r T R a W e U S) x
  rw [linearFamilySum_apply] at hh
  exact hh

variable {T R : Finset I} {a : J → K} {W : J → Index I} {e : Order I}
    {U : FredFamily (weights I r)}

def Compatible (U : FredFamily (weights I r)) (T R : Finset I) (a : J → K) (W : J → Index I)
    (e : Order I) : Prop :=
  ∀ V S, coeff r T R a W e V S * U S = U V * coeff r T R a W e V S

lemma Compatible.commutes (h : Compatible U T R a W e) : Commutes U (entries r T R a W e) :=
  fun V S x => DFunLike.congr_fun (h V S) x

def spectralDiff (h : Compatible U T R a W e) (z : K) (k : ℕ) : wedgeDiff U z k :=
  restrictD h.commutes z k

lemma spectral_squared (h : Compatible U T R a W e) (z : K) (k : ℕ) :
    Coh.SquareZero (spectralDiff h z k) :=
  restrict_squared h.commutes z k (diff_squared r T R a W e)

lemma spectral_natural (h : Compatible U T R a W e) {z : K} {k : ℕ} (d : ℕ)
    (x : spectralWedge U z k d) :
    toSpace U z k (d+1) (spectralDiff h z k d x) =
      diff r T R a W e d (toSpace U z k d x) :=
  restrict_natural h.commutes d x

lemma compatible_empty (h : ∀ V S, chainMap r a W T (sign e) V S * U S =
    U V * chainMap r a W T (sign e) V S) : Compatible U T ∅ a W e := by
  intro V S
  rw [coeff_empty]
  exact h V S

open Narrow

lemma down_natural (h : l.r ≤ r.r) (i : I) :
    (down 3 l i).comp (includeMap 3 I h) = (includeMap 3 I h).comp (down 3 r i) := by
  apply on_basis
  intro v
  change down 3 l i (includeMap 3 I h (basic 3 r v)) = includeMap 3 I h (down 3 r i (basic 3 r v))
  rw [inc_basic,down_basis,down_basis,inc_basic]

lemma shift_natural (h : l.r ≤ r.r) (T : Finset I) (i : I) :
    (shiftE 3 l T i).comp (includeMap 3 I h) = (includeMap 3 I h).comp (shiftE 3 r T i) := by
  apply on_basis
  intro v
  change shiftE 3 l T i (includeMap 3 I h (basic 3 r v)) =
    includeMap 3 I h (shiftE 3 r T i (basic 3 r v))
  simp only [inc_basic,shiftE,add_apply,E_basic,smul_apply,one_apply_eq_self,map_add,map_smul]

lemma plain_natural (h : l.r ≤ r.r) (T : Finset I) (a : J → K) (W : J → Index I) (i : I) :
    (plain l T a W i).comp (includeMap 3 I h) = (includeMap 3 I h).comp (plain r T a W i) := by
  rw [plain,plain,ContinuousLinearMap.add_comp,ContinuousLinearMap.comp_add,shift_natural,
    Reduction.map_before_sum,Reduction.map_after_sum]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [point,point,ContinuousLinearMap.smul_comp,ContinuousLinearMap.smul_comp,
    ContinuousLinearMap.comp_smul,ContinuousLinearMap.comp_smul,move_nat]

lemma simple_natural (h : l.r ≤ r.r) (T : Finset I) (a : J → K) (W : J → Index I) (i : I)
    (x : TSeries 3 I r) :
    includeMap 3 I h (simple r T a W i x) = simple l T a W i (includeMap 3 I h x) := by
  have hh := DFunLike.congr_fun (plain_natural h T a W i) x
  change plain l T a W i (includeMap 3 I h x) = includeMap 3 I h (plain r T a W i x) at hh
  rw [simple,simple]
  split
  · exact hh.symm
  · rw [mul_apply_eq_comp,mul_apply_eq_comp,hh]
    exact DFunLike.congr_fun (down_natural h i).symm _

lemma mixed_natural (h : l.r ≤ r.r) (T R : Finset I) (a : J → K) (W : J → Index I) (i : I)
    (x : TSeries 3 I r) :
    includeMap 3 I h (mixed r T R a W i x) = mixed l T R a W i (includeMap 3 I h x) := by
  rw [mixed,mixed]
  split
  · exact DFunLike.congr_fun (plain_natural h T a W i).symm x
  · exact simple_natural h T a W i x

lemma coeff_natural (h : l.r ≤ r.r) (T R : Finset I) (a : J → K) (W : J → Index I)
    (e : Order I) (U S : Finset I) (x : TSeries 3 I r) :
    includeMap 3 I h (coeff r T R a W e U S x) =
      coeff l T R a W e U S (includeMap 3 I h x) := by
  rw [coeff,coeff,linearFamilySum_apply,linearFamilySum_apply,
    map_sum]
  refine sum_congr rfl fun i _ => ?_
  split
  · rw [smul_apply,smul_apply,map_smul,mixed_natural]
  · simp

abbrev inclusion (I : Type) [Fintype I] (h : l.r ≤ r.r) :=
  levelMap (A := space (weights I r)) (B := space (weights I l))
    (fun _ => (includeMap 3 I h).toLinearMap)

lemma diff_natural (h : l.r ≤ r.r) (T R : Finset I) (a : J → K) (W : J → Index I)
    (e : Order I) (d : ℕ) (x : Coh.graded (space (weights I r)) d) :
    inclusion I h (d+1) (diff r T R a W e d x) = diff l T R a W e d (inclusion I h d x) :=
  matrix_natural (M := entries r T R a W e) (N := entries l T R a W e)
    (fun _ => (includeMap 3 I h).toLinearMap) (coeff_natural h T R a W e) d x

end
end FullMoment.Forms

namespace FullMoment.Coh
open Finset Module
open scoped Classical
noncomputable section

section
variable {K : Type*} [Field K] {ι : Type*} [Fintype ι]
    {E : ι → ℕ → Type*} [∀ i d, AddCommGroup (E i d)]
    [∀ i d, Module K (E i d)] [∀ i d, FiniteDimensional K (E i d)]
    {D : ∀ i d, E i d →ₗ[K] E i (d+1)}
    (h : ∀ i, SquareZero (D i)) (d : ℕ)

abbrev simultaneousCycles (D : ∀ i d, E i d →ₗ[K] E i (d+1)) (d : ℕ) :=
  ∀ i, LinearMap.ker (D i d)

abbrev simultaneousH (h : ∀ i, SquareZero (D i)) (d : ℕ) :=
  ∀ i, LinearMap.ker (D i d) ⧸
    LinearMap.range (Submodule.inclusion (boundary_le (h i) d))

def classMap : simultaneousCycles D d →ₗ[K] simultaneousH h d :=
  LinearMap.pi (fun i => (LinearMap.range (Submodule.inclusion (boundary_le (h i) d))).mkQ.comp
    (LinearMap.proj i))

omit [Fintype ι] [∀ i d, FiniteDimensional K (E i d)] in
lemma classMap_zero (x : simultaneousCycles D d) :
    classMap h d x = 0 ↔ ∀ i, (x i).val ∈ boundaries (D i) d := by
  constructor
  · intro hx i
    have hxi := congrFun hx i
    obtain ⟨a,ha⟩ := (Submodule.Quotient.mk_eq_zero (x := x i)
      (LinearMap.range (Submodule.inclusion (boundary_le (h i) d)))).mp hxi
    rw [← ha]
    exact a.property
  · intro hx
    funext i
    exact (Submodule.Quotient.mk_eq_zero _).mpr
      (show x i ∈ LinearMap.range (Submodule.inclusion (boundary_le (h i) d)) from
        ⟨⟨(x i).val,hx i⟩, rfl⟩)

omit [Fintype ι] [∀ i d, FiniteDimensional K (E i d)] in
lemma classMap_surj : Function.Surjective (classMap h d) := by
  intro x
  choose y hy using fun i =>
    (LinearMap.range (Submodule.inclusion (boundary_le (h i) d))).mkQ_surjective (x i)
  exact ⟨y,funext hy⟩

lemma simultaneous_dim :
    finrank K (simultaneousH h d) = ∑ i, hdim (D i) d := by
  unfold simultaneousH
  rw [finrank_pi_fintype]
  exact sum_congr rfl fun i _ => (hdim_quotient (h i) d).symm

include h in
lemma sum_hdim_detect {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (f : simultaneousCycles D d →ₗ[K] V)
    (hf : ∀ x, f x = 0 → ∀ i, (x i).val ∈ boundaries (D i) d) :
    (∑ i, hdim (D i) d) ≤ finrank K V := by
  have hker : LinearMap.ker f ≤ LinearMap.ker (classMap h d) :=
    fun x hx => (classMap_zero h d x).mpr (hf x hx)
  have he := LinearMap.finrank_range_add_finrank_ker (classMap h d)
  rw [LinearMap.range_eq_top.mpr (classMap_surj h d), finrank_top, simultaneous_dim] at he
  have h1 := LinearMap.finrank_range_add_finrank_ker f
  have h2 := Submodule.finrank_mono hker
  have h3 := Submodule.finrank_le (LinearMap.range f)
  omega

end

section

variable {K : Type*} [NontriviallyNormedField K] [CompleteSpace K]
    {W : Type*} [NormedAddCommGroup W] [NormedSpace K W]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace K V] [FiniteDimensional K V]
    {H : Type*} [AddCommGroup H] [Module K H] [FiniteDimensional K H]

lemma filtration_surj (P : W →ₗ[K] V) (hp : Continuous P)
    (π : V →ₗ[K] H) (hs : Function.Surjective (π.comp P))
    (F : ℕ → Submodule K W) (hm : Monotone F) (hd : Dense ((⨆ m, F m : Submodule K W) : Set W)) :
    ∃ m, Function.Surjective ((π.comp P).domRestrict (F m)) := by
  let L : ℕ →o Submodule K H := ⟨fun m => (F m).map (π.comp P),
    fun _ _ he => Submodule.map_mono (hm he)⟩
  let B : Submodule K H := ⨆ m, L m
  have he : B = ⊤ := by
    have hc : IsClosed (P ⁻¹' ((B.comap π : Submodule K V) : Set V)) :=
      (B.comap π).isClosed_of_finiteDimensional.preimage hp
    have hsub : ((⨆ m, F m : Submodule K W) : Set W) ⊆ P ⁻¹' ((B.comap π : Submodule K V) : Set V) := by
      intro x hx
      obtain ⟨m,hx⟩ := (Submodule.mem_iSup_of_directed F hm.directed_le).mp hx
      exact (le_iSup L m : L m ≤ B) ⟨x,hx,rfl⟩
    refine top_unique fun x _ => ?_
    obtain ⟨w,rfl⟩ := hs x
    exact closure_minimal hsub hc (hd w)
  obtain ⟨m,hf⟩ := Module.Finite.fg_top.stabilizes_of_iSup_eq L he
  refine ⟨m,LinearMap.range_eq_top.mp ?_⟩
  rw [LinearMap.range_domRestrict]
  exact hf.symm


lemma filtration_bound (P : W →ₗ[K] V) (hp : Continuous P)
    (π : V →ₗ[K] H) (hs : Function.Surjective (π.comp P))
    (F : ℕ → Submodule K W) [∀ m, FiniteDimensional K (F m)]
    (hm : Monotone F) (hd : Dense ((⨆ m, F m : Submodule K W) : Set W))
    (A : W →ₗ[K] W) (ha : ∀ m, ∀ x ∈ F m, A x ∈ F (m+1))
    (hk : ∀ x, π (P (A x)) = 0) {r s : ℕ}
    (hsize : ∀ m, finrank K (F m) = r * (1 + (s + 1) * m))
    (hh : ∀ m, finrank K (LinearMap.ker (A.domRestrict (F m))) ≤ r) :
    finrank K H ≤ r * (s + 2) := by
  obtain ⟨m,hq⟩ := filtration_surj P hp π hs F hm hd
  let f := (π.comp P).domRestrict (F (m+1))
  let g := A.restrict (ha m)
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨x,rfl⟩ := hq y
    exact ⟨⟨x.val,hm (Nat.le_succ m) x.property⟩,rfl⟩
  have he : LinearMap.range g ≤ LinearMap.ker f := by
    rintro _ ⟨x,rfl⟩
    exact hk x
  have hkg : LinearMap.ker g = LinearMap.ker (A.domRestrict (F m)) := by
    ext x
    exact ⟨fun hx => congrArg Subtype.val (show g x = 0 from hx),fun hx => Subtype.ext hx⟩
  have h1 := Submodule.finrank_mono he
  have h2 := LinearMap.finrank_range_add_finrank_ker g
  have h3 := LinearMap.finrank_range_add_finrank_ker f
  rw [hkg, hsize] at h2
  rw [LinearMap.range_eq_top.mpr hf, finrank_top, hsize] at h3
  have h4 := hh m
  have he' : r * (1 + (s + 1) * (m + 1)) + r = r * (1 + (s + 1) * m) + r * (s + 2) := by
    ring
  omega

end

section

variable {K : Type*} [NontriviallyNormedField K] [CompleteSpace K]
    {W : Type*} [NormedAddCommGroup W] [NormedSpace K W]
    {ι : Type*} [Fintype ι] {E : ι → ℕ → Type*} [∀ i d, NormedAddCommGroup (E i d)]
    [∀ i d, NormedSpace K (E i d)] [∀ i d, FiniteDimensional K (E i d)]
    {D : ∀ i d, E i d →ₗ[K] E i (d+1)}
    (h : ∀ i, SquareZero (D i)) (d : ℕ)

include h in
theorem sum_hdim_filtration
    (P : W →ₗ[K] simultaneousCycles D d) (hp : Continuous P)
    (hs : ∀ y : simultaneousCycles D d, ∃ w, ∀ i,
      (P w i).val - (y i).val ∈ boundaries (D i) d)
    (F : ℕ → Submodule K W) [∀ m, FiniteDimensional K (F m)]
    (hm : Monotone F) (hd : Dense ((⨆ m, F m : Submodule K W) : Set W))
    (A : W →ₗ[K] W) (ha : ∀ m, ∀ x ∈ F m, A x ∈ F (m+1))
    (hk : ∀ x i, (P (A x) i).val ∈ boundaries (D i) d) {r s : ℕ}
    (hsize : ∀ m, finrank K (F m) = r * (1 + (s + 1) * m))
    (hh : ∀ m, finrank K (LinearMap.ker (A.domRestrict (F m))) ≤ r) :
    (∑ i, hdim (D i) d) ≤ r * (s + 2) := by
  rw [← simultaneous_dim h d]
  apply filtration_bound P hp (classMap h d) _ F hm hd A ha _ hsize hh
  · intro x
    obtain ⟨y,rfl⟩ := classMap_surj h d x
    obtain ⟨w,hw⟩ := hs y
    refine ⟨w, ?_⟩
    have he := (classMap_zero h d (P w - y)).mpr hw
    rwa [map_sub, sub_eq_zero] at he
  · exact fun x => (classMap_zero h d _).mpr (hk x)

end

end
end FullMoment.Coh
