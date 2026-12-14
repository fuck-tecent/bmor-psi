import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series01
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series05
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series13
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series14
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series16
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series17
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Subspaces

-- Adapted for this bundle from SuperPolyChar2.Part41aInvariant. See entry for licenses and changes.
section Part41aInvariant
namespace SuperPolyChar2.Part41a

open Finset Polynomial
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27a3A GoldbachF2tExp2CorrAux.Part27b1A
open SuperPolyChar2.Part39a
open scoped Classical

section Pole

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

set_option maxHeartbeats 4000000 in
def offPole (P : K[X]) (U : Finset K[X]) (x : K[X] × K[X]) : Prop :=
  ∀ u ∈ U, ¬ P ∣ frobNormMapK x + u

omit [Fintype K] in
set_option maxHeartbeats 4000000 in
theorem offPole_shift {P : K[X]} {U : Finset K[X]} {h : K[X] × K[X]} (hh : P ∣ frobNormMapK h)
    (x : K[X] × K[X]) : offPole P U (x+h) ↔ offPole P U x := by
  unfold offPole
  simp_rw [frobNormMapK_add]
  apply forall_congr'
  intro u
  rw [show frobNormMapK x + frobNormMapK h + u = frobNormMapK h + (frobNormMapK x + u) by ring,
    dvd_add_right hh]

set_option maxHeartbeats 4000000 in
noncomputable def extendedLocal (P M : K[X]) (U : Finset K[X]) (x : K[X] × K[X]) : ℤ :=
  if offPole P U x then chiMultiPK M U P x else 1

set_option maxHeartbeats 4000000 in
private theorem deltaList_ite_invariant {G : Type*} [Add G] (p : G → Prop) [DecidablePred p]
    (ds : List G) (hp : ∀ h ∈ ds, ∀ x, p (x+h) ↔ p x) (f g : G → ℤ) (x : G) :
    deltaList ds (fun x => if p x then f x else g x) x =
      if p x then deltaList ds f x else deltaList ds g x := by
  induction ds generalizing f g x with
  | nil => rfl
  | cons h ds ih =>
    simp only [deltaList]
    have hfun : deltaOne h (fun y => if p y then f y else g y) =
        fun y => if p y then deltaOne h f y else deltaOne h g y := by
      ext y; simp only [deltaOne,hp h (List.mem_cons_self ..) y]; split_ifs <;> rfl
    rw [hfun,ih (fun d hd => hp d (List.mem_cons_of_mem _ hd))]

set_option maxHeartbeats 4000000 in
theorem extendedLocal_three {P M : K[X]} (hp : Irreducible P) (U : Finset K[X])
    {h₁ h₂ h₃ : K[X] × K[X]} (h₁P : P ∣ frobNormMapK h₁)
    (h₂P : P ∣ frobNormMapK h₂) (h₃P : P ∣ frobNormMapK h₃) (x : K[X] × K[X]) :
    deltaList [h₁,h₂,h₃] (extendedLocal P M U) x = 1 := by
  classical
  unfold extendedLocal
  rw [deltaList_ite_invariant]
  · rw [lem_3step_cubic_annihilation_local_plain_Fq hp h₁P h₂P h₃P x]
    by_cases h : offPole P U x
    · have h' : ∀ u ∈ U, ¬ P ∣ frobNormMapK x+u := h
      rw [ite_eq_left h,ite_eq_left h']
    · simp [h,deltaList,deltaOne]
  · intro h hh x
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hh
    rcases hh with rfl | rfl | rfl <;> apply offPole_shift <;> assumption

set_option maxHeartbeats 4000000 in
theorem chiMultiPK_eq_poleMask_mul_extended {P M : K[X]} (hp : Irreducible P) (U : Finset K[X])
    (x : K[X] × K[X]) :
    chiMultiPK M U P x = (if offPole P U x then (1:ℤ) else 0)*extendedLocal P M U x := by
  classical
  by_cases h : offPole P U x
  · simp [extendedLocal,h]
  · rw [ite_eq_right h,zero_mul]
    let _ : Fact (Irreducible P) := ⟨hp⟩
    let _ : CharP (AdjoinRoot P) 2 := charPAdjoinRootK P
    let _ : Fintype (AdjoinRoot P) := fintypeAdjoinRootK P
    unfold chiMultiPK
    rw [dite_eq_left hp]
    unfold chiMultiPKaux
    rw [ite_eq_left]
    rw [poleCoordK_mem_poleSetK_iff]
    simpa [offPole] using h

set_option maxHeartbeats 4000000 in
theorem abs_extendedLocal {P M : K[X]} (hp : Irreducible P) (U : Finset K[X])
    (x : K[X] × K[X]) : |extendedLocal P M U x| = 1 := by
  classical
  unfold extendedLocal
  split_ifs with h
  · let _ : Fact (Irreducible P) := ⟨hp⟩
    let _ : CharP (AdjoinRoot P) 2 := charPAdjoinRootK P
    let _ : Fintype (AdjoinRoot P) := fintypeAdjoinRootK P
    have h' : poleCoordK P x ∉ poleSetK P U := by
      rw [poleCoordK_mem_poleSetK_iff]; simpa [offPole] using h
    unfold chiMultiPK; rw [dite_eq_left hp]
    unfold chiMultiPKaux
    rw [ite_eq_right h',abs_signZ2_K]
  · simp

end Pole

section Mean

variable {G : Type*} [AddCommGroup G] [Fintype G]

noncomputable local instance binSubgroupFintype (H : AddSubgroup G) : Fintype H := Fintype.ofFinite H

set_option maxHeartbeats 4000000 in
private theorem avg_comm {X Y : Type*} [Fintype X] [Fintype Y] (f : X → Y → ℝ) :
    wAvg (fun x => wAvg (f x)) = wAvg (fun y => wAvg (fun x => f x y)) := by
  simp only [wAvg,←Finset.sum_div,div_div]
  rw [Finset.sum_comm,mul_comm]

set_option maxHeartbeats 4000000 in
private theorem avg_sq_le {X : Type*} [Fintype X] [Nonempty X] (f : X → ℝ) :
    (wAvg f)^2 ≤ wAvg (fun x => (f x)^2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset X) (fun _ => (1:ℝ)) f
  simp only [one_mul,one_pow, Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at h
  have hN : (0:ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  rw [wAvg,wAvg,div_pow,div_le_div_iff₀ (pow_pos hN _) hN]
  nlinarith only [mul_le_mul_of_nonneg_right h hN.le]

set_option maxHeartbeats 4000000 in
theorem mean_mono {X : Type*} [Fintype X] {f g : X → ℝ} (hle : ∀ x, f x ≤ g x) :
    wAvg f ≤ wAvg g := div_le_div_of_nonneg_right (Finset.sum_le_sum (fun x _ => hle x)) (Nat.cast_nonneg _)

set_option maxHeartbeats 4000000 in
theorem invariant_subgroup_cs (H : AddSubgroup G) (I f : G → ℝ) (hI : ∀ x, |I x| ≤ 1)
    (hInv : ∀ x (h:H), I (x+h.1) = I x) :
    (wAvg (fun x => I x*f x))^2 ≤ wAvg (fun h:H => wAvg (deltaOneR h.1 f)) := by
  classical
  let L (x : G) := wAvg (fun h:H => f (x+h.1))
  have hperiod (x : G) (h : H) : L (x+h.1)=L x := by
    unfold L wAvg
    congr 1
    apply Fintype.sum_equiv (Equiv.addLeft h)
    intro a; change f (x+h.1+a.1)=f (x+(h.1+a.1)); rw [add_assoc]
  have hshift (F : G → ℝ) (h : H) : wAvg (fun x => F (x+h.1)) = wAvg F := by
    unfold wAvg; congr 1; exact Fintype.sum_equiv (Equiv.addRight h.1) _ _ (fun _ => rfl)
  have heq (W : G → ℝ) (hw : ∀ x (h:H), W (x+h.1) = W x) :
      wAvg (fun x => W x*f x) = wAvg (fun x => W x*L x) := by
    have he (x : G) : W x * L x = wAvg (fun h:H => W x*f (x+h.1)) := by
      simp only [L,wAvg,←mul_div_assoc,Finset.mul_sum]
    simp_rw [he]
    rw [avg_comm]
    have hx (h:H) : wAvg (fun x => W x*f (x+h.1)) = wAvg (fun x => W x*f x) := by
      simpa only [hw] using hshift (fun x => W x*f x) h
    simp_rw [hx]
    simp [wAvg]
  rw [heq I hInv]
  apply (avg_sq_le _).trans
  have hsq (x : G) : (I x*L x)^2 ≤ (L x)^2 := by
    rw [mul_pow]
    have hle : I x ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith only [hI x,abs_nonneg (I x)]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hle (sq_nonneg (L x))
  apply (mean_mono hsq).trans_eq
  have hx := heq L hperiod
  simp only [←sq] at hx
  rw [←hx]
  rw [avg_comm]
  unfold deltaOneR
  apply congrArg wAvg
  funext x
  simp only [L,wAvg,mul_comm (f x),div_mul_eq_mul_div,Finset.sum_mul]

set_option maxHeartbeats 4000000 in
private theorem cs_step (H : AddSubgroup G) (f : G → ℝ) :
    (wAvg f)^2 ≤ wAvg (fun h:H => wAvg (deltaOneR h.1 f)) := by
  simpa only [one_mul] using invariant_subgroup_cs H (fun _ => 1) f (by intro; norm_num) (by intros; rfl)

set_option maxHeartbeats 4000000 in
theorem invariant_three_step (H : AddSubgroup G) (I f : G → ℝ) (hI : ∀ x, |I x| ≤ 1)
    (hInv : ∀ x (h:H), I (x+h.1) = I x) :
    (wAvg (fun x => I x*f x))^8 ≤
      wAvg (fun a:H => wAvg (fun b:H => wAvg (fun c:H =>
        wAvg (deltaListR [a.1,b.1,c.1] f)))) := by
  have e₁ := invariant_subgroup_cs H I f hI hInv
  have e₂ := (pow_le_pow_left₀ (sq_nonneg _) e₁ 2).trans
    ((avg_sq_le _).trans (mean_mono (fun a:H => cs_step H (deltaOneR a.1 f))))
  have e₃ := (pow_le_pow_left₀ (sq_nonneg _) e₂ 2).trans
    ((avg_sq_le _).trans (mean_mono (fun a:H => (avg_sq_le _).trans
      (mean_mono (fun b:H => cs_step H (deltaOneR b.1 (deltaOneR a.1 f)))))))
  simpa only [←pow_mul,deltaListR] using e₃

set_option maxHeartbeats 4000000 in
theorem delta_product {A : Type*} [Add A] (ds : List A) (f g : A → ℝ) (x : A) :
    deltaListR ds (fun y => f y*g y) x = deltaListR ds f x * deltaListR ds g x := by
  induction ds generalizing f g x with
  | nil => rfl
  | cons d ds ih =>
    have e : deltaOneR d (fun y => f y*g y) = fun y => deltaOneR d f y*deltaOneR d g y := by
      funext y; dsimp [deltaOneR]; ring
    simp only [deltaListR,e,ih]

set_option maxHeartbeats 4000000 in
theorem delta_append {A : Type*} [Add A] (xs ys : List A) (f : A → ℝ) :
    deltaListR (xs++ys) f = deltaListR ys (deltaListR xs f) := by
  induction xs generalizing f with
  | nil => rfl
  | cons h xs ih => exact ih (deltaOneR h f)

omit [Fintype G] in
set_option maxHeartbeats 4000000 in
private theorem diff_comm (u v : G) (f : G → ℝ) :
    deltaOneR u (deltaOneR v f) = deltaOneR v (deltaOneR u f) := by
  funext x
  simp only [deltaOneR,show x+u+v=x+v+u by abel]
  ring

omit [Fintype G] in
set_option maxHeartbeats 4000000 in
theorem delta_commute (xs ys : List G) (f : G → ℝ) :
    deltaListR xs (deltaListR ys f) = deltaListR ys (deltaListR xs f) := by
  have step (u : G) (ds : List G) (g : G → ℝ) :
      deltaOneR u (deltaListR ds g) = deltaListR ds (deltaOneR u g) := by
    induction ds generalizing g with
    | nil => rfl
    | cons v ds ih => rw [deltaListR,deltaListR,ih,diff_comm]
  induction xs generalizing f with
  | nil => rfl
  | cons u xs ih => rw [deltaListR,deltaListR,step,ih]

omit [Fintype G] in
set_option maxHeartbeats 4000000 in
theorem delta_invariant (H : AddSubgroup G) (ds : List G) (f : G → ℝ)
    (hi : ∀ x (h:H), f (x+h.1) = f x) (x : G) (h : H) :
    deltaListR ds f (x+h.1) = deltaListR ds f x := by
  induction ds generalizing f x with
  | nil => exact hi x h
  | cons u ds ih =>
    apply ih
    intro x h
    simp only [deltaOneR,hi,show x+h.1+u=x+u+h.1 by abel]

omit [Fintype G] in
set_option maxHeartbeats 4000000 in
theorem delta_abs_le (ds : List G) (f : G → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    ∀ x, |deltaListR ds f x| ≤ 1 := by
  induction ds generalizing f with
  | nil => exact hf
  | cons h ds ih =>
    apply ih
    intro x
    rw [deltaOneR,abs_mul]
    exact (mul_le_mul (hf x) (hf (x+h)) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

omit [Fintype G] in
set_option maxHeartbeats 4000000 in
private theorem delta_one (ds : List G) : deltaListR ds (fun _ : G => 1) = fun _ => 1 := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    have e : deltaOneR d (fun _ : G => 1) = fun _ => 1 := by funext; simp [deltaOneR]
    simpa only [deltaListR,e] using ih

structure Bin (G : Type*) [AddCommGroup G] where
  subgroup : AddSubgroup G
  mask : G → ℝ
  phase : G → ℝ
  mask_abs : ∀ x, |mask x| ≤ 1
  mask_inv : ∀ x (h:subgroup), mask (x+h.1) = mask x
  phase_cube : ∀ a b c : subgroup, deltaListR [a.1,b.1,c.1] phase = fun _ => 1

set_option maxHeartbeats 4000000 in
def withBins : List (Bin G) → (G → ℝ) → G → ℝ
  | [], f => f
  | b::bs, f => fun x => b.mask x*(b.phase x * withBins bs f x)

set_option maxHeartbeats 4000000 in
noncomputable def boxMean : List (Bin G) → List G → (G → ℝ) → ℝ
  | [], ds, f => wAvg (deltaListR ds f)
  | b::bs, ds, f => wAvg (fun u : b.subgroup => wAvg (fun v : b.subgroup =>
      wAvg (fun w : b.subgroup => boxMean bs (ds++[u.1,v.1,w.1]) f)))

set_option maxHeartbeats 4000000 in
private theorem eighth_mean_le {X : Type*} [Fintype X] [Nonempty X] (f : X → ℝ) :
    (wAvg f)^8 ≤ wAvg (fun x => f x ^ 8) := by
  have h₂ := avg_sq_le f
  have h₄ := (pow_le_pow_left₀ (sq_nonneg _) h₂ 2).trans (avg_sq_le _)
  have h₈ := (pow_le_pow_left₀ (sq_nonneg _) h₄ 2).trans (avg_sq_le _)
  simpa only [←pow_mul] using h₈

set_option maxHeartbeats 4000000 in
private theorem power_mean_le {X : Type*} [Fintype X] [Nonempty X] (f : X → ℝ) (t : ℕ) :
    (wAvg f)^(8^t) ≤ wAvg (fun x => f x^(8^t)) := by
  induction t generalizing f with
  | zero => simp
  | succ t ih =>
    rw [show 8^(t+1) = 8*(8^t) by rw [pow_succ,Nat.mul_comm]]
    simp only [pow_mul]
    exact (pow_le_pow_left₀ (by positivity) (eighth_mean_le f) _).trans (ih _)

set_option maxHeartbeats 4000000 in
theorem remove_invariant_bins (bs : List (Bin G)) (ds : List G) (f : G → ℝ) :
    (wAvg (deltaListR ds (withBins bs f)))^(8^bs.length) ≤ boxMean bs ds f := by
  induction bs generalizing ds with
  | nil => simp [withBins,boxMean]
  | cons b bs ih =>
    let k := 8^bs.length
    let G₀ := withBins bs f
    let F := fun x => deltaListR ds b.phase x * deltaListR ds G₀ x
    have hstep := invariant_three_step b.subgroup (deltaListR ds b.mask) F
      (delta_abs_le ds b.mask b.mask_abs) (delta_invariant b.subgroup ds b.mask b.mask_inv)
    have he (u v w : b.subgroup) :
        deltaListR [u.1,v.1,w.1] F = deltaListR (ds++[u.1,v.1,w.1]) G₀ := by
      funext x
      rw [show F = (fun x => deltaListR ds b.phase x * deltaListR ds G₀ x) by rfl,
        delta_product,delta_commute [u.1,v.1,w.1] ds b.phase,b.phase_cube,delta_one,one_mul,delta_append]
    simp_rw [he] at hstep
    have hrepr : deltaListR ds (withBins (b::bs) f) =
        fun x => deltaListR ds b.mask x * F x := by
      funext x; change deltaListR ds (fun y => b.mask y*(b.phase y * G₀ y)) x = _
      rw [delta_product,delta_product]
    rw [hrepr,List.length_cons,show 8^(bs.length+1)=8*k by dsimp only [k]; rw [pow_succ,Nat.mul_comm],pow_mul]
    apply (pow_le_pow_left₀ (by positivity) hstep k).trans
    apply (power_mean_le _ bs.length).trans
    apply mean_mono; intro u
    apply (power_mean_le _ bs.length).trans
    apply mean_mono; intro v
    apply (power_mean_le _ bs.length).trans
    exact mean_mono (fun w => ih (ds++[u.1,v.1,w.1]))

set_option maxHeartbeats 4000000 in
private noncomputable def listMean : List (AddSubgroup G) → List G → (List G → ℝ) → ℝ
  | [], ds, f => f ds
  | H::Hs, ds, f => wAvg (fun u : H => listMean Hs (ds++[u.1]) f)

set_option maxHeartbeats 4000000 in
private theorem listMean_mono (Hs : List (AddSubgroup G)) (ds : List G) {f g : List G → ℝ}
    (h : ∀ x, f x ≤ g x) : listMean Hs ds f ≤ listMean Hs ds g := by
  induction Hs generalizing ds with
  | nil => exact h ds
  | cons H Hs ih => exact mean_mono (fun u : H => ih (ds++[u.1]))

set_option maxHeartbeats 4000000 in
def binDirs (bs : List (Bin G)) : List (AddSubgroup G) :=
  bs.flatMap (fun b => [b.subgroup,b.subgroup,b.subgroup])

set_option maxHeartbeats 4000000 in
private theorem boxMean_eq_listMean (bs : List (Bin G)) (ds : List G) (f : G → ℝ) :
    boxMean bs ds f = listMean (binDirs bs) ds (fun l => wAvg (deltaListR l f)) := by
  induction bs generalizing ds with
  | nil => rfl
  | cons b bs ih => simp [binDirs,boxMean,listMean,ih]

set_option maxHeartbeats 4000000 in
private theorem listMean_eq [DecidableEq G] (Hs : List (AddSubgroup G)) (ds : List G) (f : List G → ℝ) :
    listMean Hs ds f = (Hs.map (fun Y => (1:ℝ)/(subgroupCard Y:ℝ))).prod *
      ∑ t ∈ listProd Hs, f (ds++t) := by
  classical
  induction Hs generalizing ds with
  | nil => simp [listMean,listProd]
  | cons H Hs ih =>
    simp only [listMean,wAvg,ih,List.map_cons,List.prod_cons,sum_listProd_cons]
    simp only [List.append_assoc,List.cons_append,List.nil_append]
    let W := (Hs.map (fun Y => (1:ℝ)/(subgroupCard Y:ℝ))).prod
    let A (u:G) := ∑ t ∈ listProd Hs, f (ds++u::t)
    change (∑ u:H, W * A u.1)/_ = (1/_*W) * ∑ u ∈_, A u
    rw [←Finset.mul_sum, ←Finset.sum_subtype (Finset.univ.filter (· ∈ H)) (fun _ => by simp) A]
    have hcard : subgroupCard H = Fintype.card H := by
      rw [subgroupCard_eq_fintype_card]
      exact congrArg (@Fintype.card H) (Subsingleton.elim _ _)
    rw [hcard]; ring

set_option maxHeartbeats 4000000 in
theorem bins_bound [DecidableEq G] (bs : List (Bin G)) (f : G → ℝ) :
    |wAvg (withBins bs f)|^(8^bs.length) ≤
      ((bs.flatMap (fun b => [b.subgroup,b.subgroup,b.subgroup])).map
        (fun Y => (1:ℝ)/(subgroupCard Y:ℝ))).prod *
      ∑ ds ∈ listProd (bs.flatMap (fun b => [b.subgroup,b.subgroup,b.subgroup])), |wAvg (deltaListR ds f)| := by
  calc
    _ ≤ listMean (binDirs bs) [] (fun ds => |wAvg (deltaListR ds f)|) := by
      cases bs with
      | nil => simp [withBins,binDirs,listMean,deltaListR]
      | cons b bs =>
        have he : Even (8^(b::bs).length) := by
          rw [List.length_cons,pow_succ]
          exact (by decide : Even 8).mul_left _
        rw [he.pow_abs]
        apply (remove_invariant_bins (b::bs) [] f).trans
        rw [boxMean_eq_listMean]
        exact listMean_mono _ _ (fun _ => le_abs_self _)
    _ = _ := by
      simpa only [List.nil_append,binDirs] using
        listMean_eq (binDirs bs) [] (fun ds => |wAvg (deltaListR ds f)|)

set_option maxHeartbeats 4000000 in
theorem first_bin_bound [DecidableEq G] (H : AddSubgroup G) (I : G → ℝ)
    (hI : ∀ x, |I x| ≤ 1) (hi : ∀ x (h:H), I (x+h.1)=I x)
    (bs : List (Bin G)) (f : G → ℝ) :
    |wAvg (fun x => I x * withBins bs f x)|^(2*8^bs.length) ≤
      ((H::binDirs bs).map (fun Y => (1:ℝ)/(subgroupCard Y:ℝ))).prod *
        ∑ ds ∈ listProd (H::binDirs bs), |wAvg (deltaListR ds f)| := by
  classical
  rw [pow_mul,sq_abs]
  apply (pow_le_pow_left₀ (sq_nonneg _) (invariant_subgroup_cs H I _ hI hi) _).trans
  apply (power_mean_le _ bs.length).trans
  have h (u:H) : (wAvg (deltaOneR u.1 (withBins bs f)))^(8^bs.length) ≤
      listMean (binDirs bs) [u.1] (fun ds => |wAvg (deltaListR ds f)|) := by
    apply (remove_invariant_bins bs [u.1] f).trans
    rw [boxMean_eq_listMean]
    exact listMean_mono _ _ (fun _ => le_abs_self _)
  apply (mean_mono h).trans_eq
  simpa only [listMean,List.nil_append] using
    listMean_eq (H::binDirs bs) [] (fun ds => |wAvg (deltaListR ds f)|)

end Mean

section ArithmeticBin

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

set_option maxHeartbeats 4000000 in
def binSubgroup (m : ℕ) (B : K[X]) : AddSubgroup (degreeLT K m) := {
  carrier := {x | B ∣ x.1}
  zero_mem' := dvd_zero _, add_mem' := fun h₁ h₂ => dvd_add h₁ h₂
  neg_mem' := fun hx => dvd_neg.mpr hx }

structure PrimeFactor (K : Type*) [Field K] where
  prime : K[X]
  conductor : K[X]
  shifts : Finset K[X]
  slope : K[X]
  offset : K[X]
  irreducible : Irreducible prime

set_option maxHeartbeats 4000000 in
noncomputable def localArg (j : PrimeFactor K) (x : K[X]) : K[X] × K[X] :=
  splitPairK (j.offset+j.slope*x)

set_option maxHeartbeats 4000000 in
private theorem delta_affine_reindex {G L : Type*} [Add G] [Add L] (A D : G → L)
    (hA : ∀ x h, A (x+h) = A x + D h) (ds : List G) (f : L → ℤ) (x : G) :
    deltaList ds (fun x => f (A x)) x = deltaList (ds.map D) f (A x) := by
  induction ds generalizing f x with
  | nil => rfl
  | cons h ds ih =>
    have e : deltaOne h (fun x => f (A x)) = fun x => deltaOne (D h) f (A x) := by
      funext y; simp [deltaOne,hA]
    simp only [deltaList_cons,List.map_cons,e,ih]

set_option maxHeartbeats 4000000 in
private theorem localArg_add (j : PrimeFactor K) (x h : K[X]) :
    localArg j (x+h) = localArg j x + splitPairK (j.slope*h) := by
  simp only [localArg,mul_add,←add_assoc,splitPairK_add]

set_option maxHeartbeats 4000000 in
private theorem delta_prod {G ι : Type*} [Add G] (ds : List G) (s : Finset ι)
    (f : ι → G → ℝ) (x : G) :
    deltaListR ds (fun y => ∏ i ∈ s, f i y) x = ∏ i ∈ s, deltaListR ds (f i) x := by
  classical
  induction ds generalizing f x with
  | nil => rfl
  | cons h ds ih =>
    have e : deltaOneR h (fun y => ∏ i ∈ s, f i y) = fun y => ∏ i ∈ s, deltaOneR h (f i) y := by
      funext y; simp only [deltaOneR,Finset.prod_mul_distrib]
    simp only [deltaListR,e,ih]

noncomputable local instance polynomialBoxFintype (m : ℕ) : Fintype (degreeLT K m) := fintypeDegreeLTK K m

set_option maxHeartbeats 4000000 in
noncomputable def polynomialBin {ι : Type*} (m : ℕ) (B : K[X]) (s : Finset ι)
    (F : ι → PrimeFactor K) (hB : ∀ i ∈ s, (F i).prime ∣ B) : Bin (degreeLT K m) where
  subgroup := binSubgroup m B
  mask x := ∏ i ∈ s, if offPole (F i).prime (F i).shifts (localArg (F i) x.1) then (1:ℝ) else 0
  phase x := ∏ i ∈ s, (extendedLocal (F i).prime (F i).conductor (F i).shifts (localArg (F i) x.1) : ℝ)
  mask_abs x := by
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => by split_ifs <;> norm_num)
  mask_inv x h := by
    apply Finset.prod_congr rfl
    intro i hi
    have hd : (F i).prime ∣ (F i).slope * h.1.1 := dvd_mul_of_dvd_right (dvd_trans (hB i hi) h.2) _
    have hfn : (F i).prime ∣ frobNormMapK (splitPairK ((F i).slope*h.1.1)) := by
      rwa [frobNormMapK_splitPairK]
    change (if offPole _ _ (localArg (F i) (x.1+h.1.1)) then _ else _) = _
    rw [localArg_add,offPole_shift hfn]
  phase_cube a b c := by
    funext x
    rw [delta_prod]
    apply Finset.prod_eq_one
    intro i hi
    let f := F i
    let lin (y : degreeLT K m) := splitPairK (f.slope*y.1)
    have htrans (y z : degreeLT K m) : localArg f (y+z).1 = localArg f y.1 + lin z :=
      localArg_add f y.1 z.1
    have hd (y : binSubgroup m B) : f.prime ∣ frobNormMapK (lin y.1) := by
      rw [show lin y.1=splitPairK (f.slope*y.1.1) by rfl,frobNormMapK_splitPairK]
      exact dvd_mul_of_dvd_right (dvd_trans (hB i hi) y.2) _
    rw [deltaListR_intCast, delta_affine_reindex (fun y : degreeLT K m => localArg f y.1) lin htrans]
    simp only [List.map_cons,List.map_nil]
    exact_mod_cast extendedLocal_three (M := f.conductor) f.irreducible f.shifts (hd a) (hd b) (hd c)
      (localArg f x.1)

set_option maxHeartbeats 4000000 in
theorem polynomialBin_factorization {ι : Type*} (m : ℕ) (B : K[X]) (s : Finset ι)
    (F : ι → PrimeFactor K) (hB : ∀ i ∈ s, (F i).prime ∣ B) (x : degreeLT K m) :
    (polynomialBin m B s F hB).mask x * (polynomialBin m B s F hB).phase x =
      ∏ i ∈ s, (chiMultiPK (F i).conductor (F i).shifts (F i).prime (localArg (F i) x.1) : ℝ) := by
  classical
  change (∏ i ∈ s, _) * (∏ i ∈ s, _) = _
  rw [←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [chiMultiPK_eq_poleMask_mul_extended (F i).irreducible,Int.cast_mul]
  split_ifs <;> simp

end ArithmeticBin

section TwoDimensional

open GoldbachF2tExp2CorrAux.Part27a2A GoldbachF2tExp2CorrAux.Part27a2B GoldbachF2tExp2CorrAux.Part27b1
open SuperPolyChar2.Part32b

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

set_option maxHeartbeats 4000000 in
private noncomputable def genArg (D : GenLamFibreSplitDataK K) (P : K[X]) (x : GBoxK K D.α D.β) :=
  genLamAffineK (D.compLam P) (D.compCaff P) (D.x₀ + gboxValK x)

set_option maxHeartbeats 4000000 in
private noncomputable def genShift (D : GenLamFibreSplitDataK K) (P : K[X]) (x : GBoxK K D.α D.β) :=
  genLamLinearK (D.compLam P) (gboxValK x)

set_option maxHeartbeats 4000000 in
private theorem genArg_add (D : GenLamFibreSplitDataK K) (P : K[X]) (x y : GBoxK K D.α D.β) :
    genArg D P (x+y) = genArg D P x + genShift D P y := by
  rw [genArg,gboxValK_add,←add_assoc,genLamAffineK_add]; rfl

set_option maxHeartbeats 4000000 in
private theorem genShift_dvd (D : GenLamFibreSplitDataK K) (r : Fin D.t)
    {P : K[X]} (hP : P ∈ irredSuppK (D.B r)) (y : subgroupFNK D.α D.β (D.B r)) :
    P ∣ frobNormMapK (genShift D P y.1) := by
  rw [genShift,frobNormMapK_genLamLinearK]
  exact dvd_mul_of_dvd_right (dvd_trans ((mem_irredSuppK_iff (D.hBm r).ne_zero).mp hP).2.2 y.2) _

set_option maxHeartbeats 4000000 in
noncomputable def genLamBin (D : GenLamFibreSplitDataK K) (r : Fin D.t) : Bin (GBoxK K D.α D.β) where
  subgroup := subgroupFNK D.α D.β (D.B r)
  mask x := ∏ P ∈ irredSuppK (D.B r), if offPole P (D.compU P) (genArg D P x) then (1:ℝ) else 0
  phase x := ∏ P ∈ irredSuppK (D.B r), (extendedLocal P (D.compM P) (D.compU P) (genArg D P x) : ℝ)
  mask_abs x := by
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => by split_ifs <;> norm_num)
  mask_inv x y := by
    apply Finset.prod_congr rfl
    intro P hP
    rw [genArg_add,offPole_shift (genShift_dvd D r hP y)]
  phase_cube a b c := by
    funext x; rw [delta_prod]
    apply Finset.prod_eq_one
    intro P hP
    rw [deltaListR_intCast,delta_affine_reindex (genArg D P) (genShift D P) (genArg_add D P)]
    simp only [List.map_cons,List.map_nil]
    exact_mod_cast extendedLocal_three (M := D.compM P) (irreducible_of_mem_irredSuppK hP)
      (D.compU P) (genShift_dvd D r hP a) (genShift_dvd D r hP b) (genShift_dvd D r hP c) (genArg D P x)

set_option maxHeartbeats 4000000 in
theorem genLamBin_factorization (D : GenLamFibreSplitDataK K) (r : Fin D.t) (x : GBoxK K D.α D.β) :
    (genLamBin D r).mask x * (genLamBin D r).phase x =
      (chiProdK_genLam D.compLam D.compCaff D.compM D.compU (D.B r) (D.x₀ + gboxValK x) : ℝ) := by
  change (∏ P ∈ irredSuppK (D.B r), _) * (∏ P ∈ irredSuppK (D.B r), _) = _
  rw [←Finset.prod_mul_distrib,chiProdK_genLam,Int.cast_prod]
  apply Finset.prod_congr rfl
  intro P hP
  rw [chiMultiPK_genLam,chiMultiPK_eq_poleMask_mul_extended (irreducible_of_mem_irredSuppK hP),Int.cast_mul]
  unfold genArg
  split_ifs <;> simp

set_option maxHeartbeats 4000000 in
private theorem withBins_eq (D : GenLamFibreSplitDataK K) (rs : List (Fin D.t))
    (f : GBoxK K D.α D.β → ℝ) (x : GBoxK K D.α D.β) :
    withBins (rs.map (genLamBin D)) f x =
      (rs.map (fun r => (chiProdK_genLam D.compLam D.compCaff D.compM D.compU (D.B r)
        (D.x₀ + gboxValK x) : ℝ))).prod * f x := by
  induction rs with
  | nil => simp [withBins]
  | cons r rs ih =>
    simp only [List.map_cons,List.prod_cons,withBins,ih]
    rw [←mul_assoc ((genLamBin D r).mask x),genLamBin_factorization]
    ring

set_option maxHeartbeats 4000000 in
theorem walsh_cube_constant {G : Type*} [AddCommGroup G] (χ : G →+ ZMod 2)
    {ds : List G} (hne : ds ≠ []) :
    ∃ s : ℤ, |s|=1 ∧ deltaList ds (fun x => GoldbachF2tExp2CorrAux.Part1.signZ2 (χ x)) = fun _ => s := by
  cases ds with
  | nil => exact False.elim (hne rfl)
  | cons h ds =>
    have hc (l : List G) (s : ℤ) (hs : |s|=1) :
        ∃ t : ℤ, |t|=1 ∧ deltaList l (fun _ => s) = fun _ => t := by
      induction l generalizing s with
      | nil => exact ⟨s,hs,rfl⟩
      | cons a l ih => exact ih (s*s) (by rw [abs_mul,hs,one_mul])
    have he : deltaOne h (fun x => GoldbachF2tExp2CorrAux.Part1.signZ2 (χ x)) =
        fun _ => GoldbachF2tExp2CorrAux.Part1.signZ2 (χ h) := by
      funext x; rw [deltaOne,← GoldbachF2tExp2CorrAux.Part1.signZ2_add,map_add,←add_assoc,
        CharTwo.add_self_eq_zero,zero_add]
    rw [deltaList_cons,he]
    exact hc ds _ (abs_signZ2_K _)

set_option maxHeartbeats 4000000 in
theorem genLam_zero_pole_walsh_bound (D : GenLamFibreSplitDataK K) (χ : (K[X] × K[X]) →+ ZMod 2) :
    (|(subBoxSumK_genLam_walsh D χ : ℝ)| / (qK K:ℝ)^D.mBox)^(2^D.kSteps) ≤
      Real.sqrt (D.diagTerm+D.divTerm+D.stabTerm+D.walshTerm) := by
  classical
  let _ : Fintype (GBoxK K D.α D.β) := fintypeGBoxK K D.α D.β
  let bs := (List.finRange D.t).map (genLamBin D)
  let H := subgroupRK D.α D.β D.R
  let I (g : GBoxK K D.α D.β) := (D.fR (D.x₀ + gboxValK g) : ℝ)
  let Q := chiProdK_genLam D.compLam D.compCaff D.compM D.compU D.Qstar
  let W (x : K[X] × K[X]) := GoldbachF2tExp2CorrAux.Part1.signZ2 (χ x)
  let N x := W x * Q x
  let F (g : GBoxK K D.α D.β) := (N (D.x₀ + gboxValK g) : ℝ)
  have hs (f : (K[X] × K[X]) → ℝ) :
      (∑ g : GBoxK K D.α D.β, f (D.x₀+gboxValK g)) = ∑ x ∈ subBoxK D.α D.β D.x₀, f x := by
    unfold subBoxK
    rw [Finset.sum_image]
    · rfl
    · intro _ _ _ _ eq
      exact Prod.ext (Subtype.ext (add_left_cancel (congrArg Prod.fst eq)))
        (Subtype.ext (add_left_cancel (congrArg Prod.snd eq)))
  have hg : (Fintype.card (GBoxK K D.α D.β):ℝ) = (qK K:ℝ)^D.mBox := by
    change (@Fintype.card _ (fintypeGBoxK K D.α D.β):ℝ) = _
    unfold fintypeGBoxK GenLamFibreSplitDataK.mBox
    rw [Fintype.card_prod, card_degreeLTK, card_degreeLTK, ←pow_add]; exact_mod_cast rfl
  have hf : wAvg (fun x => I x * withBins bs F x) = (subBoxSumK_genLam_walsh D χ:ℝ)/(qK K:ℝ)^D.mBox := by
    rw [wAvg,hg]
    congr 1
    dsimp only [bs,I,F]
    simp_rw [withBins_eq,←Fin.prod_univ_def]
    rw [hs (fun x => (D.fR x:ℝ)*((∏ r : Fin D.t, (chiProdK_genLam D.compLam D.compCaff D.compM
      D.compU (D.B r) x:ℝ))*(N x:ℝ)))]
    unfold subBoxSumK_genLam_walsh N W Q; push_cast
    apply Finset.sum_congr rfl
    intro x _; ring
  have hI (x) : |I x| ≤ 1 := by dsimp [I]; exact_mod_cast D.hfR_abs _
  have hi (g : GBoxK K D.α D.β) (h:H) : I (g+h.1)=I g := by
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := h.2
    unfold I
    have eq : D.x₀+gboxValK (g+h.1) =
        ((D.x₀+gboxValK g).1+D.R*a,(D.x₀+gboxValK g).2+D.R*b) := by
      ext <;> simp [gboxValK,ha,hb,add_assoc]
    rw [eq,D.hfR_inv]
  have hleaf (ds : List (GBoxK K D.α D.β)) :
      wAvg (deltaListR ds F) =
        (∑ x ∈ subBoxK D.α D.β D.x₀, (deltaList (ds.map gboxValK) N x : ℝ))/(qK K:ℝ)^D.mBox := by
    rw [wAvg,hg]; congr 1
    have eq (g) : deltaListR ds F g = (deltaList (ds.map gboxValK) N (D.x₀+gboxValK g):ℝ) := by
      rw [show F = (fun g => (N (D.x₀+gboxValK g):ℝ)) by rfl,deltaListR_intCast]
      rw [delta_affine_reindex (fun y : GBoxK K D.α D.β => D.x₀+gboxValK y) gboxValK
        (fun _ _ => by rw [gboxValK_add,add_assoc])]
    simp_rw [eq]; exact hs (fun x => (deltaList (ds.map gboxValK) N x : ℝ))
  have hdirs : binDirs bs = binSubgroupListK_genLam D := by
    simp [bs,binDirs,binSubgroupListK_genLam,genLamBin,List.flatMap_map]
  have he : 2*8^bs.length = 2^D.kSteps := by
    simp only [bs,List.length_map,List.length_finRange,GenLamFibreSplitDataK.kSteps,pow_succ,
      pow_mul,show (2:ℕ)^3=8 by decide,Nat.mul_comm 2]
  have hh := first_bin_bound H I hI hi bs F
  rw [hf,abs_div,abs_of_pos (pow_pos (qK_cast_pos (K := K)) _),he,hdirs] at hh
  simp_rw [hleaf] at hh
  refine hh.trans (le_of_eq ?_ |>.trans (Real.le_sqrt_of_sq_le (vdc_final_Qstar_genLam_K D)))
  congr 1
  apply Finset.sum_congr rfl
  intro ds hds
  have hn : ds.map gboxValK ≠ [] := by
    have e := mem_listProd_length hds
    intro h
    have h' := List.map_eq_nil_iff.mp h
    simp [h'] at e
  obtain ⟨s,hs,hc⟩ := walsh_cube_constant χ hn
  have eq (x) : (deltaList (ds.map gboxValK) N x : ℝ) = s * (deltaList (ds.map gboxValK) Q x : ℝ) := by
    dsimp only [N,W]; rw [deltaList_mul,hc,Int.cast_mul]
  simp_rw [eq]
  rw [←Finset.mul_sum,mul_div_assoc,abs_mul,← Int.cast_abs, hs,Int.cast_one,one_mul]

set_option maxHeartbeats 4000000 in
theorem genLam_zero_pole_bound (D : GenLamFibreSplitDataK K) :
    (|(subBoxSumK_genLam D : ℝ)| / (qK K:ℝ)^D.mBox)^(2^D.kSteps) ≤
      Real.sqrt (D.diagTerm+D.divTerm+D.stabTerm+D.walshTerm) := by
  have eq : subBoxSumK_genLam_walsh D 0 = subBoxSumK_genLam D := by
    unfold subBoxSumK_genLam_walsh subBoxSumK_genLam
    simp only [AddMonoidHom.zero_apply,GoldbachF2tExp2CorrAux.Part1.signZ2_zero,one_mul]
  rw [←eq]
  exact genLam_zero_pole_walsh_bound D 0

end TwoDimensional
end SuperPolyChar2.Part41a

end Part41aInvariant

-- Adapted for this bundle from SuperPolyChar2.Part41b2BinShiftDegeneracy. See entry for licenses and changes.
section Part41b2BinShiftDegeneracy
namespace SuperPolyChar2.Part41b2

open Polynomial Finset
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b1A
open SuperPolyChar2.Part41a SuperPolyChar2.Part33a
open scoped Classical

section Counting

variable {G E : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
  [Field E] [Fintype E] [CharP E 2] [Module (ZMod 2) E]

set_option maxHeartbeats 4000000 in
def increments (φ : G → E) (ds : List G) : Fin ds.length → E := fun i => φ (ds.get i)

omit [AddCommGroup G] [Fintype G] [DecidableEq G] [Field E] [Fintype E] [CharP E 2] [Module (ZMod 2) E] in
set_option maxHeartbeats 4000000 in
private theorem increments_cons (φ : G → E) (x : G) (xs : List G) :
    increments φ (x::xs) = Fin.cons (φ x) (increments φ xs) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

omit [CharP E 2] in
set_option maxHeartbeats 4000000 in
private theorem count_in_span (H : AddSubgroup G) (φ : G → E) (ds : List G) (p : ℝ)
    (hφ : ∀ y : E, (((univ : Finset G).filter (fun x => x ∈ H ∧ φ x = y)).card : ℝ) ≤
      (subgroupCard H : ℝ)*p) :
    (∑ x ∈ (univ : Finset G).filter (· ∈ H),
      if φ x ∈ Submodule.span (ZMod 2) (Set.range (increments φ ds)) then (1:ℝ) else 0) ≤
      (2:ℝ)^ds.length * ((subgroupCard H : ℝ)*p) := by
  classical
  let V := Submodule.span (ZMod 2) (Set.range (increments φ ds))
  let S := (univ : Finset E).filter fun y => y ∈ V
  have hc : S.card ≤ 2^ds.length := by
    have hr := finrank_range_le_card (R:=ZMod 2) (increments φ ds)
    have hv : Module.finrank (ZMod 2) V ≤ ds.length := by simpa only [V,Set.finrank,Fintype.card_fin] using hr
    have he : S.card = Fintype.card V := (Fintype.card_subtype _).symm
    rw [he,Module.card_eq_pow_finrank (K:=ZMod 2),ZMod.card]
    exact Nat.pow_le_pow_right (by decide) hv
  have hnon : 0 ≤ (subgroupCard H : ℝ)*p := (Nat.cast_nonneg _).trans (hφ 0)
  calc _ = ∑ y ∈ S, ((univ.filter (fun x : G => x∈ H ∧ φ x=y)).card : ℝ) := by
         simp_rw [← Finset.sum_boole]
         rw [Finset.sum_comm]
         rw [Finset.sum_filter]
         apply Finset.sum_congr rfl
         intro x _
         by_cases hx : x∈ H
         · simp [hx,S,V,eq_comm]
         · simp [hx]
       _ ≤ ∑ _y ∈ S, (subgroupCard H : ℝ)*p := Finset.sum_le_sum fun y _ => hφ y
       _ ≤ _ := by
         rw [Finset.sum_const,nsmul_eq_mul]
         exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hnon

omit [Field E] [Fintype E] [CharP E 2] [Module (ZMod 2) E] in
set_option maxHeartbeats 4000000 in
theorem normalized_mass (Hs : List (AddSubgroup G)) :
    (Hs.map (fun H => 1/(subgroupCard H:ℝ))).prod * ((listProd Hs).card:ℝ) = 1 := by
  rw [card_listProd]
  induction Hs with
  | nil => simp
  | cons J Js ih =>
    simp only [List.map_cons,List.prod_cons]
    have hJ : (subgroupCard J : ℝ) ≠ 0 := by exact_mod_cast (subgroupCard_pos J).ne'
    rw [mul_mul_mul_comm,one_div_mul_cancel hJ,one_mul]
    exact ih

omit [CharP E 2] in

set_option maxHeartbeats 4000000 in
theorem listProd_dependent_le (Hs : List (AddSubgroup G)) (φ : G → E) {p : ℝ}
    (hp : 0 ≤ p)
    (hatom : ∀ H ∈ Hs, ∀ y : E,
      (((univ : Finset G).filter (fun x => x∈ H ∧ φ x=y)).card : ℝ) ≤
        (subgroupCard H : ℝ)*p) :
    (Hs.map (fun H => 1/(subgroupCard H : ℝ))).prod *
        ∑ ds ∈ listProd Hs, (if LinearIndependent (ZMod 2) (increments φ ds) then (0:ℝ) else 1) ≤
      ((2:ℝ)^Hs.length-1)*p := by
  classical
  induction Hs with
  | nil => simp [listProd,increments]
  | cons H Hs ih =>
    let g := fun ds : List G => if LinearIndependent (ZMod 2) (increments φ ds) then (0:ℝ) else 1
    let nH : ℝ := subgroupCard H
    let w := (Hs.map (fun H => 1/(subgroupCard H:ℝ))).prod
    have hw : 0 ≤ w := List.prod_nonneg (fun t ht => by
      obtain ⟨H,_,rfl⟩ := List.mem_map.mp ht
      positivity)
    have hH : 0 < nH := by dsimp only [nH];exact_mod_cast subgroupCard_pos H
    have hmass : w * ((listProd Hs).card:ℝ) = 1 := normalized_mass Hs
    have hsum (ds : List G) (hds : ds ∈ listProd Hs) :
        (∑ x ∈ (univ : Finset G).filter (· ∈ H), g (x::ds)) ≤
          nH*g ds + (2:ℝ)^Hs.length*(nH*p) := by
      by_cases hli : LinearIndependent (ZMod 2) (increments φ ds)
      · have hpoint (x : G) : g (x::ds) =
            if φ x ∈ Submodule.span (ZMod 2) (Set.range (increments φ ds)) then 1 else 0 := by
          dsimp only [g]
          rw [increments_cons]
          by_cases hz : φ x ∈ Submodule.span (ZMod 2) (Set.range (increments φ ds))
          · rw [ite_eq_right (fun hc => (linearIndependent_finCons.mp hc).2 hz),ite_eq_left hz]
          · rw [ite_eq_left (linearIndependent_finCons.mpr ⟨hli,hz⟩),ite_eq_right hz]
        simp_rw [hpoint]
        dsimp only [g]
        rw [ite_eq_left hli,mul_zero,zero_add,← mem_listProd_length hds]
        exact count_in_span H φ ds p (hatom H (List.mem_cons_self ..))
      · have hpoint (x : G) : g (x::ds) ≤ 1 := by dsimp only [g];split_ifs <;> norm_num
        calc _ ≤ ∑ _x ∈ (univ : Finset G).filter (· ∈ H), (1:ℝ) := Finset.sum_le_sum fun x _ => hpoint x
             _ = nH := by simp [nH,subgroupCard]
             _ ≤ _ := by dsimp only [g];rw [ite_eq_right hli,mul_one];exact le_add_of_nonneg_right (by positivity)
    have hrec := ih (fun H hH => hatom H (List.mem_cons_of_mem _ hH))
    change w * ∑ ds ∈ listProd Hs, g ds ≤ _ at hrec
    change _ * (∑ ds ∈ listProd (H::Hs), g ds) ≤ _
    rw [List.map_cons,List.prod_cons,sum_listProd_cons,Finset.sum_comm]
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hsum)
      (mul_nonneg (one_div_nonneg.mpr hH.le) hw)).trans ?_
    rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul]
    change 1/nH*w*(nH*(∑ ds ∈ listProd Hs,g ds) +
      ((listProd Hs).card:ℝ)*((2:ℝ)^Hs.length*(nH*p))) ≤ _
    have he : 1/nH*w*(nH*(∑ ds ∈ listProd Hs,g ds) +
        ((listProd Hs).card:ℝ)*((2:ℝ)^Hs.length*(nH*p))) =
        w*(∑ ds ∈ listProd Hs,g ds) + (2:ℝ)^Hs.length*p := by
      calc _ = w*(∑ ds ∈ listProd Hs,g ds) + (w*((listProd Hs).card:ℝ))*((2:ℝ)^Hs.length*p) := by
             field_simp [hH.ne']
           _ = _ := by rw [hmass,one_mul]
    rw [he,List.length_cons,pow_succ]
    linarith only [hrec]

end Counting

section Polynomial

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance (L : Type*) [Field L] [Fintype L] (n : ℕ) :
    Fintype (degreeLT L n) := fintypeDegreeLTK L n

omit [Fintype K] [CharP K 2] in

set_option maxHeartbeats 4000000 in
noncomputable def binParam {m : ℕ} {B : K[X]} (hn : B ≠ 0) :
    degreeLT K (m-B.natDegree) ≃ binSubgroup m B where
  toFun u := ⟨⟨B*u.1, by
    by_cases h : u.1 = 0
    · rw [h,mul_zero];exact zero_mem _
    · apply mem_degreeLTK_of_natDegree_lt
      rw [Polynomial.natDegree_mul hn h]
      have := natDegree_lt_of_mem_degreeLTK u.2 h;omega⟩,dvd_mul_right ..⟩
  invFun x := ⟨Classical.choose x.2, by
    have he : x.1.1 = B*Classical.choose x.2 := Classical.choose_spec x.2
    by_cases hz : Classical.choose x.2 = 0
    · rw [hz];exact zero_mem _
    · apply mem_degreeLTK_of_natDegree_lt
      have hx : x.1.1 ≠ 0 := he.symm ▸ mul_ne_zero hn hz
      have hd := natDegree_lt_of_mem_degreeLTK x.1.2 hx
      rw [he,Polynomial.natDegree_mul hn hz] at hd;omega⟩
  left_inv u := by
    apply Subtype.ext
    apply mul_left_cancel₀ hn
    exact (Classical.choose_spec (show B ∣ B*u.1 from dvd_mul_right ..)).symm
  right_inv x := by
    apply Subtype.ext;apply Subtype.ext
    exact (Classical.choose_spec x.2).symm

variable {P : K[X]} [Fact (Irreducible P)] [Fintype (AdjoinRoot P)] [CharP (AdjoinRoot P) 2]

set_option maxHeartbeats 4000000 in
noncomputable def poleIncrement (L : K[X]) {m : ℕ} (h : degreeLT K m) : AdjoinRoot P :=
  sqrtK (AdjoinRoot.mk P (L*h.1))

set_option maxHeartbeats 4000000 in
theorem bin_atom_le {m J : ℕ} {B L : K[X]} (hPm : P.Monic)
    (hB : B ≠ 0) (hcop : IsCoprime (L*B) P)
    (hJ1 : J ≤ P.natDegree) (hJ2 : J ≤ m-B.natDegree) (y : AdjoinRoot P) :
    (((univ : Finset (degreeLT K m)).filter
      (fun x => x∈ binSubgroup m B ∧ poleIncrement (P:=P) L x = y)).card : ℝ) ≤
      (subgroupCard (binSubgroup m B) : ℝ) * ((qK K:ℝ)^J)⁻¹ := by
  classical
  let H := binSubgroup m B
  let N := m-B.natDegree
  let e := binParam (m:=m) hB
  obtain ⟨z,hz⟩ := AdjoinRoot.mk_surjective (y^2)
  let base := (univ : Finset (degreeLT K N)).filter (fun u => P ∣ (L*B)*u.1 + (-z))
  have hcard : ((univ : Finset (degreeLT K m)).filter
      (fun x => x∈ H ∧ poleIncrement (P:=P) L x=y)).card ≤ base.card := by
    apply Finset.card_le_card_of_injOn (fun x => if hx : x∈ H then e.symm ⟨x,hx⟩ else 0)
    · intro x hx
      obtain ⟨hmem,hy⟩ := (mem_filter.mp hx).2
      change (if hx : x∈ H then e.symm ⟨x,hx⟩ else 0) ∈ base
      rw [dite_eq_left hmem]
      apply mem_filter.mpr ⟨mem_univ _,?_⟩
      apply (AdjoinRoot.mk_eq_zero (f:=P)).mp
      have hv : B*(e.symm ⟨x,hmem⟩).1=x.1 := congrArg (fun t : H => t.1.1) (e.apply_symm_apply ⟨x,hmem⟩)
      have hlabel := congrArg (fun t : AdjoinRoot P => t^2) hy
      change (sqrtK (AdjoinRoot.mk P (L*x.1)))^2 = y^2 at hlabel
      rw [sq_sqrtK] at hlabel
      rw [mul_assoc,hv,map_add,map_neg,hlabel,hz,add_neg_cancel]
    · intro x hx x' hx' h
      have hx₀ := (mem_filter.mp hx).2.1
      have hx₁ := (mem_filter.mp hx').2.1
      simp only [dite_eq_left hx₀,dite_eq_left hx₁] at h
      exact congrArg Subtype.val (e.symm.injective h)
  have hcbase : base.card ≤ qK K ^ (N-J) := by
    by_cases hle : P.natDegree ≤ N
    · rw [show base.card=qK K ^ (N-P.natDegree) from card_degreeLTK_ap_dvd hPm hcop hle]
      exact Nat.pow_le_pow_right (qK_pos (K:=K)) (by omega)
    · exact (card_degreeLTK_ap_dvd_le_one hPm hcop (by omega : N ≤ P.natDegree)).trans
        (Nat.one_le_pow _ _ qK_pos)
  have hgroup : subgroupCard H = qK K ^ N := by
    rw [subgroupCard_eq_fintype_card]
    exact (Fintype.card_congr e).symm.trans (card_degreeLTK (K:=K) N)
  change (_:ℝ) ≤ (subgroupCard H:ℝ) * _
  rw [hgroup]
  have hj : J≤ N := hJ2
  have heq : (qK K:ℝ)^N=(qK K:ℝ)^(N-J)*(qK K:ℝ)^J := by rw [←pow_add,Nat.sub_add_cancel hj]
  push_cast
  rw [heq,mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ (qK_cast_pos (K:=K)).ne'),mul_one]
  exact_mod_cast hcard.trans hcbase

set_option maxHeartbeats 4000000 in
def threeBinDirections (m : ℕ) (bins : List K[X]) : List (AddSubgroup (degreeLT K m)) :=
  bins.flatMap fun B => [binSubgroup m B,binSubgroup m B,binSubgroup m B]

omit [Fintype K] [CharP K 2] in
set_option maxHeartbeats 4000000 in
theorem threeBinDirections_length (m : ℕ) (bins : List K[X]) :
    (threeBinDirections m bins).length=3*bins.length := by
  induction bins with
  | nil => rfl
  | cons B bs ih =>
    change (threeBinDirections m bs).length+1+1+1=3*(bs.length+1)
    rw [ih];omega

set_option maxHeartbeats 4000000 in
theorem polynomial_bin_degeneracy [Module (ZMod 2) (AdjoinRoot P)]
    {m margin : ℕ} (Pmon : P.Monic) (L : K[X]) (bins : List K[X])
    (hB : ∀ B ∈ bins, B ≠ 0) (hmargin : ∀ B ∈ bins, margin ≤ m-B.natDegree)
    (hcop : ∀ B ∈ bins, IsCoprime (L*B) P) :
    let Hs := threeBinDirections m bins
    (Hs.map (fun H => 1/(subgroupCard H : ℝ))).prod *
      ∑ ds ∈ listProd Hs,
        (if LinearIndependent (ZMod 2) (increments (poleIncrement (P:=P) L) ds) then (0:ℝ) else 1)
        ≤ ((2:ℝ)^(3*bins.length)-1) * ((qK K:ℝ)^(min P.natDegree margin))⁻¹ := by
  intro Hs
  have hlen : Hs.length=3*bins.length := threeBinDirections_length m bins
  rw [← hlen]
  apply listProd_dependent_le Hs (poleIncrement (P:=P) L) (by positivity)
  intro H hh y
  obtain ⟨B,hb,hmem⟩ := List.mem_flatMap.mp hh
  have he : H=binSubgroup m B := by simpa only [List.mem_cons,List.not_mem_nil,or_false,or_self] using hmem
  rw [he]
  exact bin_atom_le Pmon (hB B hb) (hcop B hb) (Nat.min_le_left ..)
    ((Nat.min_le_right ..).trans (hmargin B hb)) y

end Polynomial
end SuperPolyChar2.Part41b2

end Part41b2BinShiftDegeneracy

-- Adapted for this bundle from SuperPolyChar2.Part41fGoodFibre. See entry for licenses and changes.
section Part41fGoodFibre
namespace SuperPolyChar2.Part41f

open Polynomial Finset
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27a3A
open SuperPolyChar2.Part32a SuperPolyChar2.Part32b SuperPolyChar2.Part39a
open SuperPolyChar2.Part41a SuperPolyChar2.Part41c
open scoped Classical

variable {K : Type*} [Field K] [Fintype K]
noncomputable local instance goodFibreBoxFintype (n : ℕ) :
    Fintype (degreeLT K n) := fintypeDegreeLTK K n

set_option maxHeartbeats 4000000 in
theorem sum_box_by_remainders {P : K[X]} (hP : P.Monic) {m : ℕ} (hm : P.natDegree ≤ m)
    {A : Type*} [AddCommMonoid A] (f : K[X] → A) :
    (∑ x : degreeLT K m, f x.1) =
      ∑ r : degreeLT K P.natDegree, ∑ u : degreeLT K (m-P.natDegree), f (r.1+P*u.1) := by
  classical
  let g (p : degreeLT K P.natDegree × degreeLT K (m-P.natDegree)) : degreeLT K m :=
    ⟨p.1.1+P*p.2.1, by
      apply add_mem
      · rw [Polynomial.mem_degreeLT]
        exact (Polynomial.mem_degreeLT.mp p.1.2).trans_le (WithBot.coe_le_coe.mpr hm)
      · by_cases h0 : p.2.1 = 0
        · simp [h0]
        · apply mem_degreeLTK_of_natDegree_lt
          rw [Polynomial.natDegree_mul hP.ne_zero h0]
          have h := natDegree_lt_of_mem_degreeLTK p.2.2 h0
          omega⟩
  have hbij : Function.Bijective g := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨?_, ?_⟩
    · rintro ⟨r,u⟩ ⟨s,v⟩ he
      have he' : r.1+P*u.1 = s.1+P*v.1 := congrArg Subtype.val he
      have hmod := congrArg (fun x => x %ₘ P) he'
      have hzero (a : K[X]) : (P*a) %ₘ P = 0 :=
        (Polynomial.modByMonic_eq_zero_iff_dvd hP).mpr (dvd_mul_right _ _)
      simp only [Polynomial.add_modByMonic, hzero,
        (add_zero), modByMonic_eq_self_of_mem_degreeLTK hP r.2,
        modByMonic_eq_self_of_mem_degreeLTK hP s.2] at hmod
      have hrs : r = s := Subtype.ext hmod
      subst s
      have huv : u = v := Subtype.ext (mul_left_cancel₀ hP.ne_zero (add_left_cancel he'))
      rw [huv]
    · rw [Fintype.card_prod, card_degreeLTK, card_degreeLTK, card_degreeLTK, ←pow_add]
      congr 1
      omega
  have hsum := (Fintype.sum_equiv (Equiv.ofBijective g hbij) (fun p => f (p.1.1+P*p.2.1))
    (fun x => f x.1) (fun _ => rfl)).symm
  rwa [Fintype.sum_prod_type] at hsum

set_option maxHeartbeats 4000000 in
theorem abs_box_mean_le_of_residue {P : K[X]} (hP : P.Monic) {m : ℕ} (hm : P.natDegree ≤ m)
    (f : K[X] → ℝ) (C : ℝ)
    (h : ∀ r : degreeLT K P.natDegree,
      |(∑ u : degreeLT K (m-P.natDegree), f (r.1+P*u.1))/(qK K:ℝ)^(m-P.natDegree)| ≤ C) :
    |(∑ x : degreeLT K m, f x.1) / (qK K:ℝ)^m| ≤ C := by
  have hq : (0:ℝ) < qK K := by exact_mod_cast (Fintype.card_pos (α := K))
  rw [abs_div, abs_of_pos (pow_pos hq _), div_le_iff₀ (pow_pos hq _), sum_box_by_remainders hP hm]
  calc
    _ ≤ _ := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r : degreeLT K P.natDegree, C*(qK K:ℝ)^(m-P.natDegree) := by
      apply Finset.sum_le_sum
      intro r _
      have hr := h r
      rwa [abs_div,abs_of_pos (pow_pos hq _),div_le_iff₀ (pow_pos hq _)] at hr
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,card_degreeLTK,Nat.cast_pow]
      have hp : (qK K:ℝ)^m = (qK K:ℝ)^P.natDegree*(qK K:ℝ)^(m-P.natDegree) := by
        rw [← pow_add, Nat.add_sub_of_le hm]
      rw [hp]
      ring

section Target

variable [CharP K 2]

set_option maxHeartbeats 4000000 in
theorem target_full_box {P D : K[X]} [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] [Module (ZMod 2) (AdjoinRoot P)]
    (hPm : P.Monic) (Λ R : K[X]) (hunit : ¬ P ∣ Λ*R)
    (hD : P ∣ D) (hD2 : ¬ P^2 ∣ D) {m : ℕ} (hm : 2*P.natDegree ≤ m)
    (ds : List (K[X] × K[X])) (c_aff : K[X] × K[X]) (W s : K[X])
    (hind : LinearIndependent (ZMod 2) (fun i : Fin ds.length => genLamPoleCoordK P Λ ds[i])) :
    |wAvg (fun x : degreeLT K m => (deltaList ds (chiMultiPK_genLam Λ c_aff D {s} P)
        (splitPairK (W+R*x.1)) : ℝ))| ≤ 2 / Real.sqrt ((qK K:ℝ)^P.natDegree) := by
  unfold wAvg
  rw [card_degreeLTK,Nat.cast_pow]
  apply abs_box_mean_le_of_residue hPm (by omega)
    (fun x => (deltaList ds (chiMultiPK_genLam Λ c_aff D {s} P) (splitPairK (W+R*x)) : ℝ))
  intro r
  have ht := deltaList_genLam_singleton_target_bound hPm Λ R hunit hD hD2
    (L := m-P.natDegree) (by omega) ds c_aff (W+R*r.1) s hind
  push_cast at ht
  simpa only [show ∀ u : degreeLT K (m-P.natDegree),
    W+R*(r.1+P*u.1) = W+R*r.1+(R*P)*u.1 by intro u; ring] using ht

open GoldbachF2tExp2CorrAux.Part27b1A

set_option maxHeartbeats 4000000 in
private theorem delta_affine {G J : Type*} [Add G] [Add J] (A B : G → J)
    (ha : ∀ x h, A (x+h) = A x + B h) (ds : List G) (f : J → ℤ) (x : G) :
    deltaList ds (fun y => f (A y)) x = deltaList (ds.map B) f (A x) := by
  induction ds generalizing f x with
  | nil => rfl
  | cons h ds ih =>
    have e : deltaOne h (fun y => f (A y)) = fun y => deltaOne (B h) f (A y) := by
      funext y
      simp [deltaOne,ha]
    simp only [deltaList_cons,List.map_cons,e,ih]

set_option maxHeartbeats 4000000 in
noncomputable def target {m : ℕ} (P D Λ R : K[X]) (c_aff : K[X] × K[X]) (W s : K[X])
    (x : degreeLT K m) : ℝ :=
  chiMultiPK_genLam Λ c_aff D {s} P (splitPairK (W+R*x.1))

set_option maxHeartbeats 4000000 in
theorem target_leaf_bound {P D : K[X]} [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] [Module (ZMod 2) (AdjoinRoot P)]
    (hPm : P.Monic) (Λ R : K[X]) (hunit : ¬ P ∣ Λ*R)
    (hD : P ∣ D) (hD2 : ¬ P^2 ∣ D) {m : ℕ} (hm : 2*P.natDegree ≤ m)
    (ds : List (degreeLT K m)) (c_aff : K[X] × K[X]) (W s : K[X])
    (hind : LinearIndependent (ZMod 2) (fun i : Fin ds.length =>
      genLamPoleCoordK P Λ (splitPairK (R*(ds[i]:K[X]))))) :
    |wAvg (deltaListR ds (target P D Λ R c_aff W s))| ≤
      2 / Real.sqrt ((qK K:ℝ)^P.natDegree) := by
  let A (x : degreeLT K m) := splitPairK (W+R*x.1)
  let B (x : degreeLT K m) := splitPairK (R*x.1)
  have hA (x h : degreeLT K m) : A (x+h) = A x + B h := by
    change splitPairK (W+R*(x.1+h.1)) = _
    rw [mul_add, ←add_assoc,splitPairK_add]
  have hind' : LinearIndependent (ZMod 2)
      (fun i : Fin (ds.map B).length => genLamPoleCoordK P Λ (ds.map B)[i]) := by
    let e := finCongr (List.length_map B (as := ds))
    have h := hind.comp e e.injective
    convert h using 1
    funext i
    simp [e,B]
  have hf : deltaListR ds (target P D Λ R c_aff W s) = fun x =>
      (deltaList (ds.map B) (chiMultiPK_genLam Λ c_aff D {s} P) (A x) : ℝ) := by
    funext x
    change deltaListR ds (fun y => ((chiMultiPK_genLam Λ c_aff D {s} P (A y):ℤ):ℝ)) x = _
    rw [deltaListR_intCast,delta_affine A B hA]
  rw [hf]
  exact target_full_box hPm Λ R hunit hD hD2 hm (ds.map B) c_aff W s hind'

set_option maxHeartbeats 4000000 in
theorem delta_affine_walsh {G : Type*} [AddCommGroup G] (l : G →+ ZMod 2) (a : ZMod 2)
    (ds : List G) (hl : 2 ≤ ds.length) (x : G) :
    deltaListR ds (fun y => (GoldbachF2tExp2CorrAux.Part1.signZ2 (a+l y):ℝ)) x = 1 := by
  cases ds with
  | nil => simp at hl
  | cons u ds =>
    cases ds with
    | nil => simp at hl
    | cons v rest =>
      have hs (t : ZMod 2) : (GoldbachF2tExp2CorrAux.Part1.signZ2 t:ℝ)^2 = 1 := by
        exact_mod_cast (show GoldbachF2tExp2CorrAux.Part1.signZ2 t ^ 2 = 1 by
          simpa only [sq] using GoldbachF2tExp2CorrAux.Part1.signZ2_sq t)
      have h₁ : deltaOneR u (fun y => (GoldbachF2tExp2CorrAux.Part1.signZ2 (a+l y):ℝ)) =
          fun _ => (GoldbachF2tExp2CorrAux.Part1.signZ2 (l u):ℝ) := by
        funext y
        simp only [deltaOneR,map_add,←add_assoc,GoldbachF2tExp2CorrAux.Part1.signZ2_add (a+l y),Int.cast_mul]
        linear_combination (GoldbachF2tExp2CorrAux.Part1.signZ2 (l u):ℝ)*hs (a+l y)
      have h₂ : deltaOneR v (fun _ : G => (GoldbachF2tExp2CorrAux.Part1.signZ2 (l u):ℝ)) = fun _ => 1 := by
        funext y
        simpa only [deltaOneR, ←sq] using hs (l u)
      simp only [deltaListR,h₁,h₂]
      clear hl
      induction rest generalizing x with
      | nil => rfl
      | cons d rest ih =>
        have hd : deltaOneR d (fun _ : G => (1:ℝ)) = fun _ => 1 := by
          funext y; simp [deltaOneR]
        simpa only [deltaListR,hd] using ih x

set_option maxHeartbeats 4000000 in
private theorem abs_mean_le_one {G : Type*} [Fintype G] [Nonempty G]
    (f : G → ℝ) (hf : ∀ x, |f x| ≤ 1) : |wAvg f| ≤ 1 := by
  unfold wAvg
  have hcard : (0:ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  rw [abs_div,abs_of_pos hcard,div_le_iff₀ hcard,one_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum (g := fun _ => (1:ℝ))
    (fun x _ => hf x)).trans_eq (by simp)

set_option maxHeartbeats 4000000 in
theorem target_leaf_le_ind {P D : K[X]} [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] [Module (ZMod 2) (AdjoinRoot P)]
    (hPm : P.Monic) (Λ R : K[X]) (hunit : ¬ P ∣ Λ*R)
    (hD : P ∣ D) (hD2 : ¬ P^2 ∣ D) {m : ℕ} (hm : 2*P.natDegree ≤ m)
    (ds : List (degreeLT K m)) (hl : 2 ≤ ds.length) (c_aff : K[X] × K[X]) (W s : K[X])
    (l : degreeLT K m →+ ZMod 2) (a : ZMod 2) :
    |wAvg (deltaListR ds (fun x => (GoldbachF2tExp2CorrAux.Part1.signZ2 (a+l x):ℝ) *
          target P D Λ R c_aff W s x))| ≤
      2 / Real.sqrt ((qK K:ℝ)^P.natDegree) +
        (if LinearIndependent (ZMod 2) (fun i : Fin ds.length =>
          genLamPoleCoordK P Λ (splitPairK (R*(ds[i]:K[X])))) then (0:ℝ) else 1) := by
  have hfun : deltaListR ds (fun x => (GoldbachF2tExp2CorrAux.Part1.signZ2 (a+l x):ℝ) *
      target P D Λ R c_aff W s x) = deltaListR ds (target P D Λ R c_aff W s) := by
    funext x
    rw [delta_product,delta_affine_walsh l a ds hl,one_mul]
  rw [hfun]
  split_ifs with hind
  · rw [add_zero]
    exact target_leaf_bound hPm Λ R hunit hD hD2 hm ds c_aff W s hind
  · have hf (x : degreeLT K m) : |target P D Λ R c_aff W s x| ≤ 1 := by
      unfold target
      exact_mod_cast abs_chiMultiPK_genLam_le_one Λ c_aff D {s} P _
    exact (abs_mean_le_one _ (delta_abs_le ds _ hf)).trans (le_add_of_nonneg_left (by positivity))

set_option maxHeartbeats 4000000 in
theorem bin_target_tree {P D : K[X]} [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] [Module (ZMod 2) (AdjoinRoot P)]
    (hPm : P.Monic) (Λ R : K[X]) (hunit : ¬ P ∣ Λ*R)
    (hD : P ∣ D) (hD2 : ¬ P^2 ∣ D) {m : ℕ} (hm : 2*P.natDegree ≤ m)
    (bs : List (Bin (degreeLT K m))) (hbs : bs ≠ []) (c_aff : K[X] × K[X]) (W s : K[X])
    (l : degreeLT K m →+ ZMod 2) (a : ZMod 2) :
    let Hs := bs.flatMap (fun b => [b.subgroup,b.subgroup,b.subgroup])
    let wt := (Hs.map (fun H => (1:ℝ)/(subgroupCard H:ℝ))).prod
    let φ (x : degreeLT K m) := genLamPoleCoordK P Λ (splitPairK (R*x.1))
    |wAvg (withBins bs (fun x => (GoldbachF2tExp2CorrAux.Part1.signZ2 (a+l x):ℝ) *
      target P D Λ R c_aff W s x))|^(8^bs.length) ≤
      wt * ((listProd Hs).card:ℝ) * (2 / Real.sqrt ((qK K:ℝ)^P.natDegree)) +
      wt * ∑ ds ∈ listProd Hs, if LinearIndependent (ZMod 2)
        (fun i : Fin ds.length => φ ds[i]) then (0:ℝ) else 1 := by
  classical
  let Hs := bs.flatMap fun b => [b.subgroup,b.subgroup,b.subgroup]
  let wt := (Hs.map (fun H => (1:ℝ)/(subgroupCard H:ℝ))).prod
  let φ (x : degreeLT K m) := genLamPoleCoordK P Λ (splitPairK (R*x.1))
  let bad (ds : List (degreeLT K m)) : ℝ :=
    if LinearIndependent (ZMod 2) (fun i : Fin ds.length => φ ds[i]) then 0 else 1
  let C : ℝ := 2 / Real.sqrt ((qK K:ℝ)^P.natDegree)
  let f (x : degreeLT K m) := (GoldbachF2tExp2CorrAux.Part1.signZ2 (a+l x):ℝ) * target P D Λ R c_aff W s x
  change |wAvg (withBins bs f)| ^ _ ≤ wt * ((listProd Hs).card:ℝ) * C + wt * ∑ ds ∈ listProd Hs, bad ds
  have hw : 0 ≤ wt := by
    dsimp [wt]
    apply List.prod_nonneg
    intro t ht
    obtain ⟨H,_,rfl⟩ := List.mem_map.mp ht
    positivity
  have hlen : 2 ≤ Hs.length := by
    cases bs with
    | nil => exact (hbs rfl).elim
    | cons b more => simp [Hs]
  apply (bins_bound bs f).trans
  calc
    _ ≤ wt * ∑ ds ∈ listProd Hs, (C+bad ds) := by
      apply mul_le_mul_of_nonneg_left _ hw
      refine Finset.sum_le_sum (fun ds hds => ?_)
      exact target_leaf_le_ind hPm Λ R hunit hD hD2 hm ds
        ((mem_listProd_length hds).symm ▸ hlen) c_aff W s l a
    _ = _ := by rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]; ring

set_option maxHeartbeats 4000000 in
theorem genLam_bin_pole_eq {P : K[X]} [Fact (Irreducible P)] [Fintype (AdjoinRoot P)]
    [CharP (AdjoinRoot P) 2] {m : ℕ} (Λ R : K[X]) (x : degreeLT K m) :
    genLamPoleCoordK P Λ (splitPairK (R*x.1)) = Part41b2.poleIncrement (P:=P) (Λ*R) x := by
  change poleCoordK P (genLamLinearK Λ (splitPairK (R*x.1))) = _
  rw [← sqrtK_sq (poleCoordK P _),poleCoordK_sq,frobNormMapK_genLamLinearK,frobNormMapK_splitPairK]
  simp only [Part41b2.poleIncrement,mul_assoc]

set_option maxHeartbeats 4000000 in
theorem good_fibre_walsh {P D : K[X]} [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] [Module (ZMod 2) (AdjoinRoot P)]
    (hPm : P.Monic) (Λ R : K[X]) (hunit : ¬ P ∣ Λ*R)
    (hD : P ∣ D) (hD2 : ¬ P^2 ∣ D) {m J : ℕ} (hm : 2*P.natDegree ≤ m) (hJ : J ≤ P.natDegree)
    (bs : List (Bin (degreeLT K m))) (hbs : bs ≠ [])
    (hbins : ∀ b ∈ bs, ∃ B : K[X], b.subgroup = binSubgroup m B ∧ B ≠ 0 ∧
      IsCoprime ((Λ*R)*B) P ∧ J ≤ m-B.natDegree)
    (c_aff : K[X] × K[X]) (W s : K[X]) (l : degreeLT K m →+ ZMod 2) (a : ZMod 2) :
    |wAvg (withBins bs (fun x => (GoldbachF2tExp2CorrAux.Part1.signZ2 (a+l x):ℝ) *
        target P D Λ R c_aff W s x))|^(8^bs.length) ≤
      2 / Real.sqrt ((qK K:ℝ)^P.natDegree) + ((2:ℝ)^(3*bs.length) - 1)*((qK K:ℝ)^J)⁻¹ := by
  classical
  let Hs := bs.flatMap (fun b => [b.subgroup,b.subgroup,b.subgroup])
  let φ := Part41b2.poleIncrement (P:=P) (m:=m) (Λ*R)
  have hatom (H) (hH : H∈ Hs) (y:AdjoinRoot P) :
      (((univ : Finset (degreeLT K m)).filter (fun x => x∈ H ∧ φ x=y)).card:ℝ) ≤
        (subgroupCard H:ℝ)*((qK K:ℝ)^J)⁻¹ := by
    obtain ⟨b,hb,hbH⟩ := List.mem_flatMap.mp hH
    have he : H = b.subgroup := by simpa using hbH
    obtain ⟨B,hsub,hB,hcop,hfit⟩ := hbins b hb
    rw [he,hsub]
    exact Part41b2.bin_atom_le hPm hB hcop hJ hfit y
  have hlen : Hs.length = 3*bs.length := by
    simp [Hs,Nat.mul_comm]
  have hd := Part41b2.listProd_dependent_le Hs φ (p:=((qK K:ℝ)^J)⁻¹) (by positivity) hatom
  rw [hlen] at hd
  have H := bin_target_tree hPm Λ R hunit hD hD2 hm bs hbs c_aff W s l a
  dsimp only at H
  rw [Part41b2.normalized_mass,one_mul] at H
  have hlabels (ds : List (degreeLT K m)) :
      (fun i : Fin ds.length => genLamPoleCoordK P Λ (splitPairK (R*(ds[i]:K[X])))) =
        Part41b2.increments φ ds := by
    funext i
    exact genLam_bin_pole_eq Λ R ds[i]
  simp_rw [hlabels] at H
  apply H.trans
  apply add_le_add (le_refl _)
  exact hd

end Target

end SuperPolyChar2.Part41f

end Part41fGoodFibre

-- Adapted for this bundle from SuperPolyChar2.Part63S86CaseTwoMertens. See entry for licenses and changes.
section Part63S86CaseTwoMertens
namespace SuperPolyChar2.Part63.S86CaseTwo

open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open EulerRelative Part52LocalDensity Part52ActualJointModel
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
private theorem band_sum (a z : ℕ) (f : ℕ → ℝ) :
    (∑ P ∈ primeBand K a z, f P.natDegree) =
       ∑ d ∈ Icc a z, (Iq K d:ℝ)*f d := by
  unfold primeBand
  rw [sum_biUnion]
  · apply sum_congr rfl
    intro d _
    rw [sum_congr rfl (fun P hp => congrArg f (mem_monicIrredFinsetK_iff.mp hp).2.2)]
    simp [Iq,nsmul_eq_mul]
  · intro a _ b _ hne
    apply disjoint_left.mpr
    intro P ha hb
    exact hne ((mem_monicIrredFinsetK_iff.mp ha).2.2.symm.trans
      (mem_monicIrredFinsetK_iff.mp hb).2.2)

set_option maxHeartbeats 4000000 in
theorem degreeTwo_mertens (z : ℕ) :
    (∏ P ∈ primeBand K 2 z, (1-1/size P)) ≤ 2*Real.exp 4/((z:ℝ)+1) := by
  by_cases hz : 2≤ z
  · have qp : (0:ℝ) < qK K := qK_cast_pos
    have X : ∀ P ∈ primeBand K 2 z, 1/size P ≤ 1/2 := by
      intro P hp
      obtain ⟨d,hd,hP⟩ := mem_biUnion.mp hp
      have he := (mem_monicIrredFinsetK_iff.mp hP).2.2
      have H : (2:ℝ) ≤ size P := by
        unfold size
        rw [he]
        have HQ : (2:ℝ)≤ qK K := qK_cast_ge_two
        have hdn : 1≤ d := by have := (mem_Icc.mp hd).1; omega
        have H := pow_le_pow_right₀ (show (1:ℝ)≤ qK K by linarith) hdn
        exact HQ.trans (by simpa only [pow_one] using H)
      apply (div_le_iff₀ (by unfold size; positivity)).mpr
      linarith
    apply ((Part52ProductEnvelope.log_product_bracket _ _ X).2).trans
    have hsum : (∑ P∈ primeBand K 2 z,(1:ℝ)/size P) =
        ∑ d∈ Icc 2 z,(Iq K d:ℝ)/(qK K:ℝ)^d := by
      unfold size
      rw [band_sum 2 z (fun d => (1:ℝ)/(qK K:ℝ)^d)]
      simp [div_eq_mul_inv]
    have hlow := Part32c.sum_Iq_div_qpow_ge (K:=K) (show 1≤(2:ℕ) by decide) hz
    rw [hsum]
    calc
      _ ≤ Real.exp (4-Real.log (((z:ℝ)+1)/2)) := by
        apply Real.exp_le_exp.mpr
        push_cast at hlow
        linarith only [hlow]
      _ = _ := by
        rw [Real.exp_sub, Real.exp_log (by positivity)]
        field_simp
  · have e : primeBand K 2 z = ∅ := by
      unfold primeBand
      rw [Icc_eq_empty_of_lt (by omega : z<2)]
      simp
    rw [e,prod_empty]
    have h : (z:ℝ)≤1 := by exact_mod_cast (show z≤1 by omega)
    apply (le_div_iff₀ (by positivity)).mpr
    have h1 := Real.one_le_exp (show (0:ℝ)≤4 by norm_num)
    linarith only [h,h1]

set_option maxHeartbeats 4000000 in
theorem packed_tag_euler {n z : ℕ} (hz : z ≤ n) {A : ℝ} (hA : 0 ≤ A) :
    (∑ T ∈ (primeBand K (z+1) n).powerset, A^T.card * ∏ P∈ T, 1/size P) ≤
      Real.exp A * (((n:ℝ)+1)/((z:ℝ)+1))^A := by
  let S := primeBand K (z+1) n
  let q : ℝ := qK K
  have qp : 0 < q := qK_cast_pos
  change (∑ T ∈ S.powerset, A^T.card * ∏ P∈ T, 1/size P) ≤ _
  have E (T : Finset K[X]) :
      A^T.card * (∏ P∈ T, (1:ℝ)/size P) = ∏ P∈ T, A/size P := by
    rw [←prod_const,←prod_mul_distrib]
    exact prod_congr rfl (fun _ _ => by ring)
  simp_rw [E]
  rw [←prod_one_add]
  have H (P : K[X]) (_ : P ∈ S) : 1+A/size P ≤ Real.exp (A/size P) := by simpa only [add_comm] using Real.add_one_le_exp (A/size P)
  have non (P : K[X]) (_ : P ∈ S) : 0≤1+A/size P := by
    unfold size
    positivity
  apply (prod_le_prod₀ non H).trans
  rw [←Real.exp_sum]
  have s : ∑ P∈ S, A/size P ≤ A*(1+Real.log (((n:ℝ)+1)/((z:ℝ)+1))) := by
    by_cases hh : z+1≤ n
    · unfold S size
      simp only [show ∀ x : ℝ, A/x=A*(1/x) from fun _ => by ring]
      rw [←mul_sum,band_sum (z+1) n (fun d => (1:ℝ)/(qK K:ℝ)^d)]
      apply mul_le_mul_of_nonneg_left _ hA
      have I (d : ℕ) (hd : d∈ Icc (z+1) n) :
          (Iq K d:ℝ)*(1/(qK K:ℝ)^d) ≤ (1:ℝ)/d := by
        have d0 : 0 < d := by have := (mem_Icc.mp hd).1; omega
        have dr : (0:ℝ)< d := by exact_mod_cast d0
        have hq : 0<(qK K:ℝ)^d := by positivity
        rw [mul_one_div]
        refine (div_le_div_iff₀ hq dr).mpr ?_
        rw [one_mul,mul_comm]
        exact_mod_cast Iq_upper_bound (K:=K) d0
      apply (sum_le_sum I).trans
      have T := Part32c.sum_inv_Icc_le_log (show 1≤ z+1 by omega) hh
      push_cast at T
      have den : 0<(z:ℝ)+1 := by positivity
      have num : 0<(n:ℝ) := by exact_mod_cast (show 0< n by omega)
      have L : Real.log ((n:ℝ)/((z:ℝ)+1)) ≤ Real.log (((n:ℝ)+1)/((z:ℝ)+1)) :=
        Real.log_le_log (div_pos num den) (div_le_div_of_nonneg_right (by linarith) den.le)
      have U : (1:ℝ)/((z:ℝ)+1)≤1 := (div_le_one den).mpr (by linarith only [show (0:ℝ)≤ z by positivity])
      linarith only [T,L,U]
    · have en : z=n := by omega
      rw [←en]
      have ez : S = ∅ := by
        unfold S primeBand
        rw [Icc_eq_empty_of_lt (show n< z+1 by omega)]
        simp
      rw [ez,sum_empty]
      rw [div_self (ne_of_gt (by positivity : 0<(z:ℝ)+1)),Real.log_one,add_zero,mul_one]
      exact hA
  have r0 : 0<((n:ℝ)+1)/((z:ℝ)+1) := by positivity
  apply (Real.exp_le_exp.mpr s).trans_eq
  rw [mul_add,mul_one,Real.exp_add,Real.rpow_def_of_pos r0,mul_comm A]

end
end SuperPolyChar2.Part63.S86CaseTwo

end Part63S86CaseTwoMertens

