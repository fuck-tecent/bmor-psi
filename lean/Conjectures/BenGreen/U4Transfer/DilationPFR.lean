import Mathlib
import Conjectures.BenGreen.U4Transfer.DilationPFRCore

namespace U4TransferDilationPFR
open Finset U4TransferDilationPFR.Dist
open scoped Classical
noncomputable section
variable {A B C E : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype E]
variable {G : Type} [Fintype G] [AddCommGroup G]

namespace Dist

variable (u : Dist A)

def mix (k : A → Dist B) := (u.join k).push Prod.snd

lemma avg_mix (k : A → Dist B) (f : B → ℝ) :
    (u.mix k).avg f = u.avg fun x => (k x).avg f := by rw [mix,avg_push,avg_join]

lemma H_mix_le (k : A → Dist B) :
    (u.mix k).H ≤ u.H + u.avg (fun x => (k x).H) := by
  have h := (u.join k).ent_forget id Prod.snd
  simpa only [ent,id_eq,push_id,H_join] using! h

lemma cond_second (k : A → Dist B) :
    (u.join k).cond Prod.fst Prod.snd = u.avg (fun a => (k a).H) := by
  simpa only [ent,push_id] using!
    u.cond_join k (fun _ => (id : B → B))

lemma avg_point (x : A) (f : A → ℝ) : (point x).avg f = f x := by simp [avg,point]

lemma H_point (x : A) : (point x).H = 0 := by simp [H,point,apply_ite Real.negMulLog]

lemma ent_marg (f : A → B) : u.ent f ≤ u.H := by
  simpa only [ent,id_eq,push_id] using u.ent_forget id f

lemma ent_cond (t : A → B) (f : A → C) :
    u.ent f ≤ u.ent t + u.cond t f := by
  rw [cond,add_sub_cancel]
  exact u.ent_forget (fun x => (t x,f x)) Prod.snd

lemma H_coarsen (f : A → C) (k : A → Dist B) (b : B) :
    (u.push f).H + u.avg (fun x => (k x).H) ≤
    ((u.join k).push (fun z => (f z.1,z.2))).H := coarse u k f b

lemma H_marginal_mix (k : A → Dist B) (f : A → B → C) :
    (u.join k).ent (fun z => f z.1 z.2) =
      (u.mix fun a => (k a).push (f a)).H := by
  unfold ent
  congr 1
  apply test
  intro t
  simp only [avg_push,avg_join,avg_mix]

lemma ent_coarse (k : A → Dist B) (t : A → C) (f : A → B → E) (e : E) :
    (u.push t).H + u.avg (fun x => (k x).ent (f x)) ≤
    (u.join k).ent (fun z => (t z.1,f z.1 z.2)) := by
  have hh := cond_map u k t f e
  have ht : (u.join k).push (fun z => t z.1) = u.push t := by
    apply test
    intro w
    simp only [avg_push,avg_join,avg_const]
  rw [cond,show (u.join k).ent (fun z => t z.1) = (u.push t).H by rw [ent,ht]] at hh
  exact le_sub_iff_add_le'.mp hh

lemma submod (f : A → B) (g : A → C) (t : B → E) :
    u.ent (fun x => t (f x)) + u.ent (fun x => (f x,g x)) ≤
      u.ent f + u.ent (fun x => (t (f x),g x)) := by
  have h := u.cond_mono f g t
  unfold cond at h
  linarith

end Dist

namespace Chain

variable {p : ℕ} [Fact p.Prime] [Module (ZMod p) G]

-- S02. Fix a label and store the joint law of the position and increment.
structure Law (p : ℕ) [Fact p.Prime] (G : Type) [Fintype G] [AddCommGroup G]
    [Module (ZMod p) G] where
  q : Dist (G × G)
  symm : ∀ y c (t a : ZMod p), a ≠ 0 → q (y,c) = q (y + t • c,a • c)

namespace Law

variable (Q : Law p G)

def m := Q.q.push Prod.fst
def c := Q.q.push Prod.snd
def u (y : G) := Q.q.fiber y 0
def eps := Q.m.H + Q.c.H - Q.q.H

lemma eps_nn : 0 ≤ Q.eps := sub_nonneg.mpr Q.q.H_subadd

lemma recover : Q.m.join Q.u = Q.q := Q.q.restore 0

lemma mean_u : Q.m.avg (fun y => (Q.u y).H) = Q.c.H - Q.eps := by
  have h := Q.m.H_join Q.u
  rw [recover] at h
  unfold eps
  linarith

lemma avg_q (w : G → G → ℝ) :
    Q.q.avg (fun z => w z.1 z.2) = Q.m.avg (fun y => (Q.u y).avg (w y)) := by
  conv => lhs; lhs; rw [← recover]
  rw [avg_join]

lemma u_dil (y : G) (a : (ZMod p)ˣ) : dil (Q.u y) a = Q.u y := by
  apply Dist.ext
  rintro z
  let e : G ≃ G := Equiv.smulRight a.ne_zero
  obtain ⟨x,rfl⟩ := e.surjective z
  refine ((Q.u y).push_equiv e x).trans ?_
  change Q.q.fiber y 0 x = Q.q.fiber y 0 (e x)
  unfold fiber
  split
  · have hh := Q.symm y x 0 a a.ne_zero
    simp only [zero_smul,add_zero] at hh
    exact congrArg (fun r => r / Q.m y) hh
  · have h0 : e 0 = 0 := smul_zero (a : ZMod p)
    have he : 0 = e x ↔ 0 = x := by rw [← h0, e.injective.eq_iff,h0]
    simp only [point,he]

def flip (G : Type) [AddCommGroup G] : Equiv.Perm (G × G) where
  toFun z := (z.1+z.2,-z.2)
  invFun z := (z.1+z.2,-z.2)
  left_inv z := by simp
  right_inv z := by simp

lemma rev : Q.q.push (flip G) = Q.q := by
  apply Dist.ext
  rintro v
  obtain ⟨⟨y,b⟩,rfl⟩ := (flip G).surjective v
  rw [push_equiv]
  simpa only [flip,Equiv.coe_fn_mk,one_smul,neg_one_smul] using
    Q.symm y b 1 (-1) (by simp)

lemma stat : Q.q.push (fun z => z.1 + z.2) = Q.m := by
  have h := congrArg (fun v : Dist (G × G) => v.push Prod.fst) Q.rev
  rw [push_push] at h
  exact h

lemma stationary (f : G → ℝ) : Q.q.avg (fun z => f (z.1+z.2)) = Q.m.avg f := by
  rw [← avg_push Q.q (fun z => z.1+z.2),stat]

lemma reverse (f : G → G → ℝ) :
    Q.q.avg (fun z => f (z.1+z.2) (-z.2)) = Q.q.avg (fun z => f z.1 z.2) := by
  have hh := Q.q.avg_push (flip G) (fun z => f z.1 z.2)
  rw [rev] at hh
  exact hh.symm

-- A single label specializes the general finite path construction from the core.
def tagged : Dist (Unit × G × G) where
  mass z := Q.q z.2
  nn z := Q.q.nn _
  total := by rw [Fintype.sum_prod_type]; simpa using Q.q.total

lemma tag_m (y : G) : Walk.m Q.tagged () y = Q.m y := by
  rw [Walk.m_sum,m,sum_fst]; rfl

lemma tag_rev : Walk.Reversible Q.tagged := by
  apply Walk.from_shear Q.tagged p
  intro s y c t a ha
  exact Q.symm y c t a ha

lemma tag_kernel (y : G) : Walk.K Q.tagged () y = (Q.u y).shift y := by
  apply Dist.ext
  rintro z
  obtain ⟨b,rfl⟩ := (Equiv.addLeft y).surjective z
  rw [shift,push_equiv,addLeft_val]
  by_cases hy : 0 < Q.m y
  · apply mul_left_cancel₀ hy.ne'
    conv => lhs; lhs; rw [← tag_m]
    rw [Walk.balance,Walk.J,add_sub_cancel_left]
    exact (Q.q.fiber_mul y 0 b).symm
  · have h : ¬ 0 < Walk.m Q.tagged () y := by rw [tag_m]; exact hy
    have h' : ¬ 0 < Q.q.push Prod.fst y := hy
    simp only [Walk.K,dite_eq_right h,u,fiber,dite_eq_right h',point]
    simp [eq_comm]

lemma ray_step (y : G) (n : ℕ) :
    Walk.ray Q.tagged () (n+1) y =
    ((Walk.K Q.tagged () y).join (Walk.ray Q.tagged () n)).push
      (Fin.consEquiv (fun _ : Fin (n+1) => G)) := by
  symm
  apply push_embedding _ _ _ (Equiv.injective _)
  rintro ⟨x,v⟩
  change Walk.K Q.tagged () y x * Walk.weight Q.tagged () (Walk.put x v) =
    Walk.weight Q.tagged () (Walk.put y (Walk.put x v))
  rw [Walk.weight_step]
  simp only [Walk.put_zero,Walk.put_succ]

-- Endpoint displacement along a path started at y. The recursion is proved below.
def displ (n : ℕ) (y : G) : Dist G :=
  (Walk.ray Q.tagged () n y).push fun v => Walk.put y v (Fin.last n) - y

lemma displ_zero (y : G) : Q.displ 0 y = point 0 := by
  apply test
  intro w
  rw [displ,avg_push,avg_point]
  change (Walk.ray Q.tagged () 0 y).avg (fun v => w (Walk.put y v 0 - y)) = _
  simp only [Walk.put_zero,sub_self,avg_const]

lemma displ_succ (n : ℕ) (y : G) :
    Q.displ (n+1) y = (Q.u y).mix fun b => (Q.displ n (y+b)).shift b := by
  apply test
  intro w
  simp only [displ,ray_step,tag_kernel,shift,avg_push,avg_mix,avg_join,addLeft_val]
  apply avg_congr
  intro b _
  apply avg_congr
  intro v _
  change w (Walk.put y (Walk.put (y+b) v) (Fin.last n).succ - y) =
    w (b + (Walk.put (y+b) v (Fin.last n) - (y+b)))
  rw [Walk.put_succ]
  congr 1
  abel

lemma path_join (n : ℕ) :
    (Q.m.join (Walk.ray Q.tagged () n)).push (fun z => ((),Walk.put z.1 z.2)) =
      Walk.path Q.tagged n := by
  apply push_embedding
  · intro x y h
    exact (Fin.consEquiv (fun _ : Fin (n+1) => G)).injective (congrArg Prod.snd h)
  · rintro ⟨y,v⟩
    change Q.m y * Walk.weight Q.tagged () (Walk.put y v) =
      Walk.m Q.tagged () (Walk.put y v 0) * Walk.weight Q.tagged () (Walk.put y v)
    rw [Walk.put_zero,tag_m]

lemma path_endpoint (n : ℕ) :
    (Walk.path Q.tagged n).push (fun z => z.2 (Fin.last n)) = Q.m := by
  have h := Walk.path_center Q.tag_rev n 0
  have hc := congrArg (fun u => Dist.push u Prod.snd) h
  rw [push_push,push_push] at hc
  have he : Q.tagged.push (fun z => z.2.1) = Q.m := by
    apply test
    intro w
    rw [m,avg_push,avg_push]
    simp only [avg,Fintype.sum_prod_type,tagged,Fintype.sum_unique]
  exact hc.trans he

lemma endpoint_mix (n : ℕ) : Q.m.mix (fun y => (Q.displ n y).shift y) = Q.m := by
  have he := Q.path_endpoint n
  rw [← path_join,push_push] at he
  refine Eq.trans ?_ he
  apply test
  intro w
  simp only [avg_mix,displ,shift,avg_push,avg_join,addLeft_val,add_sub_cancel]

def disp (n : ℕ) := Q.m.mix (Q.displ n)
def a (n : ℕ) := Q.m.avg (fun y => (Q.displ n y).H)

def steps (n : ℕ) := Q.q.join fun z => Q.displ n (z.1+z.2)

lemma displ_step (n : ℕ) (y : G) (f : G → ℝ) :
    (Q.displ (n+1) y).avg f = (Q.u y).avg fun b =>
      (Q.displ n (y+b)).avg fun d => f (b+d) := by
  rw [displ_succ,avg_mix]
  simp only [shift,avg_push,addLeft_val]

lemma displ_one (y : G) : Q.displ 1 y = Q.u y := by
  apply test
  intro w
  rw [displ_step]
  simp only [displ_zero,avg_point,add_zero]

lemma a_one : Q.a 1 = Q.c.H - Q.eps := by simp only [a,displ_one,mean_u]

lemma a_zero : Q.a 0 = 0 := by simp only [a,displ_zero,H_point,avg_const]

lemma a_le (n : ℕ) : Q.a n ≤ Q.m.H := by
  have he := Q.endpoint_mix n
  have hh : Q.m.avg (fun y => ((Q.displ n y).shift y).H) ≤
      (Q.m.mix (fun y => (Q.displ n y).shift y)).H := H_mix _ _
  rw [he] at hh
  simpa only [shift,H_equiv] using! hh

end Law
end Chain

namespace Chain.Law

variable {p : ℕ} [Fact p.Prime] [Module (ZMod p) G] (Q : Law p G)

lemma a_mono : Monotone Q.a := by
  apply monotone_nat_of_le_succ
  intro n
  have h (y : G) : (Q.u y).avg (fun b => (Q.displ n (y+b)).H) ≤ (Q.displ (n+1) y).H := by
    rw [displ_succ]
    simpa only [shift,H_equiv] using!
      H_mix (Q.u y) (fun b => (Q.displ n (y+b)).shift b)
  have he := Q.m.mono h
  rw [← avg_q Q (fun y b => (Q.displ n (y+b)).H),
    stationary Q (fun y => (Q.displ n y).H)] at he
  exact he

lemma disp_zero : Q.disp 0 = point 0 := by
  apply test
  intro f
  simp only [disp,avg_mix,displ_zero,avg_const]

lemma steps_H (n : ℕ) : (Q.steps n).H = Q.q.H + Q.a n := by
  rw [steps,H_join,stationary Q (fun y => (Q.displ n y).H)]; rfl

lemma steps_last (n : ℕ) : (Q.steps n).push Prod.snd = Q.disp n := by
  apply test
  intro f
  simp only [steps,disp,avg_push,avg_join,avg_mix]
  exact Q.stationary (fun y => (Q.displ n y).avg f)

lemma steps_first (n : ℕ) : (Q.steps n).push (fun z => z.1.2) = Q.c := by
  apply test
  intro f
  simp only [steps,c,avg_push,avg_join,avg_const]

def inc (n : ℕ) := (Q.steps n).push (fun z => (z.1.2,z.2))

lemma inc_fst (n : ℕ) : (Q.inc n).push Prod.fst = Q.c := by
  rw [inc,push_push]; exact Q.steps_first n

lemma inc_snd (n : ℕ) : (Q.inc n).push Prod.snd = Q.disp n := by
  rw [inc,push_push]; exact Q.steps_last n

lemma inc_lb (n : ℕ) : Q.c.H + Q.a n ≤ (Q.inc n).H := by
  have hh := coarse Q.q (fun z => Q.displ n (z.1+z.2)) Prod.snd 0
  rw [stationary Q (fun y => (Q.displ n y).H)] at hh
  exact hh

lemma inc_ub (n : ℕ) : (Q.inc n).H ≤ Q.c.H + (Q.disp n).H := by
  have h := (Q.inc n).H_subadd
  rw [inc_fst,inc_snd] at h
  exact h

lemma joint_step (n : ℕ) :
    (Q.steps n).push (fun z => (z.1.1,z.1.2+z.2)) = Q.m.join (Q.displ (n+1)) := by
  apply test
  intro w
  rw [avg_push,steps,avg_join,avg_join]
  simp only [displ_step]
  exact Q.avg_q (fun y b => (Q.displ n (y+b)).avg (fun d => w (y,b+d)))

lemma inc_sum (n : ℕ) :
    (Q.inc n).push (fun z => z.1+z.2) = Q.disp (n+1) := by
  rw [disp,mix,← joint_step,inc,push_push,push_push]

-- M04. The displacement reveals at most n times the one-step information.
lemma disp_bound (n : ℕ) : (Q.disp n).H ≤ Q.a n + n * Q.eps := by
  induction n with
  | zero => simp [disp_zero,a_zero,H_point]
  | succ n ih =>
    let u := Q.steps n
    let t := fun z : (G × G) × G => (z.1.1,z.1.2 + z.2)
    let f := fun z : (G × G) × G => z.1.2
    have hc := u.cond_mono t f Prod.snd
    have h₁ : u.ent t = Q.m.H + Q.a (n+1) := by
      rw [ent]; unfold u t
      rw [joint_step,H_join]; rfl
    have h₂ : u.ent (fun x => (t x,f x)) = Q.q.H + Q.a n := by
      rw [ent,H_injection]
      · exact Q.steps_H n
      rintro ⟨⟨x,y⟩,z⟩ ⟨⟨x',y'⟩,z'⟩ e
      simp only [t,f,Prod.mk.injEq] at e
      obtain ⟨⟨rfl,h⟩,rfl⟩ := e
      rw [add_left_cancel h]
    have h₃ : u.ent (fun x => (t x).2) = (Q.disp (n+1)).H := by
      rw [ent,← inc_sum,inc,push_push]
    have h₄ : u.ent (fun x => ((t x).2,f x)) = (Q.inc n).H := by
      have e := (Q.inc n).H_injection (fun z => (z.1+z.2,z.1)) (by
        rintro ⟨a,b⟩ ⟨a',b'⟩ he
        simp only [Prod.mk.injEq] at he
        obtain ⟨h,rfl⟩ := he
        rw [add_left_cancel h])
      rw [inc,push_push] at e
      exact e
    rw [Dist.cond,Dist.cond,h₁,h₂,h₃,h₄] at hc
    rw [Nat.cast_succ]
    have hh := Q.inc_ub n
    unfold eps at *
    linarith

-- M09. Bound the increase in entropy after adding a further increment.
lemma reference_step (T : Dist G) (n : ℕ) :
    (addLaw T (Q.disp (n+1))).H ≤ (addLaw T (Q.disp n)).H +
      ((addLaw T Q.c).H - T.H + Q.eps) := by
  have he : combine T (Q.inc n) (fun x z => x+z.1+z.2) = addLaw T (Q.disp (n+1)) := by
    rw [← inc_sum]
    apply test
    intro w
    simp only [addLaw,avg_combine,avg_push,add_assoc]
  have h := entropy_add T (Q.inc n)
  rw [he,inc_fst,inc_snd] at h
  have hstrong : (Q.disp n).H + Q.c.H ≤ (Q.inc n).H + Q.eps := by
    let v := Q.q.join (fun z => Q.displ n (z.1+z.2))
    have hc := v.cond_mono (fun z => (z.1.1+z.1.2,z.2)) (fun z => z.1.2) Prod.snd
    have h₁ : v.ent (fun z => (z.1.1+z.1.2,z.2)) = Q.m.H + Q.a n := by
      have e : v.push (fun z => (z.1.1+z.1.2,z.2)) = Q.m.join (Q.displ n) := by
        apply test
        intro w
        simp only [avg_push,v,avg_join]
        exact Q.stationary (fun y => (Q.displ n y).avg (fun d => w (y,d)))
      rw [ent,e,H_join]; rfl
    have h₂ : v.ent (fun z => ((z.1.1+z.1.2,z.2),z.1.2)) = Q.q.H + Q.a n := by
      rw [ent,H_injection]
      · exact Q.steps_H n
      rintro ⟨⟨a,b⟩,d⟩ ⟨⟨a',b'⟩,d'⟩ e
      simp only [Prod.mk.injEq] at e
      obtain ⟨⟨h,rfl⟩,rfl⟩ := e
      rw [add_right_cancel h]
    have h₃ : v.ent Prod.snd = (Q.disp n).H := congrArg H (Q.steps_last n)
    have h₄ : v.ent (fun z => (z.2,z.1.2)) = (Q.inc n).H := by
      have e := (Q.inc n).H_equiv (Equiv.prodComm G G)
      rw [inc,push_push] at e
      exact e
    change v.cond _ _ ≤ v.cond Prod.snd (fun z => z.1.2) at hc
    rw [Dist.cond,Dist.cond,h₁,h₂,h₃,h₄] at hc
    unfold eps
    linarith
  unfold addLaw at *
  linarith

lemma reference_bound (T : Dist G) (n : ℕ) :
    (addLaw T (Q.disp n)).H ≤ T.H + n * ((addLaw T Q.c).H - T.H + Q.eps) := by
  induction n with
  | zero =>
    have he : addLaw T (point (0 : G)) = T := by
      apply test
      intro w
      simp only [addLaw,avg_combine,avg_point,add_zero]
    simp [disp_zero,he]
  | succ n ih =>
    rw [Nat.cast_succ]
    linarith [Q.reference_step T n]

end Chain.Law

namespace Chain

variable {p : ℕ} [Fact p.Prime] [Module (ZMod p) G]

def cross (X Y : Dist G) (t : (ZMod p)ˣ) :=
  combine X Y (fun x y => x - (t : ZMod p) • y)

lemma cross_eq (X Y : Dist G) (t : (ZMod p)ˣ) : cross X Y t = X.diff (dil Y t) := by
  apply test
  intro w
  simp only [cross,diff,dil,avg_combine,avg_push,avg_prod]

-- M06. Submodularity across the edge between two consecutive conditioning points.
lemma cross_edge (X V : Dist G) (W : G → Dist G) (t : (ZMod p)ˣ) :
    (cross X (V.mix fun b => (W b).shift b) t).H + X.H + V.avg (fun b => (W b).H) ≤
    (cross X V t).H + (V.mix W).H + V.avg (fun b => (cross X (W b) t).H) := by
  let u := X.prod (V.join W)
  let f := fun z : G × G × G => (z.1 - (t : ZMod p) • z.2.1,z.2.2)
  let g := fun z : G × G × G => z.2.1
  let r := fun z : G × G => z.1 - (t : ZMod p) • z.2
  have hh := u.submod f g r
  have hp := u.ent_pair (fun z => (f z).1) (fun z => (f z).2)
  have h₁ : u.ent (fun z => r (f z)) = (cross X (V.mix fun b => (W b).shift b) t).H := by
    unfold ent
    congr 1
    apply test
    intro w
    simp only [u,r,f,avg_push,avg_prod,avg_join,cross,avg_combine,avg_mix,
      shift,addLeft_val,smul_add,sub_add_eq_sub_sub]
  have h₂ : u.ent (fun z => (f z,g z)) = X.H + (V.H + V.avg (fun b => (W b).H)) := by
    rw [ent,H_injection]
    · unfold u; rw [H_prod,H_join]
    rintro ⟨x,b,d⟩ ⟨x',b',d'⟩ e
    simp only [f,g,Prod.mk.injEq] at e
    obtain ⟨⟨he,rfl⟩,rfl⟩ := e
    rw [sub_left_inj.mp he]
  have h₃ : u.ent (fun z => (f z).1) = (cross X V t).H := by
    unfold ent
    congr 1
    apply test
    intro w
    simp only [u,f,avg_push,avg_prod,avg_join,avg_const,cross,avg_combine]
  have h₄ : u.ent (fun z => (f z).2) = (V.mix W).H := by
    unfold ent
    congr 1
    apply test
    intro w
    simp only [u,f,avg_push,avg_prod,avg_join,avg_const,avg_mix]
  have h₅ : u.ent (fun z => (r (f z),g z)) =
      V.H + V.avg (fun b => (cross X (W b) t).H) := by
    let e : G × G → G × G := fun z => (z.2 - (t : ZMod p) • z.1,z.1)
    have he : Function.Injective e := by
      rintro ⟨b,x⟩ ⟨b',x'⟩ h
      simp only [e,Prod.mk.injEq] at h
      obtain ⟨h,rfl⟩ := h
      rw [sub_left_inj.mp h]
    have hu : u.push (fun z => (r (f z),g z)) =
        (V.join fun b => cross X (W b) t).push e := by
      apply test
      intro w
      simp only [u,f,g,r,e,avg_push,avg_prod,avg_join,cross,avg_combine]
      rw [avg_comm X V]
      apply avg_congr; intro b _; apply avg_congr; intro x _; apply avg_congr; intro d _
      rw [sub_right_comm x]
    rw [ent,hu,H_injection _ _ he,H_join]
  change u.ent f ≤ _ at hp
  linarith

namespace Law
variable (Q : Law p G)

def F (i j : ℕ) (t : (ZMod p)ˣ) :=
  Q.m.avg fun y => (cross (Q.displ i y) (Q.displ j y) t).H

lemma source_mix (i : ℕ) :
    Q.m.mix (fun y => (Q.displ i y).diff (Q.u y)) = Q.disp (i+1) := by
  apply test
  intro w
  simp only [disp,avg_mix,diff,avg_push,avg_prod,displ_step]
  have he (y : G) : (Q.displ i y).avg (fun x => (Q.u y).avg fun b => w (x-b)) =
      (Q.u y).avg (fun b => (Q.displ i y).avg fun x => w (x-b)) := avg_comm _ _ _
  simp only [he]
  rw [← Q.avg_q (fun y b => (Q.displ i y).avg (fun x => w (x-b))),
      ← Q.avg_q (fun y b => (Q.displ i (y+b)).avg (fun x => w (b+x)))]
  have h := Q.reverse (fun y b => (Q.displ i y).avg (fun x => w (x-b)))
  simp only [sub_neg_eq_add] at h
  simpa only [add_comm] using h.symm

lemma target_mix (j : ℕ) :
    Q.m.mix (fun y => (Q.u y).mix (fun b => Q.displ j (y+b))) = Q.disp j := by
  apply test
  intro w
  simp only [disp,avg_mix]
  rw [← Q.avg_q (fun y b => (Q.displ j (y+b)).avg w)]
  exact Q.stationary (fun y => (Q.displ j y).avg w)

-- M07. Reverse the edge and then forget the intermediate increment.
lemma back_mix (i j : ℕ) (t : (ZMod p)ˣ) :
    Q.m.avg (fun y => (Q.u y).avg (fun b => (cross (Q.displ i y) (Q.displ j (y+b)) t).H))
      ≤ Q.F (i+1) j t := by
  rw [← Q.avg_q (fun y b => (cross (Q.displ i y) (Q.displ j (y+b)) t).H),
      ← Q.reverse (fun y b => (cross (Q.displ i y) (Q.displ j (y+b)) t).H)]
  simp only [add_neg_cancel_right]
  rw [Q.avg_q (fun y b => (cross (Q.displ i (y+b)) (Q.displ j y) t).H)]
  apply mono
  intro y
  let k := fun b => (cross (Q.displ i (y+b)) (Q.displ j y) t).shift b
  have he : (Q.u y).mix k = cross (Q.displ (i+1) y) (Q.displ j y) t := by
    apply test
    intro w
    simp only [k,avg_mix,shift,avg_push,addLeft_val,cross,avg_combine,displ_step,add_sub_assoc]
  rw [← he]
  have hh : (Q.u y).avg (fun b => (k b).H) ≤ ((Q.u y).mix k).H := H_mix _ _
  simpa only [k,shift,H_equiv] using hh

lemma F_edge (i j : ℕ) (t : (ZMod p)ˣ) :
    Q.F i (j+1) t + Q.a i + Q.a j ≤
    (Q.disp (i+1)).H + (Q.disp j).H + Q.F (i+1) j t := by
  have h := Q.m.mono (fun y =>
    cross_edge (Q.displ i y) (Q.u y) (fun b => Q.displ j (y+b)) t)
  have e₁ (y : G) : cross (Q.displ i y) (Q.u y) t = (Q.displ i y).diff (Q.u y) := by
    rw [cross_eq,u_dil]
  have e₂ (y : G) : (Q.u y).mix (fun b => (Q.displ j (y+b)).shift b) = Q.displ (j+1) y := by
    rw [displ_succ]
  simp only [avg_add,e₁,e₂] at h
  rw [← Q.avg_q (fun y b => (Q.displ j (y+b)).H),Q.stationary (fun y => (Q.displ j y).H)] at h
  apply h.trans
  refine add_le_add (add_le_add ?_ ?_) (Q.back_mix i j t)
  · rw [← source_mix]
    exact H_mix _ _
  · rw [← target_mix]
    exact H_mix _ _

end Law
end Chain

namespace Chain.Law

variable {p : ℕ} [Fact p.Prime] [Module (ZMod p) G] (Q : Law p G)

lemma F_end (i : ℕ) (t : (ZMod p)ˣ) : Q.F i 0 t = Q.a i := by
  have he (y : G) : cross (Q.displ i y) (Q.displ 0 y) t = Q.displ i y := by
    apply test
    intro w
    simp only [cross,avg_combine,displ_zero,avg_point,smul_zero,sub_zero]
  simp only [F,he,a]

lemma F_jump (i j : ℕ) (t : (ZMod p)ˣ) :
    Q.F i j t + Q.a i ≤ 2*Q.a (i+j) + j*((i:ℝ)+j)*Q.eps := by
  induction j generalizing i with
  | zero => rw [F_end]; simp [two_mul]
  | succ j ih =>
    have he := Q.F_edge i j t
    have hd := Q.disp_bound (i+1)
    have hl := ih (i+1)
    rw [show i+1+j = i+(j+1) by omega,Nat.cast_succ] at hl
    rw [Nat.cast_succ] at hd ⊢
    linarith [Q.disp_bound j]

-- Equation (5). Average the middle-point estimate over all nonzero slopes.
lemma self_bound (l : ℕ) :
    Q.m.avg (fun y => D p (Q.displ l y) (Q.displ l y)) ≤
      2 * (Q.a (2*l) - Q.a l) + 2 * (l:ℝ)^2 * Q.eps := by
  have hs (t : (ZMod p)ˣ) :
      Q.m.avg (fun y => (Q.displ l y).d (dil (Q.displ l y) t)) = Q.F l l t - Q.a l := by
    have he (y : G) : (Q.displ l y).d (dil (Q.displ l y) t) =
        (cross (Q.displ l y) (Q.displ l y) t).H - (Q.displ l y).H := by
      rw [d,dil_H,cross_eq]
      ring
    simp only [he,avg_sub,F,a]
  change Q.m.avg (fun y => (uniform (ZMod p)ˣ).avg (fun t =>
    (Q.displ l y).d (dil (Q.displ l y) t))) ≤ _
  rw [avg_comm]
  conv => rhs; rw [← (uniform (ZMod p)ˣ).avg_const
    (2 * (Q.a (2*l) - Q.a l) + 2 * (l:ℝ)^2 * Q.eps)]
  apply mono
  intro t
  rw [hs,two_mul l]
  linarith [Q.F_jump l l t]

-- Equation (6). Compare with T by the Ruzsa triangle inequality.
lemma dist_ref (R T : Dist G) (hr : Invar p R) (n : ℕ) :
    Q.m.avg (fun y => R.d (Q.displ n y)) ≤ R.d T +
      n * ((addLaw T Q.c).H - T.H + Q.eps) + (T.H-Q.a n)/2 := by
  let U := dil T (-1 : (ZMod p)ˣ)
  have hu : R.d U = R.d T := by
    have e (W : Dist G) : D p R W = R.d W := by rw [D_symm,D_invar p W R hr,d_symm]
    rw [← e,← e T]; exact D_dil _ _ _
  have h (y : G) : R.d (Q.displ n y) ≤ R.d T +
      ((addLaw (Q.displ n y) T).H - ((Q.displ n y).H + T.H)/2) := by
    have hh := R.d_triangle U (Q.displ n y)
    rw [hu,d_symm U] at hh
    unfold U at hh
    conv at hh => rhs; rhs; rw [d,Dist.neg_add,dil_H]
    exact hh
  have hc : Q.m.avg (fun y => (addLaw (Q.displ n y) T).H) ≤ (addLaw T (Q.disp n)).H := by
    have he : Q.m.mix (fun y => addLaw (Q.displ n y) T) = addLaw T (Q.disp n) := by
      rw [add_comm_law]
      apply test
      intro w
      simp only [addLaw,disp,avg_mix,avg_combine]
    rw [← he]
    exact H_mix _ _
  have he := Q.m.mono h
  simp only [avg_add,avg_div,avg_sub,avg_const] at he
  unfold a
  linarith [Q.reference_bound T n]

def price (T : Dist G) := (addLaw T Q.c).H - T.H + Q.eps

lemma price_nn (T : Dist G) : 0 ≤ Q.price T := by
  rw [price,← Dist.neg_add (p := p)]
  exact add_nonneg (sub_nonneg.mpr (diff_left _ _)) Q.eps_nn

def base (R X Y : Dist G) := (R.d X + R.d Y)/2

lemma compare (R X Y T : Dist G) (hr : Invar p R) (hm : Minimizes p R X Y)
    (l : ℕ) (hl : 1 ≤ l) :
    2^199 * D p X Y ≤
    2^199 * (2 * (Q.a (2*l) - Q.a l) + 2 * (l:ℝ)^2 * Q.eps) +
      (R.d T - base R X Y) + l * Q.price T + (T.H-Q.a 1)/2 := by
  have h := Q.m.mono (fun y => hm (Q.displ l y) (Q.displ l y))
  have he (y : G) : loss p (2^199) R (Q.displ l y) (Q.displ l y) =
      R.d (Q.displ l y) + 2^199 * D p (Q.displ l y) (Q.displ l y) := by
    rw [loss]
    ring
  simp only [he,avg_const,avg_add,avg_scale] at h
  unfold loss at h
  unfold price base
  linarith [Q.self_bound l,Q.dist_ref R T hr l,Q.a_mono hl]

end Chain.Law

namespace Chain

-- M10. This expression is affine in all six entries, so we can average it over labels.
def score (hy hc e ht hu gap : ℝ) :=
  2^199 * (2*(hy-hc) + 2^130 * e) + 64*gap + 2^64 * (hu-ht) + 32*(ht-hc)

lemma score_mono {y c e t u g y' c' e' u' g' : ℝ}
    (h₁ : y ≤ y') (h₂ : c' ≤ c) (h₃ : e ≤ e') (h₄ : u ≤ u') (h₅ : g ≤ g') :
    score y c e t u g ≤ score y' c' e' t u' g' := by
  unfold score
  linarith

lemma score_avg (q : Dist A) (y c e t u g : A → ℝ) :
    q.avg (fun a => score (y a) (c a) (e a) (t a) (u a) (g a)) =
    score (q.avg y) (q.avg c) (q.avg e) (q.avg t) (q.avg u) (q.avg g) := by
  simp only [score,avg_add,avg_sub,avg_scale]

namespace Law
variable {p : ℕ} [Fact p.Prime] [Module (ZMod p) G] (Q : Law p G)

lemma dyadic (R X Y T : Dist G) (hr : Invar p R)
    (hm : Minimizes p R X Y) (j : ℕ) :
    j * (2^199 * D p X Y) ≤
      2^199 * (2 * (Q.a (2^j) - Q.a 1) + 2*((4:ℝ)^j-1)*Q.eps) +
      j * (R.d T - base R X Y) + ((2:ℝ)^j-1) * Q.price T +
      j * ((T.H - Q.a 1)/2) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := Q.compare R X Y T hr hm (2^j) (by exact Nat.one_le_pow _ _ (by decide))
    rw [Nat.cast_pow,Nat.cast_ofNat,← pow_mul, mul_comm j 2, pow_mul,show (2:ℝ)^2=4 by norm_num,
      mul_comm 2 (2^j),← pow_succ] at h
    rw [Nat.cast_succ, pow_succ (4:ℝ), pow_succ (2:ℝ) j]
    have he := mul_nonneg (show 0 ≤ (4:ℝ)^j by positivity) Q.eps_nn
    linarith

-- Sum the dyadic inequalities for 64 scales before averaging over the labels.
lemma certificate (R X Y T : Dist G) (hr : Invar p R) (hm : Minimizes p R X Y) :
    64 * (2^199 * D p X Y) ≤
    score Q.m.H Q.c.H Q.eps T.H (addLaw T Q.c).H (R.d T - base R X Y) := by
  have h := Q.dyadic R X Y T hr hm 64
  have he := Q.price_nn T
  rw [a_one] at h
  unfold price at he h
  unfold score
  rw [Nat.cast_ofNat] at h
  have ha := Q.a_le (2^64)
  have hn := Q.eps_nn
  norm_num at h ha ⊢
  linarith only [h,ha,he,hn]

end Law
end Chain

namespace Chain

variable {p : ℕ} [Fact p.Prime] [Module (ZMod p) G]

abbrev Draw (p : ℕ) := ZMod p × (ZMod p)ˣ

def rot (a : Draw p) (z : G × G) : G × G :=
  (z.1 + a.1 • z.2,(a.2 : ZMod p) • z.2)

omit [Fintype G] in
lemma rot_inj (a : Draw p) : Function.Injective (rot a (G := G)) := by
  rintro ⟨x,b⟩ ⟨y,d⟩ e
  simp only [rot,Prod.mk.injEq] at e
  have hh : b = d := (Equiv.smulRight a.2.ne_zero : G ≃ G).injective e.2
  subst d
  exact Prod.ext (add_right_cancel e.1) rfl

def reroll (t : ZMod p) (a : (ZMod p)ˣ) : Equiv.Perm (Draw p) where
  toFun z := (z.1 + t * z.2, a*z.2)
  invFun z := (z.1 - t * ((a⁻¹ * z.2 : (ZMod p)ˣ) : ZMod p),a⁻¹*z.2)
  left_inv z := by simp only [inv_mul_cancel_left,add_sub_cancel_right,Prod.mk.eta]
  right_inv z := by simp only [mul_inv_cancel_left,sub_add_cancel,Prod.mk.eta]

variable (r : Dist (G × G))

-- S02. Random shear and dilation within a fixed conditional distribution.
def spin (p : ℕ) [Fact p.Prime] [Module (ZMod p) G] :=
  (uniform (Draw p)).mix (fun a => r.push (rot a))

lemma spin_symm (z : G × G) (a : Draw p) :
    spin r p z = spin r p (rot a z) := by
  have he : (spin r p).push (rot a) = spin r p := by
    apply test
    intro w
    simp only [spin,avg_push,avg_mix]
    have hm (b : Draw p) (x : G × G) :
        rot a (rot b x) = rot (reroll a.1 a.2 b) x := by
      simp only [Equiv.coe_fn_mk,rot,reroll,add_smul,Units.val_mul,mul_smul,add_assoc]
    simp only [hm]
    exact uniform_reindex (reroll a.1 a.2) (fun b => r.avg (fun x => w (rot b x)))
  conv => rhs; lhs; rw [← he]
  simp [push_val,(rot_inj a).eq_iff]

def randomize (p : ℕ) [Fact p.Prime] [Module (ZMod p) G] : Law p G where
  q := spin r p
  symm y c t a ha := spin_symm r (y,c) (t,Units.mk0 a ha)

lemma uniform_pair [Nonempty A] [Nonempty B] :
    uniform (A × B) = (uniform A).prod (uniform B) := by
  apply Dist.ext
  rintro ⟨x,y⟩
  simp [Dist.prod_val,uniform,Fintype.card_prod,mul_comm]

def tilted (t : ZMod p) := r.push (fun z => z.1 + t • z.2)
def scaled (a : (ZMod p)ˣ) := dil (r.push Prod.snd) a

lemma y_law :
    (randomize r p).m = (uniform (ZMod p)).mix (tilted r) := by
  apply test
  intro f
  simp only [Law.m,randomize,spin,uniform_pair,avg_push,avg_mix,rot,
    avg_prod,avg_const,tilted]

lemma c_law :
    (randomize r p).c = (uniform (ZMod p)ˣ).mix (scaled r) := by
  apply test
  intro f
  simp only [Law.c,randomize,spin,uniform_pair,avg_push,avg_mix,rot,
    avg_prod,avg_const,scaled,dil]

lemma uH : (uniform (ZMod p)).H = Real.log p := by
  rw [H_uniform,ZMod.card]

lemma unitH : (uniform (ZMod p)ˣ).H ≤ Real.log p := by
  have h := Fintype.card_le_of_injective (fun u : (ZMod p)ˣ => (u : ZMod p)) Units.val_injective
  rw [ZMod.card] at h
  rw [H_uniform]
  exact Real.log_le_log (by positivity) (by exact_mod_cast h)

def yavg (p : ℕ) [Fact p.Prime] [Module (ZMod p) G] :=
  (uniform (ZMod p)).avg (fun t => (tilted r t).H)

def tavg (p : ℕ) [Fact p.Prime] [Module (ZMod p) G] (T : Dist G) :=
  (uniform (ZMod p)ˣ).avg (fun a => (addLaw T (scaled r a)).H)

lemma rand_y : (randomize r p).m.H ≤ Real.log p + yavg r p := by
  rw [y_law,← uH]
  exact H_mix_le _ _

lemma rand_c : (r.push Prod.snd).H ≤ (randomize r p).c.H ∧
    (randomize r p).c.H ≤ Real.log p + (r.push Prod.snd).H := by
  rw [c_law]
  have he : (uniform (ZMod p)ˣ).avg (fun a => (scaled r a).H) = (r.push Prod.snd).H := by
    simp only [scaled,dil_H,avg_const]
  constructor
  · rw [← he]
    exact H_mix _ _
  · exact (H_mix_le _ _).trans (add_le_add unitH he.le)

lemma rand_joint : r.H ≤ (randomize r p).q.H := by
  have he : (uniform (Draw p)).avg (fun a => (r.push (rot a)).H) = r.H := by
    simp only [H_injection _ _ (rot_inj _),avg_const]
  conv => lhs; rw [← he]
  exact H_mix _ _

-- S03. Charge at most log p for each of the two random scalars.
lemma rand_eps : (randomize r p).eps ≤
    yavg r p + (r.push Prod.snd).H - r.H + 2 * Real.log p := by
  unfold Law.eps
  linarith [rand_y (p := p) r,(rand_c (p := p) r).2,rand_joint (p := p) r]

lemma rand_price (T : Dist G) :
    (addLaw T (randomize r p).c).H ≤ Real.log p + tavg r p T := by
  have he : addLaw T (randomize r p).c =
      (uniform (ZMod p)ˣ).mix (fun a => addLaw T (scaled r a)) := by
    rw [c_law]
    apply test
    intro w
    simp only [addLaw,avg_combine,avg_mix]
    exact avg_comm T _ _
  rw [he]
  exact (H_mix_le _ _).trans (add_le_add unitH le_rfl)

lemma rand_score (R X Y T : Dist G) (hr : Invar p R) (hm : Minimizes p R X Y) :
    64 * (2^199 * D p X Y) ≤ score (Real.log p + yavg r p) (r.push Prod.snd).H
      (yavg r p + (r.push Prod.snd).H - r.H + 2 * Real.log p)
      T.H (Real.log p + tavg r p T) (R.d T - Law.base R X Y) :=
  ((randomize r p).certificate R X Y T hr hm).trans
    (score_mono (rand_y r) (rand_c r).1 (rand_eps r) (rand_price r T) le_rfl)

end Chain

namespace Polar
open Chain

variable {p : ℕ} [Fact p.Prime] [Module (ZMod p) G]
variable (q : State A G)

def shear (t : ZMod p) : GLtwo p where
  val := !![1,t;0,1]
  inv := !![1,-t;0,1]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Fin.sum_univ_two]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Fin.sum_univ_two]

def eAct (M : GLtwo p) (σ : Equiv.Perm A) : Equiv.Perm (Sample A G) :=
  σ.prodCongr (lin M)

lemma eAct_pres (hq : Symmetric p q) (M : GLtwo p) :
    ∃ σ : Equiv.Perm A, q.push (eAct M σ) = q := by
  obtain ⟨σ,h⟩ := hq M
  refine ⟨σ,?_⟩
  apply Dist.ext
  rintro z
  obtain ⟨⟨t,v⟩,rfl⟩ := (eAct M σ : Equiv.Perm (Sample A G)).surjective z
  rw [push_equiv]
  exact (h t v).symm

lemma transform {u : Dist A} {v : Dist B} (e : A → A) (he : u.push e = u)
    (t : A × B → C) (f : A × B → E) :
    (u.prod v).cond (fun z => t (e z.1,z.2)) (fun z => f (e z.1,z.2)) =
      (u.prod v).cond t f := by
  have h := u.push_prod v e id
  rw [he,push_id] at h
  have hh := (u.prod v).cond_push (fun z => (e z.1,id z.2)) t f
  rw [h] at hh
  exact hh.symm

def obs (z : Pair A G) := (tags z,sum₂ z)
def held (z : Pair A G) := val₂ z.1

-- S01. Apply a shear only to the first copy and permute its label.
lemma tilted_eq (hq : Symmetric p q) (t : ZMod p) :
    (q.prod q).cond obs (fun z => sum₁ z + t • held z) = (q.prod q).cond obs sum₁ := by
  obtain ⟨σ,h⟩ := eAct_pres q hq (shear t)
  have he := transform (v := q) _ h obs sum₁
  let e := eAct (G := G) (shear t) σ
  have hx (z : Sample A G) : e z = (σ z.1, val₁ z + t • val₂ z,val₂ z) := by
    change (σ z.1,act (shear t) z.2) = _
    simp [act,shear,val₁,val₂]
  have hs : (fun z : Pair A G => sum₁ (e z.1,z.2)) = fun z => sum₁ z + t • held z := by
    funext z
    rw [hx]
    simp only [sum₁,held,val₁,val₂,add_right_comm]
  change (q.prod q).cond (fun z => obs (e z.1,z.2)) (fun z => sum₁ (e z.1,z.2)) = _ at he
  rw [hs] at he
  refine Eq.trans ?_ he
  exact cond_relabel _ _ _ _ (fun z => ((σ z.1.1,z.1.2),z.2))
    (fun z => ((σ.symm z.1.1,z.1.2),z.2))
    (by intro z; rw [hx]; rfl)
    (by intro z; rw [hx]; simp [obs,tags,val₂,sum₂])

lemma second_plus (hq : Symmetric p q) : (q.prod q).cond tags sum₂ = h (plus q) :=
  (plus_cond q Prod.snd).symm.trans (swapped _ (children_symm hq).1)

lemma held_H (hq : Symmetric p q) :
    (q.prod q).cond obs held = h q - stepD q := by
  have he := q.polar_split Prod.fst val₂
  rw [swapped q hq] at he
  change (q.prod q).cond tags sum₂ + (q.prod q).cond obs held = _ at he
  rw [second_plus q hq] at he
  unfold stepD
  linarith

lemma held_given (hq : Symmetric p q) :
    (q.prod q).cond (fun z => (obs z,sum₁ z)) held = h (minus q) := by
  rw [← swapped (minus q) (children_symm hq).2,minus,cond_push]
  exact cond_relabel _ _ _ _ (fun z => (z.1.1,z.2,z.1.2))
    (fun z => ((z.1,z.2.2),z.2.1)) (fun _ => rfl) (fun _ => rfl)

lemma sum₁_bound : (q.prod q).cond obs sum₁ ≤ h q + stepD q := by
  rw [stepD,add_sub_cancel,h_plus]
  exact (q.prod q).cond_mono obs sum₁ Prod.fst

lemma rotate_noise (hq : Symmetric p q) (T : Dist G) (a : (ZMod p)ˣ) :
    (q.prod T).cond (fun z => z.1.1) (fun z => (a : ZMod p) • val₂ z.1 + z.2) =
      noise T (row q) := by
  let M := swapMat p * diag a
  obtain ⟨σ,h⟩ := eAct_pres q hq M
  rw [row,noise_map]
  have he := transform (v := T) _ h (fun z => z.1.1) (fun z => val₁ z.1 + z.2)
  have hx (x : Sample A G) : val₁ (eAct (G := G) M σ x) = (a : ZMod p) • val₂ x := by
    change (act M x.2).1 = _
    rw [act_mul]
    simp [-ZMod.inv_coe_unit,act,swapMat,diag,val₂]
  simp only [hx] at he
  refine Eq.trans ?_ he
  exact cond_relabel _ _ _ _ σ σ.symm (fun _ => rfl) (fun z => σ.symm_apply_apply z.1.1)

lemma noise_obs (hq : Symmetric p q) (T : Dist G) (a : (ZMod p)ˣ) :
    ((q.prod q).prod T).cond (fun z => obs z.1)
      (fun z => (a : ZMod p) • held z.1 + z.2) ≤ noise T (row q) := by
  rw [← rotate_noise q hq T a]
  refine ((q.prod q).prod T).cond_mono (fun z => obs z.1)
    (fun z => (a : ZMod p) • held z.1 + z.2) (fun z => z.1.1) |>.trans ?_
  have h : ((q.prod q).prod T).push (fun z => (z.1.1,z.2)) = q.prod T := by
    apply test
    intro w
    simp only [avg_push,avg_prod,avg_const]
  conv => rhs; rw [← h]
  rw [cond_push]; exact le_rfl

end Polar

namespace Dist

variable (v : Dist (A × B)) (b : B)

def fibers (s : A) := v.fiber s b

lemma fibers_ent (f : B → C) :
    (v.push Prod.fst).avg (fun s => ((v.fiber s b).push f).H) =
      v.cond Prod.fst (fun z => f z.2) := by
  have hh := (v.push Prod.fst).cond_join (fun s => v.fiber s b) (fun _ => f)
  rw [restore] at hh
  exact hh.symm

lemma fibers_pair :
    (v.push Prod.fst).avg (fun s => (v.fiber s b).H) =
      v.cond Prod.fst Prod.snd := by
  have hh := (v.push Prod.fst).cond_second (fun s => v.fiber s b)
  rw [restore] at hh
  exact hh.symm

lemma fibers_noise (f : B → G) (T : Dist G) :
    (v.push Prod.fst).avg (fun s => (addLaw ((v.fiber s b).push f) T).H) =
      (v.prod T).cond (fun z => z.1.1) (fun z => f z.1.2 + z.2) := by
  have h : (v.push Prod.fst).join (fun s => (v.fiber s b).push f) =
      v.push (fun z => (z.1,f z.2)) := by
    apply test
    intro w
    conv => rhs; rw [avg_push]; lhs; rw [← restore v b]
    simp only [avg_join,avg_push]
  rw [← noise_join,h,noise_map]

lemma noise_fiber_avg (u : Dist (A × G)) :
    (u.push Prod.fst).avg (fun s => noise (u.fiber s 0) u) = ch (tagAdd u u) := by
  let r := u.push Prod.fst
  let k := fun s => u.fiber s 0
  have hh : r.join k = u := u.restore 0
  have he : r.avg (fun s => noise (k s) (r.join k)) = ch (tagAdd (r.join k) (r.join k)) := by
    rw [tagAdd_join,ch_join,avg_prod]
    simp only [noise_join]
    exact avg_comm r r _
  rw [hh] at he
  exact he

end Dist

namespace Polar
open Chain

variable {p : ℕ} [Fact p.Prime] [Module (ZMod p) G]
variable (q : State A G)

-- Store the two labels and the second coordinate of the sum before conditioning.
def observed := (q.prod q).push (fun z => (obs z,sum₁ z,held z))

def weights := (observed q).push Prod.fst
def tab (s : (A × A) × G) := (observed q).fiber s 0

lemma obs_y (hq : Symmetric p q) :
    (weights q).avg (fun s => yavg (tab q s) p) = (q.prod q).cond obs sum₁ := by
  unfold yavg
  rw [avg_comm]
  conv => rhs; rw [← (uniform (ZMod p)).avg_const ((q.prod q).cond obs sum₁)]
  apply avg_congr
  intro t _
  unfold weights tab tilted
  rw [fibers_ent (observed q) 0 (fun z => z.1 + t • z.2), observed,cond_push]
  exact tilted_eq q hq t

lemma obs_c (hq : Symmetric p q) :
    (weights q).avg (fun s => ((tab q s).push Prod.snd).H) = h q - stepD q := by
  unfold weights tab
  rw [fibers_ent,observed,cond_push]
  exact held_H q hq

lemma obs_joint (hq : Symmetric p q) :
    (weights q).avg (fun s => (tab q s).H) =
      (q.prod q).cond obs sum₁ + h (minus q) := by
  unfold weights tab
  rw [fibers_pair,observed,cond_push,← held_given q hq,cond_refine]

lemma obs_error (hq : Symmetric p q) :
    (weights q).avg (fun s => yavg (tab q s) p + ((tab q s).push Prod.snd).H -
      (tab q s).H + 2 * Real.log p) = leakage q + 2 * Real.log p := by
  rw [avg_add,avg_sub,avg_add,obs_y q hq,obs_c q hq,obs_joint q hq,avg_const]
  unfold leakage stepD
  ring

lemma obs_price (hq : Symmetric p q) (T : Dist G) :
    (weights q).avg (fun s => tavg (tab q s) p T) ≤ noise T (row q) := by
  unfold tavg
  rw [avg_comm]
  conv => rhs; rw [← (uniform (ZMod p)ˣ).avg_const (noise T (row q))]
  apply mono
  intro a
  have he (s : (A × A) × G) : addLaw T (scaled (tab q s) a) =
      addLaw ((tab q s).push fun z => (a : ZMod p) • z.2) T := by
    rw [add_comm_law,scaled,dil,push_push]
  simp only [he]
  unfold weights tab
  rw [fibers_noise (observed q) 0 (fun z => (a : ZMod p) • z.2) T]
  let v := fun z : Pair A G => (obs z,sum₁ z,held z)
  have hh := (q.prod q).push_prod T v id
  rw [push_id] at hh
  change (((q.prod q).push v).prod T).cond _ _ ≤ _
  rw [← hh,cond_push]
  exact noise_obs q hq T a

variable (R X Y : Dist G) (hr : Invar p R) (hm : Minimizes p R X Y)

-- First average over the observation, then over an independent comparison label.
include hr hm in
lemma score_fiber (hq : Symmetric p q) (T : Dist G) :
    64 * (2^199 * D p X Y) ≤
      score (Real.log p + (h q + stepD q)) (h q - stepD q)
        (leakage q + 2 * Real.log p) T.H
        (Real.log p + noise T (row q)) (R.d T - Law.base R X Y) := by
  have hh := (weights q).mono (fun s => rand_score (tab q s) R X Y T hr hm)
  rw [avg_const,score_avg,obs_error q hq,obs_c q hq,avg_add,avg_const,obs_y q hq,
    avg_const,avg_add,avg_const,avg_const] at hh
  exact hh.trans (score_mono (add_le_add le_rfl (sum₁_bound q)) le_rfl le_rfl
    (add_le_add le_rfl (obs_price q hq T)) le_rfl)

include hr in
lemma row_price :
    ((row q).push Prod.fst).avg (fun s => R.d ((row q).fiber s 0)) = cost R q := by
  let u := row q
  let v := u.push Prod.fst
  let k := fun s => u.fiber s 0
  have hh : v.join k = u := u.restore 0
  have he (s : A) : R.d (k s) = (addLaw (k s) R).H - (R.H + (k s).H)/2 := by
    rw [cost_ref R hr,D_symm,D_invar p _ R hr,d_symm,add_sub_cancel_right]
  change v.avg (fun s => R.d (k s)) = _
  simp only [he,avg_sub,avg_add,avg_div,avg_const]
  rw [← noise_join,← ch_join,hh]
  unfold u
  rw [row_h]; rfl

include hr hm in
lemma score_node (hq : Symmetric p q) :
    64 * (2^199 * D p X Y) ≤
      score (Real.log p + (h q + stepD q)) (h q - stepD q)
        (leakage q + 2 * Real.log p) (h q)
        (Real.log p + (h q + stepD q)) (cost R q - Law.base R X Y) := by
  have hh := ((row q).push Prod.fst).mono
    (fun s => score_fiber q R X Y hr hm hq ((row q).fiber s 0))
  have hh' : ((row q).push Prod.fst).avg (fun s => ((row q).fiber s 0).H) = h q :=
    (fibers_pair (row q) 0).trans (row_h q)
  rw [avg_const,score_avg,avg_const,avg_const,avg_const,hh',avg_add,avg_const,
    noise_fiber_avg,row_h_plus,avg_sub,row_price q R hr,avg_const] at hh
  rw [show h q + stepD q = h (plus q) by unfold stepD; ring]
  have ht : h q + stepD q = h (plus q) := by unfold stepD; ring
  rw [ht] at hh
  exact hh

end Polar

namespace Polar
open Chain

def expense (z d e g : ℝ) :=
  2^199 * (2*(z+2*d) + 2^130*(e+2*z)) + 64*g + 2^64 * (z+d) + 32*d

lemma node_expense {p : ℕ} [Fact p.Prime] [Module (ZMod p) G] (q : State A G)
    (R X Y : Dist G) (hr : Invar p R) (hm : Minimizes p R X Y) (hq : Symmetric p q) :
    64 * (2^199 * D p X Y) ≤
      expense (Real.log p) (stepD q) (leakage q) (cost R q - Law.base R X Y) := by
  apply (score_node q R X Y hr hm hq).trans
  unfold score expense
  exact le_of_eq (by ring)

lemma layer_expense {p : ℕ} [Fact p.Prime] [Module (ZMod p) G]
    (L : Layer p G) (R X Y : Dist G) (hr : Invar p R) (hm : Minimizes p R X Y) :
    64 * (2^199 * D p X Y) ≤
      expense (Real.log p) (levD L) (levE L) (levC R L - Law.base R X Y) := by
  have hh := (uniform L.Node).mono (fun i => node_expense (L.law i) R X Y hr hm (L.symm i))
  simp only [expense,avg_const,avg_add,avg_scale,avg_sub] at hh
  exact hh

-- Exact arithmetic after tensor amplification in natural logarithmic units.
lemma expense_lt (k z d e g : ℝ) (hk : 0 < k) (hz : 2^165*z ≤ k)
    (hd : d ≤ 7*k) (he : 2^159*e ≤ k) (hg : g ≤ (2+2^162)*k) :
    expense z d e g < 64 * (2^199 * k) := by
  unfold expense
  norm_num at hz he hg ⊢
  linarith

set_option maxRecDepth 4096 in
lemma impossible {p : ℕ} [Fact p.Prime] (u : Extremum p)
    (hu : 2^165 * Real.log p ≤ u.k) : False := by
  obtain ⟨L,hd,hg,he⟩ := init_stat u.R u.X u.Y u.invR u.positive
  have hh := layer_expense L u.R u.X u.Y u.invR u.optimal
  have hgap : levC u.R L - Law.base u.R u.X u.Y ≤ (2+2^162) * D p u.X u.Y := by
    unfold Law.base
    linarith
  exact (expense_lt _ _ _ _ _ u.positive hu hd he hgap).not_ge hh

end Polar

-- Public normalization checks for the subspace law and the difference convolution.
lemma unifSubspace_apply {p n : ℕ} [Fact p.Prime]
    (W : Submodule (ZMod p) (Space p n)) (x : Space p n) :
    unifSubspace W x = if x ∈ W then (Fintype.card W : ℝ)⁻¹ else 0 := by
  unfold unifSubspace Dist.box
  rw [push_val]
  split
  next hx =>
    rw [sum_eq_single (⟨x,hx⟩ : W)]
    · simp [uniform]
    · intro y _ hy
      exact ite_eq_right (fun e => hy (Subtype.ext e))
    · simp
  next hx =>
    apply sum_eq_zero
    intro y _
    exact ite_eq_right (fun e : (y : Space p n) = x => hx (by rw [← e]; exact y.property))

lemma ruzsaDist_p_eq {p n : ℕ} [Fact p.Prime] (X Y : Space p n → ℝ) :
    ruzsaDist_p X Y =
      (rawH (fun z => ∑ y, X (z+y) * Y y) - (rawH X + rawH Y)/2) / Real.log p := by
  have he : rawPush (fun a : Space p n × Space p n => X a.1 * Y a.2)
      (fun a => a.1 - a.2) = fun z => ∑ y, X (z+y) * Y y := by
    funext z
    rw [rawPush,Fintype.sum_prod_type,sum_comm]
    simp [sub_eq_iff_eq_add]
  rw [ruzsaDist_p,rawDist,he]

theorem invariant_bound (p : ℕ) [Fact p.Prime] [Module (ZMod p) G]
    (R : Dist G) (hr : Invar p R) : PFRBound p R := by
  by_contra hn
  obtain ⟨X,Y,hk,hm⟩ := positive_extremizer p R hr hn
  let u : Extremum p :=
    { E := G, R := R, X := X, Y := Y, invR := hr, optimal := hm, positive := hk }
  obtain ⟨v,hv⟩ := u.amplify (2^165 * Real.log p)
  exact Polar.impossible v hv

-- The public statement uses raw nonnegative mass functions of total mass one.
theorem dilation_invariant_pfr {p n : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    (X0 : (Fin n → ZMod p) → ℝ) (hn : ∀ x, 0 ≤ X0 x) (ht : ∑ x, X0 x = 1)
    (hi : ∀ a : ZMod p, a ≠ 0 → ∀ x, X0 (a • x) = X0 x) :
    ∃ W : Submodule (ZMod p) (Fin n → ZMod p),
      ruzsaDist_p X0 (unifSubspace W) ≤ (2 : ℝ)^200 * ruzsaDist_p X0 X0 := by
  let R : Dist (Space p n) := ⟨X0,hn,ht⟩
  exact export_bound hp R (invariant_bound p R hi)

end
end U4TransferDilationPFR

