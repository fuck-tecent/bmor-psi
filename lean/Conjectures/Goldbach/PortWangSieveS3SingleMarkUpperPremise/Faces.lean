import Conjectures.Goldbach.PortWangSieveS3SingleMarkUpperPremise.Measure

section

/-! A finite incidence certificate for successive coning of a bounded polytope. -/
noncomputable section
namespace WangS7.Poly.Cert
open Finset
open scoped ENNReal

variable {n k : ℕ}

def hit (a j : ℕ) : Prop := a.testBit j = true
def cover (a b : ℕ) : Bool := (a &&& b) == a
def next (a j : ℕ) : ℕ := a ||| (1 <<< j)

theorem cover_hit {a b j : ℕ} (h : cover a b) (ha : hit a j) : hit b j := by
  have h' : a &&& b = a := eq_of_beq h
  unfold hit at *
  have ht := congrArg (fun i : ℕ => i.testBit j) h'
  simpa only [Nat.testBit_and,ha,Bool.true_and] using ht

theorem next_hit {a j i : ℕ} : hit (next a j) i ↔ i=j ∨ hit a i := by
  unfold hit next
  rw [Nat.testBit_or,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow,Bool.or_eq_true,
    decide_eq_true_eq,or_comm,eq_comm (a:=j)]

def Marks (a : ℕ) (u : Fin k → ℕ) : Prop := ∀ i, hit a i ↔ ∃ t, u t = i

theorem Marks.cons {a : ℕ} {u : Fin k → ℕ} (h : Marks a u) (j : ℕ) :
    Marks (next a j) (Fin.cons j u : Fin (k+1) → ℕ) := by
  intro i
  rw [next_hit,h,Fin.exists_fin_succ]
  simp [eq_comm]

theorem sum_get {α : Type*} (L : List α) (f : α → ℕ) :
    (∑ i : Fin L.length, f (L.get i)) = (L.map f).sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    change (∑ i : Fin (xs.length+1), f ((x::xs).get i)) = _
    rw [Fin.sum_univ_succ,List.map_cons,List.sum_cons]
    exact congrArg (fun z => f x + z) ih

structure FanData (n : ℕ) where
  F : Fee n
  U : List (Plane n)
  p : ℕ → Plane n
  T : ℕ
  hT : 0 < T
  control : Controls U

structure Tag where
  key : ℕ
  d : ℕ
  m : ℕ
  deriving Inhabited

structure Side where
  i : ℕ
  h : ℕ
  deriving Inhabited, DecidableEq

structure Spot where
  tight : ℕ
  cost : ℕ
  sides : List Side
  deriving Inhabited

namespace FanData

def scale (s : FanData n) (k : ℕ) := (s.T:ℝ)^(n+1-k)

theorem scale_pos (s : FanData n) (k : ℕ) : 0 < s.scale k := by
  have := s.hT
  unfold scale
  positivity

theorem scale_step (s : FanData n) {k : ℕ} (hk : k < n) :
    s.scale k = (s.T:ℝ)*s.scale (k+1) := by
  unfold scale
  rw [show n+1-k=n+1-(k+1)+1 by omega,pow_succ',show n+1-(k+1)=n-k by omega]

def planes (s : FanData n) (u : Fin k → ℕ) : Fin k → Plane n := fun i => s.p (u i)

def Sound (s : FanData n) (k : ℕ) (r : Tag) : Prop :=
  ∀ u : Fin k → ℕ, Marks r.key u →
    s.F.Estimate (face s.U (s.planes u)) (s.planes u) (r.d/s.scale k) (r.m/s.scale k)

structure Apt (s : FanData n) (v : Spot) (o : Vec n) : Prop where
  good : s.F.Good o
  upper : s.F.cost o ≤ v.cost
  zero : ∀ j, hit v.tight j → (s.p j).atPoint o = 0
  all : ∀ a ∈ s.U, 0 < a.atPoint o → ∃ t ∈ v.sides, s.p t.i = a
  eval : ∀ t ∈ v.sides, (s.p t.i).atPoint o = (t.h:ℝ)/s.T

def Correct (s : FanData n) (v : Spot) : Prop := ∃ o, s.Apt v o

def Conflict (s : FanData n) (a : ℕ) : Prop :=
  ∀ x, (∀ p ∈ s.U, 0 ≤ p.atPoint x) → (∀ j, hit a j → (s.p j).atPoint x = 0) → False

theorem Conflict.empty {s : FanData n} {a b : ℕ} (h : s.Conflict a) (hb : cover a b) (k : ℕ) :
    s.Sound k ⟨b,0,0⟩ := by
  intro u hu
  have he : face s.U (s.planes u) = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro x hx
    refine h x hx.1 ?_
    intro j hj
    obtain ⟨i,rfl⟩ := (hu j).mp (cover_hit hb hj)
    exact hx.2 i
  rw [he]
  simp only [Nat.cast_zero,zero_div]
  exact Fee.estimate_empty _ _

theorem planes_cons (s : FanData n) (u : Fin k → ℕ) (j : ℕ) :
    s.planes (Fin.cons j u : Fin (k+1) → ℕ) = Fin.cons (s.p j) (s.planes u) := by
  funext i
  cases i using Fin.cases <;> simp [planes]

theorem Sound.root {s : FanData n} {r : Tag} (h : s.Sound 0 r) (hz : r.key = 0) :
    s.F.content {x | ∀ p ∈ s.U, 0 ≤ p.atPoint x} ≤
      ENNReal.ofReal ((r.m/s.scale 0)/(n.succ.factorial:ℝ)) := by
  have hu : Marks r.key (fun i : Fin 0 => Fin.elim0 i) := by simp [Marks,hz,hit]
  simpa only [face,IsEmpty.forall_iff,and_true] using (h _ hu).root

end FanData

end WangS7.Poly.Cert
end

end

section

/-! Homogeneous integer data and the common coordinate denominator. -/
noncomputable section
namespace WangS7.Poly.Cert
open Finset
open scoped ENNReal

variable {n k : ℕ}

def sumZ : ℕ → (ℕ → ℤ) → ℤ
  | 0,_ => 0
  | k+1,f => sumZ k f + f k

def mulZ : ℕ → (ℕ → ℤ) → ℤ
  | 0,_ => 1
  | k+1,f => mulZ k f * f k

def sumN : ℕ → (ℕ → ℕ) → ℕ
  | 0,_ => 0
  | k+1,f => sumN k f + f k

def mulN : ℕ → (ℕ → ℕ) → ℕ
  | 0,_ => 1
  | k+1,f => mulN k f * f k

def every : ℕ → (ℕ → Bool) → Bool
  | 0,_ => true
  | k+1,f => every k f && f k

theorem every_iff {f : ℕ → Bool} : every n f ↔ ∀ i : Fin n, f i := by
  induction n with
  | zero => simp [every]
  | succ n ih =>
    rw [every,Bool.and_eq_true,ih,Fin.forall_fin_succ']
    simp only [Fin.val_castSucc,Fin.val_last]

theorem sumZ_cast (f : ℕ → ℤ) : (sumZ n f : ℝ) = ∑ i : Fin n, (f i:ℝ) := by
  induction n with
  | zero => simp [sumZ]
  | succ n ih => simp [sumZ,ih,Fin.sum_univ_castSucc]

theorem mulZ_cast (f : ℕ → ℤ) : (mulZ n f : ℝ) = ∏ i : Fin n, (f i:ℝ) := by
  induction n with
  | zero => simp [mulZ]
  | succ n ih => simp [mulZ,ih,Fin.prod_univ_castSucc]

theorem sumN_cast (f : ℕ → ℕ) : (sumN n f : ℝ) = ∑ i : Fin n, (f i:ℝ) := by
  induction n with
  | zero => simp [sumN]
  | succ n ih => simp [sumN,ih,Fin.sum_univ_castSucc]

theorem mulN_cast (f : ℕ → ℕ) : (mulN n f : ℝ) = ∏ i : Fin n, (f i:ℝ) := by
  induction n with
  | zero => simp [mulN]
  | succ n ih => simp [mulN,ih,Fin.prod_univ_castSucc]

def mask : List ℕ → ℕ
  | [] => 0
  | i::is => next (mask is) i

theorem mask_hit (L : List ℕ) (i : ℕ) : hit (mask L) i ↔ i ∈ L := by
  induction L with
  | nil => simp [mask,hit]
  | cons j js ih => rw [mask,next_hit,ih,List.mem_cons]

def zget (L : List ℤ) (i : ℕ) := L[i]?.getD 0
def nget (L : List ℕ) (i : ℕ) := L[i]?.getD 0

structure Line where
  a : List ℤ
  b : ℤ
  deriving Inhabited

structure Grid where
  rows : List Line
  T : ℕ

namespace Grid
variable (G : Grid)

def row (i : ℕ) := G.rows[i]?.getD default
def slope (i : ℕ) := zget (G.row i).a
def atI (n : ℕ) (x : List ℕ) (i : ℕ) :=
  (G.row i).b + sumZ n (fun j => G.slope i j * (nget x j:ℤ))
def plane (n i : ℕ) : Plane n :=
  ⟨fun j => (G.slope i j:ℝ), ((G.row i).b:ℝ)/G.T⟩
def box (n : ℕ) := (List.range G.rows.length).map (G.plane n)
def vec (n : ℕ) (x : List ℕ) : Vec n := fun i => (nget x i:ℝ)/G.T

def setup (F : Fee n) (hT : 0 < G.T) (h : Controls (G.box n)) : FanData n :=
  ⟨F,G.box n,G.plane n,G.T,hT,h⟩

theorem eval (x : List ℕ) (i : ℕ) :
    (G.plane n i).atPoint (G.vec n x) = (G.atI n x i:ℝ)/G.T := by
  simp only [Plane.atPoint,plane,vec,atI,Int.cast_add,sumZ_cast,Int.cast_mul,
    Int.cast_natCast,add_div,sum_div,mul_div_assoc]

theorem mem_box {i : ℕ} (hi : i < G.rows.length) : G.plane n i ∈ G.box n :=
  List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩

end Grid

end WangS7.Poly.Cert
end

end

section

/-! The terminal estimate is independent of the order of the active constraints. -/
noncomputable section
namespace WangS7.Poly.Cert
open Finset
open scoped ENNReal

variable {n k : ℕ}

namespace FanData
variable {s : FanData n} {v : Spot} {r : Tag}

theorem permute_det {u w : Fin n → ℕ} (h : ∀ i, ∃ j, w j = u i)
    (hd : (normals (s.planes u)).det ≠ 0) :
    |(normals (s.planes w)).det| = |(normals (s.planes u)).det| := by
  choose f hf using h
  have hi : Function.Injective f := by
    intro i j he
    by_contra hij
    apply hd
    apply Matrix.det_zero_of_row_eq hij
    have hh := (hf i).symm.trans ((congrArg w he).trans (hf j))
    funext l
    simp only [normals,Matrix.of_apply,planes,hh]
  let e := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi)
  have hm : normals (s.planes u) =
      (normals (s.planes w)).submatrix e (Equiv.refl _) := by
    ext i j
    change ((s.p (u i)).a j) = ((s.p (w (f i))).a j)
    rw [hf]
  rw [hm,Matrix.abs_det_submatrix_equiv_equiv]

theorem terminal (hv : s.Correct v) (hc : cover r.key v.tight)
    (u : Fin n → ℕ) (hu : ∀ i, hit r.key (u i))
    (hd : (s.T:ℝ) ≤ (r.d:ℝ) * |(normals (s.planes u)).det|)
    (hm : r.d*v.cost ≤ r.m) : s.Sound n r := by
  obtain ⟨o,ho⟩ := hv
  intro w hw
  have ht : 0 < (s.T:ℝ) := by exact_mod_cast s.hT
  have hz : (normals (s.planes u)).det ≠ 0 := by
    intro h
    rw [h,abs_zero,mul_zero] at hd
    exact ht.not_ge hd
  have he := permute_det (s:=s) (u:=u) (w:=w) (fun i => (hw _).mp (hu i)) hz
  have ha (i : Fin n) : (s.planes w i).atPoint o = 0 :=
    ho.zero _ (cover_hit hc ((hw _).mpr ⟨i,rfl⟩))
  have hn : 0 < |(normals (s.planes w)).det| := he.symm ▸ abs_pos.mpr hz
  have h₁ : |(normals (s.planes w)).det|⁻¹ ≤ (r.d:ℝ)/s.scale n := by
    rw [scale,show n+1-n=1 by omega,pow_one,← one_div,div_le_div_iff₀ hn ht,one_mul,he]
    exact hd
  refine (Fee.estimate_leaf ha ho.good (abs_pos.mp hn)).mono (Set.Subset.refl _) h₁ ?_
  calc
    _ ≤ (r.d:ℝ)/s.scale n * v.cost :=
      mul_le_mul h₁ ho.upper (s.F.nonneg ho.good) (div_nonneg (by positivity) (s.scale_pos _).le)
    _ ≤ _ := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hm) (s.scale_pos _).le

end FanData

end WangS7.Poly.Cert
end

end

section

/-! Integer arithmetic on the volume and first moment of each certified face. -/
noncomputable section
namespace WangS7.Poly.Cert
open Finset
open scoped ENNReal

variable {n k : ℕ}

structure Arc where
  side : Side
  row : Tag

def Arc.vol (e : Arc) := e.side.h * e.row.d
def Arc.wgt (C : ℕ) (e : Arc) := e.side.h * (e.row.m + e.row.d*C)

namespace FanData
variable {s : FanData n}

theorem fan (hk : k < n) (v : Spot) (r : Tag) (L : List Arc)
    (hv : s.Correct v) (hc : cover r.key v.tight)
    (hw : L.map Arc.side = v.sides)
    (he : ∀ e ∈ L, e.row.key = next r.key e.side.i ∧ s.Sound (k+1) e.row)
    (hd : (L.map Arc.vol).sum ≤ r.d)
    (hm : (L.map (Arc.wgt v.cost)).sum ≤ r.m) :
    s.Sound k r := by
  obtain ⟨o,ho⟩ := hv
  intro u hu
  let p (i : Fin L.length) := s.p (L.get i).side.i
  let D (i : Fin L.length) := ((L.get i).row.d:ℝ)/s.scale (k+1)
  let M (i : Fin L.length) := ((L.get i).row.m:ℝ)/s.scale (k+1)
  have hz (i : Fin k) : (s.planes u i).atPoint o = 0 :=
    ho.zero (u i) (cover_hit hc ((hu _).mpr ⟨i,rfl⟩))
  have hE : Exits s.U (s.planes u) o univ p := by
    intro a ha hpos _ _ _
    obtain ⟨t,ht,ht'⟩ := ho.all a ha hpos
    rw [← hw] at ht
    obtain ⟨e,hmem,rfl⟩ := List.mem_map.mp ht
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp hmem
    refine ⟨i,mem_univ _,?_⟩
    unfold p
    rw [hi,ht']
    assumption
  have hs (i : Fin L.length) : (p i).atPoint o = ((L.get i).side.h:ℝ)/s.T := by
    apply ho.eval
    rw [← hw]
    exact List.mem_map.mpr ⟨_,List.get_mem L i,rfl⟩
  have htop (i : Fin L.length) (_ : i ∈ univ) :
      s.F.Estimate (face s.U (Fin.cons (p i) (s.planes u))) (Fin.cons (p i) (s.planes u))
        (D i) (M i) := by
    obtain ⟨ha,hq⟩ := he _ (List.get_mem L i)
    have hh := hq (Fin.cons (L.get i).side.i u) (by rw [ha]; exact hu.cons _)
    rw [planes_cons] at hh
    exact hh
  refine (Fee.estimate_fan univ p D M hk s.control ho.good hz hE
    (fun i _ => by rw [hs]; positivity) htop).mono (Set.Subset.refl _) ?_ ?_
  · calc
      _ = (↑(L.map Arc.vol).sum:ℝ)/s.scale k := by
        rw [← sum_get,Nat.cast_sum,sum_div]
        refine sum_congr rfl fun i _ => ?_
        rw [hs,scale_step s hk]
        unfold Arc.vol D
        push_cast
        ring
      _ ≤ _ := div_le_div_of_nonneg_right (Nat.cast_le.mpr hd) (s.scale_pos _).le
  · calc
      _ ≤ (↑(L.map (Arc.wgt v.cost)).sum:ℝ)/s.scale k := by
        rw [← sum_get,Nat.cast_sum,sum_div]
        refine sum_le_sum fun i _ => ?_
        rw [hs,scale_step s hk]
        have hD : 0 ≤ D i := div_nonneg (Nat.cast_nonneg _) (s.scale_pos _).le
        refine (mul_le_mul_of_nonneg_left
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left ho.upper hD)) (by positivity)).trans_eq ?_
        unfold Arc.wgt D M
        push_cast
        ring
      _ ≤ _ := div_le_div_of_nonneg_right (Nat.cast_le.mpr hm) (s.scale_pos _).le

end FanData

end WangS7.Poly.Cert
end

end

section

/-! All positive slack values and the exact set of usable tight equations are checked. -/
noncomputable section
namespace WangS7.Poly.Cert
open Finset
open scoped ENNReal

variable {n k : ℕ}

structure Vertex where
  x : List ℕ
  li : List ℕ
  info : Spot
  deriving Inhabited

abbrev Rate := List ℕ → ℕ → Bool

namespace Grid
variable {G : Grid} {F : Fee n} {ht : 0 < G.T} {hc : Controls (G.box n)} {rate : Rate}

def Accurate (G : Grid) (F : Fee n) (rate : Rate) : Prop :=
  ∀ x c, rate x c → F.Good (G.vec n x) ∧ F.cost (G.vec n x) ≤ c

def vertexOK (G : Grid) (n : ℕ) (rate : Rate) (v : Vertex) : Bool :=
  rate v.x v.info.cost &&
  (v.info.tight == mask v.li) &&
  v.li.all (fun i => G.atI n v.x i == 0) &&
  (List.range G.rows.length).all (fun j =>
    decide (G.atI n v.x j ≤ 0) || v.info.sides.any fun t => t.i == j) &&
  v.info.sides.all (fun t => G.atI n v.x t.i == (t.h:ℤ))

theorem vertex_ok (ha : G.Accurate F rate) {v : Vertex} (h : G.vertexOK n rate v) :
    (G.setup F ht hc).Correct v.info := by
  simp only [vertexOK,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hval,hmask⟩,hz⟩,hmem⟩,he⟩ := h
  obtain ⟨hg,hu⟩ := ha _ _ hval
  refine ⟨G.vec n v.x,hg,hu,?_,?_,?_⟩
  · intro j hj
    rw [hmask,mask_hit] at hj
    change (G.plane n j).atPoint _ = 0
    rw [eval,hz _ hj,Int.cast_zero,zero_div]
  · intro a had hp
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp had
    have hm := hmem j hj
    simp only [Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true,beq_iff_eq] at hm
    rcases hm with h|⟨t,h₁,h₂⟩
    · rw [eval] at hp
      exact ((div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h : (G.atI n v.x j:ℝ) ≤ 0)
        (Nat.cast_nonneg G.T)).not_gt hp).elim
    · exact ⟨t,h₁,congrArg _ h₂⟩
  · intro t hmem'
    change (G.plane n t.i).atPoint _ = (t.h:ℝ)/G.T
    rw [eval,he _ hmem',Int.cast_natCast]

theorem atlas (ha : G.Accurate F rate) {V : List Vertex} (h : V.all (G.vertexOK n rate)) :
    ∀ v ∈ V.map Vertex.info, (G.setup F ht hc).Correct v := by
  intro v hv
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
  exact vertex_ok ha (List.all_eq_true.mp h _ hu)

end Grid

end WangS7.Poly.Cert
end

end

section

/-! Verification of a layer, with references to already established smaller faces. -/
noncomputable section
namespace WangS7.Poly.Cert
open Finset
open scoped ENNReal

variable {n k : ℕ}

structure Move where
  tag : Tag
  v : ℕ
  refs : List ℕ

def child (R : List Tag) (a i : ℕ) : Option Tag :=
  match R[i]? with
  | none => none
  | some t =>
    if t.d = 0 then if cover t.key a then some ⟨a,0,0⟩ else none
    else if t.key = a then some t else none

def gather (R : List Tag) (a : ℕ) : List Side → List ℕ → Option (List Arc)
  | [], _ => some []
  | _::_, [] => none
  | p::ps, i::is => do
    let t ← child R (next a p.i) i
    let rest ← gather R a ps is
    return ⟨p,t⟩::rest

def run (V : List Spot) (R : List Tag) (w : Move) : Bool :=
  match V[w.v]? with
  | none => false
  | some o =>
    match gather R w.tag.key o.sides w.refs with
    | none => false
    | some L =>
      (w.tag.d != 0) && cover w.tag.key o.tight &&
        decide ((L.map Arc.vol).sum ≤ w.tag.d) &&
        decide ((L.map (Arc.wgt o.cost)).sum ≤ w.tag.m)

namespace FanData

def Backed (s : FanData n) (k : ℕ) (t : Tag) :=
  if t.d = 0 then s.Conflict t.key else s.Sound k t

variable {s : FanData n} {V : List Spot} {R : List Tag} {t : Tag} {a i : ℕ}

theorem child_ok (hR : ∀ z ∈ R, s.Backed k z) (h : child R a i = some t) :
    t.key = a ∧ s.Sound k t := by
  unfold child at h
  split at h
  · contradiction
  next z hz =>
    have hu := hR z (List.mem_of_getElem? hz)
    unfold Backed at hu
    split at h
    next hd =>
      rw [ite_eq_left hd] at hu
      split at h
      next hc =>
        cases h
        exact ⟨rfl,hu.empty hc k⟩
      · contradiction
    next hd =>
      rw [ite_eq_right hd] at hu
      split at h
      next he =>
        cases h
        exact ⟨he,hu⟩
      · contradiction

theorem gather_ok (hR : ∀ z ∈ R, s.Backed k z) {W : List Side} {I : List ℕ} {L : List Arc}
    (h : gather R a W I = some L) :
    L.map Arc.side = W ∧ ∀ e ∈ L, e.row.key = next a e.side.i ∧ s.Sound k e.row := by
  induction W generalizing I L with
  | nil =>
    rw [gather] at h
    cases h
    simp
  | cons p ps ih =>
    cases I with
    | nil => simp [gather] at h
    | cons i is =>
      rw [gather] at h
      cases ht : child R (next a p.i) i with
      | none => simp [ht] at h
      | some z =>
        cases hg : gather R a ps is with
        | none => simp [ht,hg] at h
        | some zs =>
          simp only [ht,hg,Option.bind_eq_bind,Option.bind_some,Option.pure_def,Option.some.injEq] at h
          subst L
          obtain ⟨he,hz⟩ := ih hg
          refine ⟨by simp [he],?_⟩
          intro e hm
          rcases List.mem_cons.mp hm with rfl|hm
          · exact child_ok hR ht
          · exact hz _ hm

theorem run_ok (hk : k < n) (hV : ∀ z ∈ V, s.Correct z) (hR : ∀ z ∈ R, s.Backed (k+1) z)
    {w : Move} (h : run V R w) : s.Backed k w.tag := by
  unfold run at h
  split at h
  · contradiction
  next v hv =>
    have hq := hV _ (List.mem_of_getElem? hv)
    split at h
    · contradiction
    next L hL =>
      simp only [Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq] at h
      obtain ⟨⟨⟨hd,hc⟩,hb⟩,hm⟩ := h
      obtain ⟨hw,he⟩ := gather_ok hR hL
      rw [Backed,ite_eq_right hd]
      exact fan hk v _ L hq hc hw he hb hm

def Ready (s : FanData n) (k : ℕ) (R : List Tag) := ∀ z ∈ R, s.Backed k z

theorem Ready.step (hk : k < n) (hV : ∀ z ∈ V, s.Correct z) (hR : s.Ready (k+1) R)
    {W : List Move} (h : W.all (run V R)) : s.Ready k (W.map Move.tag) := by
  intro z hz
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hz
  exact run_ok hk hV hR (List.all_eq_true.mp h _ hw)

theorem Ready.add {L : List Tag} (h : s.Ready k L) (h' : s.Ready k R) :
    s.Ready k (L ++ R) := fun z hz => (List.mem_append.mp hz).elim (h z) (h' z)

theorem Ready.block {B : List ℕ} (h : ∀ z ∈ B, s.Conflict z) (hr : s.Ready k R) :
    s.Ready k (B.map (fun z => ⟨z,0,0⟩) ++ R) := by
  refine Ready.add ?_ hr
  intro t ht
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ht
  simpa [Backed] using h z hz

theorem Ready.root {d m : ℕ} (h : s.Ready 0 [⟨0,d,m⟩]) (hd : d ≠ 0) :
    s.F.content {x | ∀ p ∈ s.U, 0 ≤ p.atPoint x} ≤
      ENNReal.ofReal (((m:ℝ)/s.scale 0)/(n.succ.factorial:ℝ)) := by
  have hx : s.Sound 0 ⟨0,d,m⟩ := by simpa [Backed,hd] using h _ (List.mem_singleton_self _)
  exact hx.root rfl

end FanData

end WangS7.Poly.Cert
end

end

section

/-! Clearing the positive denominators in the harmonic and net prices. -/
noncomputable section
namespace WangS7.Poly.Cert
open Finset
open scoped ENNReal

variable {n k : ℕ}

namespace Grid
variable (G : Grid) {Q : ℕ}

def plainCheck (n : ℕ) : Rate := fun x c =>
  every n (fun i => decide (0 < nget x i)) &&
  decide (G.T^n ≤ c*mulN n (nget x))

def netCheck (n Q d e b w : ℕ) : Rate := fun x c =>
  let D := d*G.T-Q*sumN n (nget x)
  let E := e*G.T-Q*sumN n (nget x)
  every n (fun i => decide (0 < nget x i)) &&
    decide (0 < D) && decide (0 < E) &&
    decide (G.T^n * (b*G.T*E+w*Q*G.T^2) ≤ c * mulN n (nget x) * D * E)

theorem coords {x : List ℕ} (ht : 0 < G.T) (hx : every n (fun i => decide (0 < nget x i))) :
    Positive (G.vec n x) ∧ 0 < (mulN n (nget x):ℝ) ∧
    density (G.vec n x) = (G.T:ℝ)^n/mulN n (nget x) := by
  have hp (i : Fin n) : 0 < (nget x i:ℝ) := by
    exact_mod_cast (of_decide_eq_true ((every_iff.mp hx) i) : 0 < nget x i)
  refine ⟨fun i => div_pos (hp i) (by positivity),?_,?_⟩
  · rw [mulN_cast]
    exact prod_pos fun i _ => hp i
  · simp only [density,vec,mulN_cast,prod_div_distrib,prod_const,card_univ,
      Fintype.card_fin,inv_div]

theorem plain_correct (ht : 0 < G.T) : G.Accurate (Fee.plain n) (G.plainCheck n) := by
  intro x c h
  simp only [plainCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨hx,he⟩ := h
  obtain ⟨hp,hh,hd⟩ := G.coords ht hx
  refine ⟨hp,?_⟩
  change density _ ≤ _
  rw [hd,div_le_iff₀ hh]
  exact_mod_cast he

theorem slack {x : List ℕ} {d : ℕ} (ht : 0 < G.T) (hq : 0 < Q)
    (h : 0 < d*G.T-Q*sumN n (nget x)) :
    (∑ i, G.vec n x i) < (d:ℝ)/Q ∧
      (d:ℝ)/Q - ∑ i, G.vec n x i =
      ((d*G.T-Q*sumN n (nget x):ℕ):ℝ)/((Q:ℝ)*G.T) := by
  have he : (d:ℝ)/Q - ∑ i, G.vec n x i =
      ((d*G.T-Q*sumN n (nget x):ℕ):ℝ)/((Q:ℝ)*G.T) := by
    simp only [vec,Nat.cast_sub (by omega : Q*sumN n (nget x) ≤ d*G.T),Nat.cast_mul,
      sumN_cast,← sum_div]
    field_simp
  exact ⟨sub_pos.mp (he.symm ▸ (by positivity : 0 <
    ((d*G.T-Q*sumN n (nget x):ℕ):ℝ)/((Q:ℝ)*G.T))),he⟩

theorem net_correct (ht : 0 < G.T) (hq : 0 < Q) (d e b w : ℕ) :
    G.Accurate (Fee.net n ((d:ℝ)/Q) ((e:ℝ)/Q) ((b:ℝ)/Q) ((w:ℝ)/Q)
      (by positivity) (by positivity)) (G.netCheck n Q d e b w) := by
  intro x c h
  let D := d*G.T-Q*sumN n (nget x)
  let E := e*G.T-Q*sumN n (nget x)
  simp only [netCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hx,hD⟩,hE⟩,hb⟩ := h
  obtain ⟨hp,hh,hd⟩ := G.coords ht hx
  obtain ⟨h₁,hd'⟩ := G.slack ht hq hD
  obtain ⟨h₂,he'⟩ := G.slack ht hq hE
  refine ⟨⟨⟨hp,h₁⟩,⟨hp,h₁,h₂⟩⟩,?_⟩
  simp only [Fee.net,Fee.combine,Fee.first,Fee.second,hd,hd',he']
  have hn : (0:ℝ) < D := by exact_mod_cast hD
  have hm : (0:ℝ) < E := by exact_mod_cast hE
  calc
    _ = (G.T:ℝ)^n * ((b:ℝ)*G.T*E+(w:ℝ)*Q*(G.T:ℝ)^2) /
        ((mulN n (nget x):ℝ)*D*E) := by
      change (b:ℝ)/Q * ((G.T:ℝ)^n/mulN n (nget x) / ((D:ℝ)/(Q*G.T:ℝ))) +
        (w:ℝ)/Q * ((G.T:ℝ)^n/mulN n (nget x) / ((E:ℝ)/(Q*G.T:ℝ)) / ((D:ℝ)/(Q*G.T:ℝ))) = _
      field_simp
    _ ≤ _ := by
      rw [div_le_iff₀ (by positivity)]
      have hh' : (G.T:ℝ)^n * ((b:ℝ)*G.T*E+(w:ℝ)*Q*(G.T:ℝ)^2) ≤
          (c:ℝ)*mulN n (nget x)*D*E := by exact_mod_cast hb
      exact hh'.trans_eq (by ring)

end Grid

end WangS7.Poly.Cert
end

end

section

/-! Exact tests for empty intersections and boundedness by nonnegative combinations. -/
noncomputable section
namespace WangS7.Poly.Cert
open Finset
open scoped ENNReal

variable {n k : ℕ}

namespace Grid
variable {G : Grid} {F : Fee n} {ht : 0 < G.T} {hc : Controls (G.box n)}

def total (G : Grid) (z : List ℤ) (j : ℕ) : ℤ :=
  sumZ G.rows.length fun i => zget z i * G.slope i j
def shift (G : Grid) (z : List ℤ) : ℤ :=
  sumZ G.rows.length fun i => zget z i * (G.row i).b

theorem combo (G : Grid) (z : List ℤ) (x : Vec n) :
    (∑ i : Fin G.rows.length, (zget z i:ℝ) * (G.plane n i).atPoint x) =
      (G.shift z:ℝ)/G.T + ∑ j : Fin n, (G.total z j:ℝ)*x j := by
  simp only [Plane.atPoint,plane,shift,total,sumZ_cast,Int.cast_mul,mul_add,
    sum_add_distrib,← mul_div_assoc,sum_div]
  congr 1
  simp only [mul_sum,sum_mul,mul_assoc]
  rw [sum_comm]

def reject (G : Grid) (n : ℕ) (z : List ℤ) : Bool :=
  decide (G.shift z < 0) && every n (fun j => G.total z j == 0)

def lock (G : Grid) (z : List ℤ) :=
  mask ((List.range G.rows.length).filter fun i => decide (zget z i < 0))

theorem reject_sound {z : List ℤ} (h : G.reject n z) :
    (G.setup F ht hc).Conflict (G.lock z) := by
  simp only [reject,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨hb,ha⟩ := h
  intro x hx hm
  have hz : 0 ≤ ∑ i : Fin G.rows.length, (zget z i:ℝ) * (G.plane n i).atPoint x := by
    refine sum_nonneg fun i _ => ?_
    by_cases hi : zget z i < 0
    · have hh : hit (G.lock z) i := (mask_hit _ _).mpr
        (List.mem_filter.mpr ⟨List.mem_range.mpr i.isLt,decide_eq_true hi⟩)
      have he : (G.plane n i).atPoint x = 0 := hm _ hh
      rw [he,mul_zero]
    exact mul_nonneg (by exact_mod_cast le_of_not_gt hi) (hx _ (G.mem_box i.isLt))
  have he (j : Fin n) : G.total z j = 0 := eq_of_beq (every_iff.mp ha j)
  rw [G.combo] at hz
  simp only [he,Int.cast_zero,zero_mul,sum_const_zero,add_zero] at hz
  exact (div_neg_of_neg_of_pos (by exact_mod_cast hb : (G.shift z:ℝ) < 0)
    (by exact_mod_cast ht : 0 < (G.T:ℝ))).not_ge hz

theorem locks {B : List (List ℤ)} (h : B.all (G.reject n)) :
    ∀ j ∈ B.map G.lock, (G.setup F ht hc).Conflict j := by
  intro j hj
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hj
  exact reject_sound (List.all_eq_true.mp h _ hz)

def polar (G : Grid) (n j : ℕ) (z : List ℤ) : Bool :=
  every G.rows.length (fun i => decide (0 ≤ zget z i)) &&
    every n (fun l => decide (l = j) || (G.total z l == 0))

theorem polar_sound {x y : Vec n} (h : ∀ p ∈ G.box n, p.atPoint x ≤ p.atPoint y)
    (j : Fin n) {z : List ℤ} (hp : G.polar n j z) :
    (G.total z j:ℝ)*x j ≤ (G.total z j:ℝ)*y j := by
  simp only [polar,Bool.and_eq_true] at hp
  have hx : ∀ v : Vec n, (∑ i : Fin n, (G.total z i:ℝ)*v i) = (G.total z j:ℝ)*v j := by
    intro v
    refine sum_eq_single_of_mem j (mem_univ j) ?_
    intro i _ hi
    have hm := every_iff.mp hp.2 i
    have hij : i.val ≠ j.val := fun he => hi (Fin.ext he)
    simp only [hij,decide_false,Bool.false_or,beq_iff_eq] at hm
    rw [hm,Int.cast_zero,zero_mul]
  have hh : (∑ i : Fin G.rows.length, (zget z i:ℝ)*(G.plane n i).atPoint x) ≤
      ∑ i : Fin G.rows.length, (zget z i:ℝ)*(G.plane n i).atPoint y := by
    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h _ (G.mem_box i.isLt)) ?_
    exact_mod_cast (of_decide_eq_true (every_iff.mp hp.1 i) : 0 ≤ zget z i)
  rwa [combo,combo,hx,hx,add_le_add_iff_left] at hh

def controlOK (G : Grid) (n : ℕ) (P : List (List ℤ × List ℤ)) :=
  every n fun j =>
    let (a,b) := P[j]?.getD ([],[])
    G.polar n j a && G.polar n j b && decide (0 < G.total a j) && decide (G.total b j < 0)

theorem controls {P : List (List ℤ × List ℤ)} (htest : G.controlOK n P) :
    Controls (G.box n) := by
  intro x y h
  funext j
  have hh := every_iff.mp htest j
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hh
  obtain ⟨⟨⟨hu,hv⟩,ha⟩,hb⟩ := hh
  symm
  apply le_antisymm (le_of_mul_le_mul_left (G.polar_sound h j hu) (by exact_mod_cast ha))
  by_contra! hn
  exact (not_lt.mpr (G.polar_sound h j hv)) (mul_lt_mul_of_neg_left hn (by exact_mod_cast hb))

end Grid

end WangS7.Poly.Cert
end

end

section

/-! Integer row elimination. The determinant bound is checked using two triangular matrices. -/
noncomputable section
namespace WangS7.Poly.Cert
open Finset
open scoped ENNReal

variable {n k : ℕ}

structure Pivot where
  perm : List ℕ
  elim : List (List ℤ)
  tag : Tag
  point : ℕ

namespace Grid
variable {G : Grid} {F : Fee n} {ht : 0 < G.T} {hc : Controls (G.box n)}

def lower (L : List (List ℤ)) (i j : ℕ) : ℤ :=
  if j ≤ i then zget (L[i]?.getD []) j else 0
def upper (G : Grid) (n : ℕ) (v : Pivot) (i j : ℕ) : ℤ :=
  sumZ n (fun l => lower v.elim i l * G.slope (nget v.perm l) j)
def lhs (v : Pivot) (n : ℕ) := (mulZ n (fun i => lower v.elim i i)).natAbs
def rhs (G : Grid) (n : ℕ) (v : Pivot) := (mulZ n (fun i => G.upper n v i i)).natAbs

def pivotOK (G : Grid) (n : ℕ) (v : Pivot) : Bool :=
  every n (fun i => every i fun j => G.upper n v i j == 0) &&
    decide (0 < lhs v n) && decide (G.T*lhs v n ≤ v.tag.d * G.rhs n v)

theorem pivot_bound {v : Pivot} (h : G.pivotOK n v) :
    (G.T:ℝ) ≤ (v.tag.d:ℝ) *
      |(normals (fun i : Fin n => G.plane n (nget v.perm i))).det| := by
  simp only [pivotOK,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨h,hL⟩,hb⟩ := h
  let A := normals (fun i : Fin n => G.plane n (nget v.perm i))
  let L : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => (lower v.elim i j:ℝ)
  have hlow : L.IsLowerTriangular := by
    intro i j hij
    have hi : i.val < j.val := hij
    simp only [L,Matrix.of_apply,lower,ite_eq_right hi.not_ge,Int.cast_zero]
  have hval (i j : Fin n) : (L*A) i j = (G.upper n v i j:ℝ) := by
    simp only [upper,sumZ_cast,Int.cast_mul,L,A,Matrix.mul_apply,normals,Matrix.of_apply,plane]
  have hup : (L*A).IsUpperTriangular := by
    intro i j hij
    have hz := every_iff.mp (every_iff.mp h i) ⟨j.val,hij⟩
    change (G.upper n v i j == 0) = true at hz
    rw [hval,eq_of_beq hz,Int.cast_zero]
  have he : (G.rhs n v:ℝ) = (lhs v n:ℝ)*|A.det| := by
    have h₁ : (lhs v n:ℝ) = |L.det| := by
      rw [Matrix.det_of_isLowerTriangular L hlow,lhs,← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs,mulZ_cast]
      rfl
    have h₂ : (G.rhs n v:ℝ) = |(L*A).det| := by
      rw [Matrix.det_of_isUpperTriangular hup,rhs,← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs,mulZ_cast]
      simp only [hval]
    rw [h₁,h₂,Matrix.det_mul,abs_mul]
  have hh : (G.T:ℝ)*lhs v n ≤ v.tag.d * (G.rhs n v:ℝ) := by exact_mod_cast hb
  rw [he,← mul_assoc,mul_right_comm] at hh
  exact le_of_mul_le_mul_right hh (by exact_mod_cast hL)

def endOK (G : Grid) (n : ℕ) (V : List Spot) (v : Pivot) : Bool :=
  match V[v.point]? with
  | none => false
  | some o => (v.tag.d != 0) && cover v.tag.key o.tight &&
    every n (fun i => v.tag.key.testBit (nget v.perm i)) &&
    decide (v.tag.d*o.cost ≤ v.tag.m) && G.pivotOK n v

theorem ends {V : List Spot} (hv : ∀ z ∈ V, (G.setup F ht hc).Correct z)
    {P : List Pivot} (h : P.all (G.endOK n V)) :
    (G.setup F ht hc).Ready n (P.map Pivot.tag) := by
  intro t ht'
  obtain ⟨v,hm,rfl⟩ := List.mem_map.mp ht'
  have hl := List.all_eq_true.mp h _ hm
  unfold endOK at hl
  split at hl
  · contradiction
  next o ho =>
    simp only [Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq] at hl
    obtain ⟨⟨⟨⟨hd,hc'⟩,ha⟩,hw⟩,hq⟩ := hl
    rw [FanData.Backed,ite_eq_right hd]
    exact FanData.terminal (hv o (List.mem_of_getElem? ho)) hc'
      (fun i : Fin n => nget v.perm i) (every_iff.mp ha) (pivot_bound hq) hw

end Grid

end WangS7.Poly.Cert
end

end
