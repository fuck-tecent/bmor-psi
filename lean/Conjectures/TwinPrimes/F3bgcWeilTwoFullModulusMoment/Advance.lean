import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.RowSpeed
import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.StackRows

namespace FullMoment.Forms.Stack
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Action Dwork Finset FullMoment.Affine Koszul
open FullMoment.Germ hiding K
open scoped Classical
noncomputable section

variable {I J V : Type} [Fintype J] [AddCommGroup V] [Module K V] {d : I → ℕ}
  {A : Finset J} {e : Order J} {F : J → Module.End K V} {j : J}
  {G : BiPoly} {D : Polynomial K} {c M : ℕ} {π : K}

open Slots
abbrev Label (m : ℕ) := Option (ChainBlock m)

def live (m k : ℕ) : Finset (Label m) :=
  univ.filter (fun u => u.elim True fun p => k ≤ p.1.val ∨ p.2 = 0)

variable {m k n : ℕ}

@[simp] lemma live_none (m k : ℕ) : none ∈ live m k := by simp [live]
@[simp] lemma live_loc (i : Fin m) (j : Fin 6) :
    blockLoc i j ∈ live m k ↔ k ≤ i.val ∨ j = 0 := by simp [live,blockLoc]

lemma live_zero (m : ℕ) : live m 0 = univ := by
  ext x
  cases x <;> simp [live]

lemma live_last (m : ℕ) :
    live m m = insert none (univ.image (fun i : Fin m => blockLoc i 0)) := by
  ext x
  rcases x with _ | ⟨i,l⟩
  · simp
  change blockLoc i l ∈ live m m ↔ _
  rw [live_loc]
  simp [blockLoc,not_le.mpr i.isLt,eq_comm]

def advancing (h : k+n=m) : Label n → Label m :=
  Option.map (fun p => (⟨k+p.1.val,by omega⟩,p.2))

def old (h : k+n=m) (i : Fin k) := blockLoc (show Fin m from ⟨i.val,by omega⟩) 0
lemma nextProof (h : k+(n+1)=m) : (k+1)+n=m := by omega

lemma advancing_zero (h : 0+n=n) : advancing h = id := by
  funext x
  rcases x with _ | ⟨i,l⟩
  · rfl
  simp [advancing]

@[simp] lemma advancing_none (h : k+n=m) : advancing h none = none := rfl

lemma advancing_succ (h : k+(n+1)=m) (u : ChainBlock n) :
    advancing h (fIndex u) = advancing (nextProof h) (some u) := by
  simp [advancing,fIndex,blockLoc,Fin.ext_iff]; omega

lemma old_cast (h : k+(n+1)=m) (i : Fin k) : old (nextProof h) i.castSucc = old h i := rfl

lemma old_last (h : k+(n+1)=m) : old (nextProof h) (Fin.last k) =
    advancing h (blockLoc 0 0) := by
  simp [advancing,old,blockLoc]

lemma advancing_head (h : k+(n+1)=m) (l : Fin 6) :
    advancing h (blockLoc 0 l) = blockLoc ⟨k,by omega⟩ l := rfl

def places (h : k+(n+1)=m) : Positions (live m k) where
  z := advancing h (blockLoc 0 3)
  y := advancing h (blockLoc 0 2)
  v := advancing h (blockLoc 0 5)
  w := advancing h (blockLoc 0 4)
  x := advancing h (blockLoc 0 1)
  hz := by simp [advancing,live,blockLoc]
  hy := by simp [advancing,live,blockLoc]
  hv := by simp [advancing,live,blockLoc]
  hw := by simp [advancing,live,blockLoc]
  hx := by simp [advancing,live,blockLoc]

lemma places_done (h : k+(n+1)=m) : (places h).done = live m (k+1) := by
  ext u
  rcases u with _ | ⟨i,l⟩
  · simp [Positions.done,Positions.middle,places,advancing,blockLoc]
  simp only [Positions.done,Positions.middle,places,advancing_head]
  simp only [blockLoc,mem_erase,
    ne_eq,Option.some.injEq,Prod.mk.injEq,Fin.ext_iff,live,mem_filter,mem_univ,
    true_and,Option.elim_some]
  omega

lemma places_old (h : k+(n+1)=m) (i : Fin k) : old h i ∈ (places h).middle := by
  simp [old,Positions.middle,places,advancing,live,blockLoc]

lemma places_time (h : k+(n+1)=m) :
    advancing h (blockLoc 0 0) ∈ (places h).middle := by
  simp [Positions.middle,places,advancing,live,blockLoc]

lemma places_euler (h : k+(n+1)=m) : none ∈ (places h).middle := by
  simp [Positions.middle,places,advancing,live,blockLoc]

lemma places_fresh (h : k+(n+1)=m) (u : ChainBlock n) :
    advancing h (fIndex u) ∈ (places h).middle := by
  simp only [Positions.middle,places,advancing_head,advancing_succ,mem_erase,ne_eq]
  simp only [advancing,Option.map_some,blockLoc,Option.some.injEq,Prod.mk.injEq,
    Fin.ext_iff,live,mem_filter,mem_univ,true_and,Option.elim_some]
  omega

end
end FullMoment.Forms.Stack

namespace FullMoment.Forms.Stack
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Action Dwork Finset FullMoment.Affine Koszul
open FullMoment.Germ hiding K
open scoped Classical
noncomputable section

variable {I J V : Type} [Fintype J] [AddCommGroup V] [Module K V] {d : I → ℕ}
  {A : Finset J} {e : Order J} {F : J → Module.End K V} {j : J}
  {G : BiPoly} {D : Polynomial K} {c M : ℕ} {π : K}

open Slots Filter

variable {n : ℕ} {P R : Op (Cell I (n+1))} {B C : Op (Body I n)} {L : Op I}

def shiftH (f : Cell I n → K) (z : Cell I n) :=
  if z.2 none = 0 then 0 else f (z.1,z.2 - Action.coord none)

def lead : ∀ n : ℕ, Op (Cell I n)
  | 0 => 0
  | _+1 => fun f z => if z.2 (blockLoc 0 0) = 0 then 0 else f (z.1,z.2 - Action.coord (blockLoc 0 0))

def delay (f : Inputs I) : Inputs I := rowMove some (fun _ => 1) 1 f
def postponed (e : ℕ) (v : XCore (I × ℕ) e D → K) : XCore (I × ℕ) e D → K :=
  xMove e some (fun _ => 1) 1 v

set_option maxHeartbeats 800000 in
lemma Transfer.delay {h : Data c G D} :
    Transfer d h M Stack.delay (postponed G.natDegree) :=
  Transfer.move (h := h) (M := M) some (fun _ => 1) 1 0 (by simp) (by intro i j hij; simp at hij; simp [hij])

def Into (P : Op (Cell I (n+1))) (B : Op (Body I n)) : Prop :=
  ∀ (x : Cell I (n+1) → K) (y : Body I n → K), x ∘ gather I n = incl0 y →
    P x ∘ gather I n = incl0 (B y)

lemma Into.comp (hp : Into P B) (hr : Into R C) : Into (P ∘ R) (B ∘ C) :=
  fun x y h => hp _ _ (hr x y h)

lemma Into.smul (hp : Into P B) (a : K) : Into (a • P) (a • B) := by
  intro x y h
  funext z
  have hh := congrFun (hp x y h) z
  simp only [Function.comp_apply] at hh
  simp only [Function.comp_apply,Pi.smul_apply,hh,incl0]
  split <;> simp

lemma Into.add (hp : Into P B) (hr : Into R C) : Into (P+R) (B+C) := by
  intro x y h
  funext z
  have hh := congrFun (hp x y h) z
  have hg := congrFun (hr x y h) z
  simp only [Function.comp_apply] at hh hg
  simp only [Function.comp_apply,Pi.add_apply,hh,hg,incl0]
  split <;> simp

lemma Into.zero : Into (0 : Op (Cell I (n+1))) 0 := by
  intro x y h; funext z; simp [incl0]

lemma Into.old (hp : BandOp d L) :
    Into (onLeft (Full (n+1)) L) (remoteIn (onLeft (Tail n) L)) := by
  intro x y h
  funext z
  obtain ⟨⟨⟨⟨⟨⟨⟨i,r⟩,k⟩,v⟩,w⟩,b⟩,t,u⟩,l⟩ := z
  let q (j : I) : Body I n := ((((((j,r),k),v),w),b),t,u)
  have hm : (fun j => x (j,(gather I n (q i,l)).2)) =
      (fun j => if l = 0 then y (q j) else 0) := by
    funext j
    exact congrFun h (q j,l)
  change L (fun j => x (j,(gather I n (q i,l)).2)) i =
    if l = 0 then L (fun j => y (q j)) i else 0
  rw [hm]
  by_cases hl : l = 0
  · simp [hl]
  have hz : L 0 = 0 := by simpa using hp.smul 0 (0 : I → K)
  simp only [ite_eq_right hl]
  exact congrFun hz i

def moveH (z : Body I n) : Body I n :=
  (((((z.1.1.1.1.1,z.1.1.1.1.2-1),z.1.1.1.2),z.1.1.2),z.1.2),z.2)
def moveT (z : Body I n) : Body I n :=
  (z.1,z.2.1-1,z.2.2)

set_option maxHeartbeats 600000 in
lemma gather_sub (z : Body I n) (l : ℕ) :
    ((gather I n (z,l)).2 - Action.coord none = (gather I n (moveH z,l)).2) ∧
    ((gather I n (z,l)).2 - Action.coord (blockLoc 0 0) = (gather I n (moveT z,l)).2) := by
  constructor <;> funext j
  all_goals
    rcases j with _ | ⟨j,u⟩
    · simp [Action.coord,blockLoc]; rfl
    cases j using Fin.cases with
    | zero =>
      fin_cases u <;> simp [Action.coord,blockLoc] <;> rfl
    | succ j =>
      simp [Action.coord,blockLoc]; rfl

lemma Into.shiftH : Into (Stack.shiftH (I := I) (n := n+1)) Stack.delay := by
  intro x y h
  funext z
  obtain ⟨z,l⟩ := z
  have hm : (gather I n (z,l)).2 none = z.1.1.1.1.2 := rfl
  have hl : (gather I n (moveH z,l)).1 = (gather I n (z,l)).1 := rfl
  simp only [Function.comp_apply,Stack.shiftH,hm,(gather_sub z l).1,← hl]
  have hu := congrFun h (moveH z,l)
  simp only [Function.comp_apply] at hu
  rw [show ((gather I n (moveH z,l)).1,(gather I n (moveH z,l)).2) =
    gather I n (moveH z,l) from rfl,hu]
  simp only [incl0,Stack.delay,rowMove,Option.elim_some,Nat.lt_one_iff,one_mul]
  split_ifs <;> rfl

lemma Into.lead : Into (Stack.lead (I := I) (n+1)) (baseMul Polynomial.X) := by
  intro x y h
  funext z
  obtain ⟨z,l⟩ := z
  have hm : (gather I n (z,l)).2 (blockLoc 0 0) = z.2.1 := rfl
  have hl : (gather I n (moveT z,l)).1 = (gather I n (z,l)).1 := rfl
  simp only [Function.comp_apply,Stack.lead,hm,(gather_sub z l).2,← hl]
  have hu := congrFun h (moveT z,l)
  simp only [Function.comp_apply] at hu
  rw [show ((gather I n (moveT z,l)).1,(gather I n (moveT z,l)).2) =
    gather I n (moveT z,l) from rfl,hu]
  have hb : baseMul Polynomial.X y = tDelay 1 y := by
    simpa [← Polynomial.C_mul_X_pow_eq_monomial] using baseMul_mono 1 1 y
  simp only [incl0,hb,tDelay,Nat.lt_one_iff]
  split_ifs <;> rfl

end
end FullMoment.Forms.Stack

namespace FullMoment.Forms.Stack
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Action Dwork Finset FullMoment.Affine Koszul
open FullMoment.Germ hiding K
open scoped Classical
noncomputable section

variable {I J V : Type} [Fintype J] [AddCommGroup V] [Module K V] {d : I → ℕ}
  {A : Finset J} {e : Order J} {F : J → Module.End K V} {j : J}
  {G : BiPoly} {D : Polynomial K} {c M : ℕ} {π : K}

open Slots Filter

variable {n : ℕ} {P R : Op (Cell I (n+1))} {B C : Op (Body I n)} {L : Op I}
    {p : Layer V d (n+1)}

lemma rowSum {f : I → ℕ → K} {v : I → K} (h : ∀ i, HasSum (f i) (v i))
    (s : Finset I) (a : I → K) :
    HasSum (fun l => ∑ j ∈ s, a j * f j l) (∑ j ∈ s, a j * v j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    simp only [sum_insert hj]
    exact ((h j).mul_left _).add ih

omit [Fintype J] in
lemma strip_left (hc : 0 < c) (ht : Tendsto d cofinite atTop) (hL : BandOp d L)
    (hp : Into P B)
    (he : ∀ x, onLeft (Full (n+1)) L (p (F j x)).val = P (p x).val)
    (f : Raw (MidWt d n) c) :
    remoteIn (onLeft (Tail n) L) (strip (p.chart hc) F j f).val = B f.val := by
  let q := p.chart hc
  let x := extend q f
  have hh : (p x).val ∘ gather I n = incl0 f.val := extend_apply q f
  have hk := hp _ _ hh
  rw [← he] at hk
  funext z
  obtain ⟨⟨⟨⟨⟨⟨i,r⟩,k⟩,v⟩,w⟩,b⟩,t,u⟩ := z
  let z (i : I) : Body I n := ((((((i,r),k),v),w),b),t,u)
  let y := q (F j x)
  have hb (l : ℕ) : L (fun i => y.val (z i,l)) i =
      if l = 0 then B f.val (z i) else 0 := congrFun hk (z i,l)
  change L (fun i => zProj (-Gamma) y.val (z i)) i = B f.val (z i)
  obtain ⟨s,a,ha⟩ := finite_row ht hL i
  rw [ha]
  have hr := rowSum (f := fun i l => kummerCoeff (-Gamma) l * y.val (z i,l))
    (v := fun i => zProj (-Gamma) y.val (z i)) (fun i => zSum gamma_neg y (z i)) s a
  have hl : HasSum (fun l => if l = 0 then B f.val (z i) else 0) (B f.val (z i)) := by
    exact hasSum_ite_eq 0 _
  refine hr.unique (hl.congr_fun ?_)
  intro l
  have hmul : (∑ j ∈ s, a j * (kummerCoeff (-Gamma) l * y.val (z j,l))) =
      kummerCoeff (-Gamma) l * L (fun i => y.val (z i,l)) i := by
    rw [ha,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [hmul,hb]
  by_cases hl : l = 0 <;> simp [hl,kummerCoeff,expCoeff]

variable {ι U : Type} [Fintype ι] [Fintype U] {b : ι → Poly} {Δ : Poly}
  {a : U → K} {W : U → Full (n+1)} {z : K}

omit [Fintype J] in
lemma slice_add (hc : 0 < c) (he : phaseForm a W = firstPhase b Δ n M z)
    {l : FSlot n} (hl : l ≠ blockLoc 0 3) (hp : Into P B)
    (h : ∀ i x, (column p i (F j x)).val =
      (actLayer (n+1) a W l (column p i x)).val + (fun u => P (p x).val (i,u)))
    (i : I) (f : Raw (MidWt d n) c) :
    unpack i (strip (p.chart hc) F j f).val =
    fView (fRest n a W l (zMap (first n) (column p i (extend (p.chart hc) f)))) +
      unpack i (B f.val) := by
  let q := p.chart hc
  let x := extend q f
  have hh : (p x).val ∘ gather I n = incl0 f.val := extend_apply q f
  have hk := hp _ _ hh
  let z0 := column p i (F j x) - actLayer (n+1) a W l (column p i x)
  have hz : asLine (first n) z0.val =
      incl0 (fun u => unpack i (B f.val) ((fullBase n).symm u)) := by
    funext r
    obtain ⟨u,k⟩ := r
    obtain ⟨u,rfl⟩ := (fullBase n).surjective u
    have hv : z0.val = (fun u => P (p x).val (i,u)) := by
      change (column p i (F j x)).val - (actLayer _ _ _ _ _).val = _
      rw [h,add_sub_cancel_left]
    rw [asLine,hv]
    change P _ _ = if k = 0 then unpack i (B f.val) ((fullBase n).symm ((fullBase n) u)) else 0
    rw [Equiv.symm_apply_apply]
    exact congrFun hk ((takeBody I n).symm (i,u),k)
  have ht : fView (zMap (first n) z0) = unpack i (B f.val) := by
    change (zProj (-Gamma) (asLine (first n) z0.val)) ∘ fullBase n = _
    rw [hz,zProj_incl0]
    funext r
    simp
  have hs := afterZ_step (first n) (headBlock b Δ n M z) he (first_masks n)
  have hv : column p i (F j x) = actLayer (n+1) a W l (column p i x) + z0 := by
    unfold z0; abel
  rw [strip,unpack_z]
  change fView (zMap (first n) (column p i (F j x))) = _
  rw [hv,map_add]
  change fView (zMap (first n) (actLayer (n+1) a W l (column p i x))) +
    fView (zMap (first n) z0) = _
  rw [ht]
  refine congrArg (· + unpack i (B f.val)) (congrArg fView (hs.commute l ?_ _))
  rw [first_loc]
  exact (@Finset.mem_erase _ (fun a b => Classical.propDecidable (a = b)) _ _ _).mpr ⟨hl,mem_univ _⟩

end
end FullMoment.Forms.Stack

namespace FullMoment.Forms.Stack
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Action Dwork Finset FullMoment.Affine Koszul
open FullMoment.Germ hiding K
open scoped Classical
noncomputable section

variable {I J V : Type} [Fintype J] [AddCommGroup V] [Module K V] {d : I → ℕ}
  {A : Finset J} {e : Order J} {F : J → Module.End K V} {j : J}
  {G : BiPoly} {D : Polynomial K} {c M : ℕ} {π : K}

open Slots Filter
open HVar (liftRow)

variable {n : ℕ}
abbrev OutSpace (I : Type) (n : ℕ) (G : BiPoly) (D : Polynomial K) :=
  Outputs (I × Tail n) G D

def exposeRow (n e : ℕ) (D : Polynomial K) (v : XCore ((I × Tail n) × ℕ) e D → K) :
    Cell (XCore I e D) n → K := v ∘ expose I n e D

def Relay (d : I → ℕ) (h : Data c G D) (M : ℕ)
    (P : Op (Cell I (n+1))) (Q : Op (Cell (XCore I G.natDegree D) n)) : Prop :=
  ∃ (L : Op (Body I n)) (R : OutSpace I n G D → OutSpace I n G D),
    Into P L ∧ Transfer (MidWt d n) h M L R ∧
      ∀ v, exposeRow n G.natDegree D (R v) = Q (exposeRow n G.natDegree D v)

variable {h : Data c G D} {P P' : Op (Cell I (n+1))}
    {Q Q' : Op (Cell (XCore I G.natDegree D) n)}

lemma Relay.comp (hp : Relay d h M P Q) (hr : Relay d h M P' Q') :
    Relay d h M (P ∘ P') (Q ∘ Q') := by
  obtain ⟨L,R,hL,hR,he⟩ := hp
  obtain ⟨L',R',hL',hR',he'⟩ := hr
  exact ⟨_,_,hL.comp hL',hR.comp hR',fun v => by rw [Function.comp_apply,he,he'];rfl⟩

lemma Relay.add (hp : Relay d h M P Q) (hr : Relay d h M P' Q') :
    Relay d h M (P+P') (Q+Q') := by
  obtain ⟨L,R,hL,hR,he⟩ := hp
  obtain ⟨L',R',hL',hR',he'⟩ := hr
  refine ⟨_,_,hL.add hL',hR.add hR',fun v => ?_⟩
  rw [Pi.add_apply,Pi.add_apply,← he v,← he' v]; rfl

lemma Relay.smul (hp : Relay d h M P Q) (a : K) :
    Relay d h M (a • P) (a • Q) := by
  obtain ⟨L,R,hL,hR,he⟩ := hp
  refine ⟨_,_,hL.smul a,hR.smul a,fun v => ?_⟩
  rw [Pi.smul_apply,Pi.smul_apply,← he v]; rfl

lemma Relay.zero : Relay (n := n) d h M 0 0 :=
  ⟨0,0,Into.zero,Transfer.zero,fun _ => rfl⟩

lemma mid_tail (n : ℕ) (hd : Tendsto d cofinite atTop) :
    Tendsto (MidWt d n) cofinite atTop :=
  deg_prod hd (total_tendsto (ChainBlock n))

lemma Relay.old (ht : Tendsto d cofinite atTop) {U : Op I} (hb : BandOp d U) :
    Relay d h M (onLeft (Full (n+1)) U)
      (onLeft (Full n) (liftRow G.natDegree D U)) :=
  ⟨_,_,Into.old hb,(Outer.remote (mid_tail n ht) (left_band total hb)).toTransfer,fun _ => rfl⟩

lemma expose_poly (hd : Mono D) (e : ℕ) (P : Polynomial K)
    (v : XCore ((I × Tail n) × ℕ) e D → K) :
    exposeRow n e D (plainPoly hd P v) =
      onLeft (Full n) (plainPoly hd P) (exposeRow n e D v) := by
  funext z
  obtain ⟨⟨⟨⟨i,r⟩,s⟩,k⟩,u⟩ := z
  let w : XCore I e D → K := fun j => exposeRow n e D v (j,u)
  let a := (((i,(residual.symm u).1),(residual.symm u).2),r)
  exact (xPlain_local hd P v w a (i,r) 1
    (fun s k => (one_mul _).symm) s k).trans (one_mul _)

lemma Relay.lead : Relay (n := n) d h M (lead (n+1))
    (onLeft (Full n) (plainPoly h.hd Polynomial.X)) :=
  ⟨_,_,Into.lead,Transfer.poly _,expose_poly _ _ _⟩

lemma residual_minus (u : Full n) :
    residual.symm (u - Action.coord none) = ((residual.symm u).1,(residual.symm u).2-1) := by
  ext <;> simp [residual,lineIndex,Action.coord]

lemma expose_delay (e : ℕ) (D : Polynomial K) (v : XCore ((I × Tail n) × ℕ) e D → K) :
    exposeRow n e D (postponed e v) = shiftH (exposeRow n e D v) := by
  funext z
  obtain ⟨⟨⟨⟨i,r⟩,s⟩,k⟩,u⟩ := z
  have hh : (residual.symm u).2 = u none := rfl
  simp only [shiftH,exposeRow,Function.comp_apply,expose,Equiv.coe_fn_mk,postponed,xMove,
    Option.elim_some,one_mul,Nat.lt_one_iff,residual_minus,hh]

lemma Relay.shiftH : Relay (n := n) d h M shiftH shiftH :=
  ⟨_,_,Into.shiftH,Transfer.delay,expose_delay _ _⟩

variable {p : Layer V d (n+1)} {r : Positions A}
    {E : J → Module.End K (RowTag (MidWt d n) G D)}
    {u : Complement (E r.x) (embedChain (MidWt d n) G.natDegree D)}

abbrev nextLayer (d : I → ℕ) (n : ℕ) (G : BiPoly) (D : Polynomial K) :
    Layer (RowOut (MidWt d n) G D) (xDeg d G.natDegree D) n :=
  exposeChart d n G D

omit [Fintype J] in
lemma Intertwine.crossed (hi : Intertwine h (p.chart h.hc) r F M E)
    (hj : j ∈ r.middle) (hs : Input (p.chart h.hc) r F G D M)
    (ht : Tendsto d cofinite atTop) {U : Op I} (hb : BandOp d U)
    (hr : Relay d h M P Q)
    (he : ∀ x, onLeft (Full (n+1)) U (p (F j x)).val = P (p x).val)
    (v : RowOut (MidWt d n) G D) :
    onLeft (Full n) (liftRow G.natDegree D U)
      (nextLayer d n G D (reducedOp E u j v)).val = Q (nextLayer d n G D v).val := by
  obtain ⟨L,R,hL,hR,heR⟩ := hr
  have ho := Outer.remote (h := h) (M := M) (mid_tail n ht) (left_band total hb)
  have hl := hi.cross (u := u) hj hs ho hR (strip_left h.hc ht hb hL he) v
  exact (congrArg (exposeRow n G.natDegree D) hl).trans (heR _)

end
end FullMoment.Forms.Stack

namespace FullMoment.Forms.Stack
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Action Dwork Finset FullMoment.Affine Koszul
open FullMoment.Germ hiding K
open scoped Classical
noncomputable section

variable {I J V : Type} [Fintype J] [AddCommGroup V] [Module K V] {d : I → ℕ}
  {A : Finset J} {e : Order J} {F : J → Module.End K V} {j : J}
  {G : BiPoly} {D : Polynomial K} {c M : ℕ} {π : K}

open Slots HVar FullMoment.Kummer
variable {m k n : ℕ} {S : Polynomial K} {B : Fin (G.natDegree-1) → BiPoly}
    {h : Data c G D}

abbrev Basis (e : ℕ) (D : Polynomial K) (k n : ℕ) := Cell (Rows e D k) n

def pull (n : ℕ) {e k : ℕ} (U : RowSystem e D k) : Stack.Op (Basis e D k n) :=
  onLeft (Full n) U

def tailDir (hd : Mono D) (e M n : ℕ) (i : Fin k) : Stack.Op (Basis e D k n) :=
  pull n (rowDir hd e M k i) + if i.val+1 = k then lead n else 0

def timeRhs (hd : Mono D) (e M n : ℕ) (S : Polynomial K) (A : Fin (e-1) → BiPoly)
    (i : Fin k) : Stack.Op (Basis e D k n) :=
  pull n (rowA hd e S A k i) +
    pull n (rowS hd e S k i) ∘ (Gamma • (shiftH ∘ tailDir hd e M n i))

abbrev RowRel (h : Data c G D) (M : ℕ)
    (P : Stack.Op (Basis G.natDegree D k (n+1)))
    (Q : Stack.Op (Basis G.natDegree D (k+1) n)) :=
  Relay (rowDegree G.natDegree D k) h M P Q

lemma relay_pull {P : RowSystem G.natDegree D k}
    (hp : BandOp (rowDegree G.natDegree D k) P) :
    RowRel h M (pull (n+1) P) (pull n (rowLift G.natDegree D P)) :=
  Relay.old (row_tail _ _ _) hp

lemma dir_cast (hd : Mono D) (e M : ℕ) (i : Fin k) :
    rowDir hd e M (k+1) i.castSucc = rowLift e D (rowDir hd e M k i) +
      if i.val+1 = k then rowX hd e (k+1) (Fin.last k) else 0 := by
  rw [rowDir,neighbors_cast,rowGrad,rowOn_cast]
  exact (add_assoc (rowLift e D (rowGrad hd e M k i)) (rowLift e D (neighbors hd e k i))
    (if i.val+1=k then rowX hd e (k+1) (Fin.last k) else 0)).symm

lemma relay_tail (i : Fin k) :
    RowRel h M (tailDir h.hd G.natDegree M (n+1) i)
      (tailDir h.hd G.natDegree M n i.castSucc) := by
  have hp : BandOp (rowDegree G.natDegree D k) (rowDir h.hd G.natDegree M k i) :=
    (grad_band h.hd _ _ _ _).plus (neighbors_band h.hd _ _ _)
  have ht : i.castSucc.val + 1 ≠ k+1 := by simp; omega
  rw [tailDir,tailDir,ite_eq_right ht,add_zero,dir_cast]
  by_cases hi : i.val+1=k
  · rw [ite_eq_left hi,ite_eq_left hi]
    change Relay _ _ _ _ (pull _ (rowLift _ _ (rowDir _ _ _ _ _)) +
      pull _ (rowX h.hd G.natDegree (k+1) (Fin.last k)))
    rw [rowX,rowPoly,rowOn_last]
    exact (relay_pull hp).add Relay.lead
  · rw [ite_eq_right hi,ite_eq_right hi,add_zero,add_zero]
    exact relay_pull hp

lemma relay_time (hS : Bound S 1) (hB : ∀ j l, Bound ((B j).coeff l) 1) (i : Fin k) :
    RowRel h M (timeRhs h.hd G.natDegree M (n+1) S B i)
      (timeRhs h.hd G.natDegree M n S B i.castSucc) := by
  unfold timeRhs rowA rowS rowPoly
  rw [rowOn_cast,rowOn_cast]
  exact (relay_pull (a_band h.hd _ hS hB _ i)).add
    ((relay_pull (poly_band h.hd _ hS _ i)).comp
      ((Relay.shiftH.comp (relay_tail i)).smul _))

end
end FullMoment.Forms.Stack

namespace FullMoment.Forms.Stack
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Action Dwork Finset FullMoment.Affine Koszul
open FullMoment.Germ hiding K
open scoped Classical
noncomputable section

variable {I J V : Type} [Fintype J] [AddCommGroup V] [Module K V] {d : I → ℕ}
  {A : Finset J} {e : Order J} {F : J → Module.End K V} {j : J}
  {G : BiPoly} {D : Polynomial K} {c M : ℕ} {π : K}

open Slots HVar FullMoment.Kummer
variable {m k n : ℕ} {S : Polynomial K} {B : Fin (G.natDegree-1) → BiPoly}
    {h : Data c G D} {ι : Type} [Fintype ι] {b : ι → Poly} {Δ : Poly} {z : K}

def phase (b : ι → Poly) (Δ : Poly) (n M : ℕ) (z : K) :=
  fullChainForm n (fullSixForm b Δ) (edgeOver K n M) z

abbrev weigh (P : MvPolynomial (Label n) K) (j : ↥P.support) := P.coeff j.val

lemma canonical (P : MvPolynomial (Label n) K) :
    phaseForm (weigh P) (extraIndices P) = P := by
  have hh : P = ∑ j : ↥P.support, MvPolynomial.monomial j.val (P.coeff j.val) := by
    rw [← Finset.attach_eq_univ, sum_attach (f := fun m => MvPolynomial.monomial m (P.coeff m))]
    exact P.as_sum
  refine Eq.trans ?_ hh.symm
  exact sum_congr rfl fun j _ => by
    rw [show Finsupp.equivFunOnFinite.symm (extraIndices P j) = j.val by ext; rfl]

lemma canonical_first (b : ι → Poly) (Δ : Poly) (n M : ℕ) (z : K) :
    phaseForm (weigh (phase b Δ (n+1) M z)) (extraIndices (phase b Δ (n+1) M z)) =
      firstPhase b Δ n M z := by rw [canonical,firstPhase,one_smul]; rfl

abbrev action (P : MvPolynomial (Label n) K) :=
  actLayer n (weigh P) (extraIndices P)

abbrev RowLayer (V : Type) [AddCommGroup V] [Module K V] (e : ℕ) (D : Polynomial K)
    (k n : ℕ) := Layer V (rowDegree e D k) n

def linked (hd : Mono D) (e M k n : ℕ) : Stack.Op (Basis e D k n) :=
  Gamma • (shiftH ∘
    (pull n (potential hd e M k) + lead n ∘ pull n (leftX hd e k)))

def hooked (hd : Mono D) (e k n : ℕ) : Stack.Op (Basis e D k n) :=
  Gamma • (shiftH ∘ pull n (leftX hd e k))

def beside (hd : Mono D) (e k : ℕ) (j : ChainBlock n) : Stack.Op (Basis e D k n) :=
  if j.1.val = 0 ∧ j.2 = 0 then hooked hd e k n else 0

structure Stage (h : Data c G D) (b : ι → Poly) (Δ : Poly) (M : ℕ) (z : K)
    (S : Polynomial K) (B : Fin (G.natDegree-1) → BiPoly)
    (hm : k+n=m) (p : RowLayer V G.natDegree D k n)
    (F : Label m → Module.End K V) : Prop where
  old : ∀ (i : Fin k) x, pull n (rowS h.hd G.natDegree S k i) (p (F (Stack.old hm i) x)).val =
    timeRhs h.hd G.natDegree M n S B i (p x).val
  fresh : ∀ (l : ChainBlock n) i x, (column p i (F (advancing hm (some l)) x)).val =
    (action (phase b Δ n M z) (some l) (column p i x)).val +
      fun u => beside h.hd G.natDegree k l (p x).val (i,u)
  euler : ∀ i x, (column p i (F none x)).val =
    (action (phase b Δ n M z) none (column p i x)).val +
      fun u => linked h.hd G.natDegree M k n (p x).val (i,u)

variable {hm : k+(n+1)=m} {p : RowLayer V G.natDegree D k (n+1)}
    {F : Label m → Module.End K V}

lemma Stage.aligned (hs : Stage h b Δ M z S B hm p F) :
    Aligned p (places hm) F (weigh (phase b Δ (n+1) M z)) (extraIndices (phase b Δ (n+1) M z)) := by
  have hv (l : Fin 6) (hl : l ≠ 0) (i : Rows G.natDegree D k) (x : V) :
      column p i (F (advancing hm (blockLoc 0 l)) x) =
        action (phase b Δ (n+1) M z) (blockLoc 0 l) (column p i x) := by
    apply Subtype.ext
    funext u
    simpa [beside,hl,blockLoc] using congrFun (hs.fresh (0,l) i x) u
  exact ⟨hv 3 (by decide),hv 2 (by decide),hv 5 (by decide),
    hv 4 (by decide),hv 1 (by decide)⟩

lemma Stage.input (hs : Stage h b Δ M z S B hm p F)
    (hM : 0 < M) (hG : G = fRoots b) (hD : D = liftUni Δ) :
    Input (p.chart h.hc) (places hm) F G D M := by
  subst G D
  exact hs.aligned.input h.hc hM (canonical_first b Δ n M z)

variable {E : Label m → Module.End K (RowTag (MidWt (rowDegree G.natDegree D k) n) G D)}
    {u : Complement (E (places hm).x)
      (embedChain (MidWt (rowDegree G.natDegree D k) n) G.natDegree D)}

lemma Stage.move_old (hs : Stage h b Δ M z S B hm p F)
    (hx : Input (p.chart h.hc) (places hm) F G D M)
    (hi : Intertwine h (p.chart h.hc) (places hm) F M E)
    (hS : Bound S 1) (hB : ∀ j l, Bound ((B j).coeff l) 1)
    (i : Fin k)
    (v : RowOut (MidWt (rowDegree G.natDegree D k) n) G D) :
    pull n (rowS h.hd G.natDegree S (k+1) i.castSucc)
      (exposeChart _ n G D (reducedOp E u (Stack.old (nextProof hm) i.castSucc) v)).val =
    timeRhs h.hd G.natDegree M n S B i.castSucc (exposeChart _ n G D v).val := by
  rw [old_cast,rowS,rowPoly,rowOn_cast]
  exact hi.crossed (places_old hm i) hx (row_tail _ _ _) (poly_band h.hd _ hS _ i)
    (relay_time hS hB i) (hs.old i) v

end
end FullMoment.Forms.Stack

namespace FullMoment.Forms.Stack
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Action Dwork Finset FullMoment.Affine Koszul
open FullMoment.Germ hiding K
open scoped Classical
noncomputable section

variable {I J V : Type} [Fintype J] [AddCommGroup V] [Module K V] {d : I → ℕ}
  {A : Finset J} {e : Order J} {F : J → Module.End K V} {j : J}
  {G : BiPoly} {D : Polynomial K} {c M : ℕ} {π : K}

open Slots MvPolynomial
variable {n : ℕ}

def nextIdx (u : ChainBlock n) : ChainBlock (n+1) := (u.1.succ,u.2)

def advance : Option (ChainBlock n) → Option (ChainBlock (n+1)) := Option.map nextIdx

def frontT : (n : ℕ) → MvPolynomial (ChainBlock n) K
  | 0 => 0
  | _+1 => X (0,0)

def frontLabel (n : ℕ) := rename some (frontT n)

lemma next_inj : Function.Injective (nextIdx (n := n)) := by
  rintro ⟨i,l⟩ ⟨j,t⟩ h
  simpa [nextIdx] using h

lemma frontT_grad (u : ChainBlock n) :
    pderiv u (frontT n) = if u.1.val = 0 ∧ u.2 = 0 then 1 else 0 := by
  cases n with
  | zero => exact Fin.elim0 u.1
  | succ n =>
    obtain ⟨i,l⟩ := u
    by_cases hi : i = 0 ∧ l = 0
    · obtain ⟨rfl,rfl⟩ := hi; simp [frontT]
    rw [frontT,pderiv_X_of_ne (show (0,0) ≠ (i,l) by simpa [eq_comm] using hi)]
    simp [hi]

lemma adjacent_front (n : ℕ) :
    chainAdjacent (fun i : Fin (n+1) => X (i,0) : Fin (n+1) → MvPolynomial (ChainBlock (n+1)) K) =
    rename nextIdx (chainAdjacent (fun i : Fin n => X (i,0))) +
      X (0,0) * rename nextIdx (frontT n) := by
  cases n with
  | zero => simp [chainAdjacent,frontT]
  | succ n =>
    rw [chainAdjacent,Fin.sum_univ_succ,chainAdjacent,frontT]
    simp only [map_sum,map_mul,rename_X,nextIdx]
    exact add_comm _ _

lemma edge_front (n M : ℕ) : edgeOver K (n+1) M =
    X (0,0)^(M+2) + X (0,4)^M + rename nextIdx (edgeOver K n M) +
      X (0,0) * rename nextIdx (frontT n) := by
  rw [edgeOver,edgeOver]
  rw [Fin.sum_univ_succ,adjacent_front]
  simp only [map_add,map_sum,map_pow,rename_X,nextIdx]
  ring

lemma edge_first (n M : ℕ) : pderiv (0,0) (edgeOver K (n+1) M) =
    ((M+2:ℕ) : MvPolynomial (ChainBlock (n+1)) K) * X (0,0)^(M+1) + rename nextIdx (frontT n) := by
  have hn : ∀ j : ChainBlock n, nextIdx j ≠ (0,0) := fun j => by simp [nextIdx]
  rw [edge_front,map_add,map_add,map_add,pderiv_pow,pderiv_X_self,mul_one,
    pderiv_pow,pderiv_X_of_ne (by simp : ((0:Fin (n+1)),(4:Fin 6)) ≠ (0,(0:Fin 6))),mul_zero,
    pderiv_rename_zero _ _ hn,pderiv_mul,pderiv_X_self,pderiv_rename_zero _ _ hn]
  simp

lemma edge_next (u : ChainBlock n) (M : ℕ) :
    pderiv (nextIdx u) (edgeOver K (n+1) M) =
      rename nextIdx (pderiv u (edgeOver K n M)) +
      if u.1.val = 0 ∧ u.2 = 0 then X (0,0) else 0 := by
  have hn (l : Fin 6) : (0,l) ≠ nextIdx u := by simp [nextIdx,Fin.succ_ne_zero,eq_comm]
  rw [edge_front,map_add,map_add,map_add,pderiv_pow,pderiv_X_of_ne (hn 0),mul_zero,
    pderiv_pow,pderiv_X_of_ne (hn 4),mul_zero,pderiv_rename next_inj,pderiv_mul,
    pderiv_X_of_ne (hn 0),pderiv_rename next_inj,frontT_grad]
  split <;> simp

lemma map_tail (P : MvPolynomial (ChainBlock n) K) :
    rename some (rename nextIdx P) = rename advance (rename some P) := by
  rw [rename_rename,rename_rename]
  rfl

lemma time_head (n M : ℕ) :
    timePotential (n := n) 0 M =
      X none * (((M+2:ℕ) : BPoly n) * X (blockLoc 0 0)^(M+1)) +
        X none * rename advance (frontLabel n) := by
  rw [timePotential,edge_first,map_add,map_mul,map_pow,map_natCast,rename_X,
    map_tail,mul_add]
  rfl

def eulerPoly (n M : ℕ) (z : K) : MvPolynomial (Option (ChainBlock n)) K :=
  X none * (C z + rename some (edgeOver K n M))

lemma freeH_head (n M : ℕ) (z : K) : freeH n M z =
    rename advance (eulerPoly n M z) + X none * X (blockLoc 0 0)^(M+2) +
    X none * (X (blockLoc 0 0) * rename advance (frontLabel n)) := by
  apply add_left_cancel (a := X none * X (blockLoc 0 4)^M)
  rw [← hPotential_split,hPotential,edge_front,eulerPoly]
  simp only [map_add,map_mul,map_pow,rename_X,rename_C,map_tail,frontLabel,blockLoc,
    show advance (n := n) none = none from rfl]
  ring

def basicTerm (P : MvPolynomial (Fin 6) K) (u : ChainBlock n) (M : ℕ) :
    MvPolynomial (Option (ChainBlock n)) K :=
  rename (blockLoc u.1) (pderiv u.2 P) +
    X none * rename some (pderiv u (edgeOver K n M))

def mixedTerm (P : MvPolynomial (Fin 6) K) (u : ChainBlock n) (M : ℕ) :=
  if u.2 ∈ sixMask then X (some u) * basicTerm P u M else basicTerm P u M

lemma fBaseP_next (P : MvPolynomial (Fin 6) K) (u : ChainBlock n) (M : ℕ) :
    fBaseP P u M = rename advance (basicTerm P u M) +
      if u.1.val=0 ∧ u.2=0 then X none * X (blockLoc 0 0) else 0 := by
  have hr : rename advance (rename (blockLoc u.1) (pderiv u.2 P)) =
      rename (blockLoc u.1.succ) (pderiv u.2 P) := by rw [rename_rename];rfl
  rw [fBaseP,fEdge,show (u.1.succ,u.2) = nextIdx u from rfl,
    edge_next,map_add,map_tail,basicTerm,map_add,hr,map_mul,rename_X]
  change _ = (_ + X none * _) + _
  split <;> simp [blockLoc,mul_add,add_assoc]

lemma fPotential_next (P : MvPolynomial (Fin 6) K) (u : ChainBlock n) (M : ℕ) :
    fPotential P u M = rename advance (mixedTerm P u M) +
      if u.1.val=0 ∧ u.2=0 then X none * X (blockLoc 0 0) else 0 := by
  rw [fPotential,mixedTerm,fBaseP_next]
  by_cases hl : u.2 ∈ sixMask
  · have ht : ¬(u.1.val=0 ∧ u.2=0) := by
      rintro ⟨_,hl'⟩; simp [hl',sixMask] at hl
    rw [ite_eq_right ht,ite_eq_left hl,ite_eq_left hl,add_zero,add_zero,map_mul,rename_X]
    rfl
  rw [ite_eq_right hl,ite_eq_right hl]

end
end FullMoment.Forms.Stack
