import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Push

open Finset
namespace TwoSwitchMass
variable {X Y : Type} [Fintype X] [Fintype Y]

private theorem transversal (g : Y → Y) (hg : Function.Involutive g) (ng : ∀ i, g i ≠ i) :
    ∃ S : Finset Y, (∀ y, y ∈ S ∨ g y ∈ S) ∧
      ∀ w : Y → ℤ, ∑ y, w y = ∑ y ∈ S, (w y + w (g y)) := by
  classical
  letI := LinearOrder.lift' (Fintype.equivFin Y) (Fintype.equivFin Y).injective
  let S := univ.filter (fun y => y < g y)
  refine ⟨S,?_,?_⟩
  · intro y
    simp only [S, mem_filter,mem_univ,true_and,hg y]
    exact lt_or_gt_of_ne (ng y).symm
  intro w
  rw [sum_add_distrib,← sum_filter_add_sum_filter_not univ (fun y => y < g y) w]
  congr 1
  symm
  refine sum_bij (fun y _ => g y) ?_ (fun _ _ _ _ h => hg.injective h) ?_ (fun _ _ => rfl)
  · intro y hy
    simp [hg y]
    exact (mem_filter.mp hy).2.le
  · intro y hy
    refine ⟨g y,?_,hg y⟩
    simp [S,hg y]
    exact lt_of_le_of_ne (le_of_not_gt (mem_filter.mp hy).2) (ng y)

private theorem encode (L R : X → Y) (g : Y → Y) (hg : Function.Involutive g)
    (ng : ∀ i, g i ≠ i)
    (mass : ∀ w : Y → ℤ, ∑ y, w y = ∑ i, (w (L i) + w (R i)))
    (conn : ∀ c : Y → Bool, (∀ i, c (L i) = c (R i)) → (∀ y, c (g y) = c y) → ∀ u v, c u = c v)
    (x : X) (b : Bool) (d : X → Bool) :
    ∃ c : Y → Bool, (∀ i, i ≠ x → (c (L i) ^^ c (R i)) = d i) ∧
      ∀ y, (c y ^^ c (g y)) = b := by
  classical
  obtain ⟨S,cover,gsum⟩ := transversal g hg ng
  have a := mass (fun _ => 1)
  have h := gsum (fun _ => 1)
  simp only [sum_const,card_univ] at a h
  simp at a h
  have size : Fintype.card Y = Fintype.card X + S.card := by omega
  let T := univ.erase x
  let E : (Y → Bool) → (↥T → Bool) × (↥S → Bool) × Bool :=
    fun c => (fun i => c (L i) ^^ c (R i),fun y => c y ^^ c (g y), c (L x))
  have bij : Function.Bijective E := by
    apply (Fintype.bijective_iff_injective_and_card E).mpr
    refine ⟨?_,?_⟩
    · intro u v eq
      simp only [E,Prod.mk.injEq] at eq
      let c := fun y => u y ^^ v y
      have step : ∀ a b p q : Bool, (a ^^ b) = (p ^^ q) → (a ^^ p) = (b ^^ q) := by decide
      have hc (i : X) (hi : i ∈ T) : c (L i) = c (R i) := step _ _ _ _ (congrFun eq.1 ⟨i,hi⟩)
      have gc (y : Y) : c (g y) = c y := by
        rcases cover y with hy|hy
        · exact (step _ _ _ _ (congrFun eq.2.1 ⟨y,hy⟩)).symm
        · simpa only [c,hg y] using (step _ _ _ _ (congrFun eq.2.1 ⟨g y,hy⟩))
      have all (i : X) : c (L i) = c (R i) := by
        by_cases hi : i = x
        · subst i
          let w := fun y => ((c y).toNat : ℤ)
          have bal := (mass w).symm.trans (gsum w)
          rw [← sum_erase_add _ _ (mem_univ x)] at bal
          have hT : ∑ i ∈ T, (w (L i) + w (R i)) = (∑ i ∈ T, w (L i)) + ∑ i ∈ T, w (L i) := by
            rw [← sum_add_distrib]
            exact sum_congr rfl fun i hi => by simp only [w,hc i hi]
          have hS : ∑ y ∈ S, (w y + w (g y)) = (∑ y ∈ S, w y) + ∑ y ∈ S, w y := by
            rw [← sum_add_distrib]
            exact sum_congr rfl fun y _ => by simp only [w,gc y]
          rw [hT,hS] at bal
          unfold w at bal
          cases il : c (L x) <;> cases ir : c (R x) <;> simp only [il,ir,Bool.toNat_true,Bool.toNat_false] at bal ⊢ <;> first | rfl | omega
        exact hc i (by simp [T,hi])
      funext y
      have same := conn c all gc y (L x)
      simpa [c,eq.2.2] using same
    · simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe]
      have ht : T.card + 1 = Fintype.card X := by simpa [T] using card_erase_add_one (mem_univ x)
      rw [← Nat.pow_succ,← pow_add]
      congr 1
      omega
  obtain ⟨c,hc⟩ := bij.2 (fun i => d i, fun _ => b,false)
  simp only [E,Prod.mk.injEq] at hc
  refine ⟨c, fun i hi => congrFun hc.1 ⟨i,by simp [T,hi]⟩,?_⟩
  intro y
  rcases cover y with hy|hy
  · exact congrFun hc.2.1 ⟨y,hy⟩
  · simpa only [hg y,Bool.xor_comm] using congrFun hc.2.1 ⟨g y,hy⟩

private theorem twoSites (w : X → ℤ) (x y : X) (hne : x ≠ y)
    (hw : ∀ i, i ≠ x → i ≠ y → w i = 0) : ∑ i, w i = w x + w y := by
  classical
  rw [← add_sum_erase _ _ (mem_univ x),← add_sum_erase _ _ (show y ∈ univ.erase x by simp [hne.symm])]
  rw [sum_eq_zero (fun i hi => hw i (mem_erase.mp (mem_erase.mp hi).2).1 (mem_erase.mp hi).1),add_zero]

private theorem pairLaw (L R : X → Y) (g : Y → Y) (hg : Function.Involutive g)
    (ng : ∀ i, g i ≠ i)
    (mass : ∀ w : Y → ℤ, ∑ y, w y = ∑ i, (w (L i) + w (R i)))
    (x y : X) (hne : x ≠ y) (c : Y → Bool) (gc : ∀ v, c (g v) = c v)
    (hc : ∀ i, i ≠ x → i ≠ y → c (L i) = c (R i)) :
    (c (L x) = c (R x) ↔ c (L y) = c (R y)) ∧
    (∀ l : Y → Bool, (∀ i, l (L i) ≠ l (R i)) → (∀ i, l (g i) ≠ l i) →
      c (L x) ≠ c (R x) → ((c (L x) = c (L y) ↔ l (L x) ≠ l (L y)) ∧
        (c (R x) = c (R y) ↔ l (L x) ≠ l (L y)))) := by
  classical
  obtain ⟨S,_,gsum⟩ := transversal g hg ng
  have h₁ : c (L x) = c (R x) ↔ c (L y) = c (R y) := by
    let w := fun i => ((c i).toNat : ℤ)
    have bal := (mass w).symm.trans (gsum w)
    have aux := twoSites (fun i => w (L i) - w (R i)) x y hne (by
      intro i hi hj
      simp [w,hc i hi hj])
    rw [sum_sub_distrib] at aux
    have dup : ∑ v ∈ S, w (g v) = ∑ v ∈ S, w v := sum_congr rfl fun v _ => by simp [w,gc v]
    rw [sum_add_distrib,sum_add_distrib,dup] at bal
    have ev : ∃ k : ℤ, w (L x) - w (R x) + (w (L y) - w (R y)) = k + k :=
      ⟨(∑ v ∈ S, w v) - ∑ i, w (R i),by omega⟩
    obtain ⟨k,hk⟩ := ev
    unfold w at hk
    revert hk
    generalize c (L x) = a, c (R x) = b, c (L y) = d, c (R y) = e
    cases a <;> cases b <;> cases d <;> cases e <;> simp <;> omega
  refine ⟨h₁,?_⟩
  intro l lr lg hx
  let w := fun i => if c i then (if l i then (1 : ℤ) else -1) else 0
  have zero (i j : Y) (a : c i = c j) (b : l i ≠ l j) : w i + w j = 0 := by
    unfold w
    rw [a]
    revert b
    cases c j <;> cases l i <;> cases l j <;> decide
  have bal := (mass w).symm.trans (gsum w)
  rw [twoSites _ x y hne (fun i hi hj => zero _ _ (hc i hi hj) (lr i)),
    sum_eq_zero (fun v _ => zero _ _ (gc v).symm (lg v).symm)] at bal
  have small : ∀ a b d e p q r s : Bool, a ≠ b → d ≠ e → p ≠ q → r ≠ s →
      ((if a then (if p then (1 : ℤ) else -1) else 0) + (if b then (if q then 1 else -1) else 0)) +
      ((if d then (if r then 1 else -1) else 0) + (if e then (if s then 1 else -1) else 0)) = 0 →
      ((a = d ↔ p ≠ r) ∧ (b = e ↔ p ≠ r)) := by
    intro a b d e p q r s hab hde hpq hrs
    have flip : ∀ i j : Bool, i ≠ j → j = !i := by decide
    rw [flip _ _ hab,flip _ _ hde,flip _ _ hpq,flip _ _ hrs]
    cases a <;> cases d <;> cases p <;> cases r <;> decide
  exact small _ _ _ _ _ _ _ _ hx (mt h₁.mpr hx) (lr x) (lr y) bal


end TwoSwitchMass
open TwoSwitchMass
open Equiv Equiv.Perm
namespace DoubleCut
variable {X : Type} [Fintype X]

private def Fixed (r : Perm X) (d : X → Bool) := ∀ x, d (r x) = d x
private def Tie (t : Option (X × X)) (d : X → Bool) :=
  ∀ x y, t = some (x,y) → d x = d y
private def Orbit (r : Perm X) (x y : X) := ∃ n : ℕ, (r ^ n) x = y

private theorem orb (r : Perm X) (x y : X) : Orbit r x y ↔ r.SameCycle x y := by
  constructor
  · rintro ⟨n,h⟩
    exact ⟨n,by simpa using h⟩
  exact fun h => h.exists_nat_pow_eq

private theorem agrees (r : Perm X) (x y : X) :
    Orbit r x y ↔ ∀ c, Fixed r c → c x = c y := by
  classical
  constructor
  · rintro ⟨n,rfl⟩ c h
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ',mul_apply,h,← ih]
  intro h
  have a := h (fun i => decide (r.SameCycle x i)) (by intro i; simp [sameCycle_apply_right])
  simpa [orb,SameCycle.refl] using a

private theorem negative [DecidableEq X] (r : Perm X) (hn : 4 ≤ Fintype.card X)
    (ev : Even (Fintype.card X)) (all : ∀ x y, Orbit r x y) : sign r = -1 := by
  have moved (x : X) : r x ≠ x := by
    intro h
    obtain ⟨y,hy⟩ := Fintype.exists_ne_of_one_lt_card (by omega) x
    exact hy (((orb _ _ _).mp (all x y)).eq_of_left h).symm
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card X by omega)
  have cyc : r.IsCycle := ⟨x,moved x,fun y _ => (orb _ _ _).mp (all x y)⟩
  have supp : r.support = univ := by ext y; simp [mem_support,moved y]
  rw [cyc.sign,supp,card_univ,ev.neg_one_pow]

private theorem merge [DecidableEq X] (r : Perm X) (x y : X) (d : X → Bool) (hd : Fixed r d)
    (diff : d x ≠ d y) (c : X → Bool) (hc : Fixed (r * swap x y) c) : Fixed r c ∧ c x = c y := by
  have xy : x ≠ y := fun h => diff (congrArg d h)
  have hx : c (r y) = c x := by simpa using hc x
  have hy : c (r x) = c y := by simpa using hc y
  have rest (i) (a : i ≠ x) (b : i ≠ y) : c (r i) = c i := by
    simpa [swap_apply_of_ne_of_ne a b] using hc i
  let w := fun i => if d i = d x then ((c i).toNat : ℤ) else 0
  have bal := TwoSwitchMass.twoSites (fun i => w (r i) - w i) x y xy (by
    intro i a b; simp [w,hd i,rest i a b])
  rw [sum_sub_distrib,Equiv.sum_comp r w,sub_self] at bal
  have eq : c x = c y := by
    simp [w,hd x,hd y,hy,Ne.symm diff] at bal
    cases a : c x <;> cases b : c y <;> simp [a,b] at bal ⊢
  refine ⟨?_,eq⟩
  intro i
  by_cases a : i = x
  · subst i; exact hy.trans eq.symm
  by_cases b : i = y
  · subst i; exact hx.trans eq
  exact rest i a b

private theorem oneEnough [DecidableEq X] (r : Perm X) (hn : 4 ≤ Fintype.card X)
    (ev : Even (Fintype.card X)) (sr : sign r = 1) (a b : Option (X × X))
    (all : ∀ d, Fixed r d → Tie a d → Tie b d → ∀ x y, d x = d y) :
    (∀ d, Fixed r d → Tie a d → ∀ x y, d x = d y) ∨
    (∀ d, Fixed r d → Tie b d → ∀ x y, d x = d y) := by
  classical
  by_contra! h
  obtain ⟨⟨c,hc,ac,i,j,dij⟩,⟨d,hd,bd,k,l,dkl⟩⟩ := h
  have na : ¬ Tie a d := fun z => dkl (all d hd z bd k l)
  have nb : ¬ Tie b c := fun z => dij (all c hc ac z i j)
  unfold Tie at na nb
  push Not at na nb
  obtain ⟨x,y,rfl,hxy⟩ := na
  obtain ⟨u,v,rfl,huv⟩ := nb
  have xy : x ≠ y := fun e => hxy (congrArg d e)
  have uv : u ≠ v := fun e => huv (congrArg c e)
  have cs : Fixed (r * swap x y) c := by
    intro t
    rw [mul_apply,hc]
    have eq := ac x y rfl
    by_cases a : t = x
    · subst t; simpa using eq.symm
    by_cases b : t = y
    · subst t; simpa using eq
    rw [swap_apply_of_ne_of_ne a b]
  have neg := negative (r * swap x y * swap u v) hn ev (by
    intro i j
    apply (agrees _ _ _).mpr
    intro f hf
    obtain ⟨h₁,e₁⟩ := merge _ u v c cs huv f hf
    obtain ⟨h₂,e₂⟩ := merge _ x y d hd hxy f h₁
    apply all _ h₂ _ _ i j
    · intro a b h
      cases h
      exact e₂
    · intro a b h
      cases h
      exact e₁)
  simp [map_mul,sr,sign_swap xy,sign_swap uv] at neg
end DoubleCut
open DoubleCut

set_option maxHeartbeats 1500000 in
theorem Conjectures.PerfectFactorsSixtyFour.TwoShoreSwitches : (by
    classical
    exact ∀ (X : Type) [Fintype X] (p q : Equiv.Perm X)
      (a b : Option (X × X)),
      let full := fun r : Equiv.Perm X => ∀ u v : X, ∃ n : ℕ, (r ^ n) u = v
      let valid := fun t : Option (X × X) => ∀ x y, t = some (x, y) → x ≠ y
      let base := fun (r : Equiv.Perm X) (v : X × Bool) =>
        if v.2 then (r.symm v.1, false) else (r v.1, true)
      let row := fun (r : Equiv.Perm X) (t : Option (X × X)) (v : X × Bool) =>
        match t with
        | none => base r v
        | some (x, y) =>
          if v = (x, false) then (y, false)
          else if v = (y, false) then (x, false)
          else if v = (r x, true) then (r y, true)
          else if v = (r y, true) then (r x, true)
          else base r v
      let same := fun u v : X => ∃ n : ℕ, ((p⁻¹ * q) ^ n) u = v
      let two := ∃ u v, ¬ same u v ∧ ∀ x, same u x ∨ same v x
      let sep := fun t : Option (X × X) => ∃ x y, t = some (x, y) ∧ ¬ same x y
      let uses := fun (t : Option (X × X)) (u : X) =>
        ∃ x y, t = some (x, y) ∧ (u = x ∨ u = y)
      let joined := ∀ c : X × Bool → Bool,
        (∀ v, c (row p a v) = c v) → (∀ v, c (row q b v) = c v) →
          ∀ u v, c u = c v
      4 ≤ Fintype.card X → Even (Fintype.card X) →
      full p → full q → valid a → valid b →
        (joined ↔ two ∧ (sep a ↔ ¬ sep b)) ∧
        (joined →
          (∀ x y, p x = q x → p y = q y → x = y) ∧
          ∀ x, p x = q x → (uses a x ↔ ¬ uses b x))) := by
  classical
  intro X _ p q a b full valid base row same two sep uses joined hn ev hp hq va vb
  let r := p⁻¹ * q
  have sr : sign r = 1 := by
    have sp := negative p hn ev hp
    have sq := negative q hn ev hq
    simp [r,map_mul,sp,sq]
  have notFull : ¬ ∀ x y, same x y := by
    intro h
    have := negative r hn ev h
    simp [sr] at this
  have eqv (x y) : same x y ↔ ∀ c, Fixed r c → c x = c y := agrees r x y
  have isorb (x y) : same x y ↔ r.SameCycle x y := orb r x y
  have ref (x) : same x x := (isorb _ _).mpr (SameCycle.refl _ _)
  have sym {x y} (h : same x y) : same y x := (isorb _ _).mpr ((isorb _ _).mp h).symm
  have tr {x y z} (h : same x y) (k : same y z) : same x z :=
    (isorb _ _).mpr (((isorb _ _).mp h).trans ((isorb _ _).mp k))
  let ind := fun (x i : X) => decide (same x i)
  have indFix (x : X) : Fixed r (ind x) := by
    intro i
    simp only [ind,decide_eq_decide]
    rw [isorb,isorb,sameCycle_apply_right]
  let L := fun i : X => (i,false)
  let R := fun (s : Perm X) (i : X) => (s i,true)
  have sides (s : Perm X) (v : X × Bool) : (∃ i, v = L i) ∨ (∃ i, v = R s i) := by
    rcases v with ⟨i,_|_⟩
    · exact .inl ⟨i,rfl⟩
    exact .inr ⟨s.symm i, by simp [R]⟩
  have mass (s : Perm X) (w : X × Bool → ℤ) : ∑ v, w v = ∑ i, (w (L i) + w (R s i)) := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool,L,R,sum_add_distrib]
    rw [add_comm,Equiv.sum_comp s (fun i => w (i,true))]
  let respects := fun (s : Perm X) (t : Option (X × X)) (c : X × Bool → Bool) =>
    ∀ v, c (row s t v) = c v
  have plain (s : Perm X) (c) : respects s none c ↔ ∀ i, c (L i) = c (R s i) := by
    constructor
    · exact fun h i => (h (L i)).symm
    intro h v
    rcases sides s v with ⟨i,rfl⟩|⟨i,rfl⟩
    · exact (h i).symm
    simpa [row,base,L,R] using h i
  have switched (s : Perm X) (x y : X) (ne : x ≠ y) (c) :
      respects s (some (x,y)) c ↔ c (L x) = c (L y) ∧ c (R s x) = c (R s y) ∧
        (∀ i, i ≠ x → i ≠ y → c (L i) = c (R s i)) := by
    constructor
    · intro h
      refine ⟨by simpa [row,L] using (h (L x)).symm,by simpa [row,R] using (h (R s x)).symm,?_⟩
      intro i a b
      simpa [row,base,L,R,a,b] using (h (L i)).symm
    rintro ⟨a,b,h⟩ v
    rcases sides s v with ⟨i,rfl⟩|⟨i,rfl⟩
    · by_cases ix : i = x
      · subst i; simpa [row,L] using a.symm
      by_cases iy : i = y
      · subst i; simpa [row,L,ne.symm] using a
      simpa [row,base,L,R,ix,iy] using (h i ix iy).symm
    · by_cases ix : i = x
      · subst i; simpa [row,R] using b.symm
      by_cases iy : i = y
      · subst i; simpa [row,R,ne.symm] using b
      simpa [row,base,L,R,ix,iy] using h i ix iy
  have matching (s : Perm X) (t) (vt : valid t) :
      Function.Involutive (row s t) ∧ ∀ v, row s t v ≠ v := by
    suffices aux : ∀ v, row s t (row s t v) = v ∧ row s t v ≠ v from
      ⟨fun v => (aux v).1,fun v => (aux v).2⟩
    intro v
    cases t with
    | none =>
      rcases v with ⟨i,_|_⟩ <;> simp [row,base]
    | some z =>
      obtain ⟨x,y⟩ := z
      have ne := vt x y rfl
      rcases sides s v with ⟨i,rfl⟩|⟨i,rfl⟩ <;>
        by_cases ix : i = x <;> by_cases iy : i = y <;>
        simp [row,base,L,R,ix,iy,ne,Ne.symm ne]
  let liftC := fun (d : X → Bool) (v : X × Bool) => if v.2 then d (p.symm v.1) else d v.1
  have liftOK (d) (hd : Fixed r d) : respects p none (liftC d) ∧ respects q none (liftC d) := by
    constructor
    · exact (plain _ _).mpr (fun i => by simp [L,R,liftC])
    · exact (plain _ _).mpr (fun i => (hd i).symm)
  have extract (c) (cp : respects p none c) (cq : respects q none c) :
      Fixed r (fun i => c (L i)) := by
    intro i
    have h := (plain p _).mp cp (r i)
    have eq : R p (r i) = R q i := by simp [R,r]
    rw [eq] at h
    exact h.trans ((plain q _).mp cq i).symm
  have keep (s : Perm X) (t) (vt : valid t) (c) (hc : respects s none c)
      (tie : Tie t (fun i => c (L i))) : respects s t c := by
    rcases t with _|⟨x,y⟩
    · exact hc
    have k := (plain _ _).mp hc
    exact (switched s x y (vt x y rfl) c).mpr ⟨tie x y rfl,
      (k x).symm.trans ((tie x y rfl).trans (k y)),fun i _ _ => k i⟩
  have need (h : joined) : two ∧ (sep a ∨ sep b) := by
    have both (d) (hd : Fixed r d) (ha : Tie a d) (hb : Tie b d) (x y) : d x = d y := by
      obtain ⟨cp,cq⟩ := liftOK d hd
      exact h (liftC d) (keep p a va _ cp ha) (keep q b vb _ cq hb) (L x) (L y)
    have fromSingle (t) (hh : ∀ d, Fixed r d → Tie t d → ∀ x y, d x = d y) : two ∧ sep t := by
      have sepT : sep t := by
        by_contra ns
        apply notFull
        intro x y
        apply (eqv x y).mpr
        intro d hd
        apply hh d hd _ x y
        intro i j e
        by_contra ne
        exact ns ⟨i,j,e,fun hij => ne ((eqv i j).mp hij d hd)⟩
      refine ⟨?_,sepT⟩
      obtain ⟨x,y,rfl,hxy⟩ := sepT
      refine ⟨x,y,hxy,?_⟩
      intro u
      by_contra! hu
      have ht : Tie (some (x,y)) (ind u) := by
        intro i j e
        cases e
        simp [ind,mt sym hu.1,mt sym hu.2]
      have e := hh _ (indFix u) ht u x
      simp [ind,ref,mt sym hu.1] at e
    rcases oneEnough r hn ev sr a b both with ha|hb
    · exact ⟨(fromSingle a ha).1,.inl (fromSingle a ha).2⟩
    exact ⟨(fromSingle b hb).1,.inr (fromSingle b hb).2⟩
  have classify (ht : two) (x y) (xy : ¬ same x y) :
      (∀ i, same x i ∨ same y i) ∧ (∀ i j, ind x i = ind x j ↔ same i j) := by
    obtain ⟨u,v,uv,cov⟩ := ht
    have cover (i) : same x i ∨ same y i := by
      have z {a b c} (h : same a b) (k : same a c) : same b c := tr (sym h) k
      rcases cov x with hx|hx <;> rcases cov y with hy|hy <;> rcases cov i with hi|hi <;>
        first | exact .inl (z hx hi) | exact .inr (z hy hi) | exact (xy (z hx hy)).elim
    refine ⟨cover,?_⟩
    intro i j
    simp only [ind,decide_eq_decide]
    constructor
    · intro e
      by_cases a : same x i
      · exact tr (sym a) (e.mp a)
      exact tr (sym ((cover i).resolve_left a)) ((cover j).resolve_left (mt e.mpr a))
    · exact fun h => ⟨fun k => tr k h,fun k => tr k (sym h)⟩
  have after (s k : Perm X) (t u : Option (X × X)) (vt : valid t) (vu : valid u)
      (orig : ∀ c, (respects s none c ∧ respects k none c) ↔ (respects p none c ∧ respects q none c))
      (ht : two) (st : sep t) :
      (∀ c, respects s t c → respects k u c → ∀ v w, c v = c w) ↔ ¬ sep u := by
    obtain ⟨x,y,rfl,xy⟩ := st
    have ne := vt x y rfl
    obtain ⟨cover,cls⟩ := classify ht x y xy
    let d := liftC (ind x)
    obtain ⟨ds,dk⟩ := (orig d).mpr (liftOK _ (indFix x))
    have dx : d (L x) = true := by simp [d,L,liftC,ind,ref]
    have dy : d (L y) = false := by simp [d,L,liftC,ind,xy]
    have dr (i) : d (R s i) = d (L i) := ((plain s d).mp ds i).symm
    let G := row s (some (x,y))
    obtain ⟨gs,gn⟩ := matching s (some (x,y)) vt
    have conn (c : X × Bool → Bool) (ck : ∀ i, c (L i) = c (R k i)) (cg : ∀ v, c (G v) = c v) :
        ∀ v w, c v = c w := by
      obtain ⟨a,b,rest⟩ := (switched s x y ne c).mp cg
      let m := fun v => d v && c v
      have gm (v) : m (row k none v) = m v := by simp only [m,dk v,((plain k c).mpr ck) v]
      have mr (i) (ix : i ≠ x) (iy : i ≠ y) : m (L i) = m (R s i) := by
        simp only [m,dr i,rest i ix iy]
      have km := matching k none (by intro i j h; cases h)
      have eq := (pairLaw L (R s) (row k none) km.1 km.2 (mass s) x y ne m gm mr).1
      have cx : c (L x) = c (R s x) := by
        have e := eq.mpr (by simp [m,dr,dy])
        simpa [m,dr,dx] using e
      have cs : respects s none c := by
        apply (plain _ _).mpr
        intro i
        by_cases ix : i = x
        · exact ix.symm ▸ cx
        by_cases iy : i = y
        · subst i; exact a.symm.trans (cx.trans b)
        exact rest i ix iy
      obtain ⟨cp,cq⟩ := (orig c).mp ⟨cs,(plain _ _).mpr ck⟩
      have f := extract c cp cq
      have one (v) : c (L x) = c v := by
        have left (i) : c (L x) = c (L i) := by
          rcases cover i with h|h
          · exact (eqv _ _).mp h _ f
          exact a.trans ((eqv _ _).mp h _ f)
        rcases sides k v with ⟨i,rfl⟩|⟨i,rfl⟩
        · exact left i
        exact (left i).trans (ck i)
      exact fun v w => (one v).symm.trans (one w)
    let l := fun v : X × Bool => d v ^^ v.2
    have lr (i) : l (L i) ≠ l (R k i) := by
      have e := (plain k d).mp dk i
      change (d (L i) ^^ false) ≠ (d (R k i) ^^ true)
      rw [e]
      cases d (R k i) <;> decide
    have lg (v) : l (G v) ≠ l v := by
      have dl (i) : l (L i) = d (L i) := by simp [l,L]
      have rr (i) : l (R s i) = !d (L i) := by
        change (d (R s i) ^^ true) = _
        simp [dr]
      rcases sides s v with ⟨i,rfl⟩|⟨i,rfl⟩
      · by_cases ix : i = x
        · subst i; rw [show G (L x) = L y by simp [G,row,L],dl,dl,dx,dy]; decide
        by_cases iy : i = y
        · subst i; rw [show G (L y) = L x by simp [G,row,L,Ne.symm ne],dl,dl,dx,dy]; decide
        rw [show G (L i) = R s i by simp [G,row,L,R,base,ix,iy],rr,dl]
        simp
      · by_cases ix : i = x
        · subst i; rw [show G (R s x) = R s y by simp [G,row,R],rr,rr,dx,dy]; decide
        by_cases iy : i = y
        · subst i; rw [show G (R s y) = R s x by simp [G,row,R,Ne.symm ne],rr,rr,dx,dy]; decide
        rw [show G (R s i) = L i by simp [G,row,L,R,base,ix,iy],dl,rr]
        simp
    rcases u with _|⟨i,j⟩
    · constructor
      · rintro _ ⟨_,_,e,_⟩
        cases e
      exact fun _ c cg ck => conn c ((plain k c).mp ck) cg
    have ij := vu i j rfl
    have sepI : sep (some (i,j)) ↔ l (L i) ≠ l (L j) := by
      change (∃ a b, some (i,j) = some (a,b) ∧ ¬ same a b) ↔
        (ind x i ^^ false) ≠ (ind x j ^^ false)
      simp [cls]
    rw [sepI]
    constructor
    · intro all diff
      obtain ⟨c,hc,gc⟩ := encode L (R k) G gs gn (mass k) conn i false (fun t => decide (t = j))
      have cc (v) : c (G v) = c v := by symm; simpa using gc v
      have rest (v) (vi : v ≠ i) (vj : v ≠ j) : c (L v) = c (R k v) := by simpa [vj] using hc v vi
      have flip : c (L j) ≠ c (R k j) := by
        intro e
        have h := hc j ij.symm
        simp [e] at h
      have law := pairLaw L (R k) G gs gn (mass k) i j ij c cc rest
      have links := law.2 l lr lg (mt law.1.mp flip)
      exact flip (all c cc ((switched k i j ij c).mpr ⟨links.1.mpr diff,links.2.mpr diff,rest⟩) _ _)
    intro h c cg ck
    obtain ⟨a,b,rest⟩ := (switched k i j ij c).mp ck
    have law := pairLaw L (R k) G gs gn (mass k) i j ij c cg rest
    have edge : c (L i) = c (R k i) := by
      by_contra e
      exact h ((law.2 l lr lg e).1.mp a)
    refine conn c ?_ cg
    intro v
    by_cases vi : v = i
    · exact vi.symm ▸ edge
    by_cases vj : v = j
    · exact vj.symm ▸ law.1.mp edge
    exact rest v vi vj
  have first (ht : two) (ha : sep a) : joined ↔ ¬ sep b :=
    after p q a b va vb (fun _ => Iff.rfl) ht ha
  have second (ht : two) (hb : sep b) : joined ↔ ¬ sep a := by
    have h := after q p b a vb va (fun _ => and_comm) ht hb
    exact ⟨fun hj => h.mp (fun c k s => hj c s k),fun e c s k => h.mpr e c k s⟩
  have main : joined ↔ two ∧ (sep a ↔ ¬ sep b) := by
    constructor
    · intro hj
      obtain ⟨ht,hs⟩ := need hj
      exact ⟨ht,fun ha => (first ht ha).mp hj,fun nb => hs.resolve_right nb⟩
    rintro ⟨ht,e⟩
    by_cases hb : sep b
    · exact (second ht hb).mpr (fun ha => e.mp ha hb)
    exact (first ht (e.mpr hb)).mpr hb
  refine ⟨main,?_⟩
  intro hj
  obtain ⟨ht,hs⟩ := main.mp hj
  have alone (x : X) (hx : p x = q x) (y : X) : same x y ↔ x = y := by
    have fx : r x = x := by simp [r,← hx]
    exact ⟨fun e => ((isorb _ _).mp e).eq_of_left fx, fun e => e ▸ ref x⟩
  have other (x : X) (hx : p x = q x) (i j : X) (hi : i ≠ x) (hj : j ≠ x) : same i j := by
    have e : ¬ same x i := fun h => hi ((alone x hx i).mp h).symm
    exact ((classify ht x i e).1 j).resolve_left (fun h => hj ((alone x hx j).mp h).symm)
  constructor
  · intro x y hx hy
    by_contra ne
    have sub : (univ : Finset X) ⊆ {x,y} := by
      intro i _
      by_cases a : i = x
      · simp [a]
      have yi := (alone y hy i).mp (other x hx y i (Ne.symm ne) a)
      simp [yi]
    have c := card_le_card sub
    rw [card_univ,card_insert_of_notMem (by simp [ne]),card_singleton] at c
    omega
  intro x hx
  have iffUse (t) (vt : valid t) : sep t ↔ uses t x := by
    constructor
    · rintro ⟨i,j,e,ne⟩
      refine ⟨i,j,e,?_⟩
      by_contra! n
      exact ne (other x hx i j n.1.symm n.2.symm)
    rintro ⟨i,j,e,k⟩
    refine ⟨i,j,e,?_⟩
    have n := vt i j e
    rcases k with rfl|rfl
    · exact fun h => n ((alone _ hx _).mp h)
    · exact fun h => n ((alone _ hx _).mp (sym h)).symm
  rw [← iffUse a va,← iffUse b vb]
  exact hs
