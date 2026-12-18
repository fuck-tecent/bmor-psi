import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Push

open Finset
namespace ShoreCount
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

private theorem alternate (L R : X → Y) (g : Y → Y) (hg : Function.Involutive g)
    (ng : ∀ i, g i ≠ i)
    (mass : ∀ w : Y → ℤ, ∑ y, w y = ∑ i, (w (L i) + w (R i)))
    (conn : ∀ c : Y → Bool, (∀ i, c (L i) = c (R i)) → (∀ y, c (g y) = c y) → ∀ u v, c u = c v)
    (x : X) : ∃ l : Y → Bool, (∀ i, l (L i) ≠ l (R i)) ∧ ∀ y, l (g y) ≠ l y := by
  classical
  obtain ⟨l,hl,gl⟩ := encode L R g hg ng mass conn x true (fun _ => true)
  have diff : ∀ a b : Bool, (a ^^ b) = true → a ≠ b := by decide
  have gd (y : Y) : l (g y) ≠ l y := (diff _ _ (gl y)).symm
  refine ⟨l,?_,gd⟩
  intro i
  by_cases hi : i = x
  · subst i
    obtain ⟨S,_,gsum⟩ := transversal g hg ng
    let w := fun y => if l y then (1 : ℤ) else -1
    have zero (v u : Y) (h : l v ≠ l u) : w v + w u = 0 := by
      unfold w
      revert h
      cases l v <;> cases l u <;> decide
    have bal := (mass w).symm.trans (gsum w)
    rw [← add_sum_erase _ _ (mem_univ x),sum_eq_zero (fun i hi => zero _ _ (diff _ _ (hl i (mem_erase.mp hi).1))),
      sum_eq_zero (fun v _ => zero _ _ (gd v).symm)] at bal
    intro h
    unfold w at bal
    rw [h] at bal
    cases h' : l (R x) <;> simp [h'] at bal
  exact diff _ _ (hl i hi)
end ShoreCount
open ShoreCount

set_option maxHeartbeats 1500000 in
theorem Conjectures.PerfectFactorsSixtyFour.CommonShoreSwitchCount : (by
    classical
    exact ∀ (X J : Type) [Fintype X] [Fintype J]
      (p : Equiv.Perm X) (g : J → X × Bool → X × Bool),
      let P := fun v : X × Bool =>
        if v.2 then (p.symm v.1, false) else (p v.1, true)
      let cut := fun (x y : X) (v : X × Bool) =>
        if v = (x, false) then (y, false)
        else if v = (y, false) then (x, false)
        else if v = (p x, true) then (p y, true)
        else if v = (p y, true) then (p x, true)
        else P v
      let inv := fun (f : X × Bool → X × Bool) (j : J) (c : X × Bool → Bool) =>
        (∀ v, c (f v) = c v) ∧ ∀ v, c (g j v) = c v
      let same := fun (j : J) (u v : X × Bool) =>
        ∀ c, inv P j c → c u = c v
      let bad := ∃ (j : J) (u v w : X × Bool),
        ¬ same j u v ∧ ¬ same j u w ∧ ¬ same j v w
      let split := fun j : J => ∃ u v, ¬ same j u v
      let valid := fun l : J → X × Bool → Bool =>
        ∀ j, (split j → ∀ u v, (l j u = l j v ↔ same j u v)) ∧
          (¬ split j → ∀ v, l j (P v) ≠ l j v ∧ l j (g j v) ≠ l j v)
      let hit := fun (l : J → X × Bool → Bool) (x y : X) =>
        ∀ j, (l j (x, false) ≠ l j (y, false) ↔ split j)
      let good := fun x y : X =>
        x ≠ y ∧ ∀ j c, inv (cut x y) j c → ∀ u v, c u = c v
      2 ≤ Fintype.card X →
      (∀ j, Function.Involutive (g j) ∧ ∀ v, g j v ≠ v) →
        (bad → ∀ x y, ¬ good x y) ∧
        (¬ bad →
          (∃ l, valid l) ∧
          ∀ l, valid l →
            (∀ x y, (good x y ↔ x ≠ y ∧ hit l x y)) ∧
            (Finset.univ.filter (fun z : X × X => good z.1 z.2)).card =
              (∑ x : X, (Finset.univ.filter (fun y : X => hit l x y)).card) -
              (if ∀ j, ¬ split j then Fintype.card X else 0))) := by
  classical
  intro X J _ _ p g P cut inv same bad split valid hit good hn hg
  let L := fun i : X => (i,false)
  let R := fun i : X => (p i,true)
  have sides (v : X × Bool) : (∃ i, v = L i) ∨ (∃ i, v = R i) := by
    rcases v with ⟨i,_|_⟩
    · exact .inl ⟨i,rfl⟩
    exact .inr ⟨p.symm i, by simp [R]⟩
  have mass (w : X × Bool → ℤ) : ∑ v, w v = ∑ i, (w (L i) + w (R i)) := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool,L,R,sum_add_distrib]
    rw [add_comm,Equiv.sum_comp p (fun i => w (i,true))]
  have plain (j : J) (c : X × Bool → Bool) :
      inv P j c ↔ (∀ i, c (L i) = c (R i)) ∧ ∀ v, c (g j v) = c v := by
    refine and_congr ?_ Iff.rfl
    constructor
    · exact fun h i => (h (L i)).symm
    intro h v
    rcases sides v with ⟨i,rfl⟩|⟨i,rfl⟩
    · exact (h i).symm
    simpa [P,L,R] using h i
  have switched (j : J) (x y : X) (ne : x ≠ y) (c : X × Bool → Bool) :
      inv (cut x y) j c ↔ c (L x) = c (L y) ∧ c (R x) = c (R y) ∧
        (∀ i, i ≠ x → i ≠ y → c (L i) = c (R i)) ∧ ∀ v, c (g j v) = c v := by
    constructor
    · rintro ⟨h,k⟩
      refine ⟨by simpa [cut,L] using (h (L x)).symm,by simpa [cut,R] using (h (R x)).symm,?_,k⟩
      intro i a b
      simpa [cut,P,L,R,a,b] using (h (L i)).symm
    rintro ⟨a,b,h,k⟩
    refine ⟨?_,k⟩
    intro v
    rcases sides v with ⟨i,rfl⟩|⟨i,rfl⟩
    · by_cases ix : i = x
      · subst i; simpa [cut,L] using a.symm
      by_cases iy : i = y
      · subst i; simpa [cut,L,ne.symm] using a
      simpa [cut,P,L,R,ix,iy] using (h i ix iy).symm
    · by_cases ix : i = x
      · subst i; simpa [cut,R] using b.symm
      by_cases iy : i = y
      · subst i; simpa [cut,R,ne.symm] using b
      simpa [cut,P,L,R,ix,iy] using h i ix iy
  have sym (j : J) {u v} (h : same j u v) : same j v u := fun c hc => (h c hc).symm
  have trans (j : J) {u v w} (h : same j u v) (k : same j v w) : same j u w :=
    fun c hc => (h c hc).trans (k c hc)
  have refl (j : J) (v) : same j v v := fun _ _ => rfl
  have indicator (j : J) (u) : inv P j (fun v => decide (same j u v)) := by
    have step (v w) (h : same j v w) : decide (same j u v) = decide (same j u w) :=
      by simp only [decide_eq_decide]; exact ⟨fun k => trans j k h,fun k => trans j k (sym j h)⟩
    exact ⟨fun v => step _ _ (fun c hc => hc.1 v),fun v => step _ _ (fun c hc => hc.2 v)⟩
  have force (x y) (h : good x y) (j : J) (c) (hc : inv P j c) (e : c (L x) = c (L y)) :
      ∀ u v, c u = c v := by
    obtain ⟨f,k⟩ := (plain _ _).mp hc
    exact h.2 j c ((switched _ _ _ h.1 _).mpr
      ⟨e,(f x).symm.trans (e.trans (f y)),fun i _ _ => f i,k⟩)
  have cover (x y) (h : good x y) (j : J) (u) : same j u (L x) ∨ same j u (L y) := by
    by_contra! hn'
    have hh := force x y h j (fun v => decide (same j u v)) (indicator j u) (by simp [hn'.1,hn'.2]) u (L x)
    simp [refl,hn'.1] at hh
  constructor
  · rintro ⟨j,u,v,w,a,b,d⟩ x y h
    have aux (t r s) (p : same j r t) (q : same j s t) : same j r s := trans j p (sym j q)
    rcases cover x y h j u with hu|hu <;> rcases cover x y h j v with hv|hv <;>
      rcases cover x y h j w with hw|hw <;>
      first | exact a (aux _ _ _ hu hv) | exact b (aux _ _ _ hu hw) | exact d (aux _ _ _ hv hw)
  intro nb
  have conn (j) (ns : ¬ split j) (c : X × Bool → Bool)
      (h : ∀ i, c (L i) = c (R i)) (k : ∀ v, c (g j v) = c v) (u v) : c u = c v := by
    by_contra ne
    exact ns ⟨u,v,fun a => ne (a c ((plain j c).mpr ⟨h,k⟩))⟩
  have existsLabel (j : J) : ∃ l : X × Bool → Bool,
      (split j → ∀ u v, l u = l v ↔ same j u v) ∧
      (¬ split j → ∀ v, l (P v) ≠ l v ∧ l (g j v) ≠ l v) := by
    by_cases sp : split j
    · obtain ⟨a,b,n⟩ := sp
      refine ⟨fun v => decide (same j a v),?_,fun h => (h ⟨a,b,n⟩).elim⟩
      intro _ u v
      simp only [decide_eq_decide]
      constructor
      · intro iff'
        by_cases ha : same j a u
        · exact trans j (sym j ha) (iff'.mp ha)
        exact Classical.byContradiction fun h => nb ⟨j,a,u,v,ha,mt iff'.mpr ha,h⟩
      · exact fun h => ⟨fun e => trans j e h,fun e => trans j e (sym j h)⟩
    obtain ⟨x⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card X by omega)
    obtain ⟨l,lr,lg⟩ := alternate L R (g j) (hg j).1 (hg j).2 mass (conn j sp) x
    refine ⟨l,fun h => (sp h).elim,fun _ v => ⟨?_,lg v⟩⟩
    rcases sides v with ⟨i,rfl⟩|⟨i,rfl⟩
    · exact (lr i).symm
    simpa [P,L,R] using lr i
  choose label labelOk using existsLabel
  refine ⟨⟨label,labelOk⟩,?_⟩
  intro l hl
  have alt (j) (ns : ¬ split j) (i) : l j (L i) ≠ l j (R i) := ((hl j).2 ns (L i)).1.symm
  have crit (x y : X) : good x y ↔ x ≠ y ∧ hit l x y := by
    constructor
    · intro h
      refine ⟨h.1,?_⟩
      intro j
      by_cases sp : split j
      · refine ⟨fun _ => sp,?_⟩
        intro _ e
        have sameXY := ((hl j).1 sp (L x) (L y)).mp e
        obtain ⟨u,v,d⟩ := sp
        exact d (fun c hc => force x y h j c hc (sameXY c hc) u v)
      refine ⟨?_,fun a => (sp a).elim⟩
      intro diff
      exfalso
      obtain ⟨c,hc,k⟩ := encode L R (g j) (hg j).1 (hg j).2 mass (conn j sp) x false
        (fun i => decide (i = y))
      have gc (v) : c (g j v) = c v := by symm; simpa using k v
      have rest (i) (ix : i ≠ x) (iy : i ≠ y) : c (L i) = c (R i) := by simpa [iy] using hc i ix
      have flipY : c (L y) ≠ c (R y) := by
        intro he
        have aux := hc y h.1.symm
        simp [he] at aux
      have law := pairLaw L R (g j) (hg j).1 (hg j).2 mass x y h.1 c gc rest
      have links := law.2 (l j) (alt j sp) (fun v => ((hl j).2 sp v).2) (mt law.1.mp flipY)
      exact flipY (h.2 j c ((switched j x y h.1 c).mpr ⟨links.1.mpr diff,links.2.mpr diff,rest,gc⟩) _ _)
    rintro ⟨ne,h⟩
    refine ⟨ne,?_⟩
    intro j c hc
    obtain ⟨a,b,rest,gc⟩ := (switched j x y ne c).mp hc
    have law := pairLaw L R (g j) (hg j).1 (hg j).2 mass x y ne c gc rest
    have edge : c (L x) = c (R x) := by
      by_contra flip
      by_cases sp : split j
      · have sep : ¬ same j (L x) (L y) := mt ((hl j).1 sp (L x) (L y)).mpr ((h j).mpr sp)
        let d := fun v => decide (same j (L x) v)
        obtain ⟨dp,dg⟩ := (plain j d).mp (indicator j (L x))
        let w := fun v => d v && c v
        have kg (v) : w (g j v) = w v := by simp only [w,dg v,gc v]
        have wr (i) (ix : i ≠ x) (iy : i ≠ y) : w (L i) = w (R i) := by simp only [w,dp i,rest i ix iy]
        have eq := (pairLaw L R (g j) (hg j).1 (hg j).2 mass x y ne w kg wr).1
        have dy : d (L y) = false := by simp [d,sep]
        have dx : d (L x) = true := by simp [d,refl]
        apply flip
        have := eq.mpr (by simp only [w,← dp y,dy,Bool.false_and])
        simpa only [w,← dp x,dx,Bool.true_and] using this
      exact sp ((h j).mp ((law.2 (l j) (alt j sp) (fun v => ((hl j).2 sp v).2) flip).1.mp a))
    have ci : inv P j c := by
      refine (plain j c).mpr ⟨?_,gc⟩
      intro i
      by_cases ix : i = x
      · exact ix.symm ▸ edge
      by_cases iy : i = y
      · exact iy.symm ▸ law.1.mp edge
      exact rest i ix iy
    by_cases sp : split j
    · have diff := (h j).mpr sp
      have all (u) : c u = c (L x) := by
        by_cases hu : l j u = l j (L x)
        · exact ((hl j).1 sp _ _ |>.mp hu) c ci
        have hv : l j u = l j (L y) := by
          have aux : ∀ a b d : Bool, a ≠ b → d ≠ a → d = b := by decide
          exact aux _ _ _ diff hu
        exact (((hl j).1 sp _ _ |>.mp hv) c ci).trans a.symm
      exact fun u v => (all u).trans (all v).symm
    exact conn j sp c ((plain j c).mp ci).1 gc
  refine ⟨crit,?_⟩
  have diag (x : X) : hit l x x ↔ ∀ j, ¬ split j := by simp [hit]
  have each (x y : X) : (if hit l x y then 1 else 0 : ℕ) =
      (if good x y then 1 else 0) + (if y = x then (if ∀ j, ¬ split j then 1 else 0) else 0) := by
    by_cases h : y = x
    · subst y; simp [crit,diag]
    simp [crit,h,Ne.symm h]
  rw [card_filter,Fintype.sum_prod_type]
  have total : (∑ x : X, (univ.filter (fun y => hit l x y)).card) =
      (∑ x : X, ∑ y : X, if good x y then 1 else 0) +
      (if ∀ j, ¬ split j then Fintype.card X else 0) := by
    calc
      _ = ∑ x : X, ∑ y : X, ((if good x y then 1 else 0 : ℕ) +
          (if y = x then (if ∀ j, ¬ split j then 1 else 0) else 0)) := by
        apply sum_congr rfl
        intro x _
        rw [card_filter]
        apply sum_congr rfl
        intro y _
        by_cases hh : hit l x y <;> simpa only [hh,ite_true,ite_false] using each x y
      _ = _ := by
        simp only [sum_add_distrib,sum_ite_eq',mem_univ,if_true,sum_const,card_univ,Nat.nsmul_eq_mul]
        split <;> simp
  rw [total,Nat.add_sub_cancel]
