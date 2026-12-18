import Mathlib.Tactic.Push
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Tauto

open Finset
namespace FiveExit

variable {X : Type} [Fintype X] [LinearOrder X]

private def reps (f : X → X) := univ.filter (fun x => x < f x)

private theorem splitSum (f : X → X) (hf : Function.Involutive f) (w : X → ℕ)
    (hw : ∀ x, w (f x) = w x) :
    ∑ x, w x = 2 * (∑ x ∈ reps f, w x) + ∑ x ∈ univ.filter (fun x => f x = x), w x := by
  let nonfix := univ.filter (fun x => ¬ f x = x)
  have h₁ : nonfix.filter (fun x => x < f x) = reps f := by
    ext x
    simp [nonfix, reps]
    exact fun h => h.ne'
  have h₂ : nonfix.filter (fun x => ¬ x < f x) = univ.filter (fun x => f x < x) := by
    ext x
    simp [nonfix]
    exact ⟨fun ⟨h,l⟩ => lt_of_le_of_ne l h, fun h => ⟨h.ne,h.le⟩⟩
  have eq : ∑ x ∈ reps f, w x = ∑ x ∈ univ.filter (fun x => f x < x), w x := by
    refine sum_bij (fun x _ => f x) ?_ (fun _ _ _ _ h => hf.injective h) ?_ (fun x _ => (hw x).symm)
    · intro x hx
      simpa [reps, hf x] using hx
    · intro y hy
      exact ⟨f y,by simpa [reps, hf y] using hy,hf y⟩
  have h := sum_filter_add_sum_filter_not nonfix (fun x => x < f x) w
  rw [h₁,h₂,← eq] at h
  rw [← sum_filter_add_sum_filter_not univ (fun x => f x = x) w, add_comm, Nat.two_mul, h]

private theorem transport (f : X → X) (hf : Function.Involutive f) (c d : X → Bool)
    (h : ∀ x ∈ reps f, (c x ^^ c (f x)) = (d x ^^ d (f x))) :
    ∀ x, (c (f x) ^^ d (f x)) = (c x ^^ d x) := by
  have step : ∀ a b p q : Bool, (a ^^ b) = (p ^^ q) → (b ^^ q) = (a ^^ p) := by decide
  intro x
  rcases lt_trichotomy x (f x) with hx|hx|hx
  · exact step _ _ _ _ (h x (by simp [reps,hx]))
  · rw [← hx]
  · simpa only [hf x] using (step _ _ _ _ (h (f x) (by simp [reps,hf x,hx]))).symm

end FiveExit
open FiveExit

set_option maxHeartbeats 1500000 in
theorem Conjectures.PerfectFactorsSixtyFour.FiveAndOneExitTest : (by
    classical
    exact ∀ (X : Type) [Fintype X] (f g : X → X) (z e : X) (C D : Bool → X),
      let old := fun c : X → Bool =>
        (∀ x : X, c (f x) = c x) ∧ (∀ x : X, c (g x) = c x)
      let same := fun u v : X => ∀ c : X → Bool, old c → c u = c v
      let allSeen : Prop :=
        ∀ c : X → Bool, old c → c e = c z →
          (∀ a : Bool, c (C a) = c z) → (∀ b : Bool, c (D b) = c z) →
          ∀ x y : X, c x = c y
      let works := fun s t : Bool =>
        ∀ c : X → Bool, old c → c e = c (C s) → c z = c (D t) →
          c (C (Bool.not s)) = c (D (Bool.not t)) → ∀ x y : X, c x = c y
      Function.Involutive f → Function.Involutive g →
      Function.Injective C → Function.Injective D →
      (∀ a : Bool, C a ≠ z) → (∀ b : Bool, D b ≠ z) →
      (∀ a b : Bool, C a ≠ D b) →
      (∀ x : X, f x = x ↔ (x = z ∨ x = C false ∨ x = C true ∨
        x = D false ∨ x = D true)) →
      (∀ x : X, g x = x ↔ x = e) →
        ((∃ s t : Bool, works s t) ↔ allSeen) ∧
        (allSeen →
          (∀ s t : Bool, (works s t ↔
            (¬ same e (C s) ∧ ¬ same z (D t) ∧
             ¬ same (C (Bool.not s)) (D (Bool.not t))))) ∧
          ((∃! u : Bool × Bool, works u.1 u.2) ↔
            ((∃ a : Bool, same e (C a)) ∧ (∃ b : Bool, same z (D b)))))) := by
  classical
  intro X inst f g z e C D old same allSeen works hf hg ic id cz dz cd ff gg
  letI := LinearOrder.lift' (Fintype.equivFin X) (Fintype.equivFin X).injective
  have fs : univ.filter (fun x => f x = x) = {z, C false, C true, D false, D true} := by
    ext x
    simp [ff]
  have gs : univ.filter (fun x => g x = x) = {e} := by ext x; simp [gg]
  have calcF (w : X → ℕ) (hw : ∀ x, w (f x) = w x) :
      ∑ x, w x = 2 * (∑ x ∈ reps f, w x) +
       (w z + (w (C false) + (w (C true) + (w (D false) + w (D true))))) := by
    rw [splitSum f hf w hw, fs]
    simp [sum_insert, Ne.symm (cz _), Ne.symm (dz _), ic.eq_iff, id.eq_iff, cd]
  have calcG (w : X → ℕ) (hw : ∀ x, w (g x) = w x) :
      ∑ x, w x = 2 * (∑ x ∈ reps g, w x) + w e := by
    rw [splitSum g hg w hw, gs, sum_singleton]
  have parity (c : X → Bool) (hc : old c) :
      ( (c e).toNat + (c z).toNat + (c (C false)).toNat + (c (C true)).toNat +
        (c (D false)).toNat + (c (D true)).toNat ) % 2 = 0 := by
    have a := calcF (fun x => (c x).toNat) (fun x => congrArg Bool.toNat (hc.1 x))
    have b := calcG (fun x => (c x).toNat) (fun x => congrArg Bool.toNat (hc.2 x))
    omega
  have witness (x y : X) : ∃ c : X → Bool, old c ∧ c x = false ∧ c y = false ∧ ∃ u, c u = true := by
    let enc : (X → Bool) → (↥(reps f) → Bool) × (↥(reps g) → Bool) × Bool × Bool :=
      fun c => (fun i => c i ^^ c (f i), fun i => c i ^^ c (g i), c x, c y)
    obtain ⟨c,d,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt enc (by
      have a := calcF (fun _ => 1) (fun _ => rfl)
      have b := calcG (fun _ => 1) (fun _ => rfl)
      simp only [sum_const,Nat.nsmul_eq_mul,Nat.mul_one,card_univ] at a b
      simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe]
      rw [show 2 * 2 = 2 ^ (2 : ℕ) by decide, ← pow_add, ← pow_add]
      exact Nat.pow_lt_pow_right (by decide) (by omega))
    simp only [enc,Prod.mk.injEq] at he
    refine ⟨fun i => c i ^^ d i, ⟨transport f hf c d (fun i hi => congrFun he.1 ⟨i,hi⟩),
      transport g hg c d (fun i hi => congrFun he.2.1 ⟨i,hi⟩)⟩, by simp [he.2.2.1],
      by simp [he.2.2.2], ?_⟩
    by_contra! h
    apply hne
    funext i
    simpa using h i
  let EvenSix := fun a b p q u v : X => ∀ c : X → Bool, old c →
    ((c a).toNat + (c b).toNat + (c p).toNat + (c q).toNat +
      (c u).toNat + (c v).toNat) % 2 = 0
  have mask (a b p q u v : X) (par : EvenSix a b p q u v) (c : X → Bool) (hc : old c)
      (ab : c a = c b) (ap : c a ≠ c p) (pq : c p = c q) (pu : c p = c u)
      (pv : c p = c v) : same a b := by
    intro d hd
    let w := fun x => if c x = c a then d x else false
    have hw : old w := ⟨fun x => by simp [w,hc.1 x,hd.1 x],fun x => by simp [w,hc.2 x,hd.2 x]⟩
    have h := par w hw
    simp only [w,← ab,← pq,← pu,← pv,if_pos rfl,if_neg (Ne.symm ap),Bool.toNat_false,Nat.add_zero] at h
    cases ha : d a <;> cases hb : d b <;> simp [ha,hb] at h ⊢
  have perm (s t : Bool) : EvenSix e (C s) z (D t) (C (!s)) (D (!t)) := by
    intro c hc
    have h := parity c hc
    cases s <;> cases t <;> simp only [Bool.not_true,Bool.not_false] <;> omega
  have implies (s t : Bool) (hw : works s t) : allSeen := by
    intro c hc he hC hD
    exact hw c hc (he.trans (hC s).symm) (hD t).symm ((hC _).trans (hD _).symm)
  suffices core : allSeen →
      (∀ s t : Bool, works s t ↔ ¬ same e (C s) ∧ ¬ same z (D t) ∧ ¬ same (C (!s)) (D (!t))) ∧
      (∃ s t, works s t) ∧
      ((∃! u : Bool × Bool, works u.1 u.2) ↔ ((∃ a, same e (C a)) ∧ (∃ b, same z (D b)))) from
    ⟨⟨fun ⟨s,t,h⟩ => implies s t h,fun H => (core H).2.1⟩,fun H => ⟨(core H).1,(core H).2.2⟩⟩
  intro H
  have criterion (s t : Bool) :
      works s t ↔ ¬ same e (C s) ∧ ¬ same z (D t) ∧ ¬ same (C (!s)) (D (!t)) := by
    have par := perm s t
    constructor
    · intro hw
      have force (c : X → Bool) (hc : old c) (x : X) (hx : c x = false)
          (hu : ∃ u, c u = true) (a : c e = c (C s)) (b : c z = c (D t))
          (d : c (C (!s)) = c (D (!t))) : False := by
        obtain ⟨u,hu⟩ := hu
        have := hw c hc a b d x u
        simp [hx,hu] at this
      have last (c : X → Bool) (hc : old c) (a : c e = c (C s)) (b : c z = c (D t)) :
          c (C (!s)) = c (D (!t)) := by
        have h := par c hc
        rw [a,b] at h
        cases i : c (C (!s)) <;> cases j : c (D (!t)) <;> simp only [i,j,Bool.toNat_true,Bool.toNat_false] at h ⊢ <;> first | rfl | omega
      refine ⟨?_,?_,?_⟩
      · intro h
        obtain ⟨c,hc,a,b,u⟩ := witness z (D t)
        exact force c hc z a u (h c hc) (a.trans b.symm) (last c hc (h c hc) (a.trans b.symm))
      · intro h
        obtain ⟨c,hc,a,b,u⟩ := witness e (C s)
        exact force c hc e a u (a.trans b.symm) (h c hc) (last c hc (a.trans b.symm) (h c hc))
      · intro h
        obtain ⟨c,hc,a,b,u⟩ := witness e (C s)
        refine force c hc e a u (a.trans b.symm) ?_ (h c hc)
        have k := par c hc
        rw [a,b,h c hc] at k
        cases i : c z <;> cases j : c (D t) <;> simp only [i,j,Bool.toNat_true,Bool.toNat_false] at k ⊢ <;> first | rfl | omega
    · rintro ⟨na,nb,nd⟩ c hc a b d
      have p2 : EvenSix z (D t) e (C s) (C (!s)) (D (!t)) := by
        intro w hw
        have := par w hw
        omega
      have p3 : EvenSix (C (!s)) (D (!t)) e (C s) z (D t) := by
        intro w hw
        have := par w hw
        omega
      have eq : c e = c z ∧ c e = c (C (!s)) := by
        by_cases ez : c e = c z
        · refine ⟨ez,?_⟩
          by_contra h
          exact nd (mask _ _ _ _ _ _ p3 c hc d (Ne.symm h) a ez (ez.trans b))
        by_cases ec : c e = c (C (!s))
        · exact (nb (mask _ _ _ _ _ _ p2 c hc b (Ne.symm ez) a ec (ec.trans d))).elim
        have zc : c z = c (C (!s)) := by
          revert ez ec
          cases c e <;> cases c z <;> cases c (C (!s)) <;> decide
        exact (na (mask _ _ _ _ _ _ par c hc a ez b zc (zc.trans d))).elim
      apply H c hc eq.1
      · intro i
        rcases (show i = s ∨ i = !s by cases s <;> cases i <;> decide) with rfl|rfl
        · exact a.symm.trans eq.1
        · exact eq.2.symm.trans eq.1
      · intro i
        rcases (show i = t ∨ i = !t by cases t <;> cases i <;> decide) with rfl|rfl
        · exact b.symm
        · exact d.symm.trans (eq.2.symm.trans eq.1)
  refine ⟨criterion,?_⟩
  let count := fun (c : X → Bool) => (c e).toNat + (c z).toNat + (c (C false)).toNat +
    (c (C true)).toNat + (c (D false)).toNat + (c (D true)).toNat
  have positive (c : X → Bool) (hc : old c) (hu : ∃ u, c u = true) : 0 < count c ∨ ∀ i, c i = false := by
    by_cases hh : count c = 0
    · right
      simp [count] at hh
      have ez : c e = false := by tauto
      have zz : c z = false := by tauto
      have C0 : c (C false) = false := by tauto
      have C1 : c (C true) = false := by tauto
      have D0 : c (D false) = false := by tauto
      have D1 : c (D true) = false := by tauto
      intro i
      exact (H c hc (ez.trans zz.symm) (by intro a; cases a <;> simp [C0,C1,zz])
        (by intro a; cases a <;> simp [D0,D1,zz]) i z).trans zz
    exact .inl (Nat.pos_of_ne_zero hh)
  have noThree (a b p q u v : X)
      (reorder : ∀ c : X → Bool, count c =
        (c a).toNat + (c b).toNat + (c p).toNat + (c q).toNat + (c u).toNat + (c v).toNat)
      (ab : same a b) (ap : same a p) : False := by
    have par : EvenSix u v a b p q := by
      intro c hc
      have hh : count c % 2 = 0 := parity c hc
      rw [reorder] at hh
      omega
    have lower (c : X → Bool) (hc : old c) (ha : c a = false) (hu : ∃ i, c i = true) :
        2 ≤ (c q).toNat + (c u).toNat + (c v).toNat := by
      have even : count c % 2 = 0 := parity c hc
      rcases positive c hc hu with h|h
      · rw [reorder,← ab c hc,← ap c hc,ha,Bool.toNat_false] at even h
        omega
      obtain ⟨i,hi⟩ := hu
      simp [h i] at hi
    obtain ⟨c,hc,ha,hq,hu⟩ := witness a q
    have l := lower c hc ha hu
    rw [hq,Bool.toNat_false] at l
    have pair : c u = true ∧ c v = true := by
      cases i : c u <;> cases j : c v <;> simp [i,j] at l ⊢
    have uv := mask _ _ _ _ _ _ par c hc (pair.1.trans pair.2.symm) (by simp [pair.1,ha])
      (ab c hc) (ap c hc) (ha.trans hq.symm)
    obtain ⟨d,hd,da,du,dw⟩ := witness a u
    have dl := lower d hd da dw
    rw [← uv d hd,du,Bool.toNat_false] at dl
    have := Bool.toNat_le (d q)
    omega
  have exC (s : Bool) (a : same e (C s)) : ¬ same e (C (!s)) :=
    noThree e (C s) (C (!s)) z (D false) (D true)
      (by intro c; unfold count; cases s <;> simp only [Bool.not_false,Bool.not_true] <;> omega) a
  have exD (t : Bool) (b : same z (D t)) : ¬ same z (D (!t)) :=
    noThree z (D t) (D (!t)) e (C false) (C true)
      (by intro c; unfold count; cases t <;> simp only [Bool.not_false,Bool.not_true] <;> omega) b
  have offC (s t : Bool) (a : same e (C s)) : ¬ same (C s) (D t) :=
    noThree (C s) e (D t) z (C (!s)) (D (!t))
      (by intro c; unfold count; cases s <;> cases t <;> simp only [Bool.not_false,Bool.not_true] <;> omega)
      (fun c hc => (a c hc).symm)
  have offD (s t : Bool) (b : same z (D t)) : ¬ same (C s) (D t) := by
    intro h
    exact noThree (D t) z (C s) e (C (!s)) (D (!t))
      (by intro c; unfold count; cases s <;> cases t <;> simp only [Bool.not_false,Bool.not_true] <;> omega)
      (fun c hc => (b c hc).symm) (fun c hc => (h c hc).symm)
  have row (s : Bool) : ∃ t, ¬ same (C (!s)) (D (!t)) := by
    by_contra! h
    exact noThree (C (!s)) (D true) (D false) e z (C s)
      (by intro c; unfold count; cases s <;> simp only [Bool.not_false,Bool.not_true] <;> omega)
      (h false) (h true)
  have one (s a : Bool) (h : same e (C a)) (w : ¬ same e (C s)) : s = !a := by
    have : s ≠ a := fun e => w (e.symm ▸ h)
    revert this
    cases s <;> cases a <;> decide
  have two (t b : Bool) (h : same z (D b)) (w : ¬ same z (D t)) : t = !b := by
    have : t ≠ b := fun e => w (e.symm ▸ h)
    revert this
    cases t <;> cases b <;> decide
  by_cases A : ∃ a, same e (C a)
  · obtain ⟨a,ha⟩ := A
    have good (t : Bool) (h : ¬ same z (D t)) : works (!a) t :=
      (criterion _ _).mpr ⟨exC a ha,h,by simpa using offC a (!t) ha⟩
    by_cases B : ∃ b, same z (D b)
    · obtain ⟨b,hb⟩ := B
      refine ⟨⟨_,_,good (!b) (exD b hb)⟩,⟨fun _ => ⟨⟨_,ha⟩,⟨_,hb⟩⟩,fun _ =>
        ⟨(!a,!b),good (!b) (exD b hb),?_⟩⟩⟩
      rintro ⟨s,t⟩ hw
      obtain ⟨n,m,_⟩ := (criterion s t).mp hw
      exact Prod.ext (one s a ha n) (two t b hb m)
    push Not at B
    refine ⟨⟨_,_,good false (B false)⟩,⟨?_,fun ⟨_,b,hb⟩ => (B b hb).elim⟩⟩
    rintro ⟨u,_,hu⟩
    have eq := (hu (!a,false) (good false (B false))).trans (hu (!a,true) (good true (B true))).symm
    simp at eq
  push Not at A
  have many (s : Bool) : ∃ t, works s t := by
    by_cases B : ∃ b, same z (D b)
    · obtain ⟨b,hb⟩ := B
      exact ⟨!b,(criterion _ _).mpr ⟨A s,exD b hb,by simpa using offD (!s) b hb⟩⟩
    push Not at B
    obtain ⟨t,ht⟩ := row s
    exact ⟨t,(criterion _ _).mpr ⟨A s,B t,ht⟩⟩
  obtain ⟨t,h⟩ := many false
  obtain ⟨v,k⟩ := many true
  refine ⟨⟨_,_,h⟩,⟨?_,fun ⟨⟨a,ha⟩,_⟩ => (A a ha).elim⟩⟩
  rintro ⟨u,_,hu⟩
  have eq := (hu (false,t) h).trans (hu (true,v) k).symm
  simp at eq
