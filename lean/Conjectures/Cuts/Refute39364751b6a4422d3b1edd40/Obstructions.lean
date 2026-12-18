import Conjectures.Cuts.Refute39364751b6a4422d3b1edd40.Derivations

/- Disjoint joins. A join with at least three sites on the first side is already too unlikely. -/
namespace Veto
open Finset

open Filter
open scoped Classical
noncomputable section

structure Clash (ω : Ω) (g : Link) : Prop where
  joint : Joint (width ω.1) g
  loc : Cone (rounds ω.1) 0 g.t g.v
  large : 3 ≤ g.U.card
  lhs : g.U.card ≤ 4
  rhs : g.V.card ≤ 4
  seeds : Hits ω g.sites

structure Edge (w : ℕ) (S : Seeds) (g : Link) : Prop where
  joint : Joint (width w) g
  loc : Cone (rounds w) 0 g.t g.v
  lhs : g.U.card ≤ 2
  rhs : g.V.card ≤ 2
  sub : g.sites ⊆ S

variable {i j s : ℕ} {g : Ω → Link} {S : Ω → Seeds}

theorem Around.junction (hi : i ≤ 4) (hj : j ≤ 4)
    (hg : ∀ᶠ ω in usual.toFilter, Joint (width ω.1) (g ω))
    (ht : ∀ᶠ ω in usual.toFilter, (g ω).t ≤ rounds ω.1)
    (hp : ∀ᶠ ω in usual.toFilter, (g ω).U.card = i)
    (hq : ∀ᶠ ω in usual.toFilter, (g ω).V.card = j) :
    Around (fun ω => (g ω).sites) (fun ω => (g ω).v) (fun ω => (fee i+fee j)*(g ω).t) := by
  have ha := (Around.root hi (hg.mono fun _ h => h.left) ht hp).shift
    (cheap_step (hg.mono fun _ h => h.low))
  have hb := (Around.root hj (hg.mono fun _ h => h.right) ht hq).shift
    (cheap_step (hg.mono fun _ h => h.high))
  exact (ha.union hb).mono (Eventually.of_forall fun _ => (add_mul ..).symm.le)

theorem Sparse.clash (sp : Sparse) (h : ∀ᶠ ω in usual.toFilter, Clash ω (g ω)) : False := by
  obtain ⟨i,hi,ha⟩ := fixed_nat (h.mono fun _ he => he.lhs)
  obtain ⟨j,hj,hb⟩ := fixed_nat (h.mono fun _ he => he.rhs)
  obtain ⟨_,he,hi',hj'⟩ := (h.and (ha.and hb)).exists
  have h₁ := he.large.trans hi'.le
  have h₂ := he.joint.pos.2.trans hj'.le
  obtain ⟨a,hv,hle⟩ := tariff h₁ hi h₂ hj
  apply sp (i+j) (fun ω => (g ω).sites) (by omega) (by omega)
  · filter_upwards [h,ha,hb] with ω hh he hf
    exact ⟨hh.seeds,by rw [hh.joint.size,he,hf]⟩
  have ht := h.mono fun _ he => he.loc.1
  have hr := Around.junction hi hj (h.mono fun _ he => he.joint) ht ha hb
  apply (Around.place hv hr (h.mono fun _ he => he.loc)).mono
  filter_upwards [ht] with ω hh
  refine le_trans ?_ (Nat.mul_le_mul_right (rounds ω.1) hle)
  rw [width,Nat.mul_sub]
  have hle' := Nat.mul_le_mul_left (fee i+fee j) hh
  rw [add_mul (fee i+fee j) (4*a),mul_assoc 4, mul_left_comm 4]
  omega

theorem Edge.size {w : ℕ} {A : Seeds} {e : Link} (h : Edge w A e) :
    2 ≤ e.sites.card ∧ e.sites.card ≤ 4 := by
  rw [h.joint.size]
  exact ⟨Nat.add_le_add h.joint.pos.1 h.joint.pos.2,Nat.add_le_add h.lhs h.rhs⟩

theorem Around.edge (hg : ∀ᶠ ω in usual.toFilter, Edge ω.1 (S ω) (g ω))
    (hc : ∀ᶠ ω in usual.toFilter, (g ω).sites.card = s) :
    Around (fun ω => (g ω).sites) (fun ω => (g ω).v) (fun ω => 15240*(s-2)*(g ω).t) := by
  obtain ⟨i,hi,ha⟩ := fixed_nat (hg.mono fun _ he => he.lhs)
  obtain ⟨j,hj,hb⟩ := fixed_nat (hg.mono fun _ he => he.rhs)
  obtain ⟨_,he,hi',hj',hs⟩ := (hg.and (ha.and (hb.and hc))).exists
  have h₁ := he.joint.pos.1.trans hi'.le
  have h₂ := he.joint.pos.2.trans hj'.le
  rw [he.joint.size, hi', hj'] at hs
  have eqn : fee i+fee j = 15240*(s-2) := by
    unfold fee
    split_ifs <;> omega
  rw [←eqn]
  exact Around.junction (by omega : i ≤ 4) (by omega : j ≤ 4)
    (hg.mono fun _ he => he.joint) (hg.mono fun _ he => he.loc.1) ha hb

end
end Veto

/- A cut of the set of all sites has a crossing edge. Single pairs can be encoded without any time cost. -/
namespace Veto
open Finset

open Filter
open scoped Classical
noncomputable section

def Linked (w : ℕ) (S : Seeds) : Prop :=
  ∀ A ⊆ S, A.Nonempty → A.card < S.card →
    ∃ g : Link, Edge w S g ∧ g.U ⊆ A ∧ g.V ⊆ S \ A

structure Large (ω : Ω) (S : Seeds) : Prop where
  links : Linked ω.1 S
  seeds : Hits ω S
  lo : 5 ≤ S.card
  hi : S.card ≤ 8

def Ceiling (w : ℕ) (S : Seeds) (t : ℕ) : Prop :=
  ∀ g, Edge w S g → 3 ≤ g.sites.card → g.t ≤ t

variable {S A : Seeds} {T w : ℕ} {z : ℤ} {g : Link}

theorem Tree.linked (ht : Tree (width w) T z S) (hc : Cone (rounds w) 0 T z) :
    Linked w S := by
  intro A ha hn hc'
  have he : (S \ A).Nonempty := sdiff_nonempty.mpr
    (fun h => (not_le.mpr hc') (card_le_card h))
  have h₁ : Tree (width w) T z (A ∪ S \ A) := by rwa [union_sdiff_of_subset ha]
  obtain ⟨g,hg⟩ := h₁.link hn he disjoint_sdiff
  have hu : g.sites ⊆ S := union_subset (hg.sideA.trans ha) (hg.sideB.trans sdiff_subset)
  exact ⟨g,⟨hg.joint disjoint_sdiff,(hc.trans hg.loc).earlier,hg.sizeA,hg.sizeB,hu⟩,
    hg.sideA,hg.sideB⟩

theorem peak (w : ℕ) (S : Seeds) :
    Ceiling w S 0 ∨ ∃ g, Edge w S g ∧ 3 ≤ g.sites.card ∧ Ceiling w S g.t := by
  by_cases h : ∃ g, Edge w S g ∧ 3 ≤ g.sites.card
  · right
    let P := fun t => ∃ g, Edge w S g ∧ 3 ≤ g.sites.card ∧ g.t = t
    obtain ⟨e,he,hh⟩ := h
    have hz : P e.t := ⟨e,he,hh,rfl⟩
    obtain ⟨f,hf,hu,ht⟩ := Nat.findGreatest_spec he.loc.1 hz
    refine ⟨f,hf,hu,?_⟩
    rw [ht]
    intro g hg hc
    exact Nat.le_findGreatest hg.loc.1 (show P g.t from ⟨g,hg,hc,rfl⟩)
  · exact Or.inl (fun g hg hc => False.elim (h ⟨g,hg,hc⟩))

theorem edge_increment (h : Edge w S g) (ha : g.U ⊆ A) (hb : g.V ⊆ S \ A) :
    A.card < (g.sites ∪ A).card ∧ g.sites.card-2 ≤ (g.sites ∪ A).card-A.card := by
  have hd : Disjoint g.V A := (disjoint_sdiff.mono_right hb).symm
  have he : g.sites ∪ A = g.V ∪ A := by
    rw [Link.sites,union_right_comm,union_eq_right.mpr ha,union_comm]
  rw [he,card_union_of_disjoint hd,h.joint.size]
  have hp := h.joint.pos.2
  have hq := h.lhs
  omega

end
end Veto

/- Extend a description one crossing edge at a time. Only newly introduced sites contribute to the increase. -/
namespace Veto
open Finset

open Filter
open scoped Classical
noncomputable section

variable {s i j : ℕ} {A S : Ω → Seeds} {t a : Ω → ℕ} {x : Ω → ℤ} {g : Ω → Link}

theorem Around.increment
    (hh : ∀ᶠ ω in usual.toFilter, Edge ω.1 (S ω) (g ω) ∧ (g ω).U ⊆ A ω ∧
      (g ω).V ⊆ S ω \ A ω)
    (ht : ∀ᶠ ω in usual.toFilter, Ceiling ω.1 (S ω) (t ω))
    (ha : ∀ᶠ ω in usual.toFilter, (A ω).card = i)
    (hb : ∀ᶠ ω in usual.toFilter, ((g ω).sites ∪ A ω).card = j) :
    Around (fun ω => (g ω).sites) (fun ω => (g ω).v) (fun ω => 15240*(j-i)*t ω) := by
  have he := hh.mono fun _ h => h.1
  obtain ⟨r,_,hr⟩ := fixed_nat (he.mono fun _ h => h.size.2)
  apply (Around.edge he hr).mono
  filter_upwards [hh,ht,ha,hb,hr] with ω h h₀ h₁ h₂ h₃
  have hi := (edge_increment h.1 h.2.1 h.2.2).2
  rw [h₁,h₂,h₃] at hi
  by_cases hu : r ≤ 2
  · simp [Nat.sub_eq_zero_of_le hu]
  · exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hi) (h₀ _ h.1 (by omega))

theorem Around.expand (hs : ∀ᶠ ω in usual.toFilter, Large ω (S ω))
    (hn : ∀ᶠ ω in usual.toFilter, (S ω).card = s)
    (ht : ∀ᶠ ω in usual.toFilter, Ceiling ω.1 (S ω) (t ω))
    (k : ℕ) (hk : s ≤ i+k)
    (ha : ∀ᶠ ω in usual.toFilter, A ω ⊆ S ω ∧ (A ω).Nonempty ∧ (A ω).card = i)
    (hc : Around A x a) : Around S x (fun ω => a ω+15240*(s-i)*t ω) := by
  induction k generalizing i A a with
  | zero =>
    apply (hc.congr _).mono (Eventually.of_forall fun _ => Nat.le_add_right ..)
    filter_upwards [hn,ha] with ω he h
    exact eq_of_subset_of_card_le h.1 (by rw [he,h.2.2];omega)
  | succ k ih =>
    by_cases hu : s ≤ i
    · apply (hc.congr _).mono (Eventually.of_forall fun _ => Nat.le_add_right ..)
      filter_upwards [hn,ha] with ω he h
      exact eq_of_subset_of_card_le h.1 (by rw [he,h.2.2];omega)
    have hex : ∀ᶠ ω in usual.toFilter, ∃ g, Edge ω.1 (S ω) g ∧ g.U ⊆ A ω ∧
        g.V ⊆ S ω \ A ω := by
      filter_upwards [hs,hn,ha] with ω h he h'
      exact h.links _ h'.1 h'.2.1 (by rw [he,h'.2.2];omega)
    obtain ⟨g,hg⟩ := pick hex
    let B := fun ω => (g ω).sites ∪ A ω
    have hb : ∀ᶠ ω in usual.toFilter, B ω ⊆ S ω ∧ (B ω).Nonempty := by
      filter_upwards [ha,hg] with ω h h'
      exact ⟨union_subset h'.1.sub h.1,h.2.1.mono subset_union_right⟩
    obtain ⟨j,hle,hj⟩ := fixed_nat (k := s) (n := fun ω => (B ω).card)
      ((hb.and hn).mono fun _ he => (card_le_card he.1.1).trans he.2.le)
    have hij : i < j := by
      obtain ⟨ω,he,h₁,h₂⟩ := (hg.and (ha.and hj)).exists
      exact h₁.2.2 ▸ h₂ ▸ (edge_increment he.1 he.2.1 he.2.2).1
    have hr := Around.increment hg ht (ha.mono fun _ h => h.2.2) hj
    have hm : ∀ᶠ ω in usual.toFilter, (g ω).sites.card ≤ 8 ∧ (A ω).card ≤ 8 ∧
        ∃ d, d ∈ (g ω).sites ∧ d ∈ A ω := by
      filter_upwards [ha,hg,hs] with ω h h' he
      obtain ⟨d,hd⟩ := h'.1.joint.left.nonempty
      exact ⟨h'.1.size.2.trans (by decide),(card_le_card h.1).trans he.hi,d,
        mem_union_left _ hd,h'.2.1 hd⟩
    have hc' := (hr.align hc hm).2
    apply (ih (i := j) (A := B) (by omega)
      ((hb.and hj).mono fun _ he => ⟨he.1.1,he.1.2,he.2⟩) hc').mono
    apply Eventually.of_forall
    intro ω
    rw [show s-i = (j-i)+(s-j) by omega, mul_add, add_mul]
    omega

end
end Veto

/- For a late encounter it suffices to locate the encounter itself. For early encounters we encode the entire connected set. -/
namespace Veto
open Finset

open Filter
open scoped Classical
noncomputable section

theorem late_bound {s t b : ℕ} (hs : 3 ≤ s) (hi : s ≤ 4)
    (ht : t ≤ b) (he : 654*b ≤ 1000*t) :
    15240*(s-2)*t+(1436*(4*b)+41140*(b-t)) ≤ 9997*s*b := by
  rcases (show s = 3 ∨ s = 4 by omega) with rfl|rfl <;> omega

theorem early_bound {s t b : ℕ} (hs : 5 ≤ s) (hi : s ≤ 8)
    (ht : t ≤ b) (he : 1000*t < 654*b) :
    15240*(s-2)*t+(1436*(4*b)+41140*(b-t)) ≤ 9997*s*b := by
  rcases (show s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8 by omega) with rfl|rfl|rfl|rfl <;> omega

variable {S : Ω → Seeds} {g : Ω → Link} {s : ℕ}

theorem Sparse.flat (sp : Sparse)
    (hs : ∀ᶠ ω in usual.toFilter, Large ω (S ω))
    (hn : ∀ᶠ ω in usual.toFilter, (S ω).card = s)
    (ht : ∀ᶠ ω in usual.toFilter, Ceiling ω.1 (S ω) 0) : False := by
  obtain ⟨_,he,he'⟩ := (hs.and hn).exists
  have hl := he.lo.trans he'.le
  have hu := he'.ge.trans he.hi
  obtain ⟨v,hv⟩ := pick (hs.mono fun _ h => card_pos.mp (lt_of_lt_of_le (by decide) h.lo))
  have ha : ∀ᶠ ω in usual.toFilter, ({v ω}:Seeds) ⊆ S ω ∧
      ({v ω}:Seeds).Nonempty ∧ ({v ω}:Seeds).card = 1 :=
    hv.mono fun _ h => ⟨singleton_subset_iff.mpr h,singleton_nonempty _,card_singleton _⟩
  apply sp s S (by omega) hu ((hs.and hn).mono fun _ h => ⟨h.1.seeds,h.2⟩)
  apply (Around.expand hs hn (t := fun _ => 0) ht 8 (by omega) ha (Around.anyPoint v)).mono
  apply Eventually.of_forall
  intro ω
  simp only [mul_zero,add_zero]
  exact Nat.mul_le_mul_right _ (by omega)

theorem Sparse.peak (sp : Sparse)
    (hs : ∀ᶠ ω in usual.toFilter, Large ω (S ω))
    (hn : ∀ᶠ ω in usual.toFilter, (S ω).card = s)
    (hg : ∀ᶠ ω in usual.toFilter, Edge ω.1 (S ω) (g ω) ∧
      3 ≤ (g ω).sites.card ∧ Ceiling ω.1 (S ω) (g ω).t) : False := by
  have he := hg.mono fun _ h => h.1
  obtain ⟨i,hi,hc⟩ := fixed_nat (he.mono fun _ h => h.size.2)
  obtain ⟨_,hh,h₁,h₂,h₃⟩ := (hg.and (hc.and (hs.and hn))).exists
  have hlo := hh.2.1.trans h₁.le
  have hsl := h₂.lo.trans h₃.le
  have hsu := h₃.ge.trans h₂.hi
  have hloc := he.mono fun _ h => h.loc
  have hp := Around.edge he hc
  rcases dichotomy (fun ω => 654*rounds ω.1 ≤ 1000*(g ω).t) with h|h
  · apply sp i (fun ω => (g ω).sites) (by omega) (by omega)
    · filter_upwards [hs,he,hc] with ω h₁ h₂ h₃
      exact ⟨h₁.seeds.sub h₂.sub,h₃⟩
    apply (Around.place rate41140 hp hloc).mono
    filter_upwards [hloc,h] with ω h₁ h₂
    exact late_bound hlo hi h₁.1 h₂
  · have ha : ∀ᶠ ω in usual.toFilter, (g ω).sites ⊆ S ω ∧
        (g ω).sites.Nonempty ∧ (g ω).sites.card = i := by
      filter_upwards [he,hc] with ω h₁ h₂
      exact ⟨h₁.sub,card_pos.mp (by omega),h₂⟩
    have hex := Around.expand hs hn (hg.mono fun _ h => h.2.2) 8 (by omega) ha hp
    have hb : Around S (fun ω => (g ω).v) (fun ω => 15240*(s-2)*(g ω).t) := by
      apply hex.mono
      apply Eventually.of_forall
      intro ω
      rw [←add_mul,←mul_add,show i-2+(s-i) = s-2 by omega]
    apply sp s S (by omega) hsu ((hs.and hn).mono fun _ h => ⟨h.1.seeds,h.2⟩)
    apply (Around.place rate41140 hb hloc).mono
    filter_upwards [hloc,h] with ω h₁ h₂
    exact early_bound hsl hsu h₁.1 (by omega)

theorem Sparse.large (sp : Sparse) (hs : ∀ᶠ ω in usual.toFilter, Large ω (S ω)) : False := by
  obtain ⟨s,_,hn⟩ := fixed_nat (hs.mono fun _ h => h.hi)
  rcases Ultrafilter.eventually_or.mp
    (Eventually.of_forall fun ω : Ω => Veto.peak ω.1 (S ω)) with h|h
  · exact sp.flat hs hn h
  · obtain ⟨g,hg⟩ := pick h
    exact sp.peak hs hn hg

theorem Sparse.root (sp : Sparse)
    (hs : ∀ᶠ ω in usual.toFilter, Tree (width ω.1) (rounds ω.1) 0 (S ω) ∧
      Hits ω (S ω) ∧ (S ω).card ≤ 4) : False := by
  obtain ⟨s,h4,hn⟩ := fixed_nat (hs.mono fun _ h => h.2.2)
  obtain ⟨_,hh,he⟩ := (hs.and hn).exists
  have h1 : 1 ≤ s := (card_pos.mpr hh.1.nonempty).trans_le he.le
  apply sp s S h1 (by omega) ((hs.and hn).mono fun _ h => ⟨h.1.2.1,h.2⟩)
  apply (Around.root h4 (hs.mono fun _ h => h.1) (Eventually.of_forall fun _ => le_rfl) hn).mono
  apply Eventually.of_forall
  intro ω
  apply Nat.mul_le_mul_right
  unfold fee
  split_ifs <;> omega

end
end Veto

/- Stop at the first oversized support or disjoint join while extracting a derivation. -/
namespace Veto
open Finset

open Filter
open scoped Classical
noncomputable section

inductive Won (ω : Ω) : ℕ → ℤ → Prop
  | leaf {x} : Hits ω {residue (width ω.1) x} → Won ω 0 x
  | stay {t x} : Won ω t x → Won ω (t+1) x
  | branch {t x} (p q : Step) : p.1 ≠ q.1 → p.1 < width ω.1 → q.1 < width ω.1 →
      Won ω t (x+jump p) → Won ω t (x+jump q) → Won ω (t+1) x

def Derived (ω : Ω) (t : ℕ) (x : ℤ) :=
  ∃ S, Tree (width ω.1) t x S ∧ Hits ω S ∧ S.card ≤ 4

def Obstruction (ω : Ω) := (∃ S, Large ω S) ∨ (∃ g, Clash ω g)

variable {ω : Ω} {t : ℕ} {x : ℤ} {g : Link}

theorem Obstruction.of_joint (hc : Cone (rounds ω.1) 0 g.t g.v)
    (hj : Joint (width ω.1) g) (ha : g.U.card ≤ 4) (hb : g.V.card ≤ 4)
    (hu : Hits ω g.U) (hv : Hits ω g.V)
    (h : ¬ (g.U.card ≤ 2 ∧ g.V.card ≤ 2)) : Obstruction ω := by
  right
  by_cases hh : 3 ≤ g.U.card
  · exact ⟨g,hj,hc,hh,ha,hb,hu.union hv⟩
  · have he : 3 ≤ g.V.card := by omega
    exact ⟨g.flip,hj.flip,hc,he,hb,ha,hv.union hu⟩

theorem Won.extract (h : Won ω t x) (hc : Cone (rounds ω.1) 0 t x) :
    Derived ω t x ∨ Obstruction ω := by
  induction h with
  | leaf h => exact Or.inl ⟨_,Tree.leaf _,h,by simp⟩
  | stay _ ih =>
    rcases ih hc.earlier with ⟨S,hs,he,hh⟩|hh
    · exact Or.inl ⟨S,hs.stay,he,hh⟩
    · exact Or.inr hh
  | @branch t x p q hn hp hq _ _ ih jh =>
    rcases ih (hc.child p) with ⟨A,ha,hu,h₁⟩|hh
    · rcases jh (hc.child q) with ⟨B,hb,hv,h₂⟩|hh
      · by_cases hd : Disjoint A B → A.card ≤ 2 ∧ B.card ≤ 2
        · have ht := Tree.branch p q hn hp hq ha hb hd
          by_cases hl : (A ∪ B).card ≤ 4
          · exact Or.inl ⟨_,ht,hu.union hv,hl⟩
          · exact Or.inr (Or.inl ⟨_,ht.linked hc,hu.union hv,by omega,
              (card_union_le ..).trans (Nat.add_le_add h₁ h₂)⟩)
        · push Not at hd
          have hd' : Disjoint A B := hd.1
          exact Or.inr (Obstruction.of_joint (g := ⟨t,x,p,q,A,B⟩) hc.earlier
            ⟨hp,hq,ha,hb,hd'⟩ h₁ h₂ hu hv (by change ¬ (A.card ≤ 2 ∧ B.card ≤ 2);omega))
      · exact Or.inr hh
    · exact Or.inr hh

theorem Sparse.failure (sp : Sparse)
    (h : ∀ᶠ ω in usual.toFilter, Won ω (rounds ω.1) 0) : False := by
  rcases Ultrafilter.eventually_or.mp (h.mono fun _ he => he.extract (Cone.self ..)) with hd|ho
  · unfold Derived at hd
    obtain ⟨S,hs⟩ := pick hd
    exact sp.root hs
  · unfold Obstruction at ho
    rcases Ultrafilter.eventually_or.mp ho with hs|hg
    · obtain ⟨S,hs⟩ := pick hs
      exact sp.large hs
    · obtain ⟨g,hg⟩ := pick hg
      exact sp.clash hg

end
end Veto

/- The two moves in the question, including reduction before natural subtraction. Exponents beyond the width only give loops. -/
namespace Veto
open Finset

open Filter
open scoped Classical
noncomputable section

theorem addr_mod {L : ℕ} {x : ℤ} {n : ℕ} (h : x ≡ (n:ℤ) [ZMOD 2^L]) :
    addr L x = n % 2^L := by
  apply Int.ofNat_inj.mp
  rw [cast_addr,res_eq h,Int.natCast_emod,Int.natCast_pow]
  rfl

theorem addr_pos (L : ℕ) (x : ℤ) (i : ℕ) :
    addr L (x+jump (i,true)) = (addr L x + 2^i) % 2^L := by
  apply addr_mod
  rw [Int.natCast_add,cast_addr,Int.natCast_pow]
  exact (res_congr L x).symm.add (by simp [jump])

theorem addr_neg (L : ℕ) (x : ℤ) (i : ℕ) :
    addr L (x+jump (i,false)) = (addr L x + 2^L - 2^i % 2^L) % 2^L := by
  have hl : 2^i % 2^L ≤ addr L x + 2^L :=
    (Nat.mod_lt _ (Nat.two_pow_pos _)).le.trans (Nat.le_add_left _ _)
  apply addr_mod
  rw [Int.natCast_sub hl,Int.natCast_add,cast_addr,Int.natCast_emod,Int.natCast_pow,
      Int.natCast_pow]
  have hh : (0:ℤ) ≡ 2^L [ZMOD 2^L] := (Int.modEq_zero_iff_dvd.mpr (dvd_refl _)).symm
  have he := ((res_congr L x).symm.add hh).sub (res_congr L ((2:ℤ)^i)).symm
  simpa [jump,residue,sub_eq_add_neg] using he

theorem addr_loop (L : ℕ) (x : ℤ) (p : Step) (h : L ≤ p.1) :
    addr L (x+jump p) = addr L x := by
  have hh : jump p ≡ 0 [ZMOD 2^L] := by
    apply Int.modEq_zero_iff_dvd.mpr
    unfold jump
    split
    · exact pow_dvd_pow _ h
    · exact dvd_neg.mpr (pow_dvd_pow _ h)
  unfold addr
  rw [res_eq ((Int.ModEq.rfl (a := x)).add hh),add_zero]

def Response (w : ℕ) (P : ℕ → Prop) (x : ℕ) : Prop :=
  ∀ j < degree w, ∃ i < degree w, i ≠ j ∧
    (P ((x+2^i) % 2^width w) ∨ P ((x+2^width w-2^i % 2^width w) % 2^width w))

theorem Response.moves {w : ℕ} {P : ℕ → Prop} {x : ℤ}
    (h : Response w P (addr (width w) x)) (hn : ¬P (addr (width w) x)) :
    ∃ p q : Step, p.1 ≠ q.1 ∧ p.1 < width w ∧ q.1 < width w ∧
      P (addr (width w) (x+jump p)) ∧ P (addr (width w) (x+jump q)) := by
  have he (j : ℕ) (hj : j < degree w) :
      ∃ p : Step, p.1 < degree w ∧ p.1 ≠ j ∧ P (addr (width w) (x+jump p)) := by
    obtain ⟨i,hi,hne,hh⟩ := h j hj
    rcases hh with ho|ho
    · exact ⟨(i,true),hi,hne,by rwa [addr_pos]⟩
    · exact ⟨(i,false),hi,hne,by rwa [addr_neg]⟩
  have hl (p : Step) (hp : P (addr (width w) (x+jump p))) : p.1 < width w := by
    by_contra! hh
    exact hn (by rwa [addr_loop _ _ _ hh] at hp)
  obtain ⟨p,hp,_,h₁⟩ := he 0 (Nat.two_pow_pos _)
  obtain ⟨q,_,hne,h₂⟩ := he p.1 hp
  exact ⟨p,q,hne.symm,hl _ h₁,hl _ h₂,h₁,h₂⟩

end
end Veto

/- Pass from the assertions about successive rounds in the question to the extracted derivation at the origin. -/
namespace Veto
open Finset

open Filter
open scoped Classical
noncomputable section

theorem extract_origin (ω : Ω) (R : ℕ → ℕ → Prop)
    (hi : ∀ x < 2^width ω.1, R 0 x → Unsplit (ω.2-(2*x+1)))
    (hs : ∀ d < rounds ω.1, ∀ x < 2^width ω.1,
      R (d+1) x → R d x ∨ Response ω.1 (R d) x)
    (hf : ∀ x < 2^width ω.1, R (rounds ω.1) x) :
    Won ω (rounds ω.1) 0 := by
  have h (t : ℕ) (ht : t ≤ rounds ω.1) (x : ℤ) (hx : R t (addr (width ω.1) x)) : Won ω t x := by
    induction t generalizing x with
    | zero =>
      apply Won.leaf
      intro a ha
      rw [mem_singleton.mp ha]
      exact ⟨res_res ..,hi _ (addr_lt ..) hx⟩
    | succ t ih =>
      by_cases hn : R t (addr (width ω.1) x)
      · exact (ih (by omega) _ hn).stay
      have hm := (hs t ht _ (addr_lt ..) hx).resolve_left hn
      obtain ⟨p,q,he,hp,hq,h₁,h₂⟩ := hm.moves hn
      exact Won.branch p q he hp hq (ih (by omega) _ h₁) (ih (by omega) _ h₂)
  exact h _ le_rfl _ (hf _ (addr_lt ..))

theorem ring_size (w : ℕ) : degree w ^ 4 = 2 ^ width w := by
  rw [degree,←pow_mul,width,Nat.mul_comm]

theorem game_time (w : ℕ) : Nat.log 2 (degree w) = rounds w := Nat.log_pow (by decide) _

theorem degree_large : ∀ᶠ ω in usual.toFilter, 20 ≤ degree ω.1 := by
  filter_upwards [later_ge 3] with ω h
  exact le_trans (show 20 ≤ 2^((2:ℕ)^3) by decide)
    (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) h))

theorem no_strategy (sp : Sparse)
    (hw : ∀ k : ℕ, 20 ≤ k → ∀ n : ℕ, 2^k ≤ n → n < 2*2^k → Even n →
      ∃ R : ℕ → ℕ → Prop,
        (∀ x < k^4, R 0 x → Unsplit (n-(2*x+1))) ∧
        (∀ d < Nat.log 2 k, ∀ x < k^4, R (d+1) x →
          R d x ∨ ∀ j < k, ∃ i < k, i ≠ j ∧
            (R d ((x+2^i) % k^4) ∨ R d ((x+k^4-2^i % k^4) % k^4))) ∧
        ∀ x < k^4, R (Nat.log 2 k) x) : False := by
  apply sp.failure
  filter_upwards [input_ok,degree_large] with ω ho hd
  obtain ⟨hh,he⟩ := mem_filter.mp ho
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp hh
  obtain ⟨R,hi,hs,hf⟩ := hw (degree ω.1) hd ω.2 h₁ h₂ he
  rw [ring_size] at hi
  rw [ring_size,game_time] at hs hf
  exact extract_origin ω R hi hs hf

end
end Veto
