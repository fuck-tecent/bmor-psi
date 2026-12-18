import Conjectures.Erdos.P455.Part1
/- Adapted for v4.36 from Will Howe, Grant Huffman, Jensen Kohlmeyer and Liam Kruer,
Superquadratic growth of sequences of primes with nondecreasing gaps,
H0W4RD-dev/erdos-455-proof at 2d9c4cfe3adc4c772cda22c89b4123e03001fd2a. -/

/-!
# Shears and lines over a finite field

A finite covering lemma for the shears with many matches and a second
moment bound for incidences, including points with multiplicities.
-/

namespace Bounty

open Finset
namespace Geometry

noncomputable section
open Classical

abbrev Pt (F : Type) := F × F
abbrev Shear (F : Type) := F × Pt F

variable {F : Type} [Field F] [Fintype F]

def act (g : Shear F) (x : Pt F) : Pt F :=
  (x.1+g.1,x.2+g.2.1*x.1+g.2.2)

def possible (U E : Finset (Pt F)) (s : F) :=
  {a ∈ U ×ˢ E | a.1.1+s = a.2.1}

def matched (U E : Finset (Pt F)) (g : Shear F) :=
  {a ∈ U ×ˢ E | act g a.1 = a.2}

def votes (U E : Finset (Pt F)) (g : Shear F) :=
  {a ∈ matched U E g ×ˢ matched U E g | a.1.1.1 ≠ a.2.1.1}

def popular (U E : Finset (Pt F)) (r : ℕ) (s : F) : Finset (Pt F) :=
  {a | r ≤ #(matched U E (s,a))}

omit [Fintype F] in
theorem act_inj (g : Shear F) : Function.Injective (act g) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  simp only [act, Prod.mk.injEq, add_left_inj] at h
  obtain ⟨rfl,hb⟩ := h
  exact Prod.ext rfl (add_right_cancel hb)

omit [Fintype F] in
theorem recover {x y : Pt F} {a b : Pt F} {s : F}
    (hx : act (s,a) x = act (s,b) x) (hy : act (s,a) y = act (s,b) y)
    (hn : x.1 ≠ y.1) : a = b := by
  have hu := congrArg Prod.snd hx
  have hv := congrArg Prod.snd hy
  simp only [act] at hu hv
  have hz : (a.1-b.1)*(x.1-y.1) = 0 := by linear_combination hu - hv
  have hh := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr hn))
  exact Prod.ext hh (by rw [hh] at hu; exact add_left_cancel hu)

theorem card_rows {α β : Type} (s : Finset α) (t : Finset β)
    (P : α × β → Prop) [DecidablePred P] :
    #{q ∈ s ×ˢ t | P q} = ∑ a ∈ s, #{b ∈ t | P (a,b)} := by
  simp only [Finset.card_filter,sum_product]

theorem disjoint_sum {α β : Type} (u : Finset α) (t : Finset β) (f : α → Finset β)
    (h : ∀ a ∈ u, f a ⊆ t)
    (hh : ∀ a ∈ u, ∀ b ∈ u, ∀ y, y ∈ f a → y ∈ f b → a = b) :
    ∑ a ∈ u, #(f a) ≤ #t := by
  have hd : (u : Set α).PairwiseDisjoint f := by
    intro a ha b hb hne
    exact disjoint_left.mpr (fun {y} hy hz => hne (hh _ ha _ hb y hy hz))
  rw [← card_biUnion hd]
  apply card_le_card
  exact biUnion_subset.mpr h

theorem sum_possible (U E : Finset (Pt F)) :
    ∑ s, #(possible U E s) ≤ #U * #E := by
  rw [← card_product]
  refine disjoint_sum _ _ _ (fun _ _ => filter_subset _ _) ?_
  intro a _ b _ x ha hb
  exact add_left_cancel ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)

omit [Fintype F] in
theorem matched_possible (U E : Finset (Pt F)) (g : Shear F) :
    matched U E g ⊆ possible U E g.1 := by
  intro x hx
  obtain ⟨hm,he⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hm,congrArg Prod.fst he⟩

omit [Fintype F] in
theorem multiplicity (U E : Finset (Pt F)) (g : Shear F) (v : F) :
    (#{a ∈ matched U E g | a.1.1 = v})^2 ≤ #(possible U E g.1) := by
  let A := {a ∈ matched U E g | a.1.1 = v}
  rw [sq,← card_product]
  refine card_le_card_of_injOn (fun q => (q.1.1,q.2.2)) ?_ ?_
  · rintro ⟨a,b⟩ hab
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    obtain ⟨ha',h₁⟩ := mem_filter.mp ha
    obtain ⟨hb',h₂⟩ := mem_filter.mp hb
    have hu := (mem_product.mp (mem_filter.mp ha').1).1
    have he := (mem_product.mp (mem_filter.mp hb').1).2
    refine mem_filter.mpr ⟨mem_product.mpr ⟨hu,he⟩,?_⟩
    change a.1.1 + g.1 = b.2.1
    rw [h₁,← h₂]
    exact (mem_filter.mp (matched_possible _ _ _ hb')).2
  · rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd he
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    obtain ⟨hc,hd⟩ := mem_product.mp hcd
    have hx : a.1 = c.1 := (Prod.mk.inj he).1
    have hy : b.2 = d.2 := (Prod.mk.inj he).2
    have hm (e : Pt F × Pt F) (h : e ∈ A) : act g e.1 = e.2 :=
      (mem_filter.mp (mem_filter.mp h).1).2
    have hu : a.2 = c.2 := by rw [← hm a ha,← hm c hc,hx]
    have hv : b.1 = d.1 := act_inj g (by rw [hm b hb,hm d hd,hy])
    exact Prod.ext (Prod.ext hx hu) (Prod.ext hv hy)

omit [Fintype F] in
theorem votes_many (U E : Finset (Pt F)) (g : Shear F) (r : ℕ)
    (hs : 4 * #(possible U E g.1) ≤ r^2) (hm : r ≤ #(matched U E g)) :
    r^2 ≤ 2 * #(votes U E g) := by
  let A := matched U E g
  have hx (a : Pt F × Pt F) :
      (Finset.card A) ≤ 2 * #{b ∈ A | (a,b).1.1.1 ≠ (a,b).2.1.1} := by
    have hb : (2*#{b ∈ A | b.1.1 = a.1.1})^2 ≤ r^2 := by
      rw [mul_pow]
      exact (Nat.mul_le_mul_left 4 (multiplicity U E g a.1.1)).trans hs
    have hl := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp hb
    have he := card_filter_add_card_filter_not (s := A) (fun b => b.1.1 = a.1.1)
    change r ≤ #A at hm
    simp only [ne_eq,eq_comm (a := a.1.1)]
    omega
  unfold votes
  rw [card_rows,mul_sum]
  refine le_trans (Nat.pow_le_pow_left hm 2) ?_
  rw [sq,← smul_eq_mul,← sum_const]
  exact sum_le_sum fun a _ => hx a

theorem popular_bound (U E : Finset (Pt F)) (s : F) (r : ℕ)
    (hs : 4*#(possible U E s) ≤ r^2) :
    #(popular U E r s)*r^2 ≤ 2*#(possible U E s)^2 := by
  let K := possible U E s
  let f := fun a : Pt F => votes U E (s,a)
  have hf : ∑ a ∈ popular U E r s, #(f a) ≤ #(K ×ˢ K) := by
    refine disjoint_sum _ _ _ ?_ ?_
    · intro a _ z hz
      obtain ⟨h₁,h₂⟩ := mem_product.mp (mem_filter.mp hz).1
      exact mem_product.mpr ⟨matched_possible _ _ _ h₁,matched_possible _ _ _ h₂⟩
    · intro a _ b _ z ha hb
      obtain ⟨ha',hn⟩ := mem_filter.mp ha
      obtain ⟨hb',_⟩ := mem_filter.mp hb
      obtain ⟨ha₁,ha₂⟩ := mem_product.mp ha'
      obtain ⟨hb₁,hb₂⟩ := mem_product.mp hb'
      exact recover ((mem_filter.mp ha₁).2.trans (mem_filter.mp hb₁).2.symm)
        ((mem_filter.mp ha₂).2.trans (mem_filter.mp hb₂).2.symm) hn
  rw [card_product] at hf
  rw [← smul_eq_mul,← sum_const]
  calc
    _ ≤ ∑ a ∈ popular U E r s, 2*#(f a) :=
      sum_le_sum fun a ha => votes_many U E (s,a) r hs (mem_filter.mp ha).2
    _ ≤ _ := by rw [← mul_sum,sq (#(possible U E s))]; exact Nat.mul_le_mul_left 2 hf

/-- Popular shears project either onto very few gap shifts or onto very
few pairs of time and ordinate shifts. No assumption on slope multiplicity
is made. -/
theorem cover (U E : Finset (Pt F)) (r H : ℕ) (hr : 4*H ≤ r^2) :
    ∃ (D : Finset F) (G : Finset (Pt F)),
      (Finset.card D)*H ≤ #U*#E ∧ #G*r^2 ≤ 2*H*(#U*#E) ∧
      ∀ g : Shear F, r ≤ #(matched U E g) → g.1 ∈ D ∨ g.2 ∈ G := by
  let D := {s ∈ (univ : Finset F) | H < #(possible U E s)}
  let T := {s ∈ (univ : Finset F) | #(possible U E s) ≤ H}
  let G := T.biUnion (popular U E r)
  refine ⟨D,G,?_,?_,?_⟩
  · rw [← smul_eq_mul,← sum_const]
    calc
      _ ≤ ∑ s ∈ D, #(possible U E s) :=
        sum_le_sum fun _ hs => (mem_filter.mp hs).2.le
      _ ≤ _ := (sum_le_sum_of_subset (subset_univ _)).trans (sum_possible _ _)
  · calc
      _ ≤ (∑ s ∈ T, #(popular U E r s))*r^2 :=
        Nat.mul_le_mul_right _ card_biUnion_le
      _ ≤ 2*H*(∑ s ∈ T, #(possible U E s)) := by
        rw [sum_mul,mul_sum]
        refine sum_le_sum fun s hs => ?_
        have hh := (mem_filter.mp hs).2
        have hz := popular_bound U E s r ((Nat.mul_le_mul_left _ hh).trans hr)
        rw [sq (#(possible U E s)),← Nat.mul_assoc] at hz
        exact hz.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hh))
      _ ≤ _ := Nat.mul_le_mul_left _ ((sum_le_sum_of_subset (subset_univ _)).trans
        (sum_possible _ _))
  · intro g hg
    by_cases h : H < #(possible U E g.1)
    · exact Or.inl (mem_filter.mpr ⟨mem_univ _,h⟩)
    · exact Or.inr (mem_biUnion.mpr ⟨g.1,mem_filter.mpr ⟨mem_univ _,le_of_not_gt h⟩,
        mem_filter.mpr ⟨mem_univ _,hg⟩⟩)

/-- A point (time, height) lies on the affine line indexed by a
candidate (slope, intercept). -/
def On (x l : Pt F) := x.2 + x.1*l.1 + l.2 = 0

omit [Fintype F] in
theorem meet {x y l k : Pt F} (hx : On x l) (hy : On y l)
    (hx' : On x k) (hy' : On y k) (hne : l ≠ k) : x = y := by
  unfold On at *
  have hu : l.1 ≠ k.1 := by
    intro he
    apply hne
    exact Prod.ext he (by rw [he] at hx; exact add_left_cancel (hx.trans hx'.symm))
  have hv : (x.1-y.1)*(l.1-k.1) = 0 := by linear_combination hx - hy - hx' + hy'
  have hw := sub_eq_zero.mp ((mul_eq_zero.mp hv).resolve_right (sub_ne_zero.mpr hu))
  exact Prod.ext hw (by rw [hw] at hx; exact add_right_cancel (add_right_cancel (hx.trans hy.symm)))

theorem pencil (x : Pt F) : #{l : Pt F | On x l} = Fintype.card F := by
  rw [← card_univ]
  refine card_bij (fun a _ => a.1) (fun _ _ => mem_univ _) ?_ ?_
  · intro a ha b hb he
    have hx := (mem_filter.mp ha).2
    have hy := (mem_filter.mp hb).2
    unfold On at hx hy
    change a.1 = b.1 at he
    rw [he] at hx
    exact Prod.ext he (add_left_cancel (hx.trans hy.symm))
  · intro v _
    refine ⟨(v,-(x.2+x.1*v)),mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
    simp [On]

theorem deleted_pencil (x : Pt F) (s : F) (T : Finset F) :
    #{l : Pt F | On x l ∧ l.1+s ∈ T} ≤ #T := by
  refine card_le_card_of_injOn (fun l => l.1+s) (fun _ hl => (mem_filter.mp hl).2.2) ?_
  intro a ha b hb he
  have hx := (mem_filter.mp ha).2.1
  have hy := (mem_filter.mp hb).2.1
  unfold On at hx hy
  have hv : a.1 = b.1 := add_right_cancel he
  rw [hv] at hx
  exact Prod.ext hv (add_left_cancel (hx.trans hy.symm))

theorem pair_pencil (x y : Pt F) (hne : x ≠ y) :
    #{l : Pt F | On x l ∧ On y l} ≤ 1 := by
  apply card_le_one.mpr
  intro l hl k hk
  obtain ⟨hx,hy⟩ := (mem_filter.mp hl).2
  obtain ⟨hx',hy'⟩ := (mem_filter.mp hk).2
  exact of_not_not (fun hd => hne (meet hx hy hx' hy' hd))

variable {α β : Type}

theorem exchange (I : Finset α) (L : Finset β) (R : α → β → Prop) :
    ∑ l ∈ L, #{i ∈ I | R i l} = ∑ i ∈ I, #{l ∈ L | R i l} := by
  simp only [card_filter]
  rw [sum_comm]

theorem square_hits (I : Finset α) (L : Finset β) (R : α → β → Prop) :
    ∑ l ∈ L, (#{i ∈ I | R i l})^2 = ∑ i ∈ I, ∑ j ∈ I, #{l ∈ L | R i l ∧ R j l} := by
  simp only [card_filter,sq,sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
  by_cases hi : R i l <;> by_cases hj : R j l <;> simp [hi,hj]

def count (I : Finset α) (z : α → Pt F) (l : Pt F) := #{i ∈ I | On (z i) l}

theorem count_first (I : Finset α) (z : α → Pt F) :
    ∑ l, count I z l = #I * Fintype.card F := by
  rw [show count I z = (fun l => #{i ∈ I | On (z i) l}) from rfl,
    exchange I univ (fun i l => On (z i) l)]
  simp only [pencil,sum_const,smul_eq_mul]

def Trimmed (I : Finset α) (z : α → Pt F) (H : ℕ) := ∀ x, #{i ∈ I | z i = x} ≤ H

theorem count_second (I : Finset α) (z : α → Pt F) (H : ℕ) (hc : Trimmed I z H) :
    ∑ l, (count I z l)^2 ≤ #I * (#I + H * Fintype.card F) := by
  unfold count
  rw [square_hits I univ (fun i l => On (z i) l),← smul_eq_mul,← sum_const]
  refine sum_le_sum fun i _ => ?_
  calc
    _ ≤ ∑ j ∈ I, (1 + if z j = z i then Fintype.card F else 0) := by
      refine sum_le_sum fun j _ => ?_
      split
      · next he =>
          rw [he]
          simpa only [and_self,pencil] using Nat.le_add_left (Fintype.card F) 1
      · next hn => simpa only [add_zero] using pair_pencil (z i) (z j) (Ne.symm hn)
    _ ≤ _ := by
      rw [sum_add_distrib,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_one]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (hc _)) _

def low (I : Finset α) (z : α → Pt F) (b : ℕ) : Finset (Pt F) :=
  {l | 100*Fintype.card F*count I z l < 96*b}

theorem low_bound (I : Finset α) (z : α → Pt F) (b H : ℕ) (hc : Trimmed I z H)
    (hi : 99*b ≤ 100*#I) :
    #(low I z b)*b^2 ≤ 10000*(Fintype.card F)^3 * #I * H := by
  let p := Fintype.card F
  have hline (l : Pt F) :
      (if l ∈ low I z b then b^2 else 0) + 20000*p*#I*count I z l ≤
      10000*p^2*(count I z l)^2 + 10000*#I^2 := by
    split
    · next h =>
        have hlt : 100*p*count I z l < 96*b := (mem_filter.mp h).2
        have ha : b + 100*p*count I z l ≤ 100*#I := by omega
        zify at ha ⊢
        have hu := pow_le_pow_left₀ (Int.natCast_nonneg b) (le_sub_iff_add_le.mpr ha) 2
        linarith only [hu]
    · have hz := sq_nonneg ((p:ℤ)*count I z l - #I)
      zify
      nlinarith
  have hh := sum_le_sum (s := univ) (fun l _ => hline l)
  rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,smul_eq_mul,
    ← mul_sum,count_first,sum_add_distrib,← mul_sum,sum_const,card_univ,smul_eq_mul,
    Fintype.card_prod] at hh
  have hu := Nat.mul_le_mul_left (10000*p^2) (count_second I z H hc)
  change #(low I z b)*b^2 ≤ 10000*p^3 * #I * H
  dsimp only [p] at *
  linarith

end

end Geometry
end Bounty

/-!
# Projection estimates for marked samples

This file proves the finite incidence result `local_cover`. A short section
of a path has points with marks. The mark can exclude a small list of slopes
at each point. A bound on the multiplicity of each point is sufficient
to obtain both the projection bound and the control of overlaps.
-/

namespace Bounty

open Finset
namespace Geometry

noncomputable section
open Classical

variable {F : Type} [Field F] [Fintype F] {α β : Type}

def Safe (T : Finset F) (z : α → Pt F) (s : α → F) (i : α) (l : Pt F) :=
  On (z i) l ∧ l.1 + s i ∉ T

def saves (I : Finset α) (z : α → Pt F) (s : α → F) (T : Finset F) (l : Pt F) :=
  #{i ∈ I | Safe T z s i l}

def lost (I : Finset α) (z : α → Pt F) (s : α → F) (T : Finset F) (l : Pt F) :=
  #{i ∈ I | On (z i) l ∧ l.1 + s i ∈ T}

def damaged (I : Finset α) (z : α → Pt F) (s : α → F) (T : Finset F) (b : ℕ) :
    Finset (Pt F) := {l | b < 100 * Fintype.card F * lost I z s T l}

def exceptional (I : Finset α) (z : α → Pt F) (s : α → F) (T : Finset F) (b : ℕ) :=
  low I z b ∪ damaged I z s T b

omit [Fintype F] in
theorem saves_lost (I : Finset α) (z : α → Pt F) (s : α → F) (T : Finset F) (l : Pt F) :
    saves I z s T l + lost I z s T l = count I z l := by
  have hh := card_filter_add_card_filter_not (s := {i ∈ I | On (z i) l})
    (fun i => l.1+s i ∈ T)
  rw [add_comm]
  refine Eq.trans ?_ hh
  apply congrArg₂ (· + ·)
  · apply congrArg card
    ext
    simp [and_assoc]
  · apply congrArg card
    ext
    rw [mem_filter,mem_filter,mem_filter,Safe,and_assoc]

theorem outside {I : Finset α} {z : α → Pt F} {s : α → F} {T : Finset F} {b : ℕ}
    {l : Pt F} (hl : l ∉ exceptional I z s T b) :
    95*b ≤ 100*Fintype.card F*saves I z s T l := by
  unfold exceptional at hl
  have h₁ : 96*b ≤ 100*Fintype.card F*count I z l :=
    le_of_not_gt (fun h => hl (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩)))
  have h₂ : 100*Fintype.card F*lost I z s T l ≤ b :=
    le_of_not_gt (fun h => hl (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h⟩)))
  rw [← saves_lost I z s T l,mul_add] at h₁
  omega

theorem damaged_bound (I : Finset α) (z : α → Pt F) (s : α → F) (T : Finset F)
    (b : ℕ) (hb : 0 < b) (hi : #I ≤ b) :
    #(damaged I z s T b) ≤ 100*Fintype.card F*#T := by
  let U := damaged I z s T b
  have hd : ∑ l, lost I z s T l ≤ b*#T := by
    unfold lost
    simp only [card_filter]
    rw [sum_comm]
    simp only [← card_filter]
    exact le_trans (sum_le_sum (g := fun _ => #T) fun i _ => deleted_pencil (z i) (s i) T)
      (by rw [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ hi)
  apply Nat.le_of_mul_le_mul_right _ hb
  calc
    (Finset.card U) * b ≤ ∑ l ∈ U, 100*Fintype.card F*lost I z s T l := by
      rw [← smul_eq_mul,← sum_const]
      exact sum_le_sum fun l hl => (mem_filter.mp hl).2.le
    _ ≤ 100*Fintype.card F * (b*#T) := by
      rw [← mul_sum]
      exact Nat.mul_le_mul_left _ ((sum_le_sum_of_subset (subset_univ _)).trans hd)
    _ = _ := by ring

theorem exceptional_bound (I : Finset α) (z : α → Pt F) (s : α → F) (T : Finset F)
    (b H A : ℕ) (hb : 0 < b) (hi : #I ≤ b) (hm : 99*b ≤ 100*#I)
    (hc : Trimmed I z H) (hA : (Fintype.card F)^2*H ≤ b*A) :
    #(exceptional I z s T b) ≤ Fintype.card F * (10000*A + 100*#T) := by
  have hl : #(low I z b) ≤ Fintype.card F * (10000*A) := by
    let p := Fintype.card F
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < b^2)
    calc
      _ ≤ _ := low_bound I z b H hc hm
      _ = 10000*p*#I*(p^2*H) := by unfold p; ring
      _ ≤ 10000*p*b*(b*A) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hi) hA
      _ = _ := by unfold p; ring
  rw [mul_add,← mul_assoc (Fintype.card F) 100,mul_comm (Fintype.card F) 100]
  exact (card_union_le _ _).trans (Nat.add_le_add hl (damaged_bound I z s T b hb hi))

def touched (I : Finset α) (L : Finset β) (R : α → β → Prop) :=
  #{i ∈ I | ∃ l ∈ L, R i l}

theorem union_lower (I : Finset α) (L : Finset β) (R : α → β → Prop) (H : ℕ)
    (hp : ∀ l ∈ L, ∀ k ∈ L, l ≠ k → #{i ∈ I | R i l ∧ R i k} ≤ H) :
    ∑ l ∈ L, #{i ∈ I | R i l} ≤ touched I L R + (#L)^2 * H := by
  let d := fun i => #{l ∈ L | R i l}
  let c := fun l => #{i ∈ I | R i l}
  have hz (i : α) : 2*d i ≤ (d i)^2 + if ∃ l ∈ L, R i l then 1 else 0 := by
    split
    · nlinarith [Nat.zero_le (d i)]
    · next h =>
        have he : {l ∈ L | R i l} = ∅ := eq_empty_iff_forall_notMem.mpr fun l hl =>
          h ⟨l,mem_filter.mp hl⟩
        simp [d,he]
  have h1 (l : β) (hl : l ∈ L) :
      (∑ k ∈ L, #{i ∈ I | R i l ∧ R i k}) ≤ c l + #L * H := by
    calc
      _ ≤ ∑ k ∈ L, ((if k = l then c l else 0) + H) := by
        refine sum_le_sum fun k hk => ?_
        by_cases he : k = l
        · subst k
          simp [c]
        · rw [ite_eq_right he,zero_add]
          exact hp l hl k hk (Ne.symm he)
      _ = _ := by rw [sum_add_distrib,sum_ite_eq',ite_eq_left hl,sum_const,smul_eq_mul]
  have h2 : ∑ i ∈ I, (d i)^2 ≤ (∑ l ∈ L, c l) + (#L)^2*H := by
    have ha := square_hits L I (fun l i => R i l)
    refine ha.le.trans ?_
    have he := sum_le_sum h1
    rw [sum_add_distrib,sum_const,smul_eq_mul,← mul_assoc,← sq] at he
    exact he
  have h3 : 2 * (∑ i ∈ I, d i) ≤ (∑ i ∈ I, (d i)^2) + touched I L R := by
    have he := sum_le_sum (s := I) (fun i _ => hz i)
    rw [← mul_sum,sum_add_distrib,← card_filter] at he
    exact he
  have he : (∑ l ∈ L, c l) = ∑ i ∈ I, d i := exchange I L R
  change (∑ l ∈ L, c l) ≤ _
  omega

omit [Fintype F] in
theorem safe_intersections (I : Finset α) (z : α → Pt F) (s : α → F) (T : Finset F)
    {H : ℕ} (hc : Trimmed I z H) (l k : Pt F) (hne : l ≠ k) :
    #{i ∈ I | Safe T z s i l ∧ Safe T z s i k} ≤ H := by
  by_cases he : ∃ i ∈ I, Safe T z s i l ∧ Safe T z s i k
  · obtain ⟨i,_,h₁,h₂⟩ := he
    refine le_trans (card_le_card ?_) (hc (z i))
    intro j hj
    obtain ⟨hj,h₃,h₄⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨hj,meet h₃.1 h₁.1 h₄.1 h₂.1 hne⟩
  · have hz : {i ∈ I | Safe T z s i l ∧ Safe T z s i k} = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun i hi => he ⟨i,mem_filter.mp hi⟩
    simp [hz]

def support (I : Finset α) (U : Finset (Pt F)) (g : Shear F)
    (z : α → Pt F) (s : α → F) (T : Finset F) :=
  touched I U (fun i l => Safe T z s i (act g l))

omit [Fintype F] in
theorem matched_count (U E : Finset (Pt F)) (g : Shear F) :
    #{l ∈ U | act g l ∈ E} ≤ #(matched U E g) := by
  apply card_le_card_of_injOn (fun l => (l,act g l))
  · intro l hl
    exact mem_filter.mpr ⟨mem_product.mpr (mem_filter.mp hl),rfl⟩
  · intro l _ k _ he
    exact (Prod.mk.inj he).1

theorem support_lower (I : Finset α) (z : α → Pt F) (s : α → F) (T : Finset F)
    (U : Finset (Pt F)) (g : Shear F) {H b r : ℕ} (hc : Trimmed I z H)
    (hu : #U = 100*r) (hH : 100*#U*Fintype.card F*H ≤ b)
    (hg : #(matched U (exceptional I z s T b) g) < r) :
    90*b*#U ≤ 100*Fintype.card F*support I U g z s T := by
  let p := Fintype.card F
  let E := exceptional I z s T b
  let G := {l ∈ U | act g l ∉ E}
  have hcard : 99*#U ≤ 100*#G := by
    have he : #{l ∈ U | act g l ∈ E} < r := (matched_count U E g).trans_lt hg
    have hh : #{l ∈ U | act g l ∈ E} + #G = #U :=
      card_filter_add_card_filter_not (fun l => act g l ∈ E)
    omega
  have hp : 95*b*#G ≤ 100*p * (∑ l ∈ U, saves I z s T (act g l)) := by
    rw [mul_comm _ (#G),← smul_eq_mul,← sum_const,mul_sum]
    exact le_trans (sum_le_sum fun l hl => outside (mem_filter.mp hl).2)
      (sum_le_sum_of_subset (filter_subset _ _))
  have hmeet : ∑ l ∈ U, saves I z s T (act g l) ≤ support I U g z s T + (#U)^2*H := by
    apply union_lower I U (fun i l => Safe T z s i (act g l))
    exact fun a _ d _ ha => safe_intersections I z s T hc _ _ ((act_inj g).ne ha)
  have hh := Nat.mul_le_mul_left (100*p) hmeet
  have haux := Nat.mul_le_mul_left (#U) hH
  have hbound := Nat.mul_le_mul_left b hcard
  unfold p at *
  linarith [Nat.zero_le (b*#U)]

/-- The passing shears lie in two small projections. The test is performed
on all the retained sample points, but the proof may use a trimmed subset. -/
theorem local_cover (I A : Finset α) (z : α → Pt F) (s : α → F) (T : Finset F)
    (U : Finset (Pt F)) (b H W r R : ℕ)
    (hb : 0 < b) (hi : #I ≤ b) (hm : 99*b ≤ 100*#I) (hIA : I ⊆ A)
    (hc : Trimmed I z H) (hW : (Fintype.card F)^2*H ≤ b*W)
    (hu : #U = 100*r) (hH : 100*#U*Fintype.card F*H ≤ b) (hR : 4*R ≤ r^2) :
    ∃ (D : Finset F) (G : Finset (Pt F)),
      (Finset.card D)*R ≤ #U*(Fintype.card F*(10000*W+100*#T)) ∧
      (Finset.card G)*r^2 ≤ 2*R*(#U*(Fintype.card F*(10000*W+100*#T))) ∧
      ∀ g : Shear F, 100*Fintype.card F*support A U g z s T < 90*b*#U →
        g.1 ∈ D ∨ g.2 ∈ G := by
  have he := exceptional_bound I z s T b H W hb hi hm hc hW
  obtain ⟨D,G,hD,hG,hg⟩ := cover U (exceptional I z s T b) r R hR
  refine ⟨D,G,hD.trans (Nat.mul_le_mul_left _ he),
    hG.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ he)),?_⟩
  intro g hbad
  apply hg
  by_contra! hlow
  have hsub : support I U g z s T ≤ support A U g z s T :=
    card_le_card (filter_subset_filter _ hIA)
  exact (not_le_of_gt hbad) ((support_lower I z s T U g hc hu hH hlow).trans
    (Nat.mul_le_mul_left _ hsub))

end

end Geometry
end Bounty

/-!
# Deterministic selection by finite averaging

We sum weights over every ordered sample with replacement. A binary test
of sufficient density must pass a weaker threshold on the selected sample.
All tests share one sample, whose auxiliary cost is controlled.
-/

namespace Bounty

open Finset
namespace Samples

noncomputable section
open Classical

variable {b K p Y m : ℕ}
abbrev Draw (b K : ℕ) := Fin K → Fin b
def total (f : Fin b → ℕ) (x : Draw b K) := ∑ j, f (x j)
def Binary (f : Fin b → ℕ) := ∀ i, f i ≤ 1

theorem total_sum (f : Fin b → ℕ) (K : ℕ) :
    b * (∑ x : Draw b K, total f x) = b^K * K * ∑ i, f i := by
  have marginal (a : Fin K) :
      b * (∑ x : Draw b K, f (x a)) = b^K * ∑ i, f i := by
    let g := fun (j : Fin K) (r : Fin b) => if j = a then f r else 1
    have hx (x : Draw b K) : (∏ j, g j (x j)) = f (x a) := by simp [g]
    have hz (j : Fin K) : (∑ r, g j r) = if j = a then ∑ i, f i else b := by
      by_cases hj : j = a <;> simp [g,hj]
    have hu := Fintype.prod_sum (κ := fun _ : Fin K => Fin b) g
    simp only [hx,hz] at hu
    rw [← hu,← mul_prod_erase _ _ (mem_univ a),ite_eq_left rfl]
    have he : (∏ j ∈ univ.erase a, if j = a then ∑ i, f i else b) =
        ∏ _ ∈ univ.erase a, b := by
      refine prod_congr rfl fun j hj => ite_eq_right (mem_erase.mp hj).1
    rw [he, mul_left_comm, mul_comm (∑ i, f i),mul_prod_erase _ (fun _ => b)
      (mem_univ a),prod_const,card_univ,Fintype.card_fin]
  unfold total
  rw [sum_comm,mul_sum]
  simp only [marginal,sum_const,smul_eq_mul,card_univ,Fintype.card_fin]
  ring

def stake (m p : ℕ) (a : ℕ) :=
  Real.exp ((9:ℝ)*m/(20*p) - a*Real.log 2)

theorem stake_avg (hp : 0 < p) (f : Fin b → ℕ) (hf : Binary f)
    (hs : 90*b*m ≤ 100*p*∑ i, f i) :
    ∑ i, stake m p (f i) ≤ b := by
  let d := (9:ℝ)*m/(20*p)
  have he (i : Fin b) : stake m p (f i) = Real.exp d * (1 - (f i:ℝ)/2) := by
    unfold stake
    rw [Real.exp_sub]
    change Real.exp d / _ = _
    have hi := hf i
    rcases (show f i = 0 ∨ f i = 1 by omega) with h | h
    · simp [h]
    · rw [h,Nat.cast_one,one_mul,Real.exp_log (by norm_num)]
      ring
  have hd : (b:ℝ)*d ≤ (∑ i, (f i:ℝ))/2 := by
    have hr : 90*(b:ℝ)*m ≤ 100*p*∑ i, (f i:ℝ) := by exact_mod_cast hs
    unfold d
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  simp only [he,← mul_sum,sum_sub_distrib,← sum_div,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one]
  calc
    _ ≤ Real.exp d * ((b:ℝ) * Real.exp (-d)) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos d).le
      linarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-d))
        (Nat.cast_nonneg (α := ℝ) b)]
    _ = _ := by rw [mul_left_comm,← Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]

theorem stake_high (hp : 0 < p) (hy : p ≤ Y) (f : Fin b → ℕ) (x : Draw b K)
    (hx : 10*p*total f x < 6*K*m) :
    Real.exp (K*(m:ℝ)/(40*Y)) ≤ ∏ j, stake m p (f (x j)) := by
  unfold stake
  rw [← Real.exp_sum,Real.exp_le_exp,sum_sub_distrib,sum_const,nsmul_eq_mul,
    card_univ,Fintype.card_fin,← sum_mul,← Nat.cast_sum]
  have ht : 10*(p:ℝ)*total f x < 6*K*(m:ℝ) := by exact_mod_cast hx
  have hz : 0 < (Y:ℝ) := by exact_mod_cast hp.trans_le hy
  have hlo : (p:ℝ) ≤ Y := by exact_mod_cast hy
  change _ ≤ _ - (total f x:ℝ)*Real.log 2
  have hh := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le
    (Nat.cast_nonneg (α := ℝ) (total f x))
  calc
    _ ≤ (K:ℝ)*m/(40*p) := by gcongr
    _ ≤ _ := by
      rw [le_sub_iff_add_le,← mul_div_assoc]
      field_simp
      linarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) p),
        mul_nonneg (Nat.cast_nonneg (α := ℝ) K) (Nat.cast_nonneg (α := ℝ) m)]

def risk (K m p : ℕ) (f : Fin b → ℕ) : Finset (Draw b K) :=
  {x | 10*p*total f x < 6*K*m}

theorem risk_bound (f : Fin b → ℕ) (hf : Binary f) (hp : 0 < p) (hy : p ≤ Y)
    (hs : 90*b*m ≤ 100*p*∑ i, f i) :
    (#(risk K m p f):ℝ) * Real.exp (K*(m:ℝ)/(40*Y)) ≤ (b:ℝ)^K := by
  have hu : ∑ x : Draw b K, ∏ j, stake m p (f (x j)) =
      (∑ i, stake m p (f i))^K := by
    have h := Fintype.prod_sum (κ := fun _ : Fin K => Fin b)
      (fun _ i => stake m p (f i))
    rw [prod_const,card_univ,Fintype.card_fin] at h
    exact h.symm
  have hn (i : Fin b) : 0 ≤ stake m p (f i) := (Real.exp_pos _).le
  rw [← nsmul_eq_mul,← sum_const]
  calc
    _ ≤ ∑ x ∈ risk K m p f, ∏ j, stake m p (f (x j)) :=
      sum_le_sum fun x h => stake_high hp hy f x (mem_filter.mp h).2
    _ ≤ ∑ x : Draw b K, ∏ j, stake m p (f (x j)) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => prod_nonneg (fun _ _ => hn _))
    _ ≤ _ := by
      rw [hu]
      exact pow_le_pow_left₀ (sum_nonneg (fun _ _ => hn _)) (stake_avg hp f hf hs) K

theorem pick (B : Finset (Draw b K)) (g : Fin b → ℕ) (hb : 0 < b)
    (hB : 100*#B ≤ b^K) :
    ∃ x : Draw b K, x ∉ B ∧ 99*b*total g x ≤ 100*K*∑ i, g i := by
  let T := (univ : Finset (Draw b K)) \ B
  have ht : #T + #B = b^K := by
    rw [show T = univ \ B from rfl,card_sdiff_add_card_eq_card (subset_univ _),card_univ,
      Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
  have hpow : 0 < b^K := by positivity
  have hne : T.Nonempty := card_pos.mp (by omega)
  have he : ∑ x ∈ T, 99*b*total g x ≤ ∑ _ ∈ T, 100*K*∑ i, g i := by
    rw [← mul_sum,sum_const,smul_eq_mul]
    calc
      _ ≤ 99*b*(∑ x : Draw b K, total g x) :=
        Nat.mul_le_mul_left _ (sum_le_sum_of_subset (subset_univ _))
      _ = (99*b^K)*(K*∑ i,g i) := by
        rw [mul_assoc 99,total_sum]
        ring
      _ ≤ _ := by
        have ht' : 99*b^K ≤ #T*100 := by omega
        exact (Nat.mul_le_mul_right _ ht').trans_eq (by ring)
  obtain ⟨x,hx,h⟩ := exists_le_of_sum_le hne he
  exact ⟨x,(mem_sdiff.mp hx).2,h⟩

/-- Choose the same sample for every test and charge only a factor 100/99
on a separate nonnegative cost. -/
theorem sample {ι : Type} (I : Finset ι) (f : ι → Fin b → ℕ) (P : ι → ℕ)
    (m Y K : ℕ) (g : Fin b → ℕ) (hb : 0 < b) (hp : ∀ i ∈ I, 0 < P i ∧ P i ≤ Y)
    (hf : ∀ i ∈ I, Binary (f i))
    (hs : 100*(#I : ℝ) ≤ Real.exp (K*(m:ℝ)/(40*Y))) :
    ∃ x : Draw b K, 99*b*total g x ≤ 100*K*∑ j, g j ∧
      ∀ i ∈ I, 90*b*m ≤ 100*P i*∑ j, f i j → 6*K*m ≤ 10*P i*total (f i) x := by
  let R := {i ∈ I | 90*b*m ≤ 100*P i*∑ j, f i j}
  let bad := R.biUnion (fun i => risk K m (P i) (f i))
  let M := Real.exp (K*(m:ℝ)/(40*Y))
  have h1 : ((bad.card) : ℝ)*M ≤ (#I : ℝ)*(b:ℝ)^K := by
    refine le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
      (show (bad.card) ≤ ∑ i ∈ R, #(risk K m (P i) (f i)) from card_biUnion_le))
      (Real.exp_pos _).le) ?_
    rw [Nat.cast_sum,sum_mul]
    calc
      _ ≤ ∑ _ ∈ R, (b:ℝ)^K := by
        refine sum_le_sum fun i hi => ?_
        obtain ⟨hi,hr⟩ := mem_filter.mp hi
        exact risk_bound _ (hf i hi) (hp _ hi).1 (hp _ hi).2 hr
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_filter_le _ _))
          (by positivity)
  have h2 : 100*(bad.card) ≤ b^K := by
    have h₂ := mul_le_mul_of_nonneg_right hs (show 0 ≤ (b:ℝ)^K by positivity)
    have hh : 100*((bad.card) : ℝ) ≤ (b:ℝ)^K := by
      apply le_of_mul_le_mul_right _ (show 0 < M from Real.exp_pos _)
      change 100*(#I:ℝ)*(b:ℝ)^K ≤ M*(b:ℝ)^K at h₂
      linarith only [h1,h₂]
    exact_mod_cast hh
  obtain ⟨x,hx,hg⟩ := pick bad g hb h2
  refine ⟨x,hg,fun i hi hr => le_of_not_gt fun h => hx ?_⟩
  exact mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨hi,hr⟩,mem_filter.mpr ⟨mem_univ _,h⟩⟩

end

end Samples
end Bounty

/-!
# Two scales of sampling

A separate sample may be chosen at each origin, provided the recorded
data include enough information to evaluate all the empirical tests.
Each large record class uses one representative per prime to cover all
passing shears in that class. No intersections of exceptional sets occur.
-/

namespace Bounty

open Finset Samples Bounty.Geometry
namespace Encoding

noncomputable section
open Classical

abbrev Move (p : ℕ) := Shear (ZMod p)
abbrev Action := ∀ p : ℕ, ℕ → Move p
abbrev Rule := ℕ → ∀ p : ℕ, Move p → Prop

def pairs (U F : Finset ℕ) (h : ℕ → ℕ → Prop) : ℕ :=
  ∑ u ∈ U, ∑ p ∈ F, if h u p then 1 else 0

theorem pairs_le (U F : Finset ℕ) (h : ℕ → ℕ → Prop) :
    pairs U F h ≤ #U * #F := by
  rw [← smul_eq_mul,← sum_const]
  exact sum_le_sum fun _ _ => by rw [← card_filter]; exact card_filter_le _ _

theorem pairs_sub {U F S : Finset ℕ} {h k : ℕ → ℕ → Prop}
    (hs : F ⊆ S) (hk : ∀ u ∈ U, ∀ p ∈ F, h u p → k u p) :
    pairs U F h ≤ pairs U S k := by
  refine sum_le_sum fun u hu => ?_
  rw [← card_filter,← card_filter]
  refine card_le_card fun p hp => ?_
  obtain ⟨hp,hf⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨hs hp,hk _ hu _ hp hf⟩

theorem pairs_flip (U F : Finset ℕ) (h : ℕ → ℕ → Prop) :
    pairs U F h = ∑ p ∈ F, #{u ∈ U | h u p} := by
  unfold pairs
  rw [sum_comm]
  simp only [card_filter]

theorem pairs_rows (U F : Finset ℕ) (h : ℕ → ℕ → Prop) :
    pairs U F h = ∑ u ∈ U, #{p ∈ F | h u p} := by simp only [pairs,card_filter]

def SmallLists (p d e : ℕ) (test : Move p → Prop) : Prop :=
  ∃ (D : Finset (ZMod p)) (G : Finset (Pt (ZMod p))),
    (Finset.card D) ≤ d ∧ #G ≤ e ∧ ∀ g, test g → g.1 ∈ D ∨ g.2 ∈ G

/-- Dispersal over every sufficiently large subset of the long interval.
The slack in the number of records is represented by L. -/
def Spread (U S : Finset ℕ) (actual : Action) (B L d e : ℕ) : Prop :=
  ∀ X ⊆ U, B ≤ L * #X →
    ∀ (D : ∀ p : ℕ, Finset (ZMod p)) (G : ∀ p : ℕ, Finset (Pt (ZMod p))),
      (∀ p ∈ S, #(D p) ≤ d ∧ #(G p) ≤ e) →
      1000000 * pairs X S (fun u p => (actual p u).1 ∈ D p ∨ (actual p u).2 ∈ G p) ≤
        (Finset.card X) * #S

variable {U S F : Finset ℕ} {actual : Action} {B L d e : ℕ}

theorem one_class (spread : Spread U S actual B L d e) (hs : F ⊆ S)
    (X : Finset ℕ) (hx : X ⊆ U) (hlarge : B ≤ L*#X)
    (reg : ℕ → ℕ → Prop) (test : Rule)
    (hcover : ∀ u ∈ U, ∀ p ∈ F, reg u p → SmallLists p d e (test u p))
    (same : ∀ u ∈ X, ∀ v ∈ X, ∀ p ∈ F, ∀ g, test u p g → test v p g) :
    1000000 * pairs X F (fun u p => reg u p ∧ test u p (actual p u)) ≤ #X*#S := by
  have hex (p : ℕ) : ∃ (D : Finset (ZMod p)) (G : Finset (Pt (ZMod p))),
      (Finset.card D) ≤ d ∧ #G ≤ e ∧ (p ∈ F → ∀ u ∈ X, reg u p → test u p (actual p u) →
        (actual p u).1 ∈ D ∨ (actual p u).2 ∈ G) := by
    by_cases h : p ∈ F ∧ ∃ v ∈ X, reg v p
    · obtain ⟨hp,v,hv,hreg⟩ := h
      obtain ⟨D,G,hD,hG,hk⟩ := hcover v (hx hv) p hp hreg
      exact ⟨D,G,hD,hG,fun _ u hu _ ht => hk _ (same u hu v hv p hp _ ht)⟩
    · refine ⟨∅,∅,by simp,by simp,fun hp u hu hr _ => ?_⟩
      exact False.elim (h ⟨hp,u,hu,hr⟩)
  choose D G hD hG hk using hex
  have ht := spread X hx hlarge D G (fun p _ => ⟨hD p,hG p⟩)
  refine (Nat.mul_le_mul_left _ (pairs_sub hs ?_)).trans ht
  exact fun u hu p hp hh => hk p hp u hu hh.1 hh.2

theorem recorded {ρ : Type} [DecidableEq ρ] (spread : Spread U S actual B L d e) (hs : F ⊆ S)
    (hu : #U ≤ B) (hl : 0 < L)
    (reg : ℕ → ℕ → Prop) (test : Rule)
    (hcover : ∀ u ∈ U, ∀ p ∈ F, reg u p → SmallLists p d e (test u p))
    (code : ℕ → ρ) (hc : 1000000 * #(U.image code) ≤ L)
    (same : ∀ u ∈ U, ∀ v ∈ U, code u = code v → ∀ p ∈ F, ∀ g, test u p g → test v p g) :
    1000000 * pairs U F (fun u p => reg u p ∧ test u p (actual p u)) ≤ 2*B*#S := by
  let X := fun a => {u ∈ U | code u = a}
  let good := fun u p => reg u p ∧ test u p (actual p u)
  have hpart (a : ρ) :
      L*(1000000 * pairs (X a) F good) ≤ L*(#(X a)*#S) + 1000000*(B*#S) := by
    have hx : X a ⊆ U := filter_subset _ _
    by_cases ha : B ≤ L*#(X a)
    · have he := one_class spread hs (X a) hx ha reg test hcover (by
        intro u hu' v hv
        exact same u (hx hu') v (hx hv) ((mem_filter.mp hu').2.trans (mem_filter.mp hv).2.symm))
      exact (Nat.mul_le_mul_left L he).trans (Nat.le_add_right _ _)
    · have hp : pairs (X a) F good ≤ #(X a)*#S :=
        (pairs_le _ _ _).trans (Nat.mul_le_mul_left _ (card_le_card hs))
      have hm : L*pairs (X a) F good ≤ B*#S := by
        exact (Nat.mul_le_mul_left _ hp).trans (by
          rw [← mul_assoc]
          exact Nat.mul_le_mul_right _ (le_of_not_ge ha))
      linarith only [hm,Nat.zero_le (L*(#(X a)*#S))]
  have hsum := sum_le_sum (s := U.image code) fun a _ => hpart a
  have hpx : ∑ a ∈ U.image code, pairs (X a) F good = pairs U F good :=
    sum_fiberwise_of_maps_to (g := code) (fun _ hi => mem_image_of_mem _ hi) _
  have hcx : ∑ a ∈ U.image code, #(X a) = #U := by
    have he := sum_fiberwise_of_maps_to (g := code) (s := U) (t := U.image code)
      (fun _ hi => mem_image_of_mem _ hi) (fun _ => (1 : ℕ))
    simpa [X] using he
  rw [← mul_sum,← mul_sum,hpx,sum_add_distrib,← mul_sum,← sum_mul,hcx,
    sum_const,smul_eq_mul] at hsum
  change 1000000*pairs U F good ≤ _
  apply Nat.le_of_mul_le_mul_left _ hl
  have hm := Nat.mul_le_mul_right (B*#S) hc
  have he := Nat.mul_le_mul_right (L*#S) hu
  linarith

/-- If every missed large test is recorded, summing the empirical costs
forces many records to pass. -/
theorem packing (hbig : 99*B ≤ 100*#U) (hB : 0 < B)
    (hs : F ⊆ S) (reg : ℕ → ℕ → Prop) (ok : ℕ → ℕ → Prop)
    (hreg : 1000000 * pairs U S (fun u p => ¬reg u p) ≤ B*#S)
    (hok : 1000000 * pairs U F (fun u p => reg u p ∧ ok u p) ≤ 2*B*#S)
    (hcost : 594 * pairs U F (fun u p => ¬ok u p) ≤ 500*B*#F) :
    1000*#F ≤ #S := by
  have hu : #U*#F ≤ pairs U F (fun u p => ¬ok u p) +
      pairs U F (fun u p => reg u p ∧ ok u p) + pairs U S (fun u p => ¬reg u p) := by
    have hm := pairs_sub (U := U) (h := fun u p => ¬reg u p) (k := fun u p => ¬reg u p)
      hs (fun _ _ _ _ h => h)
    refine le_trans ?_ (Nat.add_le_add_left hm _)
    unfold pairs
    rw [← smul_eq_mul,← sum_const,← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum fun u _ => ?_
    rw [show #F = ∑ _ ∈ F, 1 by simp,← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum fun p _ => ?_
    by_cases ha : ok u p <;> by_cases hb : reg u p <;> simp [ha,hb]
  have hz := Nat.mul_le_mul_right (#F) hbig
  apply Nat.le_of_mul_le_mul_left _ hB
  linarith [Nat.zero_le (B*#F),Nat.zero_le (B*#S)]

variable {b K Y m : ℕ}

abbrev Quiz (b : ℕ) := ℕ → ∀ p : ℕ, Move p → Fin b → ℕ

def charge (F : Finset ℕ) (f : Quiz b) (actual : Action) (u : ℕ) (i : Fin b) :=
  ∑ p ∈ F, p * f u p (actual p u) i

def full (f : Quiz b) (m : ℕ) : Rule :=
  fun u p g => 100*p*(∑ i, f u p g i) < 90*b*m

def short (x : ℕ → Draw b K) (f : Quiz b) (m : ℕ) : Rule :=
  fun u p g => 10*p*total (f u p g) (x u) < 6*K*m

def options (p : ℕ) : Finset (Move p) :=
  if _h : p = 0 then ∅ else
    let _ : NeZero p := ⟨_h⟩
    univ

theorem all_options (p : ℕ) (hp : 0 < p) (g : Move p) : g ∈ options p := by
  simp [options,hp.ne']

theorem option_count (p : ℕ) (hp : 0 < p) : #(options p) = p^3 := by
  let _ : NeZero p := ⟨hp.ne'⟩
  rw [options,dite_eq_right hp.ne']
  simp only [card_univ, Move, Shear, Pt, Fintype.card_prod,ZMod.card]
  ring

theorem drawn (F : Finset ℕ) (f : Quiz b) (actual : Action) (K m Y : ℕ)
    (hb : 0 < b) (hp : ∀ p ∈ F, 0 < p ∧ p ≤ Y)
    (hf : ∀ u, ∀ p ∈ F, ∀ g, Binary (f u p g))
    (hs : 100*(Y:ℝ)^4 ≤ Real.exp (K*(m:ℝ)/(40*Y))) :
    ∃ x : ℕ → Draw b K, (∀ u, 99*b*total (charge F f actual u) (x u) ≤
      100*K*∑ i, charge F f actual u i) ∧
      ∀ u, ∀ p ∈ F, ∀ g, short x f m u p g → full f m u p g := by
  let I := F.sigma options
  have hsize : #I ≤ Y^4 := by
    have hF : #F ≤ Y := by
      have hz : F ⊆ Ioc 0 Y := fun p h => mem_Ioc.mpr (hp p h)
      simpa using card_le_card hz
    rw [show I = F.sigma options from rfl,card_sigma]
    calc
      _ ≤ ∑ _ ∈ F, Y^3 := by
        refine sum_le_sum fun p h => ?_
        rw [option_count _ (hp p h).1]
        exact Nat.pow_le_pow_left (hp p h).2 _
      _ ≤ _ := by
        rw [sum_const,smul_eq_mul]
        exact (Nat.mul_le_mul_right _ hF).trans_eq (by ring)
  have hpc (i : Sigma Move) (hi : i ∈ I) : 0 < i.1 ∧ i.1 ≤ Y :=
    hp _ (mem_sigma.mp hi).1
  have hfc (u : ℕ) (i : Sigma Move) (hi : i ∈ I) :
      Binary (f u i.1 i.2) := hf u _ (mem_sigma.mp hi).1 _
  have hc : 100 * (#I:ℝ) ≤ Real.exp (K*(m:ℝ)/(40*Y)) := by
    apply le_trans _ hs
    exact_mod_cast Nat.mul_le_mul_left 100 hsize
  choose x hx ha using fun u =>
    sample I (fun i => f u i.1 i.2) Sigma.fst m Y K (charge F f actual u) hb hpc (hfc u) hc
  refine ⟨x,hx,fun u p h g hz => ?_⟩
  exact lt_of_not_ge fun he => not_le_of_gt hz
    (ha u ⟨p,g⟩ (mem_sigma.mpr ⟨h,all_options p (hp p h).1 g⟩) he)

theorem empirical_cost (x : ℕ → Draw b K) (f : Quiz b)
    (hb : 0 < b) (hk : 0 < K) (hm : 0 < m)
    (hg : 2*(∑ u ∈ U, ∑ i, charge F f actual u i) ≤ B*b*m*#F)
    (hx : ∀ u, 99*b*total (charge F f actual u) (x u) ≤ 100*K*∑ i, charge F f actual u i) :
    594 * pairs U F (fun u p => ¬short x f m u p (actual p u)) ≤ 500*B*#F := by
  have hle (u : ℕ) : 6*K*m * (∑ p ∈ F, if ¬short x f m u p (actual p u) then 1 else 0) ≤
      10 * total (charge F f actual u) (x u) := by
    unfold total charge
    rw [sum_comm (s := univ) (t := F),mul_sum,mul_sum]
    refine sum_le_sum fun p _ => ?_
    rw [← mul_sum,← mul_assoc]
    split
    · next h => rw [mul_one]; exact le_of_not_gt h
    · rw [mul_zero]; exact Nat.zero_le _
  have h₁ := sum_le_sum (s := U) (fun u _ => hle u)
  rw [← mul_sum,← mul_sum] at h₁
  have h₂ := sum_le_sum (s := U) (fun u _ => hx u)
  rw [← mul_sum,← mul_sum] at h₂
  unfold pairs
  apply Nat.le_of_mul_le_mul_left _ (show 0 < b*K*m by positivity)
  linarith only [Nat.mul_le_mul_left (99*b) h₁,h₂,Nat.mul_le_mul_left (500*K) hg]

/-- A record must determine every short test, but the sample itself is
allowed to depend on the origin. -/
def Encodable (U F : Finset ℕ) (f : Quiz b) (m K L : ℕ) : Prop :=
  ∀ x : ℕ → Draw b K, ∃ code : ℕ → ℕ,
    1000000 * #(U.image code) ≤ L ∧
    ∀ u ∈ U, ∀ v ∈ U, code u = code v → ∀ p ∈ F, ∀ g,
      short x f m u p g → short x f m v p g

/-- Combining the two scales. The short result bounds the projections
of every family of passing shears. The long result rules out concentration
on these projections in each large record class. -/
theorem two_scales (f : Quiz b) (reg : ℕ → ℕ → Prop)
    (hs : F ⊆ S) (hu : #U ≤ B) (hbig : 99*B ≤ 100*#U) (hB : 0 < B)
    (hb : 0 < b) (hk : 0 < K) (hm : 0 < m) (hl : 0 < L)
    (hp : ∀ p ∈ F, 0 < p ∧ p ≤ Y) (hf : ∀ u, ∀ p ∈ F, ∀ g, Binary (f u p g))
    (hsample : 100*(Y:ℝ)^4 ≤ Real.exp (K*(m:ℝ)/(40*Y)))
    (hg : 2*(∑ u ∈ U, ∑ i, charge F f actual u i) ≤ B*b*m*#F)
    (hreg : 1000000 * pairs U S (fun u p => ¬reg u p) ≤ B*#S)
    (hcover : ∀ u ∈ U, ∀ p ∈ F, reg u p → SmallLists p d e (full f m u p))
    (spread : Spread U S actual B L d e)
    (enc : Encodable U F f m K L) :
    1000*#F ≤ #S := by
  obtain ⟨x,hx,ht⟩ := drawn F f actual K m Y hb hp hf hsample
  have hsmall (u : ℕ) (hu' : u ∈ U) (p : ℕ) (hp' : p ∈ F) (hr : reg u p) :
      SmallLists p d e (short x f m u p) := by
    obtain ⟨D,G,hD,hG,hh⟩ := hcover _ hu' _ hp' hr
    exact ⟨D,G,hD,hG,fun g hg' => hh _ (ht _ p hp' g hg')⟩
  obtain ⟨code,hc,hc'⟩ := enc x
  have he := recorded spread hs hu hl reg _ hsmall code hc hc'
  exact packing hbig hB hs reg (fun u p => short x f m u p (actual p u)) hreg he
    (empirical_cost x f hb hk hm hg hx)

theorem encodable_of_table {ρ : Type} (tab : Finset ρ)
    (row : ℕ → Fin b → ρ) (f : Quiz b)
    (hr : ∀ u ∈ U, ∀ i, row u i ∈ tab)
    (he : ∀ u ∈ U, ∀ v ∈ U, ∀ i j, row u i = row v j →
      ∀ p ∈ F, ∀ g, f u p g i = f v p g j)
    (hc : 1000000 * ((tab.card))^K ≤ L) : Encodable U F f m K L := by
  intro x
  let W := Fintype.piFinset (fun _ : Fin K => tab)
  let data := fun u (j : Fin K) => row u (x u j)
  let code := fun u => if h : data u ∈ W then (W.equivFin ⟨data u,h⟩).val else 0
  have hmem (u : ℕ) (hu : u ∈ U) : data u ∈ W :=
    Fintype.mem_piFinset.mpr (fun _ => hr u hu _)
  have hbound : U.image code ⊆ range (#W) := by
    intro a ha
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
    rw [mem_range]
    unfold code
    rw [dite_eq_left (hmem u hu)]
    exact Fin.isLt _
  have hw : #W = ((tab.card))^K := by
    rw [show W = Fintype.piFinset (fun _ : Fin K => tab) from rfl,
      Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin]
  refine ⟨code,?_,?_⟩
  · have hn := card_le_card hbound
    rw [card_range,hw] at hn
    exact (Nat.mul_le_mul_left _ hn).trans hc
  · intro u hu v hv hh p hp g hg
    unfold code at hh
    rw [dite_eq_left (hmem u hu),dite_eq_left (hmem v hv)] at hh
    have heq : data u = data v := congrArg Subtype.val (W.equivFin.injective (Fin.ext hh))
    have htot : total (f u p g) (x u) = total (f v p g) (x v) :=
      sum_congr rfl fun j _ => he u hu v hv _ _ (congrFun heq j) p hp g
    unfold short at *
    rwa [← htot]

end

end Encoding
end Bounty

/-!
# From residue dispersion to the counting estimate

The forbidden slopes give disjoint hits. The short record stores four
entries for every sampled time, including the time itself. The theorem
`local_count` bounds the fraction of exceptional primes for one origin
from the precise local hypotheses `Dispersed` and `Ready`.
-/

namespace Bounty

open Finset ConvexPrimes Bands Bounty.Geometry Encoding Samples
namespace Paths

noncomputable section
open Classical

variable {q : ℕ → ℕ} {p J b i t H B : ℕ}

def Slope (q : ℕ → ℕ) (i t : ℕ) := gap q (i+t) - gap q i
def Height (q : ℕ → ℕ) (i t : ℕ) := q (i+t) - (q i + t*gap q i)

def point (q : ℕ → ℕ) (i p t : ℕ) : Pt (ZMod p) := (t,Height q i t)
def move (q : ℕ → ℕ) (i : ℕ) : Encoding.Action :=
  fun p t => (Slope q i t,point q i p t)

def residue (p : ℕ) (z : ℕ × ℕ) : Pt (ZMod p) := (z.1,z.2)

theorem inj_pool : Set.InjOn (residue p) ↑(pool p) := by
  intro a ha b hb he
  obtain ⟨ha₁,ha₂⟩ := mem_product.mp ha
  obtain ⟨hb₁,hb₂⟩ := mem_product.mp hb
  have hx : (a.1:ZMod p) = b.1 := (Prod.mk.inj he).1
  have hy : (a.2:ZMod p) = b.2 := (Prod.mk.inj he).2
  rw [ZMod.natCast_eq_natCast_iff] at hx hy
  exact Prod.ext (hx.eq_of_lt_of_lt (mem_range.mp ha₁) (mem_range.mp hb₁))
    (hy.eq_of_lt_of_lt (mem_range.mp ha₂) (mem_range.mp hb₂))

theorem slope_formula (h : Valid q) (i t : ℕ) :
    gap q (i+t) = gap q i + Slope q i t :=
  (Nat.add_sub_of_le (h.gap_mono (Nat.le_add_right _ _))).symm

theorem height_formula (h : Valid q) (i t : ℕ) :
    q (i+t) = q i + t*gap q i + Height q i t :=
  (Nat.add_sub_of_le (h.secant i t).1).symm

theorem height_le (h : Valid q) (i t : ℕ) : Height q i t ≤ t * Slope q i t := by
  have hu := (h.secant i t).2
  rw [slope_formula h i t,mul_add] at hu
  unfold Height
  omega

theorem slope_add (h : Valid q) (i t a : ℕ) :
    Slope q i (t+a) = Slope q i t + Slope q (i+t) a := by
  have he := slope_formula h (i+t) a
  rw [add_assoc,slope_formula h i (t+a),slope_formula h i t] at he
  omega

theorem height_add (h : Valid q) (i t a : ℕ) :
    Height q i (t+a) = Height q i t + a * Slope q i t + Height q (i+t) a := by
  have he := height_formula h (i+t) a
  rw [add_assoc,height_formula h i (t+a),height_formula h i t,slope_formula h i t] at he
  linarith

theorem shifted_hit (h : Valid q) (i u r p : ℕ) [Fact p.Prime] (l : Pt (ZMod p)) :
    On (point q i p (u+r)) l ↔ On (point q (i+u) p r) (act (move q i p u) l) := by
  unfold On point act move
  simp only [point,height_add h, Nat.cast_add,Nat.cast_mul]
  constructor <;> intro hq <;> linear_combination hq

theorem on_block [Fact p.Prime] (h : Valid q) {z : ℕ × ℕ} (t a : ℕ) (ha : a < J)
    (ht : On (point q i p (t+a)) (residue p z)) : BlockHit q p J i t z := by
  refine ⟨a,ha,?_⟩
  change (Height q i (t+a):ZMod p) + ((t+a:ℕ):ZMod p)*z.1 + z.2 = 0 at ht
  rw [height_formula h i (t+a)]
  push_cast at *
  linear_combination ht

def forbidden (p J H : ℕ) : Finset (ZMod p) :=
  (Icc 1 J ×ˢ range (H*J^2+1)).image (fun a => -(a.2:ZMod p)*(a.1:ZMod p)⁻¹)

theorem forbidden_card : #(forbidden p J H) ≤ J*(H*J^2+1) := by
  refine card_image_le.trans ?_
  rw [card_product,Nat.card_Icc,card_range,Nat.add_sub_cancel]

/-- The increments satisfy a one-sided bound out to the required radius. -/
def Calm (q : ℕ → ℕ) (i H W : ℕ) := ∀ a ≤ W, Slope q i a ≤ H*a

def Protected (q : ℕ → ℕ) (i p J H : ℕ) [Fact p.Prime] (M : ℕ → Prop) (l : Pt (ZMod p)) (t : ℕ) :=
  M t ∧ Safe (forbidden p J H) (point q i p) (fun u => (Slope q i u : ZMod p)) t l

theorem no_repeat [Fact p.Prime] (h : Valid q) (hj : J < p)
    {M : ℕ → Prop} (hm : ∀ t, M t → Calm q (i+t) H J)
    {l : Pt (ZMod p)} (ht : Protected q i p J H M l t)
    {a : ℕ} (ha : 0 < a) (haj : a ≤ J) :
    ¬ On (point q i p (t+a)) l := by
  intro hon
  have he := (shifted_hit h i t a p l).mp hon
  have ht' := ht.2.1
  have hn : (a:ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff a p).mp
    (Nat.not_dvd_of_pos_of_lt ha (haj.trans_lt hj))
  have hx : Height q (i+t) a ≤ H*J^2 := by
    calc
      _ ≤ _ := height_le h _ _
      _ ≤ J*(H*J) := Nat.mul_le_mul haj ((hm t ht.1 a haj).trans (Nat.mul_le_mul_left _ haj))
      _ = _ := by ring
  have hh : l.1 + Slope q i t = -(Height q (i+t) a:ZMod p)*(a:ZMod p)⁻¹ := by
    rw [← div_eq_mul_inv,eq_div_iff hn]
    simp only [On,act,move,point] at he ht'
    linear_combination he - ht'
  apply ht.2.2
  rw [hh]
  exact mem_image.mpr ⟨(a,Height q (i+t) a),mem_product.mpr
    ⟨mem_Icc.mpr ⟨ha,haj⟩,mem_range.mpr (Nat.lt_succ_of_le hx)⟩,rfl⟩

theorem protected_count [Fact p.Prime] (h : Valid q) (hj : J < p)
    {M : ℕ → Prop} (hm : ∀ t, M t → Calm q (i+t) H J)
    {z : ℕ × ℕ} (U : Finset ℕ) (hu : ∀ u ∈ U, J ≤ u ∧ u+b ≤ B) (r : Fin b) :
    #{u ∈ U | Protected q i p J H M (residue p z) (u+r.val)} * J ≤ trials q p B J i z := by
  let L := {u ∈ U | Protected q i p J H M (residue p z) (u+r.val)}
  have spaced {u v : ℕ} (hu' : u ∈ L) (hv' : v ∈ L) (hlt : u < v) : u+J < v := by
    by_contra! hle
    have hh := no_repeat h hj hm (mem_filter.mp hu').2 (by omega : 0 < v-u) (by omega)
    rw [show u+r.val+(v-u) = v+r.val by omega] at hh
    exact hh (mem_filter.mp hv').2.2.1
  have hcard : #(L ×ˢ range J) = #L * J := by rw [card_product,card_range]
  rw [← hcard]
  refine card_le_card_of_injOn (fun x => x.1 + r.val - x.2) ?_ ?_
  · rintro ⟨u,a⟩ hx
    obtain ⟨hl,ha⟩ := mem_product.mp hx
    have hU := hu u (mem_filter.mp hl).1
    have ha' := mem_range.mp ha
    change (u+r.val-a) ∈ _
    refine mem_filter.mpr ⟨mem_range.mpr (by omega),on_block h _ a ha' ?_⟩
    rw [Nat.sub_add_cancel (by omega : a ≤ u+r.val)]
    exact (mem_filter.mp hl).2.2.1
  · rintro ⟨u,a⟩ hx ⟨v,c⟩ hy he
    obtain ⟨hu',ha⟩ := mem_product.mp hx
    obtain ⟨hv',hc⟩ := mem_product.mp hy
    have hu₁ := hu u (mem_filter.mp hu').1
    have hv₁ := hu v (mem_filter.mp hv').1
    have ha' := mem_range.mp ha
    have hc' := mem_range.mp hc
    change u+r.val-a = v+r.val-c at he
    rcases lt_trichotomy u v with huv | rfl | hvu
    · have := spaced hu' hv' huv
      omega
    · have : a = c := by omega
      rw [this]
    · have := spaced hv' hu' hvu
      omega

def segment (q : ℕ → ℕ) (i b : ℕ) (p : ℕ) (r : Fin b) := point q i p r.val
def mark (q : ℕ → ℕ) (i b : ℕ) (p : ℕ) (r : Fin b) := (Slope q i r.val : ZMod p)
def allowed (b : ℕ) (M : ℕ → Prop) (u : ℕ) : Finset (Fin b) := {r | M (u+r.val)}

abbrev Family := ∀ p : ℕ, Finset (Pt (ZMod p))

def query (q : ℕ → ℕ) (i b J H : ℕ) (M : ℕ → Prop) (A : Family) : Quiz b :=
  fun u p g r =>
    if hp : p.Prime then
      let _ : Fact p.Prime := ⟨hp⟩
      if M (u+r.val) ∧ ∃ l ∈ A p, Safe (forbidden p J H) (segment q (i+u) b p)
        (mark q (i+u) b p) r (act g l) then 1 else 0
    else 0

theorem query_binary (q : ℕ → ℕ) (i b J H : ℕ) (M : ℕ → Prop) (A : Family)
    (u p : ℕ) (g : Move p) : Binary (query q i b J H M A u p g) := by
  intro r
  unfold query
  split
  · dsimp only
    split <;> decide
  · decide

theorem query_sum [Fact p.Prime] (q : ℕ → ℕ) (i b J H : ℕ) (M : ℕ → Prop)
    (A : Family) (u : ℕ) (g : Move p) :
    (∑ r, query q i b J H M A u p g r) =
    support (allowed b M u) (A p) g (segment q (i+u) b p) (mark q (i+u) b p)
      (forbidden p J H) := by
  unfold query support touched
  simp only [dite_eq_left (Fact.out : p.Prime),← card_filter]
  apply congrArg card
  ext r
  simp only [allowed,mem_filter,mem_univ,true_and]

theorem query_on [Fact p.Prime] (h : Valid q) (M : ℕ → Prop) (A : Family)
    (u : ℕ) (r : Fin b) :
    query q i b J H M A u p (move q i p u) r ≤
      ∑ l ∈ A p, if Protected q i p J H M l (u+r.val) then 1 else 0 := by
  unfold query
  rw [dite_eq_left (Fact.out : p.Prime)]
  dsimp only
  split
  · next he =>
      obtain ⟨hm,l,hl,hon,hs⟩ := he
      have hz : Protected q i p J H M l (u+r.val) := by
        refine ⟨hm,(shifted_hit h i u r.val p l).mpr hon,?_⟩
        dsimp only
        rw [slope_add h,Nat.cast_add,← add_assoc]
        exact hs
      rw [← card_filter]
      exact card_pos.mpr ⟨l,mem_filter.mpr ⟨hl,hz⟩⟩
  · exact Nat.zero_le _

def Missed (q : ℕ → ℕ) (i B J p : ℕ) (l : Pt (ZMod p)) : Prop :=
  ∃ z ∈ pool p, residue p z = l ∧ 2*p*trials q p B J i z < B*J

theorem one_miss [Fact p.Prime] (h : Valid q) (hj : J < p) (hj' : 0 < J)
    {M : ℕ → Prop} (hm : ∀ t, M t → Calm q (i+t) H J)
    {l : Pt (ZMod p)} (hd : Missed q i B J p l)
    (U : Finset ℕ) (hu : ∀ u ∈ U, J ≤ u ∧ u+b ≤ B) (r : Fin b) :
    2*p*(∑ u ∈ U, if Protected q i p J H M l (u+r.val) then 1 else 0) ≤ B := by
  obtain ⟨z,_,rfl,hz⟩ := hd
  rw [← card_filter]
  apply Nat.le_of_mul_le_mul_right _ hj'
  rw [Nat.mul_assoc]
  exact (Nat.mul_le_mul_left _ (protected_count h hj hm U hu r)).trans hz.le

theorem group_cost (h : Valid q) (hp : p.Prime) (hj : J < p) (hj' : 0 < J)
    {M : ℕ → Prop} (hm : ∀ t, M t → Calm q (i+t) H J)
    (A : Family) (hd : ∀ l ∈ A p, Missed q i B J p l)
    (U : Finset ℕ) (hu : ∀ u ∈ U, J ≤ u ∧ u+b ≤ B) (r : Fin b) :
    2 * (∑ u ∈ U, p * query q i b J H M A u p (move q i p u) r) ≤ B * #(A p) := by
  let _ : Fact p.Prime := ⟨hp⟩
  rw [← mul_sum,← mul_assoc]
  refine (Nat.mul_le_mul_left _ (sum_le_sum fun u (_hu : u ∈ U) => query_on h M A u r)).trans ?_
  rw [sum_comm,mul_sum,mul_comm B,← smul_eq_mul (#(A p)) B,← sum_const]
  exact sum_le_sum fun l hl => one_miss h hj hj' hm (hd l hl) U hu r

theorem total_cost (h : Valid q) {F : Finset ℕ} {m : ℕ}
    (hp : ∀ p ∈ F, p.Prime ∧ J < p) (hj : 0 < J)
    {M : ℕ → Prop} (hm : ∀ t, M t → Calm q (i+t) H J)
    (A : Family) (hd : ∀ p ∈ F, ∀ l ∈ A p, Missed q i B J p l) (ha : ∀ p ∈ F, #(A p) = m)
    (U : Finset ℕ) (hu : ∀ u ∈ U, J ≤ u ∧ u+b ≤ B) :
    2*(∑ u ∈ U, ∑ r, charge F (query q i b J H M A) (move q i) u r) ≤ B*b*m*#F := by
  unfold charge
  rw [sum_comm,mul_sum]
  have hh (r : Fin b) :
      2*(∑ u ∈ U, ∑ p ∈ F, p * query q i b J H M A u p (move q i p u) r) ≤ #F*(B*m) := by
    rw [sum_comm,mul_sum,← smul_eq_mul,← sum_const]
    refine sum_le_sum fun p h' => ?_
    exact (group_cost h (hp p h').1 (hp p h').2 hj hm A (hd p h') U hu r).trans_eq
      (by rw [ha p h'])
  refine (sum_le_sum (fun r _ => hh r)).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  ring

/-- For a fixed origin and prime, retain 99 percent of the short
times with a cap on all plane atoms. -/
def Regular (q : ℕ → ℕ) (i b W : ℕ) (M : ℕ → Prop) (u p : ℕ) :=
  ∃ I ⊆ allowed b M u, 99*b ≤ 100*#I ∧
    ∀ x, p^2 * #{r ∈ I | segment q (i+u) b p r = x} ≤ b*W

theorem list_bound (p W r R d e : ℕ)
    (hp : p.Prime) (hb : 0 < b) (hr : 4*R ≤ r^2) (hw : 100*(100*r)*W ≤ p)
    (hD : 100*r*(p*(10000*W + 100*(J*(H*J^2+1)))) ≤ d*R)
    (hG : 2*R*(100*r*(p*(10000*W + 100*(J*(H*J^2+1))))) ≤ e*r^2)
    (hR : 0 < R) (hr' : 0 < r)
    (M : ℕ → Prop) (A : Family) (ha : #(A p) = 100*r) (u : ℕ)
    (hreg : Regular q i b W M u p) :
    SmallLists p d e (full (query q i b J H M A) (100*r) u p) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨I,hi,hm,hc⟩ := hreg
  let cap := b*W / p^2
  have hpp := hp.pos
  have hc' : Trimmed I (segment q (i+u) b p) cap := by
    intro x
    apply (Nat.le_div_iff_mul_le (by positivity : 0 < p^2)).mpr
    rw [mul_comm]
    refine le_trans (le_of_eq ?_) (hc x)
    congr 2
    exact filter_congr_decidable _ _ _
  have hcap : p^2 * cap ≤ b*W := Nat.mul_div_le _ _
  have hi' : #I ≤ b := by simpa using I.card_le_univ
  have hh : 100*#(A p)*p*cap ≤ b := by
    rw [ha]
    apply Nat.le_of_mul_le_mul_left _ hp.pos
    calc
      _ = 100*(100*r)*(p^2*cap) := by ring
      _ ≤ 100*(100*r)*(b*W) := Nat.mul_le_mul_left _ hcap
      _ ≤ _ := by linarith only [Nat.mul_le_mul_left b hw]
  have hf := local_cover I (allowed b M u) (segment q (i+u) b p) (mark q (i+u) b p)
    (forbidden p J H) (A p) b cap W r R hb hi' hm hi hc'
    (by rw [ZMod.card]; exact hcap) ha (by rw [ZMod.card];exact hh) hr
  rw [ZMod.card,ha] at hf
  obtain ⟨D,G,h₁,h₂,hh'⟩ := hf
  have haux := Nat.mul_le_mul_left (100*r) (Nat.mul_le_mul_left p
    (Nat.add_le_add_left (Nat.mul_le_mul_left 100 (forbidden_card (p := p) (J := J) (H := H)))
      (10000*W)))
  refine ⟨D,G,Nat.le_of_mul_le_mul_right (h₁.trans (haux.trans hD)) hR,
    Nat.le_of_mul_le_mul_right (h₂.trans ((Nat.mul_le_mul_left _ haux).trans hG))
      (by positivity),?_⟩
  intro g ht
  unfold full at ht
  rw [query_sum] at ht
  exact hh' g ht

abbrev Item (b : ℕ) := Fin b × ℕ × ℕ × Bool

def item (q : ℕ → ℕ) (i b : ℕ) (M : ℕ → Prop) (u : ℕ) (r : Fin b) : Item b :=
  (r,Height q (i+u) r.val,Slope q (i+u) r.val,decide (M (u+r.val)))

def table (b H : ℕ) : Finset (Item b) :=
  univ ×ˢ (range (H*b^2+1) ×ˢ (range (H*b+1) ×ˢ univ))

def lengthBound (b H : ℕ) := b*((H*b^2+1)*((H*b+1)*2))

theorem item_mem (h : Valid q) (u : ℕ) (M : ℕ → Prop) (r : Fin b)
    (hu : Calm q (i+u) H b) : item q i b M u r ∈ table b H := by
  have hv : Slope q (i+u) r.val ≤ H*b :=
    (hu _ r.isLt.le).trans (Nat.mul_le_mul_left _ r.isLt.le)
  have hz : Height q (i+u) r.val ≤ H*b^2 :=
    (height_le h _ _).trans ((Nat.mul_le_mul r.isLt.le hv).trans_eq (by ring))
  exact mem_product.mpr ⟨mem_univ _,mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hz),
    mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hv),mem_univ _⟩⟩⟩

theorem item_determines {u v : ℕ} {r t : Fin b} {M : ℕ → Prop}
    (he : item q i b M u r = item q i b M v t) (p J H : ℕ) (A : Family) (g : Move p) :
    query q i b J H M A u p g r = query q i b J H M A v p g t := by
  simp only [item,Prod.mk.injEq] at he
  obtain ⟨rfl,hh,hs,hc⟩ := he
  have hm : M (u+r.val) ↔ M (v+r.val) := by
    rw [← decide_eq_true_iff (p := M (u+r.val)),← decide_eq_true_iff (p := M (v+r.val)), hc]
  unfold query
  by_cases hp : p.Prime
  · simp only [dite_eq_left hp,Safe,segment,mark,point,hh,hs,hm]
    congr 1
  · simp [hp]

theorem query_encodable (h : Valid q) {U F : Finset ℕ} {K L m : ℕ}
    (M : ℕ → Prop) (A : Family) (hu : ∀ u ∈ U, Calm q (i+u) H b)
    (hl : 1000000*(lengthBound b H)^K ≤ L) :
    Encoding.Encodable U F (query q i b J H M A) m K L := by
  refine encodable_of_table (table b H) (item q i b M) _
    (fun u hh r => item_mem h u M r (hu u hh))
    (fun u _ v _ r t he p _ g => item_determines he p J H A g) ?_
  simpa only [table,card_product,card_univ,card_range,Fintype.card_fin,Fintype.card_bool,
    lengthBound] using hl

structure Plan where
  band : Finset ℕ
  Y : ℕ
  B : ℕ
  b : ℕ
  J : ℕ
  K : ℕ
  r : ℕ
  W : ℕ
  R : ℕ
  L : ℕ
  d : ℕ
  e : ℕ

structure Ready (P : Plan) (H : ℕ) : Prop where
  posB : 0 < P.B
  posb : 0 < P.b
  posJ : 0 < P.J
  posK : 0 < P.K
  posr : 0 < P.r
  posR : 0 < P.R
  posL : 0 < P.L
  numbers : ∀ p ∈ P.band, p.Prime ∧ P.J < p ∧ p ≤ P.Y
  many : 4*P.R ≤ P.r^2
  overlap : ∀ p ∈ P.band, 100*(100*P.r)*P.W ≤ p
  slopes : ∀ p ∈ P.band, 100*P.r*(p*(10000*P.W+100*(P.J*(H*P.J^2+1)))) ≤ P.d*P.R
  planes : ∀ p ∈ P.band,
    2*P.R*(100*P.r*(p*(10000*P.W+100*(P.J*(H*P.J^2+1))))) ≤ P.e*P.r^2
  light : ∀ p ∈ P.band, 1+(100*(P.r:ℝ)) ≤ (p:ℝ)^(92/100:ℝ)
  sample : 100*(P.Y:ℝ)^4 ≤ Real.exp (P.K*(100*P.r:ℝ)/(40*P.Y))
  coding : 1000000 * (lengthBound P.b H)^P.K ≤ P.L

def Dispersed (q : ℕ → ℕ) (i H : ℕ) (P : Plan) : Prop :=
  ∃ (U : Finset ℕ) (M : ℕ → Prop),
    (Finset.card U) ≤ P.B ∧ 99*P.B ≤ 100*#U ∧
    (∀ u ∈ U, P.J ≤ u ∧ u+P.b ≤ P.B) ∧
    (∀ u ∈ U, Calm q (i+u) H P.b) ∧
    (∀ t, M t → Calm q (i+t) H P.J) ∧
    1000000 * pairs U P.band (fun u p => ¬Regular q i P.b P.W M u p) ≤ P.B*#P.band ∧
    Spread U P.band (move q i) P.B P.L P.d P.e

theorem missed_few (h : Valid q) {P : Plan} (ok : Ready P H) (dis : Dispersed q i H P)
    {F : Finset ℕ} (hs : F ⊆ P.band) (A : Family)
    (ha : ∀ p ∈ F, #(A p) = 100*P.r) (hd : ∀ p ∈ F, ∀ l ∈ A p, Missed q i P.B P.J p l) :
    1000 * #F ≤ #P.band := by
  obtain ⟨U,M,hu,hbig,hU,hc,hm,hreg,hsp⟩ := dis
  have hp (p : ℕ) (h' : p ∈ F) := ok.numbers p (hs h')
  have hr : 0 < 100*P.r := Nat.mul_pos (by decide) ok.posr
  have hx : 100*(P.Y:ℝ)^4 ≤ Real.exp (P.K*((↑(100*P.r)):ℝ)/(40*P.Y)) := by
    push_cast
    exact ok.sample
  refine two_scales (query q i P.b P.J H M A) (Regular q i P.b P.W M)
    hs hu hbig ok.posB ok.posb ok.posK hr ok.posL
    (fun p hh => ⟨(hp p hh).1.pos,(hp p hh).2.2⟩)
    (fun u p _ g => query_binary _ _ _ _ _ _ _ u p g) hx
    (total_cost h (fun p hh => ⟨(hp p hh).1,(hp p hh).2.1⟩) ok.posJ hm A hd ha U hU)
    hreg ?_ hsp (query_encodable h M A hc ok.coding)
  intro u _ p hh
  exact list_bound p _ _ _ _ _ (hp _ hh).1 ok.posb ok.many (ok.overlap _ (hs hh))
    (ok.slopes _ (hs hh)) (ok.planes _ (hs hh)) ok.posR ok.posr M A (ha _ hh) u

theorem local_count (h : Valid q) {P : Plan} (ok : Ready P H) {n : ℕ} (i : Fin n)
    (hi : i.val+P.B+P.J ≤ n) (dis : Dispersed q (Bounty.Cycle.index i) H P) :
    1000 * #{p ∈ P.band | ¬ Few q P.B P.J p i} ≤ #P.band := by
  let F := {p ∈ P.band | ¬ Few q P.B P.J p i}
  let o := Bounty.Cycle.index i
  have hex (p : ℕ) (hp : p ∈ F) : ∃ a : Finset (Pt (ZMod p)),
      (Finset.card a) = 100*P.r ∧ ∀ l ∈ a, Missed q o P.B P.J p l := by
    · obtain ⟨hp',hf⟩ := mem_filter.mp hp
      have hne : 100*P.r ≤ #(poor q p P.B P.J i) := by
        by_contra! hlt
        apply hf
        unfold Few
        refine le_trans ?_ (ok.light p hp')
        exact add_le_add le_rfl (by exact_mod_cast hlt.le)
      obtain ⟨T,hT,ht⟩ := exists_subset_card_eq hne
      have hs : T ⊆ pool p := hT.trans (filter_subset _ _)
      refine ⟨T.image (residue p),?_,?_⟩
      · rw [card_image_iff.mpr (inj_pool.mono (Finset.coe_subset.mpr hs))]
        exact ht
      · intro l hl
        obtain ⟨z,hz,rfl⟩ := mem_image.mp hl
        have hno := (mem_filter.mp (hT hz)).2
        exact ⟨z,hs hz,rfl,lt_of_not_ge fun he => hno ⟨hi,he⟩⟩
  choose! A hA hB using hex
  exact missed_few h ok dis (filter_subset _ _) A hA hB

end

end Paths
end Bounty

/-!
# Controlling the origins on both intervals

We prove the one-sided maximal inequality, discard large drift and
boundary origins, and deduce the local dispersion conditions from two
estimates for residue lists. The short estimate is needed only on the
retained points.
-/

namespace Bounty

open Finset ConvexPrimes Bands Bounty.Cycle Paths
namespace Intervals

noncomputable section
open Classical

variable {q : ℕ → ℕ} {n C h B : ℕ}

/-- A one-sided sum of translated differences, cut off before the end. -/
theorem shift_sum (f : ℕ → ℕ) (hf : Monotone f) (n h : ℕ) :
    (∑ i ∈ range (n-h), (f (i+h) - f i)) ≤ h*f n := by
  by_cases hh : h ≤ n
  · have h₁ := sum_range_add f h (n-h)
    have h₂ := sum_range_add f (n-h) h
    rw [Nat.add_sub_of_le hh] at h₁
    rw [Nat.sub_add_cancel hh] at h₂
    have hs : ∑ i ∈ range (n-h), (f (i+h) - f i) + ∑ i ∈ range (n-h), f i =
        ∑ i ∈ range (n-h), f (h+i) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [Nat.sub_add_cancel (hf (Nat.le_add_right _ _)),add_comm i h]
    have hu : ∑ i ∈ range h, f (n-h+i) ≤ h*f n := by
      apply le_trans (sum_le_sum (g := fun _ => f n) (fun i hi => hf (by
        have := mem_range.mp hi
        omega)))
      simp
    omega
  · simp [Nat.sub_eq_zero_of_le (le_of_not_ge hh)]

theorem large_drift (h : Valid q) (hc : 0 < C) (hb : 0 < B) (hd : gap q (n+n) ≤ C*n) :
    1000 * #{i ∈ range (n-4*B) | 4000*C*B < Slope q (n+i) (4*B)} ≤ n := by
  let X := {i ∈ range (n-4*B) | 4000*C*B < Slope q (n+i) (4*B)}
  have hs : ∑ i ∈ range (n-4*B), Slope q (n+i) (4*B) ≤ (4*B)*(C*n) := by
    have hf : Monotone (fun i => gap q (n+i)) :=
      h.gap_mono.comp (fun _ _ h' => Nat.add_le_add_left h' _)
    have he := (shift_sum _ hf n (4*B)).trans (Nat.mul_le_mul_left _ hd)
    simpa only [Slope,add_assoc] using he
  have hr : #X * (4000*C*B) ≤ (4*B)*(C*n) := by
    rw [← smul_eq_mul,← sum_const]
    refine (sum_le_sum fun i hi => ((mem_filter.mp hi).2.le :
      4000*C*B ≤ Slope q (n+i) (4*B))).trans ?_
    exact (sum_le_sum_of_subset (filter_subset _ _)).trans hs
  change 1000 * #X ≤ _
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 4*C*B by positivity)
  linarith

def BadOrigin (q : ℕ → ℕ) (B C : ℕ) (a : Fin n) : Prop :=
  ¬(a.val+4*B < n ∧ Slope q (index a) (4*B) ≤ 4000*C*B)

theorem bad_origins (h : Valid q) (hc : 0 < C) (hb : 0 < B) (hd : gap q (n+n) ≤ C*n)
    (hn : 4000*B ≤ n) :
    1000 * #{a ∈ (univ : Finset (Fin n)) | BadOrigin q B C a} ≤ 2*n := by
  let X := {i ∈ range (n-4*B) | 4000*C*B < Slope q (n+i) (4*B)}
  let R := Ico (n-4*B) n
  have hb' : #{a ∈ (univ : Finset (Fin n)) | BadOrigin q B C a} ≤ #(X ∪ R) := by
    refine card_le_card_of_injOn Fin.val ?_ (fun _ _ _ _ he => Fin.ext he)
    intro a ha
    have hv := (mem_filter.mp ha).2
    unfold BadOrigin index at hv
    by_cases he : a.val+4*B < n
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (by omega),lt_of_not_ge
        (fun hm => hv ⟨he,hm⟩)⟩)
    · exact mem_union_right _ (mem_Ico.mpr ⟨by omega,a.isLt⟩)
  have hsum := hb'.trans (card_union_le _ _)
  have hr : #R ≤ 4*B := by unfold R; rw [Nat.card_Ico]; omega
  have hl : 1000*#X ≤ n := large_drift h hc hb hd
  omega

/-- There is no limiting argument here. This is a finite double count. -/
theorem count (h : Valid q) (hc : 0 < C) (hd : gap q (n+n) ≤ C*n)
    {P : Plan} {H : ℕ} (ok : Ready P H) (hn : 4000*P.B ≤ n) (hj : P.J ≤ P.B)
    (local_statement : ∀ a : Fin n, a.val+4*P.B < n →
      Slope q (index a) (4*P.B) ≤ 4000*C*P.B → Dispersed q (index a) H P) :
    200 * (∑ p ∈ P.band, failures q n P.B P.J p) ≤ n * #P.band := by
  let f := fun a : Fin n => #{p ∈ P.band | ¬ Few q P.B P.J p a}
  have hs : ∑ p ∈ P.band, failures q n P.B P.J p = ∑ a, f a := by
    simp only [f,failures,card_filter]
    rw [sum_comm]
  have he (a : Fin n) :
      1000*f a ≤ #P.band + if BadOrigin q P.B C a then 1000*#P.band else 0 := by
    split
    · exact (Nat.mul_le_mul_left _ (card_filter_le _ _)).trans (Nat.le_add_left _ _)
    · next hx =>
        obtain ⟨ha,hm⟩ := not_not.mp hx
        rw [add_zero]
        exact local_count h ok a (by omega) (local_statement a ha hm)
  have hh := sum_le_sum (s := univ) fun a _ => he a
  rw [← mul_sum,sum_add_distrib,← sum_filter,sum_const,sum_const,card_univ,Fintype.card_fin,
    smul_eq_mul,smul_eq_mul] at hh
  rw [hs]
  have hu := Nat.mul_le_mul_right (#P.band) (bad_origins h hc ok.posB hd hn)
  linarith [Nat.zero_le (n * #P.band)]

/-- A one-sided maximal inequality for monotone sequences. -/
theorem maximal (f : ℕ → ℕ) (hf : Monotone f) (bad : ℕ → Prop)
    (c W : ℕ) (hbad : ∀ t, bad t → ∃ h, 0 < h ∧ h ≤ W ∧ f t + c*h ≤ f (t+h))
    (N i : ℕ) :
    f i + (∑ k ∈ range N, if bad (i+k) then c else 0) ≤ f (i+N+W) := by
  induction N using Nat.strong_induction_on generalizing i with
  | ind N ih =>
    by_cases hN : N = 0
    · subst N
      simpa using hf (Nat.le_add_right i W)
    have split_at (m : ℕ) (hm : 0 < m) (hm' : m ≤ N)
        (he : f i + (∑ k ∈ range m, if bad (i+k) then c else 0) ≤ f (i+m)) :
        f i + (∑ k ∈ range N, if bad (i+k) then c else 0) ≤ f (i+N+W) := by
      have hh := ih (N-m) (by omega) (i+m)
      rw [show i+m+(N-m)+W = i+N+W by omega] at hh
      have ha := sum_range_add (fun k => if bad (i+k) then c else 0) m (N-m)
      rw [Nat.add_sub_of_le hm'] at ha
      simp only [← Nat.add_assoc] at ha
      omega
    by_cases hi : bad i
    · obtain ⟨m,hm,hw,he⟩ := hbad i hi
      have part (r : ℕ) : (∑ k ∈ range r, if bad (i+k) then c else 0) ≤ c*r := by
        refine (sum_le_sum (g := fun _ => c) fun k _ => ?_).trans_eq ?_
        · split <;> omega
        · rw [sum_const,smul_eq_mul,card_range,mul_comm]
      by_cases hm' : m ≤ N
      · exact split_at m hm hm' ((Nat.add_le_add_left (part m) _).trans he)
      · have hs := hf (show i+m ≤ i+N+W by omega)
        have ha := (part N).trans (Nat.mul_le_mul_left c (le_of_not_ge hm'))
        omega
    · apply split_at 1 (by omega) (by omega)
      simpa [hi] using hf (Nat.le_succ i)

def limit (C : ℕ) := 10^12*(4000*C)
def mask (q : ℕ → ℕ) (o C B t : ℕ) := Calm q (o+t) (limit C) (2*B)
def discarded (q : ℕ → ℕ) (o C B : ℕ) :=
  {t ∈ range (2*B) | ¬mask q o C B t}

theorem mask_bound (h : Valid q) (hc : 0 < C) {o : ℕ}
    (hs : Slope q o (4*B) ≤ 4000*C*B) :
    10^12 * #(discarded q o C B) ≤ B := by
  let f := fun t => gap q (o+t)
  let bad := fun t => ¬mask q o C B t
  have hf : Monotone f := h.gap_mono.comp (fun _ _ h' => Nat.add_le_add_left h' _)
  have hb (t : ℕ) (ht : bad t) : ∃ r, 0 < r ∧ r ≤ 2*B ∧ f t + limit C*r ≤ f (t+r) := by
    unfold bad mask Calm at ht
    push Not at ht
    obtain ⟨r,hr,hbad⟩ := ht
    have hpos : 0 < r := by
      by_contra! ha
      have hz : r = 0 := by omega
      simp [hz,Slope] at hbad
    refine ⟨r,hpos,hr,?_⟩
    unfold f
    rw [← add_assoc,slope_formula h (o+t) r]
    exact Nat.add_le_add_left hbad.le _
  have hm := maximal f hf bad (limit C) (2*B) hb (2*B) 0
  simp only [zero_add] at hm
  have he : (∑ x ∈ range (2*B), if bad x then limit C else 0) = #(discarded q o C B)*limit C := by
    unfold discarded
    rw [card_filter,sum_mul]
    refine sum_congr rfl fun x _ => ?_
    unfold bad
    split <;> simp only [one_mul,zero_mul]
  rw [he] at hm
  change gap q (o+0) + #(discarded q o C B) * limit C ≤ gap q (o+(2*B+2*B)) at hm
  rw [Nat.add_zero, show 2*B+2*B = 4*B by omega,slope_formula h o (4*B)] at hm
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 4000*C by positivity)
  unfold limit at hm
  linarith

def centers (q : ℕ → ℕ) (o C : ℕ) (P : Plan) :=
  {u ∈ range P.B | P.J ≤ u ∧ u+P.b ≤ P.B ∧ mask q o C P.B u}

theorem centers_bounds {o : ℕ} {P : Plan} (hh : 1000 * (P.J+P.b) ≤ P.B)
    (hd : 10^12 * #(discarded q o C P.B) ≤ P.B) :
    #(centers q o C P) ≤ P.B ∧ 99*P.B ≤ 100*#(centers q o C P) := by
  constructor
  · exact (card_filter_le _ _).trans (card_range _).le
  · have hsub : range P.B ⊆ centers q o C P ∪ (range P.J ∪ Ico (P.B-P.b) P.B ∪
        discarded q o C P.B) := by
      intro u hu
      have hlt := mem_range.mp hu
      by_cases h₁ : u < P.J
      · exact mem_union_right _ (mem_union_left _ (mem_union_left _ (mem_range.mpr h₁)))
      by_cases h₂ : P.B < u+P.b
      · exact mem_union_right _ (mem_union_left _ (mem_union_right _ (mem_Ico.mpr ⟨by omega,hlt⟩)))
      by_cases h₃ : mask q o C P.B u
      · exact mem_union_left _ (mem_filter.mpr ⟨hu,by omega,by omega,h₃⟩)
      · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr
          ⟨mem_range.mpr (by omega),h₃⟩))
    have hl := (card_le_card hsub).trans (card_union_le _ _)
    have hh₁ := card_union_le (range P.J) (Ico (P.B-P.b) P.B)
    have hh₂ := card_union_le (range P.J ∪ Ico (P.B-P.b) P.B) (discarded q o C P.B)
    rw [card_range,Nat.card_Ico] at hh₁
    rw [card_range] at hl
    omega

theorem missing_sum {o : ℕ} {P : Plan} :
    ∑ u ∈ centers q o C P, #{r ∈ (univ : Finset (Fin P.b)) | ¬mask q o C P.B (u+r.val)}
      ≤ P.b * #(discarded q o C P.B) := by
  simp only [card_filter]
  rw [sum_comm]
  have he : P.b * #(discarded q o C P.B) = ∑ _ : Fin P.b, #(discarded q o C P.B) := by simp
  rw [he]
  refine sum_le_sum fun r _ => ?_
  rw [← card_filter]
  unfold discarded
  refine card_le_card_of_injOn (fun u => u + r.val) ?_ (fun _ _ _ _ he => Nat.add_right_cancel he)
  intro u hu
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hu
  have h₃ := mem_range.mp (mem_filter.mp h₁).1
  have h₄ := (mem_filter.mp h₁).2.2.1
  exact mem_filter.mpr ⟨mem_range.mpr (show u+r.val < 2*P.B by omega),h₂⟩

/-- Large atoms and the times lying above them. -/
def fiber (q : ℕ → ℕ) (o : ℕ) (P : Plan) (p u : ℕ) (z : Bounty.Geometry.Pt (ZMod p)) :=
  {r ∈ allowed P.b (mask q o C P.B) u | segment q (o+u) P.b p r = z}

def thick (q : ℕ → ℕ) (o C : ℕ) (P : Plan) (u p : ℕ) :=
  {z ∈ (allowed P.b (mask q o C P.B) u).image (segment q (o+u) P.b p) |
    P.b*P.W < p^2 * #(fiber (C := C) q o P p u z)}

def costAt (q : ℕ → ℕ) (o C : ℕ) (P : Plan) (u p : ℕ)
    (G : Finset (Bounty.Geometry.Pt (ZMod p))) :=
  #{r ∈ allowed P.b (mask q o C P.B) u | segment q (o+u) P.b p r ∈ G}

theorem thick_card (q : ℕ → ℕ) (o C : ℕ) (P : Plan) (u p : ℕ) (hb : 0 < P.b) :
    #(thick q o C P u p)*P.W ≤ p^2 := by
  let a := allowed P.b (mask q o C P.B) u
  let z := segment q (o+u) P.b p
  let T := thick q o C P u p
  have hl : #T * (P.b*P.W) ≤ p^2*P.b := by
    rw [← smul_eq_mul,← sum_const]
    calc
      _ ≤ ∑ x ∈ T, p^2 * #{r ∈ a | z r = x} := by
        refine sum_le_sum fun x hx => ?_
        exact (mem_filter.mp hx).2.le
      _ ≤ _ := by
        rw [← mul_sum, sum_card_fiberwise_eq_card_filter]
        exact Nat.mul_le_mul_left _ ((card_filter_le _ _).trans (by simpa using a.card_le_univ))
  apply Nat.le_of_mul_le_mul_right _ hb
  change #T * P.W * P.b ≤ _
  linarith

def missing (q : ℕ → ℕ) (o C : ℕ) (P : Plan) (u : ℕ) :=
  #{r ∈ (univ : Finset (Fin P.b)) | ¬mask q o C P.B (u+r.val)}

theorem regular_at (q : ℕ → ℕ) (o C : ℕ) (P : Plan) (u p : ℕ)
    (hc : 100*(costAt q o C P u p (thick q o C P u p) + missing q o C P u) ≤ P.b) :
    Regular q o P.b P.W (mask q o C P.B) u p := by
  let a := allowed P.b (mask q o C P.B) u
  let z := segment q (o+u) P.b p
  let T := thick q o C P u p
  let I := {r ∈ a | z r ∉ T}
  have he : #a + missing q o C P u = P.b := by
    have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin P.b)))
      (fun r => mask q o C P.B (u+r.val))
    rw [card_univ,Fintype.card_fin] at h
    exact h
  have hI : costAt q o C P u p T + #I = #a :=
    card_filter_add_card_filter_not (s := a) (fun r => z r ∈ T)
  refine ⟨I,filter_subset _ _,by unfold T at hI; omega,fun x => ?_⟩
  by_cases hh : x ∈ T
  · have hz : {r ∈ I | z r = x} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro r hr
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hr
      exact (mem_filter.mp h₁).2 (by rwa [h₂])
    change p^2 * #{r ∈ I | z r = x} ≤ _
    simp [hz]
  · have hsub : {r ∈ I | z r = x} ⊆ fiber (C := C) q o P p u x := by
      intro r hr
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hr
      exact mem_filter.mpr ⟨(mem_filter.mp h₁).1,h₂⟩
    refine (Nat.mul_le_mul_left _ (card_le_card hsub)).trans ?_
    by_contra! hbad
    have hn : 0 < #(fiber (C := C) q o P p u x) := by
      by_contra! h
      rw [Nat.eq_zero_of_le_zero h,mul_zero] at hbad
      omega
    obtain ⟨r,hr⟩ := card_pos.mp hn
    apply hh
    exact mem_filter.mpr ⟨mem_image.mpr ⟨r,mem_filter.mp hr⟩,hbad⟩

def Short (q : ℕ → ℕ) (o C : ℕ) (P : Plan) :=
  ∀ u ∈ centers q o C P, ∀ G : ∀ p : ℕ, Finset (Bounty.Geometry.Pt (ZMod p)),
    (∀ p ∈ P.band, #(G p)*P.W ≤ p^2) →
    10^9 * (∑ p ∈ P.band, costAt q o C P u p (G p)) ≤ P.b*#P.band

theorem regular_count (q : ℕ → ℕ) (o C : ℕ) (P : Plan)
    (hb : 0 < P.b) (hd : 10^12 * #(discarded q o C P.B) ≤ P.B)
    (hu : #(centers q o C P) ≤ P.B) (hshort : Short q o C P) :
    1000000 * Encoding.pairs (centers q o C P) P.band
      (fun u p => ¬Regular q o P.b P.W (mask q o C P.B) u p) ≤ P.B*#P.band := by
  let T := fun u p => costAt q o C P u p (thick q o C P u p)
  let U := centers q o C P
  have hc (u : ℕ) (p : ℕ) :
      P.b * (if ¬Regular q o P.b P.W (mask q o C P.B) u p then 1 else 0) ≤
      100*(T u p + missing q o C P u) := by
    split
    · next he => rw [mul_one]; exact (lt_of_not_ge (mt (regular_at q o C P u p) he)).le
    · simp
  have hsum := sum_le_sum (s := U) fun u _ =>
    sum_le_sum (s := P.band) fun p _ => hc u p
  simp only [← mul_sum, sum_add_distrib,sum_const,smul_eq_mul] at hsum
  have ht : 10^9 * (∑ u ∈ U, ∑ p ∈ P.band, T u p) ≤ P.B * (P.b*#P.band) := by
    rw [mul_sum]
    calc
      _ ≤ ∑ _ ∈ U, P.b*#P.band := sum_le_sum fun u hu' =>
        hshort u hu' (thick q o C P u) (fun _ _ => thick_card _ _ _ _ _ _ hb)
      _ ≤ _ := by rw [sum_const,smul_eq_mul];exact Nat.mul_le_mul_right _ hu
  have hm : 10^12 * (∑ u ∈ U, missing q o C P u) ≤ P.b*P.B := by
    refine (Nat.mul_le_mul_left _ (missing_sum (q := q) (o := o) (C := C) (P := P))).trans ?_
    linarith only [Nat.mul_le_mul_left P.b hd]
  apply Nat.le_of_mul_le_mul_left _ hb
  unfold Encoding.pairs
  unfold U at *
  linarith only [hsum,ht,Nat.mul_le_mul_left (#P.band) hm,Nat.zero_le (P.b*P.B*#P.band)]

def Long (q : ℕ → ℕ) (o C : ℕ) (P : Plan) :=
  Encoding.Spread (centers q o C P) P.band (move q o) P.B P.L P.d P.e

theorem from_bounds (h : Valid q) (hc : 0 < C) {o : ℕ} {P : Plan}
    (ok : Ready P (limit C)) (hh : 1000*(P.J+P.b) ≤ P.B)
    (hs : Slope q o (4*P.B) ≤ 4000*C*P.B)
    (hshort : Short q o C P) (hlong : Long q o C P) :
    Dispersed q o (limit C) P := by
  have hd := mask_bound h hc hs
  obtain ⟨hu,hbig⟩ := centers_bounds (P := P) hh hd
  refine ⟨centers q o C P,mask q o C P.B,hu,hbig,?_,?_,?_,
    regular_count q o C P ok.posb hd hu hshort,hlong⟩
  · intro u hx
    exact ⟨(mem_filter.mp hx).2.1,(mem_filter.mp hx).2.2.1⟩
  · intro u hx a ha
    exact (mem_filter.mp hx).2.2.2 a (by omega)
  · intro t ht a ha
    exact ht a (by omega)

end

end Intervals
end Bounty

/-!
# Choosing all sample, list and record sizes

Each requirement in Ready holds with the explicit natural numbers in
plan. The theorem target_of_lists now uses only the two list bounds
on an interior interval.
-/

namespace Bounty

open Finset Filter ConvexPrimes Bounty.Cycle Bands Scales Paths Intervals
namespace Sizes

noncomputable section
open Classical

def tiny (j : ℕ) := 2^(j/10)
def b (j : ℕ) := 2^tiny j
def trials (j : ℕ) := 2^(9*j+j/20)
def r (j : ℕ) := 2^(91*j)
def W (j : ℕ) := 2^(2*j)
def R (j : ℕ) := 2^(136*j)
def budget (j : ℕ) := 2^(9*j+j/4)
def L (j : ℕ) := 2^budget j
def d (j : ℕ) := 100*2^(89*j)
def e (j : ℕ) := 200*2^(179*j)

def plan (j : ℕ) : Plan :=
  ⟨S j,Y j,B j,b j,J j,trials j,r j,W j,R j,L j,d j,e j⟩

variable {j p C : ℕ}

theorem grows (hj : 1200 ≤ j) : 10000*j ≤ 2^(j/20) := by
  have := j_dom (show 60 ≤ j/20 by omega)
  omega

theorem tiny_large (hj : 1200 ≤ j) : j ≤ tiny j := by
  have ht := (grows hj).trans (Nat.pow_le_pow_right (by decide : 0 < 2)
    (by omega : j/20 ≤ j/10))
  unfold tiny
  omega

theorem sizes (hj : 1200 ≤ j) :
    1000*(J j+b j) ≤ B j ∧ 4000*B j ≤ start j := by
  have hD : 10000*j ≤ D j :=
    (grows hj).trans (Nat.pow_le_pow_right (by decide) (by omega : j/20 ≤ 10*j))
  have ht : 2*tiny j ≤ D j := by
    unfold tiny D
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h₂ : 2048*b j ≤ B j := by
    rw [show 2048 = 2^11 by norm_num,b,B,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h₃ : 2048*J j ≤ B j := by
    rw [show 2048 = 2^11 by norm_num,J,B,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨by omega,?_⟩
  have hh : 2*D j ≤ (Y j)^2 := by
    rw [Y,D,← pow_succ',← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  calc
    _ ≤ 2^12*B j := Nat.mul_le_mul_right _ (by norm_num)
    _ ≤ _ := by
      rw [B,start,← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)

theorem ratio_large (hj : 1200 ≤ j) : 4*R j ≤ r j ^ 2 := by
  rw [R,r,show 4 = 2^2 by norm_num,← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem overlap (hj : 1200 ≤ j) (hp : p ∈ S j) : 100*(100*r j)*W j ≤ p := by
  have hz := ((S_iff j p).mp hp).2.2
  have he : 2^20 * r j * W j ≤ Y j := by
    rw [r,W,Y,← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hh : 64*(100*(100*r j)*W j) ≤ Y j :=
    le_trans (by linarith [Nat.zero_le (r j*W j)]) he
  omega

theorem numbers (hj : 1200 ≤ j) (hp : p ∈ S j) :
    p.Prime ∧ J j < p ∧ p ≤ Y j := by
  obtain ⟨hp₁,hp₂,hp₃⟩ := (S_iff _ _).mp hp
  have h₁ : J j ≤ r j := Nat.pow_le_pow_right (by decide) (by omega : 11*j ≤ 91*j)
  have hu : 100*(100*r j) ≤ p :=
    (Nat.le_mul_of_pos_right _ (by unfold W; positivity)).trans (overlap hj hp)
  have h₀ := J_pos j
  exact ⟨hp₁,by omega,hp₂⟩

theorem volume (hj : 1200 ≤ j) (hC : limit C ≤ j) :
    10000*W j+100*(J j*(limit C*J j^2+1)) ≤ 2^(34*j) := by
  have hd := j_dom (by omega : 60 ≤ j)
  have hw : W j ≤ 2^(33*j) := Nat.pow_le_pow_right (by decide) (by omega : 2*j ≤ 33*j)
  have ht : J j ^ 3 = 2^(33*j) := by rw [J,← pow_mul]; congr 1; omega
  have hs : J j ≤ 2^(33*j) := ht ▸ Nat.le_self_pow (by decide : 3 ≠ 0) _
  have hpos : 0 < 2^(33*j) := by positivity
  calc
    _ ≤ (10000+100*(j+1))*2^(33*j) := by
      have h := Nat.mul_le_mul_right (J j ^ 3) hC
      rw [ht] at h
      linarith only [h,ht,hs,hw,congrArg (fun x => limit C * x) ht]
    _ ≤ 2^j*2^(33*j) := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by rw [← pow_add];congr 1;omega

theorem slots (hj : 1200 ≤ j) (hC : limit C ≤ j) (hp : p ∈ S j) :
    100*r j*(p*(10000*W j+100*(J j*(limit C*J j^2+1)))) ≤ d j*R j ∧
    2*R j*(100*r j*(p*(10000*W j+100*(J j*(limit C*J j^2+1))))) ≤ e j*(r j)^2 := by
  have hs := Nat.mul_le_mul_left (100*r j)
    (Nat.mul_le_mul (numbers hj hp).2.2 (volume hj hC))
  have hh : 100*r j*(Y j * 2^(34*j)) = 100*2^(225*j) := by
    rw [r,Y,Nat.mul_assoc,← pow_add,← pow_add]
    congr 2
    omega
  rw [hh] at hs
  constructor
  · refine hs.trans ?_
    rw [d,R,Nat.mul_assoc,← pow_add]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
  · refine (Nat.mul_le_mul_left _ hs).trans ?_
    rw [e,r,R,mul_mul_mul_comm,← pow_add,← pow_mul,Nat.mul_assoc 200,← pow_add]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))

theorem root_bound (hj : 1200 ≤ j) (hp : p ∈ S j) :
    1+(100*(r j:ℝ)) ≤ (p:ℝ)^(92/100:ℝ) := by
  have hh : 2^(100*j-6) ≤ p := by
    have he : 64 * 2^(100*j-6) = Y j := by
      rw [show (64:ℕ) = 2^6 by norm_num,← pow_add,Y]
      congr 1
      omega
    have := ((S_iff _ _).mp hp).2.2
    omega
  have hu : 1 + 100*r j ≤ 2^(91*j+7) := by
    have h₁ : 0 < r j := by unfold r; positivity
    rw [pow_add,← r]
    omega
  calc
    _ ≤ (2:ℝ)^(91*j+7) := by exact_mod_cast hu
    _ ≤ ((2:ℝ)^(100*j-6))^(92/100:ℝ) := by
      rw [← Real.rpow_natCast_mul (by norm_num),← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      rw [Nat.cast_sub (by omega : 6 ≤ 100*j)]
      push_cast
      have hj' : (1200:ℝ) ≤ j := by exact_mod_cast hj
      linarith
    _ ≤ _ := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hh) (by norm_num)

theorem samples (hj : 1200 ≤ j) :
    100*(Y j:ℝ)^4 ≤ Real.exp ((trials j:ℝ)*(100*r j)/(40*Y j)) := by
  have hy := Y_pos j (by omega)
  have hh : trials j * r j = 2^(j/20)*Y j := by
    rw [trials,r,Y,← pow_add,← pow_add]
    congr 1
    omega
  have hlo : 10000*(j:ℝ)*(Y j:ℝ) ≤ trials j * (r j:ℝ) := by
    exact_mod_cast (Nat.mul_le_mul_right (Y j) (grows hj)).trans_eq hh.symm
  have hY : (0:ℝ) < Y j := by exact_mod_cast (by omega : 0 < Y j)
  have hj' : (1200:ℝ) ≤ j := by exact_mod_cast hj
  rw [← Real.log_le_iff_le_exp (by positivity),Real.log_mul (by norm_num) (by positivity),
    Real.log_pow]
  norm_num
  apply le_trans (b := 500*(j:ℝ))
  · linarith [Y_log_le j,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 100)]
  rw [le_div_iff₀ (by positivity)]
  linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hY.le]

theorem table_bound {H t : ℕ} (ht : 2 ≤ t) (hh : H ≤ t) :
    lengthBound t H ≤ t^10 := by
  have h₁ : H*t^2+1 ≤ t^4 := by
    have ha := Nat.mul_le_mul_right (t^2) hh
    have hb := Nat.mul_le_mul_right (t^3) ht
    have hc : 0 < t ^ 3 := by positivity
    linarith
  have h₂ : H*t+1 ≤ t^3 := by
    have ha := Nat.mul_le_mul_right t hh
    have hb := Nat.mul_le_mul_right (t^2) ht
    have hc : 0 < t ^ 2 := by positivity
    linarith
  refine (Nat.mul_le_mul_left t (Nat.mul_le_mul h₁ (Nat.mul_le_mul h₂ ht))).trans ?_
  rw [← pow_succ,← pow_add,← pow_succ']
  exact Nat.pow_le_pow_right (by omega) (by decide)

theorem code (hj : 1200 ≤ j) (hC : limit C ≤ j) :
    1000000 * (lengthBound (b j) (limit C))^(trials j) ≤ L j := by
  have hb : j ≤ b j := (tiny_large hj).trans Nat.lt_two_pow_self.le
  refine (Nat.mul_le_mul (show 1000000 ≤ 2^20 by norm_num)
    (Nat.pow_le_pow_left (table_bound (by omega) (hC.trans hb)) (trials j))).trans ?_
  have hm : 2^5*(tiny j*trials j) ≤ budget j := by
    rw [tiny,trials,budget,← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hn : 0 < tiny j*trials j := by unfold tiny trials;positivity
  rw [L,b,← pow_mul,← pow_mul,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  linarith

theorem ready (hj : 1200 ≤ j) (hC : limit C ≤ j) : Ready (plan j) (limit C) :=
  ⟨B_pos j,by change 0 < b j; unfold b; positivity,J_pos j,
    by change 0 < trials j; unfold trials; positivity,
    by change 0 < r j; unfold r; positivity,
    by change 0 < R j; unfold R; positivity,
    by change 0 < L j; unfold L; positivity,
    fun _ hp => numbers hj hp,ratio_large hj,fun _ hp => overlap hj hp,
    fun _ hp => (slots hj hC hp).1,fun _ hp => (slots hj hC hp).2,
    fun _ hp => root_bound hj hp,samples hj,code hj hC⟩

/-- An interior interval with bounded change in slope. -/
structure Window (j K C n o : ℕ) (q : ℕ → ℕ) : Prop where
  low : start j ≤ n
  high : n ≤ 2^((Y j)^K)
  first : q 0 ≤ n^3
  last : gap q (n+n) ≤ C*n
  left : n ≤ o
  right : o+4*B j < n+n
  drift : Slope q o (4*B j) ≤ 4000*C*B j

def Lists : Prop :=
  ∀ C K : ℕ, 0 < C → 0 < K →
    ∀ᶠ j : ℕ in atTop, ∀ (n o : ℕ) (q : ℕ → ℕ), Valid q → Window j K C n o q →
      Short q o C (plan j) ∧ Long q o C (plan j)

theorem count_in_window {n K : ℕ} {q : ℕ → ℕ} (hc : 0 < C)
    (hn : start j ≤ n) (hu : n ≤ 2^((Y j)^K)) (h : Valid q)
    (hf : q 0 ≤ n^3) (hd : gap q (n+n) ≤ C*n) (ht : 1200 ≤ j) (hC : limit C ≤ j)
    (hj : ∀ o : ℕ, Window j K C n o q → Short q o C (plan j) ∧ Long q o C (plan j)) :
    200 * (∑ p ∈ S j, failures q n (B j) (J j) p) ≤ n * #(S j) := by
  have hb := (sizes ht).1
  have hlen := (sizes ht).2.trans hn
  change 200 * (∑ p ∈ (plan j).band, failures q n (plan j).B (plan j).J p) ≤ n * #(plan j).band
  refine Intervals.count h hc hd (ready ht hC) hlen (show J j ≤ B j by omega) ?_
  intro a ha hs
  change a.val+4*B j < n at ha
  have hw : Window j K C n (index a) q :=
    ⟨hn,hu,hf,hd,Nat.le_add_right _ _,by unfold index; omega,hs⟩
  obtain ⟨hshort,hlong⟩ := hj (index a) hw
  exact from_bounds h hc (ready ht hC) hb hs hshort hlong

theorem target_of_lists (hl : Lists) : Bounty.Statement := by
  apply target_of_count
  intro C K hc hk
  filter_upwards [hl C K hc hk,eventually_ge_atTop (1200 : ℕ),
    eventually_ge_atTop (limit C)] with j hj ht hC
  intro n hn hu q h hf hd
  exact count_in_window hc hn hu h (hf.trans (Nat.le_self_pow (by decide) _)) hd ht hC (fun o => hj n o q h)

end

end Sizes
end Bounty

/-!
# A collision bound for residues of the slopes

We use an integer large sieve argument. Unequal slopes coincide for
at most a bit length of primes. An equal-slope run forces a product
of small primes to divide the common gap. This proves the slope
component of the long list bound.
-/

namespace Bounty

open Finset ConvexPrimes Bounty.Cycle Scales Paths Intervals Sizes Encoding
namespace Collisions

noncomputable section
open Classical

variable {j K C n o p : ℕ} {q : ℕ → ℕ}

/-- A pair of distinct ordinates can collide modulo at most the bit
length of the larger one among any set of distinct primes. -/
theorem separate {F : Finset ℕ} {x y T : ℕ} (hf : primes F)
    (hx : x ≤ 2^T) (hy : y ≤ 2^T) (hne : x ≠ y) :
    #{p ∈ F | (x:ZMod p) = y} ≤ T := by
  let A := {p ∈ F | (x:ZMod p) = y}
  have ha : primes A := fun p hp => hf p (mem_filter.mp hp).1
  have hlow : 2^#A ≤ modulus A := by
    rw [← prod_const]
    exact prod_le_prod₀ (fun _ _ => Nat.zero_le _) (fun _ hp => (ha _ hp).two_le)
  have hxy : x ≡ y [MOD modulus A] :=
    (crt A ha).mpr (fun _ hp => ZMod.natCast_eq_natCast_iff _ _ _ |>.mp (mem_filter.mp hp).2)
  by_contra! hh
  have hl := (Nat.pow_lt_pow_right (by decide : 1 < 2) hh).trans_le hlow
  exact hne (hxy.eq_of_lt_of_lt (hx.trans_lt hl) (hy.trans_lt hl))

theorem square {α : Type*} (a : Finset α) (f : α → ℕ) :
    (∑ x ∈ a, f x)^2 ≤ #a * ∑ x ∈ a, (f x)^2 := by
  simpa using sum_mul_sq_le_sq_mul_sq a (fun _ => 1) f

def energy (X : Finset ℕ) (f : ℕ → ℕ) (p : ℕ) :=
  ∑ u ∈ X, #{v ∈ X | (f u:ZMod p) = f v}

theorem cost_bound (X : Finset ℕ) (f : ℕ → ℕ) (A : Finset (ZMod p)) :
    (#{u ∈ X | (f u:ZMod p) ∈ A})^2 ≤ #A * energy X f p := by
  let g := fun u => (f u:ZMod p)
  let s := fun z => #{u ∈ X | g u = z}
  have hleft : #{u ∈ X | g u ∈ A} = ∑ z ∈ A, s z :=
    (sum_card_fiberwise_eq_card_filter _ _ _).symm
  change (#{u ∈ X | g u ∈ A})^2 ≤ _
  rw [hleft]
  refine (square A s).trans (Nat.mul_le_mul_left _ ?_)
  have he : energy X f p = ∑ u ∈ X, s (g u) := by
    unfold energy s g
    simp only [eq_comm]
  rw [he]
  calc
    _ = ∑ z ∈ A, ∑ u ∈ X with g u = z, s (g u) := by
      apply sum_congr rfl
      intro z _
      rw [sum_congr rfl (g := fun _ => s z) (fun u hu => congrArg s (mem_filter.mp hu).2),
        sum_const,smul_eq_mul,sq]
    _ = ∑ u ∈ X with g u ∈ A, s (g u) := sum_fiberwise_eq_sum_filter X A g _
    _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)

theorem energy_bound {T Q : ℕ} {F X : Finset ℕ} {f : ℕ → ℕ}
    (hf : primes F) (hx : ∀ u ∈ X, f u ≤ 2^T)
    (hm : ∀ u ∈ X, #{v ∈ X | f v = f u} ≤ Q) :
    (∑ p ∈ F, energy X f p) ≤ #X * (#X*T + #F*Q) := by
  unfold energy
  simp only [card_filter]
  rw [sum_comm]
  refine le_trans (b := ∑ _u ∈ X, (#X*T + #F*Q)) (sum_le_sum ?_)
    (by rw [sum_const,smul_eq_mul])
  intro u hu
  rw [sum_comm]
  calc
    _ ≤ ∑ v ∈ X, (T + #F*(if f v = f u then 1 else 0)) := by
      refine sum_le_sum fun v hv => ?_
      rw [← card_filter]
      split
      · rw [mul_one];exact (card_filter_le _ _).trans (Nat.le_add_left _ _)
      · next h =>
        rw [mul_zero,add_zero]
        exact separate hf (hx _ hu) (hx _ hv) (Ne.symm h)
    _ ≤ _ := by
      rw [sum_add_distrib,sum_const,smul_eq_mul,← mul_sum,← card_filter]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (hm _ hu)) _

theorem linear_sieve {T Q d M : ℕ} {F X : Finset ℕ} {f : ℕ → ℕ}
    (hf : primes F) (hx : ∀ u ∈ X, f u ≤ 2^T)
    (hm : ∀ u ∈ X, #{v ∈ X | f v = f u} ≤ Q)
    (ht : 2*M^2*d*T ≤ #F) (hq : 2*M^2*d*Q ≤ #X)
    (A : ∀ p : ℕ, Finset (ZMod p)) (ha : ∀ p ∈ F, #(A p) ≤ d) :
    M*pairs X F (fun u p => (f u:ZMod p) ∈ A p) ≤ #X*#F := by
  have hc : (pairs X F (fun u p => (f u:ZMod p) ∈ A p))^2 ≤
      (Finset.card F) * (d * (#X * (#X*T + #F*Q))) := by
    rw [pairs_flip]
    refine (square F _).trans (Nat.mul_le_mul_left _ ?_)
    refine le_trans (b := ∑ p ∈ F, d * energy X f p) (sum_le_sum ?_) ?_
    · intro p hp
      convert (cost_bound X f (A p)).trans (Nat.mul_le_mul_right _ (ha p hp)) using 1
      congr 3
    · rw [← mul_sum]
      exact Nat.mul_le_mul_left _ (energy_bound hf hx hm)
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [mul_pow]
  refine (Nat.mul_le_mul_left _ hc).trans ?_
  linarith only [Nat.mul_le_mul_left (#X^2*#F) ht,Nat.mul_le_mul_left (#X*#F^2) hq]

theorem mass_card (hj : 0 < j) : Y j ≤ 400*j*#(S j) := by
  have hm := mass j hj
  rw [log_product (new_primes j)] at hm
  have hs : ∑ p ∈ S j, Real.log p ≤ ∑ _ ∈ S j, 100*(j:ℝ) := by
    refine sum_le_sum fun p hp => le_trans ?_ (Y_log_le j)
    exact Real.log_le_log (by exact_mod_cast (new_primes j p hp).pos)
      (Nat.cast_le.mpr ((S_iff _ _).mp hp).2.1)
  rw [sum_const,nsmul_eq_mul] at hs
  have hh : (Y j:ℝ) ≤ 400*(j:ℝ)*#(S j) := by linarith
  exact_mod_cast hh

def runSize (j K : ℕ) := 2*Y (j*(K+1))

theorem power_eq (j K : ℕ) : Y (j*K) = (Y j)^K := by
  rw [Y,Y,← pow_mul,mul_assoc]

theorem run_bound (h : Valid q) (hw : Window j K C n o q)
    (hj : 0 < j) (hk : 0 < K) (hc : C ≤ j) {a : ℕ} (ha : a < n+n) :
    reps q (n+n) (gap q a) ≤ runSize j K := by
  let v := gap q a
  let i := j*(K+1)
  have hv : 0 < v := h.gap_pos a
  have hy := Y_large j hj
  have hu : 16 ≤ Y j := by omega
  have hp : 0 < (Y j)^K := by positivity
  have hl : C ≤ 2^((Y j)^K) :=
    le_trans (by omega : C ≤ Y j) ((Nat.le_self_pow hk.ne' _).trans Nat.lt_two_pow_self.le)
  have hb : v ≤ (2^((Y j)^K))^2 := by
    rw [sq]
    exact ((h.gap_mono ha.le).trans hw.last).trans (Nat.mul_le_mul hl hw.high)
  by_contra! hh
  have hd : modulus (S i) ∣ v := by
    rw [← Nat.modEq_zero_iff_dvd,crt _ (new_primes i)]
    intro p hp'
    rw [Nat.modEq_zero_iff_dvd]
    apply h.dvd_of_run (n := n+n) (new_primes i _ hp')
    exact (Nat.mul_le_mul_left 2 ((S_iff _ _).mp hp').2.1).trans hh.le
  have he := (mass i (by unfold i; positivity)).trans
    (Real.log_le_log (by exact_mod_cast mod_pos (new_primes i))
      (Nat.cast_le.mpr ((Nat.le_of_dvd hv hd).trans hb)))
  unfold i at he
  rw [power_eq,pow_succ] at he
  push_cast at he
  rw [Real.log_pow,Real.log_pow] at he
  norm_num at he
  have h₁ : (16:ℝ) ≤ Y j := by exact_mod_cast hu
  have h₂ : (0:ℝ) < (Y j:ℝ)^K := by exact_mod_cast hp
  linarith [mul_le_mul_of_nonneg_left h₁ h₂.le,
    mul_lt_mul_of_pos_left Real.log_two_lt_d9 h₂]

theorem allowance_primes (hj : 1200 ≤ j) :
    2*(10^9)^2*d j*(2*D j) ≤ #(S j) := by
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 400*j)
  refine le_trans ?_ (mass_card (by omega : 0 < j))
  have hg := grows hj
  calc
    _ ≤ 2^80*2^(j/20)*2^(89*j)*2^(10*j) := by
      unfold d D
      have hx : (400*(2*(10^9)^2*100*2):ℕ) ≤ 2^80 := by norm_num
      have hz := Nat.mul_le_mul_right (2^(89*j)*2^(10*j)) (Nat.mul_le_mul hx
        (show j ≤ 2^(j/20) by omega))
      linarith only [hz]
    _ ≤ _ := by
      rw [Y,← pow_add,← pow_add,← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)

theorem space (hj : 1200 ≤ j) (hk : K ≤ j) :
    L j*(2*(10^9)^2*d j*runSize j K) ≤ B j := by
  have hg := grows hj
  have hh : 100*j*(K+1) ≤ 2^(2*j) := by
    have ht : 100*j ≤ 2^j :=
      le_trans (by omega : 100*j ≤ 2^(j/20)) (Nat.pow_le_pow_right (by decide) (by omega))
    rw [two_mul,pow_add]
    exact Nat.mul_le_mul ht (by omega)
  have hb : 2*budget j ≤ D j := by
    rw [budget,D,← pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h₁ : 4*2^(2*j) ≤ D j := by
    rw [D,show 4 = 2^2 by norm_num,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h₂ : 10000*j ≤ 2^(2*j) := hg.trans (Nat.pow_le_pow_right (by decide) (by omega))
  calc
    _ ≤ L j*(2^80 * 2^(89*j)*2^(100*j*(K+1))) := by
      apply Nat.mul_le_mul_left
      rw [d,runSize,Y,← mul_assoc 100 j]
      have hx : (2*(10^9)^2*100*2:ℕ) ≤ 2^80 := by norm_num
      linarith only [Nat.mul_le_mul_right (2^(89*j)*2^(100*j*(K+1))) hx]
    _ ≤ _ := by
      rw [L,B,← pow_add,← pow_add,← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)

/-- No lists of d(j) slopes capture a significant fraction of the
prime-index pairs on a large subset of an interior window. -/
theorem slopes (h : Valid q) (hw : Window j K C n o q)
    (hj : 1200 ≤ j) (hk : 0 < K) (hk' : K ≤ j) (hc : C ≤ j)
    {X : Finset ℕ} (hx : ∀ u ∈ X, u < B j) (hlarge : B j ≤ L j * #X)
    (A : ∀ p : ℕ, Finset (ZMod p)) (ha : ∀ p ∈ S j, #(A p) ≤ d j) :
    10^9*pairs X (S j) (fun u p => (Slope q o u:ZMod p) ∈ A p) ≤ #X*#(S j) := by
  have hv : 4000*C ≤ B j := by
    have hh : 10000*j ≤ D j := (grows hj).trans
      (Nat.pow_le_pow_right (by decide) (by omega : j/20 ≤ 10*j))
    exact le_trans (by omega : 4000*C ≤ D j) Nat.lt_two_pow_self.le
  have hs : 2*(10^9)^2*d j*runSize j K ≤ #X :=
    Nat.le_of_mul_le_mul_left ((space hj hk').trans hlarge) (by unfold L; positivity)
  refine linear_sieve (f := Slope q o) (new_primes j) ?_ ?_ (allowance_primes hj) hs A ha
  · intro u hu
    have hu' := hx _ hu
    have hv' : Slope q o u ≤ Slope q o (4*B j) :=
      Nat.sub_le_sub_right (h.gap_mono (by omega)) _
    refine (hv'.trans hw.drift).trans ?_
    rw [two_mul,pow_add]
    exact Nat.mul_le_mul_right _ hv
  · intro u hu
    have hr := hw.right
    have hu' := hx _ hu
    refine le_trans ?_ (run_bound h hw (by omega) hk hc (a := o+u) (by omega))
    unfold reps
    apply card_le_card_of_injOn (fun v => o+v)
    · intro v hv'
      obtain ⟨hv'',he⟩ := mem_filter.mp hv'
      have := hx v hv''
      refine mem_filter.mpr ⟨mem_range.mpr (by change o+v < n+n; omega),?_⟩
      rw [slope_formula h o v,slope_formula h o u,he]
    · intro a _ b _ hab
      exact Nat.add_left_cancel hab

end

end Collisions
end Bounty
