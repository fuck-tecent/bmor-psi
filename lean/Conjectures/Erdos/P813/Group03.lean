import Conjectures.Erdos.P813.Group02

section
/- A deterministic replacement for sampling in P. Liu's Erdős 567 §§3.4, 5.1:
extract many distinct witnesses in a small rectangular submatrix, greedily.
No hypothesis of disjointness of its row and column sets is necessary. -/
open Finset
open scoped Classical
namespace PL567.Greedy

variable {U V W : Type} {k C : ℕ} {X : Finset U} {Y : Finset V}

theorem loss [DecidableEq W] (f : U → Finset W) (B : Finset W) (M : ℕ)
    (h : ∀ w, M * (X.filter fun x => w ∈ f x).card ≤ X.card) :
    M * ∑ x ∈ X, (B ∩ f x).card ≤ B.card * X.card := by
  have eq : ∀ x, (B ∩ f x).card = ∑ w ∈ B, if w ∈ f x then 1 else 0 := by
    intro x
    rw [← sum_filter, sum_const, nsmul_eq_mul,mul_one]
    congr 1
  simp_rw [eq]
  rw [sum_comm, mul_sum, show B.card * X.card = ∑ _ ∈ B, X.card by simp]
  apply sum_le_sum
  intro w _
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact h w

theorem select [DecidableEq W] (k C L : ℕ) (f : U → Finset W) (hx : X.Nonempty)
    (small : ∀ x ∈ X, (f x).card ≤ L)
    (rare : ∀ w, 2*C*k * (X.filter fun x => w ∈ f x).card ≤ X.card)
    (many : L * X.card ≤ C * ∑ x ∈ X, (f x).card) :
    ∃ A ⊆ X, A.card ≤ k ∧ k*L ≤ 2*C*(A.biUnion f).card := by
  have main (n : ℕ) (hn : n ≤ k) :
      ∃ A ⊆ X, A.card ≤ n ∧ n*L ≤ 2*C*(A.biUnion f).card := by
    induction n with
    | zero => exact ⟨∅,empty_subset _,by simp⟩
    | succ n ih =>
      obtain ⟨A,sub,ac,ma⟩ := ih (by omega)
      let B := A.biUnion f
      have bc : B.card ≤ k*L := calc
        _ ≤ ∑ x ∈ A, (f x).card := card_biUnion_le
        _ ≤ ∑ _x ∈ A, L := sum_le_sum fun x a => small x (sub a)
        _ = A.card*L := by simp
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
      have drop := (loss f B _ rare).trans (Nat.mul_le_mul_right X.card bc)
      have split : (∑ x ∈ X, (B ∩ f x).card) + (∑ x ∈ X, (f x \ B).card) =
          ∑ x ∈ X, (f x).card := by
        rw [← sum_add_distrib]
        apply sum_congr rfl
        intro x _
        rw [add_comm, inter_comm,card_sdiff_add_card_inter]
      rw [← split] at many
      have kp : 0 < k := by omega
      have drop' : 2*C*(∑ x ∈ X, (B ∩ f x).card) ≤ L * X.card := by
        apply Nat.le_of_mul_le_mul_left _ kp
        convert drop using 1 <;> ring
      have account : L * X.card ≤ 2*C*∑ x ∈ X, (f x \ B).card := by
        rw [mul_add] at many
        rw [mul_assoc] at drop' ⊢
        omega
      obtain ⟨x,hx',hg⟩ : ∃ x ∈ X, L ≤ 2*C*(f x \ B).card := by
        by_contra! h
        rw [mul_sum] at account
        have m := sum_lt_sum_of_nonempty hx h
        rw [show (∑ _ ∈ X, L) = L * X.card by simp [mul_comm]] at m
        exact m.not_ge account
      refine ⟨insert x A,insert_subset hx' sub,(card_insert_le ..).trans (by omega),?_⟩
      have eq : ((insert x A).biUnion f).card = (f x \ B).card + B.card := by
        rw [biUnion_insert]
        change (f x ∪ B).card = _
        exact (card_sdiff_add_card (f x) B).symm
      rw [eq,mul_add, Nat.succ_mul,add_comm]
      exact Nat.add_le_add hg ma
  exact main k le_rfl


noncomputable def tags (Y : Finset V) (f : V → Finset W) : Finset (V × W) :=
  Y.biUnion fun y => (f y).image (Prod.mk y)

theorem mem_tags {f : V → Finset W} {a : V × W} :
    a ∈ tags Y f ↔ a.1 ∈ Y ∧ a.2 ∈ f a.1 := by
  rcases a with ⟨y,w⟩
  simp [tags]

theorem card_tags (Y : Finset V) (f : V → Finset W) :
    (tags Y f).card = ∑ y ∈ Y, (f y).card := by
  unfold tags
  rw [card_biUnion]
  · exact sum_congr rfl fun y _ => card_image_of_injective _
      (fun _ _ e => congrArg Prod.snd e)
  · intro y _ z _ ne
    apply disjoint_left.mpr
    intro a hy hz
    obtain ⟨w,_,rfl⟩ := mem_image.mp hy
    obtain ⟨w',_,he⟩ := mem_image.mp hz
    exact ne (congrArg Prod.fst he.symm)

noncomputable def pick (R : U → V → W → Prop) (x : U) (y : V) : Finset W :=
  if h : ∃ w, R x y w then {h.choose} else ∅

theorem pick_valid {R : U → V → W → Prop} {x : U} {y : V} {w : W}
    (h : w ∈ pick R x y) : R x y w := by
  unfold pick at h
  split at h
  · next hh => rw [mem_singleton.mp h]; exact hh.choose_spec
  · simp at h

theorem pick_card (R : U → V → W → Prop) (x : U) (y : V) :
    (pick R x y).card = if ∃ w, R x y w then 1 else 0 := by
  unfold pick
  split <;> simp_all

theorem pick_count (R : U → V → W → Prop) (X : Finset U) (Y : Finset V) :
    (∑ x ∈ X, (tags Y (pick R x)).card) =
    ((X ×ˢ Y).filter fun a => ∃ w, R a.1 a.2 w).card := by
  simp_rw [card_tags,pick_card]
  have h := sum_product X Y (fun p => if ∃ w, R p.1 p.2 w then 1 else (0:ℕ))
  refine h.symm.trans ?_
  rw [← sum_filter]
  simp

/-- Choose up to k rows and k columns witnessing at least k²/(4C) distinct
colors, when at least 1/C of the entries have some color. -/
theorem rectangle (k C : ℕ) (R : U → V → W → Prop) (hx : X.Nonempty) (hy : Y.Nonempty)
    (row : ∀ w, 4*C*k * (X.filter fun x => ∃ y, R x y w).card ≤ X.card)
    (col : ∀ w, 4*C*k * (Y.filter fun y => ∃ x, R x y w).card ≤ Y.card)
    (many : X.card * Y.card ≤ C * ((X ×ˢ Y).filter fun p => ∃ w, R p.1 p.2 w).card) :
    ∃ A ⊆ X, ∃ B ⊆ Y, ∃ M : Finset W, A.card ≤ k ∧ B.card ≤ k ∧
      k*k ≤ 4*C*M.card ∧ ∀ w ∈ M, ∃ x ∈ A, ∃ y ∈ B, R x y w := by
  let f := fun x => tags Y (pick R x)
  have fsmall : ∀ x ∈ X, (f x).card ≤ Y.card := by
    intro x _
    unfold f
    rw [card_tags]
    apply le_trans (b:=∑ _ ∈ Y, (1 : ℕ))
    · apply sum_le_sum
      intro y _
      rw [pick_card]; split <;> simp
    · simp
  have frare : ∀ w, 2*C*k * (X.filter fun x => w ∈ f x).card ≤ X.card := by
    intro w
    apply le_trans _ (row w.2)
    apply Nat.mul_le_mul (by gcongr; norm_num) (card_le_card ?_)
    intro x h
    obtain ⟨hx',hw⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨hx',w.1,pick_valid (mem_tags.mp hw).2⟩
  rw [← pick_count, mul_comm X.card] at many
  obtain ⟨A,subA,ac,good⟩ := select k C Y.card f hx fsmall frare many
  let g := fun y => A.biUnion fun x => pick R x y
  have eq : A.biUnion f = tags Y g := by
    ext p
    simp only [f,g,mem_biUnion,mem_tags]
    grind
  rw [eq,card_tags] at good
  have gsmall : ∀ y ∈ Y, (g y).card ≤ k := by
    intro y _
    apply le_trans (b:=∑ x ∈ A, (pick R x y).card) card_biUnion_le
    apply le_trans (b:=∑ _ ∈ A, (1 : ℕ))
    · apply sum_le_sum
      intro x _
      rw [pick_card]; split <;> simp
    · simpa using ac
  have grare : ∀ w, 2*(2*C)*k * (Y.filter fun y => w ∈ g y).card ≤ Y.card := by
    intro w
    rw [← mul_assoc,show 2 * 2 = (4:ℕ) by decide]
    apply le_trans _ (col w)
    apply Nat.mul_le_mul_left _ (card_le_card ?_)
    intro y h
    obtain ⟨hy',hw⟩ := mem_filter.mp h
    obtain ⟨x,_,hw⟩ := mem_biUnion.mp hw
    exact mem_filter.mpr ⟨hy',x,pick_valid hw⟩
  obtain ⟨B,subB,bc,big⟩ := select k (2*C) k g hy gsmall grare good
  rw [← mul_assoc,show 2 * 2 = (4:ℕ) by decide] at big
  refine ⟨A,subA,B,subB,B.biUnion g,ac,bc,big,?_⟩
  intro w h
  obtain ⟨y,hy',hw⟩ := mem_biUnion.mp h
  obtain ⟨x,hx',hw⟩ := mem_biUnion.mp hw
  exact ⟨x,hx',y,hy',pick_valid hw⟩

end PL567.Greedy
end

section
/- Counting many witnesses with disjoint Bernoulli supports. -/
open Finset
open scoped Classical
namespace PL567

variable {U V I : Type} {k r : ℕ}

def Crowd (R : V → V → V → Prop) (k r : ℕ) : Prop :=
  ∃ f : Fin k → V, ∃ g : Fin r → V, Function.Injective g ∧
    (∀ i j, f i ≠ g j) ∧ ∀ j, ∃ a b, R (f a) (f b) (g j)

theorem crowd {R : V → V → V → Prop} (π : U → V) {X Y : Finset U} {C : ℕ}
    (hx : X.Nonempty) (hy : Y.Nonempty)
    (row : ∀ w, 4*C*k * (X.filter fun x => ∃ y, R (π x) y w).card ≤ X.card)
    (col : ∀ w, 4*C*k * (Y.filter fun y => ∃ x, R x (π y) w).card ≤ Y.card)
    (many : X.card * Y.card ≤ C * ((X ×ˢ Y).filter fun p => ∃ w, R (π p.1) (π p.2) w).card)
    (hr : 0 < r) (hc : 0 < C) (hk : 4*C*(2*k+r) ≤ k*k) : Crowd R (2*k) r := by
  have ro : ∀ w, 4*C*k * (X.filter fun x => ∃ y, R (π x) (π y) w).card ≤ X.card := by
    intro w
    refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) (row w)
    intro x h
    obtain ⟨a,y,b⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨a,π y,b⟩
  have co : ∀ w, 4*C*k * (Y.filter fun y => ∃ x, R (π x) (π y) w).card ≤ Y.card := by
    intro w
    refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) (col w)
    intro y h
    obtain ⟨a,x,b⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨a,π x,b⟩
  obtain ⟨A,_,B,_,M,ha,hb,hm,hw⟩ :=
    Greedy.rectangle k C (fun x y w => R (π x) (π y) w) hx hy ro co many
  let S := (A ∪ B).image π
  have hs : S.card ≤ 2*k :=
    card_image_le.trans ((card_union_le ..).trans (by omega))
  have hms : r ≤ (M \ S).card := by
    have h : 2*k+r ≤ M.card := Nat.le_of_mul_le_mul_left (hk.trans hm) (by positivity)
    have g : M.card ≤ (M \ S).card + S.card := card_le_card_sdiff_add_card
    omega
  obtain ⟨g⟩ : Nonempty (Fin r ↪ {w // w ∈ M \ S}) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hms)
  have sn : S.Nonempty := by
    obtain ⟨x,hx',_⟩ := hw _ (mem_sdiff.mp (g ⟨0,hr⟩).prop).1
    exact ⟨π x,mem_image_of_mem π (mem_union_left B hx')⟩
  let _ : Nonempty {w // w ∈ S} := sn.to_subtype
  obtain ⟨e⟩ : Nonempty ({w // w ∈ S} ↪ Fin (2*k)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hs)
  refine ⟨fun i => (Function.invFun e i).val,fun j => (g j).val,
    Subtype.val_injective.comp g.injective,?_,?_⟩
  · intro i j eq
    change (Function.invFun e i).val = (g j).val at eq
    exact (mem_sdiff.mp (g j).prop).2 (eq ▸ (Function.invFun e i).prop)
  · intro j
    obtain ⟨x,hx',y,hy',hxy⟩ := hw _ (mem_sdiff.mp (g j).prop).1
    let a : {w // w ∈ S} := ⟨π x,mem_image_of_mem π (mem_union_left B hx')⟩
    let b : {w // w ∈ S} := ⟨π y,mem_image_of_mem π (mem_union_right A hy')⟩
    refine ⟨e a,e b,?_⟩
    dsimp only
    rw [Function.leftInverse_invFun e.injective a,Function.leftInverse_invFun e.injective b]
    exact hxy

variable {ι : Type} [DecidableEq ι] {s : Finset ι} {p : ι → ℝ}

def Joint [Fintype I] (W : I → Finset (Finset ι)) (t : Finset ι) : Prop :=
  ∃ f : I → Finset ι, (∀ i, f i ∈ W i) ∧
    (∀ i j, i ≠ j → Disjoint (f i) (f j)) ∧ (∀ i, f i ⊆ t)

theorem joint [Fintype I] (hp : Valid p) (W : I → Finset (Finset ι)) :
    pr s p (Joint W) ≤ ∏ i, ∑ b ∈ W i, cost s p b := by
  let Z := fun (f : I → Finset ι) (t : Finset ι) =>
    (∀ i j, i ≠ j → Disjoint (f i) (f j)) ∧ (∀ i, f i ⊆ t)
  rw [prod_univ_sum W (fun _ b => cost s p b)]
  refine le_trans (pr_mono hp ?_) ((pr_union hp s (Fintype.piFinset W) Z).trans ?_)
  · rintro t _ ⟨f,hf,he⟩
    exact ⟨f,Fintype.mem_piFinset.mpr hf,he⟩
  apply sum_le_sum
  intro f _
  by_cases h : ∃ t ⊆ s, Z f t
  · obtain ⟨t,sub,disj,sel⟩ := h
    have sub' : ∀ i, f i ⊆ s := fun i => (sel i).trans sub
    have U : univ.biUnion f ⊆ s := biUnion_subset.mpr (fun i _ => sub' i)
    have d : ((univ : Finset I) : Set I).PairwiseDisjoint f := fun i _ j _ ne => disj i j ne
    have eq : (∏ i, cost s p (f i)) = cost s p (univ.biUnion f) := by
      rw [cost_prod U,prod_biUnion d]
      exact prod_congr rfl fun i _ => cost_prod (sub' i) p
    rw [eq]
    exact pr_mono hp fun _ _ k => biUnion_subset.mpr (fun i _ => k.2 i)
  · push Not at h
    have eq : pr s p (Z f) = 0 := by
      unfold pr avg
      exact sum_eq_zero fun t ht => by simp [h t (mem_powerset.mp ht)]
    rw [eq]
    exact prod_nonneg fun i _ => cost_nn hp _ _

theorem union_const [Fintype I] (hp : Valid p) (s : Finset ι)
    (A : I → Finset ι → Prop) {b : ℝ} (h : ∀ i, pr s p (A i) ≤ b) :
    pr s p (fun t => ∃ i, A i t) ≤ (Fintype.card I:ℝ) * b := by
  have hu := pr_union hp s univ A
  simp only [mem_univ, true_and] at hu
  refine hu.trans ((sum_le_sum fun i _ => h i).trans ?_)
  simp

end PL567
end

section
/- Controlling pairs with equal or directly adjacent labels by codegrees. -/
open SimpleGraph Finset
open scoped Classical
namespace PL567
noncomputable section

variable {U V : Type}

def pairs (X Y : Finset U) (R : U → U → Prop) :=
  ((X ×ˢ Y).filter fun p => R p.1 p.2).card

theorem pairs.sum (X Y : Finset U) (R : U → U → Prop) :
    pairs X Y R = ∑ x ∈ X, (Y.filter (R x)).card := by
  unfold pairs
  have a := Finset.sum_product X Y (fun p => if R p.1 p.2 then 1 else (0:ℕ))
  simpa [Finset.sum_boole] using a

theorem pairs.mono {X Y : Finset U} {R S : U → U → Prop}
    (h : ∀ x ∈ X, ∀ y ∈ Y, R x y → S x y) : pairs X Y R ≤ pairs X Y S := by
  apply card_le_card
  intro a ha
  obtain ⟨m,e⟩ := mem_filter.mp ha
  exact mem_filter.mpr ⟨m,h _ (mem_product.mp m).1 _ (mem_product.mp m).2 e⟩

theorem pairs.union (X Y : Finset U) (R S : U → U → Prop) :
    pairs X Y (fun x y => R x y ∨ S x y) ≤ pairs X Y R + pairs X Y S := by
  let q (F : U → U → Prop) (a : U × U) : ℕ := if F a.1 a.2 then 1 else 0
  have eq (F : U → U → Prop) : pairs X Y F = ∑ a ∈ X ×ˢ Y, q F a := by
    unfold q pairs
    rw [← sum_filter]
    simp
  rw [eq,eq R,eq S,← sum_add_distrib]
  apply sum_le_sum
  intro a _
  unfold q
  by_cases h : R a.1 a.2 <;> by_cases t : S a.1 a.2 <;> simp [h,t]

theorem pairs.moment (X Y : Finset U) (R : U → U → Prop) :
    pairs X Y R ^ 2 ≤ X.card * (∑ y ∈ Y, ∑ z ∈ Y, (X.filter fun x => R x y ∧ R x z).card) := by
  let c (x y : U) := if R x y then 1 else (0:ℕ)
  have eq : ∀ x, (Y.filter (R x)).card = ∑ y ∈ Y, c x y := by
    intro x
    unfold c
    rw [← sum_filter]; simp
  have h : (∑ x ∈ X, (Y.filter (R x)).card)^2 ≤
      X.card * (∑ x ∈ X, (Y.filter (R x)).card^2) := by
    simpa using sum_mul_sq_le_sq_mul_sq X (fun _ => (1:ℕ)) (fun x => (Y.filter (R x)).card)
  rw [pairs.sum]
  refine h.trans (Nat.mul_le_mul_left _ (le_of_eq ?_))
  simp_rw [eq,sq,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  have v (x : U) : c x y * c x z = if R x y ∧ R x z then 1 else 0 := by
    unfold c
    split <;> split <;> simp_all
  simp_rw [v,Finset.sum_boole,Nat.cast_id]

theorem pairs.codegree (X Y : Finset U) (R : U → U → Prop) (a H : ℕ)
    (π : U → V)
    (size : ∀ y ∈ Y, (Y.filter fun z => π y = π z).card ≤ H)
    (two : ∀ y ∈ Y, ∀ z ∈ Y, π y ≠ π z → (X.filter fun x => R x y ∧ R x z).card ≤ H)
    (hx : 2*a^2*H ≤ X.card) (hy : 2*a^2*H ≤ Y.card) :
    a * pairs X Y R ≤ X.card * Y.card := by
  let f := fun y z => (X.filter fun x => R x y ∧ R x z).card
  have row (y : U) (iy : y ∈ Y) :
      ∑ z ∈ Y, f y z ≤ H * X.card + Y.card * H := by
    have l (z : U) (iz : z ∈ Y) : f y z ≤ (if π y = π z then X.card else 0) + H := by
      split
      · exact (card_filter_le ..).trans (Nat.le_add_right ..)
      · next ne => simpa using two y iy z iz ne
    apply (sum_le_sum l).trans
    rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
    simpa using Nat.mul_le_mul_right X.card (size y iy)
  have m := (sum_le_sum row)
  rw [sum_const,nsmul_eq_mul,Nat.cast_id] at m
  have p := (pairs.moment X Y R).trans (Nat.mul_le_mul_left X.card m)
  have h₁ := Nat.mul_le_mul_right (X.card * Y.card^2) hx
  have h₂ := Nat.mul_le_mul_right (X.card^2 * Y.card) hy
  have v := Nat.mul_le_mul_left (a^2) p
  have u : (a*pairs X Y R)^2 ≤ (X.card*Y.card)^2 := by
    linarith only [h₁,h₂,v]
  by_contra! w
  exact (Nat.pow_lt_pow_left w (by decide : 2 ≠ 0)).not_ge u

namespace Frame
variable {p : Frame U V} [Fintype U] [Fintype V] {q : ℕ}

theorem Profile.lift (h : p.Profile q) (A : Finset V) (X : Finset U) :
    (X.filter fun x => p.label x ∈ A).card ≤ A.card * Scale.M q := by
  have sub : (X.filter fun x => p.label x ∈ A) ⊆
      A.biUnion (fun z => univ.filter fun x => p.label x = z) := by
    intro x hx
    exact mem_biUnion.mpr ⟨p.label x,(mem_filter.mp hx).2,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  apply (card_le_card sub).trans
  apply card_biUnion_le.trans
  simp [h.fiber]

theorem Profile.meet (h : p.Profile q) {a b : V} (ne : a ≠ b) (X : Finset U) :
    (X.filter fun x => p.F a x ∧ p.F b x).card ≤ q^2 * Scale.M q := by
  let T := univ.filter fun z => p.P.Adj a z ∧ p.P.Adj b z
  have e : (X.filter fun x => p.F a x ∧ p.F b x) =
      (X.filter fun x => p.label x ∈ T) := by ext; simp only [T,mem_filter,mem_univ,true_and]; rfl
  rw [e]
  exact (h.lift _ X).trans (Nat.mul_le_mul_right _ (h.common ne))

def Close (p : Frame U V) (x y : U) := ¬ p.Apart x y

theorem Profile.close (h : p.Profile q) (X Y : Finset U)
    (hx : 2 * 100^2 * ((q^2+2) * Scale.M q) ≤ X.card)
    (hy : 2 * 100^2 * ((q^2+2) * Scale.M q) ≤ Y.card) :
    100 * pairs X Y p.Close ≤ X.card * Y.card := by
  refine pairs.codegree X Y _ _ _ p.label ?_ ?_ hx hy
  · intro y _
    have m := h.fiber (p.label y)
    have l : (Y.filter fun z => p.label y = p.label z) ⊆
        (univ.filter fun z => p.label z = p.label y) := by
      intro z hz
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hz).2.symm⟩
    exact (card_le_card l).trans (m.le.trans (Nat.le_mul_of_pos_left _ (by omega)))
  · intro y _ z _ ne
    let T := univ.filter fun w => p.P.Adj (p.label y) w ∧ p.P.Adj (p.label z) w
    let B := insert (p.label y) (insert (p.label z) T)
    have bc : B.card ≤ q^2 + 2 := by
      have h₁ := card_insert_le (p.label y) (insert (p.label z) T)
      have h₂ := card_insert_le (p.label z) T
      have h₃ : T.card ≤ q^2 := h.common ne
      unfold B
      omega
    refine le_trans (card_le_card ?_) ((h.lift B X).trans (Nat.mul_le_mul_right _ bc))
    intro x h'
    obtain ⟨ix,hy',hz'⟩ := mem_filter.mp h'
    refine mem_filter.mpr ⟨ix,?_⟩
    by_cases a : p.label x = p.label y
    · exact mem_insert.mpr (.inl a)
    by_cases b : p.label x = p.label z
    · exact mem_insert.mpr (.inr (mem_insert.mpr (.inl b)))
    have u : p.P.Adj (p.label x) (p.label y) := Classical.byContradiction (fun t => hy' ⟨a,t⟩)
    have v : p.P.Adj (p.label x) (p.label z) := Classical.byContradiction (fun t => hz' ⟨b,t⟩)
    exact mem_insert.mpr (.inr (mem_insert.mpr (.inr
      (mem_filter.mpr ⟨mem_univ _,u.symm,v.symm⟩))))
end Frame
end
end PL567
end

section
/- P. Liu, Erdős 567, Lemma 6.2. Passage from a vertex set to its label
   targets, and a union bound using padded enumerations of nonempty sets. -/
namespace PL567
open Finset Scale RandomBlock
open scoped Classical
noncomputable section

theorem Law.P_nonempty_sets {A U : Type} [Fintype A] [Fintype U]
    (L : Law A) (E : Finset U → A → Prop) (f : Finset U → Prop)
    (m : ℕ) (b : ℝ) (hb : 0 ≤ b)
    (h : ∀ T : Finset U, T.card ≤ m → f T → L.P (E T) ≤ b) :
    L.P (fun t => ∃ T : Finset U, T.Nonempty ∧ T.card ≤ m ∧ f T ∧ E T t) ≤
      (Fintype.card U:ℝ)^m * b := by
  let F := fun g : Fin m → U => fun t => f (univ.image g) ∧ E (univ.image g) t
  have hp : ∀ g, L.P (F g) ≤ b := by
    intro g
    by_cases hf : f (univ.image g)
    · exact le_trans (Law.P_mono fun t ht => ht.2)
        (h _ (card_image_le.trans (by simp)) hf)
    · exact le_trans (Law.P_mono (G:=fun _ => False) fun t ht => hf ht.1) ((Law.P_false _).le.trans hb)
  refine le_trans (Law.P_mono ?_) ((L.P_const F hp).trans (by simp))
  rintro t ⟨T,hn,hm,hf,ht⟩
  have : Nonempty T := hn.to_subtype
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (α:=T) (β:=Fin m) (by simpa using hm)
  let g : Fin m → U := fun i => (Function.invFun e i).val
  have he : univ.image g = T := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact (Function.invFun e i).property
    · intro x hx
      let a : T := ⟨x,hx⟩
      refine mem_image.mpr ⟨e a,mem_univ _,?_⟩
      unfold g
      rw [Function.leftInverse_invFun e.injective a]
  exact ⟨g,by simpa only [F,he] using And.intro hf ht⟩

namespace Lift
variable {S K V : Type} [Field K] [Fintype S] [Fintype K] [Fintype V] {q D : ℕ}

omit [Field K] [Fintype K] in
theorem targets_card (T : Finset (V × Addr K)) (O : (V × Addr K) → (V × Addr K) → Prop)
    (σ : Equiv.Perm (V × Addr K)) (inj : Set.InjOn Prod.fst (T : Set (V × Addr K))) :
    (targets T O σ).card = pairs T T (fun x y => ¬ O (σ x) (σ y)) := by
  unfold targets pairs
  rw [card_image_iff.mpr]
  · congr 1
    ext p
    simp
  · intro x hx y hy eq
    obtain ⟨hx₁,hx₂⟩ := mem_product.mp (mem_filter.mp hx).1
    obtain ⟨hy₁,hy₂⟩ := mem_product.mp (mem_filter.mp hy).1
    have h₁ : x.1.1 = y.1.1 := (Prod.mk.inj eq).1
    have h₂ : x.2.1 = y.2.1 := (Prod.mk.inj eq).2
    exact Prod.ext (inj hx₁ hy₁ h₁) (inj hx₂ hy₂ h₂)

omit [Field K] [Fintype K] in
theorem target_law (G : SimpleGraph S) (T : Finset (V × Addr K))
    (O : (V × Addr K) → (V × Addr K) → Prop) (σ : Equiv.Perm (V × Addr K))
    (size : Size q D) (hs : Fintype.card S = q) (hv : Fintype.card V = n q)
    (hd : ∀ u, D ≤ (univ.filter (G.Adj u)).card)
    (hT : T.card ≤ t q) (inj : Set.InjOn Prod.fst (T : Set (V × Addr K)))
    (refl : ∀ x, O x x)
    (many : Position.u q ≤ (pairs T T (fun x y => ¬O (σ x) (σ y)):ℝ)) :
    cond (trials S V) (prob S V q D) (bad S V)
      (fun W => ¬ Position.u q * d q / (8*(n q:ℝ)) ≤
        ((W ∩ target G (T.image Prod.fst) (targets T O σ)).card:ℝ)) ≤
      Real.exp (-(Position.u q * d q) / (64 * (n q:ℝ))) := by
  let P := targets T O σ
  have hL : (T.image Prod.fst).card ≤ t q := card_image_le.trans hT
  have hp : ∀ e ∈ P, e.1 ∈ T.image Prod.fst ∧ e.2 ∈ T.image Prod.fst := by
    intro e he
    obtain ⟨p,hp,rfl⟩ := mem_image.mp he
    obtain ⟨hx,hy⟩ := mem_product.mp (mem_filter.mp hp).1
    exact ⟨mem_image_of_mem _ hx,mem_image_of_mem _ hy⟩
  have hn : ∀ e ∈ P, e.1 ≠ e.2 := by
    intro e he
    obtain ⟨p,hp,rfl⟩ := mem_image.mp he
    obtain ⟨hx,hy⟩ := mem_product.mp (mem_filter.mp hp).1
    intro heq
    have h := inj hx hy heq
    have ho : ¬ O (σ p.1) (σ p.2) := (mem_filter.mp hp).2
    exact ho (h.symm ▸ refl (σ p.2))
  rw [←targets_card T O σ inj] at many
  have hm := mul_le_mul_of_nonneg_right many (show 0 ≤ d q by unfold d; positivity)
  have hu : Valid (prob S V q D) := (size.rates hs hv).valid
  refine le_trans ?_ ((size.target_tail hs hv hd hL hp hn).trans (Real.exp_le_exp.mpr ?_))
  · unfold cond
    refine div_le_div_of_nonneg_right (pr_mono hu ?_) (pr_nn hu _ _)
    intro W _ he
    exact ⟨(not_le.mp he.1).trans_le (div_le_div_of_nonneg_right hm (by positivity)),he.2⟩
  · exact div_le_div_of_nonneg_right (neg_le_neg hm) (by positivity)

end Lift
end
end PL567
end

section
/- Conditioning a finite law on a legal set, followed by a dependent draw.
   All assertions concern the associated finite sums, with no measurability
   or implicit support assumptions. -/
namespace PL567.Law
open Finset
open scoped Classical
noncomputable section

variable {A : Type} [Fintype A] (D : Law A)

lemma subtype_mass (p : A → Prop) [DecidablePred p] :
    ∑ a : Subtype p, D.prob a.val = D.P p := by
  rw [← Finset.sum_subtype (univ.filter p) (by simp : ∀ a, a ∈ univ.filter p ↔ p a)]
  unfold P E
  simp only [mul_ite,mul_one,mul_zero,sum_filter]

def select (p : A → Prop) [DecidablePred p] (h : D.P (fun a => ¬p a) ≤ 1/2) :
    Law {a // p a} where
  prob a := D.prob a.val / D.P p
  nn a := div_nonneg (D.nn _) (D.P_nn _)
  mass := by
    have pos : 0 < D.P p := by linarith only [D.P_compl p,h]
    rw [← sum_div,D.subtype_mass p,div_self pos.ne']

theorem P_select (p : A → Prop) [DecidablePred p] (h : D.P (fun a => ¬p a) ≤ 1/2)
    (F : A → Prop) :
    (D.select p h).P (fun a => F a.val) ≤ 2 * D.P F := by
  have half : 1/2 ≤ D.P p := by linarith only [D.P_compl p,h]
  have pos : 0 < D.P p := by linarith only [half]
  have eq : (D.select p h).P (fun a => F a.val) = D.P (fun a => p a ∧ F a) / D.P p := by
    unfold P E
    simp only [select,div_mul_eq_mul_div,← sum_div]
    rw [← Finset.sum_subtype (univ.filter p)
      (by simp : ∀ a, a ∈ univ.filter p ↔ p a) (fun a => D.prob a * (if F a then 1 else 0))]
    rw [sum_filter]
    congr 1
    apply sum_congr rfl
    intro a _
    by_cases hp : p a <;> by_cases hf : F a <;> simp [hp,hf]
  rw [eq,div_le_iff₀ pos]
  apply le_trans (Law.P_mono (D:=D) (F:=fun a => p a ∧ F a) (G:=F) fun _ e => e.2)
  linarith only [mul_le_mul_of_nonneg_left half (D.P_nn F)]

theorem P_select_bound (p : A → Prop) [DecidablePred p]
    (h : D.P (fun a => ¬p a) ≤ 1/2) (F : Subtype p → Prop) (G : A → Prop)
    (imp : ∀ a (ha : p a), F ⟨a,ha⟩ → G a) :
    (D.select p h).P F ≤ 2 * D.P G :=
  (P_mono (D:=D.select p h) (F:=F) (G:=fun a => G a.val) (fun a => imp a.val a.property)).trans
    (D.P_select p h G)

variable {B : A → Type} [∀ a, Fintype (B a)] (M : ∀ a, Law (B a))

def bind : Law (Σ a, B a) where
  prob x := D.prob x.1 * (M x.1).prob x.2
  nn x := mul_nonneg (D.nn _) ((M x.1).nn _)
  mass := by
    rw [Fintype.sum_sigma]
    refine Eq.trans ?_ D.mass
    apply sum_congr rfl
    intro a _
    change (∑ y : B a, D.prob a * (M a).prob y) = D.prob a
    rw [←mul_sum,(M a).mass,mul_one]

theorem E_bind (f : (Σ a, B a) → ℝ) :
    (D.bind M).E f = D.E (fun a => (M a).E (fun b => f ⟨a,b⟩)) := by
  unfold E
  rw [Fintype.sum_sigma]
  simp only [bind,mul_assoc,mul_sum]

theorem P_bind (F : (Σ a, B a) → Prop) :
    (D.bind M).P F = D.E (fun a => (M a).P (fun b => F ⟨a,b⟩)) := E_bind ..

theorem P_bind_bound (F : (Σ a, B a) → Prop) {b : ℝ}
    (localBound : ∀ a, (M a).P (fun x => F ⟨a,x⟩) ≤ b) : (D.bind M).P F ≤ b :=
  (D.P_bind M F).le.trans ((E_mono (D:=D) (g:=fun _ => b) localBound).trans (D.E_const b).le)

theorem P_bind_except (F : (Σ a, B a) → Prop) (G : A → Prop) {b : ℝ}
    (b0 : 0 ≤ b) (localBound : ∀ a, ¬G a → (M a).P (fun x => F ⟨a,x⟩) ≤ b) :
    (D.bind M).P F ≤ D.P G + b := by
  rw [D.P_bind]
  refine le_trans (E_mono (g:=fun a => (if G a then 1 else 0) + b) ?_) ?_
  · intro a
    by_cases h : G a
    · rw [ite_eq_left h]
      exact ((M a).P_le _).trans (le_add_of_nonneg_right b0)
    · rw [ite_eq_right h,zero_add]
      exact localBound a h
  · rw [D.E_add,D.E_const];exact le_rfl

end
end PL567.Law
end

section
/- The trials and forbidden event supports for Liu §§5.1–5.2.
   Each prohibited support has a short witness after removing ANY edge.
   We condition away all such supports, which in particular includes both
   forbidden pairs and triangles. -/
namespace PL567.Frame
open Finset
open scoped Classical
noncomputable section
variable {U V : Type} [Fintype U] [DecidableEq U] (p : Frame U V)

def trials : Finset (Sym2 U) :=
  ((univ ×ˢ univ).filter fun a : U × U => p.Candidate a.1 a.2).image fun a => s(a.1,a.2)

def B (z : Finset (Sym2 U)) : SimpleGraph U where
  Adj x y := p.Candidate x y ∧ s(x,y) ∈ z
  symm := ⟨fun x y h => ⟨h.1.symm,Sym2.eq_swap (a:=x) (b:=y) ▸ h.2⟩⟩
  loopless := ⟨fun _ h => h.1.1.1 rfl⟩

def mixed (x y : U) : Finset U := univ.filter fun w => p.Link x w ∧ p.Candidate y w
def double (x y : U) : Finset U := univ.filter fun w => p.Candidate x w ∧ p.Candidate y w
def oneStep (x y : U) : Finset (Finset (Sym2 U)) :=
  (p.mixed x y).image fun w => {s(y,w)}
def twoStep (x y : U) : Finset (Finset (Sym2 U)) :=
  (p.double x y).image fun w => {s(x,w),s(y,w)}

def W (x y : U) : Finset (Finset (Sym2 U)) :=
  p.oneStep x y ∪ p.oneStep y x ∪ p.twoStep x y

def forbid : Finset (Finset (Sym2 U)) :=
  p.trials.powerset.filter fun b =>
    b.Nonempty ∧ ∀ x y, s(x,y) ∈ b → b.erase s(x,y) ∈ p.W x y

variable {p} {x y w : U} {b z : Finset (Sym2 U)}

@[simp] theorem mem_trials : s(x,y) ∈ p.trials ↔ p.Candidate x y := by
  constructor
  · intro h
    obtain ⟨⟨u,v⟩,hm,eq⟩ := mem_image.mp h
    have huv : p.Candidate u v := (mem_filter.mp hm).2
    rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact huv
    · exact huv.symm
  · intro h
    exact mem_image.mpr ⟨(x,y),mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _,mem_univ _⟩,h⟩,rfl⟩

theorem mem_oneStep :
    b ∈ p.oneStep x y ↔ ∃ w, (p.Link x w ∧ p.Candidate y w) ∧ {s(y,w)}=b := by
  simp [oneStep,mixed]

theorem mem_twoStep :
    b ∈ p.twoStep x y ↔ ∃ w, (p.Candidate x w ∧ p.Candidate y w) ∧ {s(x,w),s(y,w)}=b := by
  simp [twoStep,double]

theorem W_left (l : p.Link x w) (c : p.Candidate y w) : {s(y,w)} ∈ p.W x y :=
  mem_union.mpr (.inl (mem_union.mpr (.inl (mem_oneStep.mpr ⟨w,⟨l,c⟩,rfl⟩))))

theorem W_right (l : p.Link y w) (c : p.Candidate x w) : {s(x,w)} ∈ p.W x y :=
  mem_union.mpr (.inl (mem_union.mpr (.inr (mem_oneStep.mpr ⟨w,⟨l,c⟩,rfl⟩))))

theorem W_both (c : p.Candidate x w) (d : p.Candidate y w) : {s(x,w),s(y,w)} ∈ p.W x y :=
  mem_union.mpr (.inr (mem_twoStep.mpr ⟨w,⟨c,d⟩,rfl⟩))

theorem W_swap (hb : b ∈ p.W x y) : b ∈ p.W y x := by
  rcases mem_union.mp hb with h|h
  · exact mem_union.mpr (.inl (by rw [union_comm];exact h))
  · obtain ⟨w,⟨c,d⟩,rfl⟩ := mem_twoStep.mp h
    rw [pair_comm]
    exact W_both d c

theorem W_subset (hb : b ∈ p.W x y) : b ⊆ p.trials := by
  rcases mem_union.mp hb with h|h
  · rcases mem_union.mp h with h|h <;>
      obtain ⟨w,⟨_,d⟩,rfl⟩ := mem_oneStep.mp h <;>
      exact singleton_subset_iff.mpr (mem_trials.mpr d)
  · obtain ⟨w,⟨c,d⟩,rfl⟩ := mem_twoStep.mp h
    exact insert_subset (mem_trials.mpr c) (singleton_subset_iff.mpr (mem_trials.mpr d))

theorem W_nonempty (hb : b ∈ p.W x y) : b.Nonempty := by
  rcases mem_union.mp hb with h|h
  · rcases mem_union.mp h with h|h <;>
      obtain ⟨w,_,rfl⟩ := mem_oneStep.mp h <;> exact singleton_nonempty _
  · obtain ⟨w,_,rfl⟩ := mem_twoStep.mp h
    exact insert_nonempty _ _

theorem Path.witness (h : p.Path (p.B z) x y w) :
    ∃ b ∈ p.W x y, b ⊆ z ∧ b ⊆ {s(x,w),s(y,w)} := by
  rcases h with ⟨l,c,e⟩|⟨l,c,e⟩|⟨⟨c,e⟩,⟨d,f⟩⟩
  · exact ⟨_,W_left l c,singleton_subset_iff.mpr e,by simp⟩
  · exact ⟨_,W_right l c,singleton_subset_iff.mpr e,by simp⟩
  · exact ⟨_,W_both c d,insert_subset e (singleton_subset_iff.mpr f),Subset.refl _⟩

omit [Fintype U] [DecidableEq U] in
lemma Candidate.ne (h : p.Candidate x y) : x ≠ y := fun e => h.1.1 (congrArg p.label e)

omit [Fintype U] [DecidableEq U] in
lemma Link.ne (h : p.Link x y) : x ≠ y := fun e => h.f.ne (congrArg p.label e.symm)

theorem forbid_pair (l : p.Link x y) (a : p.Candidate x w) (b : p.Candidate y w) :
    {s(x,w),s(y,w)} ∈ p.forbid := by
  have hne : s(x,w) ≠ s(y,w) := by simp [a.ne,l.ne]
  refine mem_filter.mpr ⟨mem_powerset.mpr (W_subset (W_both a b)),insert_nonempty _ _,?_⟩
  intro u v h
  rcases mem_insert.mp h with e|e
  · have hh : ({s(x,w),s(y,w)} : Finset (Sym2 U)).erase s(x,w) ∈ p.W x w := by
      simpa [hne,Sym2.eq_swap (a:=w) (b:=y)] using W_left l b.symm
    rw [e]
    rcases Sym2.eq_iff.mp e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hh
    · exact W_swap hh
  · have hh : ({s(x,w),s(y,w)} : Finset (Sym2 U)).erase s(y,w) ∈ p.W y w := by
      simpa [erase_insert_of_ne hne,Sym2.eq_swap (a:=w) (b:=x)] using W_left l.symm a.symm
    replace e := mem_singleton.mp e
    rw [e]
    rcases Sym2.eq_iff.mp e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hh
    · exact W_swap hh

theorem forbid_tri (a : p.Candidate x y) (b : p.Candidate x w) (c : p.Candidate y w) :
    {s(x,y),s(x,w),s(y,w)} ∈ p.forbid := by
  have h₁ : s(x,y) ≠ s(x,w) := by simp [c.ne,b.ne]
  have h₂ : s(x,y) ≠ s(y,w) := by simp [a.ne,b.ne]
  have h₃ : s(x,w) ≠ s(y,w) := by simp [a.ne,b.ne]
  let T : Finset (Sym2 U) := {s(x,y),s(x,w),s(y,w)}
  refine mem_filter.mpr ⟨mem_powerset.mpr
    (insert_subset (mem_trials.mpr a) (W_subset (W_both b c))),insert_nonempty _ _,?_⟩
  intro u v h
  rcases mem_insert.mp h with e|e
  · have hh : T.erase s(x,y) ∈ p.W x y := by simpa [T,h₁,h₂] using W_both b c
    rw [e]
    rcases Sym2.eq_iff.mp e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hh
    · exact W_swap hh
  rcases mem_insert.mp e with e|e
  · have hh : T.erase s(x,w) ∈ p.W x w := by
      simpa [T,erase_insert_of_ne h₁,h₃,Sym2.eq_swap (a:=w) (b:=y)] using W_both a c.symm
    rw [e]
    rcases Sym2.eq_iff.mp e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hh
    · exact W_swap hh
  · have hh : T.erase s(y,w) ∈ p.W y w := by
      simpa [T,erase_insert_of_ne h₂,erase_insert_of_ne h₃,Sym2.eq_swap (a:=y) (b:=x),Sym2.eq_swap (a:=w) (b:=x)] using W_both a.symm b.symm
    replace e := mem_singleton.mp e
    rw [e]
    rcases Sym2.eq_iff.mp e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hh
    · exact W_swap hh

theorem supplement (h : avoid p.forbid z) : Supplement p.J (p.B z) := by
  constructor
  · intro x y e
    exact ⟨e.1.2.2.1,e.1.2.2.2.1,e.1.2.2.2.2.2⟩
  · rintro x y l ⟨w,a,b⟩
    exact h _ (forbid_pair l a.1 b.1) (insert_subset a.2 (singleton_subset_iff.mpr b.2))
  · rintro x y a ⟨w,b,c⟩
    exact h _ (forbid_tri a.1 b.1 c.1)
      (insert_subset a.2 (insert_subset b.2 (singleton_subset_iff.mpr c.2)))

end
end PL567.Frame
end

section
/- Elementary fibre counting for Liu §§5.1–5.2. -/
namespace PL567.Frame
open Finset
open scoped Classical
noncomputable section
variable {U V : Type} [Fintype U] [Fintype V] {p : Frame U V} {q : ℕ} {x y : U}

omit [Fintype U] [Fintype V] in
lemma card_cover {I J : Type} (A : Finset I) (D : Finset J) (B : J → Finset I)
    (hc : ∀ i ∈ A, ∃ j ∈ D, i ∈ B j)
    {a b : ℝ} (hd : (D.card:ℝ) ≤ a) (hb : ∀ j ∈ D, ((B j).card:ℝ) ≤ b) (h0 : 0 ≤ b) :
    (A.card:ℝ) ≤ a * b := by
  have hsub : A ⊆ D.biUnion B := by
    intro i hi; exact mem_biUnion.mpr (hc i hi)
  calc
    _ ≤ ((∑ j ∈ D, (B j).card : ℕ):ℝ) := Nat.cast_le.mpr
      ((card_le_card hsub).trans card_biUnion_le)
    _ ≤ ∑ _j ∈ D, b := by rw [Nat.cast_sum];exact sum_le_sum hb
    _ = (D.card:ℝ) * b := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hd h0

omit [Fintype U] [Fintype V] in
lemma cover_union {I : Type} (A B C : Finset I) (hc : ∀ i ∈ A, i ∈ B ∨ i ∈ C)
    {a b : ℝ} (hb : (B.card:ℝ) ≤ a) (hc' : (C.card:ℝ) ≤ b) :
    (A.card:ℝ) ≤ a + b := by
  have hsub : A ⊆ B ∪ C := fun i hi => mem_union.mpr (hc i hi)
  have he := (card_le_card hsub).trans (card_union_le B C)
  exact le_trans (by exact_mod_cast he : (A.card:ℝ) ≤ (B.card:ℝ)+C.card) (add_le_add hb hc')

lemma Profile.fan (h : p.Profile q) (z : V) :
    ((univ.filter (p.F z)).card : ℝ) ≤ Scale.D0 q * Scale.M q := by
  refine card_cover _ (univ.filter (p.P.Adj z))
    (fun w => univ.filter fun x => p.label x=w) ?_ (h.degree z) ?_ (by positivity)
  · intro x hx
    exact ⟨p.label x,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩,
      mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  · intro w _
    rw [h.fiber]

lemma Profile.two (h : p.Profile q) (x : U) :
    ((univ.filter fun y => ∃ z, p.P.Adj (p.label x) z ∧ p.F z y).card : ℝ)
      ≤ Scale.D0 q ^ 2 * Scale.M q := by
  rw [sq,mul_assoc]
  refine card_cover _ (univ.filter (p.P.Adj (p.label x)))
    (fun z => univ.filter (p.F z)) ?_ (h.degree _) (fun z _ => h.fan z)
      (by unfold Scale.D0 Scale.d;positivity)
  intro y hy
  obtain ⟨z,e,f⟩ := (mem_filter.mp hy).2
  exact ⟨z,mem_filter.mpr ⟨mem_univ _,e⟩,mem_filter.mpr ⟨mem_univ _,f⟩⟩

lemma Profile.candidate_card (h : p.Profile q) (x : U) :
    ((univ.filter (p.Candidate x)).card : ℝ) ≤ Scale.D0 q ^ 2 * Scale.M q := by
  apply le_trans _ (h.two x)
  apply Nat.cast_le.mpr
  refine card_le_card ?_
  intro y hy
  obtain ⟨z,a,b⟩ := (mem_filter.mp hy).2.2.1
  exact mem_filter.mpr ⟨mem_univ _,z,(p.sub a).symm,p.sub b⟩

lemma Profile.double_card (h : p.Profile q) (x y : U) :
    ((p.double x y).card : ℝ) ≤ Scale.D0 q ^ 2 * Scale.M q := by
  apply le_trans _ (h.candidate_card x)
  exact Nat.cast_le.mpr (card_le_card (fun _ hw =>
    mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hw).2.1⟩))

lemma Profile.link_card (h : p.Profile q) (x : U) :
    ((univ.filter (p.Link x)).card : ℝ) ≤ Scale.D0 q * (2*(Scale.b q:ℝ)^2) := by
  refine card_cover _ (univ.filter (p.P.Adj (p.label x)))
    (fun z => univ.filter fun w => p.label w=z ∧ p.Link x w) ?_ (h.degree _) ?_ (by positivity)
  · intro w hw
    have e : p.Link x w := (mem_filter.mp hw).2
    exact ⟨p.label w,mem_filter.mpr ⟨mem_univ _,e.symm.f⟩,mem_filter.mpr ⟨mem_univ _,rfl,e⟩⟩
  · intro z _
    exact_mod_cast h.per x z

lemma Profile.mixed_card (h : p.Profile q) (a : p.Apart x y) :
    ((p.mixed x y).card : ℝ) ≤ (Scale.d q/(q:ℝ)^17) * (2*(Scale.b q:ℝ)^2) := by
  refine card_cover _ (univ.filter fun z => p.P.Adj (p.label x) z ∧ EE p.P z (p.label y))
    (fun z => univ.filter fun w => p.label w=z ∧ p.Link x w) ?_ (h.transfer a.1 a.2) ?_
      (by positivity)
  · intro w hw
    obtain ⟨l,c⟩ := (mem_filter.mp hw).2
    obtain ⟨z,yz,wz⟩ := c.2.1
    exact ⟨p.label w,mem_filter.mpr ⟨mem_univ _,l.symm.f,z,(p.sub wz).symm,(p.sub yz).symm⟩,
      mem_filter.mpr ⟨mem_univ _,rfl,l⟩⟩
  · intro z _
    exact_mod_cast h.per x z

end
end PL567.Frame
end

section
/- Explicit checks of Liu equations (17)–(20). -/
namespace PL567.Scale
noncomputable section
variable {q : ℕ}

def suppCap (q : ℕ) : ℝ := (t q:ℝ)/(q:ℝ)^15
def fund (q : ℕ) : ℝ := D0 q ^ 2 * M q
def fringe (q : ℕ) : ℝ := (d q/(q:ℝ)^17) * (2*(b q:ℝ)^2)
def linkCap (q : ℕ) : ℝ := D0 q * (2*(b q:ℝ)^2)

lemma monotone_pow (hq : 64 ≤ q) {u v : ℝ} (he : u ≤ v) :
    (q:ℝ)^u ≤ (q:ℝ)^v :=
  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1≤q by omega)) he

lemma factor (hq : 64 ≤ q) {u v : ℝ} (he : u + 1/2 ≤ v) :
    8 * (q:ℝ)^u ≤ (q:ℝ)^v := by
  have hp : (0:ℝ)<q := by exact_mod_cast (show 0<q by omega)
  have hs : (8:ℝ) ≤ (q:ℝ)^((1:ℝ)/2) := by
    rw [← Real.sqrt_eq_rpow]
    exact (Real.le_sqrt (by norm_num) hp.le).mpr (by norm_num; exact_mod_cast hq)
  apply le_trans _ (monotone_pow hq he)
  rw [Real.rpow_add hp,mul_comm]
  exact mul_le_mul_of_nonneg_left hs (by positivity)

lemma supp_upper (hq : 64 ≤ q) :
    supp q ≤ (q:ℝ)^((-32999:ℝ)/100) := by
  have hp : (0:ℝ)<q := by exact_mod_cast (show 0<q by omega)
  have hx : 0 < x q := by unfold x;positivity
  unfold supp
  apply le_trans (div_le_div_of_nonneg_left (by positivity) hx (x_le q))
  unfold x
  rw [← Real.rpow_natCast (q:ℝ) 6,← Real.rpow_sub hp]
  exact monotone_pow hq (by norm_num [eta])

lemma supp_valid (hq : 64 ≤ q) {I : Type} : PL567.Valid (fun _ : I => supp q) := by
  intro _
  refine ⟨by unfold supp;positivity, (supp_upper hq).trans ?_⟩
  simpa using (monotone_pow hq (by norm_num : (-32999:ℝ)/100 ≤ 0))

lemma fund_eq (hq : 64 ≤ q) : fund q=(q:ℝ)^((6502:ℝ)/10) := by
  have hp : (0:ℝ)<q := by exact_mod_cast (show 0<q by omega)
  rw [fund,D0_eq (by omega),M_eq,Nat.cast_pow,← Real.rpow_mul_natCast hp.le,
    ← Real.rpow_add_natCast hp.ne']
  congr 1;norm_num

lemma fringe_eq (hq : 64 ≤ q) : fringe q=2*(q:ℝ)^((3191:ℝ)/10) := by
  have hp : (0:ℝ)<q := by exact_mod_cast (show 0<q by omega)
  rw [fringe,d,b,Nat.cast_pow,← pow_mul,mul_left_comm,← Real.rpow_sub_natCast hp.ne',
    ← Real.rpow_add_natCast hp.ne']
  congr 2;norm_num

lemma linkCap_eq (hq : 64 ≤ q) : linkCap q=2*(q:ℝ)^((3371:ℝ)/10) := by
  have hp : (0:ℝ)<q := by exact_mod_cast (show 0<q by omega)
  rw [linkCap,D0_eq (by omega),b,Nat.cast_pow,← pow_mul,mul_left_comm,
    ← Real.rpow_add_natCast hp.ne']
  congr 2;norm_num

lemma path_estimate (hq : 64 ≤ q) :
    fringe q*supp q + fringe q*supp q + fund q*supp q^2 ≤ 1/(q:ℝ)^9 := by
  have hp : (0:ℝ)<q := by exact_mod_cast (show 0<q by omega)
  have hs := supp_upper hq
  have hf : fringe q*supp q ≤ 2*(q:ℝ)^((-19:ℝ)/2) := by
    rw [fringe_eq hq]
    refine le_trans (mul_le_mul_of_nonneg_left hs (by positivity)) ?_
    rw [mul_assoc,← Real.rpow_add hp]
    exact mul_le_mul_of_nonneg_left (monotone_pow hq (by norm_num)) (by norm_num)
  have hu : fund q*supp q^2 ≤ (q:ℝ)^((-19:ℝ)/2) := by
    rw [fund_eq hq]
    refine le_trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by unfold supp; positivity) hs 2) (by positivity)) ?_
    rw [← Real.rpow_mul_natCast hp.le,← Real.rpow_add hp]
    exact monotone_pow hq (by norm_num)
  have he := factor hq (by norm_num : (-19:ℝ)/2 + 1/2 ≤ -9)
  rw [Real.rpow_neg hp.le,show (9:ℝ)=↑(9:ℕ) by norm_num,Real.rpow_natCast,← one_div] at he
  linarith only [hf,hu,he,show 0 ≤ (q:ℝ)^((-19:ℝ)/2) by positivity]

lemma cap_estimate (hq : 64 ≤ q) : 4 * (fund q * supp q) ≤ suppCap q := by
  have hp : (0:ℝ)<q := by exact_mod_cast (show 0<q by omega)
  unfold suppCap
  apply le_trans _ (div_le_div_of_nonneg_right (x_le q) (by positivity))
  rw [fund_eq hq,x,← Real.rpow_sub_natCast hp.ne']
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (supp_upper hq) (by positivity)) (by norm_num : (0:ℝ) ≤ 4))
  rw [← Real.rpow_add hp]
  exact le_trans (mul_le_mul_of_nonneg_right (by norm_num : (4:ℝ) ≤ 8) (by positivity))
    (factor hq (by norm_num [eta]))

lemma cap_upper (hq : 64 ≤ q) : suppCap q ≤ 2*(q:ℝ)^((321:ℝ)) := by
  have hp : (0:ℝ)<q := by exact_mod_cast (show 0<q by omega)
  unfold suppCap
  apply le_trans (div_le_div_of_nonneg_right (t_le_two (show 1≤q by omega)) (by positivity))
  rw [x,mul_div_assoc,← Real.rpow_sub_natCast hp.ne']
  exact mul_le_mul_of_nonneg_left (monotone_pow hq (by norm_num [eta])) (by norm_num)
end
end PL567.Scale
end

section
/- Equations (18), (19), Liu §5.1 and the one-pair witness budget of §5.2. -/
namespace PL567.Frame
open Finset
open scoped Classical
noncomputable section
variable {U V : Type} [Fintype U] [Fintype V] [DecidableEq U] {p : Frame U V} {q : ℕ} {x y : U}

private lemma union_bound {I : Type} [DecidableEq I] (f : I → ℝ) (hf : ∀ i, 0 ≤ f i)
    (A B : Finset I) {a b : ℝ} (ha : ∑ i ∈ A, f i ≤ a) (hb : ∑ i ∈ B, f i ≤ b) :
    ∑ i ∈ A ∪ B, f i ≤ a + b := by
  have h : 0 ≤ ∑ i ∈ A ∩ B, f i := sum_nonneg (fun i _ => hf i)
  linarith only [h,ha,hb,show ∑ i ∈ A ∪ B, f i + ∑ i ∈ A ∩ B, f i = ∑ i ∈ A, f i + ∑ i ∈ B, f i from sum_union_inter]

lemma Profile.one_cost (h : p.Profile q) (a : p.Apart x y) :
    ∑ b ∈ p.oneStep x y, cost p.trials (fun _ => Scale.supp q) b ≤ Scale.fringe q*Scale.supp q := by
  have hc : ((p.oneStep x y).card:ℝ) ≤ Scale.fringe q :=
    le_trans (Nat.cast_le.mpr card_image_le) (h.mixed_card a)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hc (by unfold Scale.supp; positivity))
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun b hb => ?_
  obtain ⟨w,⟨_,c⟩,rfl⟩ := mem_oneStep.mp hb
  rw [cost_prod (singleton_subset_iff.mpr (mem_trials.mpr c))]
  simp

lemma Profile.two_cost (h : p.Profile q) (a : p.Apart x y) :
    ∑ b ∈ p.twoStep x y, cost p.trials (fun _ => Scale.supp q) b ≤ Scale.fund q*Scale.supp q^2 := by
  have hc : ((p.twoStep x y).card:ℝ) ≤ Scale.fund q :=
    le_trans (Nat.cast_le.mpr card_image_le) (h.double_card x y)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hc (sq_nonneg _))
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun b hb => ?_
  obtain ⟨w,⟨c,d⟩,rfl⟩ := mem_twoStep.mp hb
  have hxy : x ≠ y := fun e => a.1 (congrArg p.label e)
  have hne : s(x,w) ≠ s(y,w) := by simp [hxy,c.ne]
  rw [cost_prod (W_subset (W_both c d)),prod_const,card_pair hne]

lemma Profile.w_cost (h : p.Profile q) (hq : 64 ≤ q) (a : p.Apart x y) :
    ∑ b ∈ p.W x y, cost p.trials (fun _ => Scale.supp q) b ≤ 1/(q:ℝ)^9 := by
  let f := cost p.trials (fun _ => Scale.supp q)
  have hf : ∀ b, 0 ≤ f b := cost_nn (Scale.supp_valid hq) _
  exact le_trans (union_bound f hf _ _
    (union_bound f hf _ _ (h.one_cost a) (h.one_cost a.symm)) (h.two_cost a))
    (Scale.path_estimate hq)

lemma Profile.supp_budget (h : p.Profile q) (hq : 64 ≤ q) :
    Budget p.trials (fun _ => Scale.supp q) p.forbid (1/(q:ℝ)^9) := by
  let c := cost p.trials (fun _ => Scale.supp q)
  have hc : ∀ b, 0 ≤ c b := cost_nn (Scale.supp_valid hq) _
  have hp : 0 ≤ Scale.supp q := by unfold Scale.supp;positivity
  refine ⟨fun b hb => (mem_filter.mp hb).2.1,?_⟩
  intro i
  by_cases hi : i ∈ p.trials
  · obtain ⟨⟨x,y⟩,hx,rfl⟩ := mem_image.mp hi
    have hxy : p.Candidate x y := (mem_filter.mp hx).2
    let A := p.forbid.filter fun b => s(x,y) ∈ b
    let f := fun b : Finset (Sym2 U) => b.erase s(x,y)
    have hf : ∀ b ∈ A, insert s(x,y) (f b) = b :=
      fun b hb => insert_erase (mem_filter.mp hb).2
    have hj : Set.InjOn f A := by
      intro b hb d hd e
      exact (hf b hb).symm.trans ((congrArg (insert s(x,y)) e).trans (hf d hd))
    have hu : A.image f ⊆ p.W x y := by
      intro b hb
      obtain ⟨b,hb₀,rfl⟩ := mem_image.mp hb
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hb₀
      exact (mem_filter.mp h₁).2.2 _ _ h₂
    change ∑ b ∈ A, c b ≤ _
    calc
      _ = (∑ b ∈ A.image f, c b) * Scale.supp q := by
        rw [sum_image hj,sum_mul]
        refine sum_congr rfl fun b hb => ?_
        have hs := mem_powerset.mp (mem_filter.mp (mem_filter.mp hb).1).1
        have hh : f b ⊆ p.trials := (erase_subset _ _).trans hs
        unfold c
        rw [cost_prod hs,cost_prod hh,mul_comm]
        nth_rw 1 [← hf b hb]
        rw [prod_insert (show s(x,y) ∉ f b from notMem_erase _ _)]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((sum_le_sum_of_subset_of_nonneg hu (fun b _ _ => hc b)).trans (h.w_cost hq hxy.1)) hp
  · have he : (p.forbid.filter fun b => i ∈ b) = ∅ := by
      refine eq_empty_of_forall_notMem fun b hb => ?_
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hb
      exact hi (mem_powerset.mp (mem_filter.mp h₁).1 h₂)
    rw [he,sum_empty]
    positivity

lemma Profile.supp_degree (h : p.Profile q) (hq : 64 ≤ q) (x : U) :
    cond p.trials (fun _ => Scale.supp q) p.forbid
      (fun z => Scale.suppCap q ≤ ((univ.filter ((p.B z).Adj x)).card : ℝ))
      ≤ Real.exp (-(Scale.suppCap q)/2) := by
  let A := univ.filter (p.Candidate x)
  let I := A.image fun y => s(x,y)
  have hs : I ⊆ p.trials := by
    intro b hb
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    exact mem_trials.mpr (mem_filter.mp hy).2
  have hI : (I.card:ℝ) ≤ Scale.fund q :=
    le_trans (Nat.cast_le.mpr card_image_le) (h.candidate_card x)
  have ht : 4 * ∑ _i ∈ I, Scale.supp q ≤ Scale.suppCap q := by
    rw [sum_const,nsmul_eq_mul]
    exact le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hI (by unfold Scale.supp;positivity)) (by norm_num))
      (Scale.cap_estimate hq)
  have hp : Valid (fun _ : Sym2 U => Scale.supp q) := Scale.supp_valid hq
  refine le_trans ?_ (cond_upper hp p.forbid hs ht)
  unfold cond
  apply div_le_div_of_nonneg_right _ (pr_nn hp _ _)
  refine pr_mono hp ?_
  intro z _ hz
  have he : (univ.filter ((p.B z).Adj x)).card ≤ (z ∩ I).card := by
    refine card_le_card_of_injOn (fun y => s(x,y)) ?_ ?_
    · intro y hy
      have hxy := (mem_filter.mp hy).2
      exact mem_inter.mpr ⟨hxy.2,mem_image.mpr ⟨y,
        mem_filter.mpr ⟨mem_univ _,hxy.1⟩,rfl⟩⟩
    · intro y _ w _ h
      rcases Sym2.eq_iff.mp h with a|a
      · exact a.2
      · exact a.2.trans a.1
  exact ⟨hz.1.trans (Nat.cast_le.mpr he),hz.2⟩

end
end PL567.Frame
end

section
/- The maximum degree of the blocking relation, Liu §5.2 (20). -/

namespace PL567
open Finset
open scoped Classical
noncomputable section

namespace Scale
lemma blocked_estimate {q : ℕ} (hq : 256 ≤ q) :
    (((M q:ℝ) + D0 q * M q) + fund q) +
      (linkCap q * suppCap q + (suppCap q * linkCap q + suppCap q * suppCap q)) ≤
      (N q:ℝ) / (q:ℝ)^13 := by
  have hq' : 64 ≤ q := by omega
  have hp : (0:ℝ)<q := by exact_mod_cast (show 0<q by omega)
  let r := (q:ℝ)^((6581:ℝ)/10)
  have hr : 0 ≤ r := by unfold r;positivity
  have hm : (M q:ℝ) ≤ r := by
    rw [M_eq,Nat.cast_pow,← Real.rpow_natCast]
    exact monotone_pow hq' (by norm_num)
  have hd : D0 q * M q ≤ r := by
    rw [D0_eq (by omega),M_eq,Nat.cast_pow,← Real.rpow_add_natCast hp.ne']
    exact monotone_pow hq' (by norm_num)
  have hf : fund q ≤ r := by
    rw [fund_eq hq']
    exact monotone_pow hq' (by norm_num)
  have hl : linkCap q * suppCap q ≤ 4 * r := by
    rw [linkCap_eq hq']
    refine le_trans (mul_le_mul_of_nonneg_left (cap_upper hq') (by positivity)) ?_
    calc
      _ = 4*((q:ℝ)^((3371:ℝ)/10) * (q:ℝ)^(321:ℝ)) := by ring
      _ ≤ 4*r := by
        rw [← Real.rpow_add hp]
        exact mul_le_mul_of_nonneg_left (monotone_pow hq' (by norm_num)) (by norm_num)
  have hs : suppCap q * suppCap q ≤ 4*r := by
    have hn : 0 ≤ suppCap q := by unfold suppCap;positivity
    refine le_trans (mul_self_le_mul_self hn (cap_upper hq')) ?_
    calc
      _ = 4*((q:ℝ)^(321:ℝ) * (q:ℝ)^(321:ℝ)) := by ring
      _ ≤ _ := by
        rw [← Real.rpow_add hp]
        exact mul_le_mul_of_nonneg_left (monotone_pow hq' (by norm_num)) (by norm_num)
  have h16 : 16*r ≤ (N q:ℝ)/(q:ℝ)^13 := by
    have hu : (16:ℝ) ≤ (q:ℝ)^((1:ℝ)/2) := by
      rw [← Real.sqrt_eq_rpow]
      exact (Real.le_sqrt (by norm_num) hp.le).mpr (by norm_num; exact_mod_cast hq)
    apply le_trans (mul_le_mul_of_nonneg_right hu hr)
    unfold r
    rw [N_eq,Nat.cast_pow,← Real.rpow_add hp,← Real.rpow_natCast (q:ℝ) 672,← Real.rpow_sub_natCast hp.ne']
    exact monotone_pow hq' (by norm_num)
  linarith only [hm,hd,hf,hl,hs,hr,h16]
end Scale

namespace Frame
variable {U V : Type} [Fintype U] [Fintype V] {p : Frame U V} {q : ℕ}

lemma Profile.near_card (h : p.Profile q) (x : U) :
    ((univ.filter (fun y => ¬p.Apart x y)).card:ℝ)
       ≤ (Scale.M q:ℝ) + Scale.D0 q * Scale.M q := by
  refine cover_union _ (univ.filter fun y => p.label y = p.label x) (univ.filter (p.F (p.label x)))
    ?_ (by rw [h.fiber]) (h.fan _)
  intro y hy
  by_cases he : p.label x = p.label y
  · exact .inl (mem_filter.mpr ⟨mem_univ _,he.symm⟩)
  · exact .inr (mem_filter.mpr ⟨mem_univ _,by
      by_contra hh; exact (mem_filter.mp hy).2 ⟨he,hh⟩⟩)

omit [Fintype V] in
lemma paths_count (r s : U → U → Prop) {a b : ℝ}
    (hr : ∀ x, ((univ.filter (r x)).card:ℝ) ≤ a)
    (hs : ∀ x, ((univ.filter (s x)).card:ℝ) ≤ b)
    (sym : ∀ ⦃x y⦄, s x y → s y x) (x : U) :
    ((univ.filter fun y => ∃ w, r x w ∧ s y w).card : ℝ) ≤ a*b := by
  refine card_cover _ (univ.filter (r x)) (fun w => univ.filter (s w)) ?_ (hr _)
    (fun w _ => hs w) ((Nat.cast_nonneg _).trans (hs x))
  intro y hy
  obtain ⟨w,hw,hw'⟩ := (mem_filter.mp hy).2
  exact ⟨w,mem_filter.mpr ⟨mem_univ _,hw⟩,mem_filter.mpr ⟨mem_univ _,sym hw'⟩⟩

lemma Profile.paths_card (h : p.Profile q) {G : SimpleGraph U}
    (hg : ∀ x, ((univ.filter (G.Adj x)).card:ℝ) ≤ Scale.suppCap q) (x : U) :
    ((univ.filter fun y => ∃ w, p.Path G x y w).card:ℝ) ≤
      Scale.linkCap q * Scale.suppCap q +
        (Scale.suppCap q * Scale.linkCap q + Scale.suppCap q * Scale.suppCap q) := by
  let A := univ.filter fun y => ∃ w, p.Link x w ∧ G.Adj y w
  let D := univ.filter fun y => ∃ w, G.Adj x w ∧ p.Link y w
  let E := univ.filter fun y => ∃ w, G.Adj x w ∧ G.Adj y w
  have hd := paths_count G.Adj p.Link hg h.link_card (fun _ _ => Link.symm) x
  have he := paths_count G.Adj G.Adj hg hg (fun _ _ h => h.symm) x
  have ha := paths_count p.Link G.Adj h.link_card hg (fun _ _ h => h.symm) x
  refine cover_union _ A (D ∪ E) ?_ ha (cover_union _ D E (fun _ hh => mem_union.mp hh) hd he)
  intro y hy
  obtain ⟨w,hw⟩ := (mem_filter.mp hy).2
  rcases hw with a|b|c
  · exact .inl (mem_filter.mpr ⟨mem_univ _,w,a⟩)
  · exact .inr (mem_union.mpr (.inl (mem_filter.mpr ⟨mem_univ _,w,b.symm⟩)))
  · exact .inr (mem_union.mpr (.inr (mem_filter.mpr ⟨mem_univ _,w,c⟩)))

lemma Profile.blocked_degree (h : p.Profile q) (hq : 256 ≤ q) {G : SimpleGraph U}
    (hg : ∀ x, ((univ.filter (G.Adj x)).card:ℝ) ≤ Scale.suppCap q) (x : U) :
    ((univ.filter (p.Blocked G x)).card:ℝ) ≤ (Scale.N q:ℝ)/(q:ℝ)^13 := by
  let A := univ.filter fun y => ¬p.Apart x y
  let B := univ.filter fun y => ∃ z, p.P.Adj (p.label x) z ∧ p.F z y
  let C := univ.filter fun y => ∃ w, p.Path G x y w
  refine le_trans (cover_union _ (A ∪ B) C ?_
    (cover_union _ A B (fun _ hb => mem_union.mp hb) (h.near_card x) (h.two x))
    (h.paths_card hg x)) (Scale.blocked_estimate hq)
  intro y hy
  rcases (mem_filter.mp hy).2 with a | ⟨z,⟨a,b⟩|⟨a,b⟩⟩ | c
  · exact .inl (mem_union.mpr (.inl (mem_filter.mpr ⟨mem_univ _,a⟩)))
  · exact .inl (mem_union.mpr (.inr (mem_filter.mpr ⟨mem_univ _,z,(p.sub a).symm,b⟩)))
  · exact .inl (mem_union.mpr (.inr (mem_filter.mpr ⟨mem_univ _,z,(show p.P.Adj _ _ from b).symm,p.sub a⟩)))
  · exact .inr (mem_filter.mpr ⟨mem_univ _,c⟩)
end Frame
end
end PL567
end

section
/- Erdős 567, section 3.4. A repeated injection containing d *distinct*
intermediate labels and at least one endpoint costs at most k·ρ^d.
Thus endpoint repetitions and sharing injections between paths are harmless.
The number of set partitions is absorbed in a fixed constant. -/
open Finset
open scoped Classical
namespace PL567.RandomBlock
noncomputable section

variable {S V : Type} [Fintype S] [Fintype V] {k r : ℕ} {w μ : ℝ}

def Tie (t : Finset (S ↪ V)) (x y z : V) : Prop :=
  ∃ e ∈ t, ∃ e' ∈ t, e ≠ e' ∧
    x ∈ labels S e ∧ z ∈ labels S e ∧ y ∈ labels S e' ∧ z ∈ labels S e'

abbrev Half (r : ℕ) := Fin r × Bool

def slot (a : Half r → Half r) (i : Half r) :=
  univ.filter fun j => a j = i

def hit (S : Type) [Fintype S] (f : Fin k → V) (g : Fin r → V)
    (a : Half r → Half r) (i : Half r) : Finset (Finset (S ↪ V)) :=
  if (slot a i).Nonempty then
    (univ.biUnion fun x => contain S (insert (f x) ((slot a i).image (fun j => g j.1)))).image
       (fun e => {e})
  else {∅}

def Separate (a : Half r → Half r) : Prop := ∀ j, a (j,false) ≠ a (j,true)

theorem tie_witness {t : Finset (S ↪ V)} {f : Fin k → V} {g : Fin r → V}
    (h : ∀ j, ∃ u v, Tie t (f u) (f v) (g j)) :
    ∃ a, Separate a ∧ Joint (hit S f g a) t := by
  unfold Tie at h
  choose u v e he d hd ne h₁ h₂ h₃ h₄ using h
  let b : Half r → (S ↪ V) := fun j => if j.2 then d j.1 else e j.1
  have hb (j : Half r) : b j ∈ t ∧ g j.1 ∈ labels S (b j) ∧ ∃ x, f x ∈ labels S (b j) := by
    rcases j with ⟨j,(_|_)⟩
    · exact ⟨he j,h₂ j,u j,h₁ j⟩
    · exact ⟨hd j,h₄ j,v j,h₃ j⟩
  have hs (j : Half r) : ∃ i, b i = b j := ⟨j,rfl⟩
  let a : Half r → Half r := fun j => Classical.choose (show ∃ i, b i = b j from hs j)
  have ha (j : Half r) : b (a j) = b j := Classical.choose_spec (hs j)
  have same {j l : Half r} (eq : b j = b l) : a j = a l := by
    unfold a
    generalize_proofs p q
    revert p q
    rw [eq]
    intros; rfl
  have eq {i j : Half r} (hj : j ∈ slot a i) : b i = b j := by
    rw [← (mem_filter.mp hj).2]; exact ha j
  refine ⟨a,fun j e' => ne j ((ha (j,false)).symm.trans
      ((congrArg b e').trans (ha (j,true)))),fun i => if (slot a i).Nonempty then {b i} else ∅,?_,?_,?_⟩
  · intro i
    dsimp only
    by_cases hi : (slot a i).Nonempty
    · rw [hit,ite_eq_left hi,ite_eq_left hi]
      obtain ⟨x,hx⟩ := (hb i).2.2
      refine mem_image_of_mem _ (mem_biUnion.mpr ⟨x,mem_univ _,(mem_contain S).mpr
        (insert_subset hx ?_)⟩)
      intro y hy
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
      rw [eq hj]
      exact (hb j).2.1
    · simp [hit,hi]
  · intro i j nij
    dsimp only
    by_cases hi : (slot a i).Nonempty
    · by_cases hj : (slot a j).Nonempty
      · rw [ite_eq_left hi,ite_eq_left hj]
        apply disjoint_singleton.mpr
        intro heq
        obtain ⟨x,hx⟩ := hi
        obtain ⟨y,hy⟩ := hj
        exact nij (((mem_filter.mp hx).2).symm.trans
          ((same ((eq hx).symm.trans (heq.trans (eq hy)))).trans (mem_filter.mp hy).2))
      · simp [hj]
    · simp [hi]
  · intro i
    dsimp only
    split
    · exact singleton_subset_iff.mpr (hb i).1
    · exact empty_subset _

omit [Fintype V] in
theorem slot_card {a : Half r → Half r} (sep : Separate a) (i : Half r) {g : Fin r → V}
    (inj : Function.Injective g) :
    ((slot a i).image (fun j => g j.1)).card = (slot a i).card := by
  apply card_image_of_injOn
  rintro ⟨u,x⟩ hu ⟨v,y⟩ hv eq
  have h : u = v := inj eq
  subst v
  have aeq := ((mem_filter.mp hu).2).trans ((mem_filter.mp hv).2).symm
  cases x <;> cases y
  · rfl
  · exact (sep _ aeq).elim
  · exact (sep _ aeq.symm).elim
  · rfl

theorem hit_bound (hq : 2 ≤ Fintype.card S) (hn : Fintype.card S ≤ Fintype.card V)
    (hw : 0 ≤ w) (hm : 1 ≤ μ) (hμ : ∀ x : V, mass S w {x} ≤ μ)
    {f : Fin k → V} {g : Fin r → V} (inj : Function.Injective g) (out : ∀ i j, f i ≠ g j)
    {a : Half r → Half r} (sep : Separate a) (i : Half r) :
    ∑ c ∈ hit S f g a i, cost univ (fun _ => w) c ≤
      (k+1:ℝ) * rho (Fintype.card S) (Fintype.card V) μ ^ (slot a i).card := by
  unfold hit
  split
  · next hi =>
      let Y := (slot a i).image (fun j => g j.1)
      let F := fun x => contain S (insert (f x) Y)
      let U := univ.biUnion F
      have inj' : Function.Injective (fun e : S ↪ V => ({e} : Finset (S ↪ V))) :=
        fun _ _ e => singleton_inj.mp e
      rw [sum_image inj'.injOn]
      have cost' (e : S ↪ V) : cost univ (fun _ => w) {e} = w := by
        rw [cost_prod (subset_univ _),prod_singleton]
      simp_rw [cost']
      have le : (U.card:ℝ) * w ≤ ∑ x, mass S w (insert (f x) Y) := by
        simp_rw [mass_card,← sum_mul]
        apply mul_le_mul_of_nonneg_right _ hw
        exact_mod_cast (show U.card ≤ ∑ x, (F x).card from card_biUnion_le)
      rw [sum_const,nsmul_eq_mul]
      refine le.trans ?_
      have up (x : Fin k) : mass S w (insert (f x) Y) ≤
          rho (Fintype.card S) (Fintype.card V) μ ^ (slot a i).card := by
        rw [← slot_card sep i inj]
        refine mass_many S hw hq hn hm (hμ _) (hi.image _) ?_
        intro h
        obtain ⟨j,_,e⟩ := mem_image.mp h
        exact out x j.1 e.symm
      refine (sum_le_sum (fun x _ => up x)).trans ?_
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (rho_nonneg hq hn (by linarith)) _)
  · next h =>
      have ee := not_nonempty_iff_eq_empty.mp h
      simp [ee,cost,pr_true]

end
end PL567.RandomBlock
end

section
open Finset
open scoped Classical
namespace PL567

theorem pr_restrict {ι : Type} [DecidableEq ι] {s : Finset ι} {p : ι → ℝ}
    (_hp : Valid p) (P : Prop) (E : Finset ι → Prop) {b : ℝ}
    (hb : 0 ≤ b) (he : P → pr s p E ≤ b) :
    pr s p (fun t => P ∧ E t) ≤ b := by
  by_cases h : P
  · simpa [h] using he h
  · simpa [h,pr,avg] using hb

namespace RandomBlock
noncomputable section
variable {S V : Type} [Fintype S] [Fintype V] {k r : ℕ} {w μ : ℝ}

theorem slots_sum (a : Half r → Half r) :
    ∑ i, (slot a i).card = Fintype.card (Half r) := by
  rw [← card_univ]
  exact (card_eq_sum_card_fiberwise (s:=univ) (t:=univ)
    (f:=a) fun i _ => mem_univ _).symm

def pathCost (k r n : ℕ) (ρ : ℝ) :=
  (n:ℝ)^k * ((n:ℝ)^r * ((Fintype.card (Half r → Half r):ℝ) *
    ((k+1:ℝ)^(Fintype.card (Half r)) * ρ^(Fintype.card (Half r)))))

theorem tie_bound (R : Rates S V w μ) (k r : ℕ) (F : Finset (Finset (S ↪ V))) :
    cond (trials S V) (bern S V w) F (fun t => Crowd (Tie t) k r) ≤
      pathCost k r (Fintype.card V) (rho (Fintype.card S) (Fintype.card V) μ) := by
  have inc : Monotone (fun t : Finset (S ↪ V) => Crowd (Tie t) k r) := by
    rintro t t' h ⟨f,g,ig,ne,wit⟩
    refine ⟨f,g,ig,ne,?_⟩
    intro j
    obtain ⟨u,v,e,he,d,hd,z⟩ := wit j
    exact ⟨u,v,e,h he,d,h hd,z⟩
  have hp : Valid (fun _ : S ↪ V => w) := R.valid
  have hρ := rho_nonneg R.seed R.size (le_trans zero_le_one R.mean)
  let p₁ := rho (Fintype.card S) (Fintype.card V) μ
  let D := (k+1:ℝ)^(Fintype.card (Half r)) * p₁^(Fintype.card (Half r))
  have hd : 0 ≤ D := mul_nonneg (by positivity) (pow_nonneg hρ _)
  let Flag := fun (f : Fin k → V) (g : Fin r → V) (a : Half r → Half r)
    (t : Finset (S ↪ V)) =>
    (Function.Injective g ∧ (∀ i j, f i ≠ g j) ∧ Separate a) ∧ Joint (hit S f g a) t
  have eligible (f : Fin k → V) (g : Fin r → V) (a : Half r → Half r) :
      pr univ (fun _ => w) (Flag f g a) ≤ D := by
    refine pr_restrict hp _ _ hd ?_
    rintro ⟨ig,ne,sep⟩
    refine (joint hp (hit S f g a)).trans ?_
    have h := prod_le_prod₀ (s:=univ)
      (fun i _ => sum_nonneg (fun _ _ => cost_nn hp univ _))
      (fun i _ => hit_bound R.seed R.size R.nn R.mean (fun x => (R.point x).le) ig ne sep i)
    rw [prod_mul_distrib,prod_const,card_univ,prod_pow_eq_pow_sum,slots_sum] at h
    exact h
  let E := fun t => ∃ f g a, Flag f g a t
  have sub : ∀ t : Finset (S ↪ V), t ⊆ univ → Crowd (Tie t) k r → E t := by
    rintro t _ ⟨f,g,ig,ne,h⟩
    obtain ⟨a,e,z⟩ := tie_witness h
    exact ⟨f,g,a,⟨ig,ne,e⟩,z⟩
  refine (cond_increasing R.valid (trials S V) F inc).trans ((pr_mono hp sub).trans ?_)
  have h₁ (f : Fin k → V) (g : Fin r → V) :=
    union_const hp univ (Flag f g) (eligible f g)
  let A := fun f g t => ∃ a, Flag f g a t
  have h₂ (f : Fin k → V) := union_const hp univ (A f) (h₁ f)
  have h₃ := union_const hp univ (fun f t => ∃ g, A f g t) h₂
  simp only [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow] at h₃
  unfold pathCost
  simp only [Fintype.card_fun,Nat.cast_pow]
  exact h₃

end
end RandomBlock
end PL567
end

section
/- The two forbidden-crowd bounds imply a simultaneous mixing estimate for
all sets and every collection of light intermediate labels. -/

open Finset SimpleGraph
open scoped Classical
namespace PL567
noncomputable section

def K₀ : ℕ := 1000000
def K₁ : ℕ := 2 * K₀
def K₂ : ℕ := 1000000000
def R₀ : ℕ := 800000000

theorem rare {U V : Type} {R : V → V → V → Prop} (π : U → V) {X Y : Finset U}
    (hx : X.Nonempty) (hy : Y.Nonempty)
    (row : ∀ w, (R₀ / 2) * (X.filter fun x => ∃ y, R (π x) y w).card ≤ X.card)
    (col : ∀ w, (R₀ / 2) * (Y.filter fun y => ∃ x, R x (π y) w).card ≤ Y.card)
    (h : ¬ Crowd R K₁ K₂) :
    100 * pairs X Y (fun x y => ∃ w, R (π x) (π y) w) ≤ X.card * Y.card := by
  have eq : 4*100*K₀ = R₀/2 := by decide
  rw [← eq] at row col
  by_contra! hu
  exact h (crowd π hx hy row col hu.le (by decide) (by decide) (by decide))

namespace Frame
variable {U V : Type} {p : Frame U V} {B : SimpleGraph U} {X Y : Finset U} {Z : V → Prop}

def Small (p : Frame U V) (Z : V → Prop) (X : Finset U) :=
  ∀ z, Z z → R₀ * (X.filter (p.F z)).card ≤ X.card

def Fan (p : Frame U V) (B : SimpleGraph U) (x y w : U) :=
  p.Apart x y ∧ p.Path B x y w

def Fork (P : SimpleGraph V) (x y w : V) :=
  x ≠ y ∧ ¬ P.Adj x y ∧ P.Adj w x ∧ P.Adj w y

def Except (p : Frame U V) (B : SimpleGraph U) (Z : V → Prop) (x y : U) :=
  p.Close x y ∨ (∃ w, Z w ∧ Fork p.P (p.label x) (p.label y) w) ∨
    ∃ w, Z (p.label w) ∧ p.Fan B x y w

def Mixed (p : Frame U V) (B : SimpleGraph U) (h : ℕ) :=
  ∀ (X Y : Finset U) Z, h ≤ X.card → h ≤ Y.card → p.Small Z X → p.Small Z Y →
    20 * pairs X Y (p.Except B Z) ≤ X.card * Y.card

theorem fork_few (hx : X.Nonempty) (hy : Y.Nonempty)
    (sx : p.Small Z X) (sy : p.Small Z Y) (h : ¬ Crowd (Fork p.P) K₁ K₂) :
    100 * pairs X Y (fun x y => ∃ w, Z w ∧ Fork p.P (p.label x) (p.label y) w)
      ≤ X.card * Y.card := by
  let R := fun x y w => Z w ∧ Fork p.P x y w
  have no : ¬ Crowd R K₁ K₂ := by
    rintro ⟨f,g,ig,ne,e⟩
    refine h ⟨f,g,ig,ne,?_⟩
    intro j
    obtain ⟨i,l,_,t⟩ := e j
    exact ⟨i,l,t⟩
  apply rare (R:=R) p.label hx hy _ _ no
  · intro w
    by_cases hw : Z w
    · refine le_trans (Nat.mul_le_mul (Nat.div_le_self ..) (card_le_card ?_)) (sx w hw)
      intro x m
      obtain ⟨i,_,_,_,_,f,_⟩ := mem_filter.mp m
      exact mem_filter.mpr ⟨i,f⟩
    · simp [R,hw]
  · intro w
    by_cases hw : Z w
    · refine le_trans (Nat.mul_le_mul (Nat.div_le_self ..) (card_le_card ?_)) (sy w hw)
      intro y m
      obtain ⟨i,_,_,_,_,_,f⟩ := mem_filter.mp m
      exact mem_filter.mpr ⟨i,f⟩
    · simp [R,hw]

theorem fan_row (sx : p.Small Z X) (bh : ∀ w, R₀ * (X.filter (B.Adj w)).card ≤ X.card)
    (w : U) :
    R₀/2 * (X.filter fun x => ∃ y, Z (p.label w) ∧ p.Fan B x y w).card ≤ X.card := by
  by_cases hw : Z (p.label w)
  · have sub : (X.filter fun x => ∃ y, Z (p.label w) ∧ p.Fan B x y w) ⊆
        X.filter (p.F (p.label w)) ∪ X.filter (B.Adj w) := by
      intro x e
      obtain ⟨i,y,_,_,path⟩ := mem_filter.mp e
      rcases path with ⟨l,_⟩|⟨_,l⟩|⟨l,_⟩
      · exact mem_union.mpr (.inl (mem_filter.mpr ⟨i,l.f⟩))
      · exact mem_union.mpr (.inr (mem_filter.mpr ⟨i,l.symm⟩))
      · exact mem_union.mpr (.inr (mem_filter.mpr ⟨i,l.symm⟩))
    apply le_trans (Nat.mul_le_mul_left _ ((card_le_card sub).trans (card_union_le ..)))
    have a := sx _ hw
    have b := bh w
    unfold R₀ at *
    omega
  · simp [hw]

theorem fan_few (hx : X.Nonempty) (hy : Y.Nonempty)
    (sx : p.Small Z X) (sy : p.Small Z Y)
    (bx : ∀ w, R₀ * (X.filter (B.Adj w)).card ≤ X.card)
    (by' : ∀ w, R₀ * (Y.filter (B.Adj w)).card ≤ Y.card)
    (h : ¬ Crowd (p.Fan B) K₁ K₂) :
    100 * pairs X Y (fun x y => ∃ w, Z (p.label w) ∧ p.Fan B x y w)
      ≤ X.card * Y.card := by
  let R := fun x y w => Z (p.label w) ∧ p.Fan B x y w
  have no : ¬ Crowd R K₁ K₂ := by
    rintro ⟨f,g,ig,ne,e⟩
    refine h ⟨f,g,ig,ne,?_⟩
    intro j
    obtain ⟨i,l,_,t⟩ := e j
    exact ⟨i,l,t⟩
  apply rare (R:=R) id hx hy (fan_row sx bx) _ no
  intro w
  refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) (fan_row sy by' w)
  intro y m
  obtain ⟨i,x,z,a,e⟩ := mem_filter.mp m
  exact mem_filter.mpr ⟨i,x,z,a.symm,e.symm⟩

theorem mix [Fintype U] [Fintype V] {h q : ℕ} (hp : p.Profile q) (hpos : 0 < h)
    (hh : 2*100^2*((q^2+2)*Scale.M q) ≤ h)
    (hb : ∀ w, R₀ * (univ.filter (B.Adj w)).card ≤ h)
    (hf : ¬ Crowd (Fork p.P) K₁ K₂) (hg : ¬ Crowd (p.Fan B) K₁ K₂) :
    p.Mixed B h := by
  intro X Y Z hx hy sx sy
  have xp := card_pos.mp (hpos.trans_le hx)
  have yp := card_pos.mp (hpos.trans_le hy)
  have b : ∀ W : Finset U, h ≤ W.card → ∀ w, R₀ * (W.filter (B.Adj w)).card ≤ W.card :=
    fun W hw w => le_trans (Nat.mul_le_mul_left _ (card_le_card (filter_subset_filter _
      (subset_univ _)))) ((hb w).trans hw)
  have a := hp.close X Y (hh.trans hx) (hh.trans hy)
  have c := fork_few xp yp sx sy hf
  have d := fan_few xp yp sx sy (b X hx) (b Y hy) hg
  let J := fun x y => ∃ w, Z w ∧ Fork p.P (p.label x) (p.label y) w
  let L := fun x y => ∃ w, Z (p.label w) ∧ p.Fan B x y w
  have s : pairs X Y (p.Except B Z) ≤ pairs X Y p.Close + (pairs X Y J + pairs X Y L) :=
    (pairs.union X Y p.Close (fun x y => J x y ∨ L x y)).trans
      (Nat.add_le_add_left (pairs.union X Y J L) _)
  change 100 * pairs X Y J ≤ _ at c
  change 100 * pairs X Y L ≤ _ at d
  omega

theorem fork_tie {S : Type} [Fintype S] [Fintype V] (t : Finset (S ↪ V)) {x y z : V}
    (h : Fork (RandomBlock.shadowOf t) x y z) : RandomBlock.Tie t x y z := by
  obtain ⟨ne,na,hx,hy⟩ := h
  obtain ⟨i,_,a,b,e,rfl,rfl⟩ := hx
  obtain ⟨j,_,c,d,_,eq,rfl⟩ := hy
  refine ⟨i.val,i.prop,j.val,j.prop,?_,(RandomBlock.mem_labels _).mpr ⟨_,rfl⟩,
    (RandomBlock.mem_labels _).mpr ⟨_,rfl⟩,(RandomBlock.mem_labels _).mpr ⟨_,rfl⟩,
    (RandomBlock.mem_labels _).mpr ⟨_,eq⟩⟩
  intro u
  have v : i = j := Subtype.ext u
  subst j
  exact na ⟨i,trivial,b,d,fun h => ne (congrArg i.val h),rfl,rfl⟩

theorem no_fork {S : Type} [Fintype S] [Fintype V] {t : Finset (S ↪ V)}
    (h : ¬ Crowd (RandomBlock.Tie t) K₁ K₂) :
    ¬ Crowd (Fork (RandomBlock.shadowOf t)) K₁ K₂ := by
  rintro ⟨f,g,ig,ne,e⟩
  refine h ⟨f,g,ig,ne,?_⟩
  intro j
  obtain ⟨i,l,t'⟩ := e j
  exact ⟨i,l,fork_tie _ t'⟩

end Frame
end
end PL567
end

section
/- Proposition 5.3 and the deterministic part of Lemma 6.3, Liu §§5.3, 6.4. -/
namespace PL567
open Finset
open scoped Classical
noncomputable section
namespace Scale

lemma floor_enough {q : ℕ} (hq : 64 ≤ q) : q^75 ≤ h q := by
  have hp : (0:ℝ)<q := by exact_mod_cast (show 0<q by omega)
  unfold h
  apply Nat.le_floor
  rw [le_div_iff₀ (by positivity),Nat.cast_pow,← pow_add,← Real.rpow_natCast]
  exact (monotone_pow hq (by norm_num [eta] : (↑(75+5:ℕ):ℝ) ≤ 336-eta)).trans (x_le q)

lemma rare_floor {q : ℕ} (hq : 10^12 ≤ q) : R₀*(q^2 * M q) ≤ h q := by
  rw [M_eq,← pow_add]
  have h0 : R₀ ≤ q := le_trans (by decide) hq
  exact (Nat.mul_le_mul_right _ h0).trans (le_trans (by rw [← pow_succ'])
    (floor_enough (by omega)))

end Scale

namespace Frame
variable {U V : Type} {p p' : Frame U V} {q : ℕ} {x y : U} {w : V} {X Y : Finset U}
variable {σ : Equiv.Perm U} {G : SimpleGraph U}

def Pass (p : Frame U V) (G : SimpleGraph U) (O : U → U → Prop) (q : ℕ)
    (σ : Equiv.Perm U) : Prop :=
  ∀ w (X Y : Finset U), Scale.h q ≤ X.card → Scale.h q ≤ Y.card →
    (∀ x ∈ X, p.Nbr w x) → (∀ y ∈ Y, p.Nbr w y) → Disjoint X Y →
    (∀ x ∈ X, ∀ y ∈ Y, G.Adj x y → O (σ x) (σ y)) →
      ∃ x ∈ X, ∃ y ∈ Y, p.Through w x y

lemma Blocked.except (h : p.Blocked G x y) : p.Except G (fun _ => True) x y := by
  by_cases a : p.Apart x y
  · rcases h with hn | ⟨v,⟨hx,hy⟩|⟨hx,hy⟩⟩ | ⟨v,hv⟩
    · exact False.elim (hn a)
    · exact .inr (.inl ⟨v,trivial,a.1,a.2,hx.f,hy⟩)
    · exact .inr (.inl ⟨v,trivial,a.1,a.2,hy,hx.f⟩)
    · exact .inr (.inr ⟨v,trivial,a,hv⟩)
  · exact .inl a

lemma common_candidate (nx : p.Nbr w x) (ny : p.Nbr w y) (h : ¬p.Through w x y)
    (e : ¬p.Except ⊥ (fun v => v≠w) x y) : p.Candidate x y := by
  have a : p.Apart x y := by
    by_contra hn
    exact e (.inl hn)
  have key : ∀ u, p.Link x u → p.Link y u → p.label u = w := by
    intro u hx hy
    by_contra hn
    exact e (.inr (.inl ⟨_,hn,a.1,a.2,hx.f,hy.f⟩))
  refine ⟨a,⟨w,nx,ny⟩,?_,?_,?_,?_⟩
  · rintro ⟨u,hx,hy⟩
    exact h ⟨u,key u (.inl hx) (.inl hy),.inl hx,.inl hy⟩
  · rintro ⟨u,hx,hy⟩
    exact h ⟨u,key u (.inl hx) (.inr hy),.inl hx,.inr hy⟩
  · rintro ⟨u,hy,hx⟩
    exact h ⟨u,key u (.inr hx) (.inl hy),.inr hx,.inl hy⟩
  · rintro ⟨u,hx,hy⟩
    exact h ⟨u,key u (.inr hx) (.inr hy),.inr hx,.inr hy⟩

lemma pairs_perm (σ : Equiv.Perm U) (X Y : Finset U) (R : U → U → Prop) :
    pairs X Y (fun x y => R (σ x) (σ y)) =
      pairs (X.map σ.toEmbedding) (Y.map σ.toEmbedding) R := by
  rw [pairs.sum,pairs.sum,sum_map]
  refine sum_congr rfl fun x _ => ?_
  rw [filter_map,card_map]
  rfl

variable [Fintype U] [Fintype V]

lemma Profile.rare (s : p.Profile q) (hq : 10^12 ≤ q) (hx : Scale.h q ≤ X.card)
    (nx : ∀ x ∈ X, p.F w x) :
    p.Small (fun v => v ≠ w) X := by
  intro v hv
  have hs : X.filter (p.F v) ⊆ X.filter (fun x => p.F v x ∧ p.F w x) := by
    intro x hm
    obtain ⟨m,f⟩ := mem_filter.mp hm
    exact mem_filter.mpr ⟨m,f,nx x m⟩
  exact (Nat.mul_le_mul_left _ ((card_le_card hs).trans (s.meet hv X))).trans
    ((Scale.rare_floor hq).trans hx)

omit [Fintype V] in
lemma other_small (hq : 10^12 ≤ q) (m : Position.Meet p p' q σ) (hx : Scale.h q ≤ X.card)
    (nx : ∀ x ∈ X, p.F w x) : p'.Small (fun _ => True) (X.map σ.toEmbedding) := by
  intro v _
  have hs : X.filter (fun x => p'.F v (σ x)) ⊆
      univ.filter (fun x => p.F w x ∧ p'.F v (σ x)) := by
    intro x hm
    obtain ⟨h,f⟩ := mem_filter.mp hm
    exact mem_filter.mpr ⟨mem_univ _,nx x h,f⟩
  rw [filter_map,card_map,card_map]
  have he := (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card hs)).trans (m w v)
  rw [le_div_iff₀ (by exact_mod_cast (show 0<q by omega)),mul_comm] at he
  have hu : q*(X.filter fun x => p'.F v (σ x)).card ≤ Scale.h q := by exact_mod_cast he
  exact le_trans (Nat.mul_le_mul_right _ (le_trans (by decide : R₀ ≤ 10^12) hq)) (hu.trans hx)

lemma Profile.free_pairs (s : p.Profile q) (hq : 10^12 ≤ q)
    (mix : p.Mixed ⊥ (Scale.h q)) (mix' : p'.Mixed G (Scale.h q))
    (m : Position.Meet p p' q σ) (hx : Scale.h q ≤ X.card) (hy : Scale.h q ≤ Y.card)
    (nx : ∀ x ∈ X, p.Nbr w x) (ny : ∀ y ∈ Y, p.Nbr w y)
    (hr : ∀ x ∈ X, ∀ y ∈ Y, ¬p.Through w x y) :
    X.card*Y.card ≤ 2*pairs X Y (fun x y => p.Candidate x y ∧ ¬p'.Blocked G (σ x) (σ y)) := by
  let A := p.Except ⊥ (fun v => v≠w)
  let D := fun x y => p'.Except G (fun _ => True) (σ x) (σ y)
  let R := fun x y => p.Candidate x y ∧ ¬p'.Blocked G (σ x) (σ y)
  have fx : ∀ x ∈ X, p.F w x := fun x e => (nx x e).f
  have fy : ∀ y ∈ Y, p.F w y := fun y e => (ny y e).f
  have ha : 20*pairs X Y A ≤ X.card * Y.card :=
    mix X Y _ hx hy (s.rare hq hx fx) (s.rare hq hy fy)
  have hd : 20*pairs X Y D ≤ X.card * Y.card := by
    have he := mix' (X.map σ.toEmbedding) (Y.map σ.toEmbedding) _ (by simpa) (by simpa)
      (other_small hq m hx fx) (other_small hq m hy fy)
    rw [card_map,card_map,← pairs_perm] at he
    exact he
  have hcard : pairs X Y (fun _ _ => True) = X.card*Y.card := by simp [pairs]
  have hsub : X.card*Y.card ≤ pairs X Y A + (pairs X Y D + pairs X Y R) := by
    rw [← hcard]
    apply le_trans _ ((pairs.union X Y A (fun x y => D x y ∨ R x y)).trans
      (Nat.add_le_add_left (pairs.union X Y D R) _))
    refine pairs.mono ?_
    intro x hx' y hy' _
    by_cases h : A x y
    · exact .inl h
    right
    by_cases b : p'.Blocked G (σ x) (σ y)
    · exact .inl b.except
    · exact .inr ⟨common_candidate (nx x hx') (ny y hy') (hr x hx' y hy') h,b⟩
  change X.card*Y.card ≤ 2*pairs X Y R
  omega
end Frame
end
end PL567
end

section
namespace PL567.Scale
open Finset
noncomputable section
variable {q : ℕ}

lemma h_pos (hq : 64 ≤ q) : 0 < h q :=
  lt_of_lt_of_le (pow_pos (by omega : 0<q) _) (floor_enough hq)

lemma xi_small (hq : 64 ≤ q) : 1/(q:ℝ)^9 ≤ 1/32 :=
  one_div_le_one_div_of_le (by norm_num) (le_trans (by norm_num)
    (pow_le_pow_left₀ (by norm_num) (show (64:ℝ) ≤ q by exact_mod_cast hq) 9))

lemma lower_mu (hq : 64 ≤ q) : (q:ℝ) ≤ 2*(h q:ℝ)*supp q := by
  have hp : (0:ℝ)<q := by exact_mod_cast (show 0<q by omega)
  have ht : (0:ℝ)<t q := hp.trans_le ((x_ge_q (by omega)).trans (x_le q))
  have h1 : (1:ℝ) ≤ h q := by exact_mod_cast h_pos hq
  have hf : (t q:ℝ) / (q:ℝ)^5 < (h q:ℝ) + 1 := Nat.lt_floor_add_one _
  have he : (t q:ℝ) / (q:ℝ)^5 ≤ 2 * h q := by linarith only [h1,hf]
  rw [div_le_iff₀ (by positivity)] at he
  rw [supp,← mul_div_assoc,le_div_iff₀ ht]
  linarith only [mul_le_mul_of_nonneg_left he hp.le]

lemma mu_strong (hq : 64 ≤ q) {k : ℕ} (hk : h q*h q ≤ 2*k) :
    (q:ℝ) * (h q:ℝ) / 4 ≤ (k:ℝ) * supp q := by
  have he : (h q:ℝ)*(h q:ℝ) ≤ 2*(k:ℝ) := by exact_mod_cast hk
  linarith only [mul_le_mul_of_nonneg_right he (show 0 ≤ supp q by unfold supp;positivity),
    mul_le_mul_of_nonneg_right (lower_mu hq) (Nat.cast_nonneg (α:=ℝ) (h q))]

lemma exp_large (hq : 10^12 ≤ q) :
    100 * (N q:ℝ)^2 ≤ Real.exp ((q:ℝ)/64) := by
  have h : (10:ℝ)^12 ≤ q := by exact_mod_cast hq
  have hp : (1:ℝ) ≤ q := by linarith
  have hq' : (q:ℝ) ≤ ((q:ℝ) / 192000)^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) q),
      Nat.cast_nonneg (α:=ℝ) q]
  have hu : (q:ℝ) ≤ Real.exp ((q:ℝ)/192000)^2 :=
    hq'.trans (pow_le_pow_left₀ (by positivity)
      (le_trans (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1)) (Real.add_one_le_exp _)) _)
  calc
    _ ≤ (q:ℝ)^1500 := by
      rw [N_eq,Nat.cast_pow,← pow_mul]
      exact le_trans (mul_le_mul_of_nonneg_right (show (100:ℝ) ≤ q by linarith) (by positivity))
        (by rw [← pow_succ'];exact pow_le_pow_right₀ hp (by decide))
    _ ≤ (Real.exp ((q:ℝ)/192000)^2)^1500 := pow_le_pow_left₀ (by positivity) hu _
    _ = _ := by rw [← pow_mul,← Real.exp_nat_mul];congr 1;norm_num;ring

lemma pass_estimate (hq : 10^12 ≤ q) :
    ((N q:ℝ)^(h q))^2 * Real.exp (-((q:ℝ)*(h q:ℝ)/64)) ≤ 1/100 := by
  have hp : 0 < h q := h_pos (by omega)
  have he := pow_le_pow_left₀ (by positivity) (exp_large hq) (h q)
  rw [mul_pow,← Real.exp_nat_mul] at he
  rw [Real.exp_neg,← div_eq_mul_inv]
  apply (div_le_div_iff₀ (Real.exp_pos _) (by norm_num : (0:ℝ)<100)).mpr
  rw [one_mul, mul_comm _ (100:ℝ),← pow_mul,Nat.mul_comm,pow_mul]
  have hh : (100:ℝ) ≤ 100^(h q) := le_self_pow₀ (by norm_num) hp.ne'
  rw [show (q:ℝ) * (h q:ℝ)/64 = (h q:ℝ) * ((q:ℝ)/64) by ring]
  exact (mul_le_mul_of_nonneg_right hh (by positivity)).trans he

end
end PL567.Scale
end

section
/- Lemma 6.3 of Liu.  The tested edge set depends on X,Y only, not on
   the witness label, so there is no need to pay for a union over labels. -/

namespace PL567.Frame
open Finset
open scoped Classical
noncomputable section
variable {U V : Type} [DecidableEq U] {p p' : Frame U V} {q : ℕ}
  {X Y : Finset U} {σ : Equiv.Perm U} {G : SimpleGraph U}

def aims (p : Frame U V) (O : U → U → Prop) (σ : Equiv.Perm U) (X Y : Finset U) :
    Finset (Sym2 U) :=
  ((X ×ˢ Y).filter fun u => p.Candidate u.1 u.2 ∧ ¬O (σ u.1) (σ u.2)).image
    fun u => s(u.1,u.2)

def Miss (p : Frame U V) (O : U → U → Prop) (σ : Equiv.Perm U) (q : ℕ)
    (T : Finset U × Finset U) (z : Finset (Sym2 U)) : Prop :=
  Scale.h q * Scale.h q ≤ 2 * (p.aims O σ T.1 T.2).card ∧
    (z ∩ p.aims O σ T.1 T.2).card = 0

lemma aims_card (p : Frame U V) (O : U → U → Prop) (σ : Equiv.Perm U) (hd : Disjoint X Y) :
    (p.aims O σ X Y).card = pairs X Y (fun x y => p.Candidate x y ∧ ¬O (σ x) (σ y)) := by
  unfold aims pairs
  rw [card_image_of_injOn]
  · congr 1
    ext v; simp
  intro u hu v hv e
  rcases Sym2.eq_iff.mp e with ⟨a,b⟩|⟨a,_⟩
  · exact Prod.ext a b
  · have h1 := (mem_product.mp (mem_filter.mp hu).1).1
    have h2 := (mem_product.mp (mem_filter.mp hv).1).2
    exact False.elim (disjoint_left.mp hd h1 (a.symm ▸ h2))

variable [Fintype U] [Fintype V]

omit [Fintype V] in
lemma aims_sub (p : Frame U V) (O : U → U → Prop) (σ : Equiv.Perm U) (X Y : Finset U) :
    p.aims O σ X Y ⊆ p.trials := by
  intro b hb
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hb
  exact mem_trials.mpr (mem_filter.mp hu).2.1

lemma Profile.miss_cost (s : p.Profile q) (hq : 64 ≤ q) (O : U → U → Prop)
    (σ : Equiv.Perm U) (T : Finset U × Finset U) :
    cond p.trials (fun _ => Scale.supp q) p.forbid (p.Miss O σ q T) ≤
      Real.exp (-((q:ℝ)*(Scale.h q:ℝ)/64)) := by
  have hp : Valid (fun _ : Sym2 U => Scale.supp q) := Scale.supp_valid hq
  let I := p.aims O σ T.1 T.2
  by_cases hk : Scale.h q * Scale.h q ≤ 2 * I.card
  · have hμ : (q:ℝ)*(Scale.h q:ℝ)/4 ≤ ∑ _i ∈ I, Scale.supp q := by
      rw [sum_const,nsmul_eq_mul]
      exact Scale.mu_strong hq hk
    refine le_trans ?_ ((cond_lower hp (s.supp_budget hq) (Scale.xi_small hq)
      (show I ⊆ p.trials from aims_sub _ _ _ _ _)).trans
      (Real.exp_le_exp.mpr (by linarith only [hμ])))
    unfold cond
    refine div_le_div_of_nonneg_right (pr_mono hp ?_) (pr_nn hp _ _)
    intro z _ h
    refine ⟨?_,h.2⟩
    change ((z ∩ I).card:ℝ) < _
    rw [show (z ∩ I).card=0 from h.1.2,Nat.cast_zero]
    have h1 := Scale.h_pos hq
    have h2 : 0 < q := by omega
    linarith only [hμ,show 0 < (q:ℝ)*(Scale.h q:ℝ) by positivity]
  · have hf : p.Miss O σ q T = fun _ => False := by
      funext z
      exact propext ⟨fun h => hk h.1,False.elim⟩
    rw [hf]
    simp [cond,pr,avg,(Real.exp_pos _).le]

lemma Profile.failure_set (s : p.Profile q) (hq : 10^12 ≤ q)
    (mix : p.Mixed ⊥ (Scale.h q)) (mix' : p'.Mixed G (Scale.h q))
    (m : Position.Meet p p' q σ) (z : Finset (Sym2 U))
    (e : ¬p.Pass (p.B z) (p'.Blocked G) q σ) :
    ∃ T ∈ (univ.powersetCard (Scale.h q) ×ˢ univ.powersetCard (Scale.h q)),
      p.Miss (p'.Blocked G) σ q T z := by
  unfold Pass at e
  push Not at e
  obtain ⟨w,X,Y,hx,hy,nx,ny,hd,ho,hr⟩ := e
  obtain ⟨A,ha,ca⟩ := exists_subset_card_eq hx
  obtain ⟨B,hb,cb⟩ := exists_subset_card_eq hy
  refine ⟨(A,B),mem_product.mpr
    ⟨mem_powersetCard.mpr ⟨subset_univ _,ca⟩,mem_powersetCard.mpr ⟨subset_univ _,cb⟩⟩,?_,?_⟩
  · have hf := s.free_pairs hq mix mix' m ca.ge cb.ge
      (fun x h => nx x (ha h)) (fun y h => ny y (hb h))
      (fun x h y j => hr x (ha h) y (hb j))
    rw [ca,cb,← aims_card _ _ _ (Disjoint.mono ha hb hd)] at hf
    exact hf
  · apply card_eq_zero.mpr
    refine eq_empty_of_forall_notMem ?_
    intro b hh
    obtain ⟨h₁,h₂⟩ := mem_inter.mp hh
    obtain ⟨⟨x,y⟩,hu,rfl⟩ := mem_image.mp h₂
    obtain ⟨hxy,c,nb⟩ := mem_filter.mp hu
    obtain ⟨ax,by'⟩ := mem_product.mp hxy
    exact nb (ho x (ha ax) y (hb by') ⟨c,h₁⟩)

lemma Profile.pass_cost (s : p.Profile q) (hq : 10^12 ≤ q)
    (hu : Fintype.card U=Scale.N q) (mix : p.Mixed ⊥ (Scale.h q))
    (mix' : p'.Mixed G (Scale.h q)) (m : Position.Meet p p' q σ) :
    cond p.trials (fun _ => Scale.supp q) p.forbid
      (fun z => ¬p.Pass (p.B z) (p'.Blocked G) q σ) ≤ 1/100 := by
  let S := (univ : Finset U).powersetCard (Scale.h q)
  have h64 : 64 ≤ q := by omega
  have hp : Valid (fun _ : Sym2 U => Scale.supp q) := Scale.supp_valid h64
  have hc : (S.card:ℝ) ≤ (Scale.N q:ℝ)^(Scale.h q) := by
    unfold S
    rw [card_powersetCard,card_univ,hu]
    exact_mod_cast Nat.choose_le_pow _ _
  refine le_trans ?_ ((cond_union hp p.trials p.forbid (S ×ˢ S)
    (p.Miss (p'.Blocked G) σ q)).trans ?_)
  · unfold cond
    apply div_le_div_of_nonneg_right _ (pr_nn hp _ _)
    exact pr_mono hp (fun z _ he => ⟨s.failure_set hq mix mix' m z he.1,he.2⟩)
  · refine le_trans (sum_le_sum (fun T _ => s.miss_cost h64 _ _ T)) ?_
    rw [sum_const,nsmul_eq_mul,card_product,Nat.cast_mul,← sq]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hc 2)
      (Real.exp_pos _).le).trans (Scale.pass_estimate hq)

end
end PL567.Frame
end

section
/- Proposition 5.2 of Liu.  Find a large shadow portion, then test the
   subportion outside the genuine neighbourhood, excluding that label.
   Each step uses precisely the same lower density obstruction. -/

namespace PL567
open Filter Finset
open scoped Classical
noncomputable section

namespace Scale
def Wide (q : ℕ) : Prop := 10^12 ≤ q ∧
  2 * (4 * (R₀:ℝ))^2 ≤ (q:ℝ)^(gamma/2)

lemma wide_eventually : ∀ᶠ q : ℕ in atTop, Wide q := by
  have h : Tendsto (fun q : ℕ => (q:ℝ)^(gamma/2)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num [gamma] : 0 < gamma/2)).comp tendsto_natCast_atTop_atTop
  exact (eventually_ge_atTop _).and (h.eventually (eventually_ge_atTop _))

variable {q : ℕ}

lemma Wide.enough (h : Wide q) {m : ℕ} (hm : t q ≤ 4*R₀*m) : Scale.h q ≤ m := by
  have hq := h.1
  have hp : (0:ℝ) < q := by exact_mod_cast (show 0<q by omega)
  have hq' : 4*R₀ ≤ q^5 := le_trans (le_trans (by decide : 4*R₀ ≤ 10^12) hq)
    (le_self_pow₀ (by omega) (by decide))
  have he : t q ≤ m * q^5 := by rw [mul_comm];exact hm.trans (Nat.mul_le_mul_right _ hq')
  apply Nat.floor_le_of_le
  rw [div_le_iff₀ (by positivity)]
  exact_mod_cast he

lemma Wide.uncrowded (h : Wide q) {m k : ℕ} (hm : t q ≤ 4*R₀*m)
    (hk : (k:ℝ) ≤ (t q:ℝ)^2 / (q:ℝ)^(gamma/2)) : 2*k ≤ m*m := by
  have hq := h.1
  have hp : (0:ℝ)<q := by exact_mod_cast (show 0<q by omega)
  have hd : (0:ℝ)<(q:ℝ)^(gamma/2) := by positivity
  have ht : (t q:ℝ) ≤ 4*R₀*(m:ℝ) := by exact_mod_cast hm
  have he : 2*(k:ℝ) ≤ (m:ℝ)*m := by
    apply (mul_le_mul_iff_left₀ hd).mp
    rw [le_div_iff₀ hd] at hk
    linarith only [hk,pow_le_pow_left₀ (Nat.cast_nonneg _) ht 2,
      mul_le_mul_of_nonneg_right h.2 (sq_nonneg (m:ℝ))]
  exact_mod_cast he

end Scale

namespace Frame
variable {U V : Type} {p : Frame U V} {G : SimpleGraph U} {X Y : Finset U} {q : ℕ}

lemma away_except (cand : ∀ ⦃x y⦄, G.Adj x y → p.Candidate x y) {x y : U} {w : V}
    (fx : p.F w x) (fy : p.F w y) (nx : ¬p.Nbr w x) (ny : ¬p.Nbr w y)
    (b : p.Blocked G x y) : p.Except G (fun v => v≠w) x y := by
  by_cases a : p.Apart x y
  · rcases b with hn | ⟨v,⟨hx,hy⟩|⟨hx,hy⟩⟩ | ⟨v,hv⟩
    · exact False.elim (hn a)
    · exact .inr (.inl ⟨v,fun e => nx (e ▸ hx),a.1,a.2,hx.f,hy⟩)
    · exact .inr (.inl ⟨v,fun e => ny (e ▸ hx),a.1,a.2,hy,hx.f⟩)
    · refine .inr (.inr ⟨v,?_,a,hv⟩)
      intro e
      rcases hv with h|h|h
      · exact (cand h.2).1.2 (show p.P.Adj (p.label v) (p.label y) from e.symm ▸ fy).symm
      · exact (cand h.2).1.2 (show p.P.Adj (p.label v) (p.label x) from e.symm ▸ fx).symm
      · exact (cand h.2).1.2 (show p.P.Adj (p.label v) (p.label y) from e.symm ▸ fy).symm
  · exact .inl a

lemma large_dense (hq : Scale.Wide q) (mix : p.Mixed G (Scale.h q))
    (few : (pairs X X (fun x y => ¬p.Blocked G x y):ℝ) ≤
      (Scale.t q:ℝ)^2 / (q:ℝ)^(Scale.gamma/2))
    (sub : Y ⊆ X) (size : Scale.t q ≤ 4*R₀*Y.card) (Z : V → Prop) (small : p.Small Z Y)
    (cover : ∀ x ∈ Y, ∀ y ∈ Y, p.Blocked G x y → p.Except G Z x y) : False := by
  have hy := hq.enough size
  have hp := (Scale.h_pos (by have := hq.1;omega : 64 ≤ q)).trans_le hy
  let k := pairs Y Y (fun x y => ¬p.Blocked G x y)
  let j := pairs Y Y (p.Blocked G)
  have sub_pairs (R : U → U → Prop) : pairs Y Y R ≤ pairs X X R := by
    apply card_le_card
    intro z hz
    obtain ⟨h'₁,h'₂⟩ := mem_filter.mp hz
    obtain ⟨a,b⟩ := mem_product.mp h'₁
    exact mem_filter.mpr ⟨mem_product.mpr ⟨sub a,sub b⟩,h'₂⟩
  have hc : k ≤ pairs X X (fun x y => ¬p.Blocked G x y) := sub_pairs _
  have htotal : j+k=Y.card*Y.card := by
    have he := card_filter_add_card_filter_not (s:=Y ×ˢ Y) (fun z => p.Blocked G z.1 z.2)
    apply Eq.trans _ (he.trans (card_product _ _))
    unfold j k pairs
    congr 2
    ext z; simp
  have hlow : 2*k ≤ Y.card*Y.card :=
    hq.uncrowded size ((Nat.cast_le.mpr hc).trans few)
  have hhi : 20*j ≤ Y.card*Y.card :=
    (Nat.mul_le_mul_left 20 (pairs.mono cover)).trans (mix _ _ _ hy hy small small)
  have hnn := Nat.mul_pos hp hp
  omega

variable [Fintype U] [Fintype V]

lemma Profile.concentrate (s : p.Profile q) (hq : Scale.Wide q) (mix : p.Mixed G (Scale.h q))
    (cand : ∀ ⦃x y⦄, G.Adj x y → p.Candidate x y)
    (size : Scale.t q ≤ 3 * X.card)
    (few : (pairs X X (fun x y => ¬p.Blocked G x y):ℝ) ≤
      (Scale.t q:ℝ)^2 / (q:ℝ)^(Scale.gamma/2)) :
    ∃ w, Scale.t q ≤ 12*R₀ * (X.filter (p.Nbr w)).card := by
  have h₁ : ¬p.Small (fun _ => True) X := by
    intro hs
    exact large_dense hq mix few (Subset.refl _) (size.trans
      (Nat.mul_le_mul_right _ (by decide : 3 ≤ 4*R₀))) _ hs (fun _ _ _ _ => Blocked.except)
  unfold Small at h₁
  push Not at h₁
  obtain ⟨w,_,hw⟩ := h₁
  refine ⟨w,?_⟩
  by_contra! hn
  let D := X.filter (p.F w)
  let S := D.filter fun x => ¬p.Nbr w x
  have ht : (D.filter (p.Nbr w)).card + S.card = D.card := card_filter_add_card_filter_not _
  have hd : (D.filter (p.Nbr w)).card ≤ (X.filter (p.Nbr w)).card :=
    card_le_card (filter_subset_filter _ (filter_subset _ _))
  have hsize : Scale.t q ≤ 4*R₀*S.card := by
    change X.card < R₀ * D.card at hw
    unfold R₀ at hn hw ⊢
    omega
  have hs : S ⊆ X := (filter_subset _ _).trans (filter_subset _ _)
  have hx : ∀ x ∈ S, p.F w x := fun _ h => (mem_filter.mp (mem_filter.mp h).1).2
  refine large_dense hq mix few hs hsize _ (s.rare hq.1 (hq.enough hsize) hx) ?_
  exact fun x ex y ey => away_except cand (hx x ex) (hx y ey)
    (mem_filter.mp ex).2 (mem_filter.mp ey).2

theorem concentration : ∀ᶠ q : ℕ in atTop,
    ∀ (U V : Type) [Fintype U] [Fintype V] (p : Frame U V) (G : SimpleGraph U) (X : Finset U),
    p.Profile q → p.Mixed G (Scale.h q) → (∀ ⦃x y⦄, G.Adj x y → p.Candidate x y) →
    Scale.t q ≤ 3 * X.card →
    (pairs X X (fun x y => ¬p.Blocked G x y):ℝ) ≤
      (Scale.t q:ℝ)^2 / (q:ℝ)^(Scale.gamma/2) →
    ∃ w, Scale.t q ≤ 12*R₀ * (X.filter (p.Nbr w)).card := by
  filter_upwards [Scale.wide_eventually] with q hq U V _ _ p G X s
  exact s.concentrate hq

end Frame
end
end PL567
end

section
/- Conditioning preserves the upper bound for the increasing event that
there is a small rectangle with many distinct supplementary intermediates. -/
namespace PL567.Frame
open Finset
open scoped Classical
noncomputable section
variable {U V : Type} [Fintype U] [Fintype V] [DecidableEq U]
  {p : Frame U V} {q k r : ℕ}

omit [Fintype V] in
theorem fan_witness {z : Finset (Sym2 U)} (h : Crowd (p.Fan (p.B z)) k r) :
    ∃ f : Fin k → U, ∃ l : Fin r → (Fin k × Fin k),
      (∀ j, p.Apart (f (l j).1) (f (l j).2)) ∧
      Joint (fun j => p.W (f (l j).1) (f (l j).2)) z := by
  obtain ⟨f,g,ig,ne,e⟩ := h
  choose a b ha using e
  choose s hs hz he using (fun j => (ha j).2.witness)
  refine ⟨f,fun j => (a j,b j),fun j => (ha j).1,s,hs,?_,hz⟩
  intro i j nij
  have no (u v : Fin k) (e : s(f u,g i) = s(f v,g j)) : False := by
    rcases Sym2.eq_iff.mp e with d|d
    · exact nij (ig d.2)
    · exact ne u j d.1
  apply disjoint_left.mpr
  intro m hi hj
  have l : m = s(f (a i),g i) ∨ m = s(f (b i),g i) := by simpa using he i hi
  have r' : m = s(f (a j),g j) ∨ m = s(f (b j),g j) := by simpa using he j hj
  rcases l with l|l <;> rcases r' with r'|r' <;> exact no _ _ (l.symm.trans r')

omit [Fintype V] in
theorem fan_inc (p : Frame U V) (k r : ℕ) :
    Monotone (fun z => Crowd (p.Fan (p.B z)) k r) := by
  rintro z z' h ⟨f,g,ig,ne,e⟩
  refine ⟨f,g,ig,ne,?_⟩
  have b : p.B z ≤ p.B z' := fun _ _ a => ⟨a.1,h a.2⟩
  intro j
  obtain ⟨i,l,a,t⟩ := e j
  refine ⟨i,l,a,?_⟩
  rcases t with ⟨u,v⟩|⟨u,v⟩|⟨u,v⟩
  · exact .inl ⟨u,b v⟩
  · exact .inr (.inl ⟨u,b v⟩)
  · exact .inr (.inr ⟨b u,b v⟩)

def fanCost (k r n q : ℕ) : ℝ := (n:ℝ)^k * (((k:ℝ)*k)^r * (1/(q:ℝ)^9)^r)

theorem Profile.fan_bound (h : p.Profile q) (hq : 64 ≤ q) (k r : ℕ) :
    cond p.trials (fun _ => Scale.supp q) p.forbid (fun z => Crowd (p.Fan (p.B z)) k r)
      ≤ fanCost k r (Fintype.card U) q := by
  let w := fun _ : Sym2 U => Scale.supp q
  have hp : Valid w := Scale.supp_valid hq
  let A := fun (f : Fin k → U) (l : Fin r → (Fin k × Fin k)) (z : Finset (Sym2 U)) =>
    (∀ j, p.Apart (f (l j).1) (f (l j).2)) ∧
      Joint (fun j => p.W (f (l j).1) (f (l j).2)) z
  have paid (f : Fin k → U) (l : Fin r → (Fin k × Fin k)) :
      pr p.trials w (A f l) ≤ (1/(q:ℝ)^9)^r := by
    refine pr_restrict hp _ _ (by positivity) ?_
    intro ad
    refine (joint hp _).trans ?_
    have b := prod_le_prod₀ (s:=univ) (fun j _ => sum_nonneg (fun c _ => cost_nn hp _ c))
      (fun j _ => h.w_cost hq (ad j))
    rw [prod_const,card_univ,Fintype.card_fin] at b
    exact b
  have first (f : Fin k → U) := union_const hp p.trials (A f) (paid f)
  have second := union_const hp p.trials (fun f z => ∃ l, A f l z) first
  simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_prod,Nat.cast_pow,Nat.cast_mul] at second
  exact (cond_increasing hp _ p.forbid (fan_inc p k r)).trans
    ((pr_mono hp (fun z _ s => fan_witness s)).trans second)

end
end PL567.Frame
end

section
/- The sizes of the two exceptional rectangle events tend to zero,
uniformly in the seed degree. -/
namespace PL567
open Finset Filter Scale
open scoped Classical
noncomputable section

def blockConst (k r : ℕ) := (Fintype.card (RandomBlock.Half r → RandomBlock.Half r):ℝ) *
  (k+1:ℝ)^(Fintype.card (RandomBlock.Half r))
def supConst (k r : ℕ) := ((k:ℝ)*k)^r

lemma spend {b : ℝ} {u v r q : ℕ} (hq : 1 ≤ (q:ℝ)) (hb : 1000*b ≤ (q:ℝ))
    (hu : u+1 ≤ v*r) :
    (q:ℝ)^u * (b * (1/(q:ℝ)^v)^r) ≤ 1/1000 := by
  have hp : (0:ℝ) < q := zero_lt_one.trans_le hq
  rw [div_pow,one_pow,←pow_mul,←mul_assoc,←mul_div_assoc,mul_one]
  apply (div_le_div_iff₀ (pow_pos hp _) (by norm_num : (0:ℝ)<1000)).mpr
  rw [one_mul]
  calc
    _ = (q:ℝ)^u * (1000*b) := by ring
    _ ≤ (q:ℝ)^u * q := mul_le_mul_of_nonneg_left hb (pow_nonneg hp.le _)
    _ ≤ _ := by rw [←pow_succ]; exact pow_le_pow_right₀ hq hu

namespace RandomBlock
lemma path_rewrite (q D k r : ℕ) :
    pathCost k r (n q) (rho q (n q) (mu q D)) =
      (q:ℝ)^(600*k) * (blockConst k r *
        ((n q:ℝ)*rho q (n q) (mu q D)^2)^r) := by
  have eq : Fintype.card (Half r) = 2*r := by simp [Half,mul_comm]
  unfold pathCost blockConst
  rw [eq,mul_pow,←pow_mul,show ((n q:ℝ)^k) = (q:ℝ)^(600*k) by
    rw [n,Nat.cast_pow,pow_mul]]
  simp only [mul_assoc,mul_left_comm,mul_comm]

lemma Size.paid {S V : Type} [Fintype S] [Fintype V] {q D : ℕ}
    (h : Size q D) (hS : Fintype.card S = q) (hV : Fintype.card V = n q)
    (hb : 1000 * blockConst K₁ K₂ ≤ (q:ℝ)) :
    cond (trials S V) (prob S V q D) (bad S V) (fun t => Crowd (Tie t) K₁ K₂) ≤
      1/1000 := by
  have hs := tie_bound (h.rates hS hV) K₁ K₂ (bad S V)
  rw [hS,hV,path_rewrite] at hs
  have hnr : n q * rho q (n q) (mu q D) ≤ D0 q := by
    rw [mul_comm]; exact (le_div_iff₀ h.np).mp h.rho_cap
  have h2 : (n q:ℝ)*rho q (n q) (mu q D)^2 ≤ 1 / (q:ℝ)^21 := by
    rw [pow_two,←mul_assoc]
    exact (mul_le_mul_of_nonneg_right hnr h.rpos).trans h.collision21
  have he : 600*K₁+1 ≤ 21*K₂ := by decide
  have nn : 0 ≤ blockConst K₁ K₂ := by unfold blockConst; positivity
  exact hs.trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg h.np.le (sq_nonneg _)) h2 K₂) nn)
    (pow_nonneg h.pos.le _)).trans (spend h.q1 hb he))

end RandomBlock

theorem Frame.Profile.paid {U V : Type} [Fintype U] [Fintype V] [DecidableEq U]
    {p : Frame U V} {q : ℕ} (h : p.Profile q) (hq : 64 ≤ q) (hu : Fintype.card U = N q)
    (hb : 1000 * supConst K₁ K₂ ≤ (q:ℝ)) :
    cond p.trials (fun _ => supp q) p.forbid (fun z => Crowd (p.Fan (p.B z)) K₁ K₂) ≤
      1/1000 := by
  have hs := h.fan_bound hq K₁ K₂
  rw [hu,Frame.fanCost,N_eq,Nat.cast_pow,←pow_mul] at hs
  have hg : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have he : 672*K₁+1 ≤ 9*K₂ := by decide
  exact hs.trans (spend hg hb he)

theorem crowd_budget : ∀ᶠ q : ℕ in atTop,
    1000 * blockConst K₁ K₂ ≤ (q:ℝ) ∧ 1000 * supConst K₁ K₂ ≤ (q:ℝ) :=
  (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)).and
    (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _))

end
end PL567
end
