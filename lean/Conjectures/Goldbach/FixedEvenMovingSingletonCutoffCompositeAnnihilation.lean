import Mathlib

open Finset
namespace Moving752

def cross (S M : Finset ℕ) := (S ×ˢ M).image (fun x => ({x.1,x.2} : Finset ℕ))

theorem ccard {S M : Finset ℕ} (hd : Disjoint S M) :
    (cross S M).card = S.card * M.card := by
  unfold cross
  rw [card_image_of_injOn,card_product]
  intro a ha b hb he
  obtain ⟨as',am⟩ := mem_product.mp ha
  obtain ⟨bs,bm⟩ := mem_product.mp hb
  change ({a.1,a.2} : Finset ℕ) = {b.1,b.2} at he
  have h₁ : a.1 ∈ ({b.1,b.2} : Finset ℕ) := he ▸ (by simp : a.1 ∈ ({a.1,a.2} : Finset ℕ))
  have h₂ : a.2 ∈ ({b.1,b.2} : Finset ℕ) := he ▸ (by simp : a.2 ∈ ({a.1,a.2} : Finset ℕ))
  simp only [mem_insert,mem_singleton] at h₁ h₂
  exact Prod.ext (h₁.resolve_right fun h => disjoint_left.mp hd as' (h.symm ▸ bm))
    (h₂.resolve_left fun h => disjoint_left.mp hd bs (h ▸ am))

theorem ciff {S M A : Finset ℕ} (hd : Disjoint S M) :
    A ∈ cross S M ↔ A.card = 2 ∧ (A ∩ S).card = 1 ∧ (A ∩ M).card = 1 := by
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp h
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    have h₁ := disjoint_left.mp hd ha
    have h₂ := disjoint_left.mp hd.symm hb
    have ne : a ≠ b := fun h => h₁ (h.symm ▸ hb)
    have e₁ : ({a,b} : Finset ℕ) ∩ S = {a} := by ext x; simp; grind
    have e₂ : ({a,b} : Finset ℕ) ∩ M = {b} := by ext x; simp; grind
    change ({a,b} : Finset ℕ).card = 2 ∧ _ ∧ _
    simpa only [e₁,e₂,card_singleton,and_true] using (show ({a,b} : Finset ℕ).card = 2 by simp [ne])
  · rintro ⟨h,hs,hm⟩
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (A ∩ S).card by omega)
    obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (A ∩ M).card by omega)
    obtain ⟨ha,hs⟩ := mem_inter.mp ha
    obtain ⟨hb,hm⟩ := mem_inter.mp hb
    have ne : a ≠ b := fun e => disjoint_left.mp hd hs (e.symm ▸ hm)
    refine mem_image.mpr ⟨(a,b),mem_product.mpr ⟨hs,hm⟩,?_⟩
    exact eq_of_subset_of_card_le (insert_subset ha (singleton_subset_iff.mpr hb)) (by simp [h,ne])

def weight (S M R A : Finset ℕ) : ℤ :=
  if A = ∅ then 1
  else if A.card = 1 ∧ A ⊆ S ∪ M ∪ R then -1
  else if A.card = 2 ∧ (A ∩ S).card = 1 ∧ (A ∩ M).card = 1 then 2
  else if A.card = 2 ∧ A ⊆ M then 1 else 0

theorem count {S M R I : Finset ℕ} (hs : S ⊆ I) (hm : M ⊆ I) (hr : R ⊆ I)
    (hd : Disjoint S M) (hu : Disjoint (S ∪ M) R) :
    ∑ A ∈ I.powerset, weight S M R A =
      1 - (S.card:ℤ) - M.card - R.card + 2*(S.card:ℤ)*M.card + Nat.choose M.card 2 := by
  let U := S ∪ M ∪ R
  have H (A : Finset ℕ) : weight S M R A =
      (if A = ∅ then (1:ℤ) else 0) -
      (if A ∈ U.powersetCard 1 then 1 else 0) +
      (if A ∈ cross S M then 2 else 0) +
      (if A ∈ M.powersetCard 2 then 1 else 0) := by
    have hn (hb : A ⊆ M) : (A ∩ S).card = 0 := by
      rw [disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left hb hd.symm),card_empty]
    simp only [weight,U,mem_powersetCard,ciff hd]
    by_cases he : A = ∅
    · simp [he]
    · simp only [he,↓reduceIte]
      split_ifs <;> grind
  have hc : cross S M ⊆ I.powerset := by
    intro A ha
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp ha
    exact mem_powerset.mpr (insert_subset (hs (mem_product.mp hab).1)
      (singleton_subset_iff.mpr (hm (mem_product.mp hab).2)))
  have hU : U ⊆ I := union_subset (union_subset hs hm) hr
  have pc {P : Finset ℕ} (h : P ⊆ I) (n : ℕ) : P.powersetCard n ⊆ I.powerset :=
    fun _ hA => mem_powerset.mpr ((mem_powersetCard.mp hA).1.trans h)
  have ev (X : Finset (Finset ℕ)) (hh : X ⊆ I.powerset) (c : ℤ) :
      (∑ A ∈ I.powerset, if A ∈ X then c else 0) = (X.card:ℤ)*c := by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hh,sum_const,nsmul_eq_mul]
  simp_rw [H]
  rw [sum_add_distrib,sum_add_distrib,sum_sub_distrib,ev _ (pc hU 1),ev _ hc,ev _ (pc hm 2),
    card_powersetCard,card_powersetCard,ccard hd]
  have e : U.card = S.card + M.card + R.card := by unfold U; rw [card_union_of_disjoint hu,card_union_of_disjoint hd]
  rw [e]
  simp
  ring


theorem costs {S M R : Finset ℕ} {t : ℕ → ℝ}
    (hd : Disjoint S M) (hs : ∀ p ∈ S, t p ≤ 140.30) (hm : ∀ p ∈ M, t p ≤ 295)
    (hr : ∀ p ∈ R, t p ≤ 573) (A : Finset ℕ) :
    |weight S M R A| ≤ 2 ∧ (weight S M R A ≠ 0 → (∑ p ∈ A, t p) ≤ 590) := by
  constructor
  · unfold weight; split_ifs <;> norm_num
  intro hh
  unfold weight at hh
  split_ifs at hh with h h1 h2 h3
  · subst A; simp
  · obtain ⟨a,rfl⟩ := card_eq_one.mp h1.1
    rw [sum_singleton]
    rcases mem_union.mp (singleton_subset_iff.mp h1.2) with h|h
    · rcases mem_union.mp h with h|h
      · linarith [hs a h]
      · linarith [hm a h]
    · linarith [hr a h]
  · obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp ((ciff hd).mpr h2)
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    have ne : a ≠ b := fun e => disjoint_left.mp hd ha (e.symm ▸ hb)
    simp only [sum_insert (notMem_singleton.mpr ne),sum_singleton]
    linarith [hs a ha,hm b hb]
  · refine (sum_le_sum (g := fun _ => (295:ℝ)) fun i hi => hm i (h3.2 hi)).trans ?_
    rw [sum_const,h3.1]; norm_num
  · contradiction

def table : Finset (ℕ × ℕ × ℕ × ℕ) :=
  {(0,0,2,1), (1,0,2,0), (1,0,1,0), (0,1,1,0), (0,2,1,0), (1,1,1,1)}

theorem classify (i j k : ℕ) (a b g T : ℝ)
    (hi : i ≤ 1) (ha : 90*(i:ℝ) ≤ a) (ha' : a ≤ 140.30*i)
    (hb : 282*(j:ℝ) ≤ b) (hb' : b ≤ 295*j)
    (hg : 429*(k:ℝ) ≤ g) (hg' : k = 0 → g = 0)
    (hs : i = 1 → (429:ℝ)*j ≤ j*a+b)
    (ht : T = a+b+g) (ht₀ : 1000 ≤ T) (ht₁ : T ≤ 1001) :
    (k = 1 ∧ ((i = 0 ∧ j = 0 ∨ i = 1 ∧ j = 0 ∨ i = 0 ∧ j = 1 ∨ i = 0 ∧ j = 2) ∧
        ¬ (T/2 < g ∧ g ≤ 573) ∨ i = 1 ∧ j = 1 ∧ T/2 < g ∧ g ≤ 573)) ∨
    (k = 2 ∧ j = 0 ∧ (i = 0 ∧ g = T ∨ i = 1 ∧ g ≤ 911)) := by
  have h₀ : (i:ℝ) ≤ 1 := by exact_mod_cast hi
  have h₁ : j ≤ 3 := by
    by_contra! h
    have : (4:ℝ) ≤ j := by exact_mod_cast h
    linarith [Nat.cast_nonneg (α := ℝ) k,Nat.cast_nonneg (α := ℝ) i]
  have h₂ : k ≤ 2 := by
    by_contra! h
    have : (3:ℝ) ≤ k := by exact_mod_cast h
    linarith [Nat.cast_nonneg (α := ℝ) j,Nat.cast_nonneg (α := ℝ) i]
  have h₃ : k ≠ 0 := by
    intro hk
    have := hg' hk
    by_cases hj : j ≤ 2
    · have : (j:ℝ) ≤ 2 := by exact_mod_cast hj
      linarith
    have hj' : j = 3 := by omega
    rw [hj'] at hb' hs
    have hi' : i = 1 := by
      by_contra h
      rw [show i = 0 by omega] at ha'
      norm_num at ha' hb'
      linarith
    have := hs hi'
    norm_num at this
    linarith
  have h₄ : 90*(i:ℝ)+282*j+429*k ≤ 1001 := by linarith
  have h₅ : 90*i+282*j+429*k ≤ 1001 := by exact_mod_cast h₄
  rcases (show (k=1 ∧ (i=0 ∧ j=0 ∨ i=1 ∧ j=0 ∨ i=0 ∧ j=1 ∨ i=0 ∧ j=2 ∨ i=1 ∧ j=1)) ∨
      (k=2 ∧ j=0) by omega) with ⟨hk,hij⟩|⟨hk,hj⟩
  · left
    refine ⟨hk,?_⟩
    rcases hij with h|h|h|h|h
    · refine Or.inl ⟨Or.inl h,?_⟩; rw [h.1] at ha'; rw [h.2] at hb'; norm_num at ha' hb'; intro h; linarith [h.2]
    · refine Or.inl ⟨Or.inr (Or.inl h),?_⟩; rw [h.2] at hb'; norm_num at hb'; intro h; linarith [h.2]
    · refine Or.inl ⟨Or.inr (Or.inr (Or.inl h)),?_⟩; rw [h.1] at ha'; rw [h.2] at hb'; norm_num at ha' hb'; intro h; linarith [h.2]
    · refine Or.inl ⟨Or.inr (Or.inr (Or.inr h)),?_⟩; rw [h.2] at hb; rw [h.1] at ha; norm_num at hb ha; intro h; linarith [h.1]
    · refine Or.inr ⟨h.1,h.2,?_⟩
      have hx := hs h.1
      rw [h.2] at hx hb'
      norm_num at hx hb'
      constructor <;> linarith
  · right
    refine ⟨hk,hj,?_⟩
    rw [hj] at hb hb'
    norm_num at hb hb'
    rcases (show i = 0 ∨ i = 1 by omega) with h|h
    · rw [h] at ha ha'; norm_num at ha ha'; exact Or.inl ⟨h,by linarith⟩
    · rw [h] at ha; norm_num at ha; exact Or.inr ⟨h,by linarith⟩

set_option maxHeartbeats 900000 in
theorem topcases (I G : Finset ℕ) (t : ℕ → ℝ) (i j : ℕ) (a b T : ℝ)
    (hi : i ≤ 1) (ha : 90*(i:ℝ) ≤ a) (ha' : a ≤ 140.30*i)
    (hb : 282*(j:ℝ) ≤ b) (hb' : b ≤ 295*j)
    (hs : i = 1 → (429:ℝ)*j ≤ j*a+b)
    (ht : T = a+b+∑ p ∈ G, t p) (ht₀ : 1000 ≤ T) (ht₁ : T ≤ 1001)
    (hg : G = I.filter (fun p => 429 ≤ t p)) (he : ∀ p ∈ I, 2*t p ≠ T) :
    let h := (I.filter fun p => T/2 < t p ∧ t p ≤ 573).card
    (i=0 ∧ j=0 ∧ G.card=1 ∧ h=0) ∨ (i,j,G.card,h) ∈ table := by
  let P := fun p => T/2 < t p ∧ t p ≤ 573
  have hr : I.filter P = G.filter P := by
    ext x
    rw [hg]
    simp only [mem_filter,P]
    constructor
    · rintro ⟨h,h',h''⟩; exact ⟨⟨h,by linarith⟩,h',h''⟩
    · tauto
  change (i=0 ∧ j=0 ∧ G.card=1 ∧ (I.filter P).card=0) ∨ (i,j,G.card,(I.filter P).card) ∈ table
  rw [hr]
  have hx (p) (hp : p ∈ G) : p ∈ I ∧ 429 ≤ t p := mem_filter.mp (hg ▸ hp)
  have hv : 429*(G.card:ℝ) ≤ ∑ p ∈ G, t p := by
    simpa [mul_comm] using (sum_le_sum (s := G) (f := fun _ => (429:ℝ)) fun p hp => (hx p hp).2)
  have hz : G.card = 0 → (∑ p ∈ G, t p) = 0 := fun h => by simp [card_eq_zero.mp h]
  rcases classify i j G.card a b _ T hi ha ha' hb hb' hv hz hs ht ht₀ ht₁ with
    ⟨hk,hij⟩|⟨hk,hj,hij⟩
  · obtain ⟨p,hp⟩ := card_eq_one.mp hk
    rw [hp] at hij ⊢
    simp only [sum_singleton] at hij
    rcases hij with ⟨hij,hf⟩|⟨h₁,h₂,hf⟩
    · have hn : ¬P p := hf
      rcases hij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [filter_insert,filter_singleton,table,hn]
    · have hn : P p := hf
      simp [filter_insert,filter_singleton,table,hn,h₁,h₂]
  · obtain ⟨p,q,hpq,hG⟩ := card_eq_two.mp hk
    have hp := hx p (by simp [hG])
    have hq := hx q (by simp [hG])
    rw [hG] at hij ⊢
    simp only [sum_insert (notMem_singleton.mpr hpq),sum_singleton] at hij
    right
    rcases hij with ⟨hi',h⟩|⟨hi',h⟩
    · rcases lt_or_gt_of_ne (he p hp.1) with hl|hl
      · have hp' : ¬P p := fun hh => by linarith [hh.1]
        have hq' : P q := by unfold P; constructor <;> linarith [hp.2]
        simp [filter_insert,filter_singleton,table,hpq,hi',hj,hp',hq']
      · have hp' : P p := by unfold P; constructor <;> linarith [hq.2]
        have hq' : ¬P q := fun hh => by linarith [hh.1]
        simp [filter_insert,filter_singleton,table,hpq,hi',hj,hp',hq']
    · have hp' : ¬P p := fun hh => by linarith [hh.1,hq.2]
      have hq' : ¬P q := fun hh => by linarith [hh.1,hp.2]
      simp [filter_insert,filter_singleton,table,hpq,hi',hj,hp',hq']

theorem finish (i j k h : ℕ)
    (ht : (i=0 ∧ j=0 ∧ k=1 ∧ h=0) ∨ (i,j,k,h) ∈ table) :
    (1 - (i:ℤ) - j - h + 2*(i:ℤ)*j + Nat.choose j 2 = if i+j+k=1 then 1 else 0) ∧
    (1 < i+j+k → (i,j,k,h) ∈ table) := by
  simp only [table,mem_insert,mem_singleton,Prod.mk.injEq] at ht
  rcases ht with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩ <;> decide

end Moving752

set_option maxHeartbeats 1800000 in
theorem Conjectures.Goldbach.FixedEvenMovingSingletonCutoffCompositeAnnihilation : (by
  classical
  exact ∀ (I : Finset ℕ) (t : ℕ → ℝ),
    let cost := fun A : Finset ℕ => ∑ p ∈ A, t p
    let T := cost I
    let small := fun a : ℝ => 90 ≤ a ∧ a ≤ 140.30
    let mid := fun a : ℝ => 282 ≤ a ∧ a ≤ 295
    1000 ≤ T → T ≤ 1001 → (∀ p ∈ I, 2*t p ≠ T) →
    (∀ A ∈ I.powerset, A.Nonempty → small (cost A) ∨ mid (cost A) ∨ 429 ≤ cost A) →
    let S := I.filter (fun p => small (t p))
    let M := I.filter (fun p => mid (t p))
    let G := I.filter (fun p => 429 ≤ t p)
    let i := S.card
    let j := M.card
    let k := G.card
    let R := fun L : ℝ => I.filter (fun p => L < t p ∧ t p ≤ 573)
    let h := fun L : ℝ => (R L).card
    let w := fun (L : ℝ) (A : Finset ℕ) =>
      if A = ∅ then (1 : ℤ)
      else if A.card = 1 ∧ A ⊆ S ∪ M ∪ R L then -1
      else if A.card = 2 ∧ (A ∩ S).card = 1 ∧ (A ∩ M).card = 1 then 2
      else if A.card = 2 ∧ A ⊆ M then 1 else 0
    let H := fun L : ℝ => ∑ A ∈ I.powerset, w L A
    (∀ L : ℝ, 500 ≤ L → L ≤ 501 →
      (∀ A ∈ I.powerset, |w L A| ≤ 2 ∧ (w L A ≠ 0 → cost A ≤ 590)) ∧
      H L = 1 - (i : ℤ) - (j : ℤ) - (h L : ℤ) + 2*(i : ℤ)*j + (Nat.choose j 2 : ℤ)) ∧
    H (T/2) = (if I.card = 1 then 1 else 0) ∧
    (1 < I.card →
      (i,j,k,h (T/2)) ∈ ({(0,0,2,1), (1,0,2,0), (1,0,1,0), (0,1,1,0),
        (0,2,1,0), (1,1,1,1)} : Finset (ℕ × ℕ × ℕ × ℕ)))) := by
  classical
  intro I t cost T small mid ht hu he hgap S M G i j k R h w H
  have hs : S ⊆ I := filter_subset ..
  have hm : M ⊆ I := filter_subset ..
  have hS {p} (hp : p ∈ S) : 90 ≤ t p ∧ t p ≤ 140.30 := (mem_filter.mp hp).2
  have hM {p} (hp : p ∈ M) : 282 ≤ t p ∧ t p ≤ 295 := (mem_filter.mp hp).2
  have hd : Disjoint S M := disjoint_left.mpr fun _ a b => by linarith [(hS a).2,(hM b).1]
  have dis {L : ℝ} (hl : 295 < L) : Disjoint (S ∪ M) (I.filter fun p => L < t p ∧ t p ≤ 573) := by
    apply disjoint_left.mpr
    intro x hx hy
    have hh := (mem_filter.mp hy).2.1
    rcases mem_union.mp hx with h'|h'
    · linarith [(hS h').2]
    · linarith [(hM h').2]
  have formula (L : ℝ) (hl : 500 ≤ L) :
      H L = 1 - (i : ℤ) - j - h L + 2*(i : ℤ)*j + Nat.choose j 2 :=
    Moving752.count hs hm (show R L ⊆ I from filter_subset ..) hd (dis (by linarith : 295 < L))
  refine ⟨fun L hl _ => ⟨?_,formula L hl⟩,?_⟩
  · intro A _
    exact Moving752.costs (t := t) (R := R L) hd (fun _ h' => (hS h').2)
      (fun _ h' => (hM h').2) (fun _ h' => (mem_filter.mp h').2.2) A
  have hU : S ∪ M ∪ G = I := by
    apply Subset.antisymm (union_subset (union_subset hs hm) (filter_subset ..))
    intro p hp
    have h' := hgap {p} (mem_powerset.mpr (singleton_subset_iff.mpr hp)) (singleton_nonempty p)
    simp only [cost,sum_singleton] at h'
    simp only [S,M,G,mem_union,mem_filter,hp,true_and]
    tauto
  have hg : Disjoint (S ∪ M) G := by
    apply disjoint_left.mpr
    intro p hp hx
    have hu' : 429 ≤ t p := (mem_filter.mp hx).2
    rcases mem_union.mp hp with h'|h'
    · linarith [(hS h').2]
    · linarith [(hM h').2]
  have two (p q : ℕ) (hp : p ∈ I) (hq : q ∈ I) (hn : p ≠ q) :
      small (t p+t q) ∨ mid (t p+t q) ∨ 429 ≤ t p+t q := by
    have hh := hgap {p,q} (mem_powerset.mpr (insert_subset hp (singleton_subset_iff.mpr hq)))
      (insert_nonempty ..)
    simpa only [cost,sum_insert (notMem_singleton.mpr hn),sum_singleton] using hh
  have hi : i ≤ 1 := by
    apply card_le_one.mpr
    intro p hp q hq
    by_contra hn
    have hh := two p q (hs hp) (hs hq) hn
    dsimp only [small,mid] at hh
    rcases hh with hh|hh|hh <;> linarith [(hS hp).1,(hS hp).2,(hS hq).1,(hS hq).2]
  have hsm (hi' : S.card = 1) : (429:ℝ)*M.card ≤ (M.card:ℝ)*cost S+cost M := by
    obtain ⟨p,hp⟩ := card_eq_one.mp hi'
    have hps : p ∈ S := hp.symm ▸ mem_singleton_self _
    have hh (q) (hq : q ∈ M) : 429 ≤ t p+t q := by
      have hh := two p q (hs hps) (hm hq) (fun e => disjoint_left.mp hd hps (e.symm ▸ hq))
      dsimp only [small,mid] at hh
      rcases hh with hh|hh|hh <;> linarith [(hS hps).1,(hM hq).1]
    have hx := sum_le_sum hh
    rw [sum_add_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at hx
    simp only [hp,cost,sum_singleton,mul_comm (429:ℝ)]
    exact hx
  have eq : T = cost S + cost M + cost G := by
    change (∑ p ∈ I, t p) = _
    rw [← hU,sum_union hg,sum_union hd]
  have hI : I.card = i+j+k := by rw [← hU,card_union_of_disjoint hg,card_union_of_disjoint hd]
  have Hs := Moving752.topcases I G t i j (cost S) (cost M) T hi
    (by simpa [cost,i,mul_comm] using (sum_le_sum (s := S) (f := fun _ => (90:ℝ)) fun p hp => (hS hp).1))
    (by simpa [cost,i,mul_comm] using (sum_le_sum (s := S) (g := fun _ => (140.30:ℝ)) fun p hp => (hS hp).2))
    (by simpa [cost,j,mul_comm] using (sum_le_sum (s := M) (f := fun _ => (282:ℝ)) fun p hp => (hM hp).1))
    (by simpa [cost,j,mul_comm] using (sum_le_sum (s := M) (g := fun _ => (295:ℝ)) fun p hp => (hM hp).2))
    hsm eq ht hu rfl he
  rw [formula _ (by linarith),hI]
  exact Moving752.finish i j k (h (T/2)) Hs
