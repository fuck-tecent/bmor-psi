import Conjectures.Erdos.P838.Growth

/- The separated-copy argument for directional chains, following Howe, Huffman,
Kohlmeyer and Kruer, The minimum number of convex subsets of a planar point
set, Section 2. We retain an extra empty outcome on both sides. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos838
namespace Doubling

variable {A B S : Finset Pt} {cap : Bool} {M : ℝ}

def shift (u v : ℝ) (a : Pt) : Pt := !₂[x a + u, y a + v]

@[simp] lemma x_shift (u v : ℝ) (a : Pt) : x (shift u v a) = x a + u := rfl
@[simp] lemma y_shift (u v : ℝ) (a : Pt) : y (shift u v a) = y a + v := rfl

lemma shift_inj (u v : ℝ) : Function.Injective (shift u v) := by
  intro a b he
  have ex : x a = x b := add_right_cancel (show x a + u = x b + u from congrArg x he)
  have ey : y a = y b := add_right_cancel (show y a + v = y b + v from congrArg y he)
  apply PiLp.ext
  intro i
  fin_cases i
  · exact ex
  · exact ey

@[simp] lemma slope_shift (u v : ℝ) (a b : Pt) :
    slope (shift u v a) (shift u v b) = slope a b := by
  simp [slope]

@[simp] lemma time_shift (cap : Bool) (u v : ℝ) (a b : Pt) :
    time cap (shift u v a) (shift u v b) = time cap a b := by simp [time]

lemma regular_shift (hS : Regular S) (u v : ℝ) : Regular (S.image (shift u v)) := by
  constructor
  · intro a ha b hb he
    obtain ⟨a,ha0,rfl⟩ := mem_image.mp ha
    obtain ⟨b,hb0,rfl⟩ := mem_image.mp hb
    rw [x_shift,x_shift,add_left_inj] at he
    exact congrArg _ (hS.inj ha0 hb0 he)
  · intro a ha b hb c hc hab hbc
    obtain ⟨a,ha0,rfl⟩ := mem_image.mp ha
    obtain ⟨b,hb0,rfl⟩ := mem_image.mp hb
    obtain ⟨c,hc0,rfl⟩ := mem_image.mp hc
    simp only [x_shift, add_lt_add_iff_right] at hab hbc
    rw [slope_shift, slope_shift]
    exact hS.neq a ha0 b hb0 c hc0 hab hbc

lemma shift_back (u v : ℝ) (cap : Bool) (S : Finset Pt) :
    (chains cap (S.image (shift u v))).card ≤ (chains cap S).card := by
  apply le_trans _ (card_image_le (f := fun T : Finset Pt => T.image (shift u v))
    (s := chains cap S))
  apply card_le_card
  intro T hT
  obtain ⟨hs,hne,hc⟩ := mem_filter.mp hT
  let W := S.filter (fun a => shift u v a ∈ T)
  have he : W.image (shift u v) = T := by
    ext a
    constructor
    · intro ha
      obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
      exact (mem_filter.mp hp).2
    · intro ha
      obtain ⟨p,hp,rfl⟩ := mem_image.mp (mem_powerset.mp hs ha)
      exact mem_image.mpr ⟨p,mem_filter.mpr ⟨hp,ha⟩,rfl⟩
  refine mem_image.mpr ⟨W, mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _), ?_, ?_⟩,he⟩
  · rw [← he] at hne
    exact image_nonempty.mp hne
  · intro a ha b hb c hc' hab hbc
    have hi := hc _ (mem_filter.mp ha).2 _ (mem_filter.mp hb).2 _ (mem_filter.mp hc').2
      (by simpa only [x_shift,add_lt_add_iff_right]) (by simpa only [x_shift,add_lt_add_iff_right])
    simpa only [time_shift] using hi

structure Separated (A B : Finset Pt) (M : ℝ) : Prop where
  first : ∀ a ∈ A, ∀ b ∈ B, x a < x b
  low : ∀ a ∈ A, ∀ b ∈ A, slope a b < M
  high : ∀ a ∈ B, ∀ b ∈ B, slope a b < M
  cross : ∀ a ∈ A, ∀ b ∈ B, M < slope a b

lemma Separated.disjoint (h : Separated A B M) : Disjoint A B := by
  exact Finset.disjoint_left.mpr fun a ha hb => (lt_irrefl _ (h.first a ha a hb))

lemma Separated.regular (h : Separated A B M) (hA : Regular A) (hB : Regular B) :
    Regular (A ∪ B) := by
  constructor
  · intro a ha b hb he
    rcases mem_union.mp ha with ha|ha <;> rcases mem_union.mp hb with hb|hb
    · exact hA.inj ha hb he
    · exact (h.first _ ha _ hb).ne.elim he
    · exact (h.first _ hb _ ha).ne'.elim he
    · exact hB.inj ha hb he
  · intro a ha b hb c hc hab hbc
    rcases mem_union.mp hb with hb|hb
    · have ha' := (mem_union.mp ha).resolve_right (fun e => hab.not_ge (h.first _ hb _ e).le)
      rcases mem_union.mp hc with hc|hc
      · exact hA.neq a ha' b hb c hc hab hbc
      · exact ((h.low _ ha' _ hb).trans (h.cross _ hb _ hc)).ne
    · have hc' := (mem_union.mp hc).resolve_left (fun e => hbc.not_ge (h.first _ e _ hb).le)
      rcases mem_union.mp ha with ha|ha
      · exact ((h.high _ hb _ hc').trans (h.cross _ ha _ hb)).ne'
      · exact hB.neq a ha b hb c hc' hab hbc

lemma bound (S : Finset Pt) (F : Pt → Pt → ℝ) : ∃ t : ℝ, ∀ a ∈ S, ∀ b ∈ S, F a b < t := by
  obtain ⟨u,hu⟩ := ((S ×ˢ S).image (fun z : Pt × Pt => F z.1 z.2)).finite_toSet.bddAbove
  exact ⟨u+1, fun a ha b hb => lt_of_le_of_lt
    (hu (show F a b ∈ ((S ×ˢ S).image (fun z : Pt × Pt => F z.1 z.2) : Finset ℝ) from
      mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,rfl⟩)) (lt_add_one _)⟩

lemma separated_copy (S : Finset Pt) :
    ∃ u v M : ℝ, Separated S (S.image (shift u v)) M := by
  obtain ⟨u,hu⟩ := bound S (fun a b => x a - x b)
  obtain ⟨M,hM⟩ := bound S slope
  obtain ⟨v,hv⟩ := bound S (fun a b => M * (x b + u - x a) - y b + y a)
  refine ⟨u,v,M,?_,hM,?_,?_⟩
  · intro a ha b hb
    obtain ⟨b,hb0,rfl⟩ := mem_image.mp hb
    rw [x_shift]
    linarith [hu a ha b hb0]
  · intro a ha b hb
    obtain ⟨a,ha0,rfl⟩ := mem_image.mp ha
    obtain ⟨b,hb0,rfl⟩ := mem_image.mp hb
    rw [slope_shift]
    exact hM a ha0 b hb0
  · intro a ha b hb
    obtain ⟨b,hb0,rfl⟩ := mem_image.mp hb
    rw [slope, x_shift, y_shift, lt_div_iff₀]
    · linarith [hv a ha b hb0]
    · linarith [hu a ha b hb0]

def tiny (A : Finset Pt) := insert (∅ : Finset Pt) (A.image (fun a => ({a} : Finset Pt)))

lemma tiny_card (A : Finset Pt) : (tiny A).card ≤ A.card + 1 :=
  (card_insert_le _ _).trans (Nat.add_le_add_right card_image_le _)

lemma tiny_of_all_eq (hs : S ⊆ A) (h : ∀ a ∈ S, ∀ b ∈ S, a = b) : S ∈ tiny A := by
  rcases S.eq_empty_or_nonempty with e | ⟨a,ha⟩
  · exact mem_insert.mpr (.inl e)
  refine mem_insert.mpr (.inr (mem_image.mpr ⟨a,hs ha,?_⟩))
  ext b
  rw [mem_singleton]
  exact ⟨fun e => e.symm ▸ ha, fun hb => h _ hb _ ha⟩

lemma tiny_of_no_pair (hg : Regular A) (hs : S ⊆ A)
    (h : ∀ a ∈ S, ∀ b ∈ S, x a < x b → False) : S ∈ tiny A := by
  refine tiny_of_all_eq hs fun a ha b hb => ?_
  exact hg.inj (hs ha) (hs hb) (le_antisymm
    (le_of_not_gt (h _ hb _ ha)) (le_of_not_gt (h _ ha _ hb)))

lemma cap_left (h : Separated A B M) (hA : Regular A)
    (hS : Chain true S) (hb : (S ∩ B).Nonempty) : S ∩ A ∈ tiny A := by
  obtain ⟨c,hc⟩ := hb
  obtain ⟨hcs,hcb⟩ := mem_inter.mp hc
  refine tiny_of_no_pair hA inter_subset_right fun a ha b hb' hab => ?_
  obtain ⟨has,haa⟩ := mem_inter.mp ha
  obtain ⟨hbs,hba⟩ := mem_inter.mp hb'
  have h1 := hS a has b hbs c hcs hab (h.first _ hba _ hcb)
  have h2 := (h.low _ haa _ hba).trans (h.cross _ hba _ hcb)
  simp only [time, ite_true, neg_lt_neg_iff] at h1
  exact lt_asymm h1 h2

lemma cup_right (h : Separated A B M) (hB : Regular B)
    (hS : Chain false S) (ha : (S ∩ A).Nonempty) : S ∩ B ∈ tiny B := by
  obtain ⟨a,ha⟩ := ha
  obtain ⟨has,haa⟩ := mem_inter.mp ha
  refine tiny_of_no_pair hB inter_subset_right fun b hb c hc hbc => ?_
  obtain ⟨hbs,hbb⟩ := mem_inter.mp hb
  obtain ⟨hcs,hcb⟩ := mem_inter.mp hc
  have h1 := hS a has b hbs c hcs (h.first _ haa _ hbb) hbc
  have h2 := (h.high _ hbb _ hcb).trans (h.cross _ haa _ hbb)
  exact lt_asymm h1 h2

lemma inter_chains (h : Chain cap S) (hn : (S ∩ A).Nonempty) :
    S ∩ A ∈ chains cap A :=
  mem_filter.mpr ⟨mem_powerset.mpr inter_subset_right, hn, h.mono inter_subset_left⟩

lemma union_inter (h : S ⊆ A ∪ B) : S ∩ A ∪ S ∩ B = S := by
  ext a
  simp only [mem_union,mem_inter]
  exact ⟨fun e => e.elim And.left And.left, fun ha => (mem_union.mp (h ha)).imp
    (And.intro ha) (And.intro ha)⟩

lemma cap_count (h : Separated A B M) (hA : Regular A) :
    (chains true (A ∪ B)).card ≤
      (chains true A).card + (A.card + 1) * (chains true B).card := by
  let Z := ((tiny A) ×ˢ chains true B).image (fun p => p.1 ∪ p.2)
  have sub : chains true (A ∪ B) ⊆ chains true A ∪ Z := by
    intro S hS
    obtain ⟨hs,hne,hc⟩ := mem_filter.mp hS
    have e := union_inter (mem_powerset.mp hs)
    rcases (S ∩ B).eq_empty_or_nonempty with h0|hp
    · rw [h0,union_empty] at e
      exact mem_union.mpr (.inl (e ▸ inter_chains hc (show (S ∩ A).Nonempty by rwa [e])))
    · exact mem_union.mpr (.inr (mem_image.mpr
        ⟨(S ∩ A,S ∩ B), mem_product.mpr ⟨cap_left h hA hc hp,inter_chains hc hp⟩,e⟩))
  refine (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
  apply card_image_le.trans
  rw [card_product]
  exact Nat.mul_le_mul_right _ (tiny_card _)

lemma cup_count (h : Separated A B M) (hB : Regular B) :
    (chains false (A ∪ B)).card ≤
      (chains false A).card * (B.card + 1) + (chains false B).card := by
  let Z := ((chains false A) ×ˢ tiny B).image (fun p => p.1 ∪ p.2)
  have sub : chains false (A ∪ B) ⊆ Z ∪ chains false B := by
    intro S hS
    obtain ⟨hs,hne,hc⟩ := mem_filter.mp hS
    have e := union_inter (mem_powerset.mp hs)
    rcases (S ∩ A).eq_empty_or_nonempty with h0|hp
    · rw [h0,empty_union] at e
      exact mem_union.mpr (.inr (e ▸ inter_chains hc (show (S ∩ B).Nonempty by rwa [e])))
    · exact mem_union.mpr (.inl (mem_image.mpr
        ⟨(S ∩ A,S ∩ B), mem_product.mpr ⟨inter_chains hc hp,cup_right h hB hc hp⟩,e⟩))
  refine (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_right ?_ _))
  apply card_image_le.trans
  rw [card_product]
  exact Nat.mul_le_mul_left _ (tiny_card _)

theorem doubling (n : ℕ) : g (2*n) ≤ (n+2)^2*g n := by
  obtain ⟨A,hA,hG,hc⟩ := g_witness n
  obtain ⟨u,v,M,h⟩ := separated_copy A
  have hb : (A.image (shift u v)).card = n :=
    (card_image_of_injective A (shift_inj u v)).trans hA
  have ht : (A ∪ A.image (shift u v)).card = 2*n := by
    rw [card_union_of_disjoint h.disjoint,hA,hb,two_mul]
  have le1 := cap_count h hG
  rw [hA] at le1
  have le2 := cup_count h (regular_shift hG u v)
  rw [hb] at le2
  refine (g_le ht (h.regular hG (regular_shift hG u v))).trans ?_
  rw [←hc, prodCount, prodCount]
  have hi1 := le1.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_left (n+1) (shift_back u v true A)) _)
  have hi2 := le2.trans (Nat.add_le_add_left (shift_back u v false A) _)
  apply (Nat.mul_le_mul hi1 hi2).trans
  exact le_of_eq (by ring)

end Doubling
end Erdos838
