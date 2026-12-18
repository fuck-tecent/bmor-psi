import Mathlib

/-!
Charge each target in order of increasing powers of two. Giving a fixed fraction
of the residual charge to each successive arrival makes the expected score
independent of how much the density exceeds the prime-counting lower bound.
The disjointness of the sets of earlier arrivals yields concentration of the
score simultaneously for all choices of the container.
-/

noncomputable section
namespace LA
open Finset
open scoped Classical

abbrev Bag := Finset ℕ

def H (M : ℕ) : ℕ := 2^M
def N (M : ℕ) := 4*H M
def G (M : ℕ) := range (H M)
def n (M x : ℕ) := N M/2+2*x+1
def R (M : ℕ) := (G M).filter fun x => N M < (n M x).minFac^4
def D (M : ℕ) := (range M).image (fun i => 2^i : ℕ → ℕ)
def T (M : ℕ) (B : Bag) := (B.biUnion fun x => (D M).image (fun d => x+d)) ∩ G M
def density (M : ℕ) := ((R M).card:ℝ)/H M
def good (M : ℕ) (b : ℝ) := (G M).powerset.filter fun Z => ∀ W ∈ (G M).powerset,
  3*W.card ≤ H M → ((Z.filter fun x => T M {x} ⊆ W).card:ℝ) ≤ b*Z.card

theorem hpos (M : ℕ) : 0 < H M := by unfold H; positivity
theorem hreal (M : ℕ) : 0 < (H M:ℝ) := by exact_mod_cast hpos M
@[simp] theorem cardG (M : ℕ) : (G M).card = H M := card_range _
theorem density_le (M : ℕ) : density M ≤ 1 := by
  apply (div_le_one (hreal M)).mpr
  exact_mod_cast (card_le_card (show R M ⊆ G M from filter_subset _ _)).trans (cardG M).le

def mass (U : Bag) (p : ℝ) (Y : Bag) := p^Y.card * (1-p)^(U.card-Y.card)
def avg (U C : Bag) (p : ℝ) (f : Bag → ℝ) :=
  ∑ Y ∈ U.powerset, mass U p Y * (if C ⊆ Y then f Y else 0)
def val (A : Bag) (a : ℝ) (Y : Bag) := (1-a)^(Y ∩ A).card

/-- Rivals for a given target with strictly earlier powers of two. -/
def rivals (M x i : ℕ) : Bag := (G M).filter fun v => ∃ j < i, v+2^j=x+2^i

def I (M : ℕ) := range (M-10)
def q (M : ℕ) : ℝ := 5 / (2*(M:ℝ))
def score (M : ℕ) (p : ℝ) (x : ℕ) (Y : Bag) :=
  ∑ i ∈ I M, q M * val (rivals M x i) (q M/p) Y
def center (M x : ℕ) := ∑ i ∈ I M, q M * (1 - q M)^(rivals M x i).card

end LA
end

noncomputable section
namespace LA
open Finset
open scoped Classical
variable {U C A B : Bag} {a p : ℝ} {f g : Bag → ℝ}

theorem mass_nonneg (hp : 0 ≤ p) (hp' : p ≤ 1) (U Y : Bag) : 0 ≤ mass U p Y := by
  unfold mass
  exact mul_nonneg (pow_nonneg hp _) (pow_nonneg (by linarith) _)

theorem avg_mono (hp : 0 ≤ p) (hp' : p ≤ 1)
    (h : ∀ Y ⊆ U, f Y ≤ g Y) : avg U C p f ≤ avg U C p g := by
  apply sum_le_sum
  intro Y hy
  apply mul_le_mul_of_nonneg_left _ (mass_nonneg hp hp' _ _)
  split
  · exact h _ (mem_powerset.mp hy)
  · exact le_rfl

theorem avg_sum {α : Type} (U C : Bag) (p : ℝ) (s : Finset α) (F : α → Bag → ℝ) :
    avg U C p (fun Y => ∑ i ∈ s, F i Y) = ∑ i ∈ s, avg U C p (F i) := by
  unfold avg
  rw [sum_comm (s := s)]
  refine sum_congr rfl fun Y _ => ?_
  by_cases hc : C ⊆ Y <;> simp [hc, mul_sum]

theorem avg_sub (U C : Bag) (p : ℝ) (f g : Bag → ℝ) :
    avg U C p (fun Y => f Y - g Y) = avg U C p f - avg U C p g := by
  unfold avg
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro Y _
  by_cases hc : C ⊆ Y <;> simp [hc, mul_sub]

theorem avg_add (U C : Bag) (p : ℝ) (f g : Bag → ℝ) :
    avg U C p (fun Y => f Y + g Y) = avg U C p f + avg U C p g := by
  unfold avg
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro Y _
  by_cases hc : C ⊆ Y <;> simp [hc, mul_add]

theorem avg_mul (U C : Bag) (p b : ℝ) (f : Bag → ℝ) :
    avg U C p (fun Y => b * f Y) = b * avg U C p f := by
  unfold avg
  rw [mul_sum]
  apply sum_congr rfl
  intro Y _
  by_cases hc : C ⊆ Y <;> simp [hc, mul_left_comm]

private theorem factor (Y A : Bag) (z : ℝ) :
    (∏ x ∈ Y, if x ∈ A then z else 1) = z^(Y ∩ A).card := by
  rw [← prod_filter, filter_mem_eq_inter, prod_const]

/-- Generating polynomial of a Bernoulli sample with required coordinates. -/
theorem avg_val (hc : C ⊆ U) (ha : A ⊆ U) (hd : Disjoint C A) (p a : ℝ) :
    avg U C p (val A a) = p^C.card * (1-p*a)^A.card := by
  let r := fun x => p * (if x ∈ A then 1-a else 1)
  let s := fun x => if x ∈ C then 0 else 1-p
  have whole : (∏ x ∈ U, (r x + s x)) = p^C.card * (1-p*a)^A.card := by
    have id (x : ℕ) :
        r x + s x = (if x ∈ C then p else 1) * (if x ∈ A then 1-p*a else 1) := by
      by_cases h : x ∈ C
      · simp [r, s, h, disjoint_left.mp hd h]
      · by_cases h' : x ∈ A <;> simp [r, s, h, h']; ring
    simp_rw [id]
    rw [prod_mul_distrib, factor, factor, inter_eq_right.mpr hc, inter_eq_right.mpr ha]
  rw [← whole, prod_add]
  apply sum_congr rfl
  intro Y hy
  have hy' := mem_powerset.mp hy
  by_cases h : C ⊆ Y
  · have hs : (∏ x ∈ U \ Y, s x) = (1-p)^(U.card-Y.card) := by
      rw [← card_sdiff_of_subset hy', ← prod_const]
      apply prod_congr rfl
      intro x hx
      have hxc : x ∉ C := fun hh => (mem_sdiff.mp hx).2 (h hh)
      simp [s, hxc]
    simp only [hs, h, ↓reduceIte]
    simp only [r, prod_mul_distrib, prod_const, factor, val, mass]
    ring
  · obtain ⟨x,hx,hxy⟩ := not_subset.mp h
    have hs : (∏ i ∈ U \ Y, s i) = 0 :=
      prod_eq_zero (mem_sdiff.mpr ⟨hc hx,hxy⟩) (by simp [s, hx])
    simp [h, hs]

theorem avg_const (hc : C ⊆ U) (p b : ℝ) :
    avg U C p (fun _ => b) = b * p^C.card := by
  have h := avg_mul U C p b (val ∅ 0)
  rw [avg_val hc (empty_subset _) (by simp)] at h
  simpa [val] using h

theorem mass_one (U : Bag) (p : ℝ) : (∑ Y ∈ U.powerset, mass U p Y) = 1 := by
  simpa [avg] using avg_const (empty_subset U) p 1

theorem val_union (hd : Disjoint A B) (a : ℝ) (Y : Bag) :
    val A a Y * val B a Y = val (A ∪ B) a Y := by
  unfold val
  rw [inter_union_distrib_left, card_union_of_disjoint
    (hd.mono (inter_subset_right) (inter_subset_right)), pow_add]

end LA
end

noncomputable section
namespace LA
open Finset
open scoped Classical
variable {U C A B : Bag} {a p : ℝ}

private theorem decor (hc : C ⊆ U) (ha : A ⊆ U) (hb : B ⊆ U)
    (hca : Disjoint C A) (hcb : Disjoint C B) (hd : Disjoint A B) (p a b : ℝ) :
    avg U C p (fun Y =>
      (b * val A a Y - b * (1-p*a)^A.card) * (b * val B a Y - b * (1-p*a)^B.card)) = 0 := by
  have hcu : Disjoint C (A ∪ B) := disjoint_union_right.mpr ⟨hca,hcb⟩
  have he (Y : Bag) :
      (b * val A a Y - b * (1-p*a)^A.card) * (b * val B a Y - b * (1-p*a)^B.card) =
      (b^2 * val (A ∪ B) a Y - (b^2 * (1-p*a)^B.card) * val A a Y) -
      ((b^2 * (1-p*a)^A.card) * val B a Y - b^2 * (1-p*a)^A.card * (1-p*a)^B.card) := by
    rw [← val_union hd]
    ring
  simp_rw [he]
  rw [avg_sub, avg_sub, avg_sub, avg_mul, avg_mul, avg_mul, avg_val hc (union_subset ha hb) hcu,
    avg_val hc ha hca, avg_val hc hb hcb, avg_const hc, card_union_of_disjoint hd, pow_add]
  ring

private theorem diag (hc : C ⊆ U) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (b : ℝ) (A : Bag) :
    avg U C p (fun Y =>
      (b * val A a Y - b * (1-p*a)^A.card) * (b * val A a Y - b * (1-p*a)^A.card)) ≤
        b^2 * p^C.card := by
  rw [← avg_const hc]
  apply avg_mono hp hp'
  intro Y _
  have hpa : 0 ≤ p*a := by positivity
  have hpa' : p*a ≤ 1 := (mul_le_of_le_one_left ha hp').trans ha'
  have hv : 0 ≤ val A a Y := pow_nonneg (sub_nonneg.mpr ha') _
  have hv' : val A a Y ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have hu : 0 ≤ (1-p*a)^A.card := pow_nonneg (by linarith) _
  have hu' : (1-p*a)^A.card ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  rw [← mul_sub, ← sq, mul_pow]
  have h₁ : 0 ≤ 1 - (val A a Y - (1-p*a)^A.card) := by linarith
  have h₂ : 0 ≤ 1 + (val A a Y - (1-p*a)^A.card) := by linarith
  apply mul_le_of_le_one_right (sq_nonneg b)
  linarith only [mul_nonneg h₁ h₂]

/-- Second moment bound for a family of disjoint rival sets. -/
theorem variance (hc : C ⊆ U) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (b : ℝ) (J : Bag) (F : ℕ → Bag)
    (hs : ∀ i ∈ J, F i ⊆ U) (ho : ∀ i ∈ J, Disjoint C (F i))
    (hd : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (F i) (F j)) :
    avg U C p (fun Y =>
      ((∑ i ∈ J, b * val (F i) a Y) - ∑ i ∈ J, b * (1-p*a)^(F i).card)^2) ≤
      J.card * (b^2 * p^C.card) := by
  let f (i : ℕ) (Y : Bag) := b * val (F i) a Y - b * (1-p*a)^(F i).card
  have he (Y : Bag) :
      ((∑ i ∈ J, b * val (F i) a Y) - ∑ i ∈ J, b * (1-p*a)^(F i).card)^2 =
        ∑ i ∈ J, ∑ j ∈ J, f i Y * f j Y := by
    rw [← sum_sub_distrib, sq, sum_mul_sum]
  simp_rw [he]
  rw [avg_sum]
  have heq : (J.card:ℝ) * (b^2 * p^C.card) = ∑ _ ∈ J, b^2 * p^C.card := by simp
  rw [heq]
  refine sum_le_sum fun i hi => ?_
  rw [avg_sum, sum_eq_single_of_mem i hi]
  · exact diag hc hp hp' ha ha' b (F i)
  · intro j hj hji
    exact decor hc (hs i hi) (hs j hj) (ho i hi) (ho j hj) (hd i hi j hj hji.symm) p a b

theorem size_variance (hp : 0 ≤ p) (hp' : p ≤ 1) (U : Bag) :
    avg U ∅ p (fun Y => ((Y.card:ℝ) - p*U.card)^2) ≤ U.card := by
  have h := variance (empty_subset U) hp hp' (a := 1) (by simp) le_rfl 1 U
    (fun i => {i}) (by simp) (by simp) (by intro i hi j hj hne; simp [hne])
  refine le_trans (avg_mono hp hp' ?_) (h.trans (by simp))
  intro Y hy
  have he : (∑ i ∈ U, (1:ℝ) * val {i} 1 Y) = ((U \ Y).card:ℝ) := by
    have hsd : U \ Y = U.filter (fun i => i ∉ Y) := by ext i; simp
    rw [hsd, natCast_card_filter]
    refine sum_congr rfl fun i hi => ?_
    by_cases hiy : i ∈ Y
    · simp [val, hiy]
    · have h' : Y ∩ {i} = ∅ := by
        ext j
        by_cases hij : j = i <;> simp [hij, hiy]
      simp [val, h', hiy]
  rw [he, card_sdiff_of_subset hy, Nat.cast_sub (card_le_card hy)]
  simp only [one_mul, card_singleton, pow_one, sum_const, nsmul_eq_mul]
  apply le_of_eq
  ring

end LA
end

noncomputable section
namespace LA
open Finset
open scoped Classical
variable {M x y i j : ℕ} {Z W : Bag}

theorem rivals_card (M x i : ℕ) : (rivals M x i).card ≤ i := by
  have hs : rivals M x i ⊆ (range i).image (fun j => x + 2^i - 2^j) := by
    intro v hv
    obtain ⟨_,j,hj,he⟩ := mem_filter.mp hv
    exact mem_image.mpr ⟨j,mem_range.mpr hj,by omega⟩
  exact (card_le_card hs).trans (card_image_le.trans (card_range _).le)

theorem ranks_disjoint (M x i : ℕ) : x ∉ rivals M x i := by
  intro hx
  obtain ⟨_,j,hj,he⟩ := mem_filter.mp hx
  exact (pow_right_strictMono₀ (by decide : 1 < (2:ℕ)) hj).ne (Nat.add_left_cancel he)

private theorem sep (M x : ℕ) (hij : i < j) : Disjoint (rivals M x i) (rivals M x j) := by
  apply disjoint_left.mpr
  intro v hv hw
  obtain ⟨_,a,_,ha⟩ := mem_filter.mp hv
  obtain ⟨_,b,hb,he⟩ := mem_filter.mp hw
  have h₁ := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show i+1 ≤ j from hij)
  have h₂ := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show b+1 ≤ j from hb)
  rw [pow_succ] at h₁ h₂
  have h₃ : 0 < (2:ℕ)^a := by positivity
  omega

theorem rivals_disjoint (M x : ℕ) (hij : i ≠ j) :
    Disjoint (rivals M x i) (rivals M x j) :=
  (lt_or_gt_of_ne hij).elim (sep M x) (fun h => (sep M x h).symm)

def rank (M : ℕ) (Z : Bag) (x i : ℕ) := (Z ∩ rivals M x i).card
def slot (M : ℕ) (Z : Bag) (e : ℕ × ℕ) := (e.1 + 2^e.2, rank M Z e.1 e.2)

/-- A later arrival at the same target sees every earlier rival and the earlier arrival. -/
theorem rank_lt (hx : x ∈ Z) (hz : Z ⊆ G M) (he : x + 2^i = y + 2^j) (hij : i < j) :
    rank M Z x i < rank M Z y j := by
  unfold rank
  apply card_lt_card
  constructor
  · intro z hs
    obtain ⟨hz',ht⟩ := mem_inter.mp hs
    obtain ⟨hg,a,ha,h⟩ := mem_filter.mp ht
    exact mem_inter.mpr ⟨hz',mem_filter.mpr ⟨hg,a,ha.trans hij,h.trans he⟩⟩
  · intro h
    have hx' : x ∈ Z ∩ rivals M y j :=
      mem_inter.mpr ⟨hx, mem_filter.mpr ⟨hz hx,i,hij,he⟩⟩
    exact ranks_disjoint M x i (mem_inter.mp (h hx')).2

theorem slot_inj (hz : Z ⊆ G M) (S : Bag) (hs : S ⊆ Z) :
    Set.InjOn (slot M Z) (↑(S ×ˢ I M) : Set (ℕ × ℕ)) := by
  rintro ⟨x,i⟩ hx ⟨y,j⟩ hy h
  have hx' : x ∈ Z := hs (mem_product.mp hx).1
  have hy' : y ∈ Z := hs (mem_product.mp hy).1
  obtain ⟨he,hr⟩ : x + 2^i = y + 2^j ∧ rank M Z x i = rank M Z y j :=
    Prod.mk.inj h
  rcases lt_trichotomy i j with hlt | heq | hgt
  · exact ((rank_lt hx' hz he hlt).ne hr).elim
  · subst j
    rw [Nat.add_right_cancel he]
  · exact ((rank_lt hy' hz he.symm hgt).ne hr.symm).elim

/-- Include the short interval beyond the non-wrapping endpoint in the budget. -/
def padded (M : ℕ) (W : Bag) := W ∪ Ico (H M) (H M + 2^(M-10))

theorem padded_card (hM : 10 ≤ M) (hw : 3*W.card ≤ H M) :
    ((padded M W).card:ℝ) ≤ (67/200) * H M := by
  have hh : H M = 2^(M-10)*1024 := by
    rw [show 1024 = (2:ℕ)^10 by decide, ← pow_add, Nat.sub_add_cancel hM]
    rfl
  have hs := card_union_le W (Ico (H M) (H M + 2^(M-10)))
  rw [Nat.card_Ico] at hs
  have h : 200 * (padded M W).card ≤ 67 * H M := by unfold padded; omega
  have h' : 200 * ((padded M W).card:ℝ) ≤ 67 * (H M:ℝ) := by exact_mod_cast h
  linarith

theorem slot_mem (hz : Z ⊆ G M)
    {S : Bag} (hs : S ⊆ Z) (hw : ∀ x ∈ S, T M {x} ⊆ W)
    {e : ℕ × ℕ} (he : e ∈ S ×ˢ I M) :
    slot M Z e ∈ padded M W ×ˢ range M := by
  rcases e with ⟨x,i⟩
  obtain ⟨hx,hi⟩ := mem_product.mp he
  have hi' : i < M-10 := mem_range.mp hi
  apply mem_product.mpr
  constructor
  · change x + 2^i ∈ W ∪ Ico (H M) (H M + 2^(M-10))
    by_cases he' : x + 2^i < H M
    · refine mem_union_left _ (hw x hx (mem_inter.mpr ⟨?_,mem_range.mpr he'⟩))
      have hd : 2^i ∈ D M := mem_image.mpr ⟨i, mem_range.mpr (by omega), rfl⟩
      exact mem_biUnion.mpr ⟨x,mem_singleton_self _,mem_image.mpr ⟨_,hd,rfl⟩⟩
    · have hg : x < H M := mem_range.mp (hz (hs hx))
      have hp := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hi'.le
      exact mem_union_right _ (mem_Ico.mpr ⟨by omega,by omega⟩)
  · have h : rank M Z x i ≤ i := (card_le_card inter_subset_right).trans (rivals_card _ _ _)
    exact mem_range.mpr (show rank M Z x i < M by omega)

end LA
end

noncomputable section
namespace LA
open Finset
open scoped Classical

theorem qpos {M : ℕ} (h : 200 ≤ M) : 0 < q M := by
  have : 0 < M := by omega
  unfold q
  positivity

theorem unit_geom (z : ℝ) (m : ℕ) :
    (∑ i ∈ range m, z * (1-z)^i) = 1 - (1-z)^m := by
  rw [← mul_sum]
  linarith only [mul_geom_sum (1-z) m]

private theorem geom_bound (z p : ℝ) (hp : 0 < p) (hz : z ≤ p) (m : ℕ) :
    (∑ i ∈ range m, z * (1-z/p)^i) ≤ p := by
  have h : (∑ i ∈ range m, z * (1-z/p)^i) =
      p * ∑ i ∈ range m, z/p * (1-z/p)^i := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    rw [← mul_assoc, mul_div_cancel₀ _ hp.ne']
  rw [h, unit_geom]
  apply mul_le_of_le_one_right hp.le
  exact sub_le_self _ (pow_nonneg (sub_nonneg.mpr ((div_le_one hp).mpr hz)) _)

/-- Each target receives a geometric series of charges. The earlier arrivals have priority. -/
theorem charge {M : ℕ} (hm : 200 ≤ M) {p : ℝ} (hp : q M ≤ p)
    {Y W : Bag} (hy : Y ⊆ G M) (hw : 3*W.card ≤ H M)
    (S : Bag) (hs : S ⊆ Y) (hc : ∀ x ∈ S, T M {x} ⊆ W) :
    (∑ x ∈ S, score M p x Y) ≤ (67/200) * (p * H M) := by
  have hp' := (qpos hm).trans_le hp
  have hnn : 0 ≤ 1-q M/p := sub_nonneg.mpr ((div_le_one hp').mpr hp)
  let c := fun e : ℕ × ℕ => q M * (1-q M/p)^e.2
  let J := S ×ˢ I M
  have hsub : J.image (slot M Y) ⊆ padded M W ×ˢ range M := by
    intro e he
    obtain ⟨f,hf,rfl⟩ := mem_image.mp he
    exact slot_mem hy hs hc hf
  calc
    _ = ∑ e ∈ J.image (slot M Y), c e := by
      rw [sum_image (slot_inj hy S hs), sum_product]
      rfl
    _ ≤ ∑ e ∈ padded M W ×ˢ range M, c e :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ =>
        mul_nonneg (qpos hm).le (pow_nonneg hnn _))
    _ ≤ ∑ _ ∈ padded M W, p := by
      rw [sum_product]
      exact sum_le_sum fun _ _ => geom_bound _ _ hp' hp _
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      linarith only [mul_le_mul_of_nonneg_right (padded_card (by omega) hw) hp'.le]

private theorem exp_big : 10 ≤ Real.exp (47/20) := by
  have h : 1/4 + (Real.log 2 + Real.log 2 + Real.log 2) ≤ 47/20 := by
    linarith only [Real.log_two_lt_d9]
  apply le_trans _ (Real.exp_le_exp.mpr h)
  rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log (by norm_num : (0:ℝ) < 2)]
  linarith only [Real.add_one_le_exp (1/4)]

theorem center_lower {M : ℕ} (hm : 200 ≤ M) (x : ℕ) : 9/10 ≤ center M x := by
  have hm' : (200:ℝ) ≤ M := by exact_mod_cast hm
  have hM : (0:ℝ) < M := by linarith
  have hq := qpos hm
  have hq' : q M ≤ 1 := by
    unfold q
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hstep : 47/20 ≤ (M-10:ℕ) * q M := by
    rw [Nat.cast_sub (by omega : 10 ≤ M), Nat.cast_ofNat, q, ← mul_div_assoc,
      le_div_iff₀ (by positivity)]
    linarith
  have hpow : (1-q M)^(M-10) ≤ 1/10 := by
    calc
      _ ≤ Real.exp (-q M) ^ (M-10) :=
        pow_le_pow_left₀ (by linarith) (by linarith only [Real.add_one_le_exp (-q M)]) _
      _ = (Real.exp ((M-10:ℕ) * q M))⁻¹ := by
        rw [← Real.exp_nat_mul, mul_neg, Real.exp_neg]
      _ ≤ _ := by
        rw [← one_div]
        exact one_div_le_one_div_of_le (by norm_num) (exp_big.trans (Real.exp_le_exp.mpr hstep))
  refine le_trans (b := ∑ i ∈ I M, q M * (1-q M)^i) ?_ ?_
  · rw [I, unit_geom]
    linarith
  · apply sum_le_sum
    exact fun i _ => mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by linarith) (by linarith) (rivals_card M x i)) hq.le

end LA
end

noncomputable section
namespace LA
open Finset
open scoped Classical

def loss (M : ℕ) (p : ℝ) (Y : Bag) :=
  (∑ x ∈ Y, (score M p x Y - center M x)^2) +
    (1/(p*H M))*((Y.card:ℝ)-p*H M)^2

theorem loss_nonneg (M : ℕ) {p : ℝ} (hp : 0 < p) (Y : Bag) : 0 ≤ loss M p Y := by
  unfold loss
  positivity

private theorem marked (U : Bag) (p : ℝ) (f : ℕ → Bag → ℝ) :
    avg U ∅ p (fun Y => ∑ x ∈ Y, f x Y) = ∑ x ∈ U, avg U {x} p (f x) := by
  unfold avg
  rw [sum_comm (s := U)]
  apply sum_congr rfl
  intro Y hy
  have hu : U.filter (fun x => x ∈ Y) = Y := by
    rw [filter_mem_eq_inter, inter_eq_right.mpr (mem_powerset.mp hy)]
  simp only [empty_subset, ↓reduceIte, singleton_subset_iff, ← mul_sum, ← sum_filter, hu]

private theorem hlarge {M : ℕ} (hm : 200 ≤ M) : (M:ℝ)^3 ≤ H M := by
  suffices hh : M^3 ≤ H M by exact_mod_cast hh
  induction M, hm using Nat.le_induction with
  | base => norm_num [H]
  | succ m hm ih =>
    unfold H at ih ⊢
    rw [pow_succ]
    have h₂ : 0 ≤ ((m:ℤ)-200)*(m:ℤ) := by
      exact mul_nonneg (by omega) (by omega)
    have h₃ : 0 ≤ ((m:ℤ)-200)*(m:ℤ)*m := mul_nonneg h₂ (by omega)
    have he : ((m:ℤ)+1)^3 ≤ m^3*2 := by linarith
    exact le_trans (by exact_mod_cast he) (Nat.mul_le_mul_right _ ih)

variable {M : ℕ} {p : ℝ}

theorem score_var (hm : 200 ≤ M) (hl : q M ≤ p) (hp : p ≤ 1) {x : ℕ} (hx : x ∈ G M) :
    avg (G M) {x} p (fun Y => (score M p x Y - center M x)^2) ≤ 7*p/M := by
  have hq := qpos hm
  have hp' := hq.trans_le hl
  have hM : (0:ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have h := variance (singleton_subset_iff.mpr hx) hp'.le hp
    (div_nonneg hq.le hp'.le) ((div_le_one hp').mpr hl) (q M) (I M) (rivals M x)
    (fun _ _ => filter_subset _ _)
    (fun i _ => disjoint_singleton_left.mpr (ranks_disjoint M x i))
    (fun _ _ _ _ hij => rivals_disjoint M x hij)
  rw [mul_div_cancel₀ _ hp'.ne', card_singleton, pow_one] at h
  apply h.trans
  have hle : ((I M).card:ℝ) ≤ M := by
    rw [I,card_range]
    exact_mod_cast Nat.sub_le M 10
  apply le_trans (mul_le_mul_of_nonneg_right hle (by positivity))
  unfold q
  field_simp
  linarith

private theorem card_adjust (hm : 200 ≤ M) (hl : q M ≤ p) :
    1/(p*H M)*H M ≤ p*H M/M := by
  have hp := (qpos hm).trans_le hl
  have hH := hreal M
  have hM : (0:ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hpM : 1 ≤ p * (M:ℝ) := by
    rw [q,div_le_iff₀ (by positivity)] at hl
    linarith
  have he : (M:ℝ) ≤ p^2 * H M := by
    calc
      _ ≤ (p * M)^2 * (M:ℝ) :=
        le_mul_of_one_le_left hM.le (one_le_pow₀ hpM)
      _ = p^2 * (M:ℝ)^3 := by ring
      _ ≤ p^2 * H M := mul_le_mul_of_nonneg_left (hlarge hm) (sq_nonneg p)
  field_simp
  exact he

theorem loss_avg (hm : 200 ≤ M) (hl : q M ≤ p) (hp : p ≤ 1) :
    avg (G M) ∅ p (loss M p) ≤ 8 * (p * H M) / M := by
  have hp' := (qpos hm).trans_le hl
  have hu := size_variance hp'.le hp (G M)
  rw [cardG] at hu
  unfold loss
  rw [avg_add, marked, avg_mul]
  have hsum := sum_le_sum (s := G M) (fun _ hx => score_var hm hl hp hx)
  rw [sum_const,nsmul_eq_mul,cardG] at hsum
  have hc := (mul_le_mul_of_nonneg_left hu (by positivity : (0:ℝ) ≤ 1/(p*H M))).trans
    (card_adjust hm hl)
  exact (add_le_add hsum hc).trans (by apply le_of_eq; ring)

end LA
end

noncomputable section
namespace LA
open Finset
open scoped Classical

variable {M : ℕ} {p b : ℝ} {Y : Bag}

private theorem card_loss (A u : ℝ) (hA : 0 < A) :
    99/100*A ≤ u + 100*(1/A*(u-A)^2) := by
  field_simp
  linarith only [sq_nonneg (u-A+A/200), sq_nonneg A]

/-- One loss bound handles all containers, including those selected after observing the set. -/
theorem good_of_loss (hm : 200 ≤ M) (hl : q M ≤ p) (hb : 39/100 ≤ b)
    (hy : Y ⊆ G M) (he : 100000 * loss M p Y ≤ p * H M) :
    Y ∈ good M b := by
  have hp := (qpos hm).trans_le hl
  have hH := hreal M
  have hA : 0 < p * H M := by positivity
  refine mem_filter.mpr ⟨mem_powerset.mpr hy, ?_⟩
  intro W _ hw
  let S := Y.filter fun x => T M {x} ⊆ W
  have hs : S ⊆ Y := filter_subset _ _
  have hc := charge hm hl hy hw S hs (fun _ h => (mem_filter.mp h).2)
  let E := fun x => (score M p x Y - center M x)^2
  have hlower : (89/100:ℝ) * S.card ≤
      (∑ x ∈ S, score M p x Y) + 100 * (∑ x ∈ S, E x) := by
    rw [mul_sum, ← sum_add_distrib, mul_comm, ← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro x _
    unfold E
    linarith only [center_lower hm x, sq_nonneg (score M p x Y - center M x + 1/200)]
  have e₁ : (∑ x ∈ S, E x) ≤ loss M p Y := by
    unfold loss
    exact le_add_of_le_of_nonneg (sum_le_sum_of_subset_of_nonneg hs
      (fun _ _ _ => sq_nonneg _)) (by positivity)
  have e₂ : 1/(p*H M)*((Y.card:ℝ)-p*H M)^2 ≤ loss M p Y :=
    le_add_of_nonneg_left (sum_nonneg (fun _ _ => sq_nonneg _))
  have e₃ := card_loss _ (Y.card:ℝ) hA
  change (S.card:ℝ) ≤ b*Y.card
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg _))
  linarith only [hc,hlower,e₁,e₂,e₃,he,hA]

theorem markov (hm : 200 ≤ M) (hl : q M ≤ p) (hp : p ≤ 1)
    (hb : 39/100 ≤ b) {ε : ℝ} (he : 800000 < ε * M) :
    1 - ε < ∑ Y ∈ good M b, p^Y.card*(1-p)^(H M-Y.card) := by
  have hp' := (qpos hm).trans_le hl
  have hm' : (0:ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hH := hreal M
  have hA : 0 < p * H M := by positivity
  let c := 100000 / (p * H M)
  have hc : 0 < c := by unfold c; positivity
  have hsmall : c * avg (G M) ∅ p (loss M p) < ε := by
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (loss_avg hm hl hp) hc.le)
    unfold c
    field_simp
    linarith
  let B := fun Y : Bag => if Y ∈ good M b then (1:ℝ) else 0
  calc
    _ < avg (G M) ∅ p (fun Y => 1 - c * loss M p Y) := by
      rw [avg_sub, avg_const (empty_subset _), avg_mul,card_empty,pow_zero,mul_one]
      linarith
    _ ≤ avg (G M) ∅ p B := by
      apply avg_mono hp'.le hp
      intro Y hy
      unfold B
      split
      · exact sub_le_self _ (mul_nonneg hc.le (loss_nonneg _ hp' _))
      · rename_i hbad
        have h := lt_of_not_ge (mt (good_of_loss hm hl hb hy) hbad)
        apply sub_nonpos.mpr
        unfold c
        rw [div_mul_eq_mul_div, le_div_iff₀ hA, one_mul]
        exact h.le
    _ = _ := by
      have hsub : good M b ⊆ (G M).powerset := filter_subset _ _
      have eq : (G M).powerset.filter (fun Y => Y ∈ good M b) = good M b := by
        rw [filter_mem_eq_inter,inter_eq_right.mpr hsub]
      simp only [avg, B, empty_subset, ↓reduceIte, mul_ite, mul_zero, mul_one,
        ← sum_filter, eq, mass, cardG]

end LA
end

noncomputable section
namespace LA
open Filter Finset Topology
open scoped Classical

/-- The ordinary primes alone furnish sufficient sampling density. -/
private theorem prime_subset (M : ℕ) :
    Nat.primesLE (4*H M) \ Nat.primesLE (2*H M) ⊆ (R M).image (n M) := by
  intro r hr
  rw [Finset.mem_sdiff,Nat.mem_primesLE,Nat.mem_primesLE] at hr
  obtain ⟨⟨hu,hp⟩,hl⟩ := hr
  have h₀ := hpos M
  have h₁ : 2*H M < r := lt_of_not_ge (fun h => hl ⟨h,hp⟩)
  have h₂ := hp.eq_two_or_odd.resolve_left (by omega)
  let x := r/2 - H M
  have hx : n M x = r := by unfold n x N; omega
  refine mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_range.mpr ?_,?_⟩,hx⟩
  · unfold x
    omega
  · rw [hx, hp.minFac_eq, N]
    have h₃ : 2*r ≤ r^2 := by rw [sq]; exact Nat.mul_le_mul_right r hp.two_le
    have h₄ := Nat.pow_le_pow_right hp.pos (by decide : 2 ≤ 4)
    omega

private theorem prime_count (M : ℕ) :
    Nat.primeCounting (4*H M) ≤ (R M).card + Nat.primeCounting (2*H M) := by
  have h := card_le_card (prime_subset M)
  have h' := card_image_le (s := R M) (f := n M)
  have hc := le_card_sdiff (Nat.primesLE (2*H M)) (Nat.primesLE (4*H M))
  rw [Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting] at hc
  omega

private theorem scaled (a : ℕ) (ha : 0 < a) :
    Tendsto (fun P : ℕ => (Nat.primeCounting (a*P):ℝ)*Real.log P/P) atTop (𝓝 (a:ℝ)) := by
  have hp : (0:ℝ) < a := by exact_mod_cast ha
  have ht : Tendsto (fun P : ℕ => (a:ℝ)*(P:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hp
  have hden : ∀ᶠ t : ℝ in atTop, t/Real.log t ≠ 0 := by
    filter_upwards [eventually_gt_atTop 1] with t h
    exact div_ne_zero (by linarith) (Real.log_pos h).ne'
  have h₀ := ((Asymptotics.isEquivalent_iff_tendsto_one hden).mp
    Nat.isEquivalent_primeCounting).comp ht
  have h₁ : Tendsto (fun P : ℕ => Real.log a/Real.log P) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have h := (h₀.mul_const (a:ℝ)).div (h₁.add (tendsto_const_nhds (x := (1:ℝ)))) (by norm_num)
  rw [one_mul,zero_add,div_one] at h
  refine h.congr' ?_
  filter_upwards [ht.eventually_gt_atTop 1,eventually_gt_atTop 1] with P ht' hP
  have hP' : 1 < (P:ℝ) := by exact_mod_cast hP
  have hq := Real.log_pos hP'
  have hq' := Real.log_pos ht'
  change (Nat.primeCounting ⌊(a:ℝ)*P⌋₊:ℝ) / (a*P/Real.log ((a:ℝ)*P)) * a /
    (Real.log a/Real.log P+1) = _
  rw [div_add_one hq.ne',← Real.log_mul hp.ne' (by positivity), ← Nat.cast_mul,
    Nat.floor_natCast, Nat.cast_mul]
  field_simp

theorem density_lower : ∀ᶠ M : ℕ in atTop, q M ≤ density M := by
  have hh : Tendsto H atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))
  have hk := ((scaled 4 (by decide)).sub (scaled 2 (by decide))).eventually_const_lt
    (show (7:ℝ)/4 < (4:ℕ) - (2:ℕ) by norm_num)
  filter_upwards [hh.eventually hk, eventually_gt_atTop 0] with M he hm
  have hM : 0 < (M:ℝ) := by exact_mod_cast hm
  have hH := hreal M
  have hL : Real.log (H M) = M * Real.log 2 := by
    rw [H, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hcount : (Nat.primeCounting (4*H M):ℝ) ≤
      (R M).card + (Nat.primeCounting (2*H M):ℝ) := by exact_mod_cast prime_count M
  change (7:ℝ)/4 < (Nat.primeCounting (4*H M):ℝ)*Real.log (H M)/(H M) -
      (Nat.primeCounting (2*H M):ℝ)*Real.log (H M)/(H M) at he
  rw [← sub_div, ← sub_mul,lt_div_iff₀ hH] at he
  have hs := mul_le_mul_of_nonneg_right (sub_le_iff_le_add.mpr hcount)
    (Real.log_natCast_nonneg (H M))
  have ht := he.trans_le hs
  rw [hL] at ht
  have hlog : Real.log 2 ≤ 7/10 := by linarith only [Real.log_two_lt_d9]
  have he' := mul_le_mul_of_nonneg_left hlog (show 0 ≤ ((R M).card:ℝ)*M by positivity)
  rw [q, density, div_le_div_iff₀ (by positivity) hH]
  linarith only [ht, he']

end LA
end

noncomputable section
namespace LA
open MeasureTheory

def f : ℕ → ℝ → ℝ := Nat.rec (fun _ : ℝ => (1:ℝ)) (fun _ g u =>
  if u ≤ 2 then 1 else 1 + ∫ t in (1:ℝ)..(u-1), g t/t)
def beta := 1 / f ⌈(4:ℝ)⌉₊ 4

private theorem f_next (j : ℕ) (u : ℝ) : f (j+1) u =
    if u ≤ 2 then 1 else 1 + ∫ t in (1:ℝ)..(u-1), f j t/t := rfl

private theorem f_three {t : ℝ} (ht : t ∈ Set.Icc (1:ℝ) 3) :
    1 ≤ f 3 t ∧ f 3 t ≤ (1+t)/2 := by
  obtain ⟨h₁,h₃⟩ := ht
  rw [show 3 = 2+1 from rfl, f_next]
  split
  · constructor <;> linarith
  · rename_i h
    have hl : 1 ≤ t-1 := by linarith
    have hi : (∫ u in (1:ℝ)..(t-1), f 2 u/u) = ∫ u in (1:ℝ)..(t-1), 1/u := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [Set.uIcc_of_le hl] at hu
      have hu' : u ≤ 2 := by linarith only [hu.2, h₃]
      change f 2 u/u = 1/u
      rw [show 2 = 1+1 from rfl, f_next]
      simp [hu']
    rw [hi, integral_one_div_of_pos (by norm_num) (by linarith), div_one]
    constructor
    · linarith only [Real.log_nonneg hl]
    · linarith only [Real.log_le_sub_one_of_pos (by linarith : 0 < t-1), h₃]

private theorem f_four : 0 < f 4 4 ∧ f 4 4 ≤ 51/20 := by
  have h : (1:ℝ) ≤ 3 := by norm_num
  have hpos : 0 ≤ ∫ t in (1:ℝ)..3, f 3 t/t := by
    apply intervalIntegral.integral_nonneg h
    intro t ht
    exact div_nonneg (by linarith only [(f_three ht).1]) (by linarith only [ht.1])
  have hf : f 4 4 = 1 + ∫ t in (1:ℝ)..3, f 3 t/t := by
    rw [show 4 = 3+1 from rfl, f_next]
    norm_num
  rw [hf]
  refine ⟨by linarith, ?_⟩
  by_cases hu : IntervalIntegrable (fun t => f 3 t/t) volume 1 3
  · have h₁ : IntervalIntegrable (fun _ : ℝ => (1:ℝ)/2) volume 1 3 :=
      intervalIntegrable_const
    have h₂ : IntervalIntegrable (fun t : ℝ => (1:ℝ)/2 * (1/t)) volume 1 3 := by
      apply ContinuousOn.intervalIntegrable_of_Icc h
      exact continuousOn_const.mul (continuousOn_const.div continuousOn_id
        (fun t ht => by change t ≠ 0; linarith only [ht.1]))
    have he := intervalIntegral.integral_mono_on h hu (h₁.add h₂) (by
      intro t ht
      have hp : 0 < t := by linarith only [ht.1]
      change f 3 t / t ≤ 1/2 + 1/2 * (1/t)
      field_simp
      linarith only [(f_three ht).2])
    rw [intervalIntegral.integral_add h₁ h₂, intervalIntegral.integral_const,
      smul_eq_mul, intervalIntegral.integral_const_mul, integral_one_div_of_pos
        (by norm_num) (by norm_num), div_one] at he
    linarith only [he, Real.log_three_lt_d9]
  · rw [intervalIntegral.integral_undef hu]
    norm_num

theorem beta_lower : 39/100 ≤ beta - 1/1000 := by
  rw [beta, show ⌈(4:ℝ)⌉₊ = 4 by norm_num, le_sub_iff_add_le, le_div_iff₀ f_four.1]
  linarith only [f_four.2]

end LA
end

theorem Conjectures.TriangleLogSaving.La2 : (open scoped Classical in
let f : ℕ → ℝ → ℝ := Nat.rec (fun _ : ℝ => (1:ℝ)) (fun _ g u =>
 if u ≤ 2 then 1 else 1 + ∫ t in (1:ℝ)..(u-1), g t/t)
let F := fun u : ℝ => f ⌈u⌉₊ u
let β := 1/F 4
∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ M : ℕ, m₀ ≤ M →
let H : ℕ := 2^M
let N := 4*H
let G := Finset.range H
let n := fun x : ℕ => N/2+2*x+1
let R := G.filter fun x => N < (n x).minFac^4
let D := (Finset.range M).image (fun i => 2^i : ℕ → ℕ)
let T := fun B : Finset ℕ => (B.biUnion fun x => D.image (fun d => x+d)) ∩ G
let p := (R.card:ℝ)/H
let good := G.powerset.filter fun Z => ∀ W ∈ G.powerset, 3*W.card ≤ H →
 ((Z.filter fun x => T {x} ⊆ W).card:ℝ) ≤ (β-c)*Z.card
1-ε < ∑ Z ∈ good, p^Z.card*(1-p)^(H-Z.card)) := by
  refine ⟨1/1000, by norm_num, ?_⟩
  intro ε hε
  obtain ⟨X,hX⟩ := Filter.eventually_atTop.mp LA.density_lower
  obtain ⟨Y,hY⟩ := exists_nat_gt (800000/ε)
  refine ⟨max 200 (max X Y), by omega, ?_⟩
  intro M hM
  have hε' : (800000:ℝ) < ε*M := by
    rw [mul_comm]
    exact (div_lt_iff₀ hε).mp (hY.trans_le (Nat.cast_le.mpr (by omega : Y ≤ M)))
  exact LA.markov (by omega : 200 ≤ M) (hX M (by omega)) (LA.density_le M)
    LA.beta_lower hε'
