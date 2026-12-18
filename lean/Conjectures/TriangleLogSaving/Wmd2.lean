import Mathlib

/-!
## A strict gap beyond the Bernoulli relative entropy

Split the menu according to how many source positions each reply covers.
For small covered sets use a tilted product of weights, with odds ratio
18/11. The comparison with sampling with replacement costs a factor that
can be absorbed in the strict slack of this case.

For large covered sets, a successful reply forces a high second moment
after shifting twice in separate blocks of binary digits. The first step
subtracts one from a power of two to account for the shift by one. Only
a small exceptional set can fail to allow a second step. The same second
moment test works for the entire family of large replies at once.
-/

/-!
The dyadic translation problem with a menu of replies.
-/
noncomputable section
namespace LibraryBound
open Finset
open scoped Classical

def H (M : ℕ) : ℕ := 2 ^ M
def G (M : ℕ) := range (H M)
def D (M : ℕ) := (range M).image (fun i => 2 ^ i : ℕ → ℕ)
def T (M : ℕ) (X : Finset ℕ) :=
  (X.biUnion fun x => (D M).image (fun d => x+d)) ∩ G M
def k (M : ℕ) := H M / M
def U (M : ℕ) := (G M).powersetCard (k M)
def V (M : ℕ) := (G M).powerset.filter fun W => 3*W.card ≤ H M
abbrev win (M : ℕ) (Y W : Finset ℕ) : Prop :=
  9*k M ≤ 20*(Y.filter fun x => T M {x} ⊆ W).card

def E (M : ℕ) (W : Finset ℕ) := (G M).filter fun x => T M {x} ⊆ W

def rate : ℝ :=
  (9/20:ℝ)*Real.log (3*(9/20))+(1-9/20)*Real.log (3*(1-9/20)/2)

def small (M : ℕ) (W : Finset ℕ) : Prop :=
  ((E M W).card:ℝ) ≤ (1/3-1/1000000)*(H M:ℝ)

def av {α : Type} (s : Finset α) (f : α → ℝ) : ℝ :=
  (∑ a ∈ s, f a) / s.card

end LibraryBound
end

noncomputable section
namespace LibraryBound.Lower
open Finset
open scoped Classical

/-! The two blocks of digits have disjoint support. Subtracting one
from the first step accounts for the compulsory shift by one. -/

def first (n : ℕ) : Finset ℕ := (range n).image fun i => 2^i - 1
def last (n : ℕ) : Finset ℕ := (range n).image fun i => 2^(n+i)
def steps (n : ℕ) : Finset ℕ :=
  (first n ×ˢ last n).image fun p => p.1 + p.2

lemma first_spec {n a : ℕ} (ha : a ∈ first n) :
    ∃ i < n, a + 1 = 2^i := by
  obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
  exact ⟨i, mem_range.mp hi, Nat.sub_add_cancel (show 1 ≤ (2:ℕ)^i from Nat.succ_le_of_lt (by positivity))⟩

lemma last_spec {n b : ℕ} (hb : b ∈ last n) :
    ∃ i, n ≤ i ∧ i < 2*n ∧ b = 2^i := by
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hb
  have := mem_range.mp hi
  exact ⟨n+i, by omega, by omega, rfl⟩

lemma first_small {n a : ℕ} (ha : a ∈ first n) : a < 2^n := by
  obtain ⟨i, hi, hh⟩ := first_spec ha
  have : (2:ℕ)^i < 2^n := Nat.pow_lt_pow_right (by decide) hi
  omega

lemma sep {n a b : ℕ} (ha : a ∈ first n) (hb : b ∈ last n) :
    a < b ∧ a + b < 2^(2*n) := by
  obtain ⟨i, hi, hi', rfl⟩ := last_spec hb
  have hh := (first_small ha).trans_le (Nat.pow_le_pow_right (by decide) hi)
  have hd : (2:ℕ)^(i+1) ≤ 2^(2*n) := Nat.pow_le_pow_right (by decide) hi'
  rw [pow_succ] at hd
  omega

lemma pair_unique {n a b c d : ℕ}
    (ha : a ∈ first n) (hb : b ∈ last n)
    (hc : c ∈ first n) (hd : d ∈ last n)
    (he : a+b=c+d) : a = c ∧ b = d := by
  have ab := (sep ha hb).1
  have cd := (sep hc hd).1
  obtain ⟨i, _, _, rfl⟩ := last_spec hb
  obtain ⟨j, _, _, rfl⟩ := last_spec hd
  rcases lt_trichotomy i j with h|h|h
  · have ht : (2:ℕ)^(i+1) ≤ 2^j := Nat.pow_le_pow_right (by decide) h
    rw [pow_succ] at ht
    omega
  · subst j
    omega
  · have ht : (2:ℕ)^(j+1) ≤ 2^i := Nat.pow_le_pow_right (by decide) h
    rw [pow_succ] at ht
    omega

lemma size_first (n : ℕ) : (first n).card = n := by
  unfold first
  rw [card_image_of_injOn, card_range]
  intro i _ j _ h
  change (2:ℕ)^i - 1 = 2^j - 1 at h
  have hi : 0 < (2:ℕ)^i := by positivity
  have hj : 0 < (2:ℕ)^j := by positivity
  exact (pow_right_strictMono₀ (by decide : 1 < (2:ℕ))).injective (by omega)

lemma size_last (n : ℕ) : (last n).card = n := by
  unfold last
  rw [card_image_of_injOn, card_range]
  intro i _ j _ h
  exact Nat.add_left_cancel ((pow_right_strictMono₀ (by decide : 1 < (2:ℕ))).injective h)

lemma size_steps (n : ℕ) : (steps n).card = n^2 := by
  unfold steps
  rw [card_image_of_injOn, card_product, size_first, size_last, sq]
  intro p hp q hq h
  obtain ⟨a,b⟩ := mem_product.mp hp
  obtain ⟨c,d⟩ := mem_product.mp hq
  exact Prod.ext (pair_unique a b c d h).1 (pair_unique a b c d h).2

lemma shift_mem {M x i : ℕ} {W : Finset ℕ}
    (hx : x ∈ E M W) (hi : i < M) (h : x + 2^i < H M) :
    x + 2^i ∈ W := by
  have ht := (mem_filter.mp hx).2
  refine ht (mem_inter.mpr ⟨?_, mem_range.mpr h⟩)
  exact mem_biUnion.mpr ⟨x, mem_singleton_self x,
    mem_image.mpr ⟨2^i, mem_image.mpr ⟨i, mem_range.mpr hi, rfl⟩, rfl⟩⟩

def pre (M : ℕ) (W : Finset ℕ) :=
  (G M).filter fun z => z+1 ∈ insert (H M) W
def lost (M : ℕ) (W : Finset ℕ) := pre M W \ E M W

lemma capacity {M : ℕ} (hM : 0 < M) (W : Finset ℕ) :
    (lost M W).card + (E M W).card ≤ W.card + 1 := by
  have sub : E M W ⊆ pre M W := by
    intro x hx
    have hg := (mem_filter.mp hx).1
    have hh := mem_range.mp hg
    refine mem_filter.mpr ⟨hg, mem_insert.mpr ?_⟩
    by_cases he : x+1 = H M
    · exact Or.inl he
    · exact Or.inr (by simpa using shift_mem hx hM (by simpa using (show x+1 < H M by omega)))
  unfold lost
  rw [card_sdiff_add_card_eq_card sub]
  calc
    _ ≤ (insert (H M) W).card := card_le_card_of_injOn (fun x => x+1)
      (fun _ h => (mem_filter.mp h).2) (fun _ _ _ _ e => Nat.add_right_cancel e)
    _ ≤ _ := card_insert_le _ _


end LibraryBound.Lower
end

noncomputable section
namespace LibraryBound.Lower
open Finset
open scoped Classical

def hits (X S W : Finset ℕ) :=
  (X ×ˢ S).filter fun p => p.1 + p.2 ∈ W

def core (M n : ℕ) (X W : Finset ℕ) :=
  (X ∩ E M W).filter fun x => x + 2^(2*n) < H M

lemma discard (M n : ℕ) (X W : Finset ℕ) :
    (X ∩ E M W).card ≤ (core M n X W).card + 2^(2*n) := by
  let A := X ∩ E M W
  let P := fun x => x + 2^(2*n) < H M
  have hb : (A.filter fun x => ¬ P x).card ≤ (range (2^(2*n))).card := by
    apply card_le_card_of_injOn (fun x => H M - 1 - x)
    · intro x hx
      obtain ⟨-, h⟩ := mem_filter.mp hx
      apply mem_range.mpr
      change H M - 1 - x < 2^(2*n)
      unfold P at h
      have : 0 < (2:ℕ)^(2*n) := by positivity
      omega
    · intro x hx y hy he
      have h : ∀ z ∈ A, z < H M :=
        fun _ hz => mem_range.mp (mem_filter.mp (mem_inter.mp hz).2).1
      have := h x (mem_filter.mp hx).1
      have := h y (mem_filter.mp hy).1
      dsimp only at he
      omega
  rw [card_range] at hb
  change A.card ≤ (A.filter P).card + 2^(2*n)
  exact (card_filter_add_card_filter_not P).symm.le.trans (Nat.add_le_add_left hb _)

def pass (M n : ℕ) (X W : Finset ℕ) :=
  (core M n X W ×ˢ first n).filter fun p => p.1 + p.2 ∈ E M W

lemma first_count {M n : ℕ} (hn : 2*n ≤ M) (X W : Finset ℕ) :
    (core M n X W).card * n ≤
      (pass M n X W).card + (hits X (first n) (lost M W)).card := by
  let A := core M n X W ×ˢ first n
  let P : ℕ × ℕ → Prop := fun p => p.1 + p.2 ∈ E M W
  have h : (A.filter fun p => ¬ P p) ⊆ hits X (first n) (lost M W) := by
    rintro ⟨x,a⟩ hp
    obtain ⟨hxa, hno⟩ := mem_filter.mp hp
    obtain ⟨hx, ha⟩ := mem_product.mp hxa
    obtain ⟨hX, hH⟩ := mem_filter.mp hx
    obtain ⟨hxx, hxE⟩ := mem_inter.mp hX
    obtain ⟨i, hi, he⟩ := first_spec ha
    have ha' := (first_small ha).trans_le (Nat.pow_le_pow_right (by decide)
      (show n ≤ 2*n by omega))
    change x + 2^(2*n) < H M at hH
    change a + 1 = 2^i at he
    have had : a < 2^(2*n) := ha'
    have hs := shift_mem hxE (show i < M by omega) (by omega)
    rw [← he, ← add_assoc] at hs
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hxx, ha⟩, mem_sdiff.mpr
      ⟨mem_filter.mpr ⟨mem_range.mpr (show x+a < H M by omega), mem_insert_of_mem hs⟩, hno⟩⟩
  have hc : A.card = (core M n X W).card * n := by
    rw [show A = core M n X W ×ˢ first n from rfl, card_product, size_first]
  rw [← hc]
  exact (card_filter_add_card_filter_not P).symm.le.trans
    (Nat.add_le_add_left (card_le_card h) _)

lemma second_count {M n : ℕ} (hn : 2*n ≤ M) (X W : Finset ℕ) :
    (pass M n X W).card * n ≤ (hits X (steps n) W).card := by
  have h : (pass M n X W ×ˢ last n).card ≤ (hits X (steps n) W).card := by
    apply card_le_card_of_injOn (fun p => (p.1.1, p.1.2 + p.2))
    · rintro ⟨⟨x,a⟩,b⟩ hp
      obtain ⟨hxa,hb⟩ := mem_product.mp hp
      obtain ⟨hxa,hE⟩ := mem_filter.mp hxa
      obtain ⟨hx,ha⟩ := mem_product.mp hxa
      obtain ⟨hX,hH⟩ := mem_filter.mp hx
      have hs : a+b ∈ steps n := mem_image.mpr ⟨(a,b), mem_product.mpr ⟨ha,hb⟩, rfl⟩
      have ht : a+b < 2^(2*n) := (sep ha hb).2
      obtain ⟨i,_,hi,he⟩ := last_spec hb
      change x + 2^(2*n) < H M at hH
      change b = 2^i at he
      change x+a ∈ E M W at hE
      have hh := shift_mem hE (hi.trans_le hn) (by omega)
      rw [← he, add_assoc] at hh
      exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_inter.mp hX).1, hs⟩, hh⟩
    · rintro ⟨⟨x,a⟩,b⟩ hp ⟨⟨y,c⟩,d⟩ hq he
      obtain ⟨hx,hb⟩ := mem_product.mp hp
      obtain ⟨hy,hd⟩ := mem_product.mp hq
      have ha := (mem_product.mp (mem_filter.mp hx).1).2
      have hc := (mem_product.mp (mem_filter.mp hy).1).2
      change (x, a+b) = (y, c+d) at he
      obtain ⟨hxy,ht⟩ := Prod.mk.inj he
      obtain ⟨hac,hbd⟩ := pair_unique ha hb hc hd ht
      exact Prod.ext (Prod.ext hxy hac) hbd
  rwa [card_product, size_last] at h

lemma two_step {M n : ℕ} (hn : 2*n ≤ M) (X W : Finset ℕ) :
    (X ∩ E M W).card * n^2 ≤ (hits X (steps n) W).card +
      (hits X (first n) (lost M W)).card * n + 2^(2*n)*n^2 := by
  have h1 := Nat.mul_le_mul_right (n^2) (discard M n X W)
  have h2 := Nat.mul_le_mul_right n (first_count hn X W)
  have h3 := second_count hn X W
  rw [add_mul] at h1 h2
  simp only [sq, mul_assoc] at h1 h2 h3 ⊢
  omega


end LibraryBound.Lower
end

noncomputable section
namespace LibraryBound.Lower
open Finset
open scoped Classical

def mult (X S : Finset ℕ) (y : ℕ) : ℝ :=
  ((X ×ˢ S).filter fun p => p.1 + p.2 = y).card

def energy (M : ℕ) (X S : Finset ℕ) : ℝ :=
  ∑ y ∈ G M, mult X S y ^ 2

lemma split_hits (X S W : Finset ℕ) :
    ((hits X S W).card : ℝ) = ∑ y ∈ W, mult X S y := by
  have hm : Set.MapsTo (fun p : ℕ × ℕ => p.1+p.2) (hits X S W) W :=
    fun _ h => (mem_filter.mp h).2
  rw [card_eq_sum_card_fiberwise hm, Nat.cast_sum]
  refine sum_congr rfl fun y hy => ?_
  unfold mult
  congr 2
  ext p
  simp only [hits, mem_filter, and_assoc]
  exact and_congr_right fun _ => ⟨And.right, fun h => ⟨h ▸ hy, h⟩⟩

lemma majorize {M : ℕ} (X S W : Finset ℕ) (hW : W ⊆ G M) (a b : ℝ) :
    2*a*b*(hits X S W).card ≤ a^2*energy M X S + b^2*W.card := by
  rw [split_hits, mul_sum]
  calc
    _ ≤ ∑ y ∈ W, (a^2*mult X S y ^ 2 + b^2) := by
      apply sum_le_sum
      intro y _
      nlinarith only [sq_nonneg (a*mult X S y-b)]
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_comm (W.card : ℝ)]
      exact add_le_add_left (mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg hW (fun _ _ _ => sq_nonneg _)) (sq_nonneg a)) _

end LibraryBound.Lower
end

noncomputable section
namespace LibraryBound.Lower
open Finset
open scoped Classical

lemma total {M n : ℕ} {Y : Finset ℕ} (hY : Y ∈ U M) :
    k M * n^2 ≤ (hits Y (steps n) (G M)).card + 2^(2*n)*n^2 := by
  have hE : Y ⊆ E M (G M) := by
    intro x hx
    exact mem_filter.mpr ⟨(mem_powersetCard.mp hY).1 hx, inter_subset_right⟩
  have he := discard M n Y (G M)
  rw [inter_eq_left.mpr hE, (mem_powersetCard.mp hY).2] at he
  have hsub : core M n Y (G M) ×ˢ steps n ⊆ hits Y (steps n) (G M) := by
    rintro ⟨x,s⟩ hp
    obtain ⟨hx,hs⟩ := mem_product.mp hp
    obtain ⟨hy,hb⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨mem_product.mpr ⟨(mem_inter.mp hy).1,hs⟩, mem_range.mpr ?_⟩
    obtain ⟨⟨a,b⟩,hab,h⟩ := mem_image.mp hs
    obtain ⟨ha,hb'⟩ := mem_product.mp hab
    have ht : a+b < 2^(2*n) := (sep ha hb').2
    change a+b = s at h
    change x + 2^(2*n) < H M at hb
    change x + s < H M
    omega
  have h1 := card_le_card hsub
  rw [card_product, size_steps] at h1
  exact (Nat.mul_le_mul_right (n^2) he).trans
    ((add_mul _ _ _).le.trans (Nat.add_le_add_right h1 _))

set_option maxHeartbeats 600000 in
lemma unequal {M : ℕ} {W : Finset ℕ} (hw : W ∈ V M) (Y S : Finset ℕ) (n : ℝ) :
    9/20*n*(hits Y S (G M)).card + 3/20*n*(hits Y S W).card ≤
      energy M Y S + 51/800*n^2*H M := by
  have hW := mem_powerset.mp (mem_filter.mp hw).1
  have h3 : 3*(W.card:ℝ) ≤ H M := by exact_mod_cast (mem_filter.mp hw).2
  have hs : (G M).filter (fun y => y ∈ W) = W := by
    ext y
    exact mem_filter.trans ⟨And.right, fun h => ⟨hW h,h⟩⟩
  have hp : ∀ y ∈ G M,
      9/20*n*mult Y S y + (if y ∈ W then 3/20*n*mult Y S y else 0) ≤
      mult Y S y ^ 2 + 81/1600*n^2 + (if y ∈ W then 63/1600*n^2 else 0) := by
    intro y _
    by_cases h : y ∈ W
    · rw [ite_eq_left h, ite_eq_left h]
      linarith only [sq_nonneg (mult Y S y - (3/10)*n)]
    · rw [ite_eq_right h, ite_eq_right h]
      linarith only [sq_nonneg (mult Y S y - (9/40)*n)]
  have hh := sum_le_sum hp
  rw [sum_add_distrib, ← mul_sum, ← sum_filter, hs, ← mul_sum, sum_add_distrib,
    sum_add_distrib, ← sum_filter, hs, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul,
    show (G M).card = H M from card_range _] at hh
  rw [split_hits, split_hits]
  unfold energy
  linarith only [hh, mul_le_mul_of_nonneg_left h3 (sq_nonneg n)]


end LibraryBound.Lower
end

noncomputable section
namespace LibraryBound.Lower
open Finset
open scoped Classical

/-! A typical large reply would force the double-shifted sample
to exceed its second moment budget by a fixed amount. -/

set_option maxHeartbeats 900000 in
lemma numerical {n K h t d r X Z A R Q : ℝ}
    (hn : 1000000 ≤ n) (hk : 1000000 ≤ K)
    (hh : 1000*h ≤ 4001*n*K) (ht : 1000*t ≤ K)
    (hd : d ≤ h/1000000 + 1)
    (hr : 9*K ≤ 20*r)
    (h1 : r*n^2 ≤ X + Z*n + t*n^2)
    (h2 : K*n^2 ≤ A + t*n^2)
    (h3 : 200*Z ≤ Q + 10000*d)
    (h4 : (9/20)*n*A + (3/20)*n*X ≤ R + (51/800)*n^2*h)
    (hq : 0 ≤ Q) :
    260*(n^3*K) ≤ 1000*R + n^2*Q := by
  have hn0 : 0 < n := by linarith
  have hk0 : 1 ≤ K := by linarith
  have hh' : 1000000 ≤ n*K := by nlinarith
  have h0 : 0 ≤ n^3*K := mul_nonneg (pow_nonneg hn0.le _) (by linarith)
  linarith only [
    mul_le_mul_of_nonneg_left hh (sq_nonneg n),
    mul_le_mul_of_nonneg_left ht (pow_nonneg hn0.le 3),
    mul_le_mul_of_nonneg_left hd (sq_nonneg n),
    mul_le_mul_of_nonneg_left hr (pow_nonneg hn0.le 3),
    mul_le_mul_of_nonneg_left h1 hn0.le, mul_le_mul_of_nonneg_left h2 hn0.le,
    mul_le_mul_of_nonneg_left h3 (sq_nonneg n), h4,
    mul_le_mul_of_nonneg_left hq (sq_nonneg n),
    mul_le_mul_of_nonneg_left hh' (sq_nonneg n), h0]

lemma aggregate {n K h : ℝ} (hn : 1000000 ≤ n) (hk : 1000000 ≤ K)
    (hh : 4*n*K ≤ h) :
    1000*(K*n^2 + (K*n^2)^2/h) + n^2*(K*n + (K*n)^2/h) ≤ 252*(n^3*K) := by
  have hn0 : 0 < n := by linarith
  have hk0 : 0 < K := by linarith
  have hh0 : 0 < h := lt_of_lt_of_le (by positivity) hh
  have hdiv : (K*n)^2/h ≤ n*K/4 := by
    rw [div_le_iff₀ hh0]
    nlinarith only [mul_le_mul_of_nonneg_right hh (show 0 ≤ n*K by positivity)]
  rw [show (K*n^2)^2/h = n^2*((K*n)^2/h) by ring]
  linarith only [mul_le_mul_of_nonneg_left hdiv (sq_nonneg n),
    mul_le_mul_of_nonneg_right hn (show 0 ≤ n^2*K by positivity), show 0 ≤ n^3*K by positivity]

end LibraryBound.Lower
end

noncomputable section
namespace LibraryBound
open Finset
open scoped Classical

private lemma ec_square_pow (m : ℕ) (hm : 4 ≤ m) : m^2 ≤ 2^m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ 2 n]
    nlinarith

theorem parameters {M n : ℕ} (hn : 1000000 ≤ n) (hlo : 4*n ≤ M) (hhi : M < 4*n+4) :
    1000000 ≤ k M ∧ 4*n*k M ≤ H M ∧ 1000*H M ≤ 4001*n*k M ∧
    1000*2^(2*n) ≤ k M := by
  have hm : 4 ≤ M := by omega
  have hp : 0 < M := by omega
  have hk : M ≤ k M := by
    rw [k, Nat.le_div_iff_mul_le hp, ← sq]
    exact ec_square_pow M hm
  have h1 : 4*n*k M ≤ H M :=
    (Nat.mul_le_mul_right _ hlo).trans (Nat.mul_div_le (H M) M)
  have h2 : 1000*H M ≤ 4001*n*k M := by
    have h : H M < (k M + 1)*M := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)
    have t : 1000*(M + 1) ≤ 4001*n := by omega
    nlinarith [Nat.mul_le_mul_right (k M) t]
  have h3 : 1000*2^(2*n) ≤ k M := by
    rw [k, Nat.le_div_iff_mul_le hp]
    have h4 : 1000*M ≤ 2^(2*n) := by
      have h0 : 5000 ≤ n := by omega
      exact le_trans (by nlinarith) (ec_square_pow (2*n) (by omega))
    calc
      _ = (1000*M)*2^(2*n) := by ring
      _ ≤ 2^(2*n)*2^(2*n) := Nat.mul_le_mul_right _ h4
      _ ≤ H M := by
        rw [← pow_add]
        exact Nat.pow_le_pow_right (by decide) (by omega : 2*n + 2*n ≤ M)
  exact ⟨by omega, h1, h2, h3⟩

end LibraryBound
end

noncomputable section
namespace LibraryBound.Lower
open Finset
open scoped Classical

def penalty (M n : ℕ) (Y : Finset ℕ) : ℝ :=
  1000*energy M Y (steps n) + (n:ℝ)^2*energy M Y (first n)

lemma energy_pos (M : ℕ) (Y S : Finset ℕ) :
    0 ≤ energy M Y S := sum_nonneg fun _ _ => sq_nonneg _

lemma penalty_pos (M n : ℕ) (Y : Finset ℕ) : 0 ≤ penalty M n Y := by
  exact add_nonneg (mul_nonneg (by norm_num) (energy_pos ..))
    (mul_nonneg (sq_nonneg _) (energy_pos ..))

set_option maxHeartbeats 1000000 in
theorem expensive {M n : ℕ} (hn : 1000000 ≤ n) (ha : 4*n ≤ M) (hb : M < 4*n+4)
    {Y W : Finset ℕ} (hY : Y ∈ U M) (hw : W ∈ V M)
    (hs : ¬ small M W) (hwin : win M Y W) :
    260*((n:ℝ)^3*k M) ≤ penalty M n Y := by
  obtain ⟨hk, _, hh, ht⟩ := parameters hn ha hb
  have h3 : 3*(W.card:ℝ) ≤ H M := by exact_mod_cast (mem_filter.mp hw).2
  have he : (Y.filter fun x => T M {x} ⊆ W) = Y ∩ E M W := by
    ext x
    simp only [E, mem_filter, mem_inter]
    exact ⟨fun h => ⟨h.1,(mem_powersetCard.mp hY).1 h.1,h.2⟩, fun h => ⟨h.1,h.2.2⟩⟩
  unfold win at hwin
  rw [he] at hwin
  have cap : ((lost M W).card:ℝ) + (E M W).card ≤ (W.card:ℝ) + 1 := by
    exact_mod_cast capacity (show 0 < M by omega) W
  have hd : ((lost M W).card:ℝ) ≤ (H M:ℝ)/1000000 + 1 := by
    unfold small at hs
    linarith only [hs, cap, h3]
  have hz : lost M W ⊆ G M := sdiff_subset.trans (filter_subset _ _)
  have hz' : 200*((hits Y (first n) (lost M W)).card:ℝ) ≤ energy M Y (first n)
      + 10000*((lost M W).card:ℝ) := by
    linarith only [majorize Y (first n) (lost M W) hz 1 100]
  exact numerical (n := n) (K := k M) (h := H M) (t := ((2^(2*n) : ℕ) : ℝ))
    (r := ((Y ∩ E M W).card:ℝ))
    (by exact_mod_cast hn) (by exact_mod_cast hk) (by exact_mod_cast hh)
    (by exact_mod_cast ht) hd (by exact_mod_cast hwin)
    (by exact_mod_cast two_step (show 2*n ≤ M by omega) Y W)
    (by exact_mod_cast total (n := n) hY) hz' (unequal hw Y (steps n) n) (energy_pos ..)


end LibraryBound.Lower
end

noncomputable section
namespace LibraryBound.EC
open Finset
open scoped Classical

def bags (G : Finset ℕ) (k : ℕ) (X : Finset ℕ) :=
  (G.powersetCard k).filter (X ⊆ ·)

variable {g X Y : Finset ℕ} {i j t : ℕ}

theorem mem_bags : Y ∈ bags g t X ↔ Y ⊆ g ∧ Y.card = t ∧ X ⊆ Y := by
  simp only [bags,mem_filter,mem_powersetCard,and_assoc]

theorem bag_count (hX : X ⊆ g) (hk : X.card ≤ t) :
    (bags g t X).card = Nat.choose (g.card-X.card) (t-X.card) :=
  card_filter_powersetCard_subset X g t hX hk

theorem filter_bags (g X : Finset ℕ) (t i : ℕ) :
    (bags g t X).filter (i ∈ ·) = bags g t (insert i X) := by
  ext Y
  simp only [mem_filter,mem_bags,insert_subset_iff]
  tauto

theorem bag_hit (hX : X ⊆ g) (hk : X.card ≤ t) (hi : i ∈ g) (hn : i ∉ X) :
    (((bags g t X).filter (i ∈ ·)).card : ℝ) =
      (bags g t X).card * (((t : ℝ) - X.card) / ((g.card : ℝ) - X.card)) := by
  rw [filter_bags]
  have hu : insert i X ⊆ g := insert_subset_iff.mpr ⟨hi,hX⟩
  have he := card_insert_of_notMem hn
  have hv := card_le_card hu
  rw [he] at hv
  rcases hk.eq_or_lt with h|h
  · have hz : bags g t (insert i X) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro Y hY
      obtain ⟨_,hy,hs⟩ := mem_bags.mp hY
      have hy' := card_le_card hs
      omega
    simp [hz,h]
  have hp : 0 < (g.card:ℝ) - X.card := sub_pos.mpr (by exact_mod_cast (show X.card < g.card by omega))
  rw [bag_count hu (by omega),he,bag_count hX hk,← mul_div_assoc,eq_div_iff hp.ne',
    ← Nat.cast_sub (show X.card ≤ g.card by omega),← Nat.cast_sub hk]
  have hr := Nat.add_one_mul_choose_eq (g.card-(X.card+1)) (t-(X.card+1))
  rw [show g.card-(X.card+1)+1 = g.card-X.card by omega,
    show t-(X.card+1)+1 = t-X.card by omega] at hr
  rw [mul_comm]
  exact_mod_cast hr

theorem hit_one (g : Finset ℕ) (t : ℕ) {i : ℕ} (hi : i ∈ g) :
    (((g.powersetCard t).filter (i ∈ ·)).card : ℝ) =
      (g.powersetCard t).card * ((t:ℝ)/g.card) := by
  simpa [bags] using bag_hit (empty_subset g) (t := t) (by simp) hi (notMem_empty _)

theorem hit_two (h : 2 ≤ g.card) (ht : t ≤ g.card)
    (hi : i ∈ g) (hj : j ∈ g) (hne : i ≠ j) :
    (((g.powersetCard t).filter fun Y => i ∈ Y ∧ j ∈ Y).card : ℝ) ≤
      (g.powersetCard t).card * ((t:ℝ)/g.card)^2 := by
  by_cases hz : t = 0
  · simp [hz]
  have hx : bags g t {i} = (g.powersetCard t).filter (i ∈ ·) := by simp [bags]
  have hh := bag_hit (singleton_subset_iff.mpr hi)
    (t := t) (by simp;omega) hj (by simp [hne.symm])
  rw [hx,filter_filter,hit_one g t hi,card_singleton,Nat.cast_one] at hh
  have hp : (1:ℝ) < g.card := by exact_mod_cast (show 1 < g.card by omega)
  have ht' : (t:ℝ) ≤ g.card := by exact_mod_cast ht
  have hm : ((t:ℝ)-1) / (g.card-1) ≤ (t:ℝ)/g.card := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    linarith
  rw [hh,pow_two,← mul_assoc]
  exact mul_le_mul_of_nonneg_left hm (by positivity)

theorem sizes (M : ℕ) (hM : 2 ≤ M) : 2 ≤ H M ∧ k M < H M := by
  have hh : 2 ≤ H M :=
    (by norm_num : 2 ≤ (2:ℕ)^2).trans (Nat.pow_le_pow_right (by decide) hM)
  exact ⟨hh,Nat.div_lt_self (by omega) (by omega)⟩

variable {S : Finset ℕ} {y : ℕ} {A : Finset (ℕ × ℕ)}

theorem square_eq (X : Finset ℕ) (A : Finset (ℕ × ℕ)) :
    (((A.filter fun i => i.1 ∈ X).card:ℝ)^2) =
      ∑ i ∈ A, ∑ j ∈ A, if i.1 ∈ X ∧ j.1 ∈ X then (1:ℝ) else 0 := by
  have he : ((A.filter fun i => i.1 ∈ X).card:ℝ) =
      ∑ i ∈ A, if i.1 ∈ X then (1:ℝ) else 0 := (sum_boole _ _).symm
  rw [he,pow_two,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  by_cases hi : i.1 ∈ X <;> simp [hi]

theorem pairProb (h : 2 ≤ g.card) (ht : t ≤ g.card)
    (hx : ∀ i ∈ A, i.1 ∈ g) (hin : Set.InjOn Prod.fst (↑A : Set (ℕ × ℕ)))
    {i j : ℕ × ℕ} (hi : i ∈ A) (hj : j ∈ A) :
    (∑ X ∈ g.powersetCard t, if i.1 ∈ X ∧ j.1 ∈ X then (1:ℝ) else 0) ≤
      (g.powersetCard t).card * ((t:ℝ)/g.card)^2 +
        if j = i then (g.powersetCard t).card * ((t:ℝ)/g.card) else 0 := by
  rw [sum_boole]
  by_cases he : j = i
  · subst j
    simp only [and_self,hit_one g t (hx i hi)]
    exact le_add_of_nonneg_left (by positivity)
  rw [ite_eq_right he,add_zero]
  exact hit_two h ht (hx i hi) (hx j hj) (fun e => he (hin hi hj e).symm)

theorem bound_sq (h : 2 ≤ g.card) (ht : t ≤ g.card)
    (hx : ∀ i ∈ A, i.1 ∈ g) (hin : Set.InjOn Prod.fst (↑A : Set (ℕ × ℕ))) :
    (∑ X ∈ g.powersetCard t, (((A.filter fun i => i.1 ∈ X).card:ℝ)^2)) ≤
      (g.powersetCard t).card * (((t:ℝ)/g.card) * A.card + (((t:ℝ)/g.card) * A.card)^2) := by
  simp_rw [square_eq]
  rw [sum_comm]
  let C : ℝ := (g.powersetCard t).card
  let p := (t:ℝ)/g.card
  calc
    _ ≤ ∑ _i ∈ A, ((A.card:ℝ) * (C*p^2) + C*p) := by
      refine sum_le_sum fun i hi => ?_
      rw [sum_comm]
      refine (sum_le_sum fun j hj => pairProb h ht hx hin hi hj).trans ?_
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,sum_ite_eq' _ _ _,ite_eq_left hi]
    _ = _ := by
      rw [sum_const,nsmul_eq_mul]
      unfold p C
      ring

def ways (g S : Finset ℕ) (y : ℕ) :=
  (g ×ˢ S).filter fun p => p.1 + p.2 = y

theorem ways_set (h : X ⊆ g) : ways X S y = (ways g S y).filter fun i => i.1 ∈ X := by
  ext i
  simp only [ways,mem_filter,mem_product]
  exact ⟨fun a => ⟨⟨⟨h a.1.1,a.1.2⟩,a.2⟩,a.1.1⟩,
    fun a => ⟨⟨a.2,a.1.1.2⟩,a.1.2⟩⟩

theorem ways_one (g S : Finset ℕ) (y : ℕ) :
    Set.InjOn Prod.fst (↑(ways g S y) : Set (ℕ × ℕ)) := by
  intro i hi j hj e
  have h := (mem_filter.mp hi).2
  have h' := (mem_filter.mp hj).2
  exact Prod.ext e (by omega)

theorem ways_count (g S : Finset ℕ) (y : ℕ) : (ways g S y).card ≤ S.card := by
  apply card_le_card_of_injOn Prod.snd
  · exact fun _ hi => (mem_product.mp (mem_filter.mp hi).1).2
  intro i hi j hj e
  have h := (mem_filter.mp hi).2
  have h' := (mem_filter.mp hj).2
  exact Prod.ext (by omega) e

theorem local_sq (h : 2 ≤ g.card) (ht : t ≤ g.card) (S : Finset ℕ) (y : ℕ) :
    (∑ X ∈ g.powersetCard t, ((ways X S y).card:ℝ)^2) ≤
      (g.powersetCard t).card * (((t:ℝ)/g.card) * S.card + (((t:ℝ)/g.card) * S.card)^2) := by
  have hx (i) (hi : i ∈ ways g S y) : i.1 ∈ g := (mem_product.mp (mem_filter.mp hi).1).1
  have hh := bound_sq h ht hx (ways_one g S y)
  have he : (∑ X ∈ g.powersetCard t, ((ways X S y).card:ℝ)^2) =
      ∑ X ∈ g.powersetCard t, (((ways g S y).filter fun i => i.1 ∈ X).card:ℝ)^2 := by
    refine sum_congr rfl fun X hX => ?_
    rw [ways_set (mem_powersetCard.mp hX).1]
  rw [he]
  refine hh.trans ?_
  have hle := ways_count g S y
  gcongr


end LibraryBound.EC
end

namespace LibraryBound
open Finset
open scoped Classical

theorem second (M : ℕ) (hM : 2 ≤ M) (S : Finset ℕ) :
    av (U M) (fun X =>
      ∑ y ∈ G M, ((((X ×ˢ S).filter fun p => p.1 + p.2 = y).card : ℝ) ^ 2)) ≤
    (k M : ℝ) * S.card + ((k M : ℝ) * S.card) ^ 2 / H M := by
  obtain ⟨ha,hb⟩ := EC.sizes M hM
  have hc : (G M).card = H M := card_range _
  have hg : 2 ≤ (G M).card := by omega
  have ht : k M ≤ (G M).card := by omega
  have hp : (0:ℝ) < ((G M).powersetCard (k M)).card := by
    rw [card_powersetCard]
    exact_mod_cast Nat.choose_pos ht
  have hH : (0:ℝ) < H M := by exact_mod_cast (show 0 < H M by omega)
  unfold av U
  rw [div_le_iff₀ hp,sum_comm]
  refine (sum_le_sum (fun y _ => EC.local_sq hg ht S y)).trans ?_
  rw [sum_const,nsmul_eq_mul,hc]
  exact le_of_eq (by field_simp)

end LibraryBound

noncomputable section
namespace LibraryBound.Lower
open Finset
open scoped Classical

lemma mean_penalty {M n : ℕ} (hn : 1000000 ≤ n) (ha : 4*n ≤ M) (hb : M < 4*n+4) :
    av (U M) (penalty M n) ≤ 252*((n:ℝ)^3*k M) := by
  obtain ⟨hk,hH,_,_⟩ := parameters hn ha hb
  have hm : 2 ≤ M := by omega
  have h1 : av (U M) (fun X => energy M X (steps n)) ≤
      (k M:ℝ)*n^2 + ((k M:ℝ)*n^2)^2/H M := by
    have ht := second M hm (steps n)
    rw [size_steps, Nat.cast_pow] at ht
    exact ht
  have h2 : av (U M) (fun X => energy M X (first n)) ≤
      (k M:ℝ)*n + ((k M:ℝ)*n)^2/H M := by
    have ht := second M hm (first n)
    rw [size_first] at ht
    exact ht
  have hh := aggregate (n := n) (K := k M) (h := H M) (by exact_mod_cast hn)
    (by exact_mod_cast hk) (by exact_mod_cast hH)
  unfold av at *
  unfold penalty
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, add_div, mul_div_assoc, mul_div_assoc]
  exact (add_le_add (mul_le_mul_of_nonneg_left h1 (by norm_num : (0:ℝ) ≤ 1000))
    (mul_le_mul_of_nonneg_left h2 (sq_nonneg (n:ℝ)))).trans hh

def largeWins (M : ℕ) :=
  (U M).filter fun Y => ∃ W ∈ V M, ¬small M W ∧ win M Y W

lemma large_bound {M : ℕ} (hM : 4000000 ≤ M) :
    ((largeWins M).card:ℝ) ≤ 98/100*((U M).card:ℝ) := by
  let n := M/4
  have ha : 4*n ≤ M := by unfold n; omega
  have hb : M < 4*n+4 := by unfold n; omega
  have hn : 1000000 ≤ n := by unfold n; omega
  let L := (n:ℝ)^3*k M
  have hL : 0 < L := by
    have hk := (parameters hn ha hb).1
    have hk0 : 0 < k M := by omega
    have hn0 : 0 < n := by omega
    unfold L
    positivity
  have hu : (0:ℝ) < (U M).card := by
    rw [U, card_powersetCard, show (G M).card = H M from card_range _]
    exact_mod_cast Nat.choose_pos (show k M ≤ H M from Nat.div_le_self _ _)
  have hsum : ((largeWins M).card:ℝ)*(260*L) ≤ 252*L*(U M).card := by
    calc
      _ = ∑ _Y ∈ largeWins M, (260:ℝ)*L := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ Y ∈ largeWins M, penalty M n Y := by
        refine sum_le_sum fun Y hy => ?_
        obtain ⟨hY,W,hw,hs,hwin⟩ := mem_filter.mp hy
        exact expensive hn ha hb hY hw hs hwin
      _ ≤ ∑ Y ∈ U M, penalty M n Y :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => penalty_pos ..)
      _ ≤ _ := (div_le_iff₀ hu).mp (mean_penalty hn ha hb)
  apply le_of_mul_le_mul_right _ hL
  linarith only [hsum, mul_pos hu hL]


end LibraryBound.Lower
end

noncomputable section
namespace LibraryBound.ES
open Finset
open scoped Classical

variable {S : Finset ℕ} {f : ℕ → ℝ}

lemma remove_one (hf : ∀ x, 0 ≤ f x) (S : Finset ℕ) (n x : ℕ) :
    ∑ A ∈ S.powersetCard (n+1), (if x ∈ A then A.prod f else 0) ≤
      f x * ∑ B ∈ S.powersetCard n, B.prod f := by
  let R := (S.powersetCard (n+1)).filter (fun A => x ∈ A)
  let eraseX := fun A : Finset ℕ => A.erase x
  have hi : Set.InjOn eraseX (↑R : Set (Finset ℕ)) := by
    intro A hA B hB e
    have ha : x ∈ A := (mem_filter.mp hA).2
    have hb : x ∈ B := (mem_filter.mp hB).2
    change A.erase x = B.erase x at e
    rw [← insert_erase ha,e,insert_erase hb]
  have hs : R.image eraseX ⊆ S.powersetCard n := by
    intro B hB
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hB
    obtain ⟨h₀,hx⟩ := mem_filter.mp hA
    obtain ⟨h₁,h₂⟩ := mem_powersetCard.mp h₀
    exact mem_powersetCard.mpr ⟨(erase_subset _ _).trans h₁,
      by dsimp only [eraseX];rw [card_erase_of_mem hx,h₂];omega⟩
  rw [← sum_filter, mul_sum]
  calc
    _ = ∑ B ∈ R.image eraseX, f x * B.prod f := by
      rw [sum_image hi]
      apply sum_congr rfl
      intro A hA
      exact (mul_prod_erase A f (mem_filter.mp hA).2).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hs fun _ _ _ =>
      mul_nonneg (hf x) (prod_nonneg fun y _ => hf y)

lemma symmetric_step (hf : ∀ x, 0 ≤ f x) (S : Finset ℕ) (n : ℕ) :
    ((n:ℝ)+1) * (∑ A ∈ S.powersetCard (n+1), A.prod f) ≤
      (∑ x ∈ S, f x) * (∑ B ∈ S.powersetCard n, B.prod f) := by
  rw [mul_sum]
  calc
    _ = ∑ A ∈ S.powersetCard (n+1), ∑ x ∈ S, (if x ∈ A then A.prod f else 0) := by
      apply sum_congr rfl
      intro A hA
      obtain ⟨hs,hc⟩ := mem_powersetCard.mp hA
      have h : S.filter (fun x => x ∈ A) = A := by
        ext x
        rw [mem_filter]
        exact ⟨And.right,fun hx => ⟨hs hx,hx⟩⟩
      rw [← sum_filter, h, sum_const, nsmul_eq_mul, hc]
      push_cast
      rfl
    _ ≤ _ := by
      rw [sum_comm, sum_mul]
      exact sum_le_sum fun x _ => remove_one hf S n x

lemma symmetric (hf : ∀ x, 0 ≤ f x) (S : Finset ℕ) (n : ℕ) :
    (n.factorial:ℝ) * (∑ A ∈ S.powersetCard n, A.prod f) ≤ (∑ x ∈ S, f x)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ']
    calc
      _ = (n.factorial:ℝ) * (((n:ℝ)+1) * ∑ A ∈ S.powersetCard (n+1), A.prod f) := by ring
      _ ≤ (n.factorial:ℝ) * ((∑ x ∈ S, f x) * ∑ B ∈ S.powersetCard n, B.prod f) :=
        mul_le_mul_of_nonneg_left (symmetric_step hf S n) (by positivity)
      _ = (∑ x ∈ S, f x) * ((n.factorial:ℝ) * ∑ B ∈ S.powersetCard n, B.prod f) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ih (sum_nonneg fun i _ => hf i)

lemma desc_lower (m n : ℕ) : (m-n)^n ≤ m.descFactorial n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',Nat.descFactorial_succ]
    exact Nat.mul_le_mul (by omega) ((Nat.pow_le_pow_left (by omega : m-(n+1) ≤ m-n) n).trans ih)

theorem weighted_bound (hf : ∀ x, 0 ≤ f x) (n : ℕ) (hn : n ≤ S.card)
    {b : ℝ} (hb : 0 ≤ b) (hs : ∑ x ∈ S, f x ≤ ((S.card:ℝ)-n)*b) :
    ∑ A ∈ S.powersetCard n, A.prod f ≤ ((S.powersetCard n).card:ℝ) * b^n := by
  have hpos : (0:ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  apply (mul_le_mul_iff_right₀ hpos).mp
  calc
    _ ≤ (∑ x ∈ S, f x)^n := symmetric hf S n
    _ ≤ (((S.card:ℝ)-n)*b)^n := pow_le_pow_left₀ (sum_nonneg fun i _ => hf i) hs _
    _ ≤ (S.card.descFactorial n:ℝ) * b^n := by
      rw [mul_pow,← Nat.cast_sub hn]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast desc_lower S.card n) (pow_nonneg hb _)
    _ = _ := by
      rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul,card_powersetCard,mul_assoc]

end LibraryBound.ES
end

noncomputable section
namespace LibraryBound.ES
open Finset
open scoped Classical

def Q : ℝ := 18/11
def b : ℝ := 40/33
def d : ℝ := b - 1/10000000
def a : ℝ := (9/20)*Real.log Q
def wt (M : ℕ) (W : Finset ℕ) (x : ℕ) : ℝ := if T M {x} ⊆ W then Q else 1

lemma qone : 1 ≤ Q := by norm_num [Q]
lemma qpos : 0 < Q := by norm_num [Q]
lemma bpos : 0 < b := by norm_num [b]
lemma dpos : 0 < d := by norm_num [d,b]
lemma wpos {M : ℕ} {W : Finset ℕ} (x : ℕ) : 0 ≤ wt M W x := by
  unfold wt
  split
  · exact qpos.le
  · exact zero_le_one

lemma rate_eq : rate = a - Real.log b := by
  have h₁ : 3*(9/20:ℝ)=Q/b := by norm_num [Q,b]
  have h₂ : 3*(1-(9/20:ℝ))/2=b⁻¹ := by norm_num [b]
  rw [rate,h₁,h₂,Real.log_div qpos.ne' bpos.ne',Real.log_inv]
  unfold a
  ring

lemma wt_total {M : ℕ} {W : Finset ℕ} (hM : 10000000 ≤ M) (hW : small M W) :
    ∑ x ∈ G M, wt M W x ≤ (((G M).card:ℝ)-k M)*d := by
  have hmul : 10000000*(k M:ℝ) ≤ H M := by
    exact_mod_cast (Nat.mul_le_mul_right (k M) hM).trans
      (show M*k M ≤ H M from Nat.mul_div_le _ _)
  calc
    _ = ∑ x ∈ G M, (1 + (if T M {x} ⊆ W then Q-1 else 0)) := by
      apply sum_congr rfl
      intro x _
      unfold wt
      split <;> ring
    _ = (H M:ℝ)+ ((E M W).card:ℝ)*(Q-1) := by
      rw [sum_add_distrib,←sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
        mul_one,show (G M).card=H M from card_range _]
      rfl
    _ ≤ _ := by
      unfold small at hW
      rw [show (G M).card=H M from card_range _]
      unfold Q d b
      linarith only [hmul,hW,Nat.cast_nonneg (α:=ℝ) (H M)]

lemma wt_win {M : ℕ} {W Y : Finset ℕ} (hy : win M Y W) :
    Real.exp (a*k M) ≤ Y.prod (wt M W) := by
  let n := (Y.filter fun x => T M {x} ⊆ W).card
  have hn : 9*(k M:ℝ) ≤ 20*(n:ℝ) := by
    exact_mod_cast (show 9*k M ≤ 20*n from hy)
  have hh : (9/20:ℝ)*(k M:ℝ) ≤ (n:ℝ) := by linarith
  calc
    _ ≤ Real.exp ((n:ℝ)*Real.log Q) := by
      apply Real.exp_le_exp.mpr
      rw [a,mul_right_comm]
      exact mul_le_mul_of_nonneg_right hh (Real.log_nonneg qone)
    _ = _ := by
      rw [Real.exp_nat_mul,Real.exp_log qpos]
      unfold wt
      rw [← prod_filter,prod_const]

theorem tilted {M : ℕ} {W : Finset ℕ} (hM : 10000000 ≤ M) (hW : small M W) :
    Real.exp (a*k M) * (((U M).filter fun Y => win M Y W).card:ℝ) ≤ (U M).card * d^k M := by
  have hk : k M ≤ (G M).card := by rw [G,card_range]; exact Nat.div_le_self _ _
  calc
    _ = ∑ _ ∈ (U M).filter (fun Y => win M Y W), Real.exp (a*k M) := by
      rw [sum_const,nsmul_eq_mul,mul_comm]
    _ ≤ ∑ Y ∈ (U M).filter (fun Y => win M Y W), Y.prod (wt M W) :=
      sum_le_sum fun Y hY => wt_win (mem_filter.mp hY).2
    _ ≤ ∑ Y ∈ U M, Y.prod (wt M W) := sum_le_sum_of_subset_of_nonneg
      (filter_subset _ _) fun _ _ _ => prod_nonneg fun i _ => wpos i
    _ ≤ _ := weighted_bound wpos (k M) hk dpos.le (wt_total hM hW)

end LibraryBound.ES
end

noncomputable section
namespace LibraryBound
open Finset
open scoped Classical

namespace ES

lemma k_growth (M : ℕ) (hm : 4 ≤ M) : M ≤ k M := by
  unfold k H
  apply (Nat.le_div_iff_mul_le (by omega : 0 < M)).mpr
  induction M, hm using Nat.le_induction with
  | base => norm_num
  | succ i h ih =>
    rw [pow_succ]
    nlinarith

def margin : ℝ := (Real.log b - Real.log d)/2

lemma margin_pos : 0 < margin := by
  have hdb : d < b := by unfold d;linarith
  exact half_pos (sub_pos.mpr (Real.log_lt_log dpos hdb))

lemma shift_eq (m : ℕ) :
    Real.exp ((rate+2*margin)*(m:ℝ)) * d^m = Real.exp (a*m) := by
  have hd : d^m = Real.exp ((m:ℝ)*Real.log d) := by
    rw [Real.exp_nat_mul, Real.exp_log dpos]
  rw [hd,← Real.exp_add, rate_eq]
  unfold margin
  congr 1
  ring

lemma tail_shift {M : ℕ} {W : Finset ℕ} (hM : 10000000 ≤ M) (hW : small M W) :
    Real.exp ((rate+2*margin)*(k M:ℝ)) * (((U M).filter fun Y => win M Y W).card:ℝ) ≤
      (U M).card := by
  apply (mul_le_mul_iff_left₀ (pow_pos dpos (k M))).mp
  rw [mul_right_comm,shift_eq]
  exact tilted hM hW

end ES

open ES in
theorem small_tail : ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ M : ℕ, N ≤ M → ∀ W : Finset ℕ, small M W →
    Real.exp ((rate+δ)*(k M:ℝ)) * (((U M).filter fun Y => win M Y W).card:ℝ) ≤ (U M).card/100 := by
  obtain ⟨n,hn⟩ := exists_nat_gt (99/margin)
  refine ⟨margin,margin_pos,max 10000000 n,?_⟩
  intro M hM W hW
  obtain ⟨hm,hN⟩ := max_le_iff.mp hM
  have hg : n ≤ k M := hN.trans (k_growth M (by omega))
  have h100 : 100 ≤ Real.exp (margin*(k M:ℝ)) := by
    have ht := (div_lt_iff₀ margin_pos).mp
      (hn.trans_le (show (n:ℝ) ≤ (k M:ℝ) by exact_mod_cast hg))
    exact le_trans (by linarith) (Real.add_one_le_exp (margin*(k M:ℝ)))
  apply (le_div_iff₀ (by norm_num : (0:ℝ)<100)).mpr
  calc
    _ ≤ (Real.exp ((rate+margin)*(k M:ℝ)) * (((U M).filter fun Y => win M Y W).card:ℝ)) *
        Real.exp (margin*(k M:ℝ)) := mul_le_mul_of_nonneg_left h100 (by positivity)
    _ = Real.exp ((rate+2*margin)*(k M:ℝ)) * (((U M).filter fun Y => win M Y W).card:ℝ) := by
      rw [mul_right_comm,←Real.exp_add,
        show (rate+margin)*(k M:ℝ)+margin*(k M:ℝ)=(rate+2*margin)*(k M:ℝ) by ring]
    _ ≤ _ := tail_shift hm hW

end LibraryBound
end

noncomputable section
namespace LibraryBound
open Finset
open scoped Classical

def wins (M : ℕ) (W : Finset ℕ) := (U M).filter fun Y => win M Y W

lemma union_bound {M : ℕ} {R : ℝ} (hR : 0 < R) {A : Finset (Finset ℕ)}
    (ha : (A.card:ℝ) ≤ R)
    (hw : ∀ W ∈ A, R*((wins M W).card:ℝ) ≤ (U M).card/100) :
    ((A.biUnion (wins M)).card:ℝ) ≤ (U M).card/100 := by
  have hc : ((A.biUnion (wins M)).card:ℝ) ≤ ∑ W ∈ A, ((wins M W).card:ℝ) := by
    rw [← Nat.cast_sum]
    exact_mod_cast card_biUnion_le
  apply (mul_le_mul_iff_right₀ hR).mp
  calc
    _ ≤ R * ∑ W ∈ A, ((wins M W).card:ℝ) := mul_le_mul_of_nonneg_left hc hR.le
    _ = ∑ W ∈ A, R*((wins M W).card:ℝ) := mul_sum ..
    _ ≤ ∑ _W ∈ A, ((U M).card:ℝ)/100 := sum_le_sum hw
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right ha (by positivity)

theorem menu : ∃ δ η : ℝ, 0 < δ ∧ 0 < η ∧ ∀ m : ℕ, ∃ M ≥ max 1 m,
    ∀ A ⊆ V M, (A.card:ℝ) ≤ Real.exp ((rate+δ)*k M) →
      (((U M).filter fun Y => ∃ W ∈ A, win M Y W).card:ℝ) ≤ (1-η)*(U M).card := by
  obtain ⟨δ,hδ,N,hN⟩ := small_tail
  refine ⟨δ,1/100,hδ,by norm_num,?_⟩
  intro m
  let M := max (max 4000000 N) m
  have hM : 4000000 ≤ M := le_trans (le_max_left ..) (le_max_left ..)
  have hNM : N ≤ M := le_trans (le_max_right ..) (le_max_left ..)
  have hm : m ≤ M := le_max_right ..
  refine ⟨M, by omega, ?_⟩
  intro A ha hs
  let B := A.filter (small M)
  have hb : (B.card:ℝ) ≤ Real.exp ((rate+δ)*k M) :=
    le_trans (by exact_mod_cast card_filter_le A (small M)) hs
  have hsmall := union_bound (Real.exp_pos _) hb (fun W hW => hN M hNM W (mem_filter.mp hW).2)
  have hlarge := Lower.large_bound hM
  let C := (U M).filter fun Y => ∃ W ∈ A, win M Y W
  have hsub : C ⊆ B.biUnion (wins M) ∪ Lower.largeWins M := by
    intro Y hY
    obtain ⟨hy,W,hw,hwin⟩ := mem_filter.mp hY
    by_cases hx : small M W
    · exact mem_union.mpr (Or.inl (mem_biUnion.mpr
        ⟨W,mem_filter.mpr ⟨hw,hx⟩,mem_filter.mpr ⟨hy,hwin⟩⟩))
    · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hy,W,ha hw,hx,hwin⟩))
  have hh : (C.card:ℝ) ≤ ((B.biUnion (wins M)).card:ℝ) + (Lower.largeWins M).card := by
    exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
  change (C.card:ℝ) ≤ _
  linarith only [hh, hsmall, hlarge]

end LibraryBound
end

theorem Conjectures.TriangleLogSaving.Wmd2 : (open scoped Classical in
let t : ℝ := 9/20
let I := t*Real.log (3*t)+(1-t)*Real.log (3*(1-t)/2)
∃ δ η : ℝ, 0 < δ ∧ 0 < η ∧ ∀ m : ℕ, ∃ M ≥ max 1 m,
let H : ℕ := 2^M
let G := Finset.range H
let D := (Finset.range M).image (fun i => 2^i : ℕ → ℕ)
let T := fun X : Finset ℕ => (X.biUnion fun x => D.image (fun d => x+d)) ∩ G
let k := H/M
let U := G.powersetCard k
let V := G.powerset.filter fun W => 3*W.card ≤ H
let win := fun (Y W : Finset ℕ) => 9*k ≤ 20*(Y.filter fun x => T {x} ⊆ W).card
∀ A ⊆ V, (A.card:ℝ) ≤ Real.exp ((I+δ)*k) →
 ((U.filter fun Y => ∃ W ∈ A, win Y W).card:ℝ) ≤ (1-η)*U.card) := by
  exact LibraryBound.menu
