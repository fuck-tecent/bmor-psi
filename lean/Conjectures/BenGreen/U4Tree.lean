import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finiteness
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.Data.Fintype.Pi
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset
open scoped Classical BigOperators NNRat
namespace SparseTrees
noncomputable section
variable {p n k : ℕ}
abbrev V (p n : ℕ) := Fin n → ZMod p
abbrev Bits (k : ℕ) := Fin k → Bool
abbrev Label (p k : ℕ) := (i : Fin k) → Bits (i.val+1) → ZMod p

def pref {α : Type} (r : ℕ) (x y : Fin k → α) := ∀ i : Fin k, i.val < r → x i = y i

lemma succ_pref {α : Type} (i : Fin k) (x y : Fin k → α) :
    pref (i.val+1) x y ↔ pref i.val x y ∧ x i = y i := by
  constructor
  · intro h
    exact ⟨fun j hj => h j (by omega),h i (by omega)⟩
  · rintro ⟨h,he⟩ j hj
    by_cases hji : j = i
    · rwa [hji]
    · exact h j (by omega)

def branch (E : Finset (V p k)) :=
  ∀ (i : Fin k) (x : V p k), x ∈ E →
    2 ≤ ((E.filter fun y => ∀ j : Fin k, j < i → x j = y j).image fun y => y i).card

lemma children {E : Finset (V p k)} (h : branch E) (i : Fin k) :
    ∃ f : V p k → Bool → V p k, ∀ x ∈ E,
      (∀ a, f x a ∈ E ∧ pref i.val x (f x a)) ∧
      Function.Injective (fun a => f x a i) := by
  have hh (x : V p k) : ∃ g : Bool → V p k, x ∈ E →
      (∀ a, g a ∈ E ∧ pref i.val x (g a)) ∧ Function.Injective (fun a => g a i) := by
    by_cases hx : x ∈ E
    · obtain ⟨a,ha,b,hb,hn⟩ := one_lt_card.mp (h i x hx)
      obtain ⟨y,hy,rfl⟩ := mem_image.mp ha
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hb
      refine ⟨fun t => if t then y else z,fun _ => ⟨?_,?_⟩⟩
      · rintro (_ | _)
        · obtain ⟨h1,h2⟩ := mem_filter.mp hz
          exact ⟨h1,h2⟩
        · obtain ⟨h1,h2⟩ := mem_filter.mp hy
          exact ⟨h1,h2⟩
      · rintro (_ | _) (_ | _) he
        · rfl
        · exact (hn he.symm).elim
        · exact (hn he).elim
        · rfl
    · exact ⟨fun _ => x,fun he => (hx he).elim⟩
  exact Classical.axiomOfChoice hh

lemma build {E : Finset (V p k)} (hne : E.Nonempty) (h : branch E) (r : ℕ) (hr : r ≤ k) :
    ∃ g : Bits k → V p k, (∀ x, g x ∈ E) ∧
      (∀ x y, pref r x y → g x = g y) ∧
      ∀ s ≤ r, ∀ x y, pref s (g x) (g y) ↔ pref s x y := by
  induction r with
  | zero =>
    obtain ⟨z,hz⟩ := hne
    refine ⟨fun _ => z,fun _ => hz,fun _ _ _ => rfl,?_⟩
    intro s hs x y
    simp [show s = 0 by omega,pref]
  | succ r ih =>
    let i : Fin k := ⟨r,hr⟩
    obtain ⟨g,hg,he,hp⟩ := ih (by omega)
    obtain ⟨f,hf⟩ := children h i
    let G (x : Bits k) := f (g x) (x i)
    have hg' (x : Bits k) : G x ∈ E ∧ pref r (g x) (G x) := (hf _ (hg x)).1 _
    have hs (s : ℕ) (hs : s ≤ r) (x y) : pref s (G x) (G y) ↔ pref s x y := by
      rw [← hp s hs x y]
      constructor <;> intro h j hj
      · rw [(hg' x).2 j (by omega),(hg' y).2 j (by omega)]
        exact h j hj
      · rw [← (hg' x).2 j (by omega),← (hg' y).2 j (by omega)]
        exact h j hj
    refine ⟨G,fun x => (hg' x).1,?_,?_⟩
    · intro x y hxy
      obtain ⟨hp',hi⟩ := (succ_pref i x y).mp hxy
      unfold G
      rw [he x y hp',hi]
    · intro s hsr x y
      by_cases hle : s ≤ r
      · exact hs s hle x y
      rw [show s = i.val+1 by change s = r+1; omega,succ_pref,succ_pref,hs _ le_rfl]
      refine and_congr_right fun ht => ?_
      unfold G
      rw [← he x y ht]
      exact (hf _ (hg x)).2.eq_iff

def trim (i : Fin k) (b : Bits k) : Bits (i.val+1) := fun j => b ⟨j.val,by omega⟩

def leaf (T : Label p k) (b : Bits k) : V p k := fun i => T i (trim i b)

lemma prune {E : Finset (V p k)} (hne : E.Nonempty) (h : branch E) :
    ∃ T : Label p k, Function.Injective (leaf T) ∧ ∀ b, leaf T b ∈ E := by
  obtain ⟨g,hg,_,hp⟩ := build hne h k le_rfl
  let ext (i : Fin k) (c : Bits (i.val+1)) : Bits k :=
    fun j => if hj : j.val < i.val+1 then c ⟨j.val,hj⟩ else false
  let T : Label p k := fun i c => g (ext i c) i
  have he : leaf T = g := by
    funext b i
    refine (hp (i.val+1) i.isLt _ b).mpr (show pref (i.val+1) (ext i (trim i b)) b from ?_) i (Nat.lt_succ_self _)
    intro j hj
    simp only [ext,dite_eq_left hj,trim]
  refine ⟨T,?_,?_⟩
  · rw [he]
    intro x y hxy
    exact funext fun i => (hp k le_rfl x y).mp (by rw [hxy]; exact fun _ _ => rfl) i i.isLt
  · rwa [he]

variable [Fact p.Prime]

lemma label_count (p k : ℕ) [Fact p.Prime] :
    Fintype.card (Label p k) ≤ p^(2*2^k) := by
  have he : (∑ i : Fin k, 2^(i.val+1)) ≤ 2*2^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc,Fin.val_last,pow_succ]
      simp only [pow_succ] at ih
      omega
  unfold Label
  rw [Fintype.card_pi]
  simp only [Bits,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,ZMod.card,prod_pow_eq_pow_sum]
  exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos he

local instance linearFinite : Fintype (V p k →ₗ[ZMod p] V p n) :=
  Fintype.ofInjective (fun L : V p k →ₗ[ZMod p] V p n => ⇑L) DFunLike.coe_injective

abbrev Code (p n k : ℕ) [Fact p.Prime] :=
  V p n × (V p k →ₗ[ZMod p] V p n) × Label p k

def embed (q : Code p n k) (b : Bits k) : V p n := q.1 + q.2.1 (leaf q.2.2 b)

lemma code_count (p n k : ℕ) [Fact p.Prime] :
    Fintype.card (Code p n k) ≤ p^(n + k*n + 2*2^k) := by
  unfold Code
  rw [Fintype.card_prod,Fintype.card_prod,Module.card_eq_pow_finrank (K := ZMod p)
    (V := V p k →ₗ[ZMod p] V p n),Module.finrank_linearMap]
  simp only [V,Module.finrank_pi,Fintype.card_fin,Fintype.card_fun,ZMod.card,pow_add,mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (label_count _ _))

section Sampling
variable {X C : Type} [Fintype X] [DecidableEq X] [Fintype C] [Nonempty C]

def sample (A : Finset C) (w : X → C) := univ.filter fun x => w x ∈ A
def rate (A : Finset C) : ℝ := A.card / (Fintype.card C:ℝ)

def ind (S D : Finset X) : ℝ := if S ⊆ D then 1 else 0

omit [Fintype X] in
lemma ind_nn (S D : Finset X) : 0 ≤ ind S D := by unfold ind; split <;> norm_num
omit [Fintype X] in
lemma ind_le (S D : Finset X) : ind S D ≤ 1 := by unfold ind; split <;> norm_num

lemma included (A : Finset C) (S : Finset X) :
    (𝔼 w, ind S (sample A w)) = (rate A)^S.card := by
  let f (x : X) (c : C) : ℝ := if x ∈ S then (if c ∈ A then 1 else 0) else 1
  have he (w : X → C) : ind S (sample A w) = ∏ x, f x (w x) := by
    unfold ind
    split
    · rename_i h
      symm
      apply prod_eq_one
      intro x _
      by_cases hx : x ∈ S
      · simp [f,hx,(mem_filter.mp (h hx)).2]
      · simp [f,hx]
    · rename_i h
      obtain ⟨x,hx,hy⟩ := not_subset.mp h
      simp only [sample,mem_filter,mem_univ,true_and] at hy
      exact (prod_eq_zero (mem_univ x) (by simp [f,hx,hy] : f x (w x) = 0)).symm
  have ht (x : X) : (∑ c, f x c) / (Fintype.card C:ℝ) = if x ∈ S then rate A else 1 := by
    by_cases hx : x ∈ S
    · simp only [f,hx,ite_true,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,
        nsmul_eq_mul,mul_one,rate]
    · simp [f,hx,Fintype.card_ne_zero]
  rw [Fintype.expect_eq_sum_div_card]
  simp only [he,← Fintype.prod_sum f,Fintype.card_fun,Nat.cast_pow]
  rw [show (Fintype.card C:ℝ)^Fintype.card X = ∏ _x : X, (Fintype.card C:ℝ) by simp,
    ← prod_div_distrib]
  simp only [ht]
  rw [← prod_filter,filter_mem_eq_inter,univ_inter,prod_const]

def both (A : Finset C) : Finset (C × C) := A ×ˢ univ ∪ univ ×ˢ A

def drawn (A : Finset C) (w : (X → C) × (X → C)) := sample A w.1 ∪ sample A w.2

lemma included_pair (A : Finset C) (S : Finset X) :
    (𝔼 w, ind S (drawn A w)) ≤ (2 * rate A)^S.card := by
  let e := Equiv.arrowProdEquivProdArrow X (fun _ => C) (fun _ => C)
  have h : rate (both A) ≤ 2 * rate A := by
    have hc : (0:ℝ) < Fintype.card C := by positivity
    unfold rate both
    rw [Fintype.card_prod,Nat.cast_mul,← mul_div_assoc,div_le_div_iff₀ (by positivity) hc]
    have hle := card_union_le (A ×ˢ (univ : Finset C)) ((univ : Finset C) ×ˢ A)
    simp only [card_product,card_univ] at hle
    have hle' := Nat.cast_le (α:=ℝ) |>.mpr hle
    simp only [Nat.cast_add,Nat.cast_mul] at hle'
    nlinarith only [mul_le_mul_of_nonneg_right hle' hc.le]
  rw [← Fintype.expect_bijective e e.bijective (fun u => ind S (sample (both A) u))
    (fun w => ind S (drawn A w)) (by
      intro u
      congr 1
      ext x
      simp [drawn,sample,both,e,Equiv.arrowProdEquivProdArrow])]
  rw [included]
  exact pow_le_pow_left₀ (by unfold rate; positivity) h _

lemma size_mean (A : Finset C) :
    (𝔼 w : (X → C) × (X → C), ((drawn A w).card:ℝ)) ≤ Fintype.card X * (2 * rate A) := by
  have he (D : Finset X) : (D.card:ℝ) = ∑ x, ind {x} D := by
    simp only [ind,singleton_subset_iff,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,
      nsmul_eq_mul,mul_one]
  simp_rw [he]
  rw [expect_sum_comm]
  refine (sum_le_sum fun x _ => included_pair A {x}).trans ?_
  simp

end Sampling

section Variance
variable {X C : Type} [AddCommGroup X] [Fintype X] [DecidableEq X] [Fintype C] [Nonempty C]

def pair (v x : X) := ({x,x-v} : Finset X)
def pop (D : Finset X) (v : X) : ℝ := (D.filter fun x => x-v ∈ D).card
def prob (A : Finset C) (v : X) := if v = 0 then rate A else (rate A)^2

omit [Fintype X] [Nonempty C] in
lemma pair_prob (A : Finset C) (v x : X) : rate A ^ (pair v x).card = prob A v := by
  by_cases h : v = 0
  · simp [prob,pair,h]
  · have he : x ≠ x-v := fun he => h (sub_eq_self.mp he.symm)
    simp [prob,pair,h,he]

omit [Fintype X] in
lemma overlaps (v x y : X) (h : y ∉ ({x,x+v,x-v} : Finset X)) :
    Disjoint (pair v x) (pair v y) := by
  rw [Finset.disjoint_left]
  simp only [pair,mem_insert,mem_singleton] at *
  rintro t (rfl|rfl) (he|he)
  · exact h (Or.inl he.symm)
  · exact h (Or.inr (Or.inl (eq_sub_iff_add_eq.mp he).symm))
  · exact h (Or.inr (Or.inr he.symm))
  · exact h (Or.inl (sub_left_inj.mp he).symm)

lemma pop_sum (D : Finset X) (v : X) : pop D v = ∑ x, ind (pair v x) D := by
  have he : (univ.filter fun x => pair v x ⊆ D) = D.filter fun x => x-v ∈ D := by
    ext x
    rw [mem_filter,mem_filter]
    simp [pair,insert_subset_iff]
  simp only [ind,← sum_filter,he,sum_const,nsmul_eq_mul,mul_one,pop]

lemma pair_second (A : Finset C) (v x y : X) :
    (𝔼 w, ind (pair v x) (sample A w) * ind (pair v y) (sample A w)) ≤
      (prob A v)^2 + if y ∈ ({x,x+v,x-v} : Finset X) then 1 else 0 := by
  split
  · have he : (𝔼 w, ind (pair v x) (sample A w) * ind (pair v y) (sample A w)) ≤
        𝔼 _w : X → C, (1:ℝ) := by
      refine expect_le_expect fun w _ => ?_
      exact (mul_le_mul_of_nonneg_right (ind_le _ _) (ind_nn _ _)).trans (by rw [one_mul]; exact ind_le _ _)
    rw [Fintype.expect_const] at he
    exact he.trans (le_add_of_nonneg_left (sq_nonneg _))
  · rename_i h
    have he (D : Finset X) : ind (pair v x) D * ind (pair v y) D =
        ind (pair v x ∪ pair v y) D := by
      unfold ind
      simp only [union_subset_iff]
      by_cases hx : pair v x ⊆ D <;> simp [hx]
    simp_rw [he]
    rw [included,card_union_of_disjoint (overlaps v x y h),pow_add,pair_prob,pair_prob,sq,add_zero]

lemma variance (A : Finset C) (v : X) :
    (𝔼 w, (pop (sample A w) v - Fintype.card X * prob A v)^2) ≤ 3 * Fintype.card X := by
  let N := (Fintype.card X:ℝ)
  let μ := prob A v
  have hm : (𝔼 w, pop (sample A w) v) = N * μ := by
    simp_rw [pop_sum]
    rw [expect_sum_comm]
    simp only [included,pair_prob,sum_const,card_univ,nsmul_eq_mul]
    rfl
  have hs : (𝔼 w, pop (sample A w) v ^ 2) ≤ N * (N * μ^2 + 3) := by
    simp only [pop_sum,sq,sum_mul]
    simp only [mul_sum]
    rw [expect_sum_comm]
    calc
      _ ≤ ∑ _x : X, (N * (μ*μ) + 3) := by
        refine sum_le_sum fun x _ => ?_
        rw [expect_sum_comm]
        refine (sum_le_sum (s:=univ) fun y _ => pair_second A v x y).trans ?_
        rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← sum_filter,filter_mem_eq_inter,
          univ_inter,sum_const,nsmul_eq_mul,mul_one,sq]
        have hc : ({x,x+v,x-v} : Finset X).card ≤ 3 := by
          have h1 := card_insert_le x ({x+v,x-v} : Finset X)
          have h2 := card_insert_le (x+v) ({x-v} : Finset X)
          rw [card_singleton] at h2
          omega
        exact add_le_add le_rfl (by exact_mod_cast hc)
      _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]
  simp only [sub_sq,expect_add_distrib,expect_sub_distrib,← expect_mul,← mul_expect,
    Fintype.expect_const,hm]
  change _ ≤ 3 * N
  unfold N μ at hs ⊢
  linarith only [hs]

end Variance

section Deviations
variable {X C : Type} [AddCommGroup X] [Fintype X] [DecidableEq X] [Fintype C] [Nonempty C]

def deviation (A : Finset C) (w : (X → C) × (X → C)) (v : X) : ℝ :=
  (pop (sample A w.1) v - Fintype.card X * prob A v)^2 *
    (pop (sample A w.2) v - Fintype.card X * prob A v)^2 /
      ((Fintype.card X:ℝ) * (rate A)^2/4)^4

omit [Nonempty C] in
lemma dev_nn (A : Finset C) (w : (X → C) × (X → C)) (v : X) :
    0 ≤ deviation A w v := by unfold deviation; positivity

lemma dev_mean (A : Finset C) (hA : 0 < rate A)
    (hN : 20000 ≤ (Fintype.card X:ℝ) * rate A ^ 8) :
    (𝔼 w : (X → C) × (X → C), ∑ v : X, deviation A w v) ≤ 1/8 := by
  let N := (Fintype.card X:ℝ)
  have hn : 0 < N := by unfold N; positivity
  have hv (v : X) : (𝔼 w, deviation A w v) ≤ (3*N)^2 / (N * (rate A)^2/4)^4 := by
    let f (z : X → C) := (pop (sample A z) v - N * prob A v)^2
    change (𝔼 w : (X → C) × (X → C), f w.1 * f w.2 / (N * (rate A)^2/4)^4) ≤ _
    rw [← expect_div,← univ_product_univ,expect_product]
    simp only [← mul_expect,← expect_mul,← sq]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀
      (expect_nonneg fun _ _ => sq_nonneg _) (variance A v) 2) (by positivity)
  rw [expect_sum_comm]
  refine (sum_le_sum fun v _ => hv v).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul]
  change N * _ ≤ _
  change 20000 ≤ N * rate A ^ 8 at hN
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left hN (by positivity : 0 ≤ N^3),
    show (0:ℝ) ≤ N^3 by positivity]

end Deviations

section Good
variable {X C : Type} [AddCommGroup X] [Fintype X] [DecidableEq X] [Fintype C]

omit [Fintype X] in
lemma pop_mono {D E : Finset X} (h : D ⊆ E) (v : X) : pop D v ≤ pop E v := by
  apply Nat.cast_le.mpr
  apply card_le_card
  intro x hx
  obtain ⟨h1,h2⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨h h1,h h2⟩

lemma dev_good (A : Finset C) (hA : 0 < rate A) (hB : rate A ≤ 1)
    (w : (X → C) × (X → C)) (v : X) (hv : deviation A w v < 1) :
    3/4 * Fintype.card X * prob A v ≤ pop (drawn A w) v := by
  let N := (Fintype.card X:ℝ)
  let t := N * rate A ^ 2 / 4
  have hn : 0 < N := by unfold N; positivity
  have ht : 0 < t := by unfold t; positivity
  have hpr : rate A ^ 2 ≤ prob A v := by
    unfold prob
    split
    · nlinarith
    · exact le_rfl
  by_contra! hb
  have hl (z : X → C) (hz : sample A z ⊆ drawn A w) :
      t^2 ≤ (pop (sample A z) v - N * prob A v)^2 := by
    have he : t ≤ -(pop (sample A z) v - N * prob A v) := by
      change 3/4 * N * prob A v > pop (drawn A w) v at hb
      unfold t
      linarith only [mul_le_mul_of_nonneg_left hpr hn.le,hb,pop_mono hz v]
    simpa only [neg_sq] using pow_le_pow_left₀ ht.le he 2
  have hh := mul_le_mul (hl w.1 subset_union_left) (hl w.2 subset_union_right)
    (sq_nonneg _) (sq_nonneg _)
  have h4 : t^2*t^2 = t^4 := by ring
  rw [h4] at hh
  exact hv.not_ge ((one_le_div (pow_pos ht 4)).mpr hh)

end Good

def eventCount (D : Finset (V p n)) (k : ℕ) : ℝ :=
  ∑ q : Code p n k, if Function.Injective (embed q) then ind (univ.image (embed q)) D else 0

def trees (D : Finset (V p n)) : ℝ :=
  ∑ k ∈ (range (n+1)).filter (fun k => n ≤ 2*k), eventCount D k

lemma event_nn (D : Finset (V p n)) (k : ℕ) : 0 ≤ eventCount D k := by
  refine sum_nonneg fun q _ => ?_
  split
  · exact ind_nn _ _
  · exact le_rfl

lemma trees_nn (D : Finset (V p n)) : 0 ≤ trees D :=
  sum_nonneg fun _ _ => event_nn _ _

lemma no_branch (D : Finset (V p n)) (hd : trees D < 1)
    (k : ℕ) (hk : n ≤ 2*k) (a : V p n) (L : V p k →ₗ[ZMod p] V p n)
    (hl : Function.Injective L) (E : Finset (V p k)) (hne : E.Nonempty)
    (h : ∀ x ∈ E, a + L x ∈ D) : ¬ branch E := by
  intro hb
  have hkn : k ≤ n := by
    simpa only [V,Module.finrank_pi,Fintype.card_fin] using
      LinearMap.finrank_le_finrank_of_injective hl
  obtain ⟨T,ht,he⟩ := prune hne hb
  let q : Code p n k := (a,L,T)
  have hinj : Function.Injective (embed q) :=
    fun _ _ h => ht (hl (add_left_cancel h))
  have hsub : univ.image (embed q) ⊆ D := by
    intro x hx
    obtain ⟨b,_,rfl⟩ := mem_image.mp hx
    exact h _ (he b)
  apply hd.not_ge
  refine le_trans (b := eventCount D k) ?_
    (single_le_sum (fun i _ => event_nn D i) (mem_filter.mpr ⟨mem_range.mpr (by omega),hk⟩))
  unfold eventCount
  refine le_trans ?_ (single_le_sum (f := fun q : Code p n k =>
    if Function.Injective (embed q) then ind (univ.image (embed q)) D else 0)
    (fun q _ => by split; exact ind_nn _ _; exact le_rfl) (mem_univ q))
  rw [ite_eq_left hinj,ind,ite_eq_left hsub]

lemma code_exp (h : 32 ≤ n) (hk : n ≤ 2*k) (hkn : k ≤ n) :
    n + k*n + 2*2^k + 2*n ≤ 4*2^k := by
  have aux (t : ℕ) (ht : 16 ≤ t) : 4*t^2 + 6*t ≤ 2^t := by
    induction t,ht using Nat.le_induction with
    | base => norm_num
    | succ t ht ih =>
      rw [pow_succ 2 t]
      nlinarith
  have hx := aux k (by omega)
  nlinarith [Nat.mul_le_mul hkn (le_refl n),Nat.mul_le_mul hk hk]

variable {C : Type} [Fintype C] [Nonempty C]

set_option maxHeartbeats 300000 in
lemma tree_mean (hp : 5 ≤ p) (hn : 32 ≤ n) (A : Finset C)
    (ha : 2 * rate A ≤ 1/(p:ℝ)^4) :
    (𝔼 w : (V p n → C) × (V p n → C), trees (drawn A w)) ≤ 1/8 := by
  let X := V p n
  let K := (range (n+1)).filter (fun k => n ≤ 2*k)
  have hp0 : (0:ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hp1 : (1:ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
  have hu (k : ℕ) (q : Code p n k) :
      (𝔼 w, if Function.Injective (embed q) then
        ind (univ.image (embed q)) (drawn A w) else 0) ≤ 1/(p:ℝ)^(4*2^k) := by
    by_cases h : Function.Injective (embed q)
    · simp only [h,ite_true]
      refine (included_pair A (univ.image (embed q))).trans ?_
      rw [card_image_of_injective _ h,card_univ,show Fintype.card (Bits k) = 2^k by
        simp [Bits],pow_mul,← show (1:ℝ)^(2^k) = 1 by simp,← div_pow]
      exact pow_le_pow_left₀ (by unfold rate; positivity) ha _
    · simp only [h,ite_false,Fintype.expect_const]
      positivity
  have hv (k : ℕ) (hk : k ∈ K) :
      (𝔼 w : (X → C) × (X → C), eventCount (drawn A w) k) ≤ 1/(p:ℝ)^(2*n) := by
    unfold eventCount
    rw [expect_sum_comm]
    refine (sum_le_sum fun q _ => hu k q).trans ?_
    rw [sum_const,card_univ,nsmul_eq_mul,← mul_div_assoc,mul_one,div_le_div_iff₀
      (by positivity) (by positivity),one_mul]
    have he : (Fintype.card (Code p n k):ℝ) ≤ (p:ℝ)^(n + k*n + 2*2^k) := by
      exact_mod_cast code_count p n k
    refine (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ (p:ℝ)^(2*n))).trans ?_
    rw [← pow_add]
    obtain ⟨hr,hl⟩ := mem_filter.mp hk
    exact pow_le_pow_right₀ hp1 (code_exp hn hl (Nat.le_of_lt_succ (mem_range.mp hr)))
  unfold trees
  rw [expect_sum_comm]
  refine (sum_le_sum hv).trans ?_
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity)
    (by norm_num),one_mul,Nat.mul_comm 2 n,pow_mul,sq]
  have hK : (K.card:ℝ) ≤ (p:ℝ)^n := by
    have h1 : K.card ≤ n+1 := by simpa only [card_range] using card_le_card (show K ⊆ range (n+1) from filter_subset _ _)
    have h2 : n+1 ≤ p^n := Nat.succ_le_of_lt <| (Nat.lt_two_pow_self (n:=n)).trans_le
      (Nat.pow_le_pow_left (by omega : 2 ≤ p) n)
    exact_mod_cast h1.trans h2
  have hh : (8:ℝ) ≤ (p:ℝ)^n := by
    calc
      _ ≤ (5:ℝ)^2 := by norm_num
      _ ≤ (p:ℝ)^2 := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hp) _
      _ ≤ _ := pow_le_pow_right₀ hp1 (by omega)
  exact mul_le_mul hK hh (by norm_num) (by positivity)

lemma good_sample (hp : 5 ≤ p) (hn : 32 ≤ n) (A : Finset C)
    (ha : 2 * rate A ≤ 1/(p:ℝ)^4) (hA : 0 < rate A)
    (hN : 20000 ≤ (Fintype.card (V p n):ℝ) * rate A ^ 8) :
    ∃ D : Finset (V p n),
      (D.card:ℝ) ≤ 3 * rate A * Fintype.card (V p n) ∧
      (∀ v, 3/4 * Fintype.card (V p n) * prob A v ≤ pop D v) ∧ trees D < 1 := by
  let N := (Fintype.card (V p n):ℝ)
  let W := (V p n → C) × (V p n → C)
  let t := 3 * rate A * N
  have ht : 0 < t := by unfold t N; positivity
  let f (w : W) := ((drawn A w).card:ℝ)/t + (∑ v, deviation A w v) + trees (drawn A w)
  have hsz : (𝔼 w : W, ((drawn A w).card:ℝ)/t) ≤ 2/3 := by
    rw [← expect_div,div_le_iff₀ ht]
    exact (size_mean (X:=V p n) A).trans (le_of_eq (by unfold t N; ring))
  have he : (𝔼 w : W, f w) < 𝔼 _w : W, (1:ℝ) := by
    unfold f
    rw [expect_add_distrib,expect_add_distrib,Fintype.expect_const]
    exact lt_of_le_of_lt (add_le_add (add_le_add hsz (dev_mean (X:=V p n) A hA hN))
      (tree_mean hp hn A ha)) (by norm_num)
  obtain ⟨w,_,hw⟩ := exists_lt_of_expect_lt_expect he
  unfold f at hw
  have h1 : 0 ≤ ((drawn A w).card:ℝ)/t := by positivity
  have h2 : 0 ≤ ∑ v, deviation A w v := sum_nonneg fun v _ => dev_nn _ _ v
  have h3 := trees_nn (drawn A w)
  refine ⟨drawn A w,?_,?_,by linarith only [hw,h1,h2]⟩
  · exact (div_le_one ht).mp (by linarith only [hw,h2,h3])
  · intro v
    have hB : rate A ≤ 1 := by
      unfold rate
      rw [div_le_one (by positivity)]
      exact_mod_cast card_le_univ A
    refine dev_good A hA hB w v ?_
    exact lt_of_le_of_lt (single_le_sum (f := deviation A w) (fun v _ => dev_nn _ _ v)
      (mem_univ v)) (by linarith only [hw,h1,h3])

end
end SparseTrees
open SparseTrees

theorem Conjectures.BenGreen.U4Tree : (
by
  classical
  exact
    ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
    ∀ n₀ : ℕ, ∃ n : ℕ, n₀ ≤ n ∧
    let V := Fin n → ZMod p
    let N := (p : ℝ)^n
    let α := ((p : ℝ)^5)⁻¹
    let pop := fun (D : Finset V) (v : V) => ((D.filter (fun x => x - v ∈ D)).card : ℝ)
    ∃ D : Finset V, α*N/2 ≤ D.card ∧ (D.card : ℝ) ≤ 2*α*N ∧
    (∀ v, α^2*N/5 ≤ pop D v) ∧
    ∀ k : ℕ, n ≤ 2*k →
    let Y := Fin k → ZMod p
    ∀ (a : V) (L : Y →ₗ[ZMod p] V), Function.Injective L →
    ∀ E : Finset Y, E.Nonempty → (∀ x ∈ E, a + L x ∈ D) →
    ∃ (i : Fin k) (x : Y), x ∈ E ∧
     ((E.filter (fun y => ∀ j : Fin k, j < i → x j = y j)).image (fun y => y i)).card < 2) := by
  intro p _ hp n₀
  let C := Fin 3 × V p 5
  let A : Finset C := {(0,0),(1,0)}
  have hp5 : (5:ℝ) ≤ p := by exact_mod_cast hp
  have hp1 : (1:ℝ) < p := by linarith
  have hp0 : (0:ℝ) < p := by linarith
  let α := ((p:ℝ)^5)⁻¹
  have ha : 0 < α := by unfold α; positivity
  have hab : α ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hp1.le)
  have he : rate A = 2/3 * α := by
    rw [rate,show A.card = 2 by
      unfold A
      apply card_pair
      exact fun h => (show (0:Fin 3) ≠ 1 by decide) (congrArg Prod.fst h)]
    simp only [C,V,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,ZMod.card,
      Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,α]
    field_simp
  have hA : 0 < rate A := by rw [he]; positivity
  have hsmall : 2*rate A ≤ 1/(p:ℝ)^4 := by
    rw [he]
    unfold α
    field_simp
    linarith
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (20000/(rate A)^8) hp1
  let n := n₀ + m + 32
  have hc : (Fintype.card (V p n):ℝ) = (p:ℝ)^n := by simp [V,ZMod.card]
  have hn : 20000 ≤ (Fintype.card (V p n):ℝ)*(rate A)^8 := by
    rw [hc,← div_le_iff₀ (by positivity)]
    exact hm.le.trans (pow_le_pow_right₀ hp1.le (by unfold n; omega))
  obtain ⟨D,hd,hv,ht⟩ := good_sample hp (by unfold n; omega) A hsmall hA hn
  refine ⟨n,by unfold n; omega,?_⟩
  intro Y N a pop'
  refine ⟨D,?_,?_,?_,?_⟩
  · have h := hv 0
    rw [hc,prob,ite_eq_left rfl,he] at h
    simp only [pop,sub_zero,filter_mem_eq_inter,inter_self] at h
    change α * (p:ℝ)^n / 2 ≤ D.card
    linarith only [h]
  · rw [he,hc] at hd
    change (D.card:ℝ) ≤ 2 * α * (p:ℝ)^n
    linarith only [hd]
  · intro v
    refine le_trans ?_ (hv v)
    rw [hc,prob,he]
    change α^2 * (p:ℝ)^n / 5 ≤ _
    split
    · nlinarith only [mul_le_mul_of_nonneg_right (show α^2 ≤ α by nlinarith)
        (by positivity : (0:ℝ) ≤ (p:ℝ)^n),show (0:ℝ) ≤ α*(p:ℝ)^n by positivity]
    · nlinarith only [show (0:ℝ) ≤ α^2 * (p:ℝ)^n by positivity]
  · intro k hk Y' b L hl E hne hE
    by_contra! hbad
    exact no_branch D ht k hk b L hl E hne hE hbad
