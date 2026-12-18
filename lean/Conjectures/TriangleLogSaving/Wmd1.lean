import Mathlib

/-!
## Capture with limited revelation

In the full information strategy, apply the translations only to the observed
points in the final 46 percent of the interval. Concentration of the number of
uncovered positions follows from negative correlation for disjoint preimages.

For the obstruction, let E be the set of points covered by a fixed reply W.
Except at the right endpoint, E+1 is contained in W. A two-step walk from
a covered point either goes through W outside E+1 or gives another hit on W.
The two blocks of exponents give distinct sums. Their averaged second moments
and the capacity deficit bound both the observed and the unseen contributions.
The resulting necessary observation fraction is at least 1751/10000.
-/

/-!
Sampling with limited revelation in the dyadic translation problem.
-/
noncomputable section
namespace WMD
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
def win (M : ℕ) (Y W : Finset ℕ) : Prop :=
  9*k M ≤ 20*(Y.filter fun x => T M {x} ⊆ W).card
def pairs (M l : ℕ) :=
  (U M).biUnion fun Y => (Y.powersetCard l).image fun X => (Y,X)
def ok (θ : ℝ) := ∀ ε : ℝ, 0 < ε → ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ M : ℕ, m₀ ≤ M →
  ∃ f : Finset ℕ → Finset ℕ, (∀ X, f X ∈ V M) ∧
    (1-ε)*(pairs M ⌊θ*k M⌋₊).card <
      (((pairs M ⌊θ*k M⌋₊).filter fun z => win M z.1 (f z.2)).card:ℝ)

def E (M : ℕ) (W : Finset ℕ) := (G M).filter fun x => T M {x} ⊆ W

end WMD
end

noncomputable section
namespace WMD.Up
open Finset
open scoped Classical

lemma choose_step {n : ℕ} (hn : 0 < n) (k : ℕ) :
    (n-1).choose k * n = n.choose k * (n-k) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact Nat.choose_mul_succ_eq a k

lemma choose_corr {m n b k : ℕ} (hm : m ≤ n) (hb : b ≤ m) :
    (m-b).choose k * n.choose k ≤ m.choose k * (n-b).choose k := by
  induction b with
  | zero => simp
  | succ b ih =>
    by_cases hk : m - (b+1) < k
    · rw [Nat.choose_eq_zero_of_lt hk,zero_mul]; exact Nat.zero_le _
    have h₁ := choose_step (n := m-b) (by omega) k
    have h₂ := choose_step (n := n-b) (by omega) k
    have h₃ : (m-b-k)*(n-b) ≤ (m-b)*(n-b-k) := by
      have h₄ := Nat.mul_le_mul_left k (show m-b ≤ n-b by omega)
      have h₅ : (m-b-k)* (n-b) + k*(n-b) = (m-b)*(n-b) := by
        rw [← add_mul,Nat.sub_add_cancel (by omega)]
      have h₆ : (m-b)*(n-b-k)+k*(m-b) = (m-b)*(n-b) := by
        rw [mul_comm k,← mul_add,Nat.sub_add_cancel (by omega)]
      omega
    rw [← Nat.sub_sub, ← Nat.sub_sub]
    apply Nat.le_of_mul_le_mul_right _
      (show 0 < (m-b)*(n-b) from Nat.mul_pos (by omega) (by omega))
    calc
      _ = ((m-b-1).choose k * (m-b)) * n.choose k * (n-b) := by ring
      _ = ((m-b).choose k * n.choose k) * ((m-b-k)*(n-b)) := by rw [h₁]; ring
      _ ≤ (m.choose k * (n-b).choose k) * ((m-b)*(n-b-k)) :=
        Nat.mul_le_mul (ih (by omega)) h₃
      _ = m.choose k * ((n-b).choose k * (n-b-k)) * (m-b) := by ring
      _ = _ := by rw [← h₂]; ring

lemma exp_floor : (3/10 : ℝ) ≤ Real.exp (-(11/10)) := by
  have h := Real.add_one_le_exp (-(1/10))
  rw [show (-(11/10) : ℝ) = -(1/10) + -1 by norm_num, Real.exp_add,
    Real.exp_neg 1, ← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _)]
  linarith [Real.exp_one_lt_three]

lemma factor {n M k : ℕ} (hM : 40 ≤ M) (hN : 40*M ≤ n)
    (hk : M*k ≤ n) {b : ℕ} (hb : b < M) :
    Real.exp (-(11/10/(M:ℝ))) * ((n-b).choose k : ℝ) ≤ ((n-b-1).choose k : ℝ) := by
  have kh : 40*k ≤ n := (Nat.mul_le_mul_right k hM).trans hk
  have hpos : 0 < n-b := by omega
  have e : (((n-b-1).choose k : ℕ) : ℝ) * (↑(n-b : ℕ) : ℝ) =
      ((n-b).choose k : ℝ) * (↑(n-b-k : ℕ) : ℝ) := by
    exact_mod_cast choose_step hpos k
  have hn : (0:ℝ) < ↑(n-b : ℕ) := by exact_mod_cast hpos
  have hm : (0:ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have h₀ : (↑(n-b : ℕ) : ℝ) ≤ ↑(n-b-k : ℕ) * (11/10/(M:ℝ)+1) := by
    have h₂ : 10*(M:ℝ)*k ≤ 11*(↑(n-b-k : ℕ) : ℝ) := by
      exact_mod_cast (show 10*M*k ≤ 11*(n-b-k) by rw [mul_assoc]; omega)
    have he : (↑(n-b : ℕ) : ℝ) = ↑(n-b-k : ℕ) + (k : ℝ) := by
      exact_mod_cast (show n-b = n-b-k+k by omega)
    rw [he]
    field_simp
    linarith
  have h₁ : Real.exp (-(11/10/(M:ℝ))) * (↑(n-b : ℕ) : ℝ) ≤ ↑(n-b-k : ℕ) := by
    rw [Real.exp_neg, inv_mul_eq_div, div_le_iff₀ (Real.exp_pos _)]
    exact h₀.trans (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity))
  apply (mul_le_mul_iff_left₀ hn).mp
  rw [e,mul_right_comm]
  exact (mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg _)).trans_eq (mul_comm _ _)

lemma choose_lower {n M k b : ℕ} (hM : 40 ≤ M) (hN : 40*M ≤ n) (hk : M*k ≤ n)
    (hb : b ≤ M) : (3/10 : ℝ) * n.choose k ≤ ((n-b).choose k : ℝ) := by
  let t := Real.exp (-(11/10/(M:ℝ)))
  have ht : 0 ≤ t := (Real.exp_pos _).le
  have h₁ : t ≤ 1 := Real.exp_le_one_iff.mpr (by exact neg_nonpos.mpr (by positivity))
  have hm : (M:ℝ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
  have he : t^M = Real.exp (-(11/10)) := by
    unfold t
    rw [← Real.exp_nat_mul]
    congr 1
    field_simp
  have hh : (3/10:ℝ) ≤ t^b :=
    exp_floor.trans ((le_of_eq he.symm).trans (pow_le_pow_of_le_one ht h₁ hb))
  refine (mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg _)).trans ?_
  clear hh
  induction b with
  | zero => simp
  | succ b ih =>
    rw [pow_succ',mul_assoc,← Nat.sub_sub]
    exact (mul_le_mul_of_nonneg_left (ih (by omega)) ht).trans
      (factor hM hN hk (by omega))

end WMD.Up
end

noncomputable section
namespace WMD.Up
open Finset
open scoped Classical

variable {S A B I : Finset ℕ} {r : ℕ} {F : ℕ → Finset ℕ}

def miss (A Y : Finset ℕ) : ℝ := if Disjoint Y A then 1 else 0
def mass (S : Finset ℕ) (r : ℕ) (A : Finset ℕ) : ℝ :=
  ((S.card - A.card).choose r : ℝ)
def avg (S : Finset ℕ) (r : ℕ) (A : Finset ℕ) : ℝ :=
  mass S r A / (S.card.choose r : ℝ)
def emptyCount (I : Finset ℕ) (F : ℕ → Finset ℕ) (Y : Finset ℕ) : ℝ :=
  ∑ i ∈ I, miss (F i) Y
def center (S : Finset ℕ) (r : ℕ) (I : Finset ℕ) (F : ℕ → Finset ℕ) : ℝ :=
  ∑ i ∈ I, avg S r (F i)
def neighbors (I : Finset ℕ) (F : ℕ → Finset ℕ) (i : ℕ) :=
  I.filter (fun j => ¬ Disjoint (F i) (F j))

lemma miss_count (h : A ⊆ S) (r : ℕ) :
    ∑ Y ∈ S.powersetCard r, miss A Y = mass S r A := by
  have he : (S.powersetCard r).filter (fun Y => Disjoint Y A) = (S \ A).powersetCard r := by
    ext Y
    rw [mem_filter,mem_powersetCard,mem_powersetCard]
    constructor
    · rintro ⟨⟨h₁,h₂⟩,h₃⟩
      exact ⟨fun y hy => mem_sdiff.mpr ⟨h₁ hy,disjoint_left.mp h₃ hy⟩,h₂⟩
    · rintro ⟨h₁,h₂⟩
      exact ⟨⟨fun _ hy => (mem_sdiff.mp (h₁ hy)).1,h₂⟩,
        disjoint_left.mpr (fun _ hy => (mem_sdiff.mp (h₁ hy)).2)⟩
  unfold miss
  rw [← sum_filter, he, sum_const,card_powersetCard,card_sdiff_of_subset h]
  simp [mass]

lemma miss_both (Y A B : Finset ℕ) : miss A Y * miss B Y = miss (A ∪ B) Y := by
  simp only [miss,disjoint_union_right]
  by_cases ha : Disjoint Y A <;> by_cases hb : Disjoint Y B <;> simp [ha,hb]

lemma mass_le (h : A ⊆ S) (r : ℕ) : mass S r A ≤ (S.card.choose r : ℝ) := by
  rw [← miss_count h]
  have hs : ∀ Y ∈ S.powersetCard r, miss A Y ≤ 1 := by
    intro Y _
    unfold miss
    split <;> norm_num
  simpa using sum_le_sum hs

lemma mass_corr (h : A ⊆ S) (g : B ⊆ S) (hd : Disjoint A B) (r : ℕ) :
    mass S r (A ∪ B) * (S.card.choose r : ℝ) ≤ mass S r A * mass S r B := by
  have hh := card_le_card (union_subset h g)
  rw [card_union_of_disjoint hd] at hh
  unfold mass
  rw [card_union_of_disjoint hd, ← Nat.sub_sub]
  exact_mod_cast choose_corr (k := r) (m := S.card-A.card) (n := S.card) (b := B.card)
    (by omega) (by omega)

lemma covariance (hr : r ≤ S.card) (h : A ⊆ S) (g : B ⊆ S) :
    ∑ Y ∈ S.powersetCard r, (miss A Y - avg S r A) * (miss B Y - avg S r B) ≤
      if ¬ Disjoint A B then (S.card.choose r : ℝ) else 0 := by
  have hn : (0:ℝ) < S.card.choose r := by exact_mod_cast Nat.choose_pos hr
  have he : ∑ Y ∈ S.powersetCard r, (miss A Y - avg S r A) * (miss B Y - avg S r B) =
      mass S r (A ∪ B) - mass S r A * mass S r B / (S.card.choose r : ℝ) := by
    simp only [sub_mul,mul_sub,miss_both,sum_sub_distrib,← sum_mul,← mul_sum,
      sum_const,card_powersetCard,miss_count h,miss_count g,miss_count (union_subset h g),
      nsmul_eq_mul,avg]
    field_simp
    ring
  rw [he]
  split
  · apply le_trans _ (mass_le (union_subset h g) _)
    exact sub_le_self _ (by unfold mass; positivity)
  · rename_i hd
    exact sub_nonpos.mpr ((le_div_iff₀ hn).mpr (mass_corr h g (not_not.mp hd) r))

theorem variance (hr : r ≤ S.card) (hF : ∀ i ∈ I, F i ⊆ S) {D : ℕ}
    (hD : ∀ i ∈ I, (neighbors I F i).card ≤ D) :
    ∑ Y ∈ S.powersetCard r, (emptyCount I F Y - center S r I F)^2 ≤
      (S.card.choose r : ℝ) * I.card * D := by
  let d := fun (i : ℕ) (Y : Finset ℕ) => miss (F i) Y - avg S r (F i)
  have eq (Y : Finset ℕ) : (emptyCount I F Y - center S r I F)^2 =
      ∑ i ∈ I, ∑ j ∈ I, d i Y * d j Y := by
    rw [emptyCount, center, ← sum_sub_distrib, sq, sum_mul]
    exact sum_congr rfl fun i _ => by rw [mul_sum]
  simp_rw [eq]
  rw [sum_comm]
  calc
    _ ≤ ∑ _ ∈ I, (D : ℝ) * S.card.choose r := by
      apply sum_le_sum
      intro i hi
      rw [sum_comm]
      refine (sum_le_sum (s := I) (fun j hj => covariance hr (hF i hi) (hF j hj))).trans ?_
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hD i hi) (by positivity)
    _ = _ := by rw [sum_const,nsmul_eq_mul]; ring

lemma empty_eq (I : Finset ℕ) (F : ℕ → Finset ℕ) (Y : Finset ℕ) :
    emptyCount I F Y =
      (I.card : ℝ) - ((I.filter (fun i => ¬Disjoint Y (F i))).card : ℝ) := by
  have hh := card_filter_add_card_filter_not (s := I) (fun i => Disjoint Y (F i))
  unfold emptyCount miss
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,eq_sub_iff_add_eq]
  exact_mod_cast hh

end WMD.Up
end

noncomputable section
namespace WMD.Up
open Finset
open scoped Classical

def tail (M : ℕ) := Ico (H M - 23*H M/50) (H M)
def back (M y : ℕ) := (G M).filter fun x => y ∈ T M {x}
def single (i : ℕ) : Finset ℕ := {i}
def takeW (M : ℕ) (Y : Finset ℕ) := T M (Y ∩ tail M)
def reply (M : ℕ) (Y : Finset ℕ) :=
  if 3*(takeW M Y).card ≤ H M then takeW M Y else ∅

lemma tail_size (M : ℕ) : (tail M).card = 23*H M/50 := by
  rw [tail,Nat.card_Ico]; omega

lemma tail_sub (M : ℕ) : tail M ⊆ G M :=
  fun _ h => mem_range.mpr (mem_Ico.mp h).2

lemma shifts (M y x : ℕ) : y ∈ T M {x} ↔ y ∈ G M ∧ ∃ d ∈ D M, x+d=y := by
  simp [T, and_comm]

lemma D_card (M : ℕ) : (D M).card ≤ M := by
  unfold D
  exact card_image_le.trans_eq (card_range _)

lemma shift_size (M x : ℕ) : (T M {x}).card ≤ M := by
  have hs : T M {x} ⊆ (D M).image (fun d => x+d) := by
    intro y hy
    exact mem_image.mpr ((shifts ..).mp hy).2
  exact (card_le_card hs).trans (card_image_le.trans (D_card _))

lemma back_size (M y : ℕ) : (back M y).card ≤ M := by
  have hs : back M y ⊆ (D M).image (fun d => y-d) := by
    intro x hx
    obtain ⟨d,hd,he⟩ := ((shifts ..).mp (mem_filter.mp hx).2).2
    exact mem_image.mpr ⟨d,hd,by omega⟩
  exact (card_le_card hs).trans (card_image_le.trans (D_card _))

lemma single_sub (M i : ℕ) (hi : i ∈ tail M) : single i ⊆ G M :=
  singleton_subset_iff.mpr (tail_sub M hi)

lemma back_sub (M i : ℕ) : back M i ⊆ G M := filter_subset ..

lemma single_pairs (I : Finset ℕ) (i : ℕ) : (neighbors I single i).card ≤ 1 := by
  have h : neighbors I single i ⊆ {i} := by
    intro j hj
    obtain ⟨x,hx,hy⟩ := not_disjoint_iff.mp (mem_filter.mp hj).2
    exact mem_singleton.mpr ((mem_singleton.mp hy).symm.trans (mem_singleton.mp hx))
  exact (card_le_card h).trans_eq (card_singleton i)

lemma back_pairs (I : Finset ℕ) (M i : ℕ) : (neighbors I (back M) i).card ≤ M^2 := by
  have hs : neighbors I (back M) i ⊆ (back M i).biUnion (fun x => T M {x}) := by
    intro j hj
    obtain ⟨x,hx,hy⟩ := not_disjoint_iff.mp (mem_filter.mp hj).2
    exact mem_biUnion.mpr ⟨x,hx,(mem_filter.mp hy).2⟩
  refine (card_le_card hs).trans ((card_biUnion_le_card_mul _ _ M (fun x _ => shift_size M x)).trans ?_)
  rw [sq]
  exact Nat.mul_le_mul_right _ (back_size M i)

lemma sample_eq (M : ℕ) (Y : Finset ℕ) :
    emptyCount (tail M) single Y = ((tail M).card : ℝ) - (Y ∩ tail M).card := by
  rw [empty_eq]
  have he : (tail M).filter (fun i => ¬Disjoint Y (single i)) = Y ∩ tail M := by
    ext i
    simp [single,and_comm]
  rw [he]

lemma shift_le (M : ℕ) (Y : Finset ℕ) :
    emptyCount (tail M) (back M) Y ≤ ((tail M).card : ℝ) - (takeW M Y).card := by
  rw [empty_eq]
  apply sub_le_sub_left
  suffices takeW M Y ⊆ (tail M).filter (fun i => ¬Disjoint Y (back M i)) by
    exact_mod_cast card_le_card this
  intro y hy
  obtain ⟨hh,hg⟩ := mem_inter.mp hy
  obtain ⟨x,hx,ht⟩ := mem_biUnion.mp hh
  obtain ⟨hx,hx'⟩ := mem_inter.mp hx
  refine mem_filter.mpr ⟨?_, not_disjoint_iff.mpr ⟨x,hx,
    mem_filter.mpr ⟨tail_sub M hx',(shifts ..).mpr ⟨hg,mem_image.mp ht⟩⟩⟩⟩
  obtain ⟨d,_,e⟩ := mem_image.mp ht
  exact mem_Ico.mpr ⟨(mem_Ico.mp hx').1.trans (by omega),mem_range.mp hg⟩

lemma reply_mem (M : ℕ) (Y : Finset ℕ) : reply M Y ∈ V M := by
  rw [V,mem_filter,mem_powerset]
  unfold reply
  split
  · exact ⟨inter_subset_right, by assumption⟩
  · simp

lemma reply_win {M : ℕ} {Y : Finset ℕ}
    (hs : 9*k M ≤ 20*(Y ∩ tail M).card) (ht : 3*(takeW M Y).card ≤ H M) :
    win M Y (reply M Y) := by
  refine hs.trans (Nat.mul_le_mul_left _ (card_le_card ?_))
  intro x hx
  refine mem_filter.mpr ⟨(mem_inter.mp hx).1,?_⟩
  rw [reply,ite_eq_left ht]
  intro y hy
  obtain ⟨hg,hw⟩ := (shifts ..).mp hy
  exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨x,hx,mem_image.mpr hw⟩,hg⟩

end WMD.Up
end

noncomputable section
namespace WMD.Up
open Finset
open scoped Classical

variable {M : ℕ} {Y : Finset ℕ}

structure Ready (M : ℕ) : Prop where
  large : 40 ≤ M
  plenty : 40*M ≤ H M

lemma Ready.high (h : Ready M) : 200 ≤ H M := by
  have := h.plenty
  have hm := h.large
  omega

lemma Ready.compare (h : Ready M) : H M ≤ 2*M*k M := by
  have hm := h.large
  have hn := h.plenty
  have hh := Nat.mod_add_div (H M) M
  have ht := Nat.mod_lt (H M) (show 0 < M by omega)
  unfold k
  rw [mul_assoc]
  omega

lemma size_G (M : ℕ) : (G M).card = H M := card_range ..
lemma k_bound (M : ℕ) : k M ≤ H M := Nat.div_le_self _ _
lemma k_le_G (M : ℕ) : k M ≤ (G M).card := (k_bound M).trans_eq (size_G _).symm
lemma size_U (M : ℕ) : (U M).card = (H M).choose (k M) := by
  rw [U,card_powersetCard,size_G]
lemma n_pos (M : ℕ) : (0:ℝ) < (H M).choose (k M) := by
  exact_mod_cast Nat.choose_pos (k_bound M)

def err (M : ℕ) (F : ℕ → Finset ℕ) (Y : Finset ℕ) :=
  emptyCount (tail M) F Y - center (G M) (k M) (tail M) F

def penalty (M : ℕ) (Y : Finset ℕ) :=
  (M:ℝ)^2 * (err M single Y)^2 + (err M (back M) Y)^2

lemma penalty_nonneg (M : ℕ) (Y : Finset ℕ) : 0 ≤ penalty M Y := by
  unfold penalty
  positivity

lemma single_mean (h : Ready M) :
    center (G M) (k M) (tail M) single * (H M:ℝ) =
      ((tail M).card:ℝ) * ((H M:ℝ) - k M) := by
  have hn : 0 < H M := lt_of_lt_of_le (by decide) h.high
  have he : (((H M - 1).choose (k M) : ℕ) : ℝ) * (H M:ℝ) =
      ((H M).choose (k M):ℝ) * ((H M:ℝ) - k M) := by
    rw [← Nat.cast_sub (k_bound M)]
    exact_mod_cast choose_step hn (k M)
  have hz := n_pos M
  rw [center,sum_mul]
  calc
    _ = ∑ _ ∈ tail M, ((H M:ℝ) - k M) := by
      apply sum_congr rfl
      intro i _
      rw [avg,mass,size_G,single,card_singleton,div_mul_eq_mul_div,he]
      field_simp
    _ = _ := by rw [sum_const,nsmul_eq_mul]

lemma back_mean (h : Ready M) :
    ((tail M).card:ℝ) * (3/10) ≤ center (G M) (k M) (tail M) (back M) := by
  have hm : M * k M ≤ H M := Nat.mul_div_le _ _
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro i _
  rw [avg,mass,size_G]
  exact (le_div_iff₀ (n_pos M)).mpr (choose_lower h.large h.plenty hm (back_size M i))

lemma low_sample (h : Ready M) (hY : 20*(Y ∩ tail M).card < 9*k M) :
    (H M:ℝ) ≤ 400 * M * err M single Y := by
  have hp : (0:ℝ) < H M := by exact_mod_cast (show 0 < H M from lt_of_lt_of_le (by decide) h.high)
  have hc : 91*(H M:ℝ) ≤ 200*(tail M).card := by
    exact_mod_cast (show 91*H M ≤ 200*(tail M).card by rw [tail_size]; have := h.high; omega)
  have hs : 20*((Y ∩ tail M).card:ℝ) ≤ 9*k M := by exact_mod_cast hY.le
  have he : (k M:ℝ) ≤ 200 * err M single Y := by
    apply (mul_le_mul_iff_left₀ hp).mp
    rw [err,sample_eq]
    linarith only [single_mean h, mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (k M)),
      mul_le_mul_of_nonneg_right hs hp.le]
  have hu : (H M:ℝ) ≤ 2*M*k M := by exact_mod_cast h.compare
  linarith only [hu,mul_le_mul_of_nonneg_left he (Nat.cast_nonneg M)]

lemma high_shift (h : Ready M) (hY : H M < 3*(takeW M Y).card) :
    (H M:ℝ) ≤ -100 * err M (back M) Y := by
  have hc : 50*((tail M).card:ℝ) ≤ 23*H M := by
    exact_mod_cast (show 50*(tail M).card ≤ 23*H M by rw [tail_size]; omega)
  have hs : (H M:ℝ) < 3*(takeW M Y).card := by exact_mod_cast hY
  rw [err]
  linarith only [hc,hs,shift_le M Y,back_mean h,Nat.cast_nonneg (α := ℝ) (H M)]

lemma failure (h : Ready M) (hY : ¬ win M Y (reply M Y)) :
    (H M:ℝ)^2 ≤ 160000 * penalty M Y := by
  unfold penalty
  by_cases hs : 9*k M ≤ 20*(Y ∩ tail M).card
  · have ht : H M < 3*(takeW M Y).card :=
      lt_of_not_ge (fun hl => hY (reply_win hs hl))
    have he := pow_le_pow_left₀ (Nat.cast_nonneg _) (high_shift h ht) 2
    linarith only [he,sq_nonneg ((M:ℝ) * err M single Y),sq_nonneg (err M (back M) Y)]
  · have he := pow_le_pow_left₀ (Nat.cast_nonneg _) (low_sample h (lt_of_not_ge hs)) 2
    linarith only [he,sq_nonneg (err M (back M) Y)]

lemma penalty_sum (M : ℕ) :
    ∑ Y ∈ U M, penalty M Y ≤ 2*((U M).card:ℝ)*H M*(M:ℝ)^2 := by
  have he : ((tail M).card : ℝ) ≤ H M := by
    exact_mod_cast (card_le_card (tail_sub M)).trans_eq (size_G _)
  have h₁ : ∑ Y ∈ U M, (err M single Y)^2 ≤ ((U M).card:ℝ)*H M := by
    have hh := variance (k_le_G M) (single_sub M) (fun i _ => single_pairs (tail M) i)
    rw [size_G, Nat.cast_one,mul_one] at hh
    rw [size_U]
    exact hh.trans
      (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg ((H M).choose (k M))))
  have h₂ : ∑ Y ∈ U M, (err M (back M) Y)^2 ≤ ((U M).card:ℝ)*H M*(M:ℝ)^2 := by
    have hh := variance (I := tail M) (k_le_G M) (fun i _ => back_sub M i)
      (fun i _ => back_pairs (tail M) M i)
    rw [size_G,Nat.cast_pow] at hh
    rw [size_U]
    exact hh.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg ((H M).choose (k M)))) (sq_nonneg _))
  unfold penalty
  rw [sum_add_distrib,← mul_sum]
  linarith only [mul_le_mul_of_nonneg_left h₁ (sq_nonneg (M:ℝ)),h₂]

end WMD.Up
end

noncomputable section
namespace WMD
open Finset Filter
open scoped Classical Topology

namespace Up

variable {M : ℕ} {ε : ℝ}

lemma bad_bound (h : Ready M) (hε : 320000 * (M:ℝ)^2 < ε * H M) :
    (((U M).filter (fun Y => ¬win M Y (reply M Y))).card : ℝ) < ε * (U M).card := by
  let B := (U M).filter (fun Y => ¬win M Y (reply M Y))
  have hc : (0:ℝ) < (U M).card := by rw [size_U]; exact n_pos _
  have hn : (0:ℝ) < H M := by exact_mod_cast (show 0 < H M from lt_of_lt_of_le (by decide) h.high)
  have hb : ∑ Y ∈ B, penalty M Y ≤ ∑ Y ∈ U M, penalty M Y :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun Y _ _ => penalty_nonneg M Y)
  apply (mul_lt_mul_iff_left₀ (pow_pos hn 2)).mp
  change (B.card:ℝ) * (H M:ℝ)^2 < _
  calc
    _ = ∑ _ ∈ B, (H M:ℝ)^2 := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ Y ∈ B, 160000 * penalty M Y :=
      sum_le_sum fun _ hY => failure h (mem_filter.mp hY).2
    _ = 160000 * ∑ Y ∈ B, penalty M Y := (mul_sum ..).symm
    _ ≤ 160000 * (2*((U M).card:ℝ)*H M*(M:ℝ)^2) :=
      mul_le_mul_of_nonneg_left (hb.trans (penalty_sum M)) (by norm_num)
    _ = (320000 * (M:ℝ)^2) * (((U M).card:ℝ)*H M) := by ring
    _ < (ε * H M) * (((U M).card:ℝ)*H M) := mul_lt_mul_of_pos_right hε (mul_pos hc hn)
    _ = _ := by ring

def diag (Y : Finset ℕ) := (Y,Y)
lemma diag_inj : Function.Injective diag :=
  fun _ _ e => congrArg Prod.fst e

lemma revealed (M : ℕ) : pairs M (k M) = (U M).image diag := by
  ext z
  constructor
  · intro hz
    obtain ⟨Y,hY,hm⟩ := mem_biUnion.mp hz
    obtain ⟨X,hX,rfl⟩ := mem_image.mp hm
    have hcard := (mem_powersetCard.mp hY).2
    obtain ⟨hs,he⟩ := mem_powersetCard.mp hX
    have e := eq_of_subset_of_card_le hs (le_of_eq (hcard.trans he.symm))
    rw [e]
    exact mem_image_of_mem diag hY
  intro hz
  obtain ⟨Y,hY,rfl⟩ := mem_image.mp hz
  exact mem_biUnion.mpr ⟨Y,hY,mem_image.mpr ⟨Y,mem_powersetCard.mpr
    ⟨Subset.rfl,(mem_powersetCard.mp hY).2⟩,rfl⟩⟩

lemma score (h : Ready M) (hε : 320000 * (M:ℝ)^2 < ε * H M) :
    (1-ε)*(pairs M (k M)).card <
      (((pairs M (k M)).filter fun z => win M z.1 (reply M z.2)).card:ℝ) := by
  rw [revealed,filter_image,card_image_of_injective _ diag_inj,card_image_of_injective _ diag_inj]
  let P := fun Y => win M Y (reply M Y)
  change (1-ε)*(U M).card < (((U M).filter P).card:ℝ)
  have he : (((U M).filter P).card:ℝ) + (((U M).filter (fun Y => ¬ P Y)).card:ℝ) =
      ((U M).card:ℝ) := by exact_mod_cast card_filter_add_card_filter_not (s := U M) P
  have hb : (((U M).filter (fun Y => ¬ P Y)).card:ℝ) < ε * (U M).card := bad_bound h hε
  linarith

lemma eventually_ready (hε : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, Ready M ∧ 320000 * (M:ℝ)^2 < ε * H M := by
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt 2 (show (1:ℝ) < 2 by norm_num)
  have hp : (0:ℝ) < min 1 (ε/320000) := lt_min zero_lt_one (by positivity)
  filter_upwards [eventually_ge_atTop 40, hlim.eventually (gt_mem_nhds hp)] with M hM h
  have hs : (M:ℝ)^2 / (H M:ℝ) < min 1 (ε/320000) := by simpa only [H,Nat.cast_pow,
    Nat.cast_ofNat] using h
  have hn : (0:ℝ) < H M := by unfold H; positivity
  have hh := (div_lt_iff₀ hn).mp hs
  have hm : (M:ℝ)^2 < H M := by
    simpa only [one_mul] using hh.trans_le (mul_le_mul_of_nonneg_right (min_le_left ..) hn.le)
  have ht : M^2 < H M := by exact_mod_cast hm
  have h₁ : 40*M ≤ H M := by rw [sq] at ht; exact (Nat.mul_le_mul_right _ hM).trans ht.le
  refine ⟨⟨hM,h₁⟩,?_⟩
  linarith only [hh.trans_le (mul_le_mul_of_nonneg_right (min_le_right ..) hn.le)]

end Up

theorem upper : ok 1 := by
  intro ε hε
  obtain ⟨m,hm⟩ := eventually_atTop.mp (Up.eventually_ready hε)
  refine ⟨max 1 m,le_max_left ..,?_⟩
  intro M hM
  obtain ⟨h,he⟩ := hm M ((le_max_right ..).trans hM)
  refine ⟨Up.reply M,Up.reply_mem M,?_⟩
  rw [one_mul,Nat.floor_natCast]
  exact Up.score h he

end WMD
end

open Finset
open scoped Classical
namespace WMD
noncomputable def av {α : Type} (s : Finset α) (f : α → ℝ) : ℝ :=
  (∑ a ∈ s, f a) / s.card

end WMD

noncomputable section
namespace WMD.Lower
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


end WMD.Lower
end

noncomputable section
namespace WMD.Lower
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


end WMD.Lower
end

noncomputable section
namespace WMD.Lower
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

set_option maxHeartbeats 800000 in
lemma score {M n : ℕ} (hn : 2*n ≤ M) (X W : Finset ℕ) (hW : W ∈ V M) :
    128*(n:ℝ)^3*(X ∩ E M W).card ≤
      1024*energy M X (steps n) + (n:ℝ)^2*energy M X (first n)
      + (4/3:ℝ)*n^2*H M + 4096*(n:ℝ)^2*(lost M W).card
      + 128*(n:ℝ)^3*((2^(2*n) : ℕ) : ℝ) := by
  have h1 : W ⊆ G M := mem_powerset.mp (mem_filter.mp hW).1
  have h2 : lost M W ⊆ G M := sdiff_subset.trans (filter_subset _ _)
  have h3 : 3*(W.card:ℝ) ≤ H M := by exact_mod_cast (mem_filter.mp hW).2
  have h4 := majorize X (steps n) W h1 16 n
  have h5 := majorize X (first n) (lost M W) h2 1 64
  have he : ((X ∩ E M W).card:ℝ)*n^2 ≤ ((hits X (steps n) W).card:ℝ) +
      (hits X (first n) (lost M W)).card * (n:ℝ) + ((2^(2*n) : ℕ) : ℝ)*n^2 := by
    exact_mod_cast two_step hn X W
  linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ (n:ℝ) by positivity),
    mul_le_mul_of_nonneg_left h3 (sq_nonneg (n:ℝ)),
    h4, mul_le_mul_of_nonneg_left h5 (sq_nonneg (n:ℝ))]


end WMD.Lower
end

noncomputable section
namespace WMD.Lower
open Finset
open scoped Classical

lemma square_pow (m : ℕ) (hm : 4 ≤ m) : m^2 ≤ 2^m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ 2 n]
    nlinarith

lemma parameters {M n : ℕ} (hn : 1000000 ≤ n) (hlo : 4*n ≤ M) (hhi : M < 4*n+4) :
    1000000 ≤ k M ∧ 4*n*k M ≤ H M ∧ H M ≤ 5*n*k M ∧
    1000*2^(2*n) ≤ k M := by
  have hm : 4 ≤ M := by omega
  have hp : 0 < M := by omega
  have hk : M ≤ k M := by
    rw [k, Nat.le_div_iff_mul_le hp, ← sq]
    exact square_pow M hm
  have h1 : 4*n*k M ≤ H M :=
    (Nat.mul_le_mul_right _ hlo).trans (Nat.mul_div_le (H M) M)
  have h2 : H M ≤ 5*n*k M := by
    have h : H M < (k M + 1)*M := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)
    have t : M + 1 ≤ 5*n := by omega
    nlinarith [Nat.mul_le_mul_right (k M) t]
  have h3 : 1000*2^(2*n) ≤ k M := by
    rw [k, Nat.le_div_iff_mul_le hp]
    have h4 : 1000*M ≤ 2^(2*n) := by
      have h0 : 5000 ≤ n := by omega
      exact le_trans (by nlinarith) (square_pow (2*n) (by omega))
    calc
      _ = (1000*M)*2^(2*n) := by ring
      _ ≤ 2^(2*n)*2^(2*n) := Nat.mul_le_mul_right _ h4
      _ ≤ H M := by
        rw [← pow_add]
        exact Nat.pow_le_pow_right (by decide) (by omega : 2*n + 2*n ≤ M)
  exact ⟨by omega, h1, h2, h3⟩

end WMD.Lower
end

noncomputable section
namespace WMD.Lower
open Finset
open scoped Classical

/-! The scale estimates below are stated over the reals.  Here H is
between 4 n K and 5 n K, and L counts the revealed elements. -/

lemma loss_price {n K L h d e : ℝ}
    (hn : 1000000 ≤ n) (hk : 1000000 ≤ K) (hl : 0 ≤ L) (hp : L ≤ 18/100*K)
    (ha : 4*n*K ≤ h) (hb : h ≤ 5*n*K) (hd : 0 ≤ d) (he : d + e ≤ h/3 + 1) :
    256*n*((K-L)/(h-L))*e + 32*d ≤ 256*(n*((K-L)/3) + K) := by
  have nk : K ≤ n*K := by nlinarith
  have nk0 : 0 < n*K := by linarith
  have h0 : 0 < h-L := by linarith
  let p := (K-L)/(h-L)
  have hpl : 1/8 ≤ n*p := by
    unfold p
    rw [← mul_div_assoc, le_div_iff₀ h0]
    linarith only [hb, hl, nk0, mul_le_mul_of_nonneg_left hp (show 0 ≤ n by linarith)]
  have hpu : n*p ≤ 1 := by
    unfold p
    rw [← mul_div_assoc, div_le_iff₀ h0]
    nlinarith
  have eq : p*(h-L) = K-L := div_mul_cancel₀ _ h0.ne'
  have hp0 : 0 ≤ n*p := by linarith
  have q : n*p*(1+L/3) ≤ K :=
    (mul_le_mul_of_nonneg_right hpu (by positivity : 0 ≤ 1+L/3)).trans (by linarith)
  change 256*n*p*e + 32*d ≤ _
  linarith only [mul_le_mul_of_nonneg_left he hp0, congrArg (fun x : ℝ => n*x) eq, q,
    mul_le_mul_of_nonneg_right hpl hd]

def fixed (n K L h t : ℝ) :=
  255*n^3*L + 256*n^2*(n*((K-L)/3)+K) + n^2*h/96 + n^3*t

set_option maxHeartbeats 600000 in
lemma charge {n K L h d e t r u v : ℝ}
    (hn : 1000000 ≤ n) (hk : 1000000 ≤ K) (hl : 0 ≤ L) (hp : L ≤ 18/100*K)
    (ha : 4*n*K ≤ h) (hb : h ≤ 5*n*K) (hd : 0 ≤ d) (he : d + e ≤ h/3 + 1)
    (hr : r ≤ L)
    (hw : 128*n^3*r ≤ 1024*u + n^2*v + 4/3*n^2*h + 4096*n^2*d + 128*n^3*t) :
    256*n^3*(r + (K-L)/(h-L)*e) ≤ 8*u + n^2/128*v + fixed n K L h t := by
  have h0 : 0 ≤ n := by linarith
  have hloss := loss_price hn hk hl hp ha hb hd he
  unfold fixed
  linarith only [hw, mul_le_mul_of_nonneg_left hloss (sq_nonneg n),
    mul_le_mul_of_nonneg_left hr (pow_nonneg h0 3)]

lemma moment_budget {n K L h : ℝ} (hn : 1000000 ≤ n) (hk : 1000000 ≤ K)
    (hl : 0 ≤ L) (hp : L ≤ 18/100*K) (ha : 4*n*K ≤ h) :
    L*n^2 + (L*n^2)^2/h ≤ 9/1000*(n^3*K) ∧
    L*n + (L*n)^2/h ≤ n*K := by
  have hn0 : 0 < n := by linarith
  have hk0 : 0 < K := by linarith
  have hh : 0 < h := lt_of_lt_of_le (by positivity) ha
  have hlin : L ≤ (1/2000)*n*K := by nlinarith
  have hs : (L*n)^2 / h ≤ 81/10000*(n*K) := by
    rw [div_le_iff₀ hh]
    calc
      _ ≤ (18/100*K*n)^2 := by gcongr
      _ = 81/10000*(n*K)*(4*n*K) := by ring
      _ ≤ _ := by gcongr
  constructor
  · rw [show (L*n^2)^2/h = n^2*((L*n)^2/h) by ring]
    linarith only [mul_le_mul_of_nonneg_left hlin (sq_nonneg n),
      mul_le_mul_of_nonneg_left hs (sq_nonneg n), show 0 ≤ n^3*K by positivity]
  · linarith only [hs, mul_le_mul_of_nonneg_right hp hn0.le, show 0 ≤ n*K by positivity]

set_option maxHeartbeats 800000 in
lemma gap {n K L h t : ℝ} (hn : 1000000 ≤ n) (hk : 1000000 ≤ K)
    (hl : 0 ≤ L) (hp : L ≤ (7/40 + 1/10000)*K)
    (ha : 4*n*K ≤ h) (hb : h ≤ 5*n*K) (ht : 1000*t ≤ K) :
    8*(L*n^2 + (L*n^2)^2/h) + n^2/128*(L*n + (L*n)^2/h) + fixed n K L h t <
      256*n^3*((1-1/10000)*(9/20)*K) := by
  have hn0 : 0 < n := by linarith
  have hk0 : 0 < K := by linarith
  obtain ⟨hu,hv⟩ := moment_budget hn hk hl (by linarith : L ≤ 18/100*K) ha
  unfold fixed
  linarith only [hu, mul_le_mul_of_nonneg_left hv (sq_nonneg n),
    mul_le_mul_of_nonneg_left hb (sq_nonneg n),
    mul_le_mul_of_nonneg_left ht (pow_nonneg hn0.le 3),
    mul_le_mul_of_nonneg_left hp (pow_nonneg hn0.le 3),
    mul_le_mul_of_nonneg_right hn (show 0 ≤ n^2*K by positivity),
    show 0 < n^3*K by positivity]


end WMD.Lower
end

noncomputable section
namespace WMD.Lower
open Finset
open scoped Classical

lemma av_bound {α : Type} {A : Finset α} (hne : A.Nonempty) (F U₁ U₂ : α → ℝ)
    (a b c d x y : ℝ) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (ht : ∀ z ∈ A, a*F z ≤ b*U₁ z + c*U₂ z + d)
    (h1 : av A U₁ ≤ x) (h2 : av A U₂ ≤ y) :
    a*av A F ≤ b*x + c*y + d := by
  have h0 : 0 < (A.card:ℝ) := by exact_mod_cast card_pos.mpr hne
  have h := sum_le_sum ht
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
    sum_const, nsmul_eq_mul] at h
  have he := div_le_div_of_nonneg_right h h0.le
  rw [add_div, add_div, mul_div_assoc, mul_div_assoc, mul_div_assoc,
    mul_div_cancel_left₀ _ h0.ne'] at he
  unfold av at *
  exact he.trans (add_le_add_left (add_le_add (mul_le_mul_of_nonneg_left h1 hb)
    (mul_le_mul_of_nonneg_left h2 hc)) _)

def captured (M : ℕ) (f : Finset ℕ → Finset ℕ) (z : Finset ℕ × Finset ℕ) : ℝ :=
  ((z.1.filter fun x => T M {x} ⊆ f z.2).card : ℝ)

lemma success_floor {M l : ℕ} (f : Finset ℕ → Finset ℕ)
    (h : (1 - 1/10000 : ℝ)*(pairs M l).card <
      (((pairs M l).filter fun z => win M z.1 (f z.2)).card : ℝ)) :
    (1-1/10000)*(9/20)*(k M:ℝ) ≤ av (pairs M l) (captured M f) := by
  let A := pairs M l
  let B := A.filter fun z => win M z.1 (f z.2)
  have hs : B ⊆ A := filter_subset _ _
  have hB : (1 - 1/10000 : ℝ)*A.card < B.card := h
  have hA : 0 < (A.card:ℝ) :=
    lt_of_lt_of_le (lt_of_le_of_lt (by positivity) hB) (by exact_mod_cast card_le_card hs)
  refine (le_div_iff₀ hA).mpr ?_
  calc
    _ ≤ ∑ _z ∈ B, (9/20:ℝ)*k M := by
      rw [sum_const, nsmul_eq_mul]
      linarith only [mul_le_mul_of_nonneg_right hB.le (Nat.cast_nonneg (α := ℝ) (k M))]
    _ ≤ ∑ z ∈ B, captured M f z := by
      refine sum_le_sum fun z hz => ?_
      have hw : 9*(k M : ℝ) ≤ 20*captured M f z := by
        unfold captured
        have hx := (mem_filter.mp hz).2
        unfold win at hx
        exact_mod_cast hx
      linarith
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.cast_nonneg _)


end WMD.Lower
end

noncomputable section
namespace WMD.WC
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

end WMD.WC
end

noncomputable section
namespace WMD.WC
open Finset
open scoped Classical

theorem pairs_rev (M l : ℕ) :
    pairs M l = ((G M).powersetCard l).biUnion
      (fun X => (bags (G M) (k M) X).image fun Y => (Y,X)) := by
  ext ⟨Y,X⟩
  simp only [pairs,U,mem_biUnion,mem_image,Prod.mk.injEq,mem_bags,mem_powersetCard]
  constructor
  · rintro ⟨Y',⟨a,b⟩,X',⟨c,d⟩,rfl,rfl⟩
    exact ⟨_,⟨c.trans a,d⟩,_,⟨a,b,c⟩,rfl,rfl⟩
  rintro ⟨X',⟨a,b⟩,Y',⟨c,d,h⟩,rfl,rfl⟩
  exact ⟨_,⟨c,d⟩,_,⟨h,b⟩,rfl,rfl⟩

theorem pairs_sum (M l : ℕ) (f : Finset ℕ × Finset ℕ → ℝ) :
    (∑ z ∈ pairs M l, f z) =
      ∑ X ∈ (G M).powersetCard l, ∑ Y ∈ bags (G M) (k M) X, f (Y,X) := by
  rw [pairs_rev,sum_biUnion]
  · refine sum_congr rfl fun X _ => sum_image ?_
    intro a _ b _ he
    exact (Prod.mk.inj he).1
  intro X _ X' _ hne
  refine disjoint_left.mpr ?_
  intro z hz hz'
  obtain ⟨Y,_,rfl⟩ := mem_image.mp hz
  obtain ⟨Y',_,he⟩ := mem_image.mp hz'
  exact hne (Prod.mk.inj he).2.symm

theorem count (M l : ℕ) (hl : l ≤ k M)
    {X : Finset ℕ} (hX : X ∈ (G M).powersetCard l) :
    (bags (G M) (k M) X).card = Nat.choose (H M-l) (k M-l) := by
  obtain ⟨h,h'⟩ := mem_powersetCard.mp hX
  rw [bag_count h (by omega),h',G,card_range]

theorem size_pairs (M l : ℕ) (hl : l ≤ k M) :
    ((pairs M l).card:ℝ) =
      ((G M).powersetCard l).card * (Nat.choose (H M-l) (k M-l) : ℝ) := by
  have he := pairs_sum M l (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one] at he
  rw [he]
  exact (sum_congr rfl fun X hX => congrArg Nat.cast (count M l hl hX)).trans
    (by simp [sum_const,nsmul_eq_mul])

theorem avg_inter {g X A : Finset ℕ} {t : ℕ} (hx : X ⊆ g) (ha : A ⊆ g)
    (ht : X.card ≤ t) :
    (∑ Y ∈ bags g t X, ((Y ∩ A).card : ℝ)) ≤
      (bags g t X).card * (((X ∩ A).card:ℝ) +
        (((t:ℝ)-X.card)/((g.card:ℝ)-X.card))*A.card) := by
  let p := ((t:ℝ)-X.card)/((g.card:ℝ)-X.card)
  have hp : 0 ≤ p := div_nonneg
    (sub_nonneg.mpr (by exact_mod_cast ht)) (sub_nonneg.mpr (by exact_mod_cast card_le_card hx))
  have he (Y : Finset ℕ) :
      ((Y ∩ A).card : ℝ) = ∑ i ∈ A, if i ∈ Y then (1:ℝ) else 0 := by
    rw [sum_boole]
    congr 2
    ext i
    simp [and_comm]
  simp_rw [he]
  rw [sum_comm]
  calc
    _ ≤ ∑ i ∈ A, (bags g t X).card * ((if i ∈ X then (1:ℝ) else 0) + p) := by
      refine sum_le_sum fun i hi => ?_
      rw [sum_boole]
      by_cases hh : i ∈ X
      · rw [ite_eq_left hh,mul_add,mul_one]
        exact le_add_of_le_of_nonneg
          (by exact_mod_cast card_le_card (filter_subset (fun Y => i ∈ Y) (bags g t X)))
          (mul_nonneg (Nat.cast_nonneg _) hp)
      rw [ite_eq_right hh,zero_add,bag_hit hx ht (ha hi) hh]
    _ = _ := by
      rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,← he,mul_comm (A.card:ℝ)]

theorem fiber (M l : ℕ) (hl : l ≤ k M) (X : Finset ℕ) (hx : X ∈ (G M).powersetCard l)
    (Z : Finset ℕ) :
    (∑ Y ∈ bags (G M) (k M) X, ((Y.filter fun x => T M {x} ⊆ Z).card : ℝ)) ≤
      (Nat.choose (H M-l) (k M-l) : ℝ) *
      (((X ∩ E M Z).card:ℝ) + (((k M : ℝ)-l)/((H M:ℝ)-l))*(E M Z).card) := by
  obtain ⟨hX,hc⟩ := mem_powersetCard.mp hx
  have hh := avg_inter (A := E M Z) hX (filter_subset _ _) (t := k M) (by omega)
  rw [count M l hl hx,hc,show (G M).card = H M from card_range _] at hh
  refine le_trans (le_of_eq (sum_congr rfl fun Y hy => ?_)) hh
  have hs := (mem_bags.mp hy).1
  have he : (Y.filter fun x => T M {x} ⊆ Z) = Y ∩ E M Z := by
    ext i
    simp only [E,mem_filter,mem_inter]
    exact ⟨fun h => ⟨h.1,hs h.1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩
  rw [he]

end WMD.WC
end

namespace WMD
open Finset
open scoped Classical

theorem conditional (M l : ℕ) (hM : 2 ≤ M) (hl : l ≤ k M) (f : Finset ℕ → Finset ℕ) :
    av (pairs M l) (fun z => ((z.1.filter fun x => T M {x} ⊆ f z.2).card : ℝ)) ≤
      av ((G M).powersetCard l) (fun X =>
        ((X ∩ E M (f X)).card : ℝ) +
          ((k M : ℝ) - l) / ((H M : ℝ) - l) * (E M (f X)).card) := by
  have hc := (WC.sizes M hM).2
  have hp : 0 < (Nat.choose (H M-l) (k M-l):ℝ) :=
    by exact_mod_cast Nat.choose_pos (show k M-l ≤ H M-l by omega)
  unfold av
  rw [WC.pairs_sum,WC.size_pairs M l hl]
  refine (div_le_div_of_nonneg_right (sum_le_sum (fun X hx => WC.fiber M l hl X hx (f X)))
    (mul_nonneg (Nat.cast_nonneg _) hp.le)).trans ?_
  rw [← mul_sum,mul_comm _ (Nat.choose (H M-l) (k M-l):ℝ),mul_div_mul_left _ _ hp.ne']

end WMD

noncomputable section
namespace WMD.WC
open Finset
open scoped Classical

variable {g X S : Finset ℕ} {t y : ℕ} {A : Finset (ℕ × ℕ)}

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


end WMD.WC
end

namespace WMD
open Finset
open scoped Classical

theorem second (M l : ℕ) (hM : 2 ≤ M) (hl : l ≤ k M) (S : Finset ℕ) :
    av ((G M).powersetCard l) (fun X =>
      ∑ y ∈ G M, ((((X ×ˢ S).filter fun p => p.1 + p.2 = y).card : ℝ) ^ 2)) ≤
    (l : ℝ) * S.card + ((l : ℝ) * S.card) ^ 2 / H M := by
  obtain ⟨ha,hb⟩ := WC.sizes M hM
  have hc : (G M).card = H M := card_range _
  have hg : 2 ≤ (G M).card := by omega
  have ht : l ≤ (G M).card := by omega
  have hp : (0:ℝ) < ((G M).powersetCard l).card := by
    rw [card_powersetCard]
    exact_mod_cast Nat.choose_pos ht
  have hH : (0:ℝ) < H M := by exact_mod_cast (show 0 < H M by omega)
  unfold av
  rw [div_le_iff₀ hp,sum_comm]
  refine (sum_le_sum (fun y _ => WC.local_sq hg ht S y)).trans ?_
  rw [sum_const,nsmul_eq_mul,hc]
  exact le_of_eq (by field_simp)

end WMD

noncomputable section
namespace WMD.Lower
open Finset
open scoped Classical

set_option maxHeartbeats 1000000 in
theorem impossible {M n l : ℕ} (hn : 1000000 ≤ n)
    (ha : 4*n ≤ M) (hb : M < 4*n+4) (hl : l ≤ k M)
    (hl' : (l:ℝ) ≤ (7/40+1/10000)*(k M:ℝ))
    (f : Finset ℕ → Finset ℕ) (hf : ∀ X, f X ∈ V M) :
    ¬ (1-1/10000:ℝ)*(pairs M l).card <
      (((pairs M l).filter fun z => win M z.1 (f z.2)).card:ℝ) := by
  intro hwin
  have hM : 2 ≤ M := by omega
  have hcut : 2*n ≤ M := by omega
  obtain ⟨hk, hu, hv, ht⟩ := parameters hn ha hb
  have hn₀ : (1000000:ℝ) ≤ n := by exact_mod_cast hn
  have hk₀ : (1000000:ℝ) ≤ k M := by exact_mod_cast hk
  have hu₀ : 4*(n:ℝ)*k M ≤ H M := by exact_mod_cast hu
  have hv₀ : (H M:ℝ) ≤ 5*n*(k M:ℝ) := by exact_mod_cast hv
  have ht₀ : 1000*((2^(2*n) : ℕ) : ℝ) ≤ k M := by exact_mod_cast ht
  have hl₀ : (l:ℝ) ≤ 18/100*(k M:ℝ) := by linarith
  let A := (G M).powersetCard l
  have hne : A.Nonempty := by
    apply card_pos.mp
    rw [card_powersetCard, show (G M).card = H M from card_range _]
    exact Nat.choose_pos (hl.trans (Nat.div_le_self _ _))
  let F := fun X => ((X ∩ E M (f X)).card : ℝ) +
          ((k M : ℝ) - l) / ((H M : ℝ) - l) * (E M (f X)).card
  let R := fun X => energy M X (steps n)
  let Q := fun X => energy M X (first n)
  have lo : (1-1/10000)*(9/20)*(k M:ℝ) ≤ av A F :=
    (success_floor f hwin).trans (conditional M l hM hl f)
  have hr : av A R ≤ (l:ℝ)*n^2 + ((l:ℝ)*n^2)^2/H M := by
    have h := second M l hM hl (steps n)
    rw [size_steps, Nat.cast_pow] at h
    exact h
  have hq : av A Q ≤ (l:ℝ)*n + ((l:ℝ)*n)^2/H M := by
    have h := second M l hM hl (first n)
    rw [size_first] at h
    exact h
  let u : ℝ := 256*(n:ℝ)^3
  let b : ℝ := (n:ℝ)^2/128
  let c := fixed n (k M) l (H M) ((2^(2*n) : ℕ) : ℝ)
  have tx : ∀ X ∈ A, u * F X ≤ 8 * R X + b * Q X + c := by
    intro X hx
    have hx' : (X ∩ E M (f X)).card ≤ l :=
      (card_le_card inter_subset_left).trans_eq (mem_powersetCard.mp hx).2
    have hcap : ((lost M (f X)).card:ℝ) + (E M (f X)).card ≤ (H M:ℝ)/3 + 1 := by
      have h1 : ((lost M (f X)).card:ℝ) + (E M (f X)).card ≤ ((f X).card:ℝ)+1 :=
        by exact_mod_cast capacity (show 0 < M by omega) (f X)
      have h2 : 3*((f X).card:ℝ) ≤ H M := by exact_mod_cast (mem_filter.mp (hf X)).2
      linarith
    exact charge hn₀ hk₀ (Nat.cast_nonneg _) hl₀ hu₀ hv₀ (Nat.cast_nonneg _) hcap
      (by exact_mod_cast hx') (score hcut X (f X) (hf X))
  have htop := av_bound hne F R Q u 8 b c _ _ (by norm_num)
    (by unfold b; positivity) tx hr hq
  exact (not_lt_of_ge (mul_le_mul_of_nonneg_left lo (show 0 ≤ u by unfold u; positivity)))
    (htop.trans_lt (gap hn₀ hk₀ (Nat.cast_nonneg _) hl' hu₀ hv₀ ht₀))

end WMD.Lower

namespace WMD

theorem lower : ∃ δ : ℝ, 0 < δ ∧ ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → ok θ → 7/40+δ ≤ θ := by
  refine ⟨1/10000, by norm_num, ?_⟩
  intro θ hθ₀ hθ ho
  by_contra! ht
  obtain ⟨m, -, hm⟩ := ho (1/10000) (by norm_num)
  let M := max 4000000 m
  have hM : 4000000 ≤ M := le_max_left ..
  obtain ⟨f, hf, hw⟩ := hm M (le_max_right ..)
  have hl : ⌊θ*(k M:ℝ)⌋₊ ≤ k M := Nat.floor_le_of_le
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hθ (Nat.cast_nonneg (α := ℝ) (k M)))
  have hl' : (⌊θ*(k M:ℝ)⌋₊:ℝ) ≤ (7/40+1/10000)*(k M:ℝ) :=
    (Nat.floor_le (mul_nonneg hθ₀ (Nat.cast_nonneg _))).trans
      (mul_le_mul_of_nonneg_right ht.le (Nat.cast_nonneg _))
  exact Lower.impossible (n := M/4) (by omega) (by omega) (by omega) hl hl' f hf hw

end WMD
end

theorem Conjectures.TriangleLogSaving.Wmd1 : (open scoped Classical in
let ok := fun θ : ℝ => ∀ ε : ℝ, 0 < ε → ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ M : ℕ, m₀ ≤ M →
let H : ℕ := 2^M
let G := Finset.range H
let D := (Finset.range M).image (fun i => 2^i : ℕ → ℕ)
let T := fun X : Finset ℕ => (X.biUnion fun x => D.image (fun d => x+d)) ∩ G
let k := H/M
let U := G.powersetCard k
let V := G.powerset.filter fun W => 3*W.card ≤ H
let win := fun (Y W : Finset ℕ) => 9*k ≤ 20*(Y.filter fun x => T {x} ⊆ W).card
let l := ⌊θ*k⌋₊
let pairs := U.biUnion fun Y => (Y.powersetCard l).image fun X => (Y,X)
∃ f : Finset ℕ → Finset ℕ, (∀ X, f X ∈ V) ∧
 (1-ε)*pairs.card < ((pairs.filter fun z => win z.1 (f z.2)).card:ℝ)
ok 1 ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → ok θ → 7/40+δ ≤ θ) := by
  have sol := And.intro WMD.upper WMD.lower
  simp only [WMD.ok, WMD.pairs, WMD.win, WMD.V, WMD.U, WMD.T, WMD.D, WMD.G, WMD.k, WMD.H] at sol ⊢
  convert sol using 1 <;> clear sol <;> congr!
  all_goals
    have unique_filter {α : Type} (p : α → Prop) (d e : DecidablePred p) :
        @Finset.filter α p d = @Finset.filter α p e := by
      rw [Subsingleton.elim d e]
    exact unique_filter _ _ _
