import Mathlib
import Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.Sieve
import Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.SieveLayers
import Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.Selection
import Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.Geometry

section

/-! Greedy partitions of a finite decreasing sequence, including partitions
with a prescribed initial segment in one of the two smaller factors. -/

noncomputable section
namespace WangS1.Split

def mass {α : Type*} (v : α → ℝ) (xs : List α) : ℝ := (xs.map v).sum

variable {α : Type*} {v : α → ℝ} {xs ys zs : List α} {x : α} {A B C : ℝ}

@[simp] theorem mass_nil : mass v [] = 0 := by simp [mass]
@[simp] theorem mass_cons : mass v (x :: xs) = v x + mass v xs := by simp [mass]
@[simp] theorem mass_append : mass v (xs ++ ys) = mass v xs + mass v ys := by simp [mass]

def Room (v : α → ℝ) : ℝ → List α → Prop
  | _, [] => True
  | q, x :: ts => 2 * v x ≤ q ∧ Room v (q - v x) ts

theorem Room.mono (h : Room v A xs) (hAB : A ≤ B) : Room v B xs := by
  induction xs generalizing A B with
  | nil => trivial
  | cons x xs ih =>
    rw [Room] at h ⊢
    exact ⟨h.1.trans hAB,ih h.2 (by linarith)⟩

theorem Room.tail (h : Room v A (xs ++ ys)) : Room v (A - mass v xs) ys := by
  induction xs generalizing A with
  | nil => simpa using h
  | cons x xs ih =>
    rw [List.cons_append, Room] at h
    exact (ih h.2).mono (by rw [mass_cons]; linarith)

theorem Room.pack (h : Room v (A+B) xs) (ha : 0 ≤ A) (hb : 0 ≤ B) :
    ∃ l r : List α, xs.Perm (l ++ r) ∧ mass v l ≤ A ∧ mass v r ≤ B := by
  induction xs generalizing A B with
  | nil => exact ⟨[],[],List.Perm.nil,by simpa,by simpa⟩
  | cons x xs ih =>
    rw [Room] at h
    by_cases hx : v x ≤ A
    · obtain ⟨l,r,hp,hl,hr⟩ := ih (A := A - v x) (B := B) (h.2.mono (by linarith))
        (by linarith) hb
      exact ⟨x::l,r,hp.cons _,by rw [mass_cons]; linarith,hr⟩
    obtain ⟨l,r,hp,hl,hr⟩ := ih (A := A) (B := B-v x) (h.2.mono (by linarith)) ha
      (by linarith [h.1])
    exact ⟨l,x::r,(hp.cons _).trans List.perm_middle.symm,hl,by rw [mass_cons]; linarith⟩

theorem small_prefix_aux (h : ∀ x ∈ xs, 0 ≤ v x ∧ v x ≤ A) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ l r : List α, xs = l ++ r ∧ mass v l ≤ B + A ∧
      (B ≤ mass v l ∨ r = []) := by
  induction xs generalizing B with
  | nil => exact ⟨[],[],rfl,by simp; linarith,Or.inr rfl⟩
  | cons x xs ih =>
    obtain ⟨hx,hx'⟩ := h x List.mem_cons_self
    by_cases ht : B ≤ v x
    · exact ⟨[x],xs,rfl,by simp; linarith,Or.inl (by simpa)⟩
    obtain ⟨l,r,he,hl,hr⟩ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
      (show 0 ≤ B-v x by linarith)
    exact ⟨x::l,r,by rw [List.cons_append,he],by rw [mass_cons]; linarith,
      hr.imp_left (fun p => by rw [mass_cons]; linarith)⟩

theorem small_prefix (hA : 0 ≤ A) (hB : 2 * A ≤ B)
    (h : ∀ x ∈ xs, 0 ≤ v x ∧ v x ≤ B)
    (hs : xs.Pairwise (fun x y => v y ≤ v x)) :
    ∃ l r : List α, xs = l ++ r ∧ mass v l ≤ B ∧
      (A ≤ mass v l ∨ r = []) := by
  cases xs with
  | nil => exact ⟨[],[],rfl,by simp; linarith,Or.inr rfl⟩
  | cons x xs =>
    obtain ⟨hx,hx'⟩ := h x List.mem_cons_self
    by_cases ht : A ≤ v x
    · exact ⟨[x],xs,rfl,by simpa using hx',Or.inl (by simpa)⟩
    have hh : ∀ y ∈ x::xs, 0 ≤ v y ∧ v y ≤ A := by
      intro y hy
      refine ⟨(h y hy).1,?_⟩
      rcases List.mem_cons.mp hy with rfl | hym
      · exact le_of_not_ge ht
      · exact ((List.pairwise_cons.mp hs).1 y hym).trans (le_of_not_ge ht)
    obtain ⟨l,r,he,hl,hr⟩ := small_prefix_aux hh hA hA
    exact ⟨l,r,he,by linarith,hr⟩

end WangS1.Split

end
end

section

noncomputable section
namespace WangS1.Split

variable {α : Type*} {v : α → ℝ} {xs : List α}

def term (v : α → ℝ) (xs : List α) (i : ℕ) :=
  if h : i < xs.length then v xs[i] else 0

def acc (v : α → ℝ) (xs : List α) (i : ℕ) := mass v (xs.take i)

theorem term_eq {i : ℕ} (hi : i < xs.length) : term v xs i = v xs[i] := by
  simp [term,hi]

theorem term_nil {i : ℕ} (hi : xs.length ≤ i) : term v xs i = 0 := by
  simp [term,not_lt.mpr hi]

theorem acc_succ (i : ℕ) :
    acc v xs (i+1) = acc v xs i + term v xs i := by
  unfold acc
  by_cases hi : i < xs.length
  · rw [List.take_succ_eq_append_getElem hi, mass_append, term_eq hi]
    simp
  simp [term,hi,List.take_of_length_le (le_of_not_gt hi),
    List.take_of_length_le (show xs.length ≤ i+1 by omega)]

@[simp] theorem acc_zero : acc v xs 0 = 0 := by simp [acc]

theorem room_of_prefix {A : ℝ}
    (h : ∀ i : ℕ, acc v xs i + 2 * term v xs i ≤ A) : Room v A xs := by
  induction xs generalizing A with
  | nil => trivial
  | cons x xs ih =>
    rw [Room]
    refine ⟨by simpa [term] using h 0,ih ?_⟩
    intro i
    have he : term v (x::xs) (i+1) = term v xs i := by simp [term]
    have hs := h (i+1)
    rw [he,acc,List.take_succ_cons,mass_cons] at hs
    unfold acc
    linarith

structure Profile (v : α → ℝ) (xs : List α) : Prop where
  pos : ∀ i : ℕ, 0 ≤ term v xs i
  cap : ∀ i : ℕ, term v xs i ≤ 9/100
  mono : Antitone (term v xs)
  square : ∀ i : ℕ, acc v xs i + 2 * term v xs i ≤ 54633/100000
  cube : ∀ i : ℕ, Odd i → acc v xs i + 3 * term v xs i ≤ 54633/100000

structure Clear (v : α → ℝ) (xs : List α) : Prop where
  big : 5815/100000 ≤ term v xs 6 →
    9994/10000 ≤ 2 * acc v xs 7 + term v xs 6 → False
  west : (∀ i : ℕ, i < 7 → leftBand (term v xs i)) → False
  east : 4842/10000 ≤ acc v xs 8 →
    (∀ i : ℕ, i < 7 → rightBand (29/1000) (term v xs i)) →
    2905/100000 ≤ term v xs 7 → term v xs 7 ≤ 3106/100000 →
    27/1000 ≤ term v xs 8 → 581/10000 ≤ term v xs 8 + term v xs 7 → False
  tail : (∀ i : ℕ, i < 11 → rightBand (27/1000) (term v xs i)) → False

namespace Profile
variable (p : Profile v xs)

include p
theorem ordered : xs.Pairwise (fun x y => v y ≤ v x) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simpa only [term_eq hi,term_eq hj] using p.mono hij.le

theorem after (i : ℕ) : ∀ x ∈ xs.drop i, 0 ≤ v x ∧ v x ≤ term v xs i := by
  intro x hx
  obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hx
  have h : i+j < xs.length := by rw [List.length_drop] at hj; omega
  rw [List.getElem_drop, ← term_eq (v := v) h]
  exact ⟨p.pos _,p.mono (by omega)⟩

theorem acc_mono : Monotone (acc v xs) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [acc_succ]
  exact le_add_of_nonneg_right (p.pos i)

theorem acc_cap (i : ℕ) : acc v xs i ≤ i * (9/100 : ℝ) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [acc_succ,Nat.cast_succ]
    linarith [p.cap i]

theorem acc_min {i j : ℕ} (h : i ≤ j) : (i : ℝ) * term v xs j ≤ acc v xs i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [acc_succ,Nat.cast_succ]
    linarith [p.mono (show i ≤ j by omega),ih (by omega)]

omit p in
theorem length_of_pos {i : ℕ} (h : 0 < term v xs i) : i < xs.length := by
  by_contra! he
  rw [term_nil he] at h
  exact lt_irrefl _ h

end Profile
end WangS1.Split

end
end

section

noncomputable section
namespace WangS1.Split
open Finset WangSieve

def initial (r i : ℕ) := (univ : Finset (Fin r)).filter fun j => j.val < i

variable {r k : ℕ} {v : Fin r → ℝ} {x : Fin r → ℕ} {i : ℕ}

theorem mem_initial {j : Fin r} : j ∈ initial r i ↔ j.val < i := by simp [initial]

theorem initial_succ (hi : i < r) :
    initial r (i+1) = insert (⟨i,hi⟩ : Fin r) (initial r i) := by
  ext j
  simp only [mem_initial,mem_insert,Fin.ext_iff]
  omega

theorem initial_card (hi : i ≤ r) : (initial r i).card = i := by
  induction i with
  | zero => simp [initial]
  | succ i ih =>
    rw [initial_succ (by omega),card_insert_of_notMem (by simp [mem_initial]),ih (by omega)]

theorem term_fin (hi : i < r) : term v (List.finRange r) i = v ⟨i,hi⟩ := by
  rw [term_eq (by simpa),List.getElem_finRange]
  rfl

theorem term_out (hi : r ≤ i) : term v (List.finRange r) i = 0 :=
  term_nil (by simpa)

theorem acc_fin (hi : i ≤ r) : acc v (List.finRange r) i = ∑ j ∈ initial r i, v j := by
  induction i with
  | zero => simp [initial]
  | succ i ih =>
    rw [acc_succ,term_fin (by omega),initial_succ (by omega),
      sum_insert (by simp [mem_initial]),add_comm,ih (by omega)]

def topSet (x : Fin r → ℕ) (i : ℕ) : Finset ℕ := (initial r i).image x

theorem top_card (hx : StrictAnti x) (hi : i ≤ r) : (topSet x i).card = i := by
  rw [topSet,card_image_of_injective _ hx.injective,initial_card hi]

theorem mem_top {p : ℕ} : p ∈ topSet x i ↔ ∃ j : Fin r, j.val < i ∧ x j = p := by
  simp only [topSet,mem_image,mem_initial]

theorem forall_top (hi : i ≤ r) {P : ℝ → Prop} :
    (∀ p ∈ topSet x i, P (bin k p)) ↔
      ∀ j : ℕ, j < i → P (term (fun t => bin k (x t)) (List.finRange r) j) := by
  constructor
  · intro h j hj
    rw [term_fin (hj.trans_le hi)]
    exact h _ (mem_top.mpr ⟨⟨j,hj.trans_le hi⟩,hj,rfl⟩)
  · intro h p hp
    obtain ⟨j,hj,rfl⟩ := mem_top.mp hp
    simpa only [term_fin j.isLt] using h j.val hj

theorem top_sum (hx : StrictAnti x) (hi : i ≤ r) :
    (∑ p ∈ topSet x i, bin k p) =
      acc (fun j => bin k (x j)) (List.finRange r) i := by
  rw [topSet,sum_image hx.injective.injOn,acc_fin hi]

theorem top_erase (hx : StrictAnti x) (hi : i < r) :
    (topSet x (i+1)).erase (x ⟨i,hi⟩) = topSet x i := by
  have hn : x ⟨i,hi⟩ ∉ topSet x i := by
    intro h
    obtain ⟨j,hj,he⟩ := mem_top.mp h
    rw [hx.injective he] at hj
    exact lt_irrefl _ hj
  unfold topSet at *
  rw [initial_succ hi,image_insert,erase_insert hn]

theorem top_min (hx : StrictAnti x) (hi : i < r) :
    x ⟨i,hi⟩ ∈ topSet x (i+1) ∧ ∀ p ∈ topSet x (i+1), x ⟨i,hi⟩ ≤ p := by
  refine ⟨mem_top.mpr ⟨⟨i,hi⟩,Nat.lt_succ_self i,rfl⟩,?_⟩
  intro p hp
  obtain ⟨j,hj,rfl⟩ := mem_top.mp hp
  exact hx.antitone (show j.val ≤ i by omega)

theorem top_pair (hx : StrictAnti x) (hi : i+1 < r) :
    finalPair (topSet x (i+2)) (x ⟨i+1,hi⟩) (x ⟨i,by omega⟩) := by
  unfold finalPair
  rw [top_erase hx hi]
  exact ⟨(top_min hx hi).1,(top_min hx (by omega : i < r)).1,
    (top_min hx hi).2,(top_min hx (by omega : i < r)).2⟩

theorem top_eq_filter (hx : StrictAnti x) (hi : i < r) :
    topSet x (i+1) = (univ.image x).filter (fun p => x ⟨i,hi⟩ ≤ p) := by
  ext p
  rw [mem_top,mem_filter]
  constructor
  · rintro ⟨j,hj,rfl⟩
    exact ⟨mem_image.mpr ⟨j,mem_univ _,rfl⟩,hx.antitone (show j.val ≤ i by omega)⟩
  rintro ⟨hp,he⟩
  obtain ⟨j,_,rfl⟩ := mem_image.mp hp
  exact ⟨j,Nat.lt_succ_of_le (hx.le_iff_ge.mp he),rfl⟩

theorem top_evenCut (hx : StrictAnti x) (hi : i+1 < r) (ho : Odd i)
    (h : Profile (fun j => bin k (x j)) (List.finRange r)) :
    evenCut k (topSet x (i+2)) := by
  refine ⟨_,_,top_pair hx hi,?_⟩
  rw [top_erase hx hi,top_sum hx hi.le,acc_succ]
  have hi' : i < r := by omega
  rw [term_fin hi']
  have hh := h.cube i ho
  rw [term_fin hi'] at hh
  linarith

end WangS1.Split

end
end

section

/-! The upper endpoint in each dyadic prime bin is harmless once the
number of large prime factors has been bounded. -/

noncomputable section
namespace WangS1.Split
open Finset WangSieve Dyadic2k.RI

def tagWeight (k j : ℕ) : ℝ :=
  min (9 / 100) (((j+1 : ℕ) : ℝ) / (k : ℝ))

variable {r k D : ℕ} {x : Fin r → ℕ} {v : Fin r → ℝ}

theorem bin_nonneg (k p : ℕ) : 0 ≤ bin k p :=
  le_min (by norm_num) (by positivity)

theorem bin_le (k p : ℕ) : bin k p ≤ 9/100 := min_le_left _ _

theorem bin_mono (k : ℕ) : Monotone (bin k) := by
  intro p q hp
  unfold bin
  exact min_le_min le_rfl (div_le_div_of_nonneg_right
    (by exact_mod_cast Nat.succ_le_succ (Nat.log_mono_right hp)) (by positivity))

theorem bin_covers {p : ℕ} (hk : 0 < k)
    (hp : (p:ℝ) ≤ (2^k : ℝ) ^ (9/100 : ℝ)) :
    (p:ℝ) ≤ (2^k : ℝ) ^ bin k p := by
  unfold bin
  rcases min_choice (9/100 : ℝ) (((Nat.log 2 p + 1 : ℕ) : ℝ) / k) with h | h
  · rwa [h]
  rw [h,← Real.rpow_natCast_mul (by norm_num),mul_div_cancel₀ _ (by positivity : (k:ℝ) ≠ 0),
    Real.rpow_natCast]
  exact_mod_cast (Nat.lt_pow_succ_log_self (by norm_num : 1 < (2:ℕ)) p).le

theorem bin_log {p : ℕ} (hk : 0 < k) (hp : 0 < p) :
    bin k p * Real.log (2^k : ℝ) ≤ Real.log (p:ℝ) + Real.log 2 := by
  have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hs := Real.log_le_log (by positivity : (0:ℝ) < 2 ^ Nat.log 2 p)
    (by exact_mod_cast Nat.pow_log_le_self 2 hp.ne' : (2:ℝ)^Nat.log 2 p ≤ p)
  rw [Real.log_pow] at hs ⊢
  have h := mul_le_mul_of_nonneg_right
    (min_le_right (9/100 : ℝ) (((Nat.log 2 p + 1 : ℕ) : ℝ) / (k:ℝ)))
    (by positivity : (0:ℝ) ≤ k)
  rw [div_mul_cancel₀ _ (by positivity : (k:ℝ) ≠ 0),Nat.cast_add,Nat.cast_one] at h
  rw [← mul_assoc,bin,Nat.cast_add,Nat.cast_one]
  refine (mul_le_mul_of_nonneg_right h h2.le).trans ?_
  linarith

theorem prefix_log_bound {δ : ℝ} (hk : (r+2)*100000 ≤ k) (hp : ∀ j, 0 < x j)
    (hD : (D:ℝ) ≤ (2^k:ℝ)^δ)
    (I : Finset (Fin r)) (j : Fin r) (he : (∏ i ∈ I, x i) * x j ^ 2 < D) :
    (∑ i ∈ I, bin k (x i)) + 2 * bin k (x j) ≤ δ + 1/100000 := by
  have hk0 : 0 < k := by omega
  have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hL : 0 < Real.log (2^k : ℝ) := by rw [Real.log_pow]; positivity
  have hc : I.card ≤ r := (card_le_univ I).trans_eq (Fintype.card_fin r)
  have hδ : ((I.card:ℝ)+2) * Real.log 2 ≤ (1/100000:ℝ) * Real.log (2^k:ℝ) := by
    have h₀ := (Nat.mul_le_mul_right 100000 (Nat.add_le_add_right hc 2)).trans hk
    have h' : ((I.card:ℝ)+2)*100000 ≤ (k:ℝ) := by exact_mod_cast h₀
    rw [Real.log_pow,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) h2.le
  have hprod : 0 < (∏ i∈I,x i)*x j^2 :=
    Nat.mul_pos (prod_pos (fun i _ => hp i)) (pow_pos (hp j) 2)
  have h := Real.log_le_log (by exact_mod_cast hprod :
      (0 : ℝ) < (((∏ i∈I,x i)*x j^2:ℕ):ℝ)) ((Nat.cast_le.mpr he.le).trans hD)
  rw [Nat.cast_mul,Nat.cast_prod,Nat.cast_pow,
    Real.log_mul (by exact_mod_cast (prod_pos fun i (_ : i ∈ I) => hp i).ne')
      (by have := hp j; positivity),
    Real.log_prod (fun i _ => by exact_mod_cast (hp i).ne'),Real.log_pow,Real.log_rpow
      (by positivity)] at h
  have hh := sum_le_sum (fun i (_ : i ∈ I) => bin_log hk0 (hp i))
  rw [← sum_mul,sum_add_distrib,sum_const,nsmul_eq_mul] at hh
  apply le_of_mul_le_mul_right _ hL
  push_cast at h
  linarith only [h,hh,hδ,bin_log hk0 (hp j)]

theorem prefix_log (hk : (r+2)*100000 ≤ k) (hp : ∀ j, 0 < x j)
    (hD : (D:ℝ) ≤ (2^k:ℝ)^(54632/100000:ℝ))
    (I : Finset (Fin r)) (j : Fin r) (he : (∏ i ∈ I, x i) * x j ^ 2 < D) :
    (∑ i ∈ I, bin k (x i)) + 2 * bin k (x j) ≤ 54633/100000 := by
  linarith [prefix_log_bound hk hp hD I j he]

theorem mk_profile (hpos : ∀ i : ℕ, 0 ≤ term v (List.finRange r) i)
    (hcap : ∀ i : ℕ, term v (List.finRange r) i ≤ 9/100)
    (hm : Antitone (term v (List.finRange r)))
    (hc : ∀ i : ℕ, i < r → Odd i →
      acc v (List.finRange r) i + 3 * term v (List.finRange r) i ≤ 54633/100000) :
    Profile v (List.finRange r) := by
  have hs (i : ℕ) :
      acc v (List.finRange r) i + 2 * term v (List.finRange r) i ≤ 54633/100000 := by
    induction i with
    | zero => rw [acc_zero]; linarith [hcap 0]
    | succ i ih =>
      by_cases h : i+1 < r
      · by_cases he : Odd (i+1)
        · linarith [hc _ h he,hpos (i+1)]
        have ho : Odd i := by rw [Nat.odd_add_one] at he; exact of_not_not he
        rw [acc_succ]
        linarith [hc i (by omega) ho,hm (Nat.le_succ i)]
      rw [term_out (le_of_not_gt h),acc_succ]
      linarith [hpos i]
  refine ⟨hpos,hcap,hm,hs,?_⟩
  intro i ho
  by_cases h : i < r
  · exact hc i h ho
  have hh := hs i
  rw [term_out (le_of_not_gt h)] at hh ⊢
  linarith

theorem bin_profile (hk : (r+2)*100000 ≤ k) (hp : ∀ j, 0 < x j)
    (hD : (D:ℝ) ≤ (2^k:ℝ)^(54632/100000:ℝ)) (h : tupleRosserCut D false x) :
    Profile (fun j => bin k (x j)) (List.finRange r) := by
  have hpos (i : ℕ) : 0 ≤ term (fun j => bin k (x j)) (List.finRange r) i := by
    by_cases hi : i < r
    · rw [term_fin hi]; exact bin_nonneg _ _
    rw [term_out (le_of_not_gt hi)]
  apply mk_profile hpos
  · intro i
    by_cases hi : i < r
    · rw [term_fin hi]; exact bin_le _ _
    rw [term_out (le_of_not_gt hi)]; norm_num
  · intro i j hij
    by_cases hj : j < r
    · rw [term_fin hj,term_fin (hij.trans_lt hj)]
      exact bin_mono _ (h.1.antitone hij)
    rw [term_out (le_of_not_gt hj)]
    exact hpos i
  · intro i hi ho
    let j : Fin r := ⟨i,hi⟩
    have hj := h.2.2 j (by simpa [j,Nat.even_add_one])
    have he : Iic j = initial r (i+1) := by
      ext t
      rw [mem_Iic,mem_initial]
      exact (Nat.lt_succ_iff (m := t.val) (n := i)).symm
    rw [he] at hj
    have h₀ := prefix_log hk hp hD _ _ hj
    rw [← acc_fin (show i+1 ≤ r by omega),acc_succ,term_fin hi] at h₀
    rw [term_fin hi]
    change acc _ _ _ + 3 * bin k (x j) ≤ _
    linarith

end WangS1.Split

end
end

section

/-!
The large-prime factors following a fixed mark have the parity of the
upper Rosser sieve. The fixed mark is always charged to the left factor.
-/
noncomputable section
namespace WangS4.Pack
open Finset WangSieve Dyadic2k.RI WangS1.Split
open WangS1 (bin finalPair finalPair_unique)
open scoped Classical

def limit (e : Bool) : ℝ := if e then 54522/100000 else 52/100

def stopAt (e : Bool) (k : ℕ) (m : ℝ) : Fin 4 → Finset ℕ → Prop :=
  if e then fun _ => bad k m else fun _ _ => False

structure Region (e : Bool) (m : ℝ) : Prop where
  lo : 25/128 ≤ m
  hi : m ≤ 29/100
  first : e = true → m ≤ 1/4

theorem limit_max (e : Bool) : limit e ≤ 54522/100000 := by
  cases e <;> norm_num [limit]

structure Frame (k D : ℕ) (P : Finset ℕ) : Prop where
  level₂ : 2 ≤ D
  level_cap : D ≤ 2^k
  prime : ∀ p ∈ P, p.Prime
  odd : ∀ p ∈ P, Odd p
  cap : ∀ p ∈ P, (p:ℝ) ≤ (2^k:ℝ)^(9/100:ℝ)
  cap' : ∀ p ∈ P, p ≤ 2^k

variable {ι : Type*} {v : ι → ℝ} {xs : List ι} {m A : ℝ}
  {e : Bool} {k D r : ℕ} {P : Finset ℕ} {j x : Fin r → ℕ}

def Fault (m : ℝ) (v : ι → ℝ) (xs : List ι) : Prop :=
  607/10000 ≤ term v xs 3 ∧
  9994/10000 ≤ 2*(m + acc v xs 4) + term v xs 3 ∧
  m + acc v xs 3 + 2*term v xs 2 ≤ 54523/100000

structure UpperData (A : ℝ) (v : ι → ℝ) (xs : List ι) : Prop where
  pos : ∀ j : ℕ, 0 ≤ term v xs j
  cap : ∀ j : ℕ, term v xs j ≤ 9/100
  mono : Antitone (term v xs)
  cube : ∀ j : ℕ, Even j → acc v xs j + 3*term v xs j ≤ A
  total : mass v xs ≤ A

theorem UpperData.square (h : UpperData A v xs) (j : ℕ) :
    acc v xs j + 2*term v xs j ≤ A := by
  by_cases he : Even j
  · linarith [h.cube j he,h.pos j]
  cases j with
  | zero => exact False.elim (he (by decide))
  | succ j =>
    have hj : Even j := by rw [Nat.even_add_one] at he; exact of_not_not he
    rw [acc_succ]
    linarith [h.cube j hj,h.mono (Nat.le_succ j)]

theorem UpperData.room (h : UpperData A v xs) : Room v A xs :=
  room_of_prefix h.square

theorem UpperData.of_cube {v : Fin r → ℝ} (hA : 0 ≤ A)
    (hp : ∀ j, 0 ≤ term v (List.finRange r) j)
    (hu : ∀ j, term v (List.finRange r) j ≤ 9/100)
    (hm : Antitone (term v (List.finRange r)))
    (hc : ∀ j, j < r → Even j →
      acc v (List.finRange r) j + 3*term v (List.finRange r) j ≤ A) :
    UpperData A v (List.finRange r) := by
  have hs (j : ℕ) : acc v (List.finRange r) j + 2*term v (List.finRange r) j ≤ A := by
    induction j with
    | zero =>
      rw [acc_zero]
      by_cases h : 0 < r
      · have hh := hc 0 h (by decide)
        rw [acc_zero] at hh
        linarith [hp 0]
      rw [term_out (le_of_not_gt h)]
      simpa
    | succ j ih =>
      by_cases hj : j+1 < r
      · by_cases h : Even (j+1)
        · linarith [hc _ hj h,hp (j+1)]
        have he : Even j := by rw [Nat.even_add_one] at h; exact of_not_not h
        rw [acc_succ]
        linarith [hc _ (by omega) he,hm (Nat.le_succ j)]
      rw [term_out (le_of_not_gt hj),acc_succ]
      linarith [hp j]
  refine ⟨hp,hu,hm,?_,?_⟩
  · intro j he
    by_cases hj : j < r
    · exact hc _ hj he
    have hh := hs j
    rw [term_out (le_of_not_gt hj)] at hh ⊢
    linarith
  have hh := hs r
  rw [term_out le_rfl,acc,List.take_of_length_le (by simp)] at hh
  simpa using hh

theorem weight_eq (hx : x ∈ Fintype.piFinset (fun t => primeBin P (j t))) :
    (fun t => bin k (x t)) = (fun t => tagWeight k (j t)) := by
  funext t
  have hh := (mem_filter.mp (Fintype.mem_piFinset.mp hx t)).2
  rw [bin,tagWeight,hh]

theorem upper_data (hk : (r+2)*100000 ≤ k) (hp : ∀ t, 0 < x t)
    (hA : 0 ≤ A) (hD : (D:ℝ) ≤ (2^k:ℝ)^A) (h : tupleRosserCut D true x) :
    UpperData (A+1/100000) (fun t => bin k (x t)) (List.finRange r) := by
  have hpos (a : ℕ) : 0 ≤ term (fun t => bin k (x t)) (List.finRange r) a := by
    by_cases ha : a < r
    · rw [term_fin ha]; exact bin_nonneg _ _
    rw [term_out (le_of_not_gt ha)]
  refine UpperData.of_cube (by linarith) hpos ?_ ?_ ?_
  · intro a
    by_cases ha : a < r
    · rw [term_fin ha]; exact bin_le _ _
    rw [term_out (le_of_not_gt ha)]; norm_num
  · intro a b hab
    by_cases hb : b < r
    · rw [term_fin hb,term_fin (hab.trans_lt hb)]
      exact WangS1.Split.bin_mono _ (h.1.antitone hab)
    rw [term_out (le_of_not_gt hb)]
    exact hpos a
  intro a ha he
  let t : Fin r := ⟨a,ha⟩
  have ht := h.2.2 t (by simpa [t,Nat.even_add_one])
  have hs : Iic t = initial r (a+1) := by
    ext u
    rw [mem_Iic,mem_initial]
    exact (Nat.lt_succ_iff (m := u.val) (n := a)).symm
  rw [hs] at ht
  have hh := prefix_log_bound hk hp hD _ _ ht
  rw [← acc_fin (show a+1 ≤ r by omega),acc_succ,term_fin ha] at hh
  rw [term_fin ha]
  change acc _ _ _ + 3 * bin k (x t) ≤ _
  linarith

theorem box_data (hk : (r+2)*100000 ≤ k) (hP : ∀ p ∈ P, p.Prime)
    (hA : 0 ≤ A) (hD : (D:ℝ) ≤ (2^k:ℝ)^A)
    (hj : j ∈ boxProfiles P (2^k) r D true) :
    UpperData (A+1/100000) (fun t => tagWeight k (j t)) (List.finRange r) := by
  obtain ⟨x,hx,ht⟩ := (mem_filter.mp hj).2
  rw [← weight_eq hx]
  exact upper_data hk (fun t => (hP _ (mem_filter.mp (Fintype.mem_piFinset.mp hx t)).1).pos)
    hA hD ht

end WangS4.Pack

end
end

section

noncomputable section
namespace WangS4.Pack
open WangS1 WangS1.Split
open Finset Dyadic2k.RI Goldbach.Dyadic2k.HighModulus

def Bounded (J : ℕ) (f : ArithmeticFunction ℂ) : Prop :=
  ∀ n, ‖f n‖ ≤ (n.divisors.card : ℝ)^J

def Length (k : ℕ) (x : ℝ) (f : ArithmeticFunction ℂ) : Prop :=
  ∀ n, f n ≠ 0 → (n : ℝ) ≤ (2^k:ℝ)^x

def Rough (k : ℕ) (f : ArithmeticFunction ℂ) : Prop :=
  ∀ n, f n ≠ 0 → PrimeSupport (2^k) n

def Prepared (J k : ℕ) (ν : ℝ) (f g h : ArithmeticFunction ℂ) : Prop :=
  Bounded J f ∧ Bounded J g ∧ Bounded J h ∧ Length k (hbSplit ν) f ∧
  Rough k g ∧ Rough k h ∧
  ∃ p : Plan ν, Length k p.w g ∧ Length k p.t h ∧
    ∀ a b, g a ≠ 0 → h b ≠ 0 → HasPart (2^k) p.u (span ν-p.u) (a*b)

variable {k J K m n : ℕ} {f g : ArithmeticFunction ℂ} {x y : ℝ}

theorem split_mul (h : (f*g) n ≠ 0) :
    ∃ a b, n = a*b ∧ f a ≠ 0 ∧ g b ≠ 0 := by
  rw [convolution_apply] at h
  obtain ⟨a,ha,he⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨a,n/a,(Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors ha)).symm,
    left_ne_zero_of_mul he,right_ne_zero_of_mul he⟩

theorem Bounded.mono (h : Bounded J f) (hle : J ≤ K) : Bounded K f := by
  intro n
  by_cases hn : n = 0
  · subst n; simp
  have hcard : (1 : ℝ) ≤ n.divisors.card := by
    exact_mod_cast (show 1 ≤ n.divisors.card from card_pos.mpr ⟨1, by simp [hn]⟩)
  exact (h n).trans (pow_le_pow_right₀ hcard hle)

theorem Length.mono (h : Length k x f) (hle : x ≤ y) : Length k y f := by
  intro n hn
  exact (h n hn).trans (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) hle)

theorem size_mul (ha : (m : ℝ) ≤ (2^k:ℝ)^x) (hb : (n : ℝ) ≤ (2^k:ℝ)^y) :
    ((m*n : ℕ) : ℝ) ≤ (2^k:ℝ)^(x+y) := by
  rw [Nat.cast_mul,Real.rpow_add (by positivity)]
  gcongr

theorem Length.mul (hf : Length k x f) (hg : Length k y g) : Length k (x+y) (f*g) := by
  intro n hn
  obtain ⟨a,b,rfl,ha,hb⟩ := split_mul hn
  exact size_mul (hf a ha) (hg b hb)

theorem support_iff :
    PrimeSupport (2^k) n ↔ 0 < n ∧ ∀ p : ℕ, p.Prime → p ∣ n → p ∉ r3Primes (2^k) := by
  unfold PrimeSupport
  rw [roughMask_apply]
  by_cases hn : n = 0
  · simp [hn]
  simp [hn]

theorem Rough.mul (hf : Rough k f) (hg : Rough k g) : Rough k (f*g) := by
  intro n hn
  obtain ⟨a,b,rfl,ha,hb⟩ := split_mul hn
  obtain ⟨ha',ea⟩ := support_iff.mp (hf a ha)
  obtain ⟨hb',eb⟩ := support_iff.mp (hg b hb)
  apply support_iff.mpr
  exact ⟨Nat.mul_pos ha' hb',fun p hp h => (hp.dvd_mul.mp h).elim (ea p hp) (eb p hp)⟩

theorem one_value (h : (1 : ArithmeticFunction ℂ) n ≠ 0) : n = 1 := by
  by_contra hn
  exact h (ArithmeticFunction.one_apply_ne hn)

theorem length_one (k : ℕ) : Length k 0 1 := by
  intro n hn
  simp [one_value hn]

theorem rough_one (k : ℕ) : Rough k 1 := by
  intro n hn
  rw [one_value hn,support_iff]
  exact ⟨by decide,fun p hp he => False.elim (hp.not_dvd_one he)⟩

theorem divide_right (hm : 0 < m) (hn : 0 < n) (ha : (m : ℝ) ≤ (2^k:ℝ)^x)
    (hb : (n : ℝ) ≤ (2^k:ℝ)^y) : HasPart (2^k) x y (m*n) := by
  refine ⟨m,Nat.mem_divisors.mpr ⟨dvd_mul_right _ _,(Nat.mul_pos hm hn).ne'⟩,?_,?_⟩
  · simpa using ha
  · simpa [Nat.mul_div_cancel_left _ hm] using hb

theorem direct_divisor {ν : ℝ} (p : Plan ν) (hu : p.u = 0 ∨ p.u = p.w)
    (hm : 0 < m) (hn : 0 < n)
    (ha : (m : ℝ) ≤ (2^k:ℝ)^p.w) (hb : (n : ℝ) ≤ (2^k:ℝ)^p.t) :
    HasPart (2^k) p.u (span ν - p.u) (m*n) := by
  rcases hu with hu | hu
  · have hh := size_mul ha hb
    rw [p.split] at hh
    rw [hu,sub_zero]
    exact ⟨1,by simp [(Nat.mul_pos hm hn).ne'],by simp,by simpa using hh⟩
  rw [hu,show span ν - p.w = p.t by linarith [p.split]]
  exact divide_right hm hn ha hb

variable {r D : ℕ} {P : Finset ℕ} {j : Fin r → ℕ}

structure Rows {ι : Type*} (k : ℕ) (v : ι → ℝ) (g : ι → ArithmeticFunction ℂ) : Prop where
  bounded : ∀ i n, ‖g i n‖ ≤ 1
  size : ∀ i, Length k (v i) (g i)
  rough : ∀ i, Rough k (g i)

theorem rows_of_bin (f : Frame k D P) (hk : 0 < k)
    (hrough : ∀ p ∈ P, p ∉ r3Primes (2^k)) {g : Fin r → ArithmeticFunction ℂ}
    (hg : ∀ i n, ‖g i n‖ ≤ 1 ∧ (g i n ≠ 0 → n ∈ primeBin P (j i))) :
    Rows k (fun i => tagWeight k (j i)) g := by
  refine ⟨fun i n => (hg i n).1,?_,?_⟩
  · intro i n hn
    obtain ⟨hp,he⟩ := mem_filter.mp ((hg i n).2 hn)
    have hh := bin_covers hk (f.cap n hp)
    rw [bin,he] at hh
    exact hh
  intro i n hn
  have hm := (mem_filter.mp ((hg i n).2 hn)).1
  have hp := f.prime _ hm
  refine support_iff.mpr ⟨hp.pos,?_⟩
  intro a ha h
  rw [(Nat.prime_dvd_prime_iff_eq ha hp).mp h]
  exact hrough _ hm

namespace Rows
variable {ι : Type*} {v : ι → ℝ} {g : ι → ArithmeticFunction ℂ}
variable (hrows : Rows k v g)
include hrows

theorem rough_list (l : List ι) : Rough k (l.map g).prod := by
  induction l with
  | nil => exact rough_one k
  | cons i l ih => exact (hrows.rough i).mul ih

theorem length_list (l : List ι) : Length k (mass v l) (l.map g).prod := by
  induction l with
  | nil => simpa using length_one k
  | cons i l ih => simpa using (hrows.size i).mul ih

theorem bound_list (l : List ι) : Bounded l.length (l.map g).prod :=
  convolution_box_norm_le_divisors_pow l g hrows.bounded

end Rows
end WangS4.Pack

end
end

section

/-!
A trilinear extension of the prime-box Fourier argument used in
FouvryIwaniec1983GoldbachUpperBound34over9.SieveRegions, from
logtrusoul's Dyadic2kLitRiNarrowStripSieve (Apache-2.0). The prime
factors are kept separate until the plan has selected the three lists.
-/

noncomputable section
namespace WangS4.Pack
open WangS1 WangS1.Split
open Finset Dyadic2k.RI Goldbach.Dyadic2k.HighModulus
open scoped Classical

private def point (n : ℕ) (z : ℂ) : ArithmeticFunction ℂ where
  toFun d := if d = n ∧ d ≠ 0 then z else 0
  map_zero' := by simp

private theorem point_mul {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (z w : ℂ) :
    point m z * point n w = point (m*n) (z*w) := by
  ext d
  rw [convolution_apply]
  by_cases hd : d = m*n
  · subst d
    have hm' : m ∈ (m*n).divisors := Nat.mem_divisors.mpr
      ⟨dvd_mul_right _ _, (Nat.mul_pos hm hn).ne'⟩
    rw [sum_eq_single_of_mem m hm' (fun a _ ha => by simp [point,ha])]
    simp [Nat.mul_div_cancel_left _ hm,point,hm.ne',hn.ne']
  refine Eq.trans (sum_eq_zero ?_) (by simp [point,hd])
  intro a ha
  by_cases he : a = m
  · subst a
    have h : d/m ≠ n := fun e => hd (by rw [←e,Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors ha)])
    simp [point,h]
  simp [point,he]

private theorem point_prod {ι : Type*} (S : Finset ι) (x : ι → ℕ) (z : ι → ℂ)
    (hx : ∀ i ∈ S, 0 < x i) :
    ∏ i ∈ S, point (x i) (z i) = point (∏ i ∈ S, x i) (∏ i ∈ S, z i) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [prod_empty]
    ext d
    simp only [ArithmeticFunction.one_apply,point]
    split <;> simp_all
  | insert i S hi ih =>
    have h := fun j (hj : j ∈ S) => hx j (mem_insert_of_mem hj)
    rw [prod_insert hi,prod_insert hi,prod_insert hi,ih h,point_mul
      (hx i (mem_insert_self ..)) (prod_pos h)]

private theorem sum_eval {ι : Type*} (S : Finset ι) (f : ι → ArithmeticFunction ℂ) (n : ℕ) :
    (∑ i ∈ S, f i) n = ∑ i ∈ S, f i n := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih => rw [sum_insert hi,sum_insert hi,add_apply,ih]

private def row (S : Finset ℕ) (c : ℕ → ℂ) : ArithmeticFunction ℂ :=
  ∑ p ∈ S, point p (c p)

private theorem row_apply (S : Finset ℕ) (c : ℕ → ℂ) (n : ℕ) :
    row S c n = if n ∈ S ∧ n ≠ 0 then c n else 0 := by
  rw [row,sum_eval]
  by_cases hn : n ∈ S
  · rw [sum_eq_single_of_mem n hn (fun p _ hp => by simp [point,Ne.symm hp])]
    simp [point,hn]
  rw [sum_eq_zero (fun p hp => by simp [point,show n ≠ p from fun h => hn (h ▸ hp)])]
  simp [hn]

private theorem row_prod {r : ℕ} (S : Fin r → Finset ℕ) (c : Fin r → ℕ → ℂ)
    (hp : ∀ i p, p ∈ S i → 0 < p) (n : ℕ) :
    (∏ i, row (S i) (c i)) n =
      ∑ x ∈ Fintype.piFinset S, (∏ i, c i (x i)) * (if n = ∏ i, x i then 1 else 0) := by
  unfold row
  rw [prod_univ_sum,sum_eval]
  refine sum_congr rfl fun x hx => ?_
  have h (i : Fin r) (_ : i ∈ univ) : 0 < x i := hp i _ (Fintype.mem_piFinset.mp hx i)
  rw [point_prod univ x (fun i => c i (x i)) h]
  by_cases hn : n = ∏ i, x i
  · simp [point,hn,(prod_pos h).ne']
  simp [point,hn]

variable {r k D : ℕ} {P : Finset ℕ} {j : Fin r → ℕ}

abbrev Grid (k r : ℕ) := RosserRow r → ZMod (rosserGridModulus (2^k) r)

theorem fourier_tuple (h₂ : 2 ≤ D) (hD : D ≤ 2^k) (hP : ∀ p ∈ P, p.Prime)
    (hP' : ∀ p ∈ P, p ≤ 2^k) (t : Bool) (j : Fin r → ℕ) :
    ∃ (w : Grid k r → ℂ) (g : Grid k r → Fin r → ArithmeticFunction ℂ),
      (∑ a, ‖w a‖) ≤ (3 + 2 * Real.log (rosserGridModulus (2^k) r)) ^ Fintype.card (RosserRow r) ∧
      (∀ a i n, ‖g a i n‖ ≤ 1 ∧ (g a i n ≠ 0 → n ∈ primeBin P (j i))) ∧
      ∀ d, rosserBoxCount P j D t d = ∑ a, w a * (∏ i, g a i) d := by
  let H := 2^k
  let U := rosserGridScale H r
  let T := rowCutoff H D U (r := r)
  let v := rowCoordinate H U t (r := r)
  let S (i : Fin r) := primeBin P (j i)
  have hp (i p) (hm : p ∈ S i) : 0 < p ∧ p ≤ H :=
    ⟨(hP _ (mem_filter.mp hm).1).pos,hP' _ (mem_filter.mp hm).1⟩
  obtain ⟨ht,hv⟩ := rosser_grid_size (r := r) (h₂.trans hD)
    h₂ hD t
  obtain ⟨w,hw,hw'⟩ := multiple_box_cuts (ι := Fin r) T ht
  let c (a : Grid k r) (i : Fin r) (p : ℕ) := ∏ t, boxPhase (a t) (v t i p)
  let g (a : Grid k r) (i : Fin r) := row (S i) (c a i)
  refine ⟨w,g,hw,?_,?_⟩
  · intro a i n
    rw [show g a i = row (S i) (c a i) from rfl,row_apply]
    split
    · rename_i h
      exact ⟨by simp [c,norm_prod,boxPhase,ZMod.stdAddChar_apply],fun _ => h.1⟩
    exact ⟨by simp,fun h => False.elim (h rfl)⟩
  intro d
  rw [rosserBoxCount_eq_mask t P j h₂ hD
    (fun p hp => ⟨hP p hp,hP' p hp⟩)]
  unfold maskedPrimeBox
  calc
    _ = ∑ x ∈ Fintype.piFinset S,
        (∑ a, w a * ∏ i, c a i (x i)) * (if d = ∏ i, x i then 1 else 0) := by
      refine sum_congr rfl fun x hx => ?_
      rw [hw' (fun t i => v t i (x i))
        (hv x (fun i => hp i _ (Fintype.mem_piFinset.mp hx i)))]
    _ = _ := by
      simp_rw [g,row_prod S _ (fun i p hm => (hp i p hm).1)]
      simp only [sum_mul,mul_sum,mul_assoc]
      rw [sum_comm]

def Series (k r : ℕ) (A : (Fin r → ℝ) → Prop) (f : ℕ → ℂ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (w : ι → ℂ)
    (v : ι → Fin r → ℝ) (g : ι → Fin r → ArithmeticFunction ℂ),
    (∑ a, ‖w a‖) ≤ rosserExpansionCost (2^k) r ∧
    (∀ a, Rows k (v a) (g a) ∧ A (v a)) ∧
    ∀ d, f d = ∑ a, w a * (∏ j, g a j) d

variable {E : ℕ} {t : Bool}
  {B : Finset (Fin r → ℕ)} {A : (Fin r → ℝ) → Prop}

theorem expansion_nonneg (k r : ℕ) : 0 ≤ rosserExpansionCost (2^k) r := by
  have hlog : 0 ≤ Real.log (rosserGridModulus (2^k) r) :=
    Real.log_nonneg (by exact_mod_cast NeZero.pos (rosserGridModulus (2^k) r))
  unfold rosserExpansionCost
  positivity

theorem series_of_boxes (f : Frame k D P) (hk : 0 < k)
    (h₂ : 2 ≤ E) (hE : E ≤ 2^k)
    (hrough : ∀ p ∈ P, p ∉ r3Primes (2^k))
    (hB : B ⊆ boxProfiles P (2^k) r E t)
    (hA : ∀ j ∈ B, A (fun a => tagWeight k (j a))) :
    Series k r A (fun d => ∑ j ∈ B, rosserBoxCount P j E t d) := by
  choose w g hw hg he using fourier_tuple (r := r) h₂ hE f.prime f.cap' t
  let F := ↥B × Grid k r
  refine ⟨F,inferInstance,fun a => w a.1.val a.2,
    fun a b => tagWeight k (a.1.val b),fun a => g a.1.val a.2,?_,?_,?_⟩
  · have hcnt : B.card ≤ (Nat.log 2 (2^k)+1)^r := by
      refine (card_le_card hB).trans ((card_le_card (filter_subset ..)).trans_eq ?_)
      simp [Fintype.card_piFinset,prod_const]
    have hlog : 0 ≤ Real.log (rosserGridModulus (2^k) r) :=
      Real.log_nonneg (by exact_mod_cast NeZero.pos (rosserGridModulus (2^k) r))
    unfold F
    rw [Fintype.sum_prod_type]
    refine (sum_le_sum (fun j _ => hw j.val)).trans ?_
    rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_coe,rosserExpansionCost]
    refine mul_le_mul (by exact_mod_cast hcnt) ?_ (by positivity) (by positivity)
    exact le_mul_of_one_le_left (by positivity) (by norm_num)
  · exact fun a => ⟨rows_of_bin f hk hrough (hg a.1.val a.2),hA _ a.1.property⟩
  intro d
  dsimp only
  unfold F
  rw [Fintype.sum_prod_type,← sum_attach B]
  exact sum_congr rfl fun j _ => he j.val d

theorem boxes_real (B : Finset (Fin r → ℕ)) (P : Finset ℕ) (D d : ℕ) (t : Bool) :
    (∑ j ∈ B, rosserBoxCount P j D t d).im = 0 := by
  rw [Complex.im_sum]
  apply sum_eq_zero
  intro j _
  rw [rosserBoxCount,Complex.im_sum]
  apply sum_eq_zero
  intro x _
  split <;> simp

end WangS4.Pack

end
end

section

/-! Uniformity in the cell, the fixed mark weight, and the two sieve levels. -/
noncomputable section
namespace WangS4
open Finset Filter WangSieve Dyadic2k.RI
open WangS1 (FlexSplit)

def Splittings (η : ℝ) : Prop :=
  ∃ J : ℕ, 1 ≤ J ∧ ∀ᶠ k : ℕ in atTop,
    ∀ L : ℕ, 2 ≤ L → 2^k ≤ 2*L → L ≤ 2^k →
    ∀ Q : Finset ℕ, Q ⊆ largeQ η L →
    ∀ seed : ArithmeticFunction ℝ, (∀ n, smallLevel L < n → seed n = 0) →
    (∀ n, |seed n| ≤ 1) →
    ∀ m : ℝ, 25/128 ≤ m → m ≤ 29/100 →
    ∀ w : ArithmeticFunction ℝ, (∀ n, w n ≠ 0 → (n:ℝ) ≤ (L:ℝ)^m) →
    (∀ n, |w n| ≤ 1) →
      (∀ D : ℕ, 2 ≤ D → (D:ℝ) ≤ (L:ℝ)^(54522/100000-m) → m ≤ 1/4 →
        FlexSplit J k (↑(w * (seed * goodUpper (fun _ => bad k m) Q D)) : ℕ → ℝ)) ∧
      (∀ D : ℕ, 2 ≤ D → (D:ℝ) ≤ (L:ℝ)^(52/100-m) → 1/4 ≤ m →
        FlexSplit J k (↑(w * (seed * rosserArithmeticWeight Q D true)) : ℕ → ℝ)) ∧
      (∀ D : ℕ, 2 ≤ D → (D:ℝ) ≤ (L:ℝ)^upperExp → m ≤ 1/4 →
        ∀ Q' : Finset ℕ, Q' ⊆ band η upperCut L →
        FlexSplit J k (↑(w * (seed *
          (marked (fun _ => bad k m) 0 Q * rosserArithmeticWeight Q' D true))) : ℕ → ℝ))

end WangS4

end
end

section

noncomputable section
namespace WangS4.Pack
open Finset Filter WangSieve Dyadic2k.RI Goldbach.Dyadic2k.HighModulus

theorem block_half {L k : ℕ} (h2 : 2 ≤ L) (hl : 2^k ≤ 2*L)
    {x : ℝ} (hx : 0 ≤ x) : ((2^k:ℕ) : ℝ)^(x/2) ≤ (L:ℝ)^x := by
  have hs : 2^k ≤ L^2 := hl.trans (by rw [sq]; exact Nat.mul_le_mul_right _ h2)
  refine (Real.rpow_le_rpow (by positivity) (show ((2^k:ℕ):ℝ) ≤ (L:ℝ)^2 by
    exact_mod_cast hs) (show 0 ≤ x/2 by positivity)).trans_eq ?_
  rw [← Real.rpow_natCast_mul (by positivity)]
  congr 1
  push_cast
  ring

theorem rough_cut {x : ℝ} (hx : 0 < x) :
    ∀ᶠ k : ℕ in atTop, (ablRoughPrimeBound ((2^k:ℕ) : ℝ) : ℝ) ≤ ((2^k:ℕ) : ℝ)^x := by
  have hd : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hlog := Real.tendsto_log_atTop.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hd)
  have hh := Real.tendsto_log_atTop.comp hlog
  filter_upwards [hh.eventually_ge_atTop 1,hh.eventually_ge_atTop (1/x)] with k h1 h2
  let H := ((2^k:ℕ):ℝ)
  change 1 ≤ Real.log (Real.log H) at h1
  change 1/x ≤ Real.log (Real.log H) at h2
  have hH : 1 ≤ H := by unfold H; exact_mod_cast (one_le_pow₀ (by decide : 1 ≤ (2:ℕ)) (n := k))
  refine (Nat.floor_le (show 0 ≤ ablRoughCutoff H by unfold ablRoughCutoff; positivity)).trans ?_
  change ablRoughCutoff H ≤ H^x
  rw [ablRoughCutoff,Real.rpow_def_of_pos (zero_lt_one.trans_le hH),Real.exp_le_exp,
    div_le_iff₀ (pow_pos (zero_lt_one.trans_le h1) 2),mul_assoc]
  refine le_mul_of_one_le_right (Real.log_nonneg hH) ?_
  rw [mul_comm]
  exact (div_le_iff₀ hx).mp (h2.trans (by nlinarith))

theorem block_cost (R : ℕ) :
    ∃ J : ℕ, 4+R+2+(4+R+2)+1 ≤ J ∧ ∀ᶠ k : ℕ in atTop,
      8 * (∑ r : Fin (R+1), rosserExpansionCost (2^k) r.val) ≤ (1+(k:ℝ))^J := by
  obtain ⟨C,_,hc⟩ := rosserWholeCost_dyadic R
  let m := (R+1)^2
  refine ⟨max (4+R+2+(4+R+2)+1) (m+1),le_max_left _ _,?_⟩
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (8*C)] with k hk
  calc
    _ ≤ 8 * (C * (1+(k:ℝ))^m) := mul_le_mul_of_nonneg_left (hc k) (by norm_num)
    _ ≤ (1+(k:ℝ))^(m+1) := by
      rw [← mul_assoc,pow_succ']
      exact mul_le_mul_of_nonneg_right (hk.trans (le_add_of_nonneg_left zero_le_one)) (by positivity)
    _ ≤ _ := pow_le_pow_right₀ (le_add_of_nonneg_right (Nat.cast_nonneg _)) (le_max_right _ _)

theorem price (R : ℕ) (hR : 4 ≤ R) :
    ∃ J : ℕ, 4+R+2+(4+R+2)+1 ≤ J ∧ ∀ᶠ k : ℕ in atTop,
      (∑ r : Fin (R+1), 8 * rosserExpansionCost (2^k) r.val) ≤ (1+(k:ℝ))^J ∧
      (∑ r : Fin (R+1), 8 * rosserExpansionCost (2^k) 4 *
        rosserExpansionCost (2^k) r.val) ≤ (1+(k:ℝ))^J := by
  obtain ⟨j,hj,hc⟩ := block_cost R
  refine ⟨j+j,by omega,?_⟩
  filter_upwards [hc] with k hk
  let C (r : Fin (R+1)) := rosserExpansionCost (2^k) r.val
  have hc' (r : Fin (R+1)) (_ : r ∈ univ) : 0 ≤ C r := expansion_nonneg k r.val
  have hs : 0 ≤ ∑ r, C r := sum_nonneg hc'
  let d : Fin (R+1) := ⟨4,Nat.lt_succ_of_le hR⟩
  have hl : C d ≤ ∑ r, C r := single_le_sum hc' (mem_univ d)
  have hv : C d ≤ (1+(k:ℝ))^j := hl.trans
    ((le_mul_of_one_le_left hs (by norm_num : (1:ℝ) ≤ 8)).trans hk)
  constructor
  · rw [← mul_sum]
    exact hk.trans (pow_le_pow_right₀ (le_add_of_nonneg_right (Nat.cast_nonneg _)) (by omega))
  rw [← mul_sum, mul_right_comm, pow_add]
  exact mul_le_mul hk hv (expansion_nonneg k 4) (by positivity)

variable {k L D : ℕ} {P : Finset ℕ} {η x m : ℝ}

theorem make_frame (hL : 2 ≤ L) (hu : L ≤ 2^k) (hP : P ⊆ largeQ η L)
    (h₂ : 2 ≤ D) (hD : (D:ℝ) ≤ (L:ℝ)^x) (hx : x ≤ 1) :
    Frame k D P := by
  have h1 : (1:ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hs {a : ℝ} (ha : a ≤ 1) : (L:ℝ)^a ≤ L :=
    (Real.rpow_le_rpow_of_exponent_le h1 ha).trans_eq (Real.rpow_one _)
  have hdn : D ≤ L := by exact_mod_cast hD.trans (hs hx)
  refine ⟨h₂,hdn.trans hu,fun p h => (band_info (hP h)).1,
    fun p h => (band_info (hP h)).2,?_,?_⟩
  · exact fun p h => (band_mem.mp (hP h)).2.2.2.2.trans
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hu) (by norm_num))
  intro p hp
  exact (Nat.cast_le (α := ℝ) |>.mp
    ((band_mem.mp (hP hp)).2.2.2.2.trans (hs (by norm_num)))).trans hu

def liftSeed (s : ArithmeticFunction ℝ) : ArithmeticFunction ℂ :=
  ⟨fun n => (s n : ℂ), by simp⟩

theorem lift_mul (s w : ArithmeticFunction ℝ) :
    liftSeed (w*s) = liftSeed w * liftSeed s := by
  ext n
  change ((w*s) n : ℂ) = _
  rw [convolution_apply,convolution_apply,Complex.ofReal_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [Complex.ofReal_mul]
  rfl

theorem lift_bound {s : ArithmeticFunction ℝ} (h : ∀ n, |s n| ≤ 1) :
    Bounded 0 (liftSeed s) := by
  intro n
  change ‖(s n:ℂ)‖ ≤ _
  simpa using h n

theorem seed_bounds (hu : L ≤ 2^k) (hm : 25/128 ≤ m)
    (s w : ArithmeticFunction ℝ)
    (hs : ∀ n, smallLevel L < n → s n = 0) (hb : ∀ n, |s n| ≤ 1)
    (hw : ∀ n, w n ≠ 0 → (n:ℝ) ≤ (L:ℝ)^m) (hb' : ∀ n, |w n| ≤ 1) :
    Bounded 1 (liftSeed (w*s)) ∧ Length k (m+1/100000) (liftSeed (w*s)) := by
  have hl : Length k (1/100000) (liftSeed s) := by
    intro n hn
    have he : n ≤ smallLevel L := le_of_not_gt (fun h => hn (by simp [liftSeed,hs _ h]))
    exact (Nat.cast_le.mpr he).trans
      ((Nat.floor_le (by positivity : 0 ≤ (L:ℝ)^(1/100000:ℝ))).trans
        (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hu) (by norm_num)))
  have hl' : Length k m (liftSeed w) := by
    intro n hn
    have hw' : w n ≠ 0 := fun h => hn (by simp [liftSeed,h])
    exact (hw n hw').trans (Real.rpow_le_rpow (by positivity)
      (by exact_mod_cast hu) (by linarith))
  rw [lift_mul]
  exact ⟨convolution_norm_le_divisors_pow (lift_bound hb') (lift_bound hb),hl'.mul hl⟩

end WangS4.Pack

end
end

section

noncomputable section
namespace WangS4.Pack
open WangS1 WangS1.Split
open Finset Dyadic2k.RI Goldbach.Dyadic2k.HighModulus

def FlexExpansion (k J : ℕ) (ν : ℝ) (c : ℕ → ℝ) (C : ℝ) : Prop :=
  ∃ (N : ℕ) (b : Fin N → ℝ) (α β : Fin N → ℕ → ℝ),
    (∑ i, |b i|) ≤ C ∧
    (∀ i, APFactor J k ν (α i) (β i) ∧ (Shape (2^k) J ν (β i) ∨ LeanRight (2^k) ν (α i) (β i))) ∧
    ∀ r, c r = ∑ i, b i * divisorConvolution (α i) (β i) r

variable {k J : ℕ} {ν C C' : ℝ} {c c' : ℕ → ℝ}

theorem FlexExpansion.mk {ι : Type*} [Fintype ι] (b : ι → ℝ) (α β : ι → ℕ → ℝ)
    (h : (∑ i, |b i|) ≤ C)
    (hf : ∀ i, APFactor J k ν (α i) (β i) ∧ (Shape (2^k) J ν (β i) ∨ LeanRight (2^k) ν (α i) (β i)))
    (he : ∀ r, c r = ∑ i, b i * divisorConvolution (α i) (β i) r) :
    FlexExpansion k J ν c C := by
  classical
  let e := (Fintype.equivFin ι).symm
  refine ⟨_,b ∘ e,α ∘ e,β ∘ e,?_,fun i => hf (e i),?_⟩
  · change (∑ i, |b (e i)|) ≤ _
    rwa [e.sum_comp (fun i => |b i|)]
  intro r
  exact (he r).trans (e.sum_comp (fun i => b i * divisorConvolution (α i) (β i) r)).symm

theorem FlexExpansion.sum {ι : Type*} [Fintype ι] (a : ι → ℕ → ℝ) (d : ι → ℝ)
    (h : ∀ i, FlexExpansion k J ν (a i) (d i)) :
    FlexExpansion k J ν (fun n => ∑ i, a i n) (∑ i, d i) := by
  classical
  choose N b A B hb hf he using h
  apply FlexExpansion.mk (fun i : Σ j, Fin (N j) => b i.1 i.2)
    (fun i => A i.1 i.2) (fun i => B i.1 i.2)
  · rw [Fintype.sum_sigma]
    exact sum_le_sum fun i _ => hb i
  · exact fun i => hf i.1 i.2
  intro r
  rw [Fintype.sum_sigma]
  exact sum_congr rfl fun i _ => he i r

theorem FlexExpansion.transfer (h : FlexExpansion k J ν c C) (hle : C ≤ C')
    (he : ∀ n, c' n = c n) : FlexExpansion k J ν c' C' := by
  obtain ⟨N,b,A,B,hb,hf,heq⟩ := h
  exact ⟨N,b,A,B,hb.trans hle,hf,fun n => (he n).trans (heq n)⟩

theorem FlexExpansion.scale (h : FlexExpansion k J ν c C) (s : ℝ) (hs : |s| = 1) :
    FlexExpansion k J ν (fun n => s * c n) C := by
  obtain ⟨N,b,A,B,hb,hf,heq⟩ := h
  refine ⟨N,fun i => s*b i,A,B,?_,hf,?_⟩
  · simpa only [abs_mul,hs,one_mul]
  intro r
  simp only [heq,mul_sum,mul_assoc]

abbrev Choice := Bool × Bool × Bool

def comp (i : Bool) (z : ℂ) : ℝ := if i then z.im else z.re

def unit (i : Bool) : ℂ := if i then Complex.I else 1

def signed (v : Choice) (z : ℂ) :=
  (z * unit v.1 * unit v.2.1 * unit v.2.2).re

theorem comp_le (i : Bool) (z : ℂ) : |comp i z| ≤ ‖z‖ := by
  cases i
  · exact Complex.abs_re_le_norm _
  exact Complex.abs_im_le_norm _

theorem signed_le (v : Choice) (z : ℂ) : |signed v z| ≤ ‖z‖ := by
  have hu (i : Bool) : ‖unit i‖ = 1 := by cases i <;> simp [unit]
  exact (Complex.abs_re_le_norm _).trans_eq (by simp [hu])

theorem real_triple (z a b c : ℂ) :
    (z * (a * (b*c))).re =
      ∑ v : Choice, signed v z * (comp v.1 a * (comp v.2.1 b * comp v.2.2 c)) := by
  simp only [Choice,Fintype.sum_prod_type,Fintype.sum_bool,signed,unit,comp,ite_true,
    Bool.false_eq_true,ite_false,Complex.mul_re,Complex.mul_im,
    Complex.I_re,Complex.I_im,Complex.one_re,Complex.one_im]
  ring

variable {M : ℕ} {f g h : ArithmeticFunction ℂ}

def coord (i : Bool) (f : ArithmeticFunction ℂ) : ArithmeticFunction ℝ where
  toFun n := comp i (f n)
  map_zero' := by cases i <;> simp [comp]

theorem coord_zero (i : Bool) {n : ℕ} (h : coord i f n ≠ 0) : f n ≠ 0 := by
  intro he
  exact h (by cases i <;> simp [coord,comp,he])

theorem coord_le (i : Bool) (hf : Bounded M f) (n : ℕ) :
    |coord i f n| ≤ (n.divisors.card:ℝ)^M := (comp_le i _).trans (hf n)

theorem conv_apply_real (g h : ArithmeticFunction ℝ) (n : ℕ) :
    divisorConvolution g h n = (g*h) n := (convolution_apply _ _ _).symm

def output (v : Choice) (g h : ArithmeticFunction ℂ) : ℕ → ℝ :=
  divisorConvolution (coord v.2.1 g) (coord v.2.2 h)

theorem conv_coord (v : Choice) (z : ℂ) (n : ℕ) :
    signed v z * divisorConvolution (coord v.1 f) (output v g h) n =
    ∑ a ∈ n.divisors, ∑ b ∈ (n/a).divisors,
      signed v z * (comp v.1 (f a) * (comp v.2.1 (g b) * comp v.2.2 (h (n/a/b)))) := by
  simp only [divisorConvolution,output,coord,mul_sum]
  rfl

theorem expand_coord (z : ℂ) (n : ℕ) :
    (z * (f*(g*h)) n).re =
      ∑ v : Choice, signed v z * divisorConvolution (coord v.1 f) (output v g h) n := by
  simp_rw [conv_coord]
  rw [convolution_apply,mul_sum,Complex.re_sum,sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [convolution_apply,mul_sum,mul_sum,Complex.re_sum,sum_comm]
  exact sum_congr rfl fun b _ => real_triple _ _ _ _

theorem prepared_real (hp : Prepared M k ν f g h) (hJ : M+M+1 ≤ J) (v : Choice) :
    APFactor J k ν (coord v.1 f) (output v g h) ∧ Shape (2^k) J ν (output v g h) := by
  obtain ⟨hf,hg,hh,hl,hr,ht,p,hw,hu,hd⟩ := hp
  have hJ' : M ≤ J := by omega
  have hβ (n : ℕ) : |output v g h n| ≤ (n.divisors.card:ℝ)^J := by
    rw [output,conv_apply_real]
    have hb := convolution_abs_le_divisors_pow (coord_le v.2.1 hg) (coord_le v.2.2 hh) n
    by_cases hn : n = 0
    · subst n; simp
    have hc : (1:ℝ) ≤ n.divisors.card := by
      exact_mod_cast (show 1 ≤ n.divisors.card from card_pos.mpr ⟨1, by simp [hn]⟩)
    exact hb.trans (pow_le_pow_right₀ hc hJ)
  constructor
  · refine ⟨fun n => ⟨coord_le v.1 (hf.mono hJ') n,hβ n⟩,?_⟩
    intro n
    constructor
    · intro he
      by_contra hn
      apply he.not_ge
      exact Nat.le_floor (by simpa using hl n (coord_zero v.1 hn))
    intro he
    by_contra hn
    unfold output divisorConvolution at hn
    obtain ⟨a,ha,hne⟩ := exists_ne_zero_of_sum_ne_zero hn
    have hx := size_mul (hw _ (coord_zero v.2.1 (left_ne_zero_of_mul hne)))
      (hu _ (coord_zero v.2.2 (right_ne_zero_of_mul hne)))
    rw [p.split,Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors ha)] at hx
    exact he.not_ge (Nat.le_floor (by simpa using hx))
  refine ⟨p,coord v.2.1 g,coord v.2.2 h,fun n =>
    ⟨coord_le _ (hg.mono hJ') n,coord_le _ (hh.mono hJ') n⟩,?_,?_,?_,rfl⟩
  · intro n hn
    have he := coord_zero v.2.1 hn
    exact ⟨hr n he,by simpa using hw n he⟩
  · intro n hn
    have he := coord_zero v.2.2 hn
    exact ⟨ht n he,by simpa using hu n he⟩
  intro a b ha hb
  exact hd _ _ (coord_zero v.2.1 ha) (coord_zero v.2.2 hb)

theorem packet (hp : Prepared M k ν f g h) (hJ : M+M+1 ≤ J) (z : ℂ) :
    FlexExpansion k J ν (fun n => (z * (f*(g*h)) n).re) (8*‖z‖) := by
  refine FlexExpansion.mk (fun v : Choice => signed v z) (fun v => coord v.1 f)
    (fun v => output v g h) ?_ (fun i => ⟨(prepared_real hp hJ i).1,Or.inl (prepared_real hp hJ i).2⟩) (fun n => expand_coord z n)
  refine (sum_le_sum (fun i _ => signed_le i z)).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,card_univ]
  norm_num [Choice,Fintype.card_prod]

end WangS4.Pack

end
end

section

/-!
Exponents used for the three pieces of a descending upper-sieve box.
The seed and the prime mark are reserved on the left. On the right we can use the first
factor as a divisor, or leave the divisor equal to one.
-/
noncomputable section

namespace WangS4.Pack
open Goldbach.Dyadic2k.HighModulus
open WangS1

def left (ν : ℝ) : ℝ := hbSplit ν - 1/100000

def quota (m ν : ℝ) : ℝ := left ν - m

theorem split_cost (ν : ℝ) :
    ν - 1/8000 ≤ hbSplit ν ∧ hbSplit ν ≤ ν := by
  unfold hbSplit
  split <;> constructor <;> linarith

theorem level_cost (ν : ℝ) : left ν + span ν = 54524 / 100000 := by
  unfold left span level
  ring

theorem long_values {ν : ℝ} (h : 454425/1000000 ≤ ν) :
    left ν = ν - 135/1000000 ∧ span ν = 545375/1000000 - ν ∧
    freq ν = 90625/1000000 := by
  have hs : hbSplit ν = ν - 1/8000 := ite_eq_right (by linarith)
  unfold left freq span level
  rw [hs]
  constructor
  · ring
  constructor <;> ring

def Direct (ν y : ℝ) : Prop :=
  ∃ p : Plan ν, (p.u = 0 ∨ p.u = p.w) ∧ (y = p.w ∨ y = p.t)

theorem Direct.flip {ν y : ℝ} (h : Direct ν y) : Direct ν (span ν - y) := by
  obtain ⟨p,hp,he⟩ := h
  refine ⟨p,hp,?_⟩
  rcases he with rfl | rfl
  · right; linarith [p.split]
  · left; linarith [p.split]

theorem wholeRight {ν u : ℝ} (_hν : 333/1000 ≤ ν)
    (hu : 0 ≤ u) (hu' : u ≤ 9/100)
    (hl : 4 * freq ν + 2 * (ν - hbSplit ν) + 2 * slack - ν ≤ u)
    (hh : u + span ν ≤ 1 - 2 * ν - slack)
    (he : u ≤ span ν) :
    ∃ p : Plan ν, p.u = u ∧ p.w = span ν ∧ p.t = 0 := by
  exact ⟨⟨u,span ν,0,hu,hu.trans he,le_rfl,add_zero _,hu',he,
    Or.inl ⟨hh,by linarith⟩⟩,rfl,rfl,rfl⟩

theorem shortPlan {ν u : ℝ} (hν : 333/1000 ≤ ν) (hν' : ν ≤ 372/1000)
    (h : (ν ≤ 363/1000 ∧ 39/1000 ≤ u ∧ u ≤ 9/100) ∨
         (363/1000 ≤ ν ∧ 1/100 ≤ u ∧ u ≤ 8/100)) :
    ∃ p : Plan ν, p.u = u ∧ p.w = span ν ∧ p.t = 0 := by
  have hs : hbSplit ν = ν - 1/100000 := ite_eq_left (by linarith)
  have hu : 0 ≤ u := by rcases h with ⟨_,h,_⟩ | ⟨_,h,_⟩ <;> linarith
  have hu' : u ≤ 9/100 := by rcases h with ⟨_,_,h⟩ | ⟨_,_,h⟩ <;> linarith
  apply wholeRight hν hu hu'
  all_goals
    simp only [freq,span,level,slack,hs]
    rcases h with ⟨a,b,c⟩ | ⟨a,b,c⟩ <;> linarith

theorem mediumPlan {ν : ℝ} (hν : 372/1000 ≤ ν) (hν' : ν ≤ 454425/1000000) :
    Direct ν 0 := by
  have hb := (split_cost ν).1
  have hp : ∃ p : Plan ν, p.u = 0 ∧ p.w = span ν ∧ p.t = 0 := by
    apply wholeRight (by linarith : 333/1000 ≤ ν) le_rfl (by norm_num)
    all_goals
      simp only [freq,span,level,slack]
      linarith [(split_cost ν).2]
  obtain ⟨p,hp,_,ht⟩ := hp
  exact ⟨p,Or.inl hp,Or.inr ht.symm⟩

theorem directW {ν y : ℝ} (hn : 454425/1000000 ≤ ν)
    (hy : 0 ≤ y) (hs : y ≤ span ν)
    (hl : 72695/100000 - 3*ν/2 ≤ y)
    (hh : y ≤ 9998/10000 - 2*ν) : Direct ν y := by
  obtain ⟨hl',hs',hf⟩ := long_values hn
  unfold left at hl'
  have hw : 0 + y ≤ 1 - 2*ν - slack := by unfold slack; linarith
  have hq : 2*freq ν + span ν - ν/2 + (ν - hbSplit ν) + slack ≤ 0/2 + y := by
    unfold slack
    linarith
  exact ⟨⟨0,y,span ν - y,le_rfl,hy,sub_nonneg.mpr hs,by ring,by norm_num,
    hy.trans hs,Or.inl ⟨hw,hq⟩⟩,Or.inl rfl,Or.inl rfl⟩

theorem directT {ν y : ℝ} (hn : 454425/1000000 ≤ ν)
    (hy : 0 ≤ y) (hs : y ≤ span ν)
    (hl : ν - 454425/1000000 ≤ y)
    (hh : y ≤ ν/2 - 181575/1000000) : Direct ν y := by
  have hv := (long_values hn).2.1
  have he := directW hn (sub_nonneg.mpr hs) (sub_le_self _ hy)
    (by linarith) (by linarith)
  simpa using he.flip

theorem symmetricW {ν y : ℝ} (hn : 454425/1000000 ≤ ν)
    (hy : 0 ≤ y) (hs : y ≤ span ν)
    (hl : 14539/30000 - ν ≤ y)
    (hh : y ≤ 4999/10000 - ν) : Direct ν y := by
  obtain ⟨hl',hs',hf⟩ := long_values hn
  unfold left at hl'
  have hw : y + y ≤ 1 - 2*ν - slack := by unfold slack; linarith
  have hq : 2*freq ν + span ν - ν/2 + (ν - hbSplit ν) + slack ≤ y/2 + y := by
    unfold slack
    linarith
  exact ⟨⟨y,y,span ν - y,hy,hy,sub_nonneg.mpr hs,by ring,by linarith,hs,
    Or.inl ⟨hw,hq⟩⟩,Or.inr rfl,Or.inl rfl⟩

theorem endPlan {ν : ℝ} (hn : 14539/30000 ≤ ν) (hn' : ν ≤ 1/2) : Direct ν 0 := by
  by_cases h : 492/1000 ≤ ν
  · have hs := span_nonneg hn'
    exact ⟨⟨0,0,span ν,le_rfl,le_rfl,hs,zero_add _,by norm_num,hs,
      Or.inr ⟨h,rfl,rfl⟩⟩,Or.inl rfl,Or.inl rfl⟩
  · exact directW (by linarith) le_rfl (span_nonneg hn') (by linarith) (by linarith)

theorem direct_range {ν y : ℝ} (hn : 454425/1000000 ≤ ν)
    (hn' : ν ≤ 14539/30000)
    (hl : min (ν-454425/1000000) (14539/30000-ν) ≤ y)
    (hh : y ≤ span ν - min (ν-454425/1000000) (14539/30000-ν)) : Direct ν y := by
  let a : ℝ := min (ν-454425/1000000) (14539/30000-ν)
  have h0 : 0 ≤ a := le_min (by linarith) (by linarith)
  have hs := (long_values hn).2.1
  have temp (z : ℝ) (hz : a ≤ z) (hz' : z ≤ span ν/2) : Direct ν z := by
    have hz0 := h0.trans hz
    have hz1 : z ≤ span ν := by linarith
    by_cases h : z < ν - 454425/1000000
    · have hw := (min_le_iff.mp hz).resolve_left (not_le.mpr h)
      by_cases hsmall : z ≤ 4999/10000 - ν
      · exact symmetricW hn hz0 hz1 hw hsmall
      exact directW hn hz0 hz1 (by linarith) (by linarith)
    by_cases h' : z ≤ ν/2 - 181575/1000000
    · exact directT hn hz0 hz1 (le_of_not_gt h) h'
    exact directW hn hz0 hz1 (by linarith) (by linarith)
  rcases le_total y (span ν/2) with h | h
  · exact temp _ hl h
  have hy : a ≤ span ν-y := by unfold a; linarith
  simpa using (temp _ hy (by linarith)).flip

end WangS4.Pack

end
end

section

noncomputable section
namespace WangS4.Pack
open WangS1 WangS1.Split

variable {α : Type*} {v : α → ℝ} {xs ys : List α} {m ν y a b : ℝ}

/-- The second mode uses the entire right side as W, while retaining a
divisor of prescribed size inside it. -/
def Packed (v : α → ℝ) (m ν : ℝ) (xs : List α) : Prop :=
  ∃ (p : Plan ν) (l s t : List α),
    xs.Perm (l ++ s ++ t) ∧ mass v l ≤ quota m ν ∧
      ((mass v s ≤ p.w ∧ mass v t ≤ p.t ∧ (p.u = 0 ∨ p.u = p.w)) ∨
       (mass v s ≤ p.u ∧ mass v t ≤ p.w - p.u ∧ p.t = 0))

def Put (v : α → ℝ) (m ν y : ℝ) (xs : List α) : Prop :=
  ∃ l s t : List α, xs.Perm (l ++ s ++ t) ∧ mass v l ≤ quota m ν ∧
    mass v s ≤ y ∧ mass v t ≤ span ν - y

theorem Put.direct (h : Put v m ν y xs) (hy : Direct ν y) : Packed v m ν xs := by
  obtain ⟨l,s,t,hp,hl,hs,ht⟩ := h
  obtain ⟨p,hu,h⟩ := hy
  rcases h with rfl | rfl
  · exact ⟨p,l,s,t,hp,hl,Or.inl ⟨hs,by linarith [p.split],hu⟩⟩
  refine ⟨p,l,t,s,hp.trans ?_,hl,Or.inl ⟨by linarith [p.split],hs,hu⟩⟩
  simpa only [List.append_assoc] using List.perm_append_comm.append_left l

theorem Put.hidden (h : Put v m ν y xs)
    (hy : ∃ p : Plan ν, p.u = y ∧ p.w = span ν ∧ p.t = 0) : Packed v m ν xs := by
  obtain ⟨l,s,t,hp,hl,hs,ht⟩ := h
  obtain ⟨p,hu,hw,he⟩ := hy
  exact ⟨p,l,s,t,hp,hl,Or.inr ⟨hu ▸ hs,by rw [hw,hu]; exact ht,he⟩⟩

theorem reserve {l z s t : List α} (h : Room v (quota m ν + span ν) (l ++ z ++ s ++ t))
    (hl : mass v l ≤ quota m ν) (hz : mass v z ≤ span ν - y) (hs : mass v s ≤ y)
    (he : y ≤ mass v s ∨ t = []) : Put v m ν y (l ++ z ++ s ++ t) := by
  have aux : ∃ l' z' : List α, t.Perm (l' ++ z') ∧
      mass v l' ≤ quota m ν - mass v l ∧ mass v z' ≤ span ν - y - mass v z := by
    rcases he with he | rfl
    · refine Room.pack (h.tail.mono ?_) (by linarith) (by linarith)
      rw [mass_append,mass_append]
      linarith
    exact ⟨[],[],List.Perm.nil,by rw [mass_nil]; linarith,by rw [mass_nil]; linarith⟩
  obtain ⟨l',z',hp,hl',hz'⟩ := aux
  refine ⟨l ++ l',s,z ++ z',?_,by rw [mass_append]; linarith,hs,by rw [mass_append]; linarith⟩
  simp only [List.append_assoc]
  apply List.Perm.append_left
  refine ((hp.append_left s).append_left z).trans ?_
  have h1 := (List.perm_append_comm_assoc (z ++ s) l' z')
  have h2 := (List.perm_append_comm_assoc z s z').append_left l'
  simp only [List.append_assoc] at h1
  exact h1.trans h2

theorem reserve_prefix {l z t : List α}
    (h : Room v (quota m ν + span ν) (l ++ z ++ t))
    (hl : mass v l ≤ quota m ν) (hz : mass v z ≤ span ν - b)
    (ha : 0 ≤ a) (hb : 2 * a ≤ b)
    (ht : ∀ x ∈ t, 0 ≤ v x ∧ v x ≤ b)
    (hd : t.Pairwise (fun x y => v y ≤ v x)) :
    ∃ y : ℝ, a ≤ y ∧ y ≤ b ∧ Put v m ν y (l ++ z ++ t) := by
  obtain ⟨s,t',rfl,hs,he⟩ := small_prefix ha hb ht hd
  let y := max a (mass v s)
  have hy : y ≤ b := max_le (by linarith) hs
  refine ⟨y,le_max_left _ _,hy,?_⟩
  rw [← List.append_assoc] at h ⊢
  exact reserve h hl (by linarith) (le_max_right _ _)
    (he.imp_left (fun e => max_le e le_rfl))

theorem reserve_sub {l s t : List α} (h : Room v (quota m ν + span ν) (l ++ s ++ t))
    (hl : mass v l ≤ quota m ν) (hd : Direct ν (mass v s)) : Packed v m ν (l ++ s ++ t) := by
  have hu : mass v s ≤ span ν := by
    obtain ⟨p,_,he⟩ := hd
    rcases he with he | he <;> linarith [p.split,p.w₀,p.t₀]
  have hh := reserve (m := m) (ν := ν) (l := l) (z := []) (s := s) (t := t)
    (by simpa using h) hl (by rw [mass_nil]; linarith) le_rfl (Or.inl le_rfl)
  simpa using hh.direct hd

theorem reserve_zero (h : Room v (quota m ν + span ν) xs)
    (hl : 0 ≤ quota m ν) (hd : Direct ν 0) : Packed v m ν xs := by
  have h' : Direct ν (mass v ([] : List α)) := by simpa
  simpa using reserve_sub (v := v) (l := []) (s := []) (t := xs)
    (by simpa) (by simpa) h'

def Slender (v : α → ℝ) (m ν : ℝ) (xs : List α) : Prop :=
  4399/10000 ≤ ν ∧ ∃ l r : List α, xs.Perm (l++r) ∧
    mass v l ≤ quota m ν ∧ mass v r ≤ span ν ∧
    m + mass v l + 1/100000 + 5*mass v r ≤ 19998/10000 - 5*ν/2

def Flexible (v : α → ℝ) (m ν : ℝ) (xs : List α) : Prop :=
  Packed v m ν xs ∨ Slender v m ν xs

theorem cut_one (xs : List α) (i : ℕ) :
    xs.take i ++ (xs.drop i).take 1 ++ xs.drop (i+1) = xs := by
  rw [List.append_assoc,← List.drop_drop,List.take_append_drop,List.take_append_drop]

theorem weight_one (i : ℕ) : mass v ((xs.drop i).take 1) = term v xs i := by
  by_cases hi : i < xs.length
  · rw [List.drop_eq_getElem_cons hi,term_eq hi]
    simp only [List.take_succ_cons,List.take_zero,mass_cons,mass_nil,add_zero]
  rw [List.drop_eq_nil_of_le (le_of_not_gt hi),term_nil (le_of_not_gt hi)]
  simp

end WangS4.Pack

end
end

section

noncomputable section
namespace WangS4.Pack
open WangS1 WangS1.Split
open Finset Dyadic2k.RI Goldbach.Dyadic2k.HighModulus

variable {k : ℕ} {m ν : ℝ}
  {seed : ArithmeticFunction ℂ}

theorem prepare_list {ι : Type*} {v : ι → ℝ} {g : ι → ArithmeticFunction ℂ}
    {xs : List ι} (hg : Rows k v g) (hs : Bounded 1 seed) (hl : Length k (m + 1/100000) seed)
    (hp : Packed v m ν xs) :
    ∃ f W T : ArithmeticFunction ℂ, Prepared (xs.length+2) k ν f W T ∧
      f * (W*T) = seed * (xs.map g).prod := by
  obtain ⟨p,l,s,t,he,ha,hw⟩ := hp
  let f := seed * (l.map g).prod
  let A := (s.map g).prod
  let B := (t.map g).prod
  have hlen : l.length + s.length + t.length = xs.length := by
    simpa [Nat.add_assoc] using he.length_eq.symm
  have hf : Bounded (xs.length+2) f := by
    have ht : Bounded (1+l.length+1) f :=
      convolution_norm_le_divisors_pow hs (hg.bound_list l)
    exact ht.mono (by omega)
  have hf' : Length k (hbSplit ν) f :=
    (hl.mul (hg.length_list l)).mono (by unfold quota left at ha; linarith)
  have hmul : f * (A*B) = seed * (xs.map g).prod := by
    have hh := (he.map g).prod_eq
    rw [List.map_append,List.map_append,List.prod_append,List.prod_append] at hh
    unfold f A B
    rw [hh]
    ac_rfl
  rcases hw with ⟨h₁,h₂,hu⟩ | ⟨h₁,h₂,ht⟩
  · have hA : Length k p.w A := (hg.length_list s).mono h₁
    have hB : Length k p.t B := (hg.length_list t).mono h₂
    refine ⟨f,A,B,⟨hf,(hg.bound_list s).mono (by omega),(hg.bound_list t).mono (by omega),
      hf',hg.rough_list s,hg.rough_list t,p,hA,hB,?_⟩,hmul⟩
    intro a b ha hb
    exact direct_divisor p hu (hg.rough_list s a ha).1 (hg.rough_list t b hb).1
      (hA a ha) (hB b hb)
  have hAB : A*B = ((s++t).map g).prod := by simp [A,B]
  have hab : Bounded (xs.length+2) (A*B) := by
    rw [hAB]
    exact (hg.bound_list _).mono (by rw [List.length_append]; omega)
  have hone : Bounded (xs.length+2) 1 := by
    simpa using (hg.bound_list []).mono (by simp : ([] : List ι).length ≤ xs.length+2)
  have hA : Length k p.u A := (hg.length_list s).mono h₁
  have hB : Length k (p.w-p.u) B := (hg.length_list t).mono h₂
  have hB' : Length k (span ν-p.u) B := hB.mono (by linarith [p.split])
  refine ⟨f,A*B,1,⟨hf,hab,hone,hf',(hg.rough_list s).mul (hg.rough_list t),rough_one k,
    p,(hA.mul hB).mono (by linarith),by rw [ht]; exact length_one k,?_⟩,
    by rw [mul_one,hmul]⟩
  intro a b ha hb
  obtain ⟨i,j,rfl,hi,hj⟩ := split_mul ha
  rw [one_value hb,mul_one]
  exact divide_right (hg.rough_list s i hi).1 (hg.rough_list t j hj).1
    (hA i hi) (hB' j hj)

end WangS4.Pack

end
end

section

noncomputable section
namespace WangS4.Pack
open WangS1 WangS1.Split
open Finset Dyadic2k.RI Goldbach.Dyadic2k.HighModulus

variable {J M k : ℕ} {m x y ν : ℝ} {f g s : ArithmeticFunction ℂ}

def sign2 (v : Bool × Bool) (z : ℂ) := signed (v.1,v.2,false) z

theorem real_pair (z a b : ℂ) :
    (z*(a*b)).re = ∑ v : Bool × Bool, sign2 v z * (comp v.1 a * comp v.2 b) := by
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,sign2,signed,unit,comp,
    ite_true,Bool.false_eq_true,ite_false,Complex.mul_re,Complex.mul_im,
    Complex.I_re,Complex.I_im,Complex.one_re,Complex.one_im]
  ring

theorem size_fifth {q r : ℕ} (hq : (q : ℝ) ≤ (2^k:ℝ)^x) (hr : (r:ℝ) ≤ (2^k:ℝ)^y)
    (he : x + 5*y ≤ 19998/10000 - 5*ν/2) :
    (q:ℝ) * (r:ℝ)^5 ≤ ((2^k:ℕ):ℝ)^(19998/10000 - 5*ν/2) := by
  rw [Nat.cast_pow,Nat.cast_ofNat]
  refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) he)
  rw [Real.rpow_add (by positivity),mul_comm 5,Real.rpow_mul (by positivity),
    show (5 : ℝ) = ↑(5:ℕ) by norm_num, Real.rpow_natCast]
  exact mul_le_mul hq (pow_le_pow_left₀ (by positivity) hr _) (by positivity) (by positivity)

theorem pair_packet (hf : Bounded J f) (hg : Bounded J g)
    (hl : Length k x f) (hr : Length k y g) (hr' : Rough k g)
    (hx : x ≤ hbSplit ν) (hy : y ≤ span ν)
    (hn : 4399/10000 ≤ ν) (he : x+5*y ≤ 19998/10000 - 5*ν/2) (z : ℂ) :
    FlexExpansion k J ν (fun n => (z*(f*g) n).re) (8*‖z‖) := by
  refine FlexExpansion.mk (fun v : Bool × Bool => sign2 v z)
    (fun v => coord v.1 f) (fun v => coord v.2 g) ?_ ?_ ?_
  · refine (sum_le_sum (fun i _ => signed_le (i.1,i.2,false) z)).trans ?_
    rw [sum_const,nsmul_eq_mul,card_univ]
    exact mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _)
  · intro v
    refine ⟨⟨fun n => ⟨coord_le _ hf n,coord_le _ hg n⟩,?_⟩,Or.inr ?_⟩
    · intro n
      constructor
      · intro h
        by_contra h'
        exact h.not_ge (Nat.le_floor (by simpa using hl.mono hx n (coord_zero v.1 h')))
      intro h
      by_contra h'
      exact h.not_ge (Nat.le_floor (by simpa using hr.mono hy n (coord_zero v.2 h')))
    exact ⟨hn,fun n h => hr' n (coord_zero _ h),fun q r hq hrr =>
      size_fifth (hl q (coord_zero _ hq)) (hr r (coord_zero _ hrr)) he⟩
  intro n
  rw [convolution_apply,mul_sum,Complex.re_sum]
  simp only [divisorConvolution,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl (fun a _ => real_pair _ _ _)

theorem flex_packet {ι : Type*} {v : ι → ℝ} {a : ι → ArithmeticFunction ℂ} {xs : List ι}
    (ha : Rows k v a) (hs : Bounded 1 s) (hl : Length k (m+1/100000) s)
    (hp : Flexible v m ν xs) (hJ : xs.length+2+(xs.length+2)+1 ≤ J) (z : ℂ) :
    FlexExpansion k J ν (fun n => (z * (s * (xs.map a).prod) n).re) (8*‖z‖) := by
  rcases hp with hp | ⟨hn,l,r,hperm,hx,hy,he⟩
  · obtain ⟨f,g,h,ht,hh⟩ := prepare_list ha hs hl hp
    rw [← hh]
    exact packet ht hJ z
  have hlen : xs.length = l.length + r.length := by simpa using hperm.length_eq
  have hmul : s * (xs.map a).prod = (s * (l.map a).prod) * (r.map a).prod := by
    rw [(hperm.map a).prod_eq,List.map_append,List.prod_append,mul_assoc]
  have hf : Bounded (1+l.length+1) (s * (l.map a).prod) :=
    convolution_norm_le_divisors_pow hs (ha.bound_list l)
  rw [hmul]
  exact pair_packet (hf.mono (by omega)) ((ha.bound_list r).mono (by omega))
    (hl.mul (ha.length_list l)) (ha.length_list r) (ha.rough_list r)
    (by unfold quota left at hx; linarith) hy hn (by linarith) z

end WangS4.Pack

end
end
