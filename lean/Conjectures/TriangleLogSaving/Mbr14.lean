import Mathlib

open Finset
noncomputable section
namespace T14
variable {d : ℕ}
abbrev X (d : ℕ) := Fin d → Bool
abbrev S (d : ℕ) := Finset (Fin d)
def w (a b : Bool) : ℝ := if a && b then -1 else 1
def ch (A : S d) (x : X d) := ∏ i, w (decide (i ∈ A)) (x i)
def M (f : X d → ℝ) (A : S d) (x : X d) :=
  ∑ y, if ∀ i ∈ A, y i = x i then f y else 0
lemma sign (A : S d) (x : X d) : ch A x = 1 ∨ ch A x = -1 := by
  apply abs_eq (by norm_num : (0:ℝ) ≤ 1) |>.mp
  rw [ch, Finset.abs_prod]
  exact prod_eq_one fun i _ => by unfold w; split <;> simp
lemma total (x : X d) : ch univ x = (-1:ℝ)^((univ.filter fun i => x i = true).card % 2) := by
  simp [ch,w, ← prod_filter]
  generalize (univ.filter fun i => x i = true).card = n
  conv_lhs => rw [← Nat.mod_add_div n 2, pow_add, pow_mul]
  norm_num
lemma compl (A : S d) (x : X d) : ch Aᶜ x = ch univ x * ch A x := by
  rw [ch, ch, ch, ← prod_mul_distrib]
  exact prod_congr rfl fun i _ => by
    by_cases h : i ∈ A <;> cases e : x i <;> simp [w,h]
lemma factor (B A : S d) (x : X d) :
    M (ch B) A x = ∏ i, ∑ b : Bool, if i ∈ A → b = x i then w (decide (i ∈ B)) b else 0 := by
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro y _
  rw [Fintype.prod_ite_zero]
  split <;> simp_all [ch]
lemma cancel (B A : S d) (x : X d) (h : ¬ B ⊆ A) : M (ch B) A x = 0 := by
  obtain ⟨i,hi,ha⟩ := Finset.not_subset.mp h
  rw [factor]
  exact prod_eq_zero (mem_univ i) (by simp [w,hi,ha])
lemma flat (A : S d) (x : X d) : M (fun _ => 1) A x = (2:ℝ)^Aᶜ.card := by
  have he : (fun _ : X d => (1:ℝ)) = ch ∅ := by ext; simp [ch,w]
  rw [he, factor, ← prod_const, show Aᶜ = univ.filter (fun i => i ∉ A) by ext; simp, prod_filter]
  exact prod_congr rfl fun i _ => by
    by_cases h : i ∈ A <;> cases e : x i <;> simp [w,h]

abbrev Z (d : ℕ) := Fin d → Fin 3
def K (a b : Bool) (z : Fin 3) : ℝ := if a.toNat + 1 = b.toNat + z.val then 1 else 0
def L (a b : Bool) (z : Fin 3) :=
  ∑ x : Bool, ∑ y : Bool, K x y z * (w a x * w b y)
lemma localSum (a b : Bool) :
    (∑ z, |L a b z|) = if a = b then 4 else 2 := by
  cases a <;> cases b <;> simp only [Fin.sum_univ_succ,L,Fintype.sum_bool] <;> norm_num [K,w]
def R (f g : X d → ℝ) (z : Z d) :=
  ∑ x, ∑ y, if ∀ i, (x i).toNat + 1 = (y i).toNat + (z i).val then f x * g y else 0
lemma tensor (A B : S d) (z : Z d) :
    R (ch A) (ch B) z = ∏ i, L (decide (i ∈ A)) (decide (i ∈ B)) (z i) := by
  unfold L
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro x _
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro y _
  rw [prod_mul_distrib, prod_mul_distrib]
  unfold K
  rw [Fintype.prod_boole]
  split <;> simp_all [ch]
def N (d : ℕ) := (2:ℝ)^d
lemma np (d : ℕ) : 0 < N d := by unfold N; positivity
lemma bound (A B C : S d) (h : ∀ i ∈ C, i ∈ A ↔ i ∉ B) :
    (∑ z, |R (ch A) (ch B) z|) ≤ N d ^ 2 / 2^C.card := by
  simp only [tensor, Finset.abs_prod]
  rw [← Fintype.prod_sum (fun i z => |L (decide (i ∈ A)) (decide (i ∈ B)) z|)]
  have he : N d ^ 2 / 2^C.card = ∏ i, ((4:ℝ) / if i ∈ C then 2 else 1) := by
    rw [prod_div_distrib, ← prod_filter]
    simp [N]
    rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
  rw [he]
  refine prod_le_prod₀ (fun i _ => sum_nonneg fun _ _ => abs_nonneg _) ?_
  intro i _
  rw [localSum]
  by_cases hc : i ∈ C
  · specialize h i hc
    by_cases hb : i ∈ B <;> simp [h,hb,hc] <;> norm_num
  · rw [ite_eq_right hc]; split <;> norm_num

def F (A B C : S d) (x : X d) :=
  ch ∅ x + ch A x / 5 + ch B x / 5 + ch C x / 5
def G (A B C : S d) (x : X d) :=
  ch univ x + ch Aᶜ x / 5 + ch Bᶜ x / 5 + ch Cᶜ x / 5
def P (A B C : S d) (s : ℝ) (x : X d) :=
  (F A B C x + s * G A B C x) / N d
lemma empty (x : X d) : ch ∅ x = 1 := by simp [ch,w]
lemma form (A B C : S d) (s : ℝ) (x : X d) :
    P A B C s x = (1 + s * ch univ x) *
      (1 + ch A x / 5 + ch B x / 5 + ch C x / 5) / N d := by
  unfold P F G
  rw [empty,compl,compl,compl]
  ring
lemma marginal (A B C U : S d) (s : ℝ) (x : X d) :
    M (P A B C s) U x =
    (2^Uᶜ.card + M (ch A) U x / 5 + M (ch B) U x / 5 + M (ch C) U x / 5 +
    s * (M (ch univ) U x + M (ch Aᶜ) U x / 5 + M (ch Bᶜ) U x / 5 +
    M (ch Cᶜ) U x / 5)) / N d := by
  rw [← flat U x]
  unfold M
  simp only [div_eq_mul_inv, sum_mul, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  split <;> simp [P,F,G,empty,div_eq_mul_inv]
def Small (d : ℕ) (A : S d) := d / 4 ≤ A.card ∧ A.card ≤ d / 3 + 2
lemma ratio (U : S d) : (2:ℝ)^Uᶜ.card / N d = 1 / 2^U.card := by
  have h : Uᶜ.card + U.card = d := by simp
  rw [div_eq_div_iff (np d).ne' (by positivity), ← pow_add, h, one_mul,N]
lemma uniform {A B C U : S d} (hd : 100 ≤ d)
    (a : Small d A) (b : Small d B) (c : Small d C) (s : ℝ)
    (hu : U.card ≤ d/10) (x : X d) :
    M (P A B C s) U x = 1 / 2^U.card := by
  unfold Small at *
  have kill (V : S d) (hv : d/4 ≤ V.card) : M (ch V) U x = 0 :=
    cancel V U x fun h => by have := card_le_card h; omega
  rw [marginal,kill A a.1,kill B b.1,kill C c.1,kill univ (by simp; omega),
    kill Aᶜ (by rw [card_compl,Fintype.card_fin]; omega),
    kill Bᶜ (by rw [card_compl,Fintype.card_fin]; omega),
    kill Cᶜ (by rw [card_compl,Fintype.card_fin]; omega)]
  simpa using ratio U

lemma lower {A B C : S d} {s : ℝ} (hs : s = 1 ∨ s = -1) (x : X d) :
    (1 + s * ch univ x) * (2/5) / N d ≤ P A B C s x := by
  rw [form]
  apply div_le_div_of_nonneg_right _ (np d).le
  apply mul_le_mul_of_nonneg_left
  · have hh (U : S d) : -1 ≤ ch U x := by rcases sign U x with h|h <;> linarith
    linarith [hh A,hh B,hh C]
  · rcases hs with rfl|rfl <;> rcases sign univ x with h|h <;> norm_num [h]
lemma mlower {A B C U : S d} {s : ℝ} (hs : s = 1 ∨ s = -1)
    (hu : U ≠ univ) (x : X d) :
    (2:ℝ)^Uᶜ.card * (2/5) / N d ≤ M (P A B C s) U x := by
  have h := cancel univ U x (by simpa using hu)
  calc
    _ = (M (fun _ => 1) U x + s * M (ch univ) U x) * (2/5) / N d := by rw [h,flat]; ring
    _ ≤ _ := by
      unfold M
      rw [mul_sum, ← sum_add_distrib, sum_mul, div_eq_mul_inv, sum_mul]
      apply sum_le_sum
      intro y _
      split
      · rw [← div_eq_mul_inv]; exact lower hs y
      · simp
lemma mass {f : X d → ℝ} (hf : (∑ x, f x) = 1) (U : S d) (hu : U ≠ univ) (s : ℝ) :
    (∑ x, (1 - s * ch univ x) * M f U x) = 2^Uᶜ.card := by
  unfold M
  simp only [mul_sum]
  rw [sum_comm]
  conv_rhs => rw [← mul_one ((2:ℝ)^_), ← hf, mul_sum]
  apply sum_congr rfl
  intro y _
  have h := cancel univ U y (by simpa using hu)
  conv_rhs => rw [show (2:ℝ)^Uᶜ.card = M (fun _ => 1) U y - s * M (ch univ) U y by rw [flat,h]; ring]
  unfold M
  rw [mul_sum, ← sum_sub_distrib, sum_mul]
  apply sum_congr rfl
  intro x _
  by_cases e : ∀ i ∈ U, y i = x i
  · have e' : ∀ i ∈ U, x i = y i := fun i hi => (e i hi).symm
    rw [ite_eq_left e,ite_eq_left e',ite_eq_left e']
  · have e' : ¬ ∀ i ∈ U, x i = y i := fun q => e fun i hi => (q i hi).symm
    simp [e,e']
lemma cut {A B C U : S d} {s : ℝ} (hs : s = 1 ∨ s = -1)
    (h : (∑ x, P A B C s x) = 1) (hn : ∀ x, 0 ≤ P A B C s x)
    (hu : U.Nonempty) (hv : U ≠ univ) :
    1/10 ≤ (∑ x, |P A B C s x - M (P A B C s) U x * M (P A B C s) Uᶜ x|)/2 := by
  let f := P A B C s
  let k := (2:ℝ)^Uᶜ.card * (2/5) / N d
  have hh : Uᶜ ≠ univ := by simpa using hu.ne_empty
  have he : k * (∑ x, (1 - s * ch univ x) * M f Uᶜ x) = 2/5 := by
    rw [mass h _ hh, compl_compl]
    unfold k
    have hc : Uᶜ.card + U.card = d := by simp
    rw [div_mul_eq_mul_div, mul_right_comm, ← pow_add,hc]
    unfold N
    field_simp
  have ht : k * (∑ x, (1 - s * ch univ x) * M f Uᶜ x) ≤
      2 * ∑ x, |f x - M f U x * M f Uᶜ x| := by
    rw [mul_sum,mul_sum]
    apply sum_le_sum
    intro x _
    have hp : 0 ≤ M f Uᶜ x := sum_nonneg fun y _ => by split; exact hn y; exact le_rfl
    have hl : k * M f Uᶜ x ≤ M f U x * M f Uᶜ x :=
      mul_le_mul_of_nonneg_right (mlower hs hv x) hp
    have hz : s * ch univ x = 1 ∨ s * ch univ x = -1 := by
      rcases hs with rfl|rfl <;> rcases sign univ x with t|t <;> norm_num [t]
    rcases hz with t|t
    · rw [t]; simp
    · have h0 : f x = 0 := by unfold f; rw [form,t]; ring
      rw [t,h0,zero_sub,abs_neg]
      linarith [le_abs_self (M f U x * M f Uᶜ x)]
  rw [he] at ht
  change 1/10 ≤ (∑ x, |f x - M f U x * M f Uᶜ x|)/2
  linarith

lemma partition {A B C : S d} (h : ∀ i, (i ∈ A ∧ i ∉ B ∧ i ∉ C) ∨
    (i ∉ A ∧ i ∈ B ∧ i ∉ C) ∨ (i ∉ A ∧ i ∉ B ∧ i ∈ C)) (x : X d) :
    ch univ x = ch A x * ch B x * ch C x := by
  unfold ch
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rcases h i with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩ <;> simp [a,b,c,w]
lemma cap {A B C : S d} (h : ∀ x, ch univ x = ch A x * ch B x * ch C x)
    (x : X d) : P A B C (-1) x ≤ (12/5) / N d := by
  rw [form,h]
  apply div_le_div_of_nonneg_right _ (np d).le
  rcases sign A x with a|a <;> rcases sign B x with b|b <;>
    rcases sign C x with c|c <;> norm_num [a,b,c]
def W (A B C : S d) (x : X d) :=
  (1 + ch A x + ch B x + ch C x + (ch univ x + ch Aᶜ x + ch Bᶜ x + ch Cᶜ x)) / N d
lemma witness {A B C : S d} (h : ∀ x, ch univ x = ch A x * ch B x * ch C x)
    (x y : X d) : W A B C x / 5 ≤ |P A B C 1 x - P A B C (-1) y| +
      (P A B C 1 x - P A B C (-1) y) := by
  by_cases e : ch A x = 1 ∧ ch B x = 1 ∧ ch C x = 1
  · obtain ⟨a,b,c⟩ := e
    have t : W A B C x / 5 ≤ 2 * (P A B C 1 x - (12/5) / N d) := by
      unfold W
      rw [form,compl,compl,compl,h,a,b,c]; exact le_of_eq (by ring)
    linarith [cap h y,le_abs_self (P A B C 1 x - P A B C (-1) y)]
  · have t : W A B C x = 0 := by
      unfold W
      rw [compl,compl,compl,h]
      apply div_eq_zero_iff.mpr
      left
      rcases sign A x with a|a <;> rcases sign B x with b|b <;>
        rcases sign C x with c|c <;> first | exact (e ⟨a,b,c⟩).elim | norm_num [a,b,c]
    rw [t]
    linarith [neg_le_abs (P A B C 1 x - P A B C (-1) y)]
lemma Wsum {A B C : S d} (hd : 100 ≤ d)
    (a : Small d A) (b : Small d B) (c : Small d C) : (∑ x, W A B C x) = 1 := by
  unfold Small at *
  have kill (V : S d) (hv : d/4 ≤ V.card) : (∑ x, ch V x) = 0 := by
    simpa [M] using cancel V ∅ (fun _ => false) (fun h => by have := card_le_card h; rw [card_empty] at this; omega)
  unfold W
  simp only [div_eq_mul_inv, ← sum_mul, sum_add_distrib]
  rw [kill A a.1,kill B b.1,kill C c.1,kill univ (by simp; omega),
    kill Aᶜ (by rw [card_compl,Fintype.card_fin]; omega),
    kill Bᶜ (by rw [card_compl,Fintype.card_fin]; omega),
    kill Cᶜ (by rw [card_compl,Fintype.card_fin]; omega)]
  have he : (∑ _ : X d, (1:ℝ)) = N d := by simp [N,X]
  rw [he]; simp [(np d).ne']
lemma far {A B C : S d} (h : ∀ x, ch univ x = ch A x * ch B x * ch C x)
    (hw : (∑ x, W A B C x) = 1) (hm : ∀ s, (∑ x, P A B C s x) = 1)
    (σ : Equiv.Perm (Fin d)) (b : X d) :
    1/10 ≤ (∑ x, |P A B C 1 x - P A B C (-1) (fun i => xor (x (σ i)) (b i))|)/2 := by
  let e : X d ≃ X d := {
    toFun := fun x i => xor (x (σ i)) (b i)
    invFun := fun y i => xor (y (σ.symm i)) (b (σ.symm i))
    left_inv := by intro x; ext i; simp
    right_inv := by intro x; ext i; simp }
  have t := sum_le_sum (s := univ) (fun x _ => witness h x (e x))
  simp only [sum_add_distrib,sum_sub_distrib,Equiv.sum_comp e,hm,div_eq_mul_inv,← sum_mul,hw] at t
  change 1/10 ≤ (∑ x, |P A B C 1 x - P A B C (-1) (e x)|)/2
  linarith

def H (f g : X d → ℝ) := ∑ z, |R f g z|
def add (f g : X d → ℝ) (x : X d) := f x + g x / 5
lemma ha (f g k : X d → ℝ) : H (add f g) k ≤ H f k + H g k ∧
    H k (add f g) ≤ H k f + H k g := by
  have aux (a b c : ℝ) (e : a = b + c / 5) : |a| ≤ |b| + |c| := by
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 5)]
    linarith [abs_nonneg c]
  constructor <;> unfold H <;> rw [← sum_add_distrib] <;> apply sum_le_sum <;>
    intro z _ <;> apply aux <;> unfold R <;>
    simp only [div_eq_mul_inv, sum_mul, ← sum_add_distrib] <;>
    apply sum_congr rfl <;> intro x _ <;> apply sum_congr rfl <;> intro y _ <;>
    unfold add <;> split <;> ring
def pack (f g k l : X d → ℝ) := add (add (add f g) k) l
lemma hp (f g k l t : X d → ℝ) :
    H (pack f g k l) t ≤ H f t + H g t + H k t + H l t ∧
    H t (pack f g k l) ≤ H t f + H t g + H t k + H t l := by
  unfold pack
  constructor <;> linarith only [ha f g t, ha (add f g) k t, ha (add (add f g) k) l t]
def E (d : ℕ) := N d ^ 2 / 2^(d/4)
lemma pair {A B : S d} (hd : 100 ≤ d)
    (a : A.card ≤ d/3+2) (b : B.card ≤ d/3+2) :
    H (ch A) (ch Bᶜ) ≤ E d ∧ H (ch Bᶜ) (ch A) ≤ E d := by
  let C := (A ∪ B)ᶜ
  have hc : d/4 ≤ C.card := by
    unfold C
    rw [card_compl,Fintype.card_fin]
    have := card_union_le A B
    omega
  have h : N d ^ 2 / 2^C.card ≤ E d := by
    unfold E
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (pow_le_pow_right₀ (by norm_num) hc)
  constructor
  · refine (bound A Bᶜ C ?_).trans h
    intro i hi
    simp [C] at hi
    simp [hi.1,hi.2]
  · refine (bound Bᶜ A C ?_).trans h
    intro i hi
    simp [C] at hi
    simp [hi.1,hi.2]
lemma both {A B C : S d} (hd : 100 ≤ d)
    (a : Small d A) (b : Small d B) (c : Small d C) :
    H (F A B C) (G A B C) + H (G A B C) (F A B C) ≤ 32 * E d := by
  have ze : (∅ : S d).card ≤ d/3+2 := by simp
  have one (V : S d) (v : V.card ≤ d/3+2) :
      H (ch V) (G A B C) ≤ 4 * E d ∧ H (G A B C) (ch V) ≤ 4 * E d := by
    have t := hp (ch (∅ : S d)ᶜ) (ch Aᶜ) (ch Bᶜ) (ch Cᶜ) (ch V)
    change H (ch V) (pack (ch univ) (ch Aᶜ) (ch Bᶜ) (ch Cᶜ)) ≤ _ ∧
      H (pack (ch univ) (ch Aᶜ) (ch Bᶜ) (ch Cᶜ)) (ch V) ≤ _
    have u := pair hd v ze
    rw [compl_empty] at t u
    constructor <;> linarith only [t,u,pair hd v a.2,pair hd v b.2,pair hd v c.2]
  change H (pack (ch ∅) (ch A) (ch B) (ch C)) (G A B C) +
    H (G A B C) (pack (ch ∅) (ch A) (ch B) (ch C)) ≤ _
  linarith only [hp (ch ∅) (ch A) (ch B) (ch C) (G A B C),
    one _ ze,one _ a.2,one _ b.2,one _ c.2]

lemma decay (hd : 100 ≤ d) :
    (32:ℝ) / 2^(d/4) ≤ Real.exp (-(Real.log 2 / 8) * d) := by
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have he (n : ℕ) : (2:ℝ)^n = Real.exp (n * Real.log 2) := by
    rw [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ) < 2)]
  rw [show (32:ℝ) = 2^(5:ℕ) by norm_num, he, he, ← Real.exp_sub, Real.exp_le_exp]
  have h : (d:ℝ) + 40 ≤ 8 * ((d/4 : ℕ):ℝ) := by exact_mod_cast (show d + 40 ≤ 8*(d/4) by omega)
  push_cast
  linarith [mul_le_mul_of_nonneg_right h hl.le]
lemma close {A B C : S d} (hd : 100 ≤ d)
    (a : Small d A) (b : Small d B) (c : Small d C) :
    (∑ z, |R (P A B C 1) (P A B C 1) z - R (P A B C (-1)) (P A B C (-1)) z|)/2 ≤
      Real.exp (-(Real.log 2 / 8) * d) := by
  let f := F A B C
  let g := G A B C
  have e (z : Z d) : R (P A B C 1) (P A B C 1) z - R (P A B C (-1)) (P A B C (-1)) z =
      (R f g z + R g f z) * (2 / N d ^ 2) := by
    unfold R
    simp only [sum_mul,← sum_add_distrib,← sum_sub_distrib]
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro y _
    split
    · unfold P f g; ring
    · ring
  have hn := np d
  have ht : 0 ≤ 2 / N d ^ 2 := by positivity
  simp only [e,abs_mul,abs_of_nonneg ht,← sum_mul]
  have hu : (∑ z, |R f g z + R g f z|) ≤ 32 * E d := by
    refine le_trans ?_ (both hd a b c)
    unfold H
    rw [← sum_add_distrib]
    exact sum_le_sum fun z _ => abs_add_le _ _
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hu ht) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  refine le_trans (le_of_eq ?_) (decay hd)
  unfold E
  field_simp
lemma blocks (hd : 100 ≤ d) : ∃ A B C : S d, Small d A ∧ Small d B ∧ Small d C ∧
    ∀ x, ch univ x = ch A x * ch B x * ch C x := by
  obtain ⟨A,_,ha⟩ := exists_subset_card_eq (show d/3 ≤ (univ : S d).card by simp; omega)
  obtain ⟨B,hb,hb'⟩ := exists_subset_card_eq (show d/3 ≤ Aᶜ.card by
    rw [card_compl,Fintype.card_fin]; omega)
  have dis : Disjoint A B := disjoint_left.mpr fun _ h h' => mem_compl.mp (hb h') h
  refine ⟨A,B,(A ∪ B)ᶜ,by unfold Small; omega,by unfold Small; omega,?_,partition ?_⟩
  · unfold Small
    rw [card_compl,Fintype.card_fin,card_union_of_disjoint dis]
    omega
  · intro i
    by_cases h : i ∈ B
    · exact Or.inr (Or.inl ⟨mem_compl.mp (hb h),h,by simp [h]⟩)
    · by_cases t : i ∈ A <;> simp [h,t]
lemma valid {A B C : S d} {s : ℝ} {n : ℕ} (hs : s = 1 ∨ s = -1)
    (hn : n ≤ 1) (he : s = (-1:ℝ)^n) (x : X d) :
    0 ≤ P A B C s x ∧ (P A B C s x ≠ 0 → (univ.filter fun i => x i = true).card % 2 = n) := by
  constructor
  · refine le_trans ?_ (lower hs x)
    apply div_nonneg _ (np d).le
    rcases hs with rfl|rfl <;> rcases sign univ x with t|t <;> norm_num [t]
  · rw [form,total,he]
    generalize (univ.filter fun i => x i = true).card = k
    have hk : k % 2 = 0 ∨ k % 2 = 1 := by omega
    have h : n = 0 ∨ n = 1 := by omega
    rcases h with rfl|rfl <;> rcases hk with t|t <;> norm_num [t]
end T14
end
open T14
theorem Conjectures.TriangleLogSaving.Mbr14 : (open scoped Classical in
∃ c : ℝ, 0 < c ∧ ∃ d₀ : ℕ, 10 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
let par := fun x : Fin d → Bool => (Finset.univ.filter fun i => x i = true).card % 2
let marg := fun (P : (Fin d → Bool) → ℝ) (A : Finset (Fin d)) (x : Fin d → Bool) =>
 ∑ y, if ∀ i ∈ A, y i = x i then P y else 0
let tv := fun P Q : (Fin d → Bool) → ℝ => (∑ x, |P x-Q x|)/2
let ok := fun (P : (Fin d → Bool) → ℝ) (b : ℕ) =>
 (∀ x, 0 ≤ P x ∧ (P x ≠ 0 → par x = b)) ∧ (∑ x, P x) = 1 ∧
 (∀ A : Finset (Fin d), A.card ≤ d/10 → ∀ x, marg P A x = 1/(2:ℝ)^A.card) ∧
 ∀ A : Finset (Fin d), A.Nonempty → A ≠ Finset.univ →
  1/10 ≤ tv P (fun x => marg P A x * marg P Aᶜ x)
let D := fun (P : (Fin d → Bool) → ℝ) (z : Fin d → Fin 3) =>
 ∑ x, ∑ y, if ∀ i, (x i).toNat + 1 = (y i).toNat + (z i).val then P x * P y else 0
∃ P Q, ok P 0 ∧ ok Q 1 ∧
 (∀ σ : Equiv.Perm (Fin d), ∀ b : Fin d → Bool,
  1/10 ≤ tv P (fun x => Q (fun i => xor (x (σ i)) (b i)))) ∧
 (∑ z, |D P z-D Q z|)/2 ≤ Real.exp (-c*d)) := by
  refine ⟨Real.log 2 / 8,div_pos (Real.log_pos (by norm_num)) (by norm_num),100,by decide,?_⟩
  intro d hd par marg tv ok D
  obtain ⟨A,B,C,a,b,c,h⟩ := blocks hd
  have hm (s : ℝ) : (∑ x, P A B C s x) = 1 := by
    simpa [M] using uniform (U := ∅) hd a b c s (by simp) (fun _ => false)
  have good (s : ℝ) (n : ℕ) (hs : s = 1 ∨ s = -1) (hn : n ≤ 1) (he : s = (-1:ℝ)^n) :
      ok (P A B C s) n := by
    have t := valid (A := A) (B := B) (C := C) hs hn he
    refine ⟨t,hm s,fun U hu x => uniform hd a b c s hu x,?_⟩
    exact fun U hu hv => cut hs (hm s) (fun x => (t x).1) hu hv
  exact ⟨P A B C 1,P A B C (-1),good 1 0 (.inl rfl) (by decide) (by norm_num),
    good (-1) 1 (.inr rfl) (by decide) (by norm_num),far h (Wsum hd a b c) hm,close hd a b c⟩
