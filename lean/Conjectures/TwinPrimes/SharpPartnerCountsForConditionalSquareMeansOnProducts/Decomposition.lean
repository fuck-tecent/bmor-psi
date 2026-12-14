import Mathlib

namespace PartnerCounts
open Finset
noncomputable section

variable {m K : ℕ}

def X (q : Fin m → ℕ) (p : (i : Fin m) → Fin (q i) → ℝ)
    (f : ((i : Fin m) → Fin (q i)) → ℝ) (S : Finset (Fin m)) :=
  let E := fun g : ((i : Fin m) → Fin (q i)) → ℝ => ∑ x, g x * ∏ i, p i (x i)
  E (fun x => (E (fun y => f (fun i => if i ∈ S then y i else x i)))^2)

def val (a : Finset (Fin m) → ℝ) (S : Finset (Fin m)) :=
  ∑ T ∈ (univ : Finset (Fin m)).powerset, if S ⊆ T then a T else 0

def feasible (K : ℕ) (ε : ℝ) (a : Finset (Fin m) → ℝ) :=
  (∀ T, 0 ≤ a T) ∧ (∀ i, val a {i} ≤ 1) ∧ ∀ S, S.card=K → val a S ≤ ε

def price (d r t : ℕ) (ε : ℝ) :=
  ((t:ℝ)+(ε*Nat.choose d r-Nat.choose t r)/Nat.choose t (r-1))/d

abbrev pf_space (q : Fin m → ℕ) := (i : Fin m) → Fin (q i)

section
variable {q : Fin m → ℕ} (p : (i : Fin m) → Fin (q i) → ℝ)

def pf_w (x : pf_space q) : ℝ := ∏ i, p i (x i)

def pf_mix (S : Finset (Fin m)) (x y : pf_space q) : pf_space q :=
  fun i => if i ∈ S then y i else x i

def pf_proj (S : Finset (Fin m)) (f : pf_space q → ℝ) (x : pf_space q) : ℝ :=
  ∑ y, f (pf_mix S x y) * pf_w p y

def pf_sq (f : pf_space q → ℝ) : ℝ := ∑ x, (f x)^2 * pf_w p x

theorem pf_repr (f : pf_space q → ℝ) (S : Finset (Fin m)) :
    X q p f S = pf_sq p (pf_proj p S f) := rfl

theorem pf_total (hp : ∀ i, (∀ x, 0 ≤ p i x) ∧ (∑ x, p i x)=1) :
    (∑ x, pf_w p x) = 1 := by
  unfold pf_w
  rw [← Fintype.prod_sum p]
  exact Finset.prod_eq_one fun i _ => (hp i).2

theorem pf_swap_twice (S : Finset (Fin m)) (x y : pf_space q) :
    pf_mix S (pf_mix S x y) (pf_mix S y x) = x := by
  funext i
  by_cases hi : i ∈ S <;> simp [pf_mix, hi]

def pf_swap (S : Finset (Fin m)) : Equiv.Perm (pf_space q × pf_space q) where
  toFun z := (pf_mix S z.1 z.2, pf_mix S z.2 z.1)
  invFun z := (pf_mix S z.1 z.2, pf_mix S z.2 z.1)
  left_inv z := by simp only [pf_swap_twice]
  right_inv z := by simp only [pf_swap_twice]

theorem pf_swap_mass (S : Finset (Fin m)) (x y : pf_space q) :
    pf_w p (pf_mix S x y) * pf_w p (pf_mix S y x) = pf_w p x * pf_w p y := by
  unfold pf_w
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ S <;> simp [pf_mix, hi, mul_comm]

theorem pf_average (hp : ∀ i, (∀ x, 0 ≤ p i x) ∧ (∑ x, p i x)=1)
    (S : Finset (Fin m)) (f : pf_space q → ℝ) :
    (∑ x, pf_proj p S f x * pf_w p x) = ∑ x, f x * pf_w p x := by
  let G : pf_space q × pf_space q → ℝ := fun z => f z.1 * (pf_w p z.2 * pf_w p z.1)
  calc
    _ = ∑ z, G (pf_swap S z) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => ?_
      unfold pf_proj
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      change f (pf_mix S x y) * pf_w p y * pf_w p x =
        f (pf_mix S x y) * (pf_w p (pf_mix S y x) * pf_w p (pf_mix S x y))
      rw [pf_swap_mass, mul_assoc]
    _ = ∑ z, G z := Equiv.sum_comp (pf_swap S) G
    _ = _ := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => ?_
      change (∑ y, f x * (pf_w p y * pf_w p x)) = f x * pf_w p x
      rw [← Finset.mul_sum, ← Finset.sum_mul, pf_total p hp, one_mul]

theorem pf_comp (hp : ∀ i, (∀ x, 0 ≤ p i x) ∧ (∑ x, p i x)=1)
    (S T : Finset (Fin m)) (f : pf_space q → ℝ) :
    pf_proj p S (pf_proj p T f) = pf_proj p (S ∪ T) f := by
  funext x
  refine Eq.trans ?_ (pf_average p hp T (fun y => f (pf_mix (S ∪ T) x y)))
  refine Finset.sum_congr rfl fun y _ => congrArg (· * pf_w p y) ?_
  refine Finset.sum_congr rfl fun z _ => ?_
  have h : pf_mix T (pf_mix S x y) z = pf_mix (S ∪ T) x (pf_mix T y z) := by
    funext i
    by_cases hi : i ∈ T <;> simp [pf_mix, hi]
  rw [h]

theorem pf_constant (S : Finset (Fin m)) (f : pf_space q → ℝ) (x y : pf_space q) :
    pf_proj p S f (pf_mix S x y) = pf_proj p S f x := by
  refine Finset.sum_congr rfl fun z _ => ?_
  have h : pf_mix S (pf_mix S x y) z = pf_mix S x z := by
    funext i
    by_cases hi : i ∈ S <;> simp [pf_mix, hi]
  rw [h]

theorem pf_dot (hp : ∀ i, (∀ x, 0 ≤ p i x) ∧ (∑ x, p i x)=1)
    (S : Finset (Fin m)) (f : pf_space q → ℝ) :
    (∑ x, f x * pf_proj p S f x * pf_w p x) = pf_sq p (pf_proj p S f) := by
  rw [← pf_average p hp S (fun x => f x * pf_proj p S f x)]
  refine Finset.sum_congr rfl fun x _ => congrArg (· * pf_w p x) ?_
  rw [sq]
  unfold pf_proj
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  change f (pf_mix S x y) * pf_proj p S f (pf_mix S x y) * pf_w p y =
    f (pf_mix S x y) * pf_w p y * pf_proj p S f x
  rw [pf_constant, mul_right_comm]

theorem pf_pythagoras (hp : ∀ i, (∀ x, 0 ≤ p i x) ∧ (∑ x, p i x)=1)
    (S : Finset (Fin m)) (f : pf_space q → ℝ) :
    pf_sq p f = pf_sq p (pf_proj p S f) + pf_sq p (f - pf_proj p S f) := by
  have hd : pf_sq p (f - pf_proj p S f) = pf_sq p f -
      2 * (∑ x, f x * pf_proj p S f x * pf_w p x) + pf_sq p (pf_proj p S f) := by
    unfold pf_sq
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Pi.sub_apply]
    ring
  rw [hd, pf_dot p hp S f]
  ring

theorem pf_sub (S : Finset (Fin m)) (f g : pf_space q → ℝ) :
    pf_proj p S (f - g) = pf_proj p S f - pf_proj p S g := by
  funext x
  simp only [pf_proj, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem pf_step (hp : ∀ i, (∀ x, 0 ≤ p i x) ∧ (∑ x, p i x)=1)
    (i : Fin m) (f : pf_space q → ℝ) (S U : Finset (Fin m)) :
    X q p f (S ∩ insert i U) = X q p (pf_proj p {i} f) (S ∩ U) +
      if i ∈ S then 0 else X q p (f - pf_proj p {i} f) (S ∩ U) := by
  by_cases hi : i ∈ S
  · rw [inter_insert_of_mem hi, ite_eq_left hi, add_zero, pf_repr, pf_repr, pf_comp p hp,
      union_comm, singleton_union]
  · rw [inter_insert_of_notMem hi, ite_eq_right hi, pf_repr, pf_repr, pf_repr, pf_sub]
    have h : pf_proj p (S ∩ U) (pf_proj p {i} f) =
        pf_proj p {i} (pf_proj p (S ∩ U) f) := by
      rw [pf_comp p hp, pf_comp p hp, union_comm]
    rw [h]
    exact pf_pythagoras p hp {i} _

theorem pf_nonneg (hp : ∀ i, (∀ x, 0 ≤ p i x) ∧ (∑ x, p i x)=1)
    (f : pf_space q → ℝ) (S : Finset (Fin m)) : 0 ≤ X q p f S := by
  rw [pf_repr]
  exact Finset.sum_nonneg fun x _ =>
    mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun i _ => (hp i).1 (x i))

end

def pf_push (i : Fin m) (b : Finset (Fin m) → ℝ) (T : Finset (Fin m)) :=
  ∑ U ∈ (univ : Finset (Fin m)).powerset, if T = U.erase i then b U else 0

theorem pf_push_val (i : Fin m) (b : Finset (Fin m) → ℝ) (S : Finset (Fin m)) :
    val (pf_push i b) S = if i ∈ S then 0 else val b S := by
  have he : val (pf_push i b) S =
      ∑ U ∈ (univ : Finset (Fin m)).powerset, if S ⊆ U.erase i then b U else 0 := by
    unfold val pf_push
    rw [← Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun U _ => ?_
    simp
  rw [he]
  by_cases hi : i ∈ S <;> simp [Finset.subset_erase, hi, val]

theorem pf_add_val (a b : Finset (Fin m) → ℝ) (S : Finset (Fin m)) :
    val (a + b) S = val a S + val b S := by
  unfold val
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun T _ => ?_
  by_cases h : S ⊆ T <;> simp [h]

theorem pf_aux (q : Fin m → ℕ) (p : (i : Fin m) → Fin (q i) → ℝ)
    (hp : ∀ i, (∀ x, 0 ≤ p i x) ∧ (∑ x, p i x)=1)
    (U : Finset (Fin m)) (f : pf_space q → ℝ) :
    ∃ a, (∀ T, 0 ≤ a T) ∧ ∀ S, X q p f (S ∩ U) = val a S := by
  induction U using Finset.induction_on generalizing f with
  | empty =>
    refine ⟨fun T => if T = univ then X q p f ∅ else 0, ?_, ?_⟩
    · intro T
      change 0 ≤ if T = univ then X q p f ∅ else 0
      split
      · exact pf_nonneg p hp f ∅
      · exact le_rfl
    · intro S
      unfold val
      rw [Finset.sum_eq_single (univ : Finset (Fin m))]
      · simp
      · intro T _ hT
        simp [hT]
      · simp
  | @insert i U _ ih =>
    obtain ⟨a, ha, hA⟩ := ih (pf_proj p {i} f)
    obtain ⟨b, hb, hB⟩ := ih (f - pf_proj p {i} f)
    refine ⟨a + pf_push i b, ?_, ?_⟩
    · intro T
      refine add_nonneg (ha T) (Finset.sum_nonneg fun V _ => ?_)
      split
      · exact hb V
      · exact le_rfl
    · intro S
      rw [pf_step p hp, pf_add_val, pf_push_val, hA, hB]

theorem forward (q : Fin m → ℕ) (p : (i : Fin m) → Fin (q i) → ℝ)
    (f : ((i : Fin m) → Fin (q i)) → ℝ) (hp : ∀ i, (∀ x, 0 ≤ p i x) ∧ (∑ x, p i x)=1) :
    ∃ a, (∀ T, 0 ≤ a T) ∧ X q p f=val a := by
  obtain ⟨a, ha, h⟩ := pf_aux q p hp univ f
  exact ⟨a, ha, funext fun S => by simpa only [Finset.inter_univ] using h S⟩

def bb (T : Finset (Fin m)) (i : Fin m) (b : Fin 2) : ℝ :=
  if i ∈ T then 1 else if b = 0 then 1 else -1

def walsh (T : Finset (Fin m)) (x : Fin m → Fin 2) : ℝ :=
  ∏ i, bb T i (x i)

def mean (f : (Fin m → Fin 2) → ℝ) : ℝ :=
  ∑ x, f x * ∏ _i : Fin m, (1/2:ℝ)

theorem mean_prod (b : Fin m → Fin 2 → ℝ) :
    mean (fun x => ∏ i, b i (x i)) = ∏ i, (b i 0+b i 1)/2 := by
  calc
    _ = ∑ x : Fin m → Fin 2, ∏ i, (b i (x i) * (1/2:ℝ)) := by
      simp only [mean,prod_mul_distrib]
    _ = ∏ i, ∑ u : Fin 2, (b i u * (1/2:ℝ)) :=
      (Fintype.prod_sum (κ := fun _ : Fin m => Fin 2) (fun i u => b i u * (1/2:ℝ))).symm
    _ = _ := by apply prod_congr rfl; intro i _; rw [Fin.sum_univ_two]; ring

theorem mean_freq (T S : Finset (Fin m)) (x : Fin m → Fin 2) :
    mean (fun y => walsh T (fun i => if i ∈ S then y i else x i)) =
      if S ⊆ T then walsh T x else 0 := by
  unfold walsh
  rw [mean_prod (fun i u => bb T i (if i ∈ S then u else x i))]
  split
  · next h =>
      apply prod_congr rfl
      intro i _
      by_cases hi : i ∈ S
      · norm_num [bb,h hi]
      · simp only [hi,ite_false]; ring
  · next h =>
      obtain ⟨i,hi,hu⟩ := not_subset.mp h
      exact prod_eq_zero (mem_univ i) (by norm_num [bb,hi,hu])

theorem mean_pair (T U : Finset (Fin m)) :
    mean (fun x => walsh T x * walsh U x) = if T = U then 1 else 0 := by
  simp only [walsh,← prod_mul_distrib]
  rw [mean_prod (fun i u => bb T i u * bb U i u)]
  split
  · next h =>
      subst U
      apply prod_eq_one
      intro i _
      by_cases hi : i ∈ T <;> norm_num [bb,hi]
  · next h =>
      have ex : ∃ i, ¬ (i ∈ T ↔ i ∈ U) := by
        by_contra! bad
        exact h (Finset.ext bad)
      obtain ⟨i,hi⟩ := ex
      apply prod_eq_zero (mem_univ i)
      by_cases ht : i ∈ T <;> by_cases hu : i ∈ U <;> simp_all [bb]

theorem mean_sum {α : Type} (s : Finset α) (f : α → (Fin m → Fin 2) → ℝ) :
    mean (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, mean (f i) := by
  simp only [mean,sum_mul]
  rw [sum_comm]

theorem mean_scale (c : ℝ) (f : (Fin m → Fin 2) → ℝ) :
    mean (fun x => c*f x) = c*mean f := by simp only [mean,mul_assoc,mul_sum]

theorem mean_sq (s : Finset (Finset (Fin m))) (b : Finset (Fin m) → ℝ) :
    mean (fun x => (∑ T ∈ s, b T * walsh T x)^2) = ∑ T ∈ s, b T ^ 2 := by
  have hh (x : Fin m → Fin 2) :
      (∑ T ∈ s, b T * walsh T x)^2 =
      ∑ T ∈ s, ∑ U ∈ s, b T*b U*(walsh T x * walsh U x) := by
    rw [pow_two,sum_mul]
    apply sum_congr rfl
    intro T _
    rw [mul_sum]
    apply sum_congr rfl
    intro U _
    ring
  simp_rw [hh]
  rw [mean_sum s (fun T x => ∑ U ∈ s, b T*b U*(walsh T x * walsh U x))]
  apply sum_congr rfl
  intro T hT
  rw [mean_sum s (fun U x => b T*b U*(walsh T x * walsh U x))]
  have hTU (U : Finset (Fin m)) : mean (fun x => b T*b U*(walsh T x * walsh U x)) =
      if T = U then b T*b U else 0 := by
    rw [mean_scale (b T*b U) (fun x => walsh T x * walsh U x),mean_pair]
    simp
  simp [hTU,hT,pow_two]

theorem backward (a : Finset (Fin m) → ℝ) (ha : ∀ T, 0 ≤ a T) :
    ∃ f, X (m := m) (fun _ => 2) (fun _ _ => 1/2) f = val a := by
  let W := (univ : Finset (Fin m)).powerset
  let f := fun x => ∑ T ∈ W, Real.sqrt (a T) * walsh T x
  refine ⟨f,?_⟩
  funext S
  let b := fun T => if S ⊆ T then Real.sqrt (a T) else 0
  have hc (x : Fin m → Fin 2) :
      mean (fun y => f (fun i => if i ∈ S then y i else x i)) = ∑ T ∈ W, b T * walsh T x := by
    unfold f
    rw [mean_sum W (fun T y => Real.sqrt (a T) * walsh T (fun i => if i ∈ S then y i else x i))]
    apply sum_congr rfl
    intro T _
    rw [mean_scale (Real.sqrt (a T)) (fun y => walsh T (fun i => if i ∈ S then y i else x i)),
      mean_freq]
    by_cases h : S ⊆ T <;> simp [b,h]
  change mean (fun x => mean (fun y => f (fun i => if i ∈ S then y i else x i)) ^ 2) = _
  simp_rw [hc]
  rw [mean_sq]
  apply sum_congr rfl
  intro T _
  by_cases h : S ⊆ T <;> simp [b,h,Real.sq_sqrt (ha T)]

end
end PartnerCounts
