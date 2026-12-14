import Mathlib
namespace AxC
variable {m q : ℕ}

abbrev X (m q : ℕ) := Fin m → Fin q
noncomputable def avg (f : X m q → ℝ) := (∑ x, f x)/(q:ℝ)^m
noncomputable def P (S : Finset (Fin m)) (f : X m q → ℝ) (x : X m q) :=
  avg (fun y => f (fun i => if i ∈ S then y i else x i))
noncomputable def p (R B : X m q → ℝ) := avg (R+B)
noncomputable def z (R B : X m q → ℝ) (i : Fin m) :=
  avg (fun x => P {i} R x * P {i} B x)
noncomputable def w (R B : X m q → ℝ) (i j : Fin m) :=
  avg (fun x => P {i,j} (R-B) x ^ 2)
noncomputable def err (R B : X m q → ℝ) (A D : ℝ) :=
  p R B + A*(∑ i, z R B i) + D*(∑ i, ∑ j, if i < j then w R B i j else 0) - m*(p R B)^2
def valid (R B : X m q → ℝ) := ∀ x, (R x=0 ∨ R x=1) ∧ (B x=0 ∨ B x=1) ∧ R x*B x=0
def hyp (R B : X m q → ℝ) := (∀ i, z R B i=0) ∧ ∀ i j, i < j → w R B i j=0
noncomputable def H (S : Finset (Fin m)) (f : X m q → ℝ) (x : X m q) :=
  ∑ T ∈ (Finset.univ \ S).powerset, (-1:ℝ)^T.card*P (S ∪ T) f x
def flat (R B : X m q → ℝ) := ∀ i x, P {i} (R+B) x=p R B
def eqcond (R B : X m q → ℝ) := flat R B ∧
  ∀ S : Finset (Fin m), S.card ≠ 1 → S.card ≠ 2 → ∀ x, H S (R-B) x=0
def claim (R B : X m q → ℝ) := avg R=avg B ∧ m*p R B ≤ 1 ∧
  ((m:ℝ)*p R B=1 ↔ ∀ i x, (m:ℝ)*P {i} (R+B) x=1) ∧ ((m:ℝ)*p R B=1 → Even m ∧ m ∣ q)
end AxC

namespace AxC
variable {m q : ℕ}

theorem avg_const (hq : 0 < q) (a : ℝ) : avg (m := m) (q := q) (fun _ => a) = a := by
  unfold avg X
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_pow]
  exact mul_div_cancel_left₀ _ (by positivity)

private def mix (S : Finset (Fin m)) (x y : X m q) : X m q :=
  fun i => if i ∈ S then y i else x i

private def swapSet (S : Finset (Fin m)) : X m q × X m q ≃ X m q × X m q where
  toFun z := (mix S z.1 z.2, mix S z.2 z.1)
  invFun z := (mix S z.1 z.2, mix S z.2 z.1)
  left_inv z := by ext i <;> simp [mix] <;> split <;> simp_all
  right_inv z := by ext i <;> simp [mix] <;> split <;> simp_all

private theorem swap_avg (S : Finset (Fin m)) (f : X m q → X m q → ℝ) :
    avg (fun x => avg (f x)) =
    avg (fun x => avg (fun y => f (mix S x y) (mix S y x))) := by
  have e := Equiv.sum_comp (swapSet (m := m) (q := q) S)
    (fun z => f z.1 z.2)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at e
  unfold avg
  simp only [← Finset.sum_div]
  exact congrArg (fun a : ℝ => a/(q:ℝ)^m/(q:ℝ)^m) e.symm

theorem mean (hq : 0 < q) (S : Finset (Fin m)) (f : X m q → ℝ) : avg (P S f) = avg f := by
  have e := swap_avg S (fun x _ => f x)
  simp only [avg_const hq] at e
  exact e.symm

theorem compose (hq : 0 < q) (S T : Finset (Fin m)) (f : X m q → ℝ) :
    P S (P T f) = P (S ∪ T) f := by
  funext x
  change avg (fun y => avg (fun z => f (mix T (mix S x y) z))) = _
  rw [swap_avg T]
  have e (y z : X m q) : mix T (mix S x (mix T y z)) (mix T z y) = mix (S ∪ T) x y := by
    funext i
    by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;> simp [mix,hs,ht]
  simp_rw [e,avg_const hq]
  rfl

theorem adj (S : Finset (Fin m)) (f g : X m q → ℝ) :
    avg (fun x => P S f x * g x) = avg (fun x => f x * P S g x) := by
  have e := swap_avg S (fun x y => f (mix S x y) * g x)
  have ee (x y : X m q) : mix S (mix S x y) (mix S y x) = x := by
    funext i
    by_cases hi : i ∈ S <;> simp [mix,hi]
  simp_rw [ee] at e
  unfold P avg
  simp only [div_mul_eq_mul_div, ← mul_div_assoc, Finset.sum_mul,Finset.mul_sum]
  exact e

theorem line (hq : 0 < q) (i : Fin m) (f : X m q → ℝ) (x : X m q) :
    P {i} f x = (∑ a : Fin q, f (Function.update x i a))/(q:ℝ) := by
  let e : X m q × Fin q ≃ X m q × Fin q := {
    toFun := fun z => (Function.update z.1 i z.2, z.1 i)
    invFun := fun z => (Function.update z.1 i z.2, z.1 i)
    left_inv := fun z => by simp
    right_inv := fun z => by simp }
  have eq := Equiv.sum_comp e (fun z => f (Function.update x i z.2))
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at eq
  change (∑ y : X m q, ∑ _ : Fin q, f (Function.update x i (y i))) =
    ∑ _ : X m q, ∑ a : Fin q, f (Function.update x i a) at eq
  simp only [Finset.sum_const,Finset.card_univ,X,Fintype.card_fun,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_pow,← Finset.mul_sum] at eq
  have he (y : X m q) : (fun j => if j ∈ ({i} : Finset (Fin m)) then y j else x j) =
      Function.update x i (y i) := by
    funext j
    by_cases h : j=i <;> simp [h]
  unfold P avg
  simp_rw [he]
  rw [div_eq_div_iff (by positivity) (by positivity), mul_comm, mul_comm _ ((q:ℝ)^m)]
  exact eq

end AxC

namespace AxC
variable {m q : ℕ}

theorem avg_nonneg (f : X m q → ℝ) (h : ∀ x, 0 ≤ f x) : 0 ≤ avg f :=
  div_nonneg (Finset.sum_nonneg fun x _ => h x) (by positivity)

theorem avg_zero (hq : 0 < q) (f : X m q → ℝ) (h : ∀ x, 0 ≤ f x) :
    avg f = 0 ↔ ∀ x, f x=0 := by
  rw [avg, div_eq_zero_iff]
  simp [show (q:ℝ)^m ≠ 0 by positivity,
    Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ) (f := f) fun i _ => h i]

noncomputable def energy (f : X m q → ℝ) := avg (fun x => f x ^ 2)

theorem en_pos (f : X m q → ℝ) : 0 ≤ energy f := avg_nonneg _ fun _ => sq_nonneg _

theorem en_zero (hq : 0 < q) (f : X m q → ℝ) : energy f = 0 ↔ ∀ x, f x = 0 := by
  rw [energy, avg_zero hq _ (fun _ => sq_nonneg _)]
  simp

noncomputable def gap (f : X m q → ℝ) :=
  energy f - (∑ i, energy (P {i} f)) +
    ∑ i, ∑ j, if i < j then energy (P {i,j} f) else 0

private theorem pairs (T : Finset (Fin m)) (a : ℝ) :
    (∑ i : Fin m, ∑ j : Fin m, if i < j then (if ({i,j} : Finset (Fin m)) ⊆ T then a else 0) else 0)
      = ((T.card:ℝ)^2-T.card)/2*a := by
  let F (i j : Fin m) : ℝ := if i < j then (if ({i,j} : Finset (Fin m)) ⊆ T then a else 0) else 0
  have h (i j : Fin m) :
      F i j + F j i + (if i=j then (if i ∈ T then a else 0) else 0) =
        if i ∈ T then (if j ∈ T then a else 0) else 0 := by
    by_cases hi : i ∈ T <;> by_cases hj : j ∈ T <;> rcases lt_trichotomy i j with h|h|h
    all_goals first | subst j; simp_all [F] | simp [F, Finset.insert_subset_iff,hi,hj,h,h.ne,not_lt_of_ge h.le,Ne.symm h.ne]
  have g := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun i _ => Finset.sum_congr (s₁ := Finset.univ) rfl fun j _ => h i j)
  have eq : (∑ i, ∑ j, F j i) = ∑ i, ∑ j, F i j := Finset.sum_comm
  simp only [Finset.sum_ite_irrel,Finset.sum_const_zero] at g
  simp only [Finset.sum_add_distrib,eq,Finset.sum_ite_eq,Finset.mem_univ, ↓reduceIte,
    ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul] at g
  change (∑ i, ∑ j, F i j) = _
  linarith only [g]

private noncomputable def mult (k : ℕ) : ℝ := 1-k+((k:ℝ)^2-k)/2

private theorem mult_pos (k : ℕ) (h1 : k ≠ 1) (h2 : k ≠ 2) : 0 < mult k := by
  by_cases h : k = 0
  · subst k; norm_num [mult]
  have h3 : (3:ℝ) ≤ k := by exact_mod_cast (show 3 ≤ k by omega)
  unfold mult
  nlinarith

private theorem mult_nn (k : ℕ) : 0 ≤ mult k := by
  by_cases h : k = 1 ∨ k = 2
  · rcases h with rfl|rfl <;> norm_num [mult]
  exact (mult_pos k (by tauto) (by tauto)).le

theorem spectrum (hq : 0 < q) (f : X m q → ℝ)
    (hs : ∀ S, energy (P S f) = ∑ T : Finset (Fin m), if S ⊆ T then energy (H T f) else 0) :
    0 ≤ gap f ∧ (gap f=0 ↔ ∀ S : Finset (Fin m), S.card ≠ 1 → S.card ≠ 2 → ∀ x, H S f x=0) := by
  have he : P ∅ f = f := by funext x; simp [P,avg_const hq]
  have he0 := hs ∅
  simp only [he,Finset.empty_subset,↓reduceIte] at he0
  have hh : gap f = ∑ T, mult T.card * energy (H T f) := by
    unfold gap
    rw [he0]
    simp_rw [hs]
    rw [Finset.sum_comm (f := fun i T => if ({i}:Finset (Fin m)) ⊆ T then energy (H T f) else 0)]
    have hp (i j : Fin m) :
        (if i < j then (∑ T : Finset (Fin m), if ({i,j} : Finset (Fin m)) ⊆ T then energy (H T f) else 0) else 0) =
        (∑ T : Finset (Fin m), if i < j then (if ({i,j} : Finset (Fin m)) ⊆ T then energy (H T f) else 0) else 0) := by
      by_cases h : i < j <;> simp [h]
    simp_rw [hp]
    have hs' (i : Fin m) : (∑ j, ∑ T : Finset (Fin m), if i < j then
        (if ({i,j} : Finset (Fin m)) ⊆ T then energy (H T f) else 0) else 0) =
        (∑ T : Finset (Fin m), ∑ j, if i < j then
        (if ({i,j} : Finset (Fin m)) ⊆ T then energy (H T f) else 0) else 0) := Finset.sum_comm
    simp_rw [hs']
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin m))) (t := (Finset.univ : Finset (Finset (Fin m)))),
      ← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [pairs T]
    simp only [Finset.singleton_subset_iff, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,mult]
    ring
  rw [hh]
  have hn (T : Finset (Fin m)) (_ : T ∈ Finset.univ) :=
    mul_nonneg (mult_nn T.card) (en_pos (H T f))
  refine ⟨Finset.sum_nonneg hn,?_⟩
  rw [Finset.sum_eq_zero_iff_of_nonneg hn]
  constructor
  · intro h T h1 h2
    exact (en_zero hq _).mp ((mul_eq_zero.mp (h T (Finset.mem_univ _))).resolve_left
      (mult_pos T.card h1 h2).ne')
  · intro h T _
    rcases eq_or_ne T.card 1 with ht|ht
    · norm_num [ht,mult]
    rcases eq_or_ne T.card 2 with hu|hu
    · norm_num [hu,mult]
    rw [(en_zero hq _).mpr (h T ht hu),mul_zero]
end AxC


namespace AxC

variable {m q : ℕ}

private noncomputable def dDiff (F : Finset (Fin m) → ℝ)
    (A U : Finset (Fin m)) : ℝ :=
  ∑ T ∈ U.powerset, (-1:ℝ)^T.card * F (A ∪ T)

private theorem dDiff_insert (F : Finset (Fin m) → ℝ)
    (A U : Finset (Fin m)) {i : Fin m} (hi : i ∉ U) :
    dDiff F A (insert i U) = dDiff F A U - dDiff F (insert i A) U := by
  rw [dDiff, Finset.sum_powerset_insert hi, dDiff, dDiff, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun T hT => ?_
  rw [Finset.card_insert_of_notMem (Finset.notMem_mono (Finset.mem_powerset.mp hT) hi),
    Finset.union_insert, Finset.insert_union, pow_succ]
  ring

private theorem dDiff_sum (F : Finset (Fin m) → ℝ) (A U : Finset (Fin m)) :
    (∑ V ∈ U.powerset, dDiff F (A ∪ V) (U \ V)) = F A := by
  induction U using Finset.induction_on with
  | empty => simp [dDiff]
  | @insert i U hi ih =>
    rw [Finset.sum_powerset_insert hi, ← Finset.sum_add_distrib, ← ih]
    refine Finset.sum_congr rfl fun V hV => ?_
    have h₀ := Finset.notMem_mono (Finset.mem_powerset.mp hV) hi
    have h₁ : i ∉ U \ V := fun h => hi (Finset.mem_sdiff.mp h).1
    rw [Finset.insert_sdiff_of_notMem U h₀, Finset.insert_sdiff_insert,
      Finset.sdiff_insert, Finset.erase_eq_of_notMem h₁, Finset.union_insert,
      dDiff_insert _ _ _ h₁, sub_add_cancel]

private theorem dInv (F : Finset (Fin m) → ℝ) (A : Finset (Fin m)) :
    F A = ∑ T : Finset (Fin m), if A ⊆ T then dDiff F T (Finset.univ \ T) else 0 := by
  rw [← Finset.sum_filter, ← dDiff_sum F A (Finset.univ \ A)]
  refine Finset.sum_bij' (fun V _ => A ∪ V) (fun T _ => T \ A) ?_ ?_ ?_ ?_ ?_
  · exact fun _ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.subset_union_left⟩
  · intro T _
    exact Finset.mem_powerset.mpr fun j hj => Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ _,(Finset.mem_sdiff.mp hj).2⟩
  · intro V hV
    exact Finset.union_sdiff_cancel_left (Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp hV))
  · exact fun _ hT => Finset.union_sdiff_of_subset (Finset.mem_filter.mp hT).2
  · intro V _
    congr 1
    ext j
    simp only [Finset.mem_sdiff,Finset.mem_union]
    tauto

private theorem dAvg {ι : Type} (W : Finset ι) (a : ι → ℝ) (f : ι → X m q → ℝ) :
    avg (fun x => ∑ i ∈ W, a i * f i x) = ∑ i ∈ W, a i * avg (f i) := by
  rw [avg, Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum,avg,mul_div_assoc]

private theorem dPH (hq : 0 < q) (f : X m q → ℝ) (S U : Finset (Fin m)) (x : X m q) :
    P (S ∪ U) (H S f) x =
    dDiff (fun A => P ((S ∪ U) ∪ A) f x) S (Finset.univ \ S) := by
  rw [P]
  change avg (fun y => ∑ T ∈ (Finset.univ \ S).powerset, (-1:ℝ)^T.card *
    P (S ∪ T) f (fun i => if i ∈ S ∪ U then y i else x i)) = _
  rw [dAvg _ _ (fun T y => P (S ∪ T) f (fun i => if i ∈ S ∪ U then y i else x i)),dDiff]
  refine Finset.sum_congr rfl fun T _ => ?_
  exact congrArg (fun z : ℝ => (-1:ℝ)^T.card*z)
    (congrFun (compose hq (S ∪ U) (S ∪ T) f) x)

private theorem dPH_eq (hq : 0 < q) (f : X m q → ℝ) (S U : Finset (Fin m))
    (hU : U ⊆ Finset.univ \ S) :
    P (S ∪ U) (H S f) = if U = ∅ then H S f else 0 := by
  funext x
  rw [dPH hq]
  by_cases h : U = ∅
  · subst U
    simp [dDiff,H]
  · obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr h
    have hi' := hU hi
    have hvi : i ∈ S ∪ U := Finset.mem_union.mpr (Or.inr hi)
    rw [ite_eq_right h, Pi.zero_apply, ← Finset.insert_erase hi',
      dDiff_insert _ _ _ (Finset.notMem_erase _ _)]
    apply sub_eq_zero.mpr
    unfold dDiff
    refine Finset.sum_congr rfl fun T _ => ?_
    dsimp only
    rw [Finset.insert_union, Finset.union_insert,
      Finset.insert_eq_of_mem (Finset.mem_union.mpr (Or.inl hvi))]

private theorem dHavg (hq : 0 < q) (f : X m q → ℝ) (S : Finset (Fin m)) :
    avg (fun x => (H S f x)^2) = avg (fun x => f x * H S f x) := by
  let W := (Finset.univ \ S).powerset
  have he (x : X m q) : (H S f x)^2 =
      ∑ T ∈ W, (-1:ℝ)^T.card * (P (S ∪ T) f x * H S f x) := by
    rw [sq]
    change (∑ T ∈ W, (-1:ℝ)^T.card * P (S ∪ T) f x) * H S f x = _
    rw [Finset.sum_mul]
    simp only [mul_assoc]
  simp only [he]
  rw [dAvg W _ (fun T x => P (S ∪ T) f x * H S f x)]
  rw [Finset.sum_eq_single ∅]
  · rw [adj, dPH_eq hq f S ∅ (Finset.empty_subset _)]
    simp
  · intro T hT hne
    rw [adj, dPH_eq hq f S T (Finset.mem_powerset.mp hT), ite_eq_right hne]
    simp [avg]
  · simp [W]

private theorem dHF (f : X m q → ℝ) (S : Finset (Fin m)) :
    avg (fun x => f x * H S f x) =
    dDiff (fun A => avg (fun x => f x * P A f x)) S (Finset.univ \ S) := by
  simp only [H, Finset.mul_sum, mul_left_comm (f _)]
  exact dAvg _ _ (fun T x => f x * P (S ∪ T) f x)

theorem decomp (hq : 0 < q) (f : X m q → ℝ) (S : Finset (Fin m)) :
    avg (fun x => (P S f x)^2) =
    ∑ T : Finset (Fin m), if S ⊆ T then avg (fun x => (H T f x)^2) else 0 := by
  simp only [sq (P S f _), dHavg hq, dHF]
  rw [adj S f (P S f), compose hq, Finset.union_idempotent]
  exact dInv (fun A => avg (fun x => f x * P A f x)) S

end AxC

namespace AxC

theorem divisibility {m q : ℕ} (hm : 3 ≤ m) (hq : 2 ≤ q) (R B : X m q → ℝ)
    (hv : valid R B) (hs : ∀ i x, (m:ℝ)*P {i} (R+B) x=1)
    (hz : ∀ i x, P {i} R x * P {i} B x=0)
    (_hw : ∀ i j, i < j → ∀ x, P {i,j} (R-B) x=0)
    (haxis : ∀ x, (∑ i, P {i} (R-B) x) = (R-B) x) : Even m ∧ m ∣ q := by
  classical
  have hpos : 0 < q := by omega
  let j : Fin m := ⟨0, by omega⟩
  let x : X m q := fun _ => ⟨0, hpos⟩
  let S := Finset.univ.filter fun a : Fin q => (R+B) (Function.update x j a) = 1
  have hone : ∀ y, (R+B) y = 0 ∨ (R+B) y = 1 := by
    intro y
    obtain ⟨ha,hb,hc⟩ := hv y
    rw [Pi.add_apply]
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp only [ha, hb,
      zero_add, add_zero, one_mul, one_ne_zero, or_true, true_or] at hc ⊢
  have hl : (∑ a : Fin q, (R+B) (Function.update x j a)) = (S.card:ℝ) := by
    unfold S
    rw [← Finset.sum_boole]
    apply Finset.sum_congr rfl
    intro a _
    rcases hone (Function.update x j a) with h | h <;> simp [h]
  have hmul : m * S.card = q := by
    have h := hs j x
    rw [line hpos, hl, ← mul_div_assoc, div_eq_iff (by positivity : (q:ℝ) ≠ 0), one_mul] at h
    exact_mod_cast h
  refine ⟨?_, S.card, hmul.symm⟩
  have hout : ∃ a : Fin q, a ∉ S := by
    by_contra! h
    have he : S = Finset.univ := Finset.eq_univ_of_forall h
    rw [he, Finset.card_univ, Fintype.card_fin] at hmul
    have ht : 3*q ≤ m*q := Nat.mul_le_mul_right q hm
    omega
  obtain ⟨a,ha⟩ := hout
  let y := Function.update x j a
  have h0 : (R+B) y = 0 := (hone y).resolve_right
    (fun he => ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩))
  have hdiff : (R-B) y = 0 := by
    obtain ⟨hr,hb,_⟩ := hv y
    rw [Pi.sub_apply]
    rw [Pi.add_apply] at h0
    rcases hr with hr | hr <;> rcases hb with hb | hb <;> linarith
  have hsign : ∀ i : Fin m, (m:ℝ)*P {i} (R-B) y =
      2*(if P {i} B y = 0 then (1:ℝ) else 0)-1 := by
    intro i
    have hplus : P {i} (R+B) y = P {i} R y + P {i} B y := by
      simp only [P, avg, Pi.add_apply, Finset.sum_add_distrib, add_div]
    have hminus : P {i} (R-B) y = P {i} R y - P {i} B y := by
      simp only [P, avg, Pi.sub_apply, Finset.sum_sub_distrib, sub_div]
    have h := hs i y
    rw [hplus] at h
    rw [hminus]
    by_cases hh : P {i} B y = 0
    · rw [ite_eq_left hh, hh, sub_zero]
      rw [hh, add_zero] at h
      linarith
    · have hz0 := (mul_eq_zero.mp (hz i y)).resolve_right hh
      rw [ite_eq_right hh, hz0, zero_sub, mul_neg]
      rw [hz0, zero_add] at h
      linarith
  have H := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => hsign i)
  rw [← Finset.mul_sum, haxis, hdiff, mul_zero, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_boole, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one] at H
  let V := Finset.univ.filter fun i : Fin m => P {i} B y = 0
  have hv' : (m : ℝ) = V.card + (V.card : ℝ) := by unfold V; linarith
  exact ⟨V.card, by exact_mod_cast hv'⟩

end AxC

namespace AxC

variable {q' r' : ℕ}

private def colSum (e : Fin q' ≃ (Fin r' → ZMod 2)) (x : X q' q') :=
  ∑ i, e (x i)

private def colBit (e : Fin q' ≃ (Fin r' → ZMod 2)) (x : X q' q') :=
  ∑ i, ∑ a, e i a * e (x i) a

private theorem col_two {M : Type} [AddCommMonoid M] (i j : Fin q') (h : i < j)
    (g : Fin q' → M) :
    (∑ k, if k ∈ ({i,j} : Finset (Fin q')) then g k else 0) = g i + g j := by
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_insert (by simpa using h.ne), Finset.sum_singleton]

private theorem col_plane (e : Fin q' ≃ (Fin r' → ZMod 2)) (i j : Fin q') (h : i < j)
    (x : X q' q') (f : X q' q' → ℝ)
    (hf : ∀ y z, colSum e z = colSum e y → colBit e z = colBit e y + 1 → f z = -f y) :
    P {i,j} f x = 0 := by
  obtain ⟨a, ha⟩ := Function.ne_iff.mp (e.injective.ne h.ne)
  let u : Fin r' → ZMod 2 := fun b => if b = a then 1 else 0
  let S : Finset (Fin q') := {i,j}
  let v : Fin q' → (Fin r' → ZMod 2) := fun k => if k ∈ S then u else 0
  let T : X q' q' → X q' q' := fun y k => e.symm (e (y k) + v k)
  have hT : Function.Involutive T := by
    intro y
    funext k
    apply e.injective
    simp only [T, Equiv.apply_symm_apply, add_assoc]
    have hz : v k + v k = 0 := by
      funext b
      simp only [Pi.add_apply, Pi.zero_apply]
      exact (show ∀ x : ZMod 2, x+x = 0 by decide) _
    rw [hz, add_zero]
  let U : X q' q' → X q' q' := fun y k => if k ∈ S then y k else x k
  have hu (y : X q' q') (k : Fin q') : e (U (T y) k) = e (U y k) + v k := by
    by_cases hk : k ∈ S <;> simp [U, hk, T, v]
  have heq (y : X q' q') : f (U (T y)) = -f (U y) := by
    apply hf
    · have hz : (∑ k, v k) = 0 := by
        unfold v S
        rw [col_two i j h (fun _ => u)]
        funext b
        simp only [Pi.add_apply, Pi.zero_apply]
        exact (show ∀ x : ZMod 2, x+x = 0 by decide) _
      simp only [colSum, hu, Finset.sum_add_distrib, hz, add_zero]
    · have h₁ : (∑ k, ∑ b, e k b * v k b) = 1 := by
        calc
          _ = ∑ k, if k ∈ S then e k a else 0 := by
            refine Finset.sum_congr rfl fun k _ => ?_
            by_cases hk : k ∈ S <;> simp [v, hk, u]
          _ = _ := by
            unfold S
            rw [col_two i j h (fun k => e k a)]
            exact (show ∀ x y : ZMod 2, x ≠ y → x+y = 1 by decide) _ _ ha
      simp only [colBit, hu, Pi.add_apply, mul_add, Finset.sum_add_distrib, h₁]
  have hsum : (∑ y, -f (U y)) = ∑ y, f (U y) :=
    Fintype.sum_bijective T hT.bijective _ _ fun y => (heq y).symm
  rw [Finset.sum_neg_distrib] at hsum
  exact show (∑ y, f (U y)) / (q':ℝ)^q' = 0 by rw [neg_eq_self.mp hsum, zero_div]

private theorem col_line (e : Fin q' ≃ (Fin r' → ZMod 2)) (i : Fin q') (x : X q' q') :
    ∃ a : Fin q', ∀ b : Fin q', colSum e (Function.update x i b) = 0 ↔ b = a := by
  let A := ∑ k ∈ Finset.univ \ {i}, e (x k)
  refine ⟨e.symm (-A), fun b => ?_⟩
  have h : (fun k => e (Function.update x i b k)) =
      Function.update (fun k => e (x k)) i (e b) := by
    funext k
    by_cases hi : k = i <;> simp [hi]
  unfold colSum
  rw [h, Finset.sum_update_of_mem (Finset.mem_univ i)]
  change e b + A = 0 ↔ _
  rw [eq_neg_iff_add_eq_zero.symm, Equiv.eq_symm_apply]

private theorem col_extreme {q r : ℕ} (hq : 0 < q) (e : Fin q ≃ (Fin r → ZMod 2)) :
    ∃ R B : X q q → ℝ, valid R B ∧ hyp R B ∧ (q:ℝ) * p R B = 1 := by
  let R : X q q → ℝ := fun x => if colSum e x = 0 ∧ colBit e x = 0 then 1 else 0
  let B : X q q → ℝ := fun x => if colSum e x = 0 ∧ colBit e x ≠ 0 then 1 else 0
  have hv : valid R B := by
    intro x
    by_cases h₁ : colSum e x = 0 <;> by_cases h₂ : colBit e x = 0 <;> simp [R, B, h₁, h₂]
  have hol (i : Fin q) (x : X q q) :
      P {i} R x * P {i} B x = 0 ∧ P {i} (R+B) x = 1 / (q:ℝ) := by
    obtain ⟨a, ha⟩ := col_line e i x
    let y := Function.update x i a
    have hred : (∑ b, R (Function.update x i b)) = R y := by
      refine Finset.sum_eq_single_of_mem a (Finset.mem_univ _) fun b _ hb => ?_
      simp [R, ha b, hb]
    have hblue : (∑ b, B (Function.update x i b)) = B y := by
      refine Finset.sum_eq_single_of_mem a (Finset.mem_univ _) fun b _ hb => ?_
      simp [B, ha b, hb]
    have hh : R y + B y = 1 := by
      have hy : colSum e y = 0 := (ha a).mpr rfl
      by_cases h : colBit e y = 0 <;> simp [R, B, hy, h]
    rw [line hq i R x, line hq i B x, line hq i (R+B) x]
    simp only [Pi.add_apply, Finset.sum_add_distrib, hred, hblue, hh, div_mul_div_comm,
      (hv y).2.2, zero_div, and_self]
  have hp (i j : Fin q) (h : i < j) (x : X q q) : P {i,j} (R-B) x = 0 := by
    refine col_plane e i j h x (R-B) ?_
    intro y z hs ht
    have hb : colBit e z = 0 ↔ colBit e y ≠ 0 := by
      rw [ht]
      exact (show ∀ t : ZMod 2, t+1 = 0 ↔ t ≠ 0 by decide) _
    by_cases hg : colSum e y = 0 <;> by_cases hw : colBit e y = 0 <;>
      simp [Pi.sub_apply, R, B, hs, hb, hg, hw]
  refine ⟨R, B, hv, ⟨?_, ?_⟩, ?_⟩
  · intro i
    unfold z avg
    simp [fun x => (hol i x).1]
  · intro i j h
    unfold w avg
    simp [hp i j h]
  · let i : Fin q := ⟨0,hq⟩
    have heq : P {i} (R+B) = fun _ => 1/(q:ℝ) := funext fun x => (hol i x).2
    unfold p
    rw [← mean hq {i} (R+B), heq]
    unfold avg
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_pow]
    have hqr : 0 < (q:ℝ) := by exact_mod_cast hq
    field_simp

theorem extreme (r : ℕ) (_hr : 2 ≤ r) :
    ∃ R B : X (2^r) (2^r) → ℝ, valid R B ∧ hyp R B ∧ ((↑(2^r : ℕ)):ℝ)*p R B=1 := by
  apply col_extreme (r := r) (by positivity)
  exact Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_fun, ZMod.card, Fintype.card_fin])

end AxC

namespace AxC

private theorem pair2 (i j : Fin 3) (f : X 3 2 → ℝ) (x : X 3 2) :
    P {i,j} f x = P {i} (P {j} f) x := by
  rw [compose (by decide), Finset.singleton_union]

private theorem splitErr (R B : X 3 2 → ℝ) (A D : ℝ) :
    err R B A D = p R B + A*(z R B 0 + z R B 1 + z R B 2)
      + D*(w R B 0 1 + w R B 0 2 + w R B 1 2) - 3*p R B^2 := by
  norm_num [err, Fin.sum_univ_three, show (1:Fin 3) < 2 by decide,
    show ¬ (2:Fin 3) < 1 by decide]

private theorem avg_eq2 {f : X 3 2 → ℝ} {a : ℝ} (h : ∀ x, f x = a) :
    avg f = a := by
  rw [show f = fun _ => a from funext h]
  exact avg_const (by decide) _

private theorem p_eq2 {R B : X 3 2 → ℝ} {a : ℝ} (h : ∀ x, P {0} (R+B) x = a) :
    p R B = a := by
  rw [p, ← mean (by decide : 0 < 2) {0}]
  exact avg_eq2 h

private theorem witnessA (A D : ℝ)
    (h : ∀ R B : X 3 2 → ℝ, valid R B → 0 ≤ err R B A D) : 4 ≤ A := by
  let R := fun x : X 3 2 => if x 0 = x 1 then (1:ℝ) else 0
  let B := fun x : X 3 2 => if x 0 = x 1 then (0:ℝ) else 1
  have H := h R B (by intro x; by_cases hx : x 0 = x 1 <;> simp [R, B, hx])
  have hp : p R B = 1 := by
    apply p_eq2
    intro x
    generalize he : x 1 = b
    fin_cases b <;> norm_num [line (by decide : 0 < 2), Fin.sum_univ_two, R, B, he,
      Function.update_of_ne]
  have hz : z R B 0 = 1/4 ∧ z R B 1 = 1/4 ∧ z R B 2 = 0 := by
    refine ⟨?_, ?_, ?_⟩
    all_goals
      unfold z
      apply avg_eq2
      intro x
      norm_num [line (by decide : 0 < 2), Fin.sum_univ_two, R, B, Function.update_of_ne]
      generalize x 0 = a
      generalize x 1 = b
      fin_cases a <;> fin_cases b <;> norm_num
  have hw : w R B 0 1 = 0 ∧ w R B 0 2 = 0 ∧ w R B 1 2 = 0 := by
    refine ⟨?_, ?_, ?_⟩
    all_goals
      unfold w
      apply avg_eq2
      intro x
      simp only [pair2, line (by decide : 0 < 2), Fin.sum_univ_two]
      norm_num [R, B, Function.update_of_ne]
    all_goals
      generalize x 0 = a
      generalize x 1 = b
      fin_cases a <;> fin_cases b <;> norm_num
  rw [splitErr, hp, hz.1, hz.2.1, hz.2.2, hw.1, hw.2.1, hw.2.2] at H
  linarith

set_option maxHeartbeats 800000 in
private theorem witnessD (A D : ℝ)
    (h : ∀ R B : X 3 2 → ℝ, valid R B → 0 ≤ err R B A D) : 1 ≤ D := by
  let R := fun x : X 3 2 => if x 0 = 0 ∧ x 1 = x 2 then (1:ℝ) else 0
  let B := fun x : X 3 2 => if x 0 ≠ 0 ∧ x 1 ≠ x 2 then (1:ℝ) else 0
  have H := h R B (by
    intro x
    by_cases hx : x 0 = 0 <;> by_cases hy : x 1 = x 2 <;> simp [R, B, hx, hy])
  have hp : p R B = 1/2 := by
    apply p_eq2
    intro x
    by_cases hx : x 1 = x 2 <;>
      norm_num [line (by decide : 0 < 2), Fin.sum_univ_two, R, B, hx, Function.update_of_ne]
  have hz : z R B 0 = 0 ∧ z R B 1 = 0 ∧ z R B 2 = 0 := by
    refine ⟨?_, ?_, ?_⟩
    all_goals
      unfold z
      apply avg_eq2
      intro x
      by_cases hx : x 0 = 0 <;> by_cases hy : x 1 = x 2 <;>
        norm_num [line (by decide : 0 < 2), Fin.sum_univ_two, R, B, Function.update_of_ne, hx, hy]
  have hw : w R B 0 1 = 0 ∧ w R B 0 2 = 0 ∧ w R B 1 2 = 1/4 := by
    refine ⟨?_, ?_, ?_⟩
    all_goals
      unfold w
      apply avg_eq2
      intro x
      simp only [pair2, line (by decide : 0 < 2), Fin.sum_univ_two]
      norm_num [R, B, Function.update_of_ne]
    · generalize x 2 = a
      fin_cases a <;> norm_num
    · generalize x 1 = a
      fin_cases a <;> norm_num
    · by_cases hx : x 0 = 0 <;> norm_num [hx]
  rw [splitErr, hp, hz.1, hz.2.1, hz.2.2, hw.1, hw.2.1, hw.2.2] at H
  linarith

theorem sharp (A D : ℝ) (h : ∀ m q : ℕ, 3 ≤ m → 2 ≤ q →
    ∀ R B : X m q → ℝ, valid R B → 0 ≤ err R B A D) : 4 ≤ A ∧ 1 ≤ D := by
  have he := h 3 2 (by decide) (by decide)
  exact ⟨witnessA A D he, witnessD A D he⟩

end AxC


namespace AxC

variable {m q : ℕ}

private theorem err_axis_split (hq : 0 < q) (R B : X m q → ℝ) (i : Fin m) :
    energy (fun x => P {i} (R+B) x - p R B) =
      energy (P {i} (R-B)) + 4*z R B i - (p R B)^2 := by
  have hplus (x) : P {i} (R+B) x = P {i} R x + P {i} B x := by
    simp only [P,avg,Pi.add_apply,Finset.sum_add_distrib,add_div]
  have hminus (x) : P {i} (R-B) x = P {i} R x - P {i} B x := by
    simp only [P,avg,Pi.sub_apply,Finset.sum_sub_distrib,sub_div]
  have he (x) : (P {i} (R+B) x - p R B)^2 = (P {i} (R-B) x)^2 +
      4*(P {i} R x * P {i} B x) - (2*p R B)*P {i} (R+B) x + (p R B)^2 := by
    rw [hplus,hminus]
    ring
  have ht : avg (P {i} (R+B)) = p R B := mean hq _ _
  calc
    _ = energy (P {i} (R-B)) + 4*z R B i - (2*p R B)*avg (P {i} (R+B)) +
        avg (m := m) (q := q) (fun _ => (p R B)^2) := by
      simp only [energy,z,avg,he,Finset.sum_add_distrib,Finset.sum_sub_distrib,
        ← Finset.mul_sum,add_div,sub_div,mul_div_assoc]
    _ = _ := by rw [ht, avg_const hq]; ring

theorem err_split (hq : 0 < q) (R B : X m q → ℝ) (hv : valid R B) :
    err R B 4 1 = (∑ i, energy (fun x => P {i} (R+B) x - p R B)) + gap (R-B) := by
  have he : energy (R-B) = p R B := by
    unfold energy p
    apply congrArg avg
    funext x
    obtain ⟨hr,hb,hrb⟩ := hv x
    rcases hr with hr|hr <;> rcases hb with hb|hb <;> simp_all
  rw [err,gap,he,one_mul]
  have hw (i j) : w R B i j = energy (P {i,j} (R-B)) := rfl
  simp only [err_axis_split hq,hw,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    ← Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

end AxC

namespace AxC

theorem axis_sum {m q : ℕ} (hq : 0 < q) (f : X m q → ℝ)
    (hp : ∀ i j, i < j → ∀ x, P {i,j} f x = 0) (hg : gap f = 0) :
    ∀ x, (∑ i, P {i} f x) = f x := by
  let g := fun x => ∑ i, P {i} f x
  have hpair (i j : Fin m) (h : i ≠ j) (x : X m q) : P {i,j} f x = 0 := by
    rcases lt_or_gt_of_ne h with hij | hji
    · exact hp i j hij x
    · rw [Finset.pair_comm]
      exact hp j i hji x
  have hline (i : Fin m) : P {i} g = P {i} f := by
    funext x
    have hl : P {i} g x = ∑ j, P {i} (P {j} f) x := by
      unfold P avg g
      rw [Finset.sum_comm, Finset.sum_div]
      rfl
    rw [hl, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · rw [compose hq, Finset.union_idempotent]
    · intro j _ hji
      rw [compose hq, Finset.singleton_union]
      exact hpair i j hji.symm x
  have hprod (u : X m q → ℝ) (hu : ∀ i, P {i} u = P {i} f) :
      avg (fun x => g x * u x) = ∑ i, energy (P {i} f) := by
    have hh : avg (fun x => g x * u x) = ∑ i, avg (fun x => P {i} f x * u x) := by
      unfold avg g
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm, Finset.sum_div]
    rw [hh]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [adj, hu i]
    have he := adj {i} f (P {i} f)
    rw [compose hq, Finset.union_idempotent] at he
    simpa only [energy, sq] using he.symm
  have hpairs : (∑ i, ∑ j, if i < j then energy (P {i,j} f) else 0) = 0 := by
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    split
    · next h => exact (en_zero hq _).mpr (hp i j h)
    · rfl
  rw [gap, hpairs, add_zero] at hg
  have hres : energy (fun x => g x - f x) = 0 := by
    have he : energy (fun x => g x - f x) =
        avg (fun x => g x * g x) - 2 * avg (fun x => g x * f x) + energy f := by
      unfold energy avg
      rw [← mul_div_assoc, ← sub_div, ← add_div, Finset.mul_sum,
        ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact congrArg (· / (q:ℝ)^m) (Finset.sum_congr rfl fun x _ => by ring)
    rw [he, hprod g hline, hprod f (fun _ => rfl)]
    linarith only [hg]
  exact fun x => sub_eq_zero.mp ((en_zero hq _).mp hres x)

end AxC

namespace AxC
variable {m q : ℕ}

private theorem zpos (R B : X m q → ℝ) (hv : valid R B) (i : Fin m) (x : X m q) :
    0 ≤ P {i} R x * P {i} B x := by
  have hh (f : X m q → ℝ) (hf : ∀ x, f x=0 ∨ f x=1) : 0 ≤ P {i} f x := by
    apply avg_nonneg
    intro y
    exact (hf _).elim (fun h => h.ge) (fun h => zero_le_one.trans h.ge)
  exact mul_nonneg (hh R fun y => (hv y).1) (hh B fun y => (hv y).2.1)

private theorem central (hq : 0 < q) (R B : X m q → ℝ) (hv : valid R B) :
    0 ≤ err R B 4 1 ∧ (err R B 4 1 = 0 ↔ eqcond R B) ∧
    (err R B 4 1 = 0 → gap (R-B)=0) := by
  have hg := spectrum hq (R-B) (decomp hq (R-B))
  let g := fun i => energy (fun x => P {i} (R+B) x - p R B)
  have hn (i) (_ : i ∈ Finset.univ) : 0 ≤ g i := en_pos _
  have hn' := Finset.sum_nonneg hn
  have hi : (∑ i, g i) = 0 ↔ flat R B := by
    rw [Finset.sum_eq_zero_iff_of_nonneg hn]
    simp only [Finset.mem_univ,forall_const,g,en_zero hq,sub_eq_zero,flat]
  rw [err_split hq R B hv]
  have he : (∑ i, g i) + gap (R-B) = 0 ↔ (∑ i, g i) = 0 ∧ gap (R-B) = 0 := by
    constructor
    · intro h
      constructor <;> linarith only [hn',hg.1,h]
    · rintro ⟨h,h'⟩
      rw [h,h',add_zero]
  exact ⟨add_nonneg hn' hg.1,he.trans (and_congr hi hg.2),fun h => (he.mp h).2⟩

private theorem upper (hq : 0 < q) (R B : X m q → ℝ) (hv : valid R B)
    (A D : ℝ) (ha : 4 ≤ A) (hd : 1 ≤ D) : 0 ≤ err R B A D := by
  have hz : 0 ≤ ∑ i, z R B i := Finset.sum_nonneg fun i _ => avg_nonneg _ (zpos R B hv i)
  have hw : 0 ≤ ∑ i, ∑ j, if i < j then w R B i j else 0 := by
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    split
    · exact en_pos (P {i,j} (R-B))
    · exact le_rfl
  exact (central hq R B hv).1.trans (sub_le_sub
    (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right ha hz))
      (mul_le_mul_of_nonneg_right hd hw)) le_rfl)

private theorem balanced (hm : 3 ≤ m) (hq : 2 ≤ q) (R B : X m q → ℝ)
    (hv : valid R B) (hh : hyp R B) : claim R B := by
  have hq0 : 0 < q := by omega
  have hz (i) : ∀ x, P {i} R x*P {i} B x=0 :=
    (avg_zero hq0 _ (zpos R B hv i)).mp (hh.1 i)
  have hw (i j) (h : i < j) : ∀ x, P {i,j} (R-B) x=0 :=
    (en_zero hq0 _).mp (hh.2 i j h)
  let a : Fin m := ⟨0,by omega⟩
  let b : Fin m := ⟨1,by omega⟩
  have hab : a < b := by exact Nat.zero_lt_one
  have habg : avg R = avg B := by
    have hz' : avg (R-B) = 0 := by
      rw [← mean hq0 {a,b} (R-B), funext (hw a b hab), avg_const hq0]
    simpa only [avg,Pi.sub_apply, Finset.sum_sub_distrib, sub_div,sub_eq_zero] using hz'
  have e : err R B 4 1 = p R B * (1 - m*p R B) := by
    have h (i j : Fin m) : (if i < j then w R B i j else 0) = 0 := by
      split
      · exact hh.2 i j ‹_›
      · rfl
    simp only [err,hh.1,h,Finset.sum_const_zero]
    ring
  obtain ⟨hn,hiff,hg⟩ := central hq0 R B hv
  have hp : (m:ℝ)*p R B ≤ 1 := by
    by_contra! hp
    have hp' : 0 < p R B := pos_of_mul_pos_right (zero_lt_one.trans hp) (Nat.cast_nonneg _)
    rw [e] at hn
    exact (mul_neg_of_pos_of_neg hp' (sub_neg.mpr hp)).not_ge hn
  have tight (h : (m:ℝ)*p R B = 1) : err R B 4 1 = 0 := by rw [e,h,sub_self,mul_zero]
  have hflat (h : (m:ℝ)*p R B = 1) : ∀ i x, (m:ℝ)*P {i} (R+B) x = 1 := by
    intro i x
    rw [(hiff.mp (tight h)).1 i x,h]
  refine ⟨habg,hp,⟨hflat,?_⟩,fun h => divisibility hm hq R B hv (hflat h) hz hw
    (axis_sum hq0 (R-B) hw (hg (tight h)))⟩
  intro hs
  calc
    _ = (m:ℝ)*avg (P {a} (R+B)) := by rw [mean hq0]; rfl
    _ = avg (fun x => (m:ℝ)*P {a} (R+B) x) := by rw [avg,avg,← mul_div_assoc,Finset.mul_sum]
    _ = 1 := by rw [funext (hs a),avg_const hq0]
end AxC

theorem Conjectures.TwinPrimes.SharpColourDensityUnderPlaneBalanceAndAxisExclusion : (by
  classical
  exact
    let tests := fun (m q : ℕ) (R B : (Fin m → Fin q) → ℝ) (A D : ℝ) =>
     let U := (Finset.univ : Finset (Fin m))
     let E := fun f : (Fin m → Fin q) → ℝ => (∑ x, f x)/(q:ℝ)^m
     let P := fun (S : Finset (Fin m)) (f : (Fin m → Fin q) → ℝ) (x : Fin m → Fin q) =>
      E (fun y => f (fun i => if i ∈ S then y i else x i))
     let p := E (R+B)
     let z := fun i => E (fun x => P {i} R x*P {i} B x)
     let w := fun i j => E (fun x => P {i,j} (R-B) x^2)
     let err := p+A*(∑ i, z i)+D*(∑ i, ∑ j, if i < j then w i j else 0)-m*p^2
     let eq := (∀ i x, P {i} (R+B) x=p) ∧ ∀ S : Finset (Fin m), S.card ≠ 1 → S.card ≠ 2 →
      ∀ x, (∑ T ∈ (U \ S).powerset, (-1:ℝ)^T.card*P (S ∪ T) (R-B) x)=0
     let hyp := (∀ i, z i=0) ∧ ∀ i j, i < j → w i j=0
     let valid := ∀ x, (R x=0 ∨ R x=1) ∧ (B x=0 ∨ B x=1) ∧ R x*B x=0
     let claim := E R=E B ∧ m*p ≤ 1 ∧ (m*p=1 ↔ ∀ i x, m*P {i} (R+B) x=1) ∧ (m*p=1 → Even m ∧ m ∣ q)
     (valid,err,eq,hyp,claim,m*p=1)
    (∀ A D : ℝ, ((∀ m q : ℕ, 3 ≤ m → 2 ≤ q → ∀ R B, (tests m q R B A D).1 → 0 ≤ (tests m q R B A D).2.1) ↔ 4 ≤ A ∧ 1 ≤ D)) ∧
    (∀ m q : ℕ, 3 ≤ m → 2 ≤ q → ∀ R B,
     let a := tests m q R B 4 1
     a.1 → (a.2.1=0 ↔ a.2.2.1) ∧ (a.2.2.2.1 → a.2.2.2.2.1)) ∧
    ∀ r : ℕ, 2 ≤ r → ∃ R B,
     let a := tests (2^r) (2^r) R B 4 1
     a.1 ∧ a.2.2.2.1 ∧ a.2.2.2.2.2) := by

  classical
  intro tests
  refine ⟨?_,?_,AxC.extreme⟩
  · intro A D
    constructor
    · exact AxC.sharp A D
    · rintro ⟨ha,hd⟩ m q _ hq R B hv
      exact AxC.upper (by omega : 0 < q) R B hv A D ha hd
  · intro m q hm hq R B a hv
    exact ⟨(AxC.central (by omega : 0 < q) R B hv).2.1, AxC.balanced hm hq R B hv⟩
