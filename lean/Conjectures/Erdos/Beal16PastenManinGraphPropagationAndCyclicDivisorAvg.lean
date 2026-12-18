import Mathlib
open Finset
open scoped Classical
noncomputable section
namespace PastenSix

def U (a b : ℝ) (n : ℕ) := a * ∑ j ∈ range n, b^j
lemma stepU (a b : ℝ) (n : ℕ) : U a b (n+1) = a + b * U a b n := by
  unfold U
  rw [sum_range_succ']
  simp only [pow_succ, ← sum_mul, pow_zero]
  ring
lemma monoU {a b : ℝ} (ha : 0 ≤ a) (hb : 1 ≤ b) : Monotone (U a b) := by
  intro i j hij
  apply mul_le_mul_of_nonneg_left _ ha
  exact sum_le_sum_of_subset_of_nonneg (range_mono hij) (fun _ _ _ => pow_nonneg (by linarith) _)
lemma along {V : Type} {w : V → V → ℝ} {v : V → ℝ} {a b : ℝ}
    (step : ∀ x y, 0 < w x y → v y ≤ a + b * v x) (hb : 1 ≤ b)
    {k : ℕ} (p : Fin (k+1) → V) (h : v (p 0) = 0)
    (he : ∀ i : Fin k, 0 < w (p i.castSucc) (p i.succ)) :
    ∀ i : Fin (k+1), v (p i) ≤ U a b i.val := by
  intro i
  induction i using Fin.induction with
  | zero => simp [h,U]
  | succ i ih =>
    rw [Fin.val_succ, stepU]
    exact (step _ _ (he i)).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left ih (by linarith)))

lemma pp {n N : ℕ} {p : Fin n → ℕ} (hN : 1 ≤ N) (hi : Function.Injective p)
    (hp : ∀ i, (p i).Prime ∧ p i ∣ N) (S : Finset (Fin n)) :
    ∏ i ∈ S, p i ≤ N := by
  have sub : S.image p ⊆ N.primeFactors := by
    intro j hj
    obtain ⟨i,_,rfl⟩ := mem_image.mp hj
    exact Nat.mem_primeFactors.mpr ⟨(hp i).1,(hp i).2,by omega⟩
  have hd : (∏ q ∈ S.image p, q) ∣ N :=
    dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ sub) (Nat.prod_primeFactors_dvd N)
  rw [prod_image (fun _ _ _ _ h => hi h)] at hd
  exact Nat.le_of_dvd hN hd



theorem part0 : (letI := Classical.propDecidable;
(∀ (V Vt : Type) [Fintype V] [Fintype Vt]
  (π : Vt → V) (a d u : Vt → ℝ) (I : Vt → Vt → ℝ) (w : V → V → ℝ) (c : V → ℝ),
  Function.Surjective π →
  (∀ C : Vt, 0 < a C) →
  (∀ C : Vt, 0 < d C) →
  (∀ C C' : Vt, C ≠ C' → 0 ≤ I C C') →
  (∀ C : Vt, Finset.univ.sum (fun C' : Vt => a C' * I C C') = 0) →
  (∀ C : Vt, ∀ B' : V, B' ≠ π C →
    (Finset.univ.filter (fun C' : Vt => π C' = B')).sum (fun C' => a C' * I C C') =
      d C * w (π C) B') →
  (∀ C : Vt, Finset.univ.sum (fun C' : Vt => a C' * u C' * I C C') ≤ d C * c (π C)) →
  let v : V → ℝ := fun B => sInf (Set.image u {C : Vt | π C = B})
  (∀ B B' : V, B ≠ B' → 0 ≤ w B B') ∧
  (∀ B : V,
    (∀ C : Vt, π C = B → v B ≤ u C) ∧
    (∃ C : Vt, π C = B ∧ u C = v B) ∧
    (Finset.univ.filter (fun B' : V => B' ≠ B)).sum (fun B' => w B B' * (v B' - v B)) ≤ c B))) := by
  intro V T _ _ π a d u I w c sur ha hd hi hzero hproj hbound v
  have att (B : V) : (∀ C, π C = B → v B ≤ u C) ∧ ∃ C, π C = B ∧ u C = v B := by
    obtain ⟨x,hx⟩ := sur B
    obtain ⟨z,hz,hm⟩ := exists_min_image (univ.filter fun i => π i = B) u
      ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
    have he : v B = u z := by
      apply IsLeast.csInf_eq
      exact ⟨⟨z,(mem_filter.mp hz).2,rfl⟩,by
        rintro _ ⟨j,hj,rfl⟩
        exact hm j (mem_filter.mpr ⟨mem_univ _,hj⟩)⟩
    exact ⟨fun C h => he.le.trans (hm _ (mem_filter.mpr ⟨mem_univ _,h⟩)),z,
      (mem_filter.mp hz).2,he.symm⟩
  constructor
  · intro B B' h
    obtain ⟨x,rfl⟩ := sur B
    apply nonneg_of_mul_nonneg_right _ (hd x)
    rw [← hproj x B' (Ne.symm h)]
    exact sum_nonneg fun y hy => mul_nonneg (ha y).le
      (hi x y (fun e => h (by rw [e,(mem_filter.mp hy).2])))
  intro B
  refine ⟨(att B).1,(att B).2,?_⟩
  obtain ⟨x,rfl,hx⟩ := (att B).2
  apply le_of_mul_le_mul_left _ (hd x)
  calc
    _ = ∑ y : T, (a y * I x y) * (v (π y) - v (π x)) := by
      rw [← sum_fiberwise_of_maps_to (s := (univ : Finset T)) (t := univ) (g := π)
        (fun _ _ => mem_univ _) (fun y => a y * I x y * (v (π y) - v (π x)))]
      rw [sum_filter,mul_sum]
      apply sum_congr rfl
      intro b _
      by_cases e : b = π x
      · subst b
        rw [if_neg (by simp),mul_zero]
        symm
        exact sum_eq_zero fun y hy => by rw [(mem_filter.mp hy).2,sub_self,mul_zero]
      rw [if_pos e, ← mul_assoc, ← hproj x b e, sum_mul]
      exact sum_congr rfl fun y hy => by rw [(mem_filter.mp hy).2]
    _ ≤ ∑ y : T, (a y * u y * I x y - (a y * I x y)*v (π x)) := by
      refine sum_le_sum fun y _ => ?_
      by_cases h : x = y
      · subst y
        rw [hx]
        exact le_of_eq (by ring)
      linarith only [mul_le_mul_of_nonneg_left ((att (π y)).1 y rfl)
        (mul_nonneg (ha y).le (hi x y h))]
    _ ≤ _ := by rw [sum_sub_distrib,← sum_mul,hzero,zero_mul,sub_zero]; exact hbound x

theorem part1 : (letI := Classical.propDecidable;
(∀ (V : Type) [Fintype V] [Nonempty V]
  (w : V → V → ℝ) (v : V → ℝ) (D0 D1 : ℝ),
  0 ≤ D0 → 1 ≤ D1 →
  (∀ x y : V, 0 ≤ w x y) →
  (∀ x y : V, w x y = 0 ∨ 1 ≤ w x y) →
  (∀ x : V, Finset.univ.sum (fun y : V => w x y) ≤ D1) →
  (∀ x : V, Finset.univ.sum (fun y : V => w x y * (v y - v x)) ≤ D0) →
  (∀ (x0 xinf : V) (k r : ℕ) (p : Fin (k + 1) → V),
    (∀ z : V, v x0 ≤ v z) →
    0 ≤ v xinf →
    k ≤ r →
    p 0 = x0 →
    p (Fin.last k) = xinf →
    (∀ i : Fin k, 0 < w (p i.castSucc) (p i.succ)) →
    ∀ z : V, -v z ≤ D0 * (Finset.range r).sum (fun j => D1 ^ j)) ∧
  ((∀ a b : V, Relation.ReflTransGen (fun x y => 0 < w x y) a b) →
    (∃ xinf : V, 0 ≤ v xinf) →
    ∀ z : V, -v z ≤ D0 * (Finset.range (Fintype.card V - 1)).sum (fun j => D1 ^ j)))) := by
  intro V _ _ w v a b ha hb hw hgap deg lap
  have step (o : V) (ho : ∀ z, v o ≤ v z) (x y : V) (h : 0 < w x y) :
      v y - v o ≤ a + b * (v x - v o) := by
    calc
      _ ≤ w x y * (v y - v o) := le_mul_of_one_le_left (sub_nonneg.mpr (ho y))
        ((hgap x y).resolve_left h.ne')
      _ ≤ ∑ j, w x j * (v j - v o) := single_le_sum
        (f := fun j => w x j * (v j - v o))
        (fun j _ => mul_nonneg (hw _ _) (sub_nonneg.mpr (ho j))) (mem_univ y)
      _ ≤ _ := by
        have H := lap x
        simp only [mul_sub,sum_sub_distrib,← sum_mul] at H ⊢
        linarith only [H,mul_le_mul_of_nonneg_right (deg x) (sub_nonneg.mpr (ho x))]
  constructor
  · intro o t k r p ho ht hkr h0 hk he z
    have h := along (v := fun x => v x - v o) (step o ho) hb p (by rw [h0,sub_self]) he (Fin.last k)
    rw [hk,Fin.val_last] at h
    have hl := h.trans (monoU ha hb hkr)
    change -v z ≤ U a b r
    linarith [ho z]
  rintro conn ⟨t,ht⟩ z
  obtain ⟨o,_,h⟩ := exists_min_image univ v univ_nonempty
  have ho : ∀ x, v o ≤ v x := fun x => h x (mem_univ x)
  let S := fun n => univ.filter (fun x => v x - v o ≤ U a b n)
  have mem (x : V) (n : ℕ) : x ∈ S n ↔ v x - v o ≤ U a b n := by simp [S]
  have grow (n : ℕ) : t ∈ S n ∨ n+1 ≤ (S n).card := by
    induction n with
    | zero =>
      exact Or.inr (card_pos.mpr ⟨o, (mem o 0).mpr (by simp [U])⟩)
    | succ n ih =>
      have sub : S n ⊆ S (n+1) := fun x hx => (mem x _).mpr
        (((mem x _).mp hx).trans (monoU ha hb (Nat.le_succ n)))
      rcases ih with h|h
      · exact Or.inl (sub h)
      by_cases he : S (n+1) ⊆ S n
      · left
        apply sub
        have close : ∀ y, Relation.ReflTransGen (fun x y => 0 < w x y) o y → y ∈ S n := by
          intro y hy
          induction hy with
          | refl => exact (mem o _).mpr (by rw [sub_self]; exact (show 0 ≤ U a b 0 by simp [U]).trans (monoU ha hb (Nat.zero_le n)))
          | @tail x y _ hxy ih =>
            apply he
            apply (mem y _).mpr
            rw [stepU]
            exact (step o ho x y hxy).trans (add_le_add le_rfl
              (mul_le_mul_of_nonneg_left ((mem x n).mp ih) (by linarith)))
        exact close _ (conn o t)
      exact Or.inr (Nat.succ_le_of_lt (lt_of_le_of_lt h (card_lt_card ⟨sub,he⟩)))
  let r := Fintype.card V - 1
  have ht' : t ∈ S r := by
    rcases grow r with h|h
    · exact h
    · have eq : S r = univ := eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ]; unfold r at h ⊢; omega)
      rw [eq]; simp
  change -v z ≤ U a b r
  linarith [(mem t r).mp ht',ho z]

theorem part2 : (letI := Classical.propDecidable;
(∀ (r : ℕ) (D0 D1 : ℝ),
  0 ≤ D0 → (D1 = 1 ∨ 2 ≤ D1) →
  let w : Fin (r + 1) → Fin (r + 1) → ℝ := fun x y =>
    if x.val < r ∧ y.val = x.val + 1 then 1
    else if 1 ≤ x.val ∧ x.val < r ∧ y.val = 0 then D1 - 1
    else if 1 ≤ r ∧ x.val = r ∧ y.val = 0 then 1
    else 0
  let U : ℕ → ℝ := fun k => D0 * (Finset.range k).sum (fun j => D1 ^ j)
  let v : Fin (r + 1) → ℝ := fun x => U x.val - U r
  (∀ x y : Fin (r + 1), 0 ≤ w x y) ∧
  (∀ x y : Fin (r + 1), w x y = 0 ∨ 1 ≤ w x y) ∧
  (∀ x : Fin (r + 1), Finset.univ.sum (fun y : Fin (r + 1) => w x y) ≤ D1) ∧
  (∀ x : Fin (r + 1), Finset.univ.sum (fun y : Fin (r + 1) => w x y * (v y - v x)) ≤ D0) ∧
  (∀ a b : Fin (r + 1), Relation.ReflTransGen (fun x y => 0 < w x y) a b) ∧
  (∀ x : Fin (r + 1), v 0 ≤ v x) ∧
  v (Fin.last r) = 0 ∧
  -v 0 = D0 * (Finset.range r).sum (fun j => D1 ^ j) ∧
  (∀ (k : ℕ) (p : Fin (k + 1) → Fin (r + 1)),
    p 0 = 0 → p (Fin.last k) = Fin.last r →
    (∀ i : Fin k, 0 < w (p i.castSucc) (p i.succ)) → r ≤ k))) := by
  intro r a b ha h w u v
  have hb : 1 ≤ b := by rcases h with h|h <;> linarith
  have form (x : Fin (r+1)) (f : Fin (r+1) → ℝ) :
      (∑ y, w x y * f y) =
      (if hx : x.val < r then f ⟨x.val+1,by omega⟩ else 0) +
      (if 1 ≤ x.val ∧ x.val < r then (b-1)*f 0 else
        if 1 ≤ r ∧ x.val = r then f 0 else 0) := by
    by_cases hx : x.val < r
    · let z : Fin (r+1) := ⟨x.val+1,by omega⟩
      have eq (y : Fin (r+1)) : w x y * f y = (if y = z then f y else 0) +
          (if y = 0 then (if 1 ≤ x.val then (b-1)*f y else 0) else 0) := by
        have hz : x.val ≠ r := by omega
        by_cases e : y = z
        · subst y
          have h0 : z ≠ 0 := by intro he; have := congrArg Fin.val he; simp [z] at this
          rw [if_pos rfl, if_neg h0]; simp [w,z,hx]
        have ne : y.val ≠ x.val+1 := fun he => e (Fin.ext he)
        by_cases e0 : y = 0
        · subst y; simp [w,hx,hz,ne,e,ite_mul]
        have h0 : y.val ≠ 0 := fun he => e0 (Fin.ext he)
        simp [w,hx,hz,h0,ne,e,e0]
      simp_rw [eq]
      simp [sum_add_distrib,hx,hx.ne,z]
    · have hr : x.val = r := by omega
      have eq (y : Fin (r+1)) : w x y * f y = if y = 0 then (if 1 ≤ r then f y else 0) else 0 := by
        by_cases e : y = 0
        · subst y; simp [w,hr,ite_mul]
        have h0 : y.val ≠ 0 := fun he => e (Fin.ext he)
        simp [w,hr,h0,e]
      simp_rw [eq]
      simp [hr]
  have next (x y : Fin (r+1)) (hy : y.val = x.val+1) : 0 < w x y := by
    have hx : x.val < r := by omega
    simp [w,hx,hy]
  have reach (x : Fin (r+1)) :
      Relation.ReflTransGen (fun x y => 0 < w x y) 0 x := by
    induction x using Fin.induction with
    | zero => exact .refl
    | succ i ih => exact ih.tail (next _ _ rfl)
  have last (x : Fin (r+1)) :
      Relation.ReflTransGen (fun x y => 0 < w x y) x (Fin.last r) := by
    induction x using Fin.reverseInduction with
    | last => exact .refl
    | cast i ih => exact .head (next _ _ rfl) ih
  have hm : Monotone u := monoU ha hb
  have h0 : u 0 = 0 := by simp [u]
  have hstep (i : ℕ) : u (i+1) = a + b*u i := stepU a b i
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro x y
    unfold w
    split_ifs <;> linarith
  · intro x y
    unfold w
    split_ifs <;> rcases h with h|h <;> first | left; linarith | right; linarith
  · intro x
    have hh := form x (fun _ => 1)
    simp only [mul_one] at hh
    rw [hh]; split_ifs <;> first | omega | linarith
  · intro x
    rw [form x (fun y => v y - v x)]
    by_cases hx : x.val < r
    · rw [dif_pos hx,if_neg (show ¬(1 ≤ r ∧ x.val = r) by omega)]
      simp only [v, Fin.val_zero, hstep, h0]
      split_ifs with h1
      · linarith
      · have he : x.val = 0 := by omega
        rw [he,h0]; linarith
    · rw [dif_neg hx, if_neg (show ¬(1 ≤ x.val ∧ x.val < r) by omega)]
      have he := hm (Nat.zero_le x.val)
      simp only [v,Fin.val_zero]
      split_ifs <;> linarith
  · intro x y
    have back : Relation.ReflTransGen (fun x y => 0 < w x y) (Fin.last r) 0 := by
      by_cases hr : 1 ≤ r
      · exact .single (by simp [w,hr])
      have he : Fin.last r = 0 := Fin.ext (by simp; omega)
      rw [he]
    exact (last x).trans (back.trans (reach y))
  · intro x
    exact sub_le_sub (hm (Nat.zero_le x.val)) le_rfl
  · simp [v]
  · simp [v,h0,u]
  · intro k p hp hl he
    have hh (i : Fin (k+1)) : (p i).val ≤ i.val := by
      induction i using Fin.induction with
      | zero => simp [hp]
      | succ i ih =>
        have H := he i
        unfold w at H
        simp only [Fin.val_castSucc] at ih
        rw [Fin.val_succ]
        split_ifs at H <;> first | omega | linarith
    simpa [hl] using hh (Fin.last k)

open Real

theorem part3 : (letI := Classical.propDecidable;
(∀ (n' N R : ℕ) (p e : Fin n' → ℕ) (K : ℝ),
  5 ≤ n' →
  1 ≤ N →
  1 ≤ R →
  N ≤ 2 ^ 8 * R →
  0 < K →
  Function.Injective p →
  (∀ i : Fin n', Nat.Prime (p i) ∧ Odd (p i) ∧ p i ∣ N) →
  (∀ i : Fin n', 1 ≤ e i) →
  let b0 : ℕ := if Even n' then 2 else 3
  let M : Fin n' → Finset (Fin n') := fun j =>
    Finset.univ.filter (fun i : Fin n' => (i.val + n' - j.val) % n' < b0)
  (∀ j : Fin n',
    ((Finset.univ.filter (fun i : Fin n' => i ∉ M j)).prod (fun i => (2 * e i : ℝ))) ≤
      K * (N : ℝ) ^ ((8 : ℝ) / 3) *
        ((M j).prod (fun i => (p i : ℝ)))) →
  Even (n' - b0) ∧
  2 ≤ n' - b0 ∧
  (∀ j : Fin n', (M j).card = b0) ∧
  (∀ i : Fin n', (Finset.univ.filter (fun j : Fin n' => i ∈ M j)).card = b0) ∧
  (∀ i : Fin n', (Finset.univ.filter (fun j : Fin n' => i ∉ M j)).card = n' - b0) ∧
  Finset.univ.prod p ≤ N ∧
  Finset.univ.prod (fun i : Fin n' => (1 + e i : ℝ)) ≤
    Finset.univ.prod (fun i : Fin n' => (2 * e i : ℝ)) ∧
  Finset.univ.prod (fun i : Fin n' => (2 * e i : ℝ)) ≤
    K ^ ((n' : ℝ) / ((n' - b0 : ℕ) : ℝ)) *
      (N : ℝ) ^ ((8 : ℝ) / 3 + 11 * (b0 : ℝ) / (3 * ((n' - b0 : ℕ) : ℝ))) ∧
  Real.log (Finset.univ.prod (fun i : Fin n' => (1 + e i : ℝ))) ≤
    ((n' : ℝ) / ((n' - b0 : ℕ) : ℝ)) * Real.log K +
      ((8 : ℝ) / 3 + 11 * (b0 : ℝ) / (3 * ((n' - b0 : ℕ) : ℝ))) *
        (Real.log (R : ℝ) + 8 * Real.log 2))) := by
  intro n N R p e K hn hN hR hNR hK hi hp he b M h
  haveI : NeZero n := ⟨by omega⟩
  have hb : b < n := by unfold b; split <;> omega
  have ht : 2 ≤ n-b := by unfold b; split <;> omega
  have ev : Even (n-b) := by
    rw [Nat.even_sub hb.le]
    unfold b
    by_cases he : Even n
    · rw [if_pos he]; exact iff_of_true he (by decide)
    · rw [if_neg he]; exact iff_of_false he (by decide)
  have card (f : Fin n ≃ Fin n) :
      (univ.filter fun i => (f i).val < b).card = b := by
    let z : Fin n := ⟨b,hb⟩
    apply Eq.trans _ (show (Iio z).card = b from Fin.card_Iio z)
    exact card_equiv f (by intro i; simp [Fin.lt_def,z])
  have eq (i j : Fin n) : (i.val+n-j.val) % n = (i-j).val := by
    rw [Fin.val_sub,show i.val+n-j.val = n-j.val+i.val by omega]
  have c1 (j : Fin n) : (M j).card = b := by
    unfold M
    simp_rw [eq]
    exact card (Equiv.subRight j)
  letI instIn (i : Fin n) (s : Finset (Fin n)) : Decidable (i ∈ s) := Classical.propDecidable _
  letI instNotIn (i : Fin n) (s : Finset (Fin n)) : Decidable (i ∉ s) := Classical.propDecidable _
  have c2 (i : Fin n) : (univ.filter fun j => i ∈ M j).card = b := by
    refine Eq.trans (congrArg Finset.card ?_) (card (Equiv.subLeft i))
    ext j
    simp [M,eq]
  have c3 (i : Fin n) : (univ.filter fun j => i ∉ M j).card = n-b := by
    have hh := card_filter_add_card_filter_not (s := univ) (fun j => i ∈ M j)
    rw [c2,card_univ,Fintype.card_fin] at hh
    omega
  have hp0 (i) : 0 < (p i : ℝ) := by exact_mod_cast (hp i).1.pos
  have he1 (i) : 1 ≤ (e i : ℝ) := by exact_mod_cast he i
  have he0 (i) : 0 < 2*(e i : ℝ) := by linarith [he1 i]
  have hpn := pp hN hi (fun i => ⟨(hp i).1,(hp i).2.2⟩) univ
  have hpn' : (∏ i, (p i : ℝ)) ≤ N := by exact_mod_cast hpn
  have hprod : (∏ i, (1+e i : ℝ)) ≤ ∏ i, (2*e i : ℝ) :=
    prod_le_prod₀ (fun i _ => by positivity) (fun i _ => by linarith [he1 i])
  refine ⟨ev,ht,c1,c2,c3,hpn,hprod,?_⟩
  let A := (n:ℝ)/↑(n-b)
  let B := (8:ℝ)/3+11*(b:ℝ)/(3*↑(n-b))
  have hn0 : 0 < (N:ℝ) := by positivity
  have ht' : 0 < ((n-b:ℕ):ℝ) := by exact_mod_cast (by omega : 0 < n-b)
  have hh (j : Fin n) :
      (∑ i ∈ univ.filter (fun i => i ∉ M j), log (2*(e i:ℝ))) ≤
        (log K + (8:ℝ)/3 * log N) + ∑ i ∈ M j, log (p i) := by
    have H := log_le_log (prod_pos (fun i _ => he0 i)) (h j)
    rw [log_prod (fun i _ => (he0 i).ne'),log_mul (by positivity)
      (prod_pos (fun i _ => hp0 i)).ne',log_mul hK.ne' (by positivity),
      log_rpow hn0,log_prod (fun i _ => (hp0 i).ne')] at H
    exact H
  have HS := sum_le_sum (s := univ) (fun j _ => hh j)
  have heq (P : Fin n → Fin n → Prop) (t : ℕ) (f : Fin n → ℝ)
      (hc : ∀ i, (univ.filter (fun j => P i j)).card = t) :
      (∑ j, ∑ i ∈ univ.filter (fun i => P i j), f i) = (t:ℝ)*∑ i, f i := by
    simp_rw [sum_filter]
    rw [sum_comm,mul_sum]
    apply sum_congr rfl
    intro i _
    rw [← sum_filter,sum_const,hc,nsmul_eq_mul]
  have hM (j : Fin n) : M j = univ.filter (fun i => i ∈ M j) := by ext; simp
  have H1 := heq (fun i j => i ∉ M j) (n-b) (fun i => log (2*(e i:ℝ))) c3
  have H2 := heq (fun i j => i ∈ M j) b (fun i => log (p i)) c2
  simp only [← hM] at H2
  rw [H1,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,H2] at HS
  have HP := log_le_log (prod_pos (fun i _ => hp0 i)) hpn'
  rw [log_prod (fun i _ => (hp0 i).ne')] at HP
  have H : log (∏ i, (2*e i : ℝ)) ≤ A*log K+B*log N := by
    rw [log_prod (fun i _ => (he0 i).ne')]
    apply le_of_mul_le_mul_left _ ht'
    have ee : (↑(n-b:ℕ):ℝ)*(A*log K+B*log N) =
        (n:ℝ)*(log K+8/3*log N)+(b:ℝ)*log N := by
      unfold A B
      field_simp
      push_cast [Nat.cast_sub hb.le]
      ring
    rw [ee]
    exact HS.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left HP (by positivity)))
  constructor
  · apply (log_le_log_iff (prod_pos (fun i _ => he0 i))
      (show 0 < K^A*(N:ℝ)^B by positivity)).mp
    rw [log_mul (by positivity) (by positivity),log_rpow hK,log_rpow hn0]
    exact H
  · have hr : (N:ℝ) ≤ 2^8*(R:ℝ) := by exact_mod_cast hNR
    have hr' := log_le_log hn0 hr
    rw [log_mul (by positivity) (by positivity),log_pow] at hr'
    refine (log_le_log (prod_pos fun i _ => by positivity) hprod).trans (H.trans ?_)
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_left _ (show 0 ≤ B by unfold B; positivity)
    norm_num at hr'
    linarith

theorem part4 : (letI := Classical.propDecidable;
(∀ (s R : ℕ) (p e : Fin s → ℕ) (Y K3 : ℝ),
  1 ≤ R →
  0 < Y →
  0 < K3 →
  Function.Injective p →
  (∀ i : Fin s, Nat.Prime (p i) ∧ p i ∣ R) →
  (∀ i : Fin s, 1 ≤ e i) →
  Finset.univ.prod (fun i : Fin s => (e i : ℝ)) ≤ K3 * (R : ℝ) ^ 3 →
  let W : ℝ := Real.log (R : ℝ)
  let smallSet : Finset (Fin s) :=
    Finset.univ.filter (fun i : Fin s => (e i : ℝ) ≤ Real.exp Y)
  let largeSet : Finset (Fin s) :=
    Finset.univ.filter (fun i : Fin s => Real.exp Y < (e i : ℝ))
  Real.log (((smallSet.prod (fun i => p i ^ e i) : ℕ) : ℝ)) ≤ W * Real.exp Y ∧
  (largeSet.card : ℝ) ≤ (3 * W + Real.log K3) / Y)) := by
  intro s R p e Y K hR hY hK hi hp he hb W S L
  have hp0 (i) : 0 < (p i : ℝ) := by exact_mod_cast (hp i).1.pos
  have he1 (i) : 1 ≤ (e i : ℝ) := by exact_mod_cast he i
  have he0 (i) : 0 < (e i : ℝ) := lt_of_lt_of_le zero_lt_one (he1 i)
  have hR' : 0 < (R:ℝ) := by positivity
  constructor
  · have hq : (∏ i ∈ S, (p i : ℝ)) ≤ R := by exact_mod_cast pp hR hi hp S
    have hl := log_le_log (prod_pos fun i _ => hp0 i) hq
    rw [log_prod (fun i _ => (hp0 i).ne')] at hl
    rw [Nat.cast_prod,log_prod (fun i _ => by rw [Nat.cast_pow]; exact (pow_pos (hp0 i) _).ne')]
    apply le_trans _ (mul_le_mul_of_nonneg_right hl (exp_pos Y).le)
    rw [sum_mul]
    apply sum_le_sum
    intro i h
    rw [Nat.cast_pow,log_pow,mul_comm]
    exact mul_le_mul_of_nonneg_left (mem_filter.mp h).2
      (log_nonneg (by exact_mod_cast (hp i).1.one_lt.le))
  · apply (le_div_iff₀ hY).mpr
    have hl := log_le_log (prod_pos fun i _ => he0 i) hb
    rw [log_prod (fun i _ => (he0 i).ne'),log_mul hK.ne' (by positivity), log_pow] at hl
    calc
      _ = ∑ _i ∈ L, Y := by simp
      _ ≤ ∑ i ∈ L, log (e i) := sum_le_sum fun i h => by
        simpa using (log_le_log (exp_pos Y) (mem_filter.mp h).2.le)
      _ ≤ ∑ i, log (e i) := sum_le_sum_of_subset_of_nonneg (subset_univ _)
        fun i _ _ => log_nonneg (he1 i)
      _ ≤ _ := by unfold W; norm_num at hl; linarith

theorem part5 : (letI := Classical.propDecidable;
(∀ (s : ℕ) (x : Fin s → ℝ) (W : ℝ),
  1 ≤ s →
  (∀ i : Fin s, 0 < x i) →
  Finset.univ.sum x = W →
  Finset.univ.prod (fun i : Fin s => 2 + x i) ≤ (2 + W / (s : ℝ)) ^ s ∧
  Finset.univ.sum (fun i : Fin s => Real.log (2 + x i)) ≤
    (s : ℝ) * Real.log (2 + W / (s : ℝ)) ∧
  (Finset.univ.sum (fun i : Fin s => Real.log (2 + x i)) =
    (s : ℝ) * Real.log (2 + W / (s : ℝ)) ↔
      ∀ i : Fin s, x i = W / (s : ℝ)))) := by
  intro s x W hs hx hsum
  let A := 2 + W / (s:ℝ)
  have hw : 0 ≤ W := by rw [← hsum]; exact sum_nonneg fun i _ => (hx i).le
  have hA : 0 < A := by unfold A; positivity
  have hs' : (0:ℝ) < s := by positivity
  have hpos (i) : 0 < 2 + x i := by linarith [hx i]
  let f := fun i => log (2+x i)
  let g := fun i => log A + ((2+x i) / A - 1)
  have hle (i) (_ : i ∈ univ) : f i ≤ g i := by
    have h := log_le_sub_one_of_pos (div_pos (hpos i) hA)
    rw [log_div (hpos i).ne' hA.ne'] at h
    unfold f g
    linarith
  have eq : ∑ i, g i = (s:ℝ)*log A := by
    unfold g
    rw [sum_add_distrib,sum_sub_distrib,← sum_div,sum_add_distrib,hsum]
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    have he : ((s:ℝ)*2 + W)/A = s := by
      rw [div_eq_iff hA.ne']
      unfold A
      field_simp
    rw [he,sub_self,add_zero]
  have bound := (sum_le_sum hle).trans eq.le
  refine ⟨?_,bound,?_,?_⟩
  · apply (log_le_log_iff (prod_pos fun i _ => hpos i) (pow_pos hA s)).mp
    rw [log_prod (fun i _ => (hpos i).ne'),log_pow]
    exact bound
  · intro he i
    have hh := (sum_eq_sum_iff_of_le hle).mp (he.trans eq.symm) i (mem_univ i)
    by_contra hne
    have ne : (2+x i) / A ≠ 1 := by
      rw [Ne,div_eq_iff hA.ne',one_mul]
      unfold A
      exact fun h => hne (by linarith)
    have h := log_lt_sub_one_of_pos (div_pos (hpos i) hA) ne
    rw [log_div (hpos i).ne' hA.ne'] at h
    unfold f g at hh
    linarith
  · intro he
    simp [he]

end PastenSix
end



theorem Conjectures.Erdos.Beal16PastenManinGraphPropagationAndCyclicDivisorAvg : (letI := Classical.propDecidable;
(∀ (V Vt : Type) [Fintype V] [Fintype Vt]
  (π : Vt → V) (a d u : Vt → ℝ) (I : Vt → Vt → ℝ) (w : V → V → ℝ) (c : V → ℝ),
  Function.Surjective π →
  (∀ C : Vt, 0 < a C) →
  (∀ C : Vt, 0 < d C) →
  (∀ C C' : Vt, C ≠ C' → 0 ≤ I C C') →
  (∀ C : Vt, Finset.univ.sum (fun C' : Vt => a C' * I C C') = 0) →
  (∀ C : Vt, ∀ B' : V, B' ≠ π C →
    (Finset.univ.filter (fun C' : Vt => π C' = B')).sum (fun C' => a C' * I C C') =
      d C * w (π C) B') →
  (∀ C : Vt, Finset.univ.sum (fun C' : Vt => a C' * u C' * I C C') ≤ d C * c (π C)) →
  let v : V → ℝ := fun B => sInf (Set.image u {C : Vt | π C = B})
  (∀ B B' : V, B ≠ B' → 0 ≤ w B B') ∧
  (∀ B : V,
    (∀ C : Vt, π C = B → v B ≤ u C) ∧
    (∃ C : Vt, π C = B ∧ u C = v B) ∧
    (Finset.univ.filter (fun B' : V => B' ≠ B)).sum (fun B' => w B B' * (v B' - v B)) ≤ c B)) ∧
(∀ (V : Type) [Fintype V] [Nonempty V]
  (w : V → V → ℝ) (v : V → ℝ) (D0 D1 : ℝ),
  0 ≤ D0 → 1 ≤ D1 →
  (∀ x y : V, 0 ≤ w x y) →
  (∀ x y : V, w x y = 0 ∨ 1 ≤ w x y) →
  (∀ x : V, Finset.univ.sum (fun y : V => w x y) ≤ D1) →
  (∀ x : V, Finset.univ.sum (fun y : V => w x y * (v y - v x)) ≤ D0) →
  (∀ (x0 xinf : V) (k r : ℕ) (p : Fin (k + 1) → V),
    (∀ z : V, v x0 ≤ v z) →
    0 ≤ v xinf →
    k ≤ r →
    p 0 = x0 →
    p (Fin.last k) = xinf →
    (∀ i : Fin k, 0 < w (p i.castSucc) (p i.succ)) →
    ∀ z : V, -v z ≤ D0 * (Finset.range r).sum (fun j => D1 ^ j)) ∧
  ((∀ a b : V, Relation.ReflTransGen (fun x y => 0 < w x y) a b) →
    (∃ xinf : V, 0 ≤ v xinf) →
    ∀ z : V, -v z ≤ D0 * (Finset.range (Fintype.card V - 1)).sum (fun j => D1 ^ j))) ∧
(∀ (r : ℕ) (D0 D1 : ℝ),
  0 ≤ D0 → (D1 = 1 ∨ 2 ≤ D1) →
  let w : Fin (r + 1) → Fin (r + 1) → ℝ := fun x y =>
    if x.val < r ∧ y.val = x.val + 1 then 1
    else if 1 ≤ x.val ∧ x.val < r ∧ y.val = 0 then D1 - 1
    else if 1 ≤ r ∧ x.val = r ∧ y.val = 0 then 1
    else 0
  let U : ℕ → ℝ := fun k => D0 * (Finset.range k).sum (fun j => D1 ^ j)
  let v : Fin (r + 1) → ℝ := fun x => U x.val - U r
  (∀ x y : Fin (r + 1), 0 ≤ w x y) ∧
  (∀ x y : Fin (r + 1), w x y = 0 ∨ 1 ≤ w x y) ∧
  (∀ x : Fin (r + 1), Finset.univ.sum (fun y : Fin (r + 1) => w x y) ≤ D1) ∧
  (∀ x : Fin (r + 1), Finset.univ.sum (fun y : Fin (r + 1) => w x y * (v y - v x)) ≤ D0) ∧
  (∀ a b : Fin (r + 1), Relation.ReflTransGen (fun x y => 0 < w x y) a b) ∧
  (∀ x : Fin (r + 1), v 0 ≤ v x) ∧
  v (Fin.last r) = 0 ∧
  -v 0 = D0 * (Finset.range r).sum (fun j => D1 ^ j) ∧
  (∀ (k : ℕ) (p : Fin (k + 1) → Fin (r + 1)),
    p 0 = 0 → p (Fin.last k) = Fin.last r →
    (∀ i : Fin k, 0 < w (p i.castSucc) (p i.succ)) → r ≤ k)) ∧
(∀ (n' N R : ℕ) (p e : Fin n' → ℕ) (K : ℝ),
  5 ≤ n' →
  1 ≤ N →
  1 ≤ R →
  N ≤ 2 ^ 8 * R →
  0 < K →
  Function.Injective p →
  (∀ i : Fin n', Nat.Prime (p i) ∧ Odd (p i) ∧ p i ∣ N) →
  (∀ i : Fin n', 1 ≤ e i) →
  let b0 : ℕ := if Even n' then 2 else 3
  let M : Fin n' → Finset (Fin n') := fun j =>
    Finset.univ.filter (fun i : Fin n' => (i.val + n' - j.val) % n' < b0)
  (∀ j : Fin n',
    ((Finset.univ.filter (fun i : Fin n' => i ∉ M j)).prod (fun i => (2 * e i : ℝ))) ≤
      K * (N : ℝ) ^ ((8 : ℝ) / 3) *
        ((M j).prod (fun i => (p i : ℝ)))) →
  Even (n' - b0) ∧
  2 ≤ n' - b0 ∧
  (∀ j : Fin n', (M j).card = b0) ∧
  (∀ i : Fin n', (Finset.univ.filter (fun j : Fin n' => i ∈ M j)).card = b0) ∧
  (∀ i : Fin n', (Finset.univ.filter (fun j : Fin n' => i ∉ M j)).card = n' - b0) ∧
  Finset.univ.prod p ≤ N ∧
  Finset.univ.prod (fun i : Fin n' => (1 + e i : ℝ)) ≤
    Finset.univ.prod (fun i : Fin n' => (2 * e i : ℝ)) ∧
  Finset.univ.prod (fun i : Fin n' => (2 * e i : ℝ)) ≤
    K ^ ((n' : ℝ) / ((n' - b0 : ℕ) : ℝ)) *
      (N : ℝ) ^ ((8 : ℝ) / 3 + 11 * (b0 : ℝ) / (3 * ((n' - b0 : ℕ) : ℝ))) ∧
  Real.log (Finset.univ.prod (fun i : Fin n' => (1 + e i : ℝ))) ≤
    ((n' : ℝ) / ((n' - b0 : ℕ) : ℝ)) * Real.log K +
      ((8 : ℝ) / 3 + 11 * (b0 : ℝ) / (3 * ((n' - b0 : ℕ) : ℝ))) *
        (Real.log (R : ℝ) + 8 * Real.log 2)) ∧
(∀ (s R : ℕ) (p e : Fin s → ℕ) (Y K3 : ℝ),
  1 ≤ R →
  0 < Y →
  0 < K3 →
  Function.Injective p →
  (∀ i : Fin s, Nat.Prime (p i) ∧ p i ∣ R) →
  (∀ i : Fin s, 1 ≤ e i) →
  Finset.univ.prod (fun i : Fin s => (e i : ℝ)) ≤ K3 * (R : ℝ) ^ 3 →
  let W : ℝ := Real.log (R : ℝ)
  let smallSet : Finset (Fin s) :=
    Finset.univ.filter (fun i : Fin s => (e i : ℝ) ≤ Real.exp Y)
  let largeSet : Finset (Fin s) :=
    Finset.univ.filter (fun i : Fin s => Real.exp Y < (e i : ℝ))
  Real.log (((smallSet.prod (fun i => p i ^ e i) : ℕ) : ℝ)) ≤ W * Real.exp Y ∧
  (largeSet.card : ℝ) ≤ (3 * W + Real.log K3) / Y) ∧
(∀ (s : ℕ) (x : Fin s → ℝ) (W : ℝ),
  1 ≤ s →
  (∀ i : Fin s, 0 < x i) →
  Finset.univ.sum x = W →
  Finset.univ.prod (fun i : Fin s => 2 + x i) ≤ (2 + W / (s : ℝ)) ^ s ∧
  Finset.univ.sum (fun i : Fin s => Real.log (2 + x i)) ≤
    (s : ℝ) * Real.log (2 + W / (s : ℝ)) ∧
  (Finset.univ.sum (fun i : Fin s => Real.log (2 + x i)) =
    (s : ℝ) * Real.log (2 + W / (s : ℝ)) ↔
      ∀ i : Fin s, x i = W / (s : ℝ)))) := by
  exact ⟨PastenSix.part0,PastenSix.part1,PastenSix.part2,PastenSix.part3,PastenSix.part4,PastenSix.part5⟩



