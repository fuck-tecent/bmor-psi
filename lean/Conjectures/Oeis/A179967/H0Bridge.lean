import Conjectures.Oeis.A179967.PrefixDP2
import Conjectures.Oeis.A179967.Core
import Conjectures.Oeis.A179967.Reductions

noncomputable section

namespace A179967H2Bridge

open A179967PrefixDP

abbrev S3 := Multiset (Fin 3 × Fin 3)

noncomputable def h0Tag (x : Fin 21) : ℕ := if x.1 < 7 then 0 else if x.1 < 14 then 2 else 1

noncomputable def h0Tag3 (x : Fin 21) : Fin 3 := if x.1 < 7 then 0 else if x.1 < 14 then 2 else 1

private lemma h0Tag3_val (x : Fin 21) : (h0Tag3 x).val = h0Tag x := by
  unfold h0Tag3 h0Tag
  split_ifs <;> rfl

noncomputable def h0AdjR (a b : Fin 21) : Prop :=
  (a.1 / 7 + 1 = b.1 / 7 ∧ a.1 % 7 ≤ b.1 % 7) ∨ (b.1 / 7 + 1 = a.1 / 7 ∧ b.1 % 7 ≤ a.1 % 7)

instance instDecidableRelH0AdjR : DecidableRel h0AdjR := fun a b => by
  unfold h0AdjR
  infer_instance

private lemma h0AdjR_symm (a b : Fin 21) : h0AdjR a b ↔ h0AdjR b a := by
  unfold h0AdjR
  omega

noncomputable def h0CountR (k : ℕ) : ℕ :=
  Nat.card { P : Finset (List (Fin 21)) //
    (∀ p ∈ P, p ≠ [] ∧ p.Nodup ∧ p.IsChain h0AdjR) ∧
    (∀ p ∈ P, ∀ q ∈ P, p ≠ q → List.Disjoint p q) ∧
    (∀ v : Fin 21, ∃ p ∈ P, v ∈ p) ∧
    (∑ p ∈ P, 8 ^ (3 * h0Tag (p.headD 0) + h0Tag (p.getLastD 0))) = k }

noncomputable def stR (t w : Fin 3) (g : S3 → ℕ) (M : S3) : ℕ :=
  let E := M.erase
  (if (w, w) ∈ M then g (E (w, w)) else 0) +
  ∑ a : Fin 3,
    ((if (a, w) ∈ M then (M.count (a, t) + 1) * g (E (a, w) + {(a, t)}) else 0) +
     (if (w, a) ∈ M then (M.count (t, a) + 1) * g (E (w, a) + {(t, a)}) else 0) +
     ∑ d : Fin 3,
       if (a, d) ∈ M then
         let Q := E (a, d) + {(a, t)} + {(t, d)}
         Q.count (a, t) * (Q.count (t, d) - (if a = t ∧ d = t then 1 else 0)) * g Q
       else 0)

noncomputable def okR (f : ℕ → S3 → ℕ) : Prop :=
  (∀ M, f 0 M = if M = 0 then 1 else 0) ∧
  ∀ s < 21, ∀ M,
    f (s + 1) M =
      let l := 1 + (22 - s) / 3
      if M.countP (·.1 = 2) ≤ l ∧ M.countP (·.2 = 2) ≤ l ∧ (s = 20 → (2, 2) ∉ M) then
        if s % 3 = 0 then (if (0, 0) ∈ M then f s (M.erase (0, 0)) else 0)
        else if s % 3 = 1 then stR 0 2 (f s) M
        else stR 2 1 (f s) M
      else 0

noncomputable def KR (k : ℕ) : S3 :=
  ∑ a : Fin 3, ∑ b : Fin 3, Multiset.replicate ((k / 8 ^ (3 * a.1 + b.1)) % 8) (a, b)

noncomputable def h0Order : Equiv.Perm (Fin 21) where
  toFun i := ⟨7 * (i.val % 3) + i.val / 3, by omega⟩
  invFun j := ⟨3 * (j.val % 7) + j.val / 7, by omega⟩
  left_inv i := Fin.ext (by dsimp; omega)
  right_inv j := Fin.ext (by dsimp; omega)

noncomputable def h0Fin3Sched : SigSchedule h0AdjR h0Order (Fin 3) where
  sig _ u := h0Tag3 u
  stepInfo s a :=
    if s % 3 = 0 then (false, a)
    else if s % 3 = 1 then (a == 0, a)
    else (a == 2, a)
  newSig s :=
    if s % 3 = 0 then 0 else if s % 3 = 1 then 2 else 1
  adj_spec s hs u hu := by
    have hlt : (h0Order.symm u).val < s := (mem_prefixSet h0Order s u).mp hu
    have hall : ∀ (t : Fin 21) (v : Fin 21), (h0Order.symm v).val < t.val →
        ((if t.1 % 3 = 0 then (false, h0Tag3 v)
          else if t.1 % 3 = 1 then (h0Tag3 v == 0, h0Tag3 v)
          else (h0Tag3 v == 2, h0Tag3 v)).1 = true ↔ h0AdjR v (h0Order t)) := by
      decide
    exact hall ⟨s, hs⟩ u hlt
  next_spec s _ u _ := by
    split_ifs <;> rfl
  new_spec s hs := by
    have hall : ∀ t : Fin 21, h0Tag3 (h0Order t) =
        (if t.1 % 3 = 0 then 0 else if t.1 % 3 = 1 then 2 else 1) := by
      decide
    exact hall ⟨s, hs⟩

noncomputable def h0Keep3 (s : ℕ) (M : S3) : Bool :=
  decide (M.countP (·.1 = 2) ≤ 1 + (23 - s) / 3) &&
  decide (M.countP (·.2 = 2) ≤ 1 + (23 - s) / 3) &&
  decide (s = 21 → (2, 2) ∉ M)

/-! ## Exact Backward Formula for `stepDist` on `Fin 3` -/

private lemma count_map_of_inj {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → β) (hf : Function.Injective f) (M : Multiset α) (a : α) :
    (M.map f).count (f a) = M.count a := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    rw [Multiset.map_cons, Multiset.count_cons, Multiset.count_cons, ih]
    by_cases h : a = x
    · subst h; simp
    · have hne : f a ≠ f x := fun he => h (hf he)
      simp [h, hne]

private lemma multisetSelectOne_count_list {β : Type*} [DecidableEq β] :
    ∀ (l : List β) (p : β) (R : Multiset β),
      (multisetSelectOne (l : Multiset β)).count (p, R) =
        if p ::ₘ R = (l : Multiset β) then (l : Multiset β).count p else 0
  | [], p, R => by
    have hne : p ::ₘ R ≠ 0 := Multiset.cons_ne_zero
    have hsel : multisetSelectOne (([] : List β) : Multiset β) = 0 := by
      rw [multisetSelectOne_coe]; rfl
    rw [hsel]
    simp [hne]
  | a :: as, p, R => by
    have hstep :
        multisetSelectOne ((a :: as : List β) : Multiset β) =
          (a, (as : Multiset β)) ::ₘ (multisetSelectOne (as : Multiset β)).map (fun q => (q.1, a ::ₘ q.2)) := by
      rw [multisetSelectOne_coe, selectOne, List.map_cons, List.map_map,
          ← Multiset.cons_coe, multisetSelectOne_coe, Multiset.map_coe, List.map_map]
      rfl
    rw [hstep, Multiset.count_cons]
    have hmap_count :
        ((multisetSelectOne (as : Multiset β)).map (fun q => (q.1, a ::ₘ q.2))).count (p, R) =
          if a ∈ R then (multisetSelectOne (as : Multiset β)).count (p, R.erase a) else 0 := by
      by_cases haR : a ∈ R
      · rw [if_pos haR]
        have hRa : a ::ₘ R.erase a = R := Multiset.cons_erase haR
        have hinj : Function.Injective (fun q : β × Multiset β => (q.1, a ::ₘ q.2)) := by
          intro q₁ q₂ hq
          rcases Prod.mk.inj hq with ⟨h1, h2⟩
          exact Prod.ext h1 ((Multiset.cons_inj_right a).mp h2)
        have h := count_map_of_inj (fun q : β × Multiset β => (q.1, a ::ₘ q.2)) hinj
          (multisetSelectOne (as : Multiset β)) (p, R.erase a)
        dsimp only at h
        rw [hRa] at h
        exact h
      · rw [if_neg haR, Multiset.count_eq_zero]
        intro hmem
        rw [Multiset.mem_map] at hmem
        rcases hmem with ⟨q, _, hq⟩
        rcases Prod.mk.inj hq with ⟨_, h2⟩
        exact haR (h2 ▸ Multiset.mem_cons_self a q.2)
    rw [hmap_count]
    have hih := fun R' => multisetSelectOne_count_list as p R'
    by_cases hpa : p = a
    · subst hpa
      by_cases hRas : R = (as : Multiset β)
      · subst hRas
        have heq : p ::ₘ (as : Multiset β) = ((p :: as : List β) : Multiset β) := rfl
        rw [if_pos rfl, if_pos heq]
        change (if p ∈ (as : Multiset β) then
          (multisetSelectOne (as : Multiset β)).count (p, (as : Multiset β).erase p) else 0) + 1 =
          (p ::ₘ (as : Multiset β)).count p
        rw [Multiset.count_cons_self]
        by_cases hpas : p ∈ (as : Multiset β)
        · rw [if_pos hpas, hih ((as : Multiset β).erase p), if_pos (Multiset.cons_erase hpas)]
        · rw [if_neg hpas, Multiset.count_eq_zero.mpr hpas]
      · have hne : p ::ₘ R ≠ ((p :: as : List β) : Multiset β) := fun h =>
          hRas ((Multiset.cons_inj_right p).mp h)
        have hpair_ne : (p, R) ≠ (p, (as : Multiset β)) := fun h => hRas (Prod.mk.inj h).2
        rw [if_neg hpair_ne, if_neg hne, add_zero]
        by_cases hpR : p ∈ R
        · rw [if_pos hpR, hih (R.erase p)]
          have hne' : p ::ₘ R.erase p ≠ (as : Multiset β) := by
            rw [Multiset.cons_erase hpR]; exact hRas
          rw [if_neg hne']
        · rw [if_neg hpR]
    · have hpair_ne : (p, R) ≠ (a, (as : Multiset β)) := fun h => hpa (Prod.mk.inj h).1
      rw [if_neg hpair_ne, add_zero]
      by_cases haR : a ∈ R
      · rw [if_pos haR, hih (R.erase a)]
        have hiff : p ::ₘ R.erase a = (as : Multiset β) ↔ p ::ₘ R = ((a :: as : List β) : Multiset β) := by
          constructor
          · intro h
            calc p ::ₘ R = p ::ₘ (a ::ₘ R.erase a) := by rw [Multiset.cons_erase haR]
              _ = a ::ₘ (p ::ₘ R.erase a) := Multiset.cons_swap p a _
              _ = a ::ₘ (as : Multiset β) := by rw [h]
          · intro h
            have h' : a ::ₘ (p ::ₘ R.erase a) = a ::ₘ (as : Multiset β) := by
              rw [Multiset.cons_swap, Multiset.cons_erase haR]; exact h
            exact (Multiset.cons_inj_right a).mp h'
        by_cases h1 : p ::ₘ R.erase a = (as : Multiset β)
        · rw [if_pos h1, if_pos (hiff.mp h1)]
          change (as : Multiset β).count p = (a ::ₘ (as : Multiset β)).count p
          rw [Multiset.count_cons_of_ne hpa]
        · rw [if_neg h1, if_neg (mt hiff.mpr h1)]
      · rw [if_neg haR]
        have hne : p ::ₘ R ≠ ((a :: as : List β) : Multiset β) := by
          intro h
          have ha_in : a ∈ p ::ₘ R := h ▸ Multiset.mem_cons_self a (as : Multiset β)
          rcases Multiset.mem_cons.mp ha_in with rfl | hmem
          · exact hpa rfl
          · exact haR hmem
        rw [if_neg hne]

private lemma multisetSelectOne_count {β : Type*} [DecidableEq β]
    (M : Multiset β) (p : β) (R : Multiset β) :
    (multisetSelectOne M).count (p, R) = if p ::ₘ R = M then M.count p else 0 :=
  Quotient.inductionOn M (fun l => multisetSelectOne_count_list l p R)

private lemma count_bind_eq {α β : Type*} [DecidableEq β] (M : Multiset α) (f : α → Multiset β) (b : β) :
    (M.bind f).count b = (M.map (fun a => (f a).count b)).sum := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [Multiset.cons_bind, Multiset.count_add, ih]

private lemma multiset_sum_ite_eq {α : Type*} [DecidableEq α] (M : Multiset α) (x : α) (c : ℕ) :
    (M.map (fun a => if a = x then c else 0)).sum = M.count x * c := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.count_cons]
    by_cases h : x = a
    · subst h; simp [Nat.add_mul, Nat.add_comm]
    · have hne : a ≠ x := Ne.symm h
      simp [h, hne]

private lemma multisetSelectTwo_count {β : Type*} [DecidableEq β]
    (M₀ : Multiset β) (p q : β) (R : Multiset β) :
    (multisetSelectTwo M₀).count (p, q, R) =
      if p ::ₘ q ::ₘ R = M₀ then M₀.count p * (M₀.count q - if p = q then 1 else 0) else 0 := by
  unfold multisetSelectTwo
  rw [count_bind_eq]
  have hfn :
      (multisetSelectOne M₀).map
        (fun a => ((multisetSelectOne a.2).map (fun r => (a.1, r.1, r.2))).count (p, q, R)) =
      (multisetSelectOne M₀).map
        (fun a => if a = (p, q ::ₘ R) then (q ::ₘ R).count q else 0) := by
    apply Multiset.map_congr rfl
    intro a _
    by_cases hp : a.1 = p
    · have hinj : Function.Injective (fun r : β × Multiset β => (a.1, r.1, r.2)) := by
        intro r₁ r₂ hr
        rcases Prod.mk.inj hr with ⟨_, hr2⟩
        rcases Prod.mk.inj hr2 with ⟨h1, h2⟩
        exact Prod.ext h1 h2
      have hc : ((multisetSelectOne a.2).map (fun r => (a.1, r.1, r.2))).count (p, q, R) =
          (multisetSelectOne a.2).count (q, R) := by
        rw [← hp]
        exact count_map_of_inj (fun r : β × Multiset β => (a.1, r.1, r.2)) hinj _ (q, R)
      rw [hc, multisetSelectOne_count]
      by_cases hR : q ::ₘ R = a.2
      · have ha : a = (p, q ::ₘ R) := Prod.ext hp hR.symm
        rw [if_pos hR, if_pos ha, hR]
      · have hne : a ≠ (p, q ::ₘ R) := fun he => hR (Prod.mk.inj he).2.symm
        rw [if_neg hR, if_neg hne]
    · have hne : a ≠ (p, q ::ₘ R) := fun he => hp (Prod.mk.inj he).1
      rw [if_neg hne, Multiset.count_eq_zero]
      intro hmem
      rw [Multiset.mem_map] at hmem
      rcases hmem with ⟨r, _, hr⟩
      exact hp (Prod.mk.inj hr).1
  rw [hfn, multiset_sum_ite_eq, multisetSelectOne_count]
  by_cases hM : p ::ₘ q ::ₘ R = M₀
  · rw [if_pos hM, if_pos hM]
    congr 1
    have hcnt : (p ::ₘ q ::ₘ R).count q = M₀.count q := congrArg (fun M => M.count q) hM
    by_cases hpq : p = q
    · subst hpq
      rw [if_pos rfl]
      rw [Multiset.count_cons_self] at hcnt
      omega
    · rw [if_neg hpq, Nat.sub_zero]
      rw [Multiset.count_cons_of_ne (Ne.symm hpq)] at hcnt
      exact hcnt
  · rw [if_neg hM, if_neg hM, zero_mul]

private lemma count_map_filter_eq_sum {α γ ι : Type*} [DecidableEq α] [DecidableEq γ] [Fintype ι]
    (A : Multiset α) (P : α → Prop) [DecidablePred P] (g : α → γ) (M : γ)
    (cond : ι → Prop) [DecidablePred cond] (pre : ι → α)
    (hinj : ∀ i j, cond i → cond j → pre i = pre j → i = j)
    (hiff : ∀ x, (P x ∧ g x = M) ↔ ∃ i, cond i ∧ x = pre i) :
    ((A.filter P).map g).count M = ∑ i : ι, if cond i then A.count (pre i) else 0 := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    rw [Multiset.filter_cons]
    have hrhs :
        (∑ i : ι, if cond i then (x ::ₘ s).count (pre i) else 0) =
          (∑ i : ι, if cond i then s.count (pre i) else 0) +
          (∑ i : ι, if cond i ∧ x = pre i then 1 else 0) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hc : cond i
      · rw [if_pos hc, if_pos hc, Multiset.count_cons]
        by_cases hx : pre i = x
        · simp [hc, hx.symm]
        · simp [hc, hx, Ne.symm hx]
      · simp [hc]
    rw [hrhs, ← ih]
    have h1 : (∑ i : ι, if cond i ∧ x = pre i then 1 else 0) = if P x ∧ g x = M then 1 else 0 := by
      by_cases hpx : P x ∧ g x = M
      · rw [if_pos hpx]
        rcases (hiff x).mp hpx with ⟨i₀, hi₀, hx₀⟩
        rw [Finset.sum_eq_single i₀]
        · simp [hi₀, hx₀]
        · intro j _ hj
          have hnot : ¬ (cond j ∧ x = pre j) := fun ⟨hcj, hxj⟩ =>
            hj (hinj j i₀ hcj hi₀ (hxj.symm.trans hx₀))
          simp [hnot]
        · intro habs; exact absurd (Finset.mem_univ i₀) habs
      · rw [if_neg hpx]
        apply Finset.sum_eq_zero
        intro i _
        have hnot : ¬ (cond i ∧ x = pre i) := fun h => hpx ((hiff x).mpr ⟨i, h⟩)
        simp [hnot]
    rw [h1]
    by_cases hP : P x
    · rw [if_pos hP, Multiset.map_add, Multiset.map_singleton, Multiset.count_add, Multiset.count_singleton]
      by_cases hg : g x = M
      · simp [hP, hg, add_comm]
      · simp [hP, hg, Ne.symm hg]
    · simp [hP]

private lemma finsupp_sum_ite_single {α : Type*} [DecidableEq α] (d : α →₀ ℕ) (x : α) (c : ℕ) :
    ∑ m ∈ d.support, d m * (if x = m then c else 0) = c * d x := by
  by_cases hx : x ∈ d.support
  · rw [Finset.sum_eq_single x]
    · simp [Nat.mul_comm]
    · intro m _ hmx
      simp [Ne.symm hmx]
    · intro habs; exact absurd hx habs
  · have hdx : d x = 0 := Finsupp.notMem_support_iff.mp hx
    rw [hdx, mul_zero]
    apply Finset.sum_eq_zero
    intro m hm
    have hne : x ≠ m := fun he => hx (he ▸ hm)
    simp [hne]

private lemma stepDist_no_adj (w : Fin 3) (d : S3 →₀ ℕ) (M : S3) :
    stepDist (fun a => (false, a)) w d M = if (w, w) ∈ M then d (M.erase (w, w)) else 0 := by
  rw [stepDist_apply]
  have hraw : ∀ M₀ : S3,
      (rawTransitions (fun a => (false, a)) w M₀).count M =
        if (w, w) ∈ M ∧ M.erase (w, w) = M₀ then 1 else 0 := by
    intro M₀
    unfold rawTransitions
    simp only [Multiset.map_id', Multiset.filter_false, Multiset.map_zero,
      Bool.false_eq_true, false_and, add_zero, Multiset.count_singleton]
    by_cases h1 : (w, w) ∈ M ∧ M.erase (w, w) = M₀
    · rw [if_pos h1]
      have heq : (w, w) ::ₘ M₀ = M := by rw [← h1.2, Multiset.cons_erase h1.1]
      rw [if_pos heq.symm]
    · rw [if_neg h1]
      have hne : M ≠ (w, w) ::ₘ M₀ := by
        intro heq
        apply h1
        refine ⟨heq ▸ Multiset.mem_cons_self _ _, ?_⟩
        rw [heq, Multiset.erase_cons_head]
      rw [if_neg hne]
  rw [Finset.sum_congr rfl (fun M₀ _ => by rw [hraw M₀])]
  by_cases hmem : (w, w) ∈ M
  · simp only [hmem, true_and, ↓reduceIte]
    simpa [one_mul] using finsupp_sum_ite_single d (M.erase (w, w)) 1
  · simp [hmem]

private lemma stepDist_single_adj (t w : Fin 3) (htw : t ≠ w) (d : S3 →₀ ℕ) (M : S3) :
    stepDist (fun a => (a == t, a)) w d M = stR t w d M := by
  rw [stepDist_apply]
  have hsplit : ∀ M₀ : S3,
      (rawTransitions (fun a => (a == t, a)) w M₀).count M =
        (if (w, w) ∈ M ∧ M.erase (w, w) = M₀ then 1 else 0) +
        (∑ a : Fin 3, if (a, w) ∈ M ∧ M.erase (a, w) + {(a, t)} = M₀ then M.count (a, t) + 1 else 0) +
        (∑ a : Fin 3, if (w, a) ∈ M ∧ M.erase (w, a) + {(t, a)} = M₀ then M.count (t, a) + 1 else 0) +
        (∑ a : Fin 3, ∑ b : Fin 3,
          let Q := M.erase (a, b) + {(a, t)} + {(t, b)}
          if (a, b) ∈ M ∧ Q = M₀ then
            Q.count (a, t) * (Q.count (t, b) - if a = t ∧ b = t then 1 else 0)
          else 0) := by
    intro M₀
    unfold rawTransitions
    simp only [Multiset.map_id']
    rw [Multiset.count_add, Multiset.count_add, Multiset.count_add]
    have h1 : ({(w, w) ::ₘ M₀} : Multiset S3).count M =
        if (w, w) ∈ M ∧ M.erase (w, w) = M₀ then 1 else 0 := by
      rw [Multiset.count_singleton]
      by_cases h : (w, w) ∈ M ∧ M.erase (w, w) = M₀
      · rw [if_pos h, if_pos (by rw [← h.2, Multiset.cons_erase h.1])]
      · rw [if_neg h, if_neg]
        intro heq
        exact h ⟨heq ▸ Multiset.mem_cons_self _ _, by rw [heq, Multiset.erase_cons_head]⟩
    have h2 :
        (((multisetSelectOne M₀).filter (fun p => (p.1.2 == t) = true)).map
            (fun p => (p.1.1, w) ::ₘ p.2)).count M =
          ∑ a : Fin 3, if (a, w) ∈ M ∧ M.erase (a, w) + {(a, t)} = M₀ then M.count (a, t) + 1 else 0 := by
      rw [count_map_filter_eq_sum (multisetSelectOne M₀) (fun p => (p.1.2 == t) = true)
        (fun p => (p.1.1, w) ::ₘ p.2) M (fun a : Fin 3 => (a, w) ∈ M)
        (fun a => ((a, t), M.erase (a, w)))]
      · apply Finset.sum_congr rfl
        intro a _
        by_cases haw : (a, w) ∈ M
        · rw [if_pos haw, multisetSelectOne_count]
          have hcomm : (a, t) ::ₘ M.erase (a, w) = M.erase (a, w) + {(a, t)} := by
            rw [add_comm, Multiset.singleton_add]
          rw [hcomm]
          by_cases heq : M.erase (a, w) + {(a, t)} = M₀
          · rw [if_pos heq, if_pos ⟨haw, heq⟩, ← heq]
            have hne : (a, t) ≠ (a, w) := fun h => htw (Prod.mk.inj h).2
            rw [Multiset.count_add, Multiset.count_singleton_self, Multiset.count_erase_of_ne hne]
          · rw [if_neg heq, if_neg (fun h => heq h.2)]
        · simp [haw]
      · intro i j _ _ h
        exact (Prod.mk.inj (Prod.mk.inj h).1).1
      · rintro ⟨⟨a, b⟩, R⟩
        simp only [beq_iff_eq]
        constructor
        · rintro ⟨rfl, hM⟩
          refine ⟨a, hM ▸ Multiset.mem_cons_self _ _, ?_⟩
          refine Prod.ext rfl ?_
          rw [← hM, Multiset.erase_cons_head]
        · rintro ⟨a', ha', heq⟩
          rcases Prod.mk.inj heq with ⟨hp, rfl⟩
          rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
          exact ⟨rfl, Multiset.cons_erase ha'⟩
    have h3 :
        (((multisetSelectOne M₀).filter (fun p => (p.1.1 == t) = true)).map
            (fun p => (w, p.1.2) ::ₘ p.2)).count M =
          ∑ a : Fin 3, if (w, a) ∈ M ∧ M.erase (w, a) + {(t, a)} = M₀ then M.count (t, a) + 1 else 0 := by
      rw [count_map_filter_eq_sum (multisetSelectOne M₀) (fun p => (p.1.1 == t) = true)
        (fun p => (w, p.1.2) ::ₘ p.2) M (fun a : Fin 3 => (w, a) ∈ M)
        (fun a => ((t, a), M.erase (w, a)))]
      · apply Finset.sum_congr rfl
        intro a _
        by_cases hwa : (w, a) ∈ M
        · rw [if_pos hwa, multisetSelectOne_count]
          have hcomm : (t, a) ::ₘ M.erase (w, a) = M.erase (w, a) + {(t, a)} := by
            rw [add_comm, Multiset.singleton_add]
          rw [hcomm]
          by_cases heq : M.erase (w, a) + {(t, a)} = M₀
          · rw [if_pos heq, if_pos ⟨hwa, heq⟩, ← heq]
            have hne : (t, a) ≠ (w, a) := fun h => htw (Prod.mk.inj h).1
            rw [Multiset.count_add, Multiset.count_singleton_self, Multiset.count_erase_of_ne hne]
          · rw [if_neg heq, if_neg (fun h => heq h.2)]
        · simp [hwa]
      · intro i j _ _ h
        exact (Prod.mk.inj (Prod.mk.inj h).1).2
      · rintro ⟨⟨a, b⟩, R⟩
        simp only [beq_iff_eq]
        constructor
        · rintro ⟨rfl, hM⟩
          refine ⟨b, hM ▸ Multiset.mem_cons_self _ _, ?_⟩
          refine Prod.ext rfl ?_
          rw [← hM, Multiset.erase_cons_head]
        · rintro ⟨b', hb', heq⟩
          rcases Prod.mk.inj heq with ⟨hp, rfl⟩
          rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
          exact ⟨rfl, Multiset.cons_erase hb'⟩
    have h4 :
        (((multisetSelectTwo M₀).filter
            (fun p => (p.1.2 == t) = true ∧ (p.2.1.1 == t) = true)).map
            (fun p => (p.1.1, p.2.1.2) ::ₘ p.2.2)).count M =
          ∑ a : Fin 3, ∑ b : Fin 3,
            let Q := M.erase (a, b) + {(a, t)} + {(t, b)}
            if (a, b) ∈ M ∧ Q = M₀ then
              Q.count (a, t) * (Q.count (t, b) - if a = t ∧ b = t then 1 else 0)
            else 0 := by
      rw [count_map_filter_eq_sum (multisetSelectTwo M₀)
        (fun p => (p.1.2 == t) = true ∧ (p.2.1.1 == t) = true)
        (fun p => (p.1.1, p.2.1.2) ::ₘ p.2.2) M (fun ab : Fin 3 × Fin 3 => ab ∈ M)
        (fun ab => ((ab.1, t), (t, ab.2), M.erase ab))]
      · rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro b _
        dsimp only
        by_cases hab : (a, b) ∈ M
        · rw [if_pos hab, multisetSelectTwo_count]
          have hcomm : (a, t) ::ₘ (t, b) ::ₘ M.erase (a, b) = M.erase (a, b) + {(a, t)} + {(t, b)} := by
            rw [Multiset.ext]; intro x; simp [Multiset.count_cons, Multiset.count_add, Multiset.count_singleton]; omega
          rw [hcomm]
          by_cases heq : M.erase (a, b) + {(a, t)} + {(t, b)} = M₀
          · have h_lhs : (if M.erase (a, b) + {(a, t)} + {(t, b)} = M₀ then
                M₀.count (a, t) * (M₀.count (t, b) - if (a, t) = (t, b) then 1 else 0) else 0) =
                M₀.count (a, t) * (M₀.count (t, b) - if (a, t) = (t, b) then 1 else 0) := if_pos heq
            have h_rhs : (if (a, b) ∈ M ∧ M.erase (a, b) + {(a, t)} + {(t, b)} = M₀ then
                (M.erase (a, b) + {(a, t)} + {(t, b)}).count (a, t) *
                  ((M.erase (a, b) + {(a, t)} + {(t, b)}).count (t, b) - if a = t ∧ b = t then 1 else 0) else 0) =
                (M.erase (a, b) + {(a, t)} + {(t, b)}).count (a, t) *
                  ((M.erase (a, b) + {(a, t)} + {(t, b)}).count (t, b) - if a = t ∧ b = t then 1 else 0) :=
              if_pos ⟨hab, heq⟩
            rw [h_lhs, h_rhs, ← heq]
            have hpq : ((a, t) = (t, b)) ↔ (a = t ∧ b = t) := by
              constructor
              · intro h; rcases Prod.mk.inj h with ⟨h1, h2⟩; exact ⟨h1, h2.symm⟩
              · rintro ⟨rfl, rfl⟩; rfl
            congr 2
            by_cases h : a = t ∧ b = t
            · rw [if_pos h, if_pos (hpq.mpr h)]
            · rw [if_neg h, if_neg (mt hpq.mp h)]
          · rw [if_neg heq, if_neg (fun h => heq h.2)]
        · simp [hab]
      · intro i j _ _ h
        rcases Prod.mk.inj h with ⟨h1, h2⟩
        rcases Prod.mk.inj h2 with ⟨h3, _⟩
        exact Prod.ext (Prod.mk.inj h1).1 (Prod.mk.inj h3).2
      · rintro ⟨⟨a, b⟩, ⟨c, e⟩, R⟩
        simp only [beq_iff_eq]
        constructor
        · rintro ⟨⟨rfl, rfl⟩, hM⟩
          refine ⟨(a, e), hM ▸ Multiset.mem_cons_self _ _, ?_⟩
          refine Prod.ext rfl (Prod.ext rfl ?_)
          rw [← hM, Multiset.erase_cons_head]
        · rintro ⟨⟨a', e'⟩, hae, heq⟩
          rcases Prod.mk.inj heq with ⟨h1, h2⟩
          rcases Prod.mk.inj h2 with ⟨h3, rfl⟩
          rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
          rcases Prod.mk.inj h3 with ⟨rfl, rfl⟩
          exact ⟨⟨rfl, rfl⟩, Multiset.cons_erase hae⟩
    rw [h1, h2, h3, h4]
  rw [Finset.sum_congr rfl (fun M₀ _ => by rw [hsplit M₀])]
  simp only [mul_add, Finset.sum_add_distrib]
  have hT1 :
      (∑ M₀ ∈ d.support, d M₀ * if (w, w) ∈ M ∧ M.erase (w, w) = M₀ then 1 else 0) =
        if (w, w) ∈ M then d (M.erase (w, w)) else 0 := by
    by_cases hmem : (w, w) ∈ M
    · simp only [hmem, true_and, ↓reduceIte]
      simpa [one_mul] using finsupp_sum_ite_single d (M.erase (w, w)) 1
    · simp [hmem]
  have hT2 :
      (∑ M₀ ∈ d.support, d M₀ * ∑ a : Fin 3,
          if (a, w) ∈ M ∧ M.erase (a, w) + {(a, t)} = M₀ then M.count (a, t) + 1 else 0) =
        ∑ a : Fin 3, if (a, w) ∈ M then (M.count (a, t) + 1) * d (M.erase (a, w) + {(a, t)}) else 0 := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    by_cases haw : (a, w) ∈ M
    · simp only [haw, true_and, ↓reduceIte]
      exact finsupp_sum_ite_single d (M.erase (a, w) + {(a, t)}) (M.count (a, t) + 1)
    · simp [haw]
  have hT3 :
      (∑ M₀ ∈ d.support, d M₀ * ∑ a : Fin 3,
          if (w, a) ∈ M ∧ M.erase (w, a) + {(t, a)} = M₀ then M.count (t, a) + 1 else 0) =
        ∑ a : Fin 3, if (w, a) ∈ M then (M.count (t, a) + 1) * d (M.erase (w, a) + {(t, a)}) else 0 := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    by_cases hwa : (w, a) ∈ M
    · simp only [hwa, true_and, ↓reduceIte]
      exact finsupp_sum_ite_single d (M.erase (w, a) + {(t, a)}) (M.count (t, a) + 1)
    · simp [hwa]
  have hT4 :
      (∑ M₀ ∈ d.support, d M₀ * ∑ a : Fin 3, ∑ b : Fin 3,
          let Q := M.erase (a, b) + {(a, t)} + {(t, b)}
          if (a, b) ∈ M ∧ Q = M₀ then
            Q.count (a, t) * (Q.count (t, b) - if a = t ∧ b = t then 1 else 0)
          else 0) =
        ∑ a : Fin 3, ∑ b : Fin 3,
          if (a, b) ∈ M then
            let Q := M.erase (a, b) + {(a, t)} + {(t, b)}
            Q.count (a, t) * (Q.count (t, b) - if a = t ∧ b = t then 1 else 0) * d Q
          else 0 := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    by_cases hab : (a, b) ∈ M
    · simp only [hab, true_and, ↓reduceIte]
      exact finsupp_sum_ite_single d (M.erase (a, b) + {(a, t)} + {(t, b)}) _
    · simp [hab]
  rw [hT1, hT2, hT3, hT4]
  unfold stR
  simp only [Finset.sum_add_distrib]
  omega

/-! ## Equivalence Between `okR f`, `prunedDP`, and `h0CountR` -/

private lemma okR_eq_prunedDP (f : ℕ → S3 → ℕ) (hf : okR f) :
    ∀ s ≤ 21, ∀ M : S3, f s M = prunedDP h0Fin3Sched h0Keep3 s M := by
  intro s hs
  induction s with
  | zero =>
    intro M
    rw [hf.1 M]
    unfold prunedDP
    rw [filterDist_apply]
    by_cases hM : M = 0
    · subst hM
      have hk : h0Keep3 0 0 = true := by decide
      simp [hk]
    · simp [hM]
  | succ s ih =>
    intro M
    have hs_lt : s < 21 := Nat.lt_of_succ_le hs
    have ih' := ih (Nat.le_of_lt hs_lt)
    rw [hf.2 s hs_lt M]
    unfold prunedDP
    rw [filterDist_apply]
    have hsub : 23 - (s + 1) = 22 - s := by omega
    have hs21 : (s + 1 = 21) ↔ (s = 20) := by omega
    have hkeep_iff :
        h0Keep3 (s + 1) M = true ↔
          M.countP (·.1 = 2) ≤ 1 + (22 - s) / 3 ∧
          M.countP (·.2 = 2) ≤ 1 + (22 - s) / 3 ∧
          (s = 20 → (2, 2) ∉ M) := by
      unfold h0Keep3
      simp only [hsub, hs21, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
    by_cases hcond : M.countP (·.1 = 2) ≤ 1 + (22 - s) / 3 ∧
        M.countP (·.2 = 2) ≤ 1 + (22 - s) / 3 ∧ (s = 20 → (2, 2) ∉ M)
    · rw [if_pos hcond, if_pos (hkeep_iff.mpr hcond)]
      have hfun : f s = ⇑(prunedDP h0Fin3Sched h0Keep3 s) := funext ih'
      rw [hfun]
      generalize prunedDP h0Fin3Sched h0Keep3 s = d
      by_cases hs0 : s % 3 = 0
      · have hinfo : h0Fin3Sched.stepInfo s = (fun a => (false, a)) := by
          funext a; unfold h0Fin3Sched; simp [hs0]
        have hsig : h0Fin3Sched.newSig s = 0 := by
          unfold h0Fin3Sched; simp [hs0]
        rw [if_pos hs0, hinfo, hsig]
        exact (stepDist_no_adj 0 d M).symm
      · by_cases hs1 : s % 3 = 1
        · have hinfo : h0Fin3Sched.stepInfo s = (fun a => (a == 0, a)) := by
            funext a; unfold h0Fin3Sched; simp [hs1]
          have hsig : h0Fin3Sched.newSig s = 2 := by
            unfold h0Fin3Sched; simp [hs1]
          rw [if_neg hs0, if_pos hs1, hinfo, hsig]
          exact (stepDist_single_adj 0 2 (by decide) d M).symm
        · have hinfo : h0Fin3Sched.stepInfo s = (fun a => (a == 2, a)) := by
            funext a; unfold h0Fin3Sched; simp [hs0, hs1]
          have hsig : h0Fin3Sched.newSig s = 1 := by
            unfold h0Fin3Sched; simp [hs0, hs1]
          rw [if_neg hs0, if_neg hs1, hinfo, hsig]
          exact (stepDist_single_adj 2 1 (by decide) d M).symm
    · rw [if_neg hcond, if_neg (mt hkeep_iff.mp hcond)]

private noncomputable def h0CanConsume3 (s : ℕ) : Bool := decide (s < 21 ∧ s % 3 = 2)

private lemma remFlagCount_h0CanConsume3 (s : ℕ) (hs : s ≤ 21) :
    remFlagCount h0CanConsume3 21 s = (23 - s) / 3 := by
  rw [← remFlagCountNat_eq]
  have hall : ∀ i : Fin 22, remFlagCountNat h0CanConsume3 21 i.val = (23 - i.val) / 3 := by decide
  exact hall ⟨s, by omega⟩

private lemma prunedDP_h0_eq_forestCount (M : S3)
    (h1 : M.countP (·.1 = 2) ≤ 1) (h2 : M.countP (·.2 = 2) ≤ 1) (h3 : (2, 2) ∉ M) :
    prunedDP h0Fin3Sched h0Keep3 21 M = forestCount h0Fin3Sched 21 M := by
  let termValid : S3 → Prop := fun N => N.countP (·.1 = 2) ≤ 1 ∧ N.countP (·.2 = 2) ≤ 1 ∧ (2, 2) ∉ N
  refine prunedDP_terminal_eq_forestCount h0AdjR_symm h0Fin3Sched termValid h0Keep3 ?_ M ⟨h1, h2, h3⟩
  intro s hs N himg hreach
  have hdl := canReach_deadline_bound h0Fin3Sched termValid (fun _ a => a = 2) h0CanConsume3 1
    (fun _ _ _ _ h => h)
    (fun t ht u hu hu2 hadj => by
      have hlt : (h0Order.symm u).val < t := (mem_prefixSet h0Order t u).mp hu
      change h0Tag3 u = 2 at hu2
      change h0AdjR u (h0Order ⟨t, ht⟩) at hadj
      simp only [h0Order, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk] at hlt hadj
      unfold h0Tag3 at hu2
      unfold h0AdjR at hadj
      unfold h0CanConsume3
      have huLt := u.isLt
      simp only [decide_eq_true_eq] at hadj ⊢
      split_ifs at hu2
      · exact absurd hu2 (by decide)
      · omega
      · exact absurd hu2 (by decide))
    (fun N' _ hval => by
      rw [countPredHead, countPredTail, ← Multiset.countP_eq_card_filter, ← Multiset.countP_eq_card_filter]
      exact ⟨hval.1, hval.2.1⟩)
    himg hreach
  have hrem := remFlagCount_h0CanConsume3 s hs
  have hno22 : s = 21 → (2, 2) ∉ N := by
    intro hs21
    subst hs21
    cases hreach with
    | done _ hval => exact hval.2.2
    | step _ hlt _ _ _ _ => omega
  unfold h0Keep3
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  rw [Multiset.countP_eq_card_filter, Multiset.countP_eq_card_filter]
  rw [hrem] at hdl
  exact ⟨⟨hdl.1, hdl.2⟩, hno22⟩

private lemma count_finset_sum {α ι : Type*} [DecidableEq α] (S : Finset ι) (f : ι → Multiset α) (x : α) :
    (∑ i ∈ S, f i).count x = ∑ i ∈ S, (f i).count x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.count_add, ih]

private lemma KR_count (k : ℕ) (a b : Fin 3) :
    (KR k).count (a, b) = (k / 8 ^ (3 * a.1 + b.1)) % 8 := by
  unfold KR
  rw [count_finset_sum]
  rw [Finset.sum_eq_single a]
  · rw [count_finset_sum, Finset.sum_eq_single b]
    · exact Multiset.count_replicate_self (a, b) _
    · intro b' _ hb'
      rw [Multiset.count_replicate]
      exact if_neg (fun h => hb' (Prod.mk.inj h).2)
    · intro habs; exact absurd (Finset.mem_univ b) habs
  · intro a' _ ha'
    rw [count_finset_sum]
    apply Finset.sum_eq_zero
    intro b' _
    rw [Multiset.count_replicate]
    exact if_neg (fun h => ha' (Prod.mk.inj h).1)
  · intro habs; exact absurd (Finset.mem_univ a) habs

private lemma headD_eq_head {α : Type*} (d : α) :
    ∀ (l : List α) (h : l ≠ []), l.headD d = l.head h
  | [], h => absurd rfl h
  | _ :: _, _ => rfl

private lemma getLastD_eq_getLast {α : Type*} (d : α) :
    ∀ (l : List α) (h : l ≠ []), l.getLastD d = l.getLast h
  | [], h => absurd rfl h
  | [_], _ => rfl
  | _ :: y :: xs, _ => getLastD_eq_getLast d (y :: xs) (List.cons_ne_nil y xs)

private lemma partition_tag_head_card_le_7 (P : Finset (List (Fin 21)))
    (hne : ∀ p ∈ P, p ≠ [])
    (hdisj : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → List.Disjoint p q)
    (a b : ℕ) (ha : a < 3) :
    (P.filter (fun p => h0Tag (p.headD 0) = a ∧ h0Tag (p.getLastD 0) = b)).card ≤ 7 := by
  let S := P.filter (fun p => h0Tag (p.headD 0) = a ∧ h0Tag (p.getLastD 0) = b)
  let T := Finset.univ.filter (fun v : Fin 21 => h0Tag v = a)
  have hle : S.card ≤ T.card := by
    refine Finset.card_le_card_of_injOn (fun p => p.headD 0) ?_ ?_
    · intro p hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.1⟩
    · intro p hp q hq hpq
      by_contra hne_pq
      have hpP : p ∈ P := (Finset.mem_filter.mp hp).1
      have hqP : q ∈ P := (Finset.mem_filter.mp hq).1
      have hmp : p.headD 0 ∈ p := by
        rw [headD_eq_head 0 p (hne p hpP)]; exact List.head_mem (hne p hpP)
      have hmq : q.headD 0 ∈ q := by
        rw [headD_eq_head 0 q (hne q hqP)]; exact List.head_mem (hne q hqP)
      dsimp only at hpq
      rw [← hpq] at hmq
      exact hdisj p hpP q hqP hne_pq hmp hmq
  have hT7 : (Finset.univ.filter (fun v : Fin 21 => h0Tag v = a)).card = 7 := by
    interval_cases a <;> decide
  exact hle.trans (le_of_eq hT7)

private lemma base8_reconstruct (k : ℕ) (hk : k < 8 ^ 9) :
    let d (i : ℕ) := (k / 8 ^ i) % 8
    d 0 + 8 * (d 1 + 8 * (d 2 + 8 * (d 3 + 8 * (d 4 + 8 * (d 5 + 8 * (d 6 + 8 * (d 7 + 8 * d 8))))))) = k := by
  intro d
  have hstep : ∀ n m : ℕ, (n / 8 ^ m) % 8 + 8 * (n / 8 ^ (m + 1)) = n / 8 ^ m := by
    intro n m
    have hdiv : n / 8 ^ (m + 1) = (n / 8 ^ m) / 8 := by
      rw [pow_succ, Nat.div_div_eq_div_mul]
    rw [hdiv, Nat.mod_add_div]
  have hd8 : d 8 = k / 8 ^ 8 := by
    dsimp only [d]
    exact Nat.mod_eq_of_lt (by rw [Nat.div_lt_iff_lt_mul (by decide)]; exact hk)
  rw [hd8]
  dsimp only [d]
  rw [hstep k 7, hstep k 6, hstep k 5, hstep k 4, hstep k 3, hstep k 2, hstep k 1, hstep k 0]
  simp

private lemma base8_step {a b x y : ℕ} (ha : a < 8) (hb : b < 8) (h : a + 8 * x = b + 8 * y) :
    a = b ∧ x = y := ⟨by omega, by omega⟩

private lemma sum_pow8_tag_eq (P : Finset (List (Fin 21))) :
    let c (a b : ℕ) := (P.filter (fun p => h0Tag (p.headD 0) = a ∧ h0Tag (p.getLastD 0) = b)).card
    ∑ p ∈ P, 8 ^ (3 * h0Tag (p.headD 0) + h0Tag (p.getLastD 0)) =
      c 0 0 + 8 * (c 0 1 + 8 * (c 0 2 + 8 * (c 1 0 + 8 * (c 1 1 + 8 * (c 1 2 + 8 * (c 2 0 + 8 * (c 2 1 + 8 * c 2 2))))))) := by
  intro c
  have hpt : ∀ p ∈ P,
      8 ^ (3 * h0Tag (p.headD 0) + h0Tag (p.getLastD 0)) =
        (if h0Tag (p.headD 0) = 0 ∧ h0Tag (p.getLastD 0) = 0 then 1 else 0) +
        8 * ((if h0Tag (p.headD 0) = 0 ∧ h0Tag (p.getLastD 0) = 1 then 1 else 0) +
        8 * ((if h0Tag (p.headD 0) = 0 ∧ h0Tag (p.getLastD 0) = 2 then 1 else 0) +
        8 * ((if h0Tag (p.headD 0) = 1 ∧ h0Tag (p.getLastD 0) = 0 then 1 else 0) +
        8 * ((if h0Tag (p.headD 0) = 1 ∧ h0Tag (p.getLastD 0) = 1 then 1 else 0) +
        8 * ((if h0Tag (p.headD 0) = 1 ∧ h0Tag (p.getLastD 0) = 2 then 1 else 0) +
        8 * ((if h0Tag (p.headD 0) = 2 ∧ h0Tag (p.getLastD 0) = 0 then 1 else 0) +
        8 * ((if h0Tag (p.headD 0) = 2 ∧ h0Tag (p.getLastD 0) = 1 then 1 else 0) +
        8 * (if h0Tag (p.headD 0) = 2 ∧ h0Tag (p.getLastD 0) = 2 then 1 else 0)))))))) := by
    intro p _
    have h1 : h0Tag (p.headD 0) < 3 := by unfold h0Tag; split_ifs <;> omega
    have h2 : h0Tag (p.getLastD 0) < 3 := by unfold h0Tag; split_ifs <;> omega
    generalize h0Tag (p.headD 0) = a at h1 ⊢
    generalize h0Tag (p.getLastD 0) = b at h2 ⊢
    interval_cases a <;> interval_cases b <;> decide
  rw [Finset.sum_congr rfl hpt]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole, Nat.cast_id]
  rfl

private lemma dirPath_verts_inj : Function.Injective (DirPath.verts (adj := h0AdjR)) := by
  intro p q h
  exact DirPath.ext h

private lemma forestCount_eq_h0CountR (k : ℕ) (hk : k < 8 ^ 9) :
    h0CountR k = forestCount h0Fin3Sched 21 (KR k) := by
  unfold h0CountR forestCount
  rw [← Nat.card_eq_fintype_card]
  have hproj_iff :
      ∀ (F : PrefixForest h0AdjR h0Order 21),
        let P := F.paths.image DirPath.verts
        forestProj h0Fin3Sched 21 F = KR k ↔
          (∑ p ∈ P, 8 ^ (3 * h0Tag (p.headD 0) + h0Tag (p.getLastD 0))) = k := by
    intro F P
    have hneP : ∀ p ∈ P, p ≠ [] := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨dp, _, rfl⟩
      exact dp.ne_nil
    have hdisjP : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → List.Disjoint p q := by
      intro p hp q hq hpq
      rcases Finset.mem_image.mp hp with ⟨dp1, hdp1, rfl⟩
      rcases Finset.mem_image.mp hq with ⟨dp2, hdp2, rfl⟩
      exact F.pairwise_disjoint dp1 hdp1 dp2 hdp2 (fun h => hpq (congrArg DirPath.verts h))
    have hcnt : ∀ (a b : Fin 3),
        (forestProj h0Fin3Sched 21 F).count (a, b) =
          (P.filter (fun p => h0Tag (p.headD 0) = a.1 ∧ h0Tag (p.getLastD 0) = b.1)).card := by
      intro a b
      unfold forestProj h0Fin3Sched
      dsimp only
      rw [Multiset.count_eq_card_filter_eq, Multiset.filter_map, Multiset.card_map]
      change (F.paths.filter (fun dp => (a, b) = (h0Tag3 dp.head, h0Tag3 dp.tail))).card = _
      rw [Finset.filter_image, Finset.card_image_of_injective _ dirPath_verts_inj]
      congr 1
      ext dp
      simp only [Finset.mem_filter, Prod.ext_iff, Fin.ext_iff, h0Tag3_val]
      constructor
      · rintro ⟨hdp, h1, h2⟩
        refine ⟨hdp, ?_, ?_⟩
        · rw [headD_eq_head 0 dp.verts dp.ne_nil]; exact h1.symm
        · rw [getLastD_eq_getLast 0 dp.verts dp.ne_nil]; exact h2.symm
      · rintro ⟨hdp, h1, h2⟩
        refine ⟨hdp, ?_, ?_⟩
        · rw [headD_eq_head 0 dp.verts dp.ne_nil] at h1; exact h1.symm
        · rw [getLastD_eq_getLast 0 dp.verts dp.ne_nil] at h2; exact h2.symm
    let c (a b : ℕ) := (P.filter (fun p => h0Tag (p.headD 0) = a ∧ h0Tag (p.getLastD 0) = b)).card
    let d (i : ℕ) := (k / 8 ^ i) % 8
    have hc_lt : ∀ a b, a < 3 → c a b < 8 := fun a b ha =>
      Nat.lt_succ_of_le (partition_tag_head_card_le_7 P hneP hdisjP a b ha)
    have hd_lt : ∀ i, d i < 8 := fun i => Nat.mod_lt _ (by decide)
    constructor
    · intro hproj
      have hce : ∀ a b : Fin 3, c a.1 b.1 = d (3 * a.1 + b.1) := by
        intro a b
        have h := congrArg (fun M => M.count (a, b)) hproj
        rw [hcnt a b, KR_count k a b] at h
        exact h
      have hsum := sum_pow8_tag_eq P
      dsimp only at hsum
      rw [hsum]
      change c 0 0 + 8 * (c 0 1 + 8 * (c 0 2 + 8 * (c 1 0 + 8 * (c 1 1 + 8 * (c 1 2 + 8 * (c 2 0 + 8 * (c 2 1 + 8 * c 2 2))))))) = k
      rw [show c 0 0 = d 0 from hce 0 0, show c 0 1 = d 1 from hce 0 1, show c 0 2 = d 2 from hce 0 2,
          show c 1 0 = d 3 from hce 1 0, show c 1 1 = d 4 from hce 1 1, show c 1 2 = d 5 from hce 1 2,
          show c 2 0 = d 6 from hce 2 0, show c 2 1 = d 7 from hce 2 1, show c 2 2 = d 8 from hce 2 2]
      exact base8_reconstruct k hk
    · intro hsum
      have hsum' := sum_pow8_tag_eq P
      dsimp only at hsum'
      have hrec := base8_reconstruct k hk
      dsimp only at hrec
      have heq : c 0 0 + 8 * (c 0 1 + 8 * (c 0 2 + 8 * (c 1 0 + 8 * (c 1 1 + 8 * (c 1 2 + 8 * (c 2 0 + 8 * (c 2 1 + 8 * c 2 2))))))) =
          d 0 + 8 * (d 1 + 8 * (d 2 + 8 * (d 3 + 8 * (d 4 + 8 * (d 5 + 8 * (d 6 + 8 * (d 7 + 8 * d 8))))))) := by
        rw [← hsum', hsum, hrec]
      have hb0 := base8_step (hc_lt 0 0 (by omega)) (hd_lt 0) heq
      have hb1 := base8_step (hc_lt 0 1 (by omega)) (hd_lt 1) hb0.2
      have hb2 := base8_step (hc_lt 0 2 (by omega)) (hd_lt 2) hb1.2
      have hb3 := base8_step (hc_lt 1 0 (by omega)) (hd_lt 3) hb2.2
      have hb4 := base8_step (hc_lt 1 1 (by omega)) (hd_lt 4) hb3.2
      have hb5 := base8_step (hc_lt 1 2 (by omega)) (hd_lt 5) hb4.2
      have hb6 := base8_step (hc_lt 2 0 (by omega)) (hd_lt 6) hb5.2
      have hb7 := base8_step (hc_lt 2 1 (by omega)) (hd_lt 7) hb6.2
      rw [Multiset.ext]
      rintro ⟨a, b⟩
      rw [hcnt a b, KR_count k a b]
      fin_cases a <;> fin_cases b
      · exact hb0.1
      · exact hb1.1
      · exact hb2.1
      · exact hb3.1
      · exact hb4.1
      · exact hb5.1
      · exact hb6.1
      · exact hb7.1
      · exact hb7.2
  refine Nat.card_congr ?_
  refine
    { toFun := fun ⟨P, hP1, hPdisj, hPcov, hPsum⟩ =>
        let paths : Finset (DirPath h0AdjR) :=
          P.attach.image fun p => ⟨p.val, (hP1 p.val p.property).1, (hP1 p.val p.property).2.1, (hP1 p.val p.property).2.2⟩
        let F : PrefixForest h0AdjR h0Order 21 :=
          { paths := paths
            pairwise_disjoint := by
              intro dp1 hdp1 dp2 hdp2 hne
              rcases Finset.mem_image.mp hdp1 with ⟨p1, _, rfl⟩
              rcases Finset.mem_image.mp hdp2 with ⟨p2, _, rfl⟩
              exact hPdisj p1.val p1.property p2.val p2.property (fun h => hne (DirPath.ext h))
            subset_verts := fun _ _ v _ => by rw [prefixSet_full h0Order]; exact Finset.mem_univ v
            cover := fun v _ => by
              rcases hPcov v with ⟨p, hp, hvp⟩
              exact ⟨⟨p, (hP1 p hp).1, (hP1 p hp).2.1, (hP1 p hp).2.2⟩,
                Finset.mem_image.mpr ⟨⟨p, hp⟩, Finset.mem_attach P ⟨p, hp⟩, rfl⟩, hvp⟩ }
        have hFim : F.paths.image DirPath.verts = P := by
          ext l
          simp only [F, paths, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
          constructor
          · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact hp
          · intro hl; exact ⟨⟨l, (hP1 l hl).1, (hP1 l hl).2.1, (hP1 l hl).2.2⟩, ⟨l, hl, rfl⟩, rfl⟩
        ⟨F, (hproj_iff F).mpr (by rw [hFim]; exact hPsum)⟩
      invFun := fun ⟨F, hF⟩ =>
        let P := F.paths.image DirPath.verts
        ⟨P,
          fun l hl => by
            rcases Finset.mem_image.mp hl with ⟨dp, _, rfl⟩
            exact ⟨dp.ne_nil, dp.nodup, dp.chain⟩,
          fun l1 hl1 l2 hl2 hne => by
            rcases Finset.mem_image.mp hl1 with ⟨dp1, hdp1, rfl⟩
            rcases Finset.mem_image.mp hl2 with ⟨dp2, hdp2, rfl⟩
            exact F.pairwise_disjoint dp1 hdp1 dp2 hdp2 (fun h => hne (congrArg DirPath.verts h)),
          fun v => by
            rcases F.cover v (by rw [prefixSet_full h0Order]; exact Finset.mem_univ v) with ⟨dp, hdp, hv⟩
            exact ⟨dp.verts, Finset.mem_image_of_mem DirPath.verts hdp, hv⟩,
          (hproj_iff F).mp hF⟩
      left_inv := fun ⟨P, hP1, hPdisj, hPcov, hPsum⟩ => by
        apply Subtype.ext
        ext l
        simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
        constructor
        · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact hp
        · intro hl; exact ⟨⟨l, (hP1 l hl).1, (hP1 l hl).2.1, (hP1 l hl).2.2⟩, ⟨l, hl, rfl⟩, rfl⟩
      right_inv := fun ⟨F, _⟩ => by
        apply Subtype.ext
        apply LinearForest.ext
        ext dp
        simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
        constructor
        · rintro ⟨l, ⟨dp', hdp', rfl⟩, hdp⟩
          have heq : dp' = dp := DirPath.ext (congrArg DirPath.verts hdp)
          exact heq ▸ hdp'
        · intro hdp
          exact ⟨dp.verts, ⟨dp, hdp, rfl⟩, DirPath.ext rfl⟩ }

theorem h0CountR_eq_f21 (f : ℕ → S3 → ℕ) (hf : okR f) (k : ℕ)
    (hk : k < 8 ^ 8)
    (h1 : (k / 262144) % 8 + (k / 2097152) % 8 ≤ 1)
    (h2 : (k / 64) % 8 + (k / 32768) % 8 ≤ 1) :
    h0CountR k = f 21 (KR k) := by
  rw [okR_eq_prunedDP f hf 21 le_rfl (KR k)]
  have h22 : (KR k).count (2, 2) = 0 := by
    rw [KR_count k 2 2]
    have hdiv : k / 16777216 = 0 := Nat.div_eq_of_lt (by omega)
    simpa using congrArg (· % 8) hdiv
  have hnot22 : (2, 2) ∉ KR k := Multiset.count_eq_zero.mp h22
  have hcp1 : (KR k).countP (·.1 = 2) ≤ 1 := by
    have hsum : (KR k).countP (·.1 = 2) =
        (KR k).count (2, 0) + (KR k).count (2, 1) + (KR k).count (2, 2) := by
      have hgen : ∀ M : S3, M.countP (·.1 = 2) = M.count (2, 0) + M.count (2, 1) + M.count (2, 2) := by
        intro M
        induction M using Multiset.induction_on with
        | empty => simp
        | cons x s ih =>
          rcases x with ⟨a, b⟩
          rw [Multiset.countP_cons, Multiset.count_cons, Multiset.count_cons, Multiset.count_cons, ih]
          fin_cases a <;> fin_cases b <;> simp <;> omega
      exact hgen (KR k)
    rw [hsum, h22, KR_count k 2 0, KR_count k 2 1]
    simpa using h1
  have hcp2 : (KR k).countP (·.2 = 2) ≤ 1 := by
    have hsum : (KR k).countP (·.2 = 2) =
        (KR k).count (0, 2) + (KR k).count (1, 2) + (KR k).count (2, 2) := by
      have hgen : ∀ M : S3, M.countP (·.2 = 2) = M.count (0, 2) + M.count (1, 2) + M.count (2, 2) := by
        intro M
        induction M using Multiset.induction_on with
        | empty => simp
        | cons x s ih =>
          rcases x with ⟨a, b⟩
          rw [Multiset.countP_cons, Multiset.count_cons, Multiset.count_cons, Multiset.count_cons, ih]
          fin_cases a <;> fin_cases b <;> simp <;> omega
      exact hgen (KR k)
    rw [hsum, h22, KR_count k 0 2, KR_count k 1 2]
    simpa using h2
  rw [prunedDP_h0_eq_forestCount (KR k) hcp1 hcp2 hnot22]
  exact forestCount_eq_h0CountR k (by omega)


end A179967H2Bridge

theorem A179967H2Bridge.h4_r1_h2_r1_h2 : OMA.R_oeis_a179967_R1_H4_R1_H2_R1.H2 := by
  unfold OMA.R_oeis_a179967_R1_H4_R1_H2_R1.H2
  intro _ _ _ _ _ _ _ f hf k hk h1 h2
  exact A179967H2Bridge.h0CountR_eq_f21 f hf k hk h1 h2
