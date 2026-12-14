import Conjectures.Oeis.A179967.Core
import Conjectures.Oeis.A179967.Reductions
import Conjectures.Oeis.A179967.EulerClosure
import Conjectures.Oeis.A179967.DirPrefixDP

noncomputable section

namespace A179967N5H1Bij

open A179967EulerClosure
open A179967CutList
open A179967DirPrefixDP

private lemma if_pos' {α : Sort*} {c : Prop} [Decidable c] {a b : α} (h : c) : (if c then a else b) = a := ite_eq_left_of_eq_true _ _ (eq_true h)
private lemma if_neg' {α : Sort*} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) : (if c then a else b) = b := ite_eq_right_of_eq_false _ _ (eq_false h)

abbrev S3 := Multiset (Fin 3 × Fin 3)

noncomputable def stA (t w : Fin 3) (g : S3 → ℕ) (M : S3) : ℕ :=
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

noncomputable def okA (f : ℕ → S3 → ℕ) : Prop :=
  (∀ M, f 0 M = if M = 0 then 1 else 0) ∧
  ∀ s < 19, ∀ M,
    f (s + 1) M =
      let l := 1 + ([4, 7, 10, 13, 16, 18].countP (Nat.blt s))
      if M.countP (·.1 = 2) ≤ l ∧ M.countP (·.2 = 2) ≤ l ∧ (s = 18 → (2, 2) ∉ M) then
        if s ∈ [0, 2, 5, 8, 11, 14] then (if (0, 0) ∈ M then f s (M.erase (0, 0)) else 0)
        else if s ∈ [1, 3, 6, 9, 12, 15, 17] then stA 0 2 (f s) M
        else stA 2 1 (f s) M
      else 0

noncomputable def KA (k : ℕ) : S3 :=
  ∑ a : Fin 3, ∑ b : Fin 3, Multiset.replicate ((k / 8 ^ (3 * a.1 + b.1)) % 8) (a, b)

noncomputable def rfA (m r : ℕ) : ℕ := ∏ i ∈ Finset.range r, (m + i)

noncomputable def coreA (a b c d x y : ℕ) : ℕ :=
  if a + y = d + x then a.factorial * d.factorial * rfA (a + 1 - x) c * rfA (a + y) b else 0

noncomputable def cwsA (a b c d x u v : ℕ) : ℕ :=
  if u + v = 0 then
    if a + b + c + d = 0 then 1
    else a * coreA (a - 1) b c d x 1 + b * coreA a (b - 1) c d x 1 +
         c * coreA a b (c - 1) d x 0 + d * coreA a b c (d - 1) x 0
  else coreA a b c d x u

noncomputable def clsA (M : S3) : ℕ :=
  let a := M.count (0, 0); let b := M.count (0, 1); let c := M.count (1, 0); let d := M.count (1, 1)
  let su := M.count (2, 0); let ut := M.count (0, 2); let sv := M.count (2, 1); let vt := M.count (1, 2)
  if a + b + c + d + su + ut + sv + vt = 0 then 0
  else if su + sv = 0 then
    if a + b + c + d + ut + vt = 1 then 1
    else a * cwsA (a - 1) b c d 0 ut vt + b * cwsA a (b - 1) c d 1 ut vt +
         c * cwsA a b (c - 1) d 0 ut vt + d * cwsA a b c (d - 1) 1 ut vt
  else cwsA a b c d sv ut vt

private theorem count_finset_sum {α ι : Type*} [DecidableEq α] (S : Finset ι) (f : ι → Multiset α) (x : α) :
    (∑ i ∈ S, f i).count x = ∑ i ∈ S, (f i).count x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.count_add, ih]

private theorem KA_count (k : ℕ) (a b : Fin 3) :
    (KA k).count (a, b) = (k / 8 ^ (3 * a.1 + b.1)) % 8 := by
  unfold KA
  rw [count_finset_sum, Finset.sum_eq_single a]
  · rw [count_finset_sum, Finset.sum_eq_single b]
    · exact Multiset.count_replicate_self (a, b) _
    · intro b' _ hb'; rw [Multiset.count_replicate]; exact if_neg' (fun h => hb' (Prod.mk.inj h).2)
    · intro habs; exact absurd (Finset.mem_univ b) habs
  · intro a' _ ha'
    rw [count_finset_sum]; apply Finset.sum_eq_zero; intro b' _
    rw [Multiset.count_replicate]; exact if_neg' (fun h => ha' (Prod.mk.inj h).1)
  · intro habs; exact absurd (Finset.mem_univ a) habs

private theorem coreA_eq_coreKUV (a b c d : ℕ) (s t : Bool) :
    coreA a b c d (if s then 1 else 0) (if t then 1 else 0) = coreKUV a b c d s t := by
  unfold coreA coreKUV rfA
  cases s <;> cases t <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.sub_zero, Nat.add_sub_cancel, ← rf_eq_prod]
  · by_cases h : a + 1 = d
    · subst h; simp
    · have h' : d ≠ a + 1 := fun e => h e.symm
      simp [h, h']
  · by_cases h : a + 1 = d + 1
    · have had : a = d := by omega
      subst had; simp
    · have had : a ≠ d := fun e => h (by omega)
      simp [h, had]

private theorem cwsA_eq_closeWithStart (a b c d : ℕ) (s : Bool) (u v : ℕ) (huv : u + v ≤ 1) :
    cwsA a b c d (if s then 1 else 0) u v = closeWithStart a b c d s u v := by
  unfold cwsA closeWithStart
  have hm0 : ∀ n y : ℕ, (if n = 0 then 0 else n * y) = n * y := fun n y => by by_cases h : n = 0 <;> simp [h]
  by_cases h0 : u + v = 0
  · simp only [h0, ↓reduceIte]
    by_cases h1 : a + b + c + d = 0
    · simp only [h1, ↓reduceIte]
    · simp only [h1, ↓reduceIte, hm0]
      rw [← coreA_eq_coreKUV (a - 1) b c d s true, ← coreA_eq_coreKUV a (b - 1) c d s true,
          ← coreA_eq_coreKUV a b (c - 1) d s false, ← coreA_eq_coreKUV a b c (d - 1) s false]
      simp
  · simp only [h0, ↓reduceIte]
    have hu : u = (if decide (u = 1) then 1 else 0) := by
      have : u = 0 ∨ u = 1 := by omega
      rcases this with rfl | rfl <;> simp
    conv_lhs => rw [hu]
    exact coreA_eq_coreKUV a b c d s (decide (u = 1))

private theorem clsA_eq_closeKUV (M : S3) (hsu : M.count (2, 0) + M.count (2, 1) ≤ 1)
    (hut : M.count (0, 2) + M.count (1, 2) ≤ 1) :
    clsA M = closeKUV ⟨M.count (0, 0), M.count (0, 1), M.count (1, 0), M.count (1, 1),
      M.count (2, 0), M.count (0, 2), M.count (2, 1), M.count (1, 2)⟩ := by
  unfold clsA closeKUV State8.totalComps
  dsimp only
  have hm0 : ∀ n y : ℕ, (if n = 0 then 0 else n * y) = n * y := fun n y => by by_cases h : n = 0 <;> simp [h]
  by_cases htot : M.count (0, 0) + M.count (0, 1) + M.count (1, 0) + M.count (1, 1) +
      M.count (2, 0) + M.count (0, 2) + M.count (2, 1) + M.count (1, 2) = 0
  · simp [htot]
  · simp only [htot, ↓reduceIte]
    by_cases hs : M.count (2, 0) + M.count (2, 1) = 0
    · simp only [hs, ↓reduceIte]
      have htot_eq :
          M.count (0, 0) + M.count (0, 1) + M.count (1, 0) + M.count (1, 1) + M.count (0, 2) + M.count (1, 2) =
          M.count (0, 0) + M.count (0, 1) + M.count (1, 0) + M.count (1, 1) + M.count (2, 0) + M.count (0, 2) + M.count (2, 1) + M.count (1, 2) := by
        omega
      rw [htot_eq]
      by_cases h1 : M.count (0, 0) + M.count (0, 1) + M.count (1, 0) + M.count (1, 1) +
          M.count (2, 0) + M.count (0, 2) + M.count (2, 1) + M.count (1, 2) = 1
      · simp [h1]
      · simp only [h1, ↓reduceIte, hm0]
        rw [← cwsA_eq_closeWithStart _ _ _ _ false _ _ hut, ← cwsA_eq_closeWithStart _ _ _ _ true _ _ hut,
            ← cwsA_eq_closeWithStart _ _ _ _ false _ _ hut, ← cwsA_eq_closeWithStart _ _ _ _ true _ _ hut]
        simp
    · simp only [hs, ↓reduceIte]
      have hsv : M.count (2, 1) = (if decide (M.count (2, 1) = 1) then 1 else 0) := by
        have : M.count (2, 1) = 0 ∨ M.count (2, 1) = 1 := by omega
        rcases this with h | h <;> simp [h]
      conv_lhs => rw [hsv]
      exact cwsA_eq_closeWithStart _ _ _ _ (decide (M.count (2, 1) = 1)) _ _ hut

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
      · rw [if_pos' haR]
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
      · rw [if_neg' haR, Multiset.count_eq_zero]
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
        rw [if_pos' rfl, if_pos' heq]
        change (if p ∈ (as : Multiset β) then
          (multisetSelectOne (as : Multiset β)).count (p, (as : Multiset β).erase p) else 0) + 1 =
          (p ::ₘ (as : Multiset β)).count p
        rw [Multiset.count_cons_self]
        by_cases hpas : p ∈ (as : Multiset β)
        · rw [if_pos' hpas, hih ((as : Multiset β).erase p), if_pos' (Multiset.cons_erase hpas)]
        · rw [if_neg' hpas, Multiset.count_eq_zero.mpr hpas]
      · have hne : p ::ₘ R ≠ ((p :: as : List β) : Multiset β) := fun h =>
          hRas ((Multiset.cons_inj_right p).mp h)
        have hpair_ne : (p, R) ≠ (p, (as : Multiset β)) := fun h => hRas (Prod.mk.inj h).2
        rw [if_neg' hpair_ne, if_neg' hne, add_zero]
        by_cases hpR : p ∈ R
        · rw [if_pos' hpR, hih (R.erase p)]
          have hne' : p ::ₘ R.erase p ≠ (as : Multiset β) := by
            rw [Multiset.cons_erase hpR]; exact hRas
          rw [if_neg' hne']
        · rw [if_neg' hpR]
    · have hpair_ne : (p, R) ≠ (a, (as : Multiset β)) := fun h => hpa (Prod.mk.inj h).1
      rw [if_neg' hpair_ne, add_zero]
      by_cases haR : a ∈ R
      · rw [if_pos' haR, hih (R.erase a)]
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
        · rw [if_pos' h1, if_pos' (hiff.mp h1)]
          change (as : Multiset β).count p = (a ::ₘ (as : Multiset β)).count p
          rw [Multiset.count_cons_of_ne hpa]
        · rw [if_neg' h1, if_neg' (mt hiff.mpr h1)]
      · rw [if_neg' haR]
        have hne : p ::ₘ R ≠ ((a :: as : List β) : Multiset β) := by
          intro h
          have ha_in : a ∈ p ::ₘ R := h ▸ Multiset.mem_cons_self a (as : Multiset β)
          rcases Multiset.mem_cons.mp ha_in with rfl | hmem
          · exact hpa rfl
          · exact haR hmem
        rw [if_neg' hne]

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
        rw [if_pos' hR, if_pos' ha, hR]
      · have hne : a ≠ (p, q ::ₘ R) := fun he => hR (Prod.mk.inj he).2.symm
        rw [if_neg' hR, if_neg' hne]
    · have hne : a ≠ (p, q ::ₘ R) := fun he => hp (Prod.mk.inj he).1
      rw [if_neg' hne, Multiset.count_eq_zero]
      intro hmem
      rw [Multiset.mem_map] at hmem
      rcases hmem with ⟨r, _, hr⟩
      exact hp (Prod.mk.inj hr).1
  rw [hfn, multiset_sum_ite_eq, multisetSelectOne_count]
  by_cases hM : p ::ₘ q ::ₘ R = M₀
  · rw [if_pos' hM, if_pos' hM]
    congr 1
    have hcnt : (p ::ₘ q ::ₘ R).count q = M₀.count q := congrArg (fun M => M.count q) hM
    by_cases hpq : p = q
    · subst hpq
      rw [if_pos' rfl]
      rw [Multiset.count_cons_self] at hcnt
      omega
    · rw [if_neg' hpq, Nat.sub_zero]
      rw [Multiset.count_cons_of_ne (Ne.symm hpq)] at hcnt
      exact hcnt
  · rw [if_neg' hM, if_neg' hM, zero_mul]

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
      · rw [if_pos' hc, if_pos' hc, Multiset.count_cons]
        by_cases hx : pre i = x
        · simp [hc, hx.symm]
        · simp [hc, hx, Ne.symm hx]
      · simp [hc]
    rw [hrhs, ← ih]
    have h1 : (∑ i : ι, if cond i ∧ x = pre i then 1 else 0) = if P x ∧ g x = M then 1 else 0 := by
      by_cases hpx : P x ∧ g x = M
      · rw [if_pos' hpx]
        rcases (hiff x).mp hpx with ⟨i₀, hi₀, hx₀⟩
        rw [Finset.sum_eq_single i₀]
        · simp [hi₀, hx₀]
        · intro j _ hj
          have hnot : ¬ (cond j ∧ x = pre j) := fun ⟨hcj, hxj⟩ =>
            hj (hinj j i₀ hcj hi₀ (hxj.symm.trans hx₀))
          simp [hnot]
        · intro habs; exact absurd (Finset.mem_univ i₀) habs
      · rw [if_neg' hpx]
        apply Finset.sum_eq_zero
        intro i _
        have hnot : ¬ (cond i ∧ x = pre i) := fun h => hpx ((hiff x).mpr ⟨i, h⟩)
        simp [hnot]
    rw [h1]
    by_cases hP : P x
    · rw [if_pos' hP, Multiset.map_add, Multiset.map_singleton, Multiset.count_add, Multiset.count_singleton]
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
    stepDist (fun a => (false, a)) (fun a => (false, a)) w w d M = if (w, w) ∈ M then d (M.erase (w, w)) else 0 := by
  rw [stepDist_apply]
  have hraw : ∀ M₀ : S3,
      (rawTransitions (fun a => (false, a)) (fun a => (false, a)) w w M₀).count M =
        if (w, w) ∈ M ∧ M.erase (w, w) = M₀ then 1 else 0 := by
    intro M₀
    unfold rawTransitions
    have hrem : (fun p : Fin 3 × Fin 3 => (p.1, p.2)) = id := rfl; simp only [hrem, Multiset.map_id, Multiset.filter_false, Multiset.map_zero,
      Bool.false_eq_true, false_and, add_zero, Multiset.count_singleton]
    by_cases h1 : (w, w) ∈ M ∧ M.erase (w, w) = M₀
    · rw [if_pos' h1]
      have heq : (w, w) ::ₘ M₀ = M := by rw [← h1.2, Multiset.cons_erase h1.1]
      rw [if_pos' heq.symm]
    · rw [if_neg' h1]
      have hne : M ≠ (w, w) ::ₘ M₀ := by
        intro heq
        apply h1
        refine ⟨heq ▸ Multiset.mem_cons_self _ _, ?_⟩
        rw [heq, Multiset.erase_cons_head]
      rw [if_neg' hne]
  rw [Finset.sum_congr rfl (fun M₀ _ => by rw [hraw M₀])]
  by_cases hmem : (w, w) ∈ M
  · simp only [hmem, true_and, ↓reduceIte]
    simpa [one_mul] using finsupp_sum_ite_single d (M.erase (w, w)) 1
  · simp [hmem]

private lemma stepDist_single_adj (t w : Fin 3) (htw : t ≠ w) (d : S3 →₀ ℕ) (M : S3) :
    stepDist (fun a => (a == t, a)) (fun a => (a == t, a)) w w d M = stA t w d M := by
  rw [stepDist_apply]
  have hsplit : ∀ M₀ : S3,
      (rawTransitions (fun a => (a == t, a)) (fun a => (a == t, a)) w w M₀).count M =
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
    have hrem : (fun p : Fin 3 × Fin 3 => (p.1, p.2)) = id := rfl; simp only [hrem, Multiset.map_id]
    rw [Multiset.count_add, Multiset.count_add, Multiset.count_add]
    have h1 : ({(w, w) ::ₘ M₀} : Multiset S3).count M =
        if (w, w) ∈ M ∧ M.erase (w, w) = M₀ then 1 else 0 := by
      rw [Multiset.count_singleton]
      by_cases h : (w, w) ∈ M ∧ M.erase (w, w) = M₀
      · rw [if_pos' h, if_pos' (by rw [← h.2, Multiset.cons_erase h.1])]
      · rw [if_neg' h, if_neg']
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
        · rw [if_pos' haw, multisetSelectOne_count]
          have hcomm : (a, t) ::ₘ M.erase (a, w) = M.erase (a, w) + {(a, t)} := by
            rw [add_comm, Multiset.singleton_add]
          rw [hcomm]
          by_cases heq : M.erase (a, w) + {(a, t)} = M₀
          · rw [if_pos' heq, if_pos' ⟨haw, heq⟩, ← heq]
            have hne : (a, t) ≠ (a, w) := fun h => htw (Prod.mk.inj h).2
            rw [Multiset.count_add, Multiset.count_singleton_self, Multiset.count_erase_of_ne hne]
          · rw [if_neg' heq, if_neg' (fun h => heq h.2)]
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
        · rw [if_pos' hwa, multisetSelectOne_count]
          have hcomm : (t, a) ::ₘ M.erase (w, a) = M.erase (w, a) + {(t, a)} := by
            rw [add_comm, Multiset.singleton_add]
          rw [hcomm]
          by_cases heq : M.erase (w, a) + {(t, a)} = M₀
          · rw [if_pos' heq, if_pos' ⟨hwa, heq⟩, ← heq]
            have hne : (t, a) ≠ (w, a) := fun h => htw (Prod.mk.inj h).1
            rw [Multiset.count_add, Multiset.count_singleton_self, Multiset.count_erase_of_ne hne]
          · rw [if_neg' heq, if_neg' (fun h => heq h.2)]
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
        · rw [if_pos' hab, multisetSelectTwo_count]
          have hcomm : (a, t) ::ₘ (t, b) ::ₘ M.erase (a, b) = M.erase (a, b) + {(a, t)} + {(t, b)} := by
            rw [Multiset.ext]; intro x; simp [Multiset.count_cons, Multiset.count_add, Multiset.count_singleton]; omega
          rw [hcomm]
          by_cases heq : M.erase (a, b) + {(a, t)} + {(t, b)} = M₀
          · have h_lhs : (if M.erase (a, b) + {(a, t)} + {(t, b)} = M₀ then
                M₀.count (a, t) * (M₀.count (t, b) - if (a, t) = (t, b) then 1 else 0) else 0) =
                M₀.count (a, t) * (M₀.count (t, b) - if (a, t) = (t, b) then 1 else 0) := if_pos' heq
            have h_rhs : (if (a, b) ∈ M ∧ M.erase (a, b) + {(a, t)} + {(t, b)} = M₀ then
                (M.erase (a, b) + {(a, t)} + {(t, b)}).count (a, t) *
                  ((M.erase (a, b) + {(a, t)} + {(t, b)}).count (t, b) - if a = t ∧ b = t then 1 else 0) else 0) =
                (M.erase (a, b) + {(a, t)} + {(t, b)}).count (a, t) *
                  ((M.erase (a, b) + {(a, t)} + {(t, b)}).count (t, b) - if a = t ∧ b = t then 1 else 0) :=
              if_pos' ⟨hab, heq⟩
            rw [h_lhs, h_rhs, ← heq]
            have hpq : ((a, t) = (t, b)) ↔ (a = t ∧ b = t) := by
              constructor
              · intro h; rcases Prod.mk.inj h with ⟨h1, h2⟩; exact ⟨h1, h2.symm⟩
              · rintro ⟨rfl, rfl⟩; rfl
            congr 2
            by_cases h : a = t ∧ b = t
            · rw [if_pos' h, if_pos' (hpq.mpr h)]
            · rw [if_neg' h, if_neg' (mt hpq.mp h)]
          · rw [if_neg' heq, if_neg' (fun h => heq h.2)]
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
  unfold stA
  simp only [Finset.sum_add_distrib]
  omega

noncomputable def infoA_U (a : Fin 3) : Bool × Fin 3 := (false, a)
noncomputable def infoA_C (a : Fin 3) : Bool × Fin 3 := (a == 0, a)
noncomputable def infoA_V (a : Fin 3) : Bool × Fin 3 := (a == 2, a)

noncomputable def stepInfoA : ℕ → Fin 3 → Bool × Fin 3
  | 0 | 2 | 5 | 8 | 11 | 14 => infoA_U
  | 1 | 3 | 6 | 9 | 12 | 15 | 17 => infoA_C
  | _ => infoA_V

noncomputable def newSigA : ℕ → Fin 3
  | 0 | 2 | 5 | 8 | 11 | 14 => 0
  | 1 | 3 | 6 | 9 | 12 | 15 | 17 => 2
  | _ => 1

noncomputable def canConsumeA : ℕ → Bool
  | 4 | 7 | 10 | 13 | 16 | 18 => true
  | _ => false

noncomputable def keepA (s : ℕ) (M : Multiset (Fin 3 × Fin 3)) : Bool :=
  if s < 19 then
    decide (countHead (2 : Fin 3) M ≤ 1 + remFlagCount canConsumeA 19 s ∧
      countTail (2 : Fin 3) M ≤ 1 + remFlagCount canConsumeA 19 s)
  else
    decide (countHead (2 : Fin 3) M ≤ 1 ∧ countTail (2 : Fin 3) M ≤ 1 ∧ ((2 : Fin 3), (2 : Fin 3)) ∉ M)

private theorem remFlagCount_canConsumeA (s : ℕ) (hs : s < 19) :
    remFlagCount canConsumeA 19 (s + 1) = [4, 7, 10, 13, 16, 18].countP (Nat.blt s) := by
  have hall : ∀ i : Fin 19,
      remFlagCount canConsumeA 19 (i.val + 1) = [4, 7, 10, 13, 16, 18].countP (Nat.blt i.val) := by
    decide
  exact hall ⟨s, hs⟩

private theorem stepInfoA_eq_U (s : ℕ) (hs : s < 19) (h : s ∈ [0, 2, 5, 8, 11, 14]) :
    stepInfoA s = (fun a => (false, a)) ∧ newSigA s = 0 := by
  have hall : ∀ i : Fin 19, i.val ∈ [0, 2, 5, 8, 11, 14] →
      (∀ a : Fin 3, stepInfoA i.val a = (false, a)) ∧ newSigA i.val = 0 := by decide
  rcases hall ⟨s, hs⟩ h with ⟨h1, h2⟩
  exact ⟨funext h1, h2⟩

private theorem stepInfoA_eq_C (s : ℕ) (hs : s < 19) (h : s ∈ [1, 3, 6, 9, 12, 15, 17]) :
    stepInfoA s = (fun a => (a == 0, a)) ∧ newSigA s = 2 := by
  have hall : ∀ i : Fin 19, i.val ∈ [1, 3, 6, 9, 12, 15, 17] →
      (∀ a : Fin 3, stepInfoA i.val a = (a == 0, a)) ∧ newSigA i.val = 2 := by decide
  rcases hall ⟨s, hs⟩ h with ⟨h1, h2⟩
  exact ⟨funext h1, h2⟩

private theorem stepInfoA_eq_V (s : ℕ) (hs : s < 19)
    (h1 : s ∉ [0, 2, 5, 8, 11, 14]) (h2 : s ∉ [1, 3, 6, 9, 12, 15, 17]) :
    stepInfoA s = (fun a => (a == 2, a)) ∧ newSigA s = 1 := by
  have hall : ∀ i : Fin 19, i.val ∉ [0, 2, 5, 8, 11, 14] → i.val ∉ [1, 3, 6, 9, 12, 15, 17] →
      (∀ a : Fin 3, stepInfoA i.val a = (a == 2, a)) ∧ newSigA i.val = 1 := by decide
  rcases hall ⟨s, hs⟩ h1 h2 with ⟨ha, hb⟩
  exact ⟨funext ha, hb⟩

private theorem keepA_succ_iff (s : ℕ) (hs : s < 19) (M : S3) :
    keepA (s + 1) M = true ↔
      M.countP (·.1 = 2) ≤ 1 + ([4, 7, 10, 13, 16, 18].countP (Nat.blt s)) ∧
      M.countP (·.2 = 2) ≤ 1 + ([4, 7, 10, 13, 16, 18].countP (Nat.blt s)) ∧
      (s = 18 → (2, 2) ∉ M) := by
  unfold keepA
  have hch : countHead (2 : Fin 3) M = M.countP (·.1 = 2) := by
    unfold countHead countPredHead; exact (Multiset.countP_eq_card_filter ..).symm
  have hct : countTail (2 : Fin 3) M = M.countP (·.2 = 2) := by
    unfold countTail countPredTail; exact (Multiset.countP_eq_card_filter ..).symm
  rw [hch, hct]
  by_cases hs18 : s = 18
  · subst hs18
    have hrem : [4, 7, 10, 13, 16, 18].countP (Nat.blt 18) = 0 := by decide
    simp [hrem]
  · have hlt : s + 1 < 19 := by omega
    rw [if_pos' hlt, remFlagCount_canConsumeA s hs]
    simp [hs18]

private theorem countHead_two_eq (M : S3) :
    countHead (2 : Fin 3) M = M.count (2, 0) + M.count (2, 1) + M.count (2, 2) := by
  induction M using Multiset.induction_on with
  | empty => simp [countHead, countPredHead]
  | cons p s ih =>
    rcases p with ⟨a, b⟩
    unfold countHead countPredHead at ih ⊢
    rw [Multiset.filter_cons, Multiset.count_cons, Multiset.count_cons, Multiset.count_cons]
    fin_cases a <;> fin_cases b <;> simp [ih] <;> omega

private theorem countTail_two_eq (M : S3) :
    countTail (2 : Fin 3) M = M.count (0, 2) + M.count (1, 2) + M.count (2, 2) := by
  induction M using Multiset.induction_on with
  | empty => simp [countTail, countPredTail]
  | cons p s ih =>
    rcases p with ⟨a, b⟩
    unfold countTail countPredTail at ih ⊢
    rw [Multiset.filter_cons, Multiset.count_cons, Multiset.count_cons, Multiset.count_cons]
    fin_cases a <;> fin_cases b <;> simp [ih] <;> omega

noncomputable def Edge5 (u v : Fin 19) : Prop := (5 : ℤ) < |(u.val : ℤ) - (v.val : ℤ)|
instance (u v : Fin 19) : Decidable (Edge5 u v) := by unfold Edge5; infer_instance

theorem edge5_iff (u v : Fin 19) : Edge5 u v ↔ u.val + 5 < v.val ∨ v.val + 5 < u.val := by
  unfold Edge5; constructor
  · intro h; rcases le_total (u.val : ℤ) (v.val : ℤ) with huv | hvu
    · left; rw [abs_of_nonpos (sub_nonpos.mpr huv)] at h; omega
    · right; rw [abs_of_nonneg (sub_nonneg.mpr hvu)] at h; omega
  · rintro (h1 | h2)
    · rw [abs_of_nonpos (sub_nonpos.mpr (show (u.val : ℤ) ≤ v.val by omega))]; omega
    · rw [abs_of_nonneg (sub_nonneg.mpr (show (v.val : ℤ) ≤ u.val by omega))]; omega

theorem edge5_symm (u v : Fin 19) : Edge5 u v ↔ Edge5 v u := by unfold Edge5; rw [abs_sub_comm]

noncomputable def EdgeA (u v : Fin 19) : Prop :=
  Edge5 u v ∧ ¬ (u = (6 : Fin 19) ∧ v = (12 : Fin 19)) ∧ ¬ (u = (12 : Fin 19) ∧ v = (6 : Fin 19))
instance (u v : Fin 19) : Decidable (EdgeA u v) := by unfold EdgeA; infer_instance

noncomputable def IsKUV19 (u v : Fin 19) : Prop := (u.val < 6 ∧ 13 ≤ v.val) ∨ (13 ≤ u.val ∧ v.val < 6)
instance (u v : Fin 19) : Decidable (IsKUV19 u v) := by unfold IsKUV19; infer_instance

noncomputable def adjA (u v : Fin 19) : Prop := EdgeA u v ∧ ¬ IsKUV19 u v
instance (u v : Fin 19) : Decidable (adjA u v) := by unfold adjA; infer_instance

noncomputable def sigA (x : Fin 19) : Fin 3 := if x.val < 6 then 0 else if 13 ≤ x.val then 1 else 2
noncomputable def endType19 (x : Fin 19) : EndType := if x.val < 6 then .U else if 13 ≤ x.val then .V else .dead
noncomputable def endTypeOfFin3 : Fin 3 → EndType | ⟨0, _⟩ => .U | ⟨1, _⟩ => .V | ⟨2, _⟩ => .dead
noncomputable def fin3OfEndType : EndType → Fin 3 | .U => 0 | .V => 1 | .dead => 2

theorem endType19_eq (x : Fin 19) : endType19 x = endTypeOfFin3 (sigA x) := by
  unfold endType19 sigA; split_ifs <;> rfl

theorem endTypeOfFin3_eq_iff (a : Fin 3) (e : EndType) : endTypeOfFin3 a = e ↔ fin3OfEndType e = a := by
  fin_cases a <;> cases e <;> decide

noncomputable def orderAFn : Fin 19 → Fin 19
  | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 6
  | ⟨2, _⟩ => 1 | ⟨3, _⟩ => 7 | ⟨4, _⟩ => 13
  | ⟨5, _⟩ => 2 | ⟨6, _⟩ => 8 | ⟨7, _⟩ => 14
  | ⟨8, _⟩ => 3 | ⟨9, _⟩ => 9 | ⟨10, _⟩ => 15
  | ⟨11, _⟩ => 4 | ⟨12, _⟩ => 10 | ⟨13, _⟩ => 16
  | ⟨14, _⟩ => 5 | ⟨15, _⟩ => 11 | ⟨16, _⟩ => 17
  | ⟨17, _⟩ => 12 | _ => 18

noncomputable def orderAInv : Fin 19 → Fin 19
  | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 5 | ⟨3, _⟩ => 8 | ⟨4, _⟩ => 11 | ⟨5, _⟩ => 14
  | ⟨6, _⟩ => 1 | ⟨7, _⟩ => 3 | ⟨8, _⟩ => 6 | ⟨9, _⟩ => 9 | ⟨10, _⟩ => 12 | ⟨11, _⟩ => 15
  | ⟨12, _⟩ => 17
  | ⟨13, _⟩ => 4 | ⟨14, _⟩ => 7 | ⟨15, _⟩ => 10 | ⟨16, _⟩ => 13 | ⟨17, _⟩ => 16 | _ => 18

noncomputable def orderA : Equiv.Perm (Fin 19) := ⟨orderAFn, orderAInv, by decide, by decide⟩

noncomputable def schedA : DirSigSchedule adjA orderA (Fin 3) where
  headSig _ := sigA; tailSig _ := sigA
  stepHead := stepInfoA; stepTail := stepInfoA
  newHead := newSigA; newTail := newSigA
  adjHead_spec s hs u hu := by
    rw [mem_prefixSet] at hu
    exact (show ∀ (s u : Fin 19), (orderA.symm u).val < s.val →
      ((stepInfoA s.val (sigA u)).1 = true ↔ adjA (orderA s) u) by decide) ⟨s, hs⟩ u hu
  adjTail_spec s hs u hu := by
    rw [mem_prefixSet] at hu
    exact (show ∀ (s u : Fin 19), (orderA.symm u).val < s.val →
      ((stepInfoA s.val (sigA u)).1 = true ↔ adjA u (orderA s)) by decide) ⟨s, hs⟩ u hu
  nextHead_spec s hs u _ := (show ∀ (s : Fin 19) (a : Fin 3), (stepInfoA s.val a).2 = a by decide) ⟨s, hs⟩ (sigA u)
  nextTail_spec s hs u _ := (show ∀ (s : Fin 19) (a : Fin 3), (stepInfoA s.val a).2 = a by decide) ⟨s, hs⟩ (sigA u)
  newHead_spec s hs := (show ∀ (s : Fin 19), sigA (orderA s) = newSigA s.val by decide) ⟨s, hs⟩
  newTail_spec s hs := (show ∀ (s : Fin 19), sigA (orderA s) = newSigA s.val by decide) ⟨s, hs⟩

noncomputable def termValidA (M : Multiset (Fin 3 × Fin 3)) : Prop :=
  countHead (2 : Fin 3) M ≤ 1 ∧ countTail (2 : Fin 3) M ≤ 1 ∧ ((2 : Fin 3), (2 : Fin 3)) ∉ M

theorem keepA_of_canReach :
    ∀ s ≤ 19, ∀ M, AllSigsInImage schedA s M → CanReach schedA termValidA s M → keepA s M = true := by
  intro s hs M himg hreach; unfold keepA
  split_ifs with hlt
  · have hdl := canReach_deadline_bound schedA termValidA (fun _ a => a = 2) canConsumeA 1
      (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
      (fun k hk u hu hP hadj => by
        rw [mem_prefixSet] at hu
        exact (show ∀ (k u : Fin 19), (orderA.symm u).val < k.val → sigA u = 2 →
          adjA (orderA k) u → canConsumeA k.val = true by decide) ⟨k, hk⟩ u hu hP hadj)
      (fun k hk u hu hP hadj => by
        rw [mem_prefixSet] at hu
        exact (show ∀ (k u : Fin 19), (orderA.symm u).val < k.val → sigA u = 2 →
          adjA u (orderA k) → canConsumeA k.val = true by decide) ⟨k, hk⟩ u hu hP hadj)
      (fun _ _ hv => ⟨hv.1, hv.2.1⟩) himg hreach
    rw [decide_eq_true_eq]; exact hdl
  · have hseq : s = 19 := by omega
    subst hseq; rw [decide_eq_true_eq]; exact canReach_final_termValid schedA termValidA hreach

private theorem okA_eq_prunedDP (f : ℕ → S3 → ℕ) (hf : okA f) :
    ∀ s ≤ 19, ∀ M : S3, f s M = prunedDP schedA keepA s M := by
  intro s hs
  induction s with
  | zero =>
    intro M; rw [hf.1 M]; unfold prunedDP; rw [filterDist_apply]
    by_cases hM : M = 0
    · subst hM; have hk : keepA 0 0 = true := by decide
      simp only [↓reduceIte, hk, Finsupp.single_eq_same]
    · simp only [hM, ↓reduceIte, Finsupp.single_apply, Ne.symm hM, ite_self]
  | succ s ih =>
    intro M
    have hs_lt : s < 19 := Nat.lt_of_succ_le hs
    have ih' := ih (Nat.le_of_lt hs_lt)
    rw [hf.2 s hs_lt M]; unfold prunedDP; rw [filterDist_apply]
    have hki := keepA_succ_iff s hs_lt M
    by_cases hcond : M.countP (·.1 = 2) ≤ 1 + ([4, 7, 10, 13, 16, 18].countP (Nat.blt s)) ∧
        M.countP (·.2 = 2) ≤ 1 + ([4, 7, 10, 13, 16, 18].countP (Nat.blt s)) ∧
        (s = 18 → (2, 2) ∉ M)
    · rw [if_pos' hcond, if_pos' (hki.mpr hcond)]
      have hfun : f s = ⇑(prunedDP schedA keepA s) := funext ih'
      rw [hfun]
      change (if s ∈ [0, 2, 5, 8, 11, 14] then _ else _) =
        stepDist (stepInfoA s) (stepInfoA s) (newSigA s) (newSigA s) (prunedDP schedA keepA s) M
      generalize prunedDP schedA keepA s = d
      by_cases hU : s ∈ [0, 2, 5, 8, 11, 14]
      · rcases stepInfoA_eq_U s hs_lt hU with ⟨hi, hn⟩
        rw [if_pos' hU, hi, hn]; exact (stepDist_no_adj 0 d M).symm
      · by_cases hC : s ∈ [1, 3, 6, 9, 12, 15, 17]
        · rcases stepInfoA_eq_C s hs_lt hC with ⟨hi, hn⟩
          rw [if_neg' hU, if_pos' hC, hi, hn]; exact (stepDist_single_adj 0 2 (by decide) d M).symm
        · rcases stepInfoA_eq_V s hs_lt hU hC with ⟨hi, hn⟩
          rw [if_neg' hU, if_neg' hC, hi, hn]; exact (stepDist_single_adj 2 1 (by decide) d M).symm
    · rw [if_neg' hcond, if_neg' (mt hki.mp hcond)]

noncomputable def H1Perm :=
  { p : Equiv.Perm (Fin 19) //
    (∀ i j : Fin 19, j.val + 1 = i.val → (5 : ℤ) < |((p i).val : ℤ) - ((p j).val : ℤ)|) ∧
    ¬ (∃ j : Fin 18, p j.castSucc = (6 : Fin 19) ∧ p j.succ = (12 : Fin 19)) ∧
    ¬ (∃ j : Fin 18, p j.castSucc = (12 : Fin 19) ∧ p j.succ = (6 : Fin 19)) }

noncomputable instance : Fintype H1Perm := by classical unfold H1Perm; infer_instance

noncomputable def H1List :=
  { L : List (Fin 19) // L.Nodup ∧ (∀ v : Fin 19, v ∈ L) ∧ L.IsChain EdgeA }

private theorem h1List_length (L : H1List) : L.val.length = 19 := by
  have hfin : L.val.toFinset = Finset.univ := by ext v; simp [L.property.2.1 v]
  have hc := List.toFinset_card_of_nodup L.property.1
  rw [hfin, Finset.card_univ, Fintype.card_fin] at hc; exact hc.symm

noncomputable def h1PermEquivList : H1Perm ≃ H1List where
  toFun p :=
    let L := List.ofFn p.val
    ⟨L, List.nodup_ofFn.mpr p.val.injective, fun v => List.mem_ofFn.mpr (p.val.surjective v),
      by
        rw [List.isChain_ofFn]; intro i hi
        refine ⟨(edge5_symm _ _).mpr (p.property.1 ⟨i + 1, by omega⟩ ⟨i, by omega⟩ rfl),
          fun ⟨h1, h2⟩ => p.property.2.1 ⟨⟨i, by omega⟩, h1, h2⟩,
          fun ⟨h1, h2⟩ => p.property.2.2 ⟨⟨i, by omega⟩, h1, h2⟩⟩⟩
  invFun L :=
    let hlen := h1List_length L
    let f : Fin 19 → Fin 19 := fun i => L.val[i.val]'(by omega)
    let p : Equiv.Perm (Fin 19) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp fun i j hij =>
      Fin.ext ((List.Nodup.getElem_inj_iff L.property.1).mp hij))
    ⟨p, fun i j hij => by
        have hch := (List.isChain_iff_getElem.mp L.property.2.2 j.val (by omega)).1
        have hi : i.val = j.val + 1 := hij.symm
        have h5 : Edge5 (p i) (p j) := by
          change Edge5 (L.val[i.val]'(by omega)) (L.val[j.val]'(by omega))
          rw [edge5_symm]; simpa [hi] using hch
        exact h5,
      fun ⟨j, h1, h2⟩ => (List.isChain_iff_getElem.mp L.property.2.2 j.val (by omega)).2.1 ⟨h1, h2⟩,
      fun ⟨j, h1, h2⟩ => (List.isChain_iff_getElem.mp L.property.2.2 j.val (by omega)).2.2 ⟨h1, h2⟩⟩
  left_inv p := by
    apply Subtype.ext; apply Equiv.ext; intro i; dsimp only
    exact List.getElem_ofFn (f := p.val) (h := by simp)
  right_inv L := by
    apply Subtype.ext; apply List.ext_getElem
    · simp [h1List_length L]
    · intro i h1 h2; dsimp only
      exact List.getElem_ofFn (f := fun j : Fin 19 => L.val[j.val]'(by have := h1List_length L; omega)) (h := h1)

noncomputable instance : Fintype H1List := Fintype.ofEquiv H1Perm h1PermEquivList

noncomputable def cutA (u v : Fin 19) : Bool := decide (IsKUV19 u v)

noncomputable def ValidAForest :=
  { F : LinearForest adjA Finset.univ //
    termValidA (F.paths.val.map (fun p => (sigA p.head, sigA p.tail))) }

noncomputable instance : Fintype ValidAForest := by classical unfold ValidAForest; infer_instance

noncomputable def headA (F : ValidAForest) (p : F.val.paths) : EndType := endType19 p.val.head
noncomputable def tailA (F : ValidAForest) (p : F.val.paths) : EndType := endType19 p.val.tail

private theorem isKUV19_implies_edgeA {u v : Fin 19} (h : IsKUV19 u v) : EdgeA u v := by
  unfold IsKUV19 at h; unfold EdgeA; rw [edge5_iff]
  refine ⟨by omega, fun ⟨h1, _⟩ => by have := congrArg Fin.val h1; simp at this; omega,
    fun ⟨h1, _⟩ => by have := congrArg Fin.val h1; simp at this; omega⟩

private theorem no_single_chain_adjA (L : List (Fin 19)) (hnd : L.Nodup)
    (hcov : ∀ v : Fin 19, v ∈ L) (hch : L.IsChain adjA) : False := by
  have hbip : ∀ a b : Fin 19, adjA a b → decide (sigA a = 2) = false → decide (sigA b = 2) = true := by
    decide
  have hle := chain_bipartite_filter_le (fun x : Fin 19 => decide (sigA x = 2)) hbip L hch
  have h1 : (L.filter (fun x : Fin 19 => !decide (sigA x = 2))).length =
      (Finset.univ.filter (fun x : Fin 19 => !decide (sigA x = 2) = true)).card := by
    rw [← List.toFinset_card_of_nodup (hnd.filter _)]
    congr 1; ext v; simp [hcov v]
  have h2 : (L.filter (fun x : Fin 19 => decide (sigA x = 2))).length =
      (Finset.univ.filter (fun x : Fin 19 => decide (sigA x = 2) = true)).card := by
    rw [← List.toFinset_card_of_nodup (hnd.filter _)]
    congr 1; ext v; simp [hcov v]
  have hc1 : (Finset.univ.filter (fun x : Fin 19 => !decide (sigA x = 2) = true)).card = 12 := by decide
  have hc2 : (Finset.univ.filter (fun x : Fin 19 => decide (sigA x = 2) = true)).card = 7 := by decide
  omega

private noncomputable def h1ToSigma (L : H1List) : Σ F : ValidAForest, GluingList (headA F) (tailA F) := by
  classical
  let parts := cutList cutA L.val
  have hflat := cutList_flatten cutA L.val
  have hne := cutList_mem_ne_nil cutA L.val
  have hnd_all := List.nodup_flatten.mp (hflat ▸ L.property.1)
  have hparts_nd : parts.Nodup := List.Pairwise.imp_of_mem (fun {p q} hp _ hd heq => by
    subst heq; rcases List.exists_mem_of_ne_nil p (hne p hp) with ⟨x, hx⟩; exact hd hx hx) hnd_all.2
  have hint := cutList_isChain_internal cutA L.property.2.2
  have hbnd := cutList_isChain_boundary cutA L.val
  have hdisj : ∀ p ∈ parts, ∀ q ∈ parts, p ≠ q → List.Disjoint p q := fun p hp q hq hne_pq => by
    rcases List.getElem_of_mem hp with ⟨i, hi, rfl⟩; rcases List.getElem_of_mem hq with ⟨j, hj, rfl⟩
    rcases lt_trichotomy i j with hlt | heq | hgt
    · exact List.pairwise_iff_getElem.mp hnd_all.2 i j hi hj hlt
    · subst heq; exact absurd rfl hne_pq
    · exact (List.pairwise_iff_getElem.mp hnd_all.2 j i hj hi hgt).symm
  let liftPath : (p : List (Fin 19)) → p ∈ parts → DirPath adjA := fun p hp =>
    { verts := p
      ne_nil := hne p hp
      nodup := hnd_all.1 p hp
      chain := List.isChain_iff_getElem.mpr fun i hi => by
        have hch := List.isChain_iff_getElem.mp (hint p hp) i hi
        exact ⟨hch.1, fun hk => by simp [cutA, hk] at hch⟩ }
  let Fraw : LinearForest adjA Finset.univ :=
    { paths := (parts.attach.map fun x => liftPath x.val x.property).toFinset
      pairwise_disjoint := fun p1 hp1 p2 hp2 hne12 x hx1 hx2 => by
        simp only [List.mem_toFinset, List.mem_map, List.mem_attach, true_and] at hp1 hp2
        rcases hp1 with ⟨⟨q1, hq1⟩, rfl⟩; rcases hp2 with ⟨⟨q2, hq2⟩, rfl⟩
        have hqn : q1 ≠ q2 := fun heq => hne12 (DirPath.ext heq)
        exact hdisj q1 hq1 q2 hq2 hqn hx1 hx2
      subset_verts := fun _ _ _ _ => Finset.mem_univ _
      cover := fun v _ => by
        rcases List.mem_flatten.mp (hflat ▸ L.property.2.1 v) with ⟨q, hq, hvq⟩
        exact ⟨liftPath q hq, by simp only [List.mem_toFinset, List.mem_map, List.mem_attach, true_and]; exact ⟨⟨q, hq⟩, rfl⟩, hvq⟩ }
  have hFraw_iff : ∀ p : DirPath adjA, p ∈ Fraw.paths ↔ p.verts ∈ parts := fun p => by
    simp only [Fraw, List.mem_toFinset, List.mem_map, List.mem_attach, true_and]
    exact ⟨fun ⟨⟨q, hq⟩, hpeq⟩ => by subst hpeq; exact hq,
      fun hm => ⟨⟨p.verts, hm⟩, DirPath.ext rfl⟩⟩
  have hlen2 : 2 ≤ parts.length := by
    have hpos : 0 < parts.length := by
      rcases List.mem_flatten.mp (hflat ▸ L.property.2.1 0) with ⟨q, hq, _⟩
      exact List.length_pos_of_mem hq
    by_contra hlt
    have hlen1 : parts.length = 1 := by omega
    rcases List.length_eq_one_iff.mp hlen1 with ⟨q, hq⟩
    have hqL : q = L.val := by rw [← hflat]; dsimp only [parts] at hq; rw [hq]; simp
    have hq_mem : q ∈ parts := by simp [hq]
    have hchA : L.val.IsChain adjA := hqL ▸ (liftPath q hq_mem).chain
    exact no_single_chain_adjA L.val L.property.1 L.property.2.1 hchA
  have hhd_nd : ∀ i (hi : i < parts.length), 0 < i → ∀ p : DirPath adjA, p.verts = parts[i] → sigA p.head ≠ 2 := by
    intro i hi hpos p hp_eq
    rcases List.isChain_iff_getElem.mp hbnd (i - 1) (by dsimp only [parts] at hi; omega) with ⟨_, h2, hcut⟩
    simp only [cutA, decide_eq_true_eq] at hcut
    have hidx : i - 1 + 1 = i := by omega
    have hhd_eq : ((cutList cutA L.val)[i - 1 + 1]'(by dsimp only [parts] at hi; omega)).head h2 = p.head := by
      have hpe : (cutList cutA L.val)[i - 1 + 1]'(by dsimp only [parts] at hi; omega) = p.verts := by
        simpa [parts, hidx] using hp_eq.symm
      have h := congrArg List.head? hpe
      rw [List.head?_eq_some_head h2, List.head?_eq_some_head p.ne_nil] at h
      exact Option.some.inj h
    rw [hhd_eq] at hcut; unfold IsKUV19 at hcut; unfold sigA
    rcases hcut with ⟨_, hR⟩ | ⟨_, hR⟩ <;> (split_ifs <;> omega)
  have htl_nd : ∀ i (hi : i + 1 < parts.length), ∀ p : DirPath adjA, p.verts = parts[i]'(by omega) → sigA p.tail ≠ 2 := by
    intro i hi p hp_eq
    rcases List.isChain_iff_getElem.mp hbnd i (by dsimp only [parts] at hi; omega) with ⟨h1, _, hcut⟩
    simp only [cutA, decide_eq_true_eq] at hcut
    have htl_eq : ((cutList cutA L.val)[i]'(by dsimp only [parts] at hi; omega)).getLast h1 = p.tail := by
      have h := congrArg List.getLast? hp_eq.symm
      rw [List.getLast?_eq_some_getLast h1, List.getLast?_eq_some_getLast p.ne_nil] at h
      exact Option.some.inj h
    rw [htl_eq] at hcut; unfold IsKUV19 at hcut; unfold sigA
    rcases hcut with ⟨hL, _⟩ | ⟨hL, _⟩ <;> (split_ifs <;> omega)
  have hF_tv : termValidA (Fraw.paths.val.map (fun p => (sigA p.head, sigA p.tail))) := by
    refine ⟨?_, ?_, ?_⟩
    · unfold countHead countPredHead; rw [Multiset.filter_map, Multiset.card_map]
      change (Fraw.paths.filter (fun p => sigA p.head = 2)).card ≤ 1; rw [Finset.card_le_one]
      intro p1 hp1 p2 hp2; simp only [Finset.mem_filter] at hp1 hp2
      rcases List.getElem_of_mem ((hFraw_iff p1).mp hp1.1) with ⟨i1, hi1, he1⟩
      rcases List.getElem_of_mem ((hFraw_iff p2).mp hp2.1) with ⟨i2, hi2, he2⟩
      have hi10 : i1 = 0 := by by_contra h; exact hhd_nd i1 hi1 (Nat.pos_of_ne_zero h) p1 he1.symm hp1.2
      have hi20 : i2 = 0 := by by_contra h; exact hhd_nd i2 hi2 (Nat.pos_of_ne_zero h) p2 he2.symm hp2.2
      subst hi10; subst hi20; exact DirPath.ext (he1.symm.trans he2)
    · unfold countTail countPredTail; rw [Multiset.filter_map, Multiset.card_map]
      change (Fraw.paths.filter (fun p => sigA p.tail = 2)).card ≤ 1; rw [Finset.card_le_one]
      intro p1 hp1 p2 hp2; simp only [Finset.mem_filter] at hp1 hp2
      rcases List.getElem_of_mem ((hFraw_iff p1).mp hp1.1) with ⟨i1, hi1, he1⟩
      rcases List.getElem_of_mem ((hFraw_iff p2).mp hp2.1) with ⟨i2, hi2, he2⟩
      have hi1l : i1 + 1 = parts.length := by by_contra h; exact htl_nd i1 (by omega) p1 he1.symm hp1.2
      have hi2l : i2 + 1 = parts.length := by by_contra h; exact htl_nd i2 (by omega) p2 he2.symm hp2.2
      have h12 : i1 = i2 := by omega
      subst h12; exact DirPath.ext (he1.symm.trans he2)
    · intro hmem; rw [Multiset.mem_map] at hmem; rcases hmem with ⟨p, hp, hpeq⟩
      rcases Prod.mk.inj hpeq with ⟨hph, hpt⟩
      rcases List.getElem_of_mem ((hFraw_iff p).mp hp) with ⟨i, hi, hei⟩
      by_cases hi0 : 0 < i
      · exact hhd_nd i hi hi0 p hei.symm hph
      · exact htl_nd i (by omega) p hei.symm hpt
  let F : ValidAForest := ⟨Fraw, hF_tv⟩
  let glList : List F.val.paths := parts.attach.map fun x =>
    ⟨liftPath x.val x.property, by rw [hFraw_iff]; exact x.property⟩
  have hgl_map : glList.map (fun p => p.val.verts) = parts := by
    simp only [glList, List.map_map]; dsimp only [Function.comp_def, liftPath]
    exact (List.attach_map_val (f := id) (l := parts)).trans (List.map_id parts)
  have hgl_nd : glList.Nodup := List.Nodup.of_map (fun p => p.val.verts) (hgl_map ▸ hparts_nd)
  have hgl_cov : ∀ p : F.val.paths, p ∈ glList := fun p => by
    have hm : p.val.verts ∈ parts := (hFraw_iff p.val).mp p.property
    rw [← hgl_map, List.mem_map] at hm; rcases hm with ⟨p', hp', heq⟩
    exact (Subtype.ext (DirPath.ext heq)) ▸ hp'
  have hgl_ch : glList.IsChain (fun a b => BipartiteStep (tailA F a) (headA F b)) :=
    List.isChain_iff_getElem.mpr fun i hi => by
      have hlen : glList.length = (cutList cutA L.val).length := by simpa [parts] using congrArg List.length hgl_map
      rcases List.isChain_iff_getElem.mp hbnd i (by omega) with ⟨h1, h2, hcut⟩
      simp only [cutA, decide_eq_true_eq] at hcut
      have hgi : (glList[i]'(by omega)).val.verts = (cutList cutA L.val)[i]'(by omega) := by
        have h := congrArg (fun l => l[i]?) hgl_map
        dsimp only [parts] at h
        rw [List.getElem?_map, List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at h
        exact Option.some.inj h
      have hgi1 : (glList[i + 1]'hi).val.verts = (cutList cutA L.val)[i + 1]'(by omega) := by
        have h := congrArg (fun l => l[i + 1]?) hgl_map
        dsimp only [parts] at h
        rw [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (by omega)] at h
        exact Option.some.inj h
      have htl : ((cutList cutA L.val)[i]'(by omega)).getLast h1 = (glList[i]'(by omega)).val.tail := by
        have h := congrArg List.getLast? hgi.symm
        rw [List.getLast?_eq_some_getLast h1, List.getLast?_eq_some_getLast (glList[i]'(by omega)).val.ne_nil] at h
        exact Option.some.inj h
      have hhd : ((cutList cutA L.val)[i + 1]'(by omega)).head h2 = (glList[i + 1]'hi).val.head := by
        have h := congrArg List.head? hgi1.symm
        rw [List.head?_eq_some_head h2, List.head?_eq_some_head (glList[i + 1]'hi).val.ne_nil] at h
        exact Option.some.inj h
      rw [htl, hhd] at hcut; unfold BipartiteStep tailA headA endType19; unfold IsKUV19 at hcut
      rcases hcut with ⟨hL, hR⟩ | ⟨hL, hR⟩
      · left; split_ifs <;> first | exact ⟨rfl, rfl⟩ | omega
      · right; split_ifs <;> first | exact ⟨rfl, rfl⟩ | omega
  exact ⟨F, ⟨glList, hgl_nd, hgl_cov, hgl_ch⟩⟩

private theorem h1ToSigma_map_verts (L : H1List) :
    (h1ToSigma L).2.val.map (fun p => p.val.verts) = cutList cutA L.val := by
  unfold h1ToSigma; dsimp only
  rw [List.map_map]; dsimp only [Function.comp_def]
  exact (List.attach_map_val (f := id) (l := cutList cutA L.val)).trans (List.map_id _)

private theorem h1ToSigma_mem_paths (L : H1List) (p : DirPath adjA) :
    p ∈ (h1ToSigma L).1.val.paths ↔ p.verts ∈ cutList cutA L.val := by
  unfold h1ToSigma; dsimp only
  simp only [List.mem_toFinset, List.mem_map, List.mem_attach, true_and]
  exact ⟨fun ⟨⟨q, hq⟩, hpeq⟩ => by subst hpeq; exact hq,
    fun hm => ⟨⟨p.verts, hm⟩, DirPath.ext rfl⟩⟩

private noncomputable def h1OfSigma (x : Σ F : ValidAForest, GluingList (headA F) (tailA F)) : H1List :=
  let F := x.1; let g := x.2
  let parts := g.val.map (fun p => p.val.verts)
  have hflat_nd : parts.flatten.Nodup := List.nodup_flatten.mpr
    ⟨fun q hq => by rcases List.mem_map.mp hq with ⟨p, _, rfl⟩; exact p.val.nodup,
     List.pairwise_iff_getElem.mpr fun i j hi hj hlt => by
       have hnep : (g.val[i]'(by simpa [parts] using hi)).val ≠ (g.val[j]'(by simpa [parts] using hj)).val := fun h => by
         have := (List.Nodup.getElem_inj_iff g.property.1).mp (Subtype.ext h); omega
       simp only [parts, List.getElem_map]
       exact F.val.pairwise_disjoint _ (g.val[i]'(by simpa [parts] using hi)).property _
         (g.val[j]'(by simpa [parts] using hj)).property hnep⟩
  have hflat_cov : ∀ v : Fin 19, v ∈ parts.flatten := fun v => by
    rcases F.val.cover v (Finset.mem_univ _) with ⟨p, hp, hvp⟩
    exact List.mem_flatten.mpr ⟨p.verts, List.mem_map.mpr ⟨⟨p, hp⟩, g.property.2.1 _, rfl⟩, hvp⟩
  have hsp : ∀ a b : F.val.paths, BipartiteStep (tailA F a) (headA F b) →
      IsKUV19 a.val.tail b.val.head := fun a b hbip => by
    unfold BipartiteStep tailA headA endType19 at hbip; unfold IsKUV19
    rcases hbip with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; split_ifs at h1 h2; omega
    · right; split_ifs at h1 h2; omega
  have hflat_ch : parts.flatten.IsChain EdgeA := flatten_isChain parts
    (fun q hq => by rcases List.mem_map.mp hq with ⟨p, _, rfl⟩; exact p.val.ne_nil)
    (fun q hq => by
      rcases List.mem_map.mp hq with ⟨p, _, rfl⟩
      exact List.isChain_iff_getElem.mpr fun i hi => (List.isChain_iff_getElem.mp p.val.chain i hi).1)
    (List.isChain_iff_getElem.mpr fun i hi => by
      simp only [parts, List.length_map] at hi; simp only [parts, List.getElem_map]
      exact ⟨(g.val[i]'(by omega)).val.ne_nil, (g.val[i + 1]'hi).val.ne_nil,
        isKUV19_implies_edgeA (hsp _ _ (List.isChain_iff_getElem.mp g.property.2.2 i hi))⟩)
  ⟨parts.flatten, hflat_nd, hflat_cov, hflat_ch⟩

noncomputable def h1ListEquivSigma : H1List ≃ Σ F : ValidAForest, GluingList (headA F) (tailA F) where
  toFun := h1ToSigma
  invFun := h1OfSigma
  left_inv L := by
    apply Subtype.ext
    change ((h1ToSigma L).2.val.map (fun p => p.val.verts)).flatten = L.val
    rw [h1ToSigma_map_verts L, cutList_flatten]
  right_inv := fun ⟨F, g⟩ => by
    let parts := g.val.map (fun p => p.val.verts)
    have hcut : cutList cutA (h1OfSigma ⟨F, g⟩).val = parts := cutList_flatten_eq cutA parts
      (fun q hq => by rcases List.mem_map.mp hq with ⟨p, _, rfl⟩; exact p.val.ne_nil)
      (fun q hq => by
        rcases List.mem_map.mp hq with ⟨p, _, rfl⟩
        exact List.isChain_iff_getElem.mpr fun i hi => by
          simp [cutA, (List.isChain_iff_getElem.mp p.val.chain i hi).2])
      (List.isChain_iff_getElem.mpr fun i hi => by
        simp only [parts, List.length_map] at hi; simp only [parts, List.getElem_map]
        have hb := List.isChain_iff_getElem.mp g.property.2.2 i hi
        refine ⟨(g.val[i]'(by omega)).val.ne_nil, (g.val[i + 1]'hi).val.ne_nil, ?_⟩
        unfold BipartiteStep tailA headA endType19 at hb
        have hk : IsKUV19 (g.val[i]'(by omega)).val.tail (g.val[i + 1]'hi).val.head := by
          unfold IsKUV19; rcases hb with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · left; split_ifs at h1 h2; omega
          · right; split_ifs at h1 h2; omega
        simp only [cutA, decide_eq_true_eq]; exact hk)
    have hcast : ∀ (F1 F2 : ValidAForest) (g1 : GluingList (headA F1) (tailA F1))
        (g2 : GluingList (headA F2) (tailA F2)),
        F1 = F2 → g1.val.map (fun p => p.val.verts) = g2.val.map (fun p => p.val.verts) →
        (⟨F1, g1⟩ : Σ F : ValidAForest, GluingList (headA F) (tailA F)) = ⟨F2, g2⟩ := by
      rintro F1 _ g1 g2 rfl hm
      congr 1; exact Subtype.ext (List.map_injective_iff.mpr (fun _ _ h => Subtype.ext (DirPath.ext h)) hm)
    apply hcast (h1ToSigma (h1OfSigma ⟨F, g⟩)).1 F (h1ToSigma (h1OfSigma ⟨F, g⟩)).2 g
    · apply Subtype.ext; apply LinearForest.ext; ext p
      rw [h1ToSigma_mem_paths, hcut]
      simp only [parts, List.mem_map]
      exact ⟨fun ⟨pb, _, heq⟩ => (DirPath.ext heq) ▸ pb.property,
        fun hp => ⟨⟨p, hp⟩, g.property.2.1 _, rfl⟩⟩
    · exact (h1ToSigma_map_verts (h1OfSigma ⟨F, g⟩)).trans hcut

noncomputable def mToState8 (M : S3) : State8 where
  uu := M.count (0, 0); uv := M.count (0, 1); vu := M.count (1, 0); vv := M.count (1, 1)
  su := M.count (2, 0); ut := M.count (0, 2); sv := M.count (2, 1); vt := M.count (1, 2)

theorem sigOf_headA_tailA (F : ValidAForest) :
    sigOf (headA F) (tailA F) = mToState8 (F.val.paths.val.map (fun p => (sigA p.head, sigA p.tail))) := by
  have hcp : ∀ h t : EndType,
      countPair (headA F) (tailA F) h t =
        (F.val.paths.val.map (fun p => (sigA p.head, sigA p.tail))).count (fin3OfEndType h, fin3OfEndType t) := by
    intro h t; unfold countPair
    rw [Multiset.count_eq_card_filter_eq, Multiset.filter_map, Multiset.card_map]
    change (Finset.univ.filter (fun p : F.val.paths => endType19 p.val.head = h ∧ endType19 p.val.tail = t)).card =
      (F.val.paths.filter (fun p => (fin3OfEndType h, fin3OfEndType t) = (sigA p.head, sigA p.tail))).card
    refine Finset.card_bij (fun p _ => p.val) ?_ (fun _ _ _ _ heq => Subtype.ext heq) ?_
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and, endType19_eq] at hp ⊢
      exact ⟨p.property, Prod.ext ((endTypeOfFin3_eq_iff _ _).mp hp.1) ((endTypeOfFin3_eq_iff _ _).mp hp.2)⟩
    · intro p hp; simp only [Finset.mem_filter] at hp
      refine ⟨⟨p, hp.1⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, endType19_eq]
      rcases Prod.mk.inj hp.2 with ⟨hh, ht⟩
      exact ⟨(endTypeOfFin3_eq_iff _ _).mpr hh, (endTypeOfFin3_eq_iff _ _).mpr ht⟩
  apply State8.ext <;> simp only [sigOf, mToState8, hcp, fin3OfEndType]

noncomputable def pack9A (M : S3) : ℕ :=
  M.count (0, 0) + 8 * M.count (0, 1) + 64 * M.count (0, 2) +
  512 * M.count (1, 0) + 4096 * M.count (1, 1) + 32768 * M.count (1, 2) +
  262144 * M.count (2, 0) + 2097152 * M.count (2, 1) + 16777216 * M.count (2, 2)

private theorem pack9A_lt {M : S3} (h : ∀ p, M.count p < 8) : pack9A M < 134217728 := by
  have := h (0, 0); have := h (0, 1); have := h (0, 2); have := h (1, 0); have := h (1, 1)
  have := h (1, 2); have := h (2, 0); have := h (2, 1); have := h (2, 2); unfold pack9A; omega

private theorem KA_pack9A {M : S3} (h : ∀ p, M.count p < 8) : KA (pack9A M) = M := by
  have h00 := h (0, 0); have h01 := h (0, 1); have h02 := h (0, 2)
  have h10 := h (1, 0); have h11 := h (1, 1); have h12 := h (1, 2)
  have h20 := h (2, 0); have h21 := h (2, 1); have h22 := h (2, 2)
  rw [Multiset.ext]; rintro ⟨a, b⟩
  rw [KA_count]; unfold pack9A
  fin_cases a <;> fin_cases b <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega

private theorem pack9A_KA {k : ℕ} (hk : k < 134217728) : pack9A (KA k) = k := by
  unfold pack9A; simp only [KA_count, Fin.val_zero, Fin.val_one, Fin.val_two]; omega

private theorem KA_inj {k₁ k₂ : ℕ} (h1 : k₁ < 134217728) (h2 : k₂ < 134217728) (heq : KA k₁ = KA k₂) : k₁ = k₂ := by
  have := congrArg pack9A heq; rwa [pack9A_KA h1, pack9A_KA h2] at this

private theorem prunedDP19_count_lt8 {M : S3} (hM : M ∈ (prunedDP schedA keepA 19).support) (p : Fin 3 × Fin 3) :
    M.count p < 8 := by
  have hne : prunedDP schedA keepA 19 M ≠ 0 := Finsupp.mem_support_iff.mp hM
  have hle := prunedDP_le_unprunedDP schedA keepA 19 M
  have hun : unprunedDP schedA 19 M ≠ 0 := by omega
  rw [unprunedDP_eq_forestCount schedA 19 le_rfl M] at hun
  rcases Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hun) with ⟨⟨F, hF⟩⟩
  rw [← hF]; unfold forestProj; dsimp only [schedA]
  rw [Multiset.count_eq_card_filter_eq, Multiset.filter_map, Multiset.card_map]
  change (F.paths.filter (fun q => p = (sigA q.head, sigA q.tail))).card < 8
  have hle_sig : (F.paths.filter (fun q => p = (sigA q.head, sigA q.tail))).card ≤
      (Finset.univ.filter (fun v : Fin 19 => sigA v = p.1)).card := by
    refine Finset.card_le_card_of_injOn (fun q => q.head) ?_ ?_
    · intro q hq; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      exact (Prod.mk.inj hq.2).1.symm
    · intro q1 hq1 q2 hq2 heq
      by_contra hne_q
      dsimp only at heq
      exact F.pairwise_disjoint q1 (Finset.mem_filter.mp (Finset.mem_coe.mp hq1)).1 q2
        (Finset.mem_filter.mp (Finset.mem_coe.mp hq2)).1 hne_q
        q1.head_mem (by rw [heq]; exact q2.head_mem)
  have hcard : ∀ a : Fin 3, (Finset.univ.filter (fun v : Fin 19 => sigA v = a)).card ≤ 7 := by decide
  exact Nat.lt_succ_of_le (hle_sig.trans (hcard p.1))

theorem h1_r1_h1_main : OMA.R_oeis_a179967_R1_H3_R1_H1_R1.H1 := by
  classical
  unfold OMA.R_oeis_a179967_R1_H3_R1_H1_R1.H1
  change ∀ f : ℕ → S3 → ℕ, okA f →
    (Finset.univ.filter (fun p : Equiv.Perm (Fin 19) =>
      (∀ i j : Fin 19, j.val + 1 = i.val → (5 : ℤ) < |((p i).val : ℤ) - ((p j).val : ℤ)|) ∧
      ¬ (∃ j : Fin 18, p j.castSucc = (6 : Fin 19) ∧ p j.succ = (12 : Fin 19)) ∧
      ¬ (∃ j : Fin 18, p j.castSucc = (12 : Fin 19) ∧ p j.succ = (6 : Fin 19)))).card =
    ∑ k ∈ Finset.range 134217728, f 19 (KA k) * clsA (KA k)
  intro f hf
  have h1 : (Finset.univ.filter (fun p : Equiv.Perm (Fin 19) =>
      (∀ i j : Fin 19, j.val + 1 = i.val → (5 : ℤ) < |((p i).val : ℤ) - ((p j).val : ℤ)|) ∧
      ¬ (∃ j : Fin 18, p j.castSucc = (6 : Fin 19) ∧ p j.succ = (12 : Fin 19)) ∧
      ¬ (∃ j : Fin 18, p j.castSucc = (12 : Fin 19) ∧ p j.succ = (6 : Fin 19)))).card = Fintype.card H1Perm :=
    (Fintype.card_subtype _).symm
  rw [h1, Fintype.card_congr h1PermEquivList, Fintype.card_congr h1ListEquivSigma, Fintype.card_sigma]
  have hgl_card : ∀ F : ValidAForest,
      Fintype.card (GluingList (headA F) (tailA F)) =
        closeKUV (mToState8 (F.val.paths.val.map (fun p => (sigA p.head, sigA p.tail)))) := fun F => by
    rw [← sigOf_headA_tailA F]
    have hpos : 0 < Fintype.card F.val.paths := by
      rcases F.val.cover 0 (Finset.mem_univ 0) with ⟨p, hp, _⟩
      exact Fintype.card_pos_iff.mpr ⟨⟨p, hp⟩⟩
    refine card_gluingList_eq_closeKUV (headA F) (tailA F) hpos ?_ ?_ ?_
    · intro p ⟨hh, ht⟩
      apply F.property.2.2; rw [Multiset.mem_map]
      refine ⟨p.val, p.property, Prod.ext ?_ ?_⟩
      · unfold headA at hh; rw [endType19_eq] at hh; exact ((endTypeOfFin3_eq_iff _ .dead).mp hh).symm
      · unfold tailA at ht; rw [endType19_eq] at ht; exact ((endTypeOfFin3_eq_iff _ .dead).mp ht).symm
    · rw [sigOf_headA_tailA F]
      have hch := countHead_two_eq (F.val.paths.val.map (fun p => (sigA p.head, sigA p.tail)))
      have h22 : (F.val.paths.val.map (fun p => (sigA p.head, sigA p.tail))).count (2, 2) = 0 :=
        Multiset.count_eq_zero.mpr F.property.2.2
      have hle := F.property.1; dsimp only [mToState8]; omega
    · rw [sigOf_headA_tailA F]
      have hct := countTail_two_eq (F.val.paths.val.map (fun p => (sigA p.head, sigA p.tail)))
      have h22 : (F.val.paths.val.map (fun p => (sigA p.head, sigA p.tail))).count (2, 2) = 0 :=
        Multiset.count_eq_zero.mpr F.property.2.2
      have hle := F.property.2.1; dsimp only [mToState8]; omega
  simp_rw [hgl_card]
  let proj : ValidAForest → S3 := fun F => F.val.paths.val.map (fun p => (sigA p.head, sigA p.tail))
  let S_all : Finset S3 := (prunedDP schedA keepA 19).support ∪ Finset.univ.image proj
  have hfib : (∑ F : ValidAForest, closeKUV (mToState8 (proj F))) =
      ∑ M ∈ S_all, (Finset.univ.filter (fun F : ValidAForest => proj F = M)).card * closeKUV (mToState8 M) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := proj) (fun F _ => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ F)))]
    exact Finset.sum_congr rfl fun M _ => by
      rw [Finset.sum_congr rfl (fun F hF => by rw [(Finset.mem_filter.mp hF).2]), Finset.sum_const, smul_eq_mul]
  rw [hfib]
  have hcnt : ∀ M ∈ S_all, (Finset.univ.filter (fun F : ValidAForest => proj F = M)).card = prunedDP schedA keepA 19 M := fun M _ => by
    by_cases hval : termValidA M
    · rw [prunedDP_terminal_eq_forestCount schedA termValidA keepA keepA_of_canReach M hval]
      unfold forestCount; rw [← Fintype.card_subtype]
      let eCast := LinearForest.cast (adj := adjA) (prefixSet_full orderA)
      exact Fintype.card_congr
        { toFun := fun ⟨F, hF⟩ => ⟨eCast.symm F.val, by simpa [forestProj, schedA, proj, eCast, LinearForest.cast] using hF⟩
          invFun := fun ⟨F, hF⟩ => ⟨⟨eCast F, by
            have hF' : Multiset.map (fun p => (sigA p.head, sigA p.tail)) F.paths.val = M := hF
            change termValidA (Multiset.map (fun p => (sigA p.head, sigA p.tail)) F.paths.val)
            rw [hF']; exact hval⟩,
            by simpa [forestProj, schedA, proj, eCast, LinearForest.cast] using hF⟩
          left_inv := fun ⟨F, _⟩ => Subtype.ext (Subtype.ext (eCast.apply_symm_apply F.val))
          right_inv := fun ⟨F, _⟩ => Subtype.ext (eCast.symm_apply_apply F) }
    · have h0 : prunedDP schedA keepA 19 M = 0 := by
        unfold prunedDP; rw [filterDist_apply]; have hk : keepA 19 M = false := by simp [keepA, termValidA] at hval ⊢; exact hval
        simp [hk]
      rw [h0, Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro F _ hF; exact hval (hF ▸ F.property)
  rw [Finset.sum_congr rfl fun M hM => by rw [hcnt M hM]]
  have hsub : (∑ M ∈ S_all, prunedDP schedA keepA 19 M * closeKUV (mToState8 M)) =
      ∑ M ∈ (prunedDP schedA keepA 19).support, prunedDP schedA keepA 19 M * closeKUV (mToState8 M) :=
    (Finset.sum_subset Finset.subset_union_left fun M _ hnot => by rw [Finsupp.notMem_support_iff.mp hnot, Nat.zero_mul]).symm
  rw [hsub]
  have hdp_eq : ∀ M, f 19 M = prunedDP schedA keepA 19 M := okA_eq_prunedDP f hf 19 le_rfl
  let Ksupp : Finset ℕ := (prunedDP schedA keepA 19).support.image pack9A
  have hKsupp_sub : Ksupp ⊆ Finset.range 134217728 := by
    intro k hk; rcases Finset.mem_image.mp hk with ⟨M, hM, rfl⟩
    exact Finset.mem_range.mpr (pack9A_lt (prunedDP19_count_lt8 hM))
  have hsum_eq : (∑ M ∈ (prunedDP schedA keepA 19).support, prunedDP schedA keepA 19 M * closeKUV (mToState8 M)) =
      ∑ k ∈ Finset.range 134217728, f 19 (KA k) * clsA (KA k) := by
    rw [← Finset.sum_subset hKsupp_sub]
    · rw [Finset.sum_image]
      · apply Finset.sum_congr rfl; intro M hM
        have hlt8 := prunedDP19_count_lt8 hM
        rw [KA_pack9A hlt8, hdp_eq M]
        have hkeep : keepA 19 M = true := by
          by_contra hkf; apply Finsupp.mem_support_iff.mp hM
          unfold prunedDP; rw [filterDist_apply, Bool.eq_false_iff.mpr hkf]; simp
        unfold keepA at hkeep; simp only [show ¬ (19 < 19) by omega, ↓reduceIte, decide_eq_true_eq] at hkeep
        have hch := countHead_two_eq M; have hct := countTail_two_eq M
        have h22 : M.count (2, 2) = 0 := Multiset.count_eq_zero.mpr hkeep.2.2
        rw [clsA_eq_closeKUV M (by omega) (by omega)]; rfl
      · intro M1 hM1 M2 hM2 heq
        have h1' := KA_pack9A (prunedDP19_count_lt8 hM1)
        have h2' := KA_pack9A (prunedDP19_count_lt8 hM2)
        rw [heq] at h1'; exact h1'.symm.trans h2'
    · intro k hk hnot
      rw [hdp_eq (KA k)]
      have h0 : prunedDP schedA keepA 19 (KA k) = 0 := by
        by_contra hne
        have hmem : KA k ∈ (prunedDP schedA keepA 19).support := Finsupp.mem_support_iff.mpr hne
        have hklt : k < 134217728 := Finset.mem_range.mp hk
        exact hnot (Finset.mem_image.mpr ⟨KA k, hmem, pack9A_KA hklt⟩)
      rw [h0, Nat.zero_mul]
  exact hsum_eq


end A179967N5H1Bij

theorem A179967N5H1Bij.h3_r1_h1_r1_h1 : OMA.R_oeis_a179967_R1_H3_R1_H1_R1.H1 :=
  A179967N5H1Bij.h1_r1_h1_main
