import Conjectures.Oeis.A179967.Core
import Conjectures.Oeis.A179967.Reductions
import Conjectures.Oeis.A179967.BSTCert
import Conjectures.Oeis.A179967.N5H1CertChk

noncomputable section

namespace A179967N5H1Cert

open A179967BSTCore
open A179967EulerClosure
open A179967DirPrefixDP
open A179967BSTCert


open A179967DirPrefixDP

lemma if_pos' {α : Sort*} {c : Prop} [Decidable c] {a b : α} (h : c) : (if c then a else b) = a := ite_eq_left_of_eq_true _ _ (eq_true h)
lemma if_neg' {α : Sort*} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) : (if c then a else b) = b := ite_eq_right_of_eq_false _ _ (eq_false h)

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

theorem count_finset_sum {α ι : Type*} [DecidableEq α] (S : Finset ι) (f : ι → Multiset α) (x : α) :
    (∑ i ∈ S, f i).count x = ∑ i ∈ S, (f i).count x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.count_add, ih]

theorem KA_count (k : ℕ) (a b : Fin 3) :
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

theorem coreA_eq_coreKUV (a b c d : ℕ) (s t : Bool) :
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

theorem cwsA_eq_closeWithStart (a b c d : ℕ) (s : Bool) (u v : ℕ) (huv : u + v ≤ 1) :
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

theorem clsA_eq_closeKUV (M : S3) (hsu : M.count (2, 0) + M.count (2, 1) ≤ 1)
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

lemma count_map_of_inj {α β : Type*} [DecidableEq α] [DecidableEq β]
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

lemma multisetSelectOne_count_list {β : Type*} [DecidableEq β] :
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

lemma multisetSelectOne_count {β : Type*} [DecidableEq β]
    (M : Multiset β) (p : β) (R : Multiset β) :
    (multisetSelectOne M).count (p, R) = if p ::ₘ R = M then M.count p else 0 :=
  Quotient.inductionOn M (fun l => multisetSelectOne_count_list l p R)

lemma count_bind_eq {α β : Type*} [DecidableEq β] (M : Multiset α) (f : α → Multiset β) (b : β) :
    (M.bind f).count b = (M.map (fun a => (f a).count b)).sum := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [Multiset.cons_bind, Multiset.count_add, ih]

lemma multiset_sum_ite_eq {α : Type*} [DecidableEq α] (M : Multiset α) (x : α) (c : ℕ) :
    (M.map (fun a => if a = x then c else 0)).sum = M.count x * c := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.count_cons]
    by_cases h : x = a
    · subst h; simp [Nat.add_mul, Nat.add_comm]
    · have hne : a ≠ x := Ne.symm h
      simp [h, hne]

lemma multisetSelectTwo_count {β : Type*} [DecidableEq β]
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

lemma count_map_filter_eq_sum {α γ ι : Type*} [DecidableEq α] [DecidableEq γ] [Fintype ι]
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

lemma finsupp_sum_ite_single {α : Type*} [DecidableEq α] (d : α →₀ ℕ) (x : α) (c : ℕ) :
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

lemma stepDist_no_adj (w : Fin 3) (d : S3 →₀ ℕ) (M : S3) :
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

lemma stepDist_single_adj (t w : Fin 3) (htw : t ≠ w) (d : S3 →₀ ℕ) (M : S3) :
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

theorem remFlagCount_canConsumeA (s : ℕ) (hs : s < 19) :
    remFlagCount canConsumeA 19 (s + 1) = [4, 7, 10, 13, 16, 18].countP (Nat.blt s) := by
  have hall : ∀ i : Fin 19,
      remFlagCount canConsumeA 19 (i.val + 1) = [4, 7, 10, 13, 16, 18].countP (Nat.blt i.val) := by
    decide
  exact hall ⟨s, hs⟩

theorem stepInfoA_eq_U (s : ℕ) (hs : s < 19) (h : s ∈ [0, 2, 5, 8, 11, 14]) :
    stepInfoA s = (fun a => (false, a)) ∧ newSigA s = 0 := by
  have hall : ∀ i : Fin 19, i.val ∈ [0, 2, 5, 8, 11, 14] →
      (∀ a : Fin 3, stepInfoA i.val a = (false, a)) ∧ newSigA i.val = 0 := by decide
  rcases hall ⟨s, hs⟩ h with ⟨h1, h2⟩
  exact ⟨funext h1, h2⟩

theorem stepInfoA_eq_C (s : ℕ) (hs : s < 19) (h : s ∈ [1, 3, 6, 9, 12, 15, 17]) :
    stepInfoA s = (fun a => (a == 0, a)) ∧ newSigA s = 2 := by
  have hall : ∀ i : Fin 19, i.val ∈ [1, 3, 6, 9, 12, 15, 17] →
      (∀ a : Fin 3, stepInfoA i.val a = (a == 0, a)) ∧ newSigA i.val = 2 := by decide
  rcases hall ⟨s, hs⟩ h with ⟨h1, h2⟩
  exact ⟨funext h1, h2⟩

theorem stepInfoA_eq_V (s : ℕ) (hs : s < 19)
    (h1 : s ∉ [0, 2, 5, 8, 11, 14]) (h2 : s ∉ [1, 3, 6, 9, 12, 15, 17]) :
    stepInfoA s = (fun a => (a == 2, a)) ∧ newSigA s = 1 := by
  have hall : ∀ i : Fin 19, i.val ∉ [0, 2, 5, 8, 11, 14] → i.val ∉ [1, 3, 6, 9, 12, 15, 17] →
      (∀ a : Fin 3, stepInfoA i.val a = (a == 2, a)) ∧ newSigA i.val = 1 := by decide
  rcases hall ⟨s, hs⟩ h1 h2 with ⟨ha, hb⟩
  exact ⟨funext ha, hb⟩

theorem keepA_succ_iff (s : ℕ) (hs : s < 19) (M : S3) :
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

theorem countHead_two_eq (M : S3) :
    countHead (2 : Fin 3) M = M.count (2, 0) + M.count (2, 1) + M.count (2, 2) := by
  induction M using Multiset.induction_on with
  | empty => simp [countHead, countPredHead]
  | cons p s ih =>
    rcases p with ⟨a, b⟩
    unfold countHead countPredHead at ih ⊢
    rw [Multiset.filter_cons, Multiset.count_cons, Multiset.count_cons, Multiset.count_cons]
    fin_cases a <;> fin_cases b <;> simp [ih] <;> omega

theorem countTail_two_eq (M : S3) :
    countTail (2 : Fin 3) M = M.count (0, 2) + M.count (1, 2) + M.count (2, 2) := by
  induction M using Multiset.induction_on with
  | empty => simp [countTail, countPredTail]
  | cons p s ih =>
    rcases p with ⟨a, b⟩
    unfold countTail countPredTail at ih ⊢
    rw [Multiset.filter_cons, Multiset.count_cons, Multiset.count_cons, Multiset.count_cons]
    fin_cases a <;> fin_cases b <;> simp [ih] <;> omega

noncomputable def dpA : ℕ → (S3 →₀ ℕ)
  | 0 => filterDist (keepA 0) (Finsupp.single 0 1)
  | s + 1 => filterDist (keepA (s + 1)) (stepDist (stepInfoA s) (stepInfoA s) (newSigA s) (newSigA s) (dpA s))

theorem okA_dpA : okA (fun s M => dpA s M) := by
  constructor
  · intro M; dsimp only; rw [dpA, filterDist_apply]
    by_cases hM : M = 0
    · subst hM; have hk : keepA 0 0 = true := by decide
      simp only [↓reduceIte, hk, Finsupp.single_eq_same]
    · simp only [hM, ↓reduceIte, Finsupp.single_apply, Ne.symm hM, ite_self]
  · intro s hs M; dsimp only
    change filterDist (keepA (s + 1)) (stepDist (stepInfoA s) (stepInfoA s) (newSigA s) (newSigA s) (dpA s)) M = _
    rw [filterDist_apply]
    have hki := keepA_succ_iff s hs M
    by_cases hcond : M.countP (·.1 = 2) ≤ 1 + ([4, 7, 10, 13, 16, 18].countP (Nat.blt s)) ∧
        M.countP (·.2 = 2) ≤ 1 + ([4, 7, 10, 13, 16, 18].countP (Nat.blt s)) ∧
        (s = 18 → (2, 2) ∉ M)
    · rw [if_pos' hcond, if_pos' (hki.mpr hcond)]
      generalize dpA s = d
      by_cases hU : s ∈ [0, 2, 5, 8, 11, 14]
      · rcases stepInfoA_eq_U s hs hU with ⟨hi, hn⟩
        rw [if_pos' hU, hi, hn]; exact stepDist_no_adj 0 d M
      · by_cases hC : s ∈ [1, 3, 6, 9, 12, 15, 17]
        · rcases stepInfoA_eq_C s hs hC with ⟨hi, hn⟩
          rw [if_neg' hU, if_pos' hC, hi, hn]; exact stepDist_single_adj 0 2 (by decide) d M
        · rcases stepInfoA_eq_V s hs hU hC with ⟨hi, hn⟩
          rw [if_neg' hU, if_neg' hC, hi, hn]; exact stepDist_single_adj 2 1 (by decide) d M
    · rw [if_neg' hcond, if_neg' (mt hki.mp hcond)]

theorem KA_eq_ofKey9 (k : ℕ) : KA k = ofKey9 k := by
  rw [Multiset.ext]; rintro ⟨a, b⟩
  rw [KA_count, ofKey9_count]; rfl
theorem u0 : T0.checkAll (fun k _ => SafeUC9 k) = true := chk_u0_T0
theorem u1 : T1.checkAll (fun k _ => SafeUC9 k) = true := chk_u1_T1
theorem u3 : T3.checkAll (fun k _ => SafeUC9 k) = true := chk_u3_T3
theorem u5 : T5.checkAll (fun k _ => SafeUC9 k) = true := chk_u5_T5
theorem u7 : T7.checkAll (fun k _ => SafeUC9 k) = true := chk_u7_T7
theorem u9 : T9.checkAll (fun k _ => SafeUC9 k) = true := chk_u9_T9

theorem chk_h1_eval_T13LL : T13LL.sumMap (fun k w => w * closeKUV (key9ToState8 0 k)) = 144300174276 := by decide +kernel
theorem chk_h1_eval_T13LR : T13LR.sumMap (fun k w => w * closeKUV (key9ToState8 0 k)) = 99214604340 := by decide +kernel
theorem chk_h1_eval_T13L : T13L.sumMap (fun k w => w * closeKUV (key9ToState8 0 k)) = 243514778616 := BST.sumMap_node chk_h1_eval_T13LL chk_h1_eval_T13LR (by decide +kernel)
theorem chk_h1_eval_T13RL : T13RL.sumMap (fun k w => w * closeKUV (key9ToState8 0 k)) = 68144227032 := by decide +kernel
theorem chk_h1_eval_T13RR : T13RR.sumMap (fun k w => w * closeKUV (key9ToState8 0 k)) = 113144456976 := by decide +kernel
theorem chk_h1_eval_T13R : T13R.sumMap (fun k w => w * closeKUV (key9ToState8 0 k)) = 181288684008 := BST.sumMap_node chk_h1_eval_T13RL chk_h1_eval_T13RR (by decide +kernel)
theorem chk_h1_eval_T13 : T13.sumMap (fun k w => w * closeKUV (key9ToState8 0 k)) = 428683184544 := BST.sumMap_node chk_h1_eval_T13L chk_h1_eval_T13R (by decide +kernel)
theorem h1_eval : T13.sumMap (fun k w => w * closeKUV (key9ToState8 0 k)) = 428683184544 := chk_h1_eval_T13


theorem h1_inv_0 : Inv9 (dpA 0) T0.keys T0.get := by
  have hkeys : T0.keys = ({0} : Finset ℕ) := by decide
  have hget : T0.get = (fun k => if k = 0 then 1 else 0) := by
    funext k; unfold T0 BST.get BST.getAux; cases k <;> rfl
  rw [hkeys, hget]
  refine ⟨fun k hk => by rw [Finset.mem_singleton] at hk; subst hk; decide,
    fun k hk => by simp only [Finset.mem_singleton] at hk; simp [hk], ?_, fun M ⟨_, hp⟩ => by
      unfold dpA; rw [filterDist_apply]
      have hne : (0 : S3) ≠ M := fun h => by subst h; simp at hp
      simp [Finsupp.single_apply, hne]⟩
  intro k hk; unfold dpA; rw [filterDist_apply]
  have hk0 : keepA 0 0 = true := by decide
  by_cases hkeq : k = 0
  · subst hkeq; simp [ofKey9, hk0]
  · have hne : (0 : S3) ≠ ofKey9 k := fun h => hkeq (ofKey9_inj hk (by omega) (by simpa [ofKey9] using h.symm))
    simp [hkeq, Finsupp.single_apply, hne]

theorem h1_keepU_pres {s : ℕ} (hs : s < 19) (hnotV : canConsumeA s = false)
    (d : S3 →₀ ℕ) (hsupp : ∀ M, d M ≠ 0 → keepA s M = true) :
    ∀ M, d M ≠ 0 → keepA (s + 1) ((0, 0) ::ₘ M) = true := fun M hM => by
  have h1 := hsupp M hM
  have hs1 : s + 1 < 19 := by
    by_contra hge; have h18 : s = 18 := by omega
    rw [h18] at hnotV; exact absurd hnotV (by decide)
  have hrem : remFlagCount canConsumeA 19 s = remFlagCount canConsumeA 19 (s + 1) := by rw [remFlagCount_step canConsumeA hs, hnotV]; simp
  have hch : countHead (2 : Fin 3) ((0, 0) ::ₘ M) = countHead (2 : Fin 3) M := by unfold countHead countPredHead; rw [Multiset.filter_cons]; simp
  have hct : countTail (2 : Fin 3) ((0, 0) ::ₘ M) = countTail (2 : Fin 3) M := by unfold countTail countPredTail; rw [Multiset.filter_cons]; simp
  unfold keepA at h1 ⊢; simp only [hs, hs1, ↓reduceIte, decide_eq_true_eq, hch, hct, ← hrem] at h1 ⊢; exact h1


theorem h1_inv_1 : Inv9 (dpA 2) T1.keys T1.get := by
  have hrem : remFlagCount canConsumeA 19 2 = 6 := by decide
  have hkeq : keepA 2 = fun M => decide (countHead (2 : Fin 3) M ≤ 7 ∧ countTail (2 : Fin 3) M ≤ 7) := by
    funext M; unfold keepA; simp [hrem]
  have hstep : dpA 2 =
      filterDist (fun M => decide (countHead (2 : Fin 3) M ≤ 7 ∧ countTail (2 : Fin 3) M ≤ 7))
        (stepDist infoC infoC 2 2 (filterDist (keepA 1) (stepDist infoU infoU 0 0 (dpA 0)))) := by
    change filterDist (keepA 2) _ = _; rw [hkeq]; rfl
  rw [hstep]
  exact bst_stepUC_sound h1_inv_0 u0 7 (keepA 1)
    (h1_keepU_pres (s := 0) (by decide) (by decide) _ (fun M hM => by
      by_contra hf; apply hM; unfold dpA; rw [filterDist_apply, Bool.eq_false_iff.mpr hf]; simp))
    T1 (by rw [s0]) s1 p0 m0


theorem h1_inv_2 : Inv9 (dpA 4) T2.keys T2.get := by
  have hrem : remFlagCount canConsumeA 19 4 = 6 := by decide
  have hkeq : keepA 4 = fun M => decide (countHead (2 : Fin 3) M ≤ 7 ∧ countTail (2 : Fin 3) M ≤ 7) := by
    funext M; unfold keepA; simp [hrem]
  have hstep : dpA 4 =
      filterDist (fun M => decide (countHead (2 : Fin 3) M ≤ 7 ∧ countTail (2 : Fin 3) M ≤ 7))
        (stepDist infoC infoC 2 2 (filterDist (keepA 3) (stepDist infoU infoU 0 0 (dpA 2)))) := by
    change filterDist (keepA 4) _ = _; rw [hkeq]; rfl
  rw [hstep]
  exact bst_stepUC_sound h1_inv_1 u1 7 (keepA 3)
    (h1_keepU_pres (s := 2) (by decide) (by decide) _ (fun M hM => by
      by_contra hf; apply hM; unfold dpA; rw [filterDist_apply, Bool.eq_false_iff.mpr hf]; simp))
    T2 (by rw [s1]) s2 p1 m1


theorem h1_inv_3 : Inv9 (dpA 5) T3.keys T3.get := by
  have hkeq : keepA 5 = fun M => decide (countHead (2 : Fin 3) M ≤ 6 ∧ countTail (2 : Fin 3) M ≤ 6) := by
    have hrem : remFlagCount canConsumeA 19 5 = 5 := by decide
    funext M; unfold keepA; simp [hrem]
  have hstep : dpA 5 =
      filterDist (fun M => if false then decide (countHead (2 : Fin 3) M ≤ 1 ∧ countTail (2 : Fin 3) M ≤ 1 ∧ ((2 : Fin 3), (2 : Fin 3)) ∉ M)
        else decide (countHead (2 : Fin 3) M ≤ 6 ∧ countTail (2 : Fin 3) M ≤ 6))
        (stepDist infoV infoV 1 1 (dpA 4)) := by
    change filterDist (keepA 5) _ = _; rw [hkeq]; rfl
  rw [hstep]
  exact bst_stepV_sound h1_inv_2 false 6 T3 (by rw [s2]) s3 p2 m2


theorem h1_inv_4 : Inv9 (dpA 7) T4.keys T4.get := by
  have hrem : remFlagCount canConsumeA 19 7 = 5 := by decide
  have hkeq : keepA 7 = fun M => decide (countHead (2 : Fin 3) M ≤ 6 ∧ countTail (2 : Fin 3) M ≤ 6) := by
    funext M; unfold keepA; simp [hrem]
  have hstep : dpA 7 =
      filterDist (fun M => decide (countHead (2 : Fin 3) M ≤ 6 ∧ countTail (2 : Fin 3) M ≤ 6))
        (stepDist infoC infoC 2 2 (filterDist (keepA 6) (stepDist infoU infoU 0 0 (dpA 5)))) := by
    change filterDist (keepA 7) _ = _; rw [hkeq]; rfl
  rw [hstep]
  exact bst_stepUC_sound h1_inv_3 u3 6 (keepA 6)
    (h1_keepU_pres (s := 5) (by decide) (by decide) _ (fun M hM => by
      by_contra hf; apply hM; unfold dpA; rw [filterDist_apply, Bool.eq_false_iff.mpr hf]; simp))
    T4 (by rw [s3]) s4 p3 m3


theorem h1_inv_5 : Inv9 (dpA 8) T5.keys T5.get := by
  have hkeq : keepA 8 = fun M => decide (countHead (2 : Fin 3) M ≤ 5 ∧ countTail (2 : Fin 3) M ≤ 5) := by
    have hrem : remFlagCount canConsumeA 19 8 = 4 := by decide
    funext M; unfold keepA; simp [hrem]
  have hstep : dpA 8 =
      filterDist (fun M => if false then decide (countHead (2 : Fin 3) M ≤ 1 ∧ countTail (2 : Fin 3) M ≤ 1 ∧ ((2 : Fin 3), (2 : Fin 3)) ∉ M)
        else decide (countHead (2 : Fin 3) M ≤ 5 ∧ countTail (2 : Fin 3) M ≤ 5))
        (stepDist infoV infoV 1 1 (dpA 7)) := by
    change filterDist (keepA 8) _ = _; rw [hkeq]; rfl
  rw [hstep]
  exact bst_stepV_sound h1_inv_4 false 5 T5 (by rw [s4]) s5 p4 m4


theorem h1_inv_6 : Inv9 (dpA 10) T6.keys T6.get := by
  have hrem : remFlagCount canConsumeA 19 10 = 4 := by decide
  have hkeq : keepA 10 = fun M => decide (countHead (2 : Fin 3) M ≤ 5 ∧ countTail (2 : Fin 3) M ≤ 5) := by
    funext M; unfold keepA; simp [hrem]
  have hstep : dpA 10 =
      filterDist (fun M => decide (countHead (2 : Fin 3) M ≤ 5 ∧ countTail (2 : Fin 3) M ≤ 5))
        (stepDist infoC infoC 2 2 (filterDist (keepA 9) (stepDist infoU infoU 0 0 (dpA 8)))) := by
    change filterDist (keepA 10) _ = _; rw [hkeq]; rfl
  rw [hstep]
  exact bst_stepUC_sound h1_inv_5 u5 5 (keepA 9)
    (h1_keepU_pres (s := 8) (by decide) (by decide) _ (fun M hM => by
      by_contra hf; apply hM; unfold dpA; rw [filterDist_apply, Bool.eq_false_iff.mpr hf]; simp))
    T6 (by rw [s5]) s6 p5 m5


theorem h1_inv_7 : Inv9 (dpA 11) T7.keys T7.get := by
  have hkeq : keepA 11 = fun M => decide (countHead (2 : Fin 3) M ≤ 4 ∧ countTail (2 : Fin 3) M ≤ 4) := by
    have hrem : remFlagCount canConsumeA 19 11 = 3 := by decide
    funext M; unfold keepA; simp [hrem]
  have hstep : dpA 11 =
      filterDist (fun M => if false then decide (countHead (2 : Fin 3) M ≤ 1 ∧ countTail (2 : Fin 3) M ≤ 1 ∧ ((2 : Fin 3), (2 : Fin 3)) ∉ M)
        else decide (countHead (2 : Fin 3) M ≤ 4 ∧ countTail (2 : Fin 3) M ≤ 4))
        (stepDist infoV infoV 1 1 (dpA 10)) := by
    change filterDist (keepA 11) _ = _; rw [hkeq]; rfl
  rw [hstep]
  exact bst_stepV_sound h1_inv_6 false 4 T7 (by rw [s6]) s7 p6 m6


theorem h1_inv_8 : Inv9 (dpA 13) T8.keys T8.get := by
  have hrem : remFlagCount canConsumeA 19 13 = 3 := by decide
  have hkeq : keepA 13 = fun M => decide (countHead (2 : Fin 3) M ≤ 4 ∧ countTail (2 : Fin 3) M ≤ 4) := by
    funext M; unfold keepA; simp [hrem]
  have hstep : dpA 13 =
      filterDist (fun M => decide (countHead (2 : Fin 3) M ≤ 4 ∧ countTail (2 : Fin 3) M ≤ 4))
        (stepDist infoC infoC 2 2 (filterDist (keepA 12) (stepDist infoU infoU 0 0 (dpA 11)))) := by
    change filterDist (keepA 13) _ = _; rw [hkeq]; rfl
  rw [hstep]
  exact bst_stepUC_sound h1_inv_7 u7 4 (keepA 12)
    (h1_keepU_pres (s := 11) (by decide) (by decide) _ (fun M hM => by
      by_contra hf; apply hM; unfold dpA; rw [filterDist_apply, Bool.eq_false_iff.mpr hf]; simp))
    T8 (by rw [s7]) s8 p7 m7


theorem h1_inv_9 : Inv9 (dpA 14) T9.keys T9.get := by
  have hkeq : keepA 14 = fun M => decide (countHead (2 : Fin 3) M ≤ 3 ∧ countTail (2 : Fin 3) M ≤ 3) := by
    have hrem : remFlagCount canConsumeA 19 14 = 2 := by decide
    funext M; unfold keepA; simp [hrem]
  have hstep : dpA 14 =
      filterDist (fun M => if false then decide (countHead (2 : Fin 3) M ≤ 1 ∧ countTail (2 : Fin 3) M ≤ 1 ∧ ((2 : Fin 3), (2 : Fin 3)) ∉ M)
        else decide (countHead (2 : Fin 3) M ≤ 3 ∧ countTail (2 : Fin 3) M ≤ 3))
        (stepDist infoV infoV 1 1 (dpA 13)) := by
    change filterDist (keepA 14) _ = _; rw [hkeq]; rfl
  rw [hstep]
  exact bst_stepV_sound h1_inv_8 false 3 T9 (by rw [s8]) s9 p8 m8


theorem h1_inv_10 : Inv9 (dpA 16) T10.keys T10.get := by
  have hrem : remFlagCount canConsumeA 19 16 = 2 := by decide
  have hkeq : keepA 16 = fun M => decide (countHead (2 : Fin 3) M ≤ 3 ∧ countTail (2 : Fin 3) M ≤ 3) := by
    funext M; unfold keepA; simp [hrem]
  have hstep : dpA 16 =
      filterDist (fun M => decide (countHead (2 : Fin 3) M ≤ 3 ∧ countTail (2 : Fin 3) M ≤ 3))
        (stepDist infoC infoC 2 2 (filterDist (keepA 15) (stepDist infoU infoU 0 0 (dpA 14)))) := by
    change filterDist (keepA 16) _ = _; rw [hkeq]; rfl
  rw [hstep]
  exact bst_stepUC_sound h1_inv_9 u9 3 (keepA 15)
    (h1_keepU_pres (s := 14) (by decide) (by decide) _ (fun M hM => by
      by_contra hf; apply hM; unfold dpA; rw [filterDist_apply, Bool.eq_false_iff.mpr hf]; simp))
    T10 (by rw [s9]) s10 p9 m9


theorem h1_inv_11 : Inv9 (dpA 17) T11.keys T11.get := by
  have hkeq : keepA 17 = fun M => decide (countHead (2 : Fin 3) M ≤ 2 ∧ countTail (2 : Fin 3) M ≤ 2) := by
    have hrem : remFlagCount canConsumeA 19 17 = 1 := by decide
    funext M; unfold keepA; simp [hrem]
  have hstep : dpA 17 =
      filterDist (fun M => if false then decide (countHead (2 : Fin 3) M ≤ 1 ∧ countTail (2 : Fin 3) M ≤ 1 ∧ ((2 : Fin 3), (2 : Fin 3)) ∉ M)
        else decide (countHead (2 : Fin 3) M ≤ 2 ∧ countTail (2 : Fin 3) M ≤ 2))
        (stepDist infoV infoV 1 1 (dpA 16)) := by
    change filterDist (keepA 17) _ = _; rw [hkeq]; rfl
  rw [hstep]
  exact bst_stepV_sound h1_inv_10 false 2 T11 (by rw [s10]) s11 p10 m10


theorem h1_inv_12 : Inv9 (dpA 18) T12.keys T12.get := by
  have hrem : remFlagCount canConsumeA 19 18 = 1 := by decide
  have hkeq : keepA 18 = fun M => decide (countHead (2 : Fin 3) M ≤ 2 ∧ countTail (2 : Fin 3) M ≤ 2) := by
    funext M; unfold keepA; simp [hrem]
  have hstep : dpA 18 =
      filterDist (fun M => decide (countHead (2 : Fin 3) M ≤ 2 ∧ countTail (2 : Fin 3) M ≤ 2))
        (stepDist infoC infoC 2 2 (dpA 17)) := by
    change filterDist (keepA 18) _ = _; rw [hkeq]; rfl
  rw [hstep]
  exact bst_stepC_sound h1_inv_11 2 T12 (by rw [s11]) s12 p11 m11


theorem h1_inv_13 : Inv9 (dpA 19) T13.keys T13.get := by
  have hkeq : keepA 19 = fun M => decide (countHead (2 : Fin 3) M ≤ 1 ∧ countTail (2 : Fin 3) M ≤ 1 ∧ ((2 : Fin 3), (2 : Fin 3)) ∉ M) := by
    funext M; unfold keepA; simp
  have hstep : dpA 19 =
      filterDist (fun M => if true then decide (countHead (2 : Fin 3) M ≤ 1 ∧ countTail (2 : Fin 3) M ≤ 1 ∧ ((2 : Fin 3), (2 : Fin 3)) ∉ M)
        else decide (countHead (2 : Fin 3) M ≤ 1 ∧ countTail (2 : Fin 3) M ≤ 1))
        (stepDist infoV infoV 1 1 (dpA 18)) := by
    change filterDist (keepA 19) _ = _; rw [hkeq]; rfl
  rw [hstep]
  exact bst_stepV_sound h1_inv_12 true 1 T13 (by rw [s12]) s13 p12 m12


theorem h1_r1_h2_main : OMA.R_oeis_a179967_R1_H3_R1_H1_R1.H2 := by
  unfold OMA.R_oeis_a179967_R1_H3_R1_H1_R1.H2
  change ∃ f : ℕ → S3 → ℕ, okA f ∧ ∑ k ∈ Finset.range 134217728, f 19 (KA k) * clsA (KA k) = 428683184544
  refine ⟨fun s M => dpA s M, okA_dpA, ?_⟩
  have hpp := BST.sorted_props s13
  have hsub : T13.keys ⊆ Finset.range 134217728 := fun k hk => by
    have hs := h1_inv_13.1 k hk
    unfold Safe9 at hs; simp only [Bool.and_eq_true, Nat.blt_eq] at hs
    exact Finset.mem_range.mpr hs.1.1.1.1.1.1.1.1.1
  have hsum_range : (∑ k ∈ Finset.range 134217728, dpA 19 (KA k) * clsA (KA k)) =
      ∑ k ∈ T13.keys, T13.get k * closeKUV (key9ToState8 0 k) := by
    rw [← Finset.sum_subset hsub]
    · apply Finset.sum_congr rfl; intro k hk
      have hklt : k < 134217728 := Finset.mem_range.mp (hsub hk)
      rw [KA_eq_ofKey9 k, h1_inv_13.2.2.1 k hklt]
      have hok := hpp.2.2.1 _ p12 k hk
      simp only [Bool.and_eq_true, beq_iff_eq] at hok
      have hfin : okFinal9 k = true := hok.1.2
      rw [okFinal9_eq] at hfin
      simp only [decide_eq_true_eq] at hfin
      have hch := countHead_two_eq (ofKey9 k)
      have hct := countTail_two_eq (ofKey9 k)
      have h22 : (ofKey9 k).count (2, 2) = 0 := Multiset.count_eq_zero.mpr hfin.2.2
      rw [clsA_eq_closeKUV (ofKey9 k) (by omega) (by omega), key9ToState8_eq 0 k]
      simp only [multisetToState8, Nat.add_zero]
    · intro k hk hnot
      have hklt : k < 134217728 := Finset.mem_range.mp hk
      rw [KA_eq_ofKey9 k, h1_inv_13.2.2.1 k hklt, hpp.1 k hnot, Nat.zero_mul]
  rw [hsum_range, ← hpp.2.2.2 (fun k w => w * closeKUV (key9ToState8 0 k))]
  exact h1_eval

end A179967N5H1Cert

theorem A179967N5H1Cert.h3_r1_h1_r1_h2 : OMA.R_oeis_a179967_R1_H3_R1_H1_R1.H2 :=
  A179967N5H1Cert.h1_r1_h2_main
