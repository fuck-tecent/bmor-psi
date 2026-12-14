import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

noncomputable section
namespace Cyl
open Finset

def prices {k : ℕ} {q : Fin k → ℕ} (f : (i : Fin k) → Fin (q i) → ℝ)
    (S : Finset (Fin k)) := {v : ℝ |
     ∃ w : ((i : Fin k) → Option (Fin (q i))) → ℝ, (∀ a, 0 ≤ w a) ∧
     v=(∑ a, w a) ∧ ∀ x : (i : Fin k) → Fin (q i), (∏ i ∈ S, f i (x i))=
     (∑ a, if ∀ i, a i=none ∨ a i=some (x i) then w a else 0)}

def cost {n : ℕ} (f : Fin n → ℝ) (m : ℝ) := m + ∑ x, (f x-m)

def high {n : ℕ} (f : Fin n → ℝ) (m : ℝ) := (Finset.univ.filter fun x => m < f x).card

def good {n : ℕ} (f : Fin n → ℝ) (m : ℝ) :=
  0 < n ∧ (∀ x, 0 ≤ f x) ∧ (∃ x, 0 < f x) ∧ IsLeast (Set.range f) m

def rate {n : ℕ} (f : Fin n → ℝ) (m : ℝ) : Option (Fin n) → ℝ
  | none => m
  | some x => f x - m

theorem tensor_sum {k : ℕ} {E : Fin k → Type} [∀ i, Fintype (E i)]
    (w : (i : Fin k) → E i → ℝ) :
    (∑ a : ∀ i, E i, ∏ i, w i (a i)) = ∏ i, ∑ x, w i x :=
  (Fintype.prod_sum w).symm

theorem cylinder_sum {k : ℕ} {q : Fin k → ℕ}
    (w : (i : Fin k) → Option (Fin (q i)) → ℝ) (x : (i : Fin k) → Fin (q i)) :
    (∑ a : (i : Fin k) → Option (Fin (q i)),
      if ∀ i, a i = none ∨ a i = some (x i) then ∏ i, w i (a i) else 0) =
      ∏ i, (w i none + w i (some (x i))) := by
  classical
  let z := fun (i : Fin k) (y : Option (Fin (q i))) =>
    if y = none ∨ y = some (x i) then w i y else 0
  refine Eq.trans ?_ ((tensor_sum (E := fun i => Option (Fin (q i))) z).trans ?_)
  · refine Finset.sum_congr rfl ?_
    intro a _
    simp only [z, Fintype.prod_ite_zero]
    by_cases h : ∀ i, a i = none ∨ a i = some (x i) <;> simp only [h, ite_false]
  · refine Finset.prod_congr rfl ?_
    intro i _
    rw [Fintype.sum_option]
    simp [z]

theorem dual_sum {k : ℕ} {q : Fin k → ℕ}
    (d : (i : Fin k) → Fin (q i) → ℝ) (a : (i : Fin k) → Option (Fin (q i))) :
    (∑ x : (i : Fin k) → Fin (q i),
      if ∀ i, a i = none ∨ a i = some (x i) then ∏ i, d i (x i) else 0) =
      ∏ i, (if a i = none then (∑ y, d i y) else (a i).elim 0 (d i)) := by
  classical
  let z := fun (i : Fin k) (y : Fin (q i)) =>
    if a i = none ∨ a i = some y then d i y else 0
  refine Eq.trans ?_ ((tensor_sum (E := fun i => Fin (q i)) z).trans ?_)
  · refine Finset.sum_congr rfl ?_
    intro x _
    simp only [z, Fintype.prod_ite_zero]
    by_cases h : ∀ i, a i = none ∨ a i = some (x i) <;> simp only [h, ite_false]
  · refine Finset.prod_congr rfl ?_
    intro i _
    cases h : a i with
    | none => simp [z,h]
    | some y => simp [z,h]

theorem dual_bound {k : ℕ} {q : Fin k → ℕ}
    (d g : (i : Fin k) → Fin (q i) → ℝ)
    (w : ((i : Fin k) → Option (Fin (q i))) → ℝ)
    (hw : ∀ a, 0 ≤ w a)
    (hex : ∀ x : (i : Fin k) → Fin (q i), (∏ i, g i (x i)) =
      (∑ a, if ∀ i, a i = none ∨ a i = some (x i) then w a else 0))
    (hb : ∀ a, 0 < w a →
      (∏ i, (if a i = none then (∑ y, d i y) else (a i).elim 0 (d i))) ≤ 1) :
    (∏ i, (∑ y, d i y * g i y)) ≤ ∑ a, w a := by
  classical
  rw [Fintype.prod_sum (fun i y => d i y * g i y)]
  simp_rw [Finset.prod_mul_distrib, hex, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum ?_
  intro a _
  have he : (∑ x : (i : Fin k) → Fin (q i), (∏ i, d i (x i)) *
      (if ∀ i, a i = none ∨ a i = some (x i) then w a else 0)) =
      (∏ i, (if a i = none then (∑ y, d i y) else (a i).elim 0 (d i))) * w a := by
    rw [← dual_sum d a, Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro x _
    split <;> simp
  rw [he]
  rcases (hw a).eq_or_lt with ha|ha
  · simp [← ha]
  · exact mul_le_of_le_one_left ha.le (hb a ha)

theorem pair_product {ι : Type} [DecidableEq ι] (s : Finset ι) (u : ι → ℝ)
    (hu : ∀ i ∈ s, u i ≤ 1)
    (hp : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → u i < 0 → u j < 0 → u i*u j ≤ 1) :
    (∏ i ∈ s, u i) ≤ 1 := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hn : ∃ i ∈ s, u i < 0
    · obtain ⟨i, hi, hni⟩ := hn
      rw [← Finset.mul_prod_erase s u hi]
      by_cases hm : ∃ j ∈ s.erase i, u j < 0
      · obtain ⟨j, hj, hnj⟩ := hm
        rw [← Finset.mul_prod_erase (s.erase i) u hj, ← mul_assoc]
        have hsub : (s.erase i).erase j ⊂ s :=
          (Finset.erase_ssubset hj).trans (Finset.erase_ssubset hi)
        have hrest := ih _ hsub (fun a ha => hu a (hsub.1 ha))
          (fun a ha b hb => hp a (hsub.1 ha) b (hsub.1 hb))
        have hpair := hp i hi j (Finset.mem_erase.mp hj).2
          (Ne.symm (Finset.mem_erase.mp hj).1) hni hnj
        exact le_trans (mul_le_of_le_one_right (mul_nonneg_of_nonpos_of_nonpos
          hni.le hnj.le) hrest) hpair
      · have hrest : 0 ≤ ∏ j ∈ s.erase i, u j :=
          Finset.prod_nonneg fun j hj => le_of_not_gt fun h => hm ⟨j, hj, h⟩
        exact (mul_nonpos_of_nonpos_of_nonneg hni.le hrest).trans zero_le_one
    · exact Finset.prod_le_one₀ (fun i hi => le_of_not_gt fun h => hn ⟨i, hi, h⟩) hu

theorem free_min_pos {k : ℕ} {q : Fin k → ℕ}
    {f : (i : Fin k) → Fin (q i) → ℝ} {m : Fin k → ℝ}
    (hf : ∀ i, good (f i) (m i)) {S : Finset (Fin k)}
    {w : ((i : Fin k) → Option (Fin (q i))) → ℝ}
    (hw : ∀ a, 0 ≤ w a)
    (hex : ∀ x : (i : Fin k) → Fin (q i), (∏ i ∈ S, f i (x i)) =
      (∑ a, if ∀ i, a i = none ∨ a i = some (x i) then w a else 0))
    {a : (i : Fin k) → Option (Fin (q i))} (ha : 0 < w a)
    (i : Fin k) (hi : i ∈ S) (hfrees : a i = none) : 0 < m i := by
  classical
  have hmin : ∀ j, ∃ z, f j z = m j := fun j => (hf j).2.2.2.1
  choose z hz using hmin
  let x := fun j => (a j).getD (z j)
  have hx : ∀ j, a j = none ∨ a j = some (x j) := by
    intro j
    cases h : a j <;> simp [x,h]
  have hpos : 0 < ∏ j ∈ S, f j (x j) := by
    rw [hex x]
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum ?_ (Finset.mem_univ a))
    · simpa only [ite_eq_left hx] using ha
    · intro b _
      split
      · exact hw b
      · exact le_rfl
  have hn := (hf i).2.1 (z i)
  rw [hz i] at hn
  exact hn.lt_of_ne fun h => hpos.ne' (Finset.prod_eq_zero hi (by simp [x,hfrees,hz,h.symm]))

def dual {n : ℕ} (f : Fin n → ℝ) (m : ℝ) (x : Fin n) : ℝ :=
  if m < f x then 1 else if m = 0 then 0
  else (1-(high f m:ℝ))/((n:ℝ) - high f m)

section
variable {n : ℕ} {f : Fin n → ℝ} {m : ℝ}

theorem high_lt (h : good f m) : high f m < n := by
  obtain ⟨a, ha⟩ := h.2.2.2.1
  have hs : (Finset.univ.filter fun x => m < f x) ⊂ Finset.univ := by
    refine ⟨Finset.filter_subset _ _, fun he => ?_⟩
    have hh := (Finset.mem_filter.mp (he (Finset.mem_univ a))).2
    exact (lt_irrefl m) (ha ▸ hh)
  simpa only [high, Finset.card_univ, Fintype.card_fin] using Finset.card_lt_card hs

theorem dual_total (h : good f m) (hp : 0 < m) : (∑ x, dual f m x) = 1 := by
  let d : ℝ := (1 - (high f m : ℝ)) / ((n : ℝ) - high f m)
  have he (x : Fin n) : dual f m x = (if m < f x then 1-d else 0) + d := by
    by_cases hx : m < f x <;> simp [dual, hx, hp.ne', d]
  simp_rw [he]
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
  change (high f m : ℝ) * (1-d) + (n:ℝ)*d = 1
  have hden : 0 < (n : ℝ) - high f m := sub_pos.mpr (by exact_mod_cast high_lt h)
  have heq : d * ((n:ℝ) - high f m) = 1 - (high f m:ℝ) := div_mul_cancel₀ _ hden.ne'
  linarith only [heq]

theorem dual_eval (h : good f m) : (∑ x, dual f m x * f x) = cost f m := by
  have he (x : Fin n) : dual f m x * f x = dual f m x * m + (f x - m) := by
    by_cases hx : m < f x
    · simp [dual, hx]
    · have heq := le_antisymm (le_of_not_gt hx) (h.2.2.2.2 (Set.mem_range_self x))
      rw [heq, sub_self, add_zero]
  simp_rw [he]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, cost]
  obtain ⟨a, ha⟩ := h.2.2.2.1
  have hm : 0 ≤ m := ha ▸ h.2.1 a
  rcases hm.eq_or_lt with heq | hp
  · simp [← heq]
  · rw [dual_total h hp, one_mul]

theorem dual_le (h : good f m) (x : Fin n) : dual f m x ≤ 1 := by
  unfold dual
  split
  · exact le_rfl
  split
  · exact zero_le_one
  have hden : 0 < (n : ℝ) - high f m := sub_pos.mpr (by exact_mod_cast high_lt h)
  have hn : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h.1
  exact (div_le_iff₀ hden).mpr (by linarith only [hn])

theorem dual_neg (h : good f m) (x : Fin n) (hx : dual f m x < 0) :
    0 < m ∧ dual f m x = - ((↑(high f m-1 : ℕ):ℝ) / ↑(n-high f m : ℕ)) := by
  have hlt := high_lt h
  have hden : 0 < (n : ℝ) - high f m := sub_pos.mpr (by exact_mod_cast hlt)
  unfold dual at hx ⊢
  split at hx
  · exact (not_lt_of_ge zero_le_one hx).elim
  next hh =>
    split at hx
    · exact (lt_irrefl _ hx).elim
    next hn =>
      obtain ⟨a, ha⟩ := h.2.2.2.1
      have hm : 0 ≤ m := ha ▸ h.2.1 a
      have hpos : (1:ℝ) < high f m := by
        by_contra! hc
        exact (not_lt_of_ge (div_nonneg (sub_nonneg.mpr hc) hden.le) hx)
      have hs : 1 ≤ high f m := by exact_mod_cast hpos.le
      refine ⟨lt_of_le_of_ne hm (Ne.symm hn), ?_⟩
      rw [ite_eq_right hh, ite_eq_right hn, Nat.cast_sub hs, Nat.cast_sub hlt.le, Nat.cast_one,
        ← neg_div, neg_sub]
end

theorem lower {k : ℕ} {q : Fin k → ℕ}
    {f : (i : Fin k) → Fin (q i) → ℝ} {m : Fin k → ℝ}
    (hf : ∀ i, good (f i) (m i))
    (hp : ∀ i j, i ≠ j → 0 < m i → 0 < m j →
      (high (f i) (m i) - 1)*(high (f j) (m j) - 1) ≤
      (q i - high (f i) (m i))*(q j - high (f j) (m j)))
    {v : ℝ} (hv : v ∈ prices f univ) : (∏ i, cost (f i) (m i)) ≤ v := by
  classical
  obtain ⟨w,hw,rfl,hrep⟩ := hv
  let d := fun i => dual (f i) (m i)
  have hd : (∏ i, cost (f i) (m i)) = ∏ i, (∑ y, d i y * f i y) :=
    Finset.prod_congr rfl fun i _ => (dual_eval (hf i)).symm
  rw [hd]
  refine dual_bound d f w hw hrep ?_
  intro a ha
  let u := fun i => if a i = none then (∑ y, d i y) else (a i).elim 0 (d i)
  have hu : ∀ i, u i = 1 ∨ ∃ x, u i = dual (f i) (m i) x := by
    intro i
    cases h : a i with
    | none =>
      left
      have hm := free_min_pos hf (S := univ) hw hrep ha i (mem_univ i) h
      simpa only [u, h, ite_true, d] using dual_total (hf i) hm
    | some x =>
      right
      exact ⟨x, by simp [u,h,d]⟩
  have hle : ∀ i, u i ≤ 1 := by
    intro i
    rcases hu i with hi | ⟨x,hx⟩
    · exact hi.le
    · exact hx.le.trans (dual_le (hf i) x)
  have hneg : ∀ i, u i < 0 →
      0 < m i ∧ u i = - ((↑(high (f i) (m i)-1 : ℕ):ℝ) / ↑(q i-high (f i) (m i) : ℕ)) := by
    intro i hi
    rcases hu i with e | ⟨x,hx⟩
    · linarith only [hi,e]
    · rw [hx] at hi ⊢
      exact dual_neg (hf i) x hi
  refine pair_product univ u (fun i _ => hle i) ?_
  intro i _ j _ hij hi hj
  obtain ⟨hmi,ei⟩ := hneg i hi
  obtain ⟨hmj,ej⟩ := hneg j hj
  have hi' : (0:ℝ) < ↑(q i-high (f i) (m i) : ℕ) :=
    Nat.cast_pos.mpr (Nat.sub_pos_of_lt (high_lt (hf i)))
  have hj' : (0:ℝ) < ↑(q j-high (f j) (m j) : ℕ) :=
    Nat.cast_pos.mpr (Nat.sub_pos_of_lt (high_lt (hf j)))
  rw [ei, ej, neg_mul_neg, div_mul_div_comm, div_le_iff₀ (mul_pos hi' hj'), one_mul]
  exact_mod_cast hp i j hij hmi hmj

theorem minimum_exists {k : ℕ} {q : Fin k → ℕ}
    (f : (i : Fin k) → Fin (q i) → ℝ) (S : Finset (Fin k))
    (hne : (prices f S).Nonempty) : ∃ v, IsLeast (prices f S) v := by
  classical
  obtain ⟨v, w, hw, hv, hrep⟩ := hne
  let U := (i : Fin k) → Option (Fin (q i))
  let X := (i : Fin k) → Fin (q i)
  let C : Set (U → ℝ) := Set.univ.pi (fun _ => Set.Icc 0 v)
  let D : Set (U → ℝ) := {t | ∀ x : X, (∏ i ∈ S, f i (x i)) =
      ∑ a : U, if ∀ i, a i = none ∨ a i = some (x i) then t a else 0}
  let F := fun t : U → ℝ => ∑ a, t a
  have hbox (t : U → ℝ) (ht : ∀ a, 0 ≤ t a) (htv : F t ≤ v) : t ∈ C := by
    intro a _
    exact ⟨ht a, (Finset.single_le_sum (fun i _ => ht i) (Finset.mem_univ a)).trans htv⟩
  have hwv : F w = v := hv.symm
  have hwmem : w ∈ C ∩ D := ⟨hbox w hw hwv.le, hrep⟩
  have hc : IsCompact C := isCompact_univ_pi (fun _ => isCompact_Icc)
  have hd : IsClosed D := by
    unfold D
    rw [Set.ofPred_forall]
    apply isClosed_iInter
    intro x
    apply isClosed_eq continuous_const
    apply continuous_finsetSum
    intro a _
    by_cases h : ∀ i, a i = none ∨ a i = some (x i)
    · simp only [ite_eq_left h]
      exact continuous_apply a
    · simp only [ite_eq_right h]
      exact continuous_const
  have hF : Continuous F := continuous_finsetSum _ (fun i _ => continuous_apply i)
  obtain ⟨u, hu, hmin⟩ := (hc.inter_right hd).exists_isMinOn ⟨w, hwmem⟩ hF.continuousOn
  refine ⟨F u, ⟨u, fun a => (hu.1 a (Set.mem_univ a)).1, rfl, hu.2⟩, ?_⟩
  rintro z ⟨t, ht, rfl, htD⟩
  rcases le_total (F t) v with h | h
  · exact hmin (show t ∈ C ∩ D from ⟨hbox t ht h, htD⟩)
  · exact (hmin hwmem).trans (hwv.le.trans h)

theorem improve {A : Type} [Fintype A] [Nonempty A] (w l r : A → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hz : ∀ a, w a = 0 → r a ≤ l a)
    (hlt : (∑ a, l a) < ∑ a, r a) :
    ∃ ε : ℝ, 0 < ε ∧ (∀ a, 0 ≤ w a + ε*(l a-r a)) ∧
      (∑ a, (w a + ε*(l a-r a))) < (∑ a, w a) := by
  classical
  let e := fun a => if l a < r a then w a/(r a-l a) else 1
  have he : ∀ a, 0 < e a := by
    intro a
    unfold e
    split
    next h =>
      have hw' := (hw a).lt_of_ne (fun h0 => h.not_ge (hz a h0.symm))
      exact div_pos hw' (sub_pos.mpr h)
    next => exact zero_lt_one
  obtain ⟨x, _, hmin⟩ := Finset.exists_min_image univ e univ_nonempty
  refine ⟨e x, he x, ?_, ?_⟩
  · intro a
    rcases lt_or_ge (l a) (r a) with h | h
    · have hx : e x ≤ w a/(r a-l a) := by
        simpa only [e, ite_eq_left h] using hmin a (mem_univ a)
      have hle := (le_div_iff₀ (sub_pos.mpr h)).mp hx
      linarith
    · exact add_nonneg (hw a) (mul_nonneg (he x).le (sub_nonneg.mpr h))
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
    exact add_lt_of_neg_right _ (mul_neg_of_pos_of_neg (he x) (sub_neg.mpr hlt))

def alt {n : ℕ} (f : Fin n → ℝ) (m : ℝ) (b : Bool) : Option (Fin n) → ℝ
  | none => if b then 0 else 1
  | some x => if m < f x then (if b then 0 else -1) else (if b then 1 else 0)

theorem alt_total {n : ℕ} (f : Fin n → ℝ) (m : ℝ) (b : Bool) :
    (∑ a, alt f m b a) = (if b then (n:ℝ) - high f m else 1 - (high f m:ℝ)) := by
  rw [Fintype.sum_option]
  have he : ∀ x, alt f m b (some x) =
      (if b then (1:ℝ) else 0) - (if m < f x then 1 else 0) := by
    intro x
    cases b <;> by_cases h : m < f x <;> simp [alt, h]
  simp only [he, Finset.sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, Finset.sum_boole]
  cases b <;> simp [alt, high, sub_eq_add_neg]

theorem alt_same {n : ℕ} (f : Fin n → ℝ) (m : ℝ) (x : Fin n) :
    alt f m true none + alt f m true (some x) =
      alt f m false none + alt f m false (some x) := by
  by_cases h : m < f x <;> simp [alt, h]

theorem alt_nn {n : ℕ} (f : Fin n → ℝ) (m : ℝ) (a : Option (Fin n)) :
    0 ≤ alt f m true a := by
  cases a with
  | none => simp [alt]
  | some x => by_cases h : m < f x <;> simp [alt, h]

theorem alt_zero {n : ℕ} {f : Fin n → ℝ} {m : ℝ} (hm : 0 < m)
    (a : Option (Fin n)) (ha : rate f m a = 0) : alt f m false a = 0 := by
  cases a with
  | none => exact (hm.ne' ha).elim
  | some x =>
    have hx : f x = m := sub_eq_zero.mp ha
    simp [alt, hx]

theorem rate_nonneg {n : ℕ} {f : Fin n → ℝ} {m : ℝ} (h : good f m)
    (a : Option (Fin n)) : 0 ≤ rate f m a := by
  cases a with
  | none =>
    obtain ⟨x,hx⟩ := h.2.2.2.1
    exact hx ▸ h.2.1 x
  | some x => exact sub_nonneg.mpr (h.2.2.2.2 (Set.mem_range_self x))

theorem rate_total {n : ℕ} (f : Fin n → ℝ) (m : ℝ) :
    (∑ a, rate f m a) = cost f m := by
  rw [Fintype.sum_option]
  rfl

theorem cost_pos {n : ℕ} {f : Fin n → ℝ} {m : ℝ} (h : good f m) :
    0 < cost f m := by
  obtain ⟨x,hx⟩ := h.2.2.1
  have hle : f x - m ≤ ∑ y, (f y - m) :=
    single_le_sum (f := fun y => f y - m) (fun y _ => rate_nonneg h (some y)) (mem_univ x)
  unfold cost
  linarith

theorem canonical {k : ℕ} {q : Fin k → ℕ}
    {f : (i : Fin k) → Fin (q i) → ℝ} {m : Fin k → ℝ}
    (hf : ∀ i, good (f i) (m i)) :
    (∏ i, cost (f i) (m i)) ∈ prices f univ := by
  refine ⟨fun a => ∏ i, rate (f i) (m i) (a i),
    fun a => prod_nonneg fun i _ => rate_nonneg (hf i) (a i), ?_, ?_⟩
  · rw [tensor_sum (E := fun i => Option (Fin (q i))) (fun i => rate (f i) (m i))]
    simp only [rate_total]
  · intro x
    rw [cylinder_sum (q := q) (fun i => rate (f i) (m i))]
    exact prod_congr rfl (fun i _ => by simp [rate])

theorem counts_lt {n p s t : ℕ} (hs : s ≤ n) (ht : t ≤ p)
    (h : (n-s)*(p-t) < (s-1)*(t-1)) :
    ((n:ℝ) - s)*((p:ℝ) - t) < (1 - (s:ℝ))*(1 - (t:ℝ)) := by
  have h₁ : 1 ≤ s := by
    by_contra! hh
    rw [Nat.sub_eq_zero_of_le hh.le, zero_mul] at h
    exact Nat.not_lt_zero _ h
  have h₂ : 1 ≤ t := by
    by_contra! hh
    rw [Nat.sub_eq_zero_of_le hh.le, mul_zero] at h
    exact Nat.not_lt_zero _ h
  have h' : (((n-s)*(p-t) : ℕ) : ℝ) < (((s-1)*(t-1) : ℕ) : ℝ) := by
    exact_mod_cast h
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hs, Nat.cast_sub ht, Nat.cast_sub h₁,
    Nat.cast_sub h₂, Nat.cast_one] at h'
  rw [show (1 - (s:ℝ))*(1 - (t:ℝ)) = ((s:ℝ)-1)*((t:ℝ)-1) by ring]
  exact h'

theorem total_lt {k : ℕ} (p r c : Fin k → ℝ) (i j : Fin k) (hne : i ≠ j)
    (hp : p i * p j < r i * r j) (hc : ∀ a, 0 < c a)
    (ho : ∀ a, a ≠ i → a ≠ j → p a = c a ∧ r a = c a) :
    (∏ a, p a) < ∏ a, r a := by
  have hj : j ∈ (univ.erase i) := mem_erase.mpr ⟨hne.symm, mem_univ j⟩
  rw [← mul_prod_erase _ p (mem_univ i), ← mul_prod_erase _ r (mem_univ i),
    ← mul_prod_erase _ p hj, ← mul_prod_erase _ r hj, ← mul_assoc, ← mul_assoc]
  have eqs (a) (ha : a ∈ (univ.erase i).erase j) :=
    ho a (mem_erase.mp (mem_erase.mp ha).2).1 (mem_erase.mp ha).1
  rw [prod_congr (s₁ := (univ.erase i).erase j) rfl (fun a ha => (eqs a ha).1),
      prod_congr (s₁ := (univ.erase i).erase j) rfl (fun a ha => (eqs a ha).2)]
  exact mul_lt_mul_of_pos_right hp (prod_pos fun a _ => hc a)

theorem perturb_eq {A : Type} [Fintype A] (w l r : A → ℝ) (ε : ℝ)
    (p : A → Prop) [DecidablePred p]
    (h : (∑ a, if p a then l a else 0) = ∑ a, if p a then r a else 0) :
    (∑ a, if p a then w a + ε*(l a - r a) else 0) =
      (∑ a, if p a then w a else 0) := by
  simp only [← sum_filter] at h ⊢
  rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, h, sub_self, mul_zero, add_zero]

set_option maxHeartbeats 1200000 in
theorem full {k : ℕ} {q : Fin k → ℕ}
    {f : (i : Fin k) → Fin (q i) → ℝ} {m : Fin k → ℝ}
    (hf : ∀ i, good (f i) (m i)) :
    (∏ i, cost (f i) (m i)) ∈ prices f univ ∧
    (IsLeast (prices f univ) (∏ i, cost (f i) (m i)) ↔
      (∀ i j, i ≠ j → 0 < m i → 0 < m j →
      (high (f i) (m i) - 1)*(high (f j) (m j) - 1) ≤
      (q i - high (f i) (m i))*(q j - high (f j) (m j)))) := by
  classical
  refine ⟨canonical hf, ?_, fun hp => ⟨canonical hf, fun _ hv => lower hf hp hv⟩⟩
  intro h i j hij hi hj
  by_contra! bad
  let U := (t : Fin k) → Option (Fin (q t))
  let R := fun t => rate (f t) (m t)
  let Z := fun (b : Bool) (t : Fin k) =>
    if t = i ∨ t = j then alt (f t) (m t) b else R t
  let w := fun a : U => ∏ t, R t (a t)
  let z := fun b (a : U) => ∏ t, Z b t (a t)
  have hw (a : U) : 0 ≤ w a := prod_nonneg fun t _ => rate_nonneg (hf t) (a t)
  have hz (a : U) (ha : w a = 0) : z false a ≤ z true a := by
    obtain ⟨t,ht,he⟩ := prod_eq_zero_iff.mp ha
    have hr : Z false t (a t) = 0 := by
      unfold Z
      split
      next ht' =>
        have hm : 0 < m t := by rcases ht' with rfl | rfl <;> assumption
        exact alt_zero hm (a t) he
      next => exact he
    have hr' : z false a = 0 := prod_eq_zero ht hr
    rw [hr']
    apply prod_nonneg
    intro u _
    unfold Z
    split
    · exact alt_nn _ _ _
    · exact rate_nonneg (hf u) _
  have hlt : (∑ a, z true a) < (∑ a, z false a) := by
    unfold z
    rw [tensor_sum (E := fun t => Option (Fin (q t))) (Z true),
        tensor_sum (E := fun t => Option (Fin (q t))) (Z false)]
    refine total_lt _ _ (fun t => cost (f t) (m t)) i j hij ?_
      (fun t => cost_pos (hf t)) ?_
    · simp only [Z, or_true, true_or, ite_true, alt_total, Bool.false_eq_true, ite_false]
      exact counts_lt (high_lt (hf i)).le (high_lt (hf j)).le bad
    · intro t hti htj
      simp [Z, hti, htj, R, rate, cost]
  obtain ⟨ε, _, hn, hcheap⟩ := improve w (z true) (z false) hw hz hlt
  have he : (∑ a, w a) = ∏ t, cost (f t) (m t) := by
    unfold w
    rw [tensor_sum (E := fun t => Option (Fin (q t))) R]
    simp only [R, rate_total]
  rw [he] at hcheap
  apply hcheap.not_ge
  apply h.2
  refine ⟨fun a => w a + ε * (z true a - z false a), hn, rfl, ?_⟩
  intro x
  rw [perturb_eq w (z true) (z false) ε
    (fun a => ∀ t, a t = none ∨ a t = some (x t))]
  · unfold w
    rw [cylinder_sum (q := q) R]
    exact prod_congr rfl (fun t _ => by simp [R, rate])
  · unfold z
    rw [cylinder_sum (q := q) (Z true), cylinder_sum (q := q) (Z false)]
    apply prod_congr rfl
    intro t _
    by_cases ht : t = i ∨ t = j
    · simpa only [Z, ite_eq_left ht] using alt_same (f t) (m t) (x t)
    · simp only [Z, ite_eq_right ht]

theorem finish {k : ℕ} {q : Fin k → ℕ} {f : (i : Fin k) → Fin (q i) → ℝ} {m : Fin k → ℝ}
    (hf : ∀ i, good (f i) (m i)) :
    (∀ S, (∃ v, IsLeast (prices f S) v) ∧
      (IsLeast (prices f S) (∏ i ∈ S, cost (f i) (m i)) ↔
        (∀ i ∈ S, ∀ j ∈ S, i ≠ j → 0 < m i → 0 < m j →
          (high (f i) (m i) - 1)*(high (f j) (m j) - 1) ≤
            (q i - high (f i) (m i))*(q j - high (f j) (m j))))) ∧
    (IsLeast (prices f univ) (∏ i, cost (f i) (m i)) ↔
      (∀ i j, i ≠ j → IsLeast (prices f {i,j}) (∏ l ∈ ({i,j} : Finset (Fin k)), cost (f l) (m l)))) := by
  classical
  suffices hh : ∀ S, (∃ v, IsLeast (prices f S) v) ∧
      (IsLeast (prices f S) (∏ i ∈ S, cost (f i) (m i)) ↔
        (∀ i ∈ S, ∀ j ∈ S, i ≠ j → 0 < m i → 0 < m j →
          (high (f i) (m i) - 1)*(high (f j) (m j) - 1) ≤
            (q i - high (f i) (m i))*(q j - high (f j) (m j)))) by
    refine ⟨hh, ?_⟩
    rw [(hh univ).2]
    constructor
    · intro h i j _
      exact (hh {i,j}).2.mpr fun a _ b _ => h a (mem_univ _) b (mem_univ _)
    · intro h i _ j _ hij
      exact (hh {i,j}).2.mp (h i j hij) i (by simp) j (by simp) hij
  intro S
  let g := fun i (x : Fin (q i)) => if i ∈ S then f i x else (1 : ℝ)
  let b := fun i => if i ∈ S then m i else (1 : ℝ)
  have hg : ∀ i, good (g i) (b i) := by
    intro i
    by_cases hi : i ∈ S
    · simpa [g, b, hi] using hf i
    · obtain ⟨x, _⟩ := (hf i).2.2.1
      simp only [g, b, ite_eq_right hi]
      refine ⟨(hf i).1, fun _ => zero_le_one, ⟨x, zero_lt_one⟩, ⟨x,rfl⟩, ?_⟩
      rintro _ ⟨_,rfl⟩
      exact le_rfl
  have hp : prices g univ = prices f S := by
    have he (x : (i : Fin k) → Fin (q i)) : (∏ i, g i (x i)) = ∏ i ∈ S, f i (x i) := by
      rw [← Finset.prod_subset (Finset.subset_univ S) (f := fun i => g i (x i))
        (fun i _ hi => by simp [g, hi])]
      exact Finset.prod_congr rfl fun i hi => by simp [g,hi]
    simp only [prices, he]
  have hc : (∏ i, cost (g i) (b i)) = ∏ i ∈ S, cost (f i) (m i) := by
    rw [← Finset.prod_subset (Finset.subset_univ S) (f := fun i => cost (g i) (b i))
      (fun i _ hi => by simp [g, b, cost, hi])]
    exact Finset.prod_congr rfl fun i hi => by simp [g,b,hi]
  have hu := full hg
  rw [hp, hc] at hu
  refine ⟨minimum_exists f S ⟨_,hu.1⟩, hu.2.trans ?_⟩
  constructor
  · intro h i hi j hj hij
    simpa [g,b,hi,hj] using h i j hij
  · intro h i j hij
    by_cases hi : i ∈ S
    · by_cases hj : j ∈ S
      · simpa [g,b,hi,hj] using h i hi j hj hij
      · simp [g,b,hj,high]
    · simp [g,b,hi,high]

end Cyl
end

theorem Conjectures.TwinPrimes.WhenMinimumCostNonnegativeCylinderExpansionsMultiply : (by
  classical
  exact
    ∀ (k : ℕ) (q : Fin k → ℕ) (f : (i : Fin k) → Fin (q i) → ℝ) (m : Fin k → ℝ),
    2 ≤ k → (∀ i, 0 < q i ∧ (∀ x, 0 ≤ f i x) ∧ (∃ x, 0 < f i x) ∧ IsLeast (Set.range (f i)) (m i)) →
    let cost := fun i => m i + ∑ x, (f i x-m i)
    let s := fun i => (Finset.univ.filter fun x => m i < f i x).card
    let prices := fun S : Finset (Fin k) => {v : ℝ |
     ∃ w : ((i : Fin k) → Option (Fin (q i))) → ℝ, (∀ a, 0 ≤ w a) ∧
     v=(∑ a, w a) ∧ ∀ x : (i : Fin k) → Fin (q i), (∏ i ∈ S, f i (x i))=
     (∑ a, if ∀ i, a i=none ∨ a i=some (x i) then w a else 0)}
    let tight := fun S => IsLeast (prices S) (∏ i ∈ S, cost i)
    (∀ S, (∃ v, IsLeast (prices S) v) ∧
     (tight S ↔ (∀ i ∈ S, ∀ j ∈ S, i ≠ j → 0 < m i → 0 < m j →
     (s i-1)*(s j-1) ≤ (q i-s i)*(q j-s j)))) ∧
    (tight Finset.univ ↔ (∀ i j, i ≠ j → tight {i,j}))) := by
  classical
  intro k q f m _ hf
  exact Cyl.finish (f := f) (m := m) hf
