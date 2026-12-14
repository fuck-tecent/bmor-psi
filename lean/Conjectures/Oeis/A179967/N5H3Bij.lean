import Conjectures.Oeis.A179967.Core
import Conjectures.Oeis.A179967.Reductions
import Conjectures.Oeis.A179967.EulerClosure
import Conjectures.Oeis.A179967.DirPrefixDP

noncomputable section

namespace A179967Key9Lite


open A179967EulerClosure
open A179967DirPrefixDP

theorem multiset_sum_map_eq_sum_univ {β : Type*} [Fintype β] [DecidableEq β]
    (M : Multiset β) (h : β → ℕ) : (M.map h).sum = ∑ x : β, M.count x * h x := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih]
    have hsplit : ∑ x : β, (a ::ₘ s).count x * h x =
        ∑ x : β, ((if x = a then 1 else 0) * h x + s.count x * h x) :=
      Finset.sum_congr rfl fun x _ => by rw [Multiset.count_cons, Nat.add_mul, Nat.add_comm]
    rw [hsplit, Finset.sum_add_distrib]; congr 1
    have hite : (∑ x : β, (if x = a then 1 else 0) * h x) = ∑ x : β, if x = a then h x else 0 :=
      Finset.sum_congr rfl fun x _ => by by_cases hx : x = a <;> simp [hx]
    rw [hite, Finset.sum_ite_eq']; simp

theorem count_map_eq_sum_univ {β γ : Type*} [Fintype β] [DecidableEq β] [DecidableEq γ]
    (M : Multiset β) (f : β → γ) (y : γ) :
    (M.map f).count y = ∑ x : β, if f x = y then M.count x else 0 := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.count_cons, ih]
    have hsplit : (∑ x : β, if f x = y then (a ::ₘ s).count x else 0) =
        (∑ x : β, if f x = y then (if x = a then 1 else 0) else 0) +
        (∑ x : β, if f x = y then s.count x else 0) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by
        rw [Multiset.count_cons]
        by_cases hfx : f x = y <;> simp [hfx]
        by_cases hxa : x = a <;> simp [hxa, Nat.add_comm]
    rw [hsplit, Nat.add_comm]; congr 1
    have hite : (∑ x : β, if f x = y then (if x = a then 1 else 0) else 0) =
        ∑ x : β, if x = a then (if f x = y then 1 else 0) else 0 :=
      Finset.sum_congr rfl fun x _ => by by_cases hxa : x = a <;> by_cases hfx : f x = y <;> simp [hxa, hfx]
    rw [hite, Finset.sum_ite_eq']; simp [eq_comm]

noncomputable def infoC (a : Fin 3) : Bool × Fin 3 := (a == 0, a)
noncomputable def infoV (a : Fin 3) : Bool × Fin 3 := (a == 2, a)
noncomputable def infoU (a : Fin 3) : Bool × Fin 3 := (false, a)

noncomputable def ofKey9 (k : ℕ) : Multiset (Fin 3 × Fin 3) :=
  Multiset.replicate (k % 8) (0, 0) + Multiset.replicate ((k / 8) % 8) (0, 1) +
  Multiset.replicate ((k / 64) % 8) (0, 2) + Multiset.replicate ((k / 512) % 8) (1, 0) +
  Multiset.replicate ((k / 4096) % 8) (1, 1) + Multiset.replicate ((k / 32768) % 8) (1, 2) +
  Multiset.replicate ((k / 262144) % 8) (2, 0) + Multiset.replicate ((k / 2097152) % 8) (2, 1) +
  Multiset.replicate ((k / 16777216) % 8) (2, 2)

noncomputable def pack9M (M : Multiset (Fin 3 × Fin 3)) : ℕ :=
  M.count (0, 0) + 8 * M.count (0, 1) + 64 * M.count (0, 2) +
  512 * M.count (1, 0) + 4096 * M.count (1, 1) + 32768 * M.count (1, 2) +
  262144 * M.count (2, 0) + 2097152 * M.count (2, 1) + 16777216 * M.count (2, 2)

noncomputable def idx9 (p : Fin 3 × Fin 3) : ℕ := 3 * p.1.val + p.2.val

theorem ofKey9_count (k : ℕ) (p : Fin 3 × Fin 3) : (ofKey9 k).count p = (k / 8 ^ idx9 p) % 8 := by
  rcases p with ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> simp [idx9, ofKey9, Multiset.count_replicate]

theorem pack9M_ofKey9 {k : ℕ} (hk : k < 134217728) : pack9M (ofKey9 k) = k := by
  unfold pack9M
  simp only [ofKey9_count, idx9, Fin.val_zero, Fin.val_one, Fin.val_two]
  omega

theorem ofKey9_pack9M {M : Multiset (Fin 3 × Fin 3)} (h : ∀ p, M.count p < 8) :
    ofKey9 (pack9M M) = M := by
  have h00 := h (0, 0); have h01 := h (0, 1); have h02 := h (0, 2)
  have h10 := h (1, 0); have h11 := h (1, 1); have h12 := h (1, 2)
  have h20 := h (2, 0); have h21 := h (2, 1); have h22 := h (2, 2)
  rw [Multiset.ext]; rintro ⟨a, b⟩
  rw [ofKey9_count]; unfold idx9 pack9M
  fin_cases a <;> fin_cases b <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega

theorem pack9M_lt {M : Multiset (Fin 3 × Fin 3)} (h : ∀ p, M.count p < 8) : pack9M M < 134217728 := by
  have := h (0, 0); have := h (0, 1); have := h (0, 2); have := h (1, 0); have := h (1, 1)
  have := h (1, 2); have := h (2, 0); have := h (2, 1); have := h (2, 2); unfold pack9M; omega

theorem rawTransitions_fin3_count (act nw : Fin 3) (M M' : Multiset (Fin 3 × Fin 3)) :
    (rawTransitions (fun a => (a == act, a)) (fun a => (a == act, a)) nw nw M).count M' =
      (if (nw, nw) ::ₘ M = M' then 1 else 0) +
      (∑ x : Fin 3 × Fin 3, if (x.1, nw) ::ₘ M.erase x = M' then (if x.2 = act then M.count x else 0) else 0) +
      (∑ x : Fin 3 × Fin 3, if (nw, x.2) ::ₘ M.erase x = M' then (if x.1 = act then M.count x else 0) else 0) +
      (∑ x : Fin 3 × Fin 3, ∑ y : Fin 3 × Fin 3,
        if x.2 = act ∧ y.1 = act ∧ (x.1, y.2) ::ₘ (M.erase x).erase y = M' then
          M.count x * (if y = x then M.count x - 1 else M.count y) else 0) := by
  unfold rawTransitions
  have hrem : (fun p : Fin 3 × Fin 3 => (p.1, p.2)) = id := rfl
  simp only [hrem, Multiset.map_id, Multiset.count_add]
  rw [multisetSelectOne_eq_map, multisetSelectTwo_eq_bind]
  have h1 : ({(nw, nw) ::ₘ M} : Multiset (Multiset (Fin 3 × Fin 3))).count M' =
      if (nw, nw) ::ₘ M = M' then 1 else 0 := by
    rw [Multiset.count_singleton]; by_cases h : (nw, nw) ::ₘ M = M' <;> simp [h, Ne.symm]
  have h2 : (((M.map (fun x => (x, M.erase x))).filter (fun p => (p.1.2 == act) = true)).map
      (fun p => (p.1.1, nw) ::ₘ p.2)).count M' =
      ∑ x : Fin 3 × Fin 3, if (x.1, nw) ::ₘ M.erase x = M' then (if x.2 = act then M.count x else 0) else 0 := by
    have hf : ((M.map (fun x => (x, M.erase x))).filter (fun p => (p.1.2 == act) = true)).map
        (fun p => (p.1.1, nw) ::ₘ p.2) = (M.filter (fun x => x.2 = act)).map (fun x => (x.1, nw) ::ₘ M.erase x) := by
      rw [Multiset.filter_map, Multiset.map_map]; congr 1
    rw [hf, count_map_eq_sum_univ]
    exact Finset.sum_congr rfl fun x _ => by rw [Multiset.count_filter]
  have h3 : (((M.map (fun x => (x, M.erase x))).filter (fun p => (p.1.1 == act) = true)).map
      (fun p => (nw, p.1.2) ::ₘ p.2)).count M' =
      ∑ x : Fin 3 × Fin 3, if (nw, x.2) ::ₘ M.erase x = M' then (if x.1 = act then M.count x else 0) else 0 := by
    have hf : ((M.map (fun x => (x, M.erase x))).filter (fun p => (p.1.1 == act) = true)).map
        (fun p => (nw, p.1.2) ::ₘ p.2) = (M.filter (fun x => x.1 = act)).map (fun x => (nw, x.2) ::ₘ M.erase x) := by
      rw [Multiset.filter_map, Multiset.map_map]; congr 1
    rw [hf, count_map_eq_sum_univ]
    exact Finset.sum_congr rfl fun x _ => by rw [Multiset.count_filter]
  have h4 : ((((M.bind (fun x => (M.erase x).map (fun y => (x, y, (M.erase x).erase y)))).filter
      (fun p => (p.1.2 == act) = true ∧ (p.2.1.1 == act) = true)).map
      (fun p => (p.1.1, p.2.1.2) ::ₘ p.2.2)).count M') =
      ∑ x : Fin 3 × Fin 3, ∑ y : Fin 3 × Fin 3,
        if x.2 = act ∧ y.1 = act ∧ (x.1, y.2) ::ₘ (M.erase x).erase y = M' then
          M.count x * (if y = x then M.count x - 1 else M.count y) else 0 := by
    rw [Multiset.filter_bind, Multiset.map_bind, Multiset.count_bind, multiset_sum_map_eq_sum_univ]
    apply Finset.sum_congr rfl; intro x _
    rw [Multiset.filter_map, Multiset.map_map, count_map_eq_sum_univ, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro y _
    simp only [Function.comp_def, beq_iff_eq]
    by_cases hcond : x.2 = act ∧ y.1 = act
    · by_cases hm : (x.1, y.2) ::ₘ (M.erase x).erase y = M'
      · simp only [hcond, hm, and_self, ↓reduceIte, Multiset.count_filter]; congr 1
        by_cases hyx : y = x
        · subst hyx; simp [Multiset.count_erase_self]
        · simp [hyx, Multiset.count_erase_of_ne hyx]
      · simp [hcond, hm]
    · simp only [hcond, ↓reduceIte, Multiset.count_filter]
      by_cases hm : (x.1, y.2) ::ₘ (M.erase x).erase y = M'
      · simp [hm, hcond]
      · simp [hm]
  rw [h1, h2, h3, h4]

noncomputable def multisetToState8 (extraUV : ℕ) (M : Multiset (Fin 3 × Fin 3)) : State8 where
  uu := M.count (0, 0); uv := M.count (0, 1) + extraUV; vu := M.count (1, 0); vv := M.count (1, 1)
  su := M.count (2, 0); ut := M.count (0, 2); sv := M.count (2, 1); vt := M.count (1, 2)


end A179967Key9Lite

namespace A179967N5H3


open A179967EulerClosure
open A179967CutList
open A179967DirPrefixDP
open A179967Key9Lite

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

noncomputable def IsKUV19 (u v : Fin 19) : Prop := (u.val < 6 ∧ 13 ≤ v.val) ∨ (13 ≤ u.val ∧ v.val < 6)
instance (u v : Fin 19) : Decidable (IsKUV19 u v) := by unfold IsKUV19; infer_instance

noncomputable def emb17 (x : Fin 17) : Fin 19 :=
  if x.val < 6 then ⟨x.val, by omega⟩ else if x.val < 11 then ⟨x.val + 1, by omega⟩ else ⟨x.val + 2, by omega⟩

theorem emb17_inj : Function.Injective emb17 := by
  intro x y hxy; have hv := congrArg Fin.val hxy; unfold emb17 at hv
  apply Fin.ext; split_ifs at hv <;> simp only at hv <;> omega

theorem emb17_ne_6 (x : Fin 17) : emb17 x ≠ (6 : Fin 19) := by
  intro h; have hv := congrArg Fin.val h; unfold emb17 at hv; split_ifs at hv <;> simp only at hv <;> omega

theorem emb17_ne_12 (x : Fin 17) : emb17 x ≠ (12 : Fin 19) := by
  intro h; have hv := congrArg Fin.val h; unfold emb17 at hv; split_ifs at hv <;> simp only at hv <;> omega

theorem emb17_zero : emb17 (0 : Fin 17) = (0 : Fin 19) := rfl

noncomputable def unemb17 (v : Fin 19) : Fin 17 :=
  have hv := v.isLt
  if h1 : v.val < 6 then ⟨v.val, by omega⟩ else if h2 : v.val < 12 then ⟨v.val - 1, by omega⟩ else ⟨v.val - 2, by omega⟩

theorem emb17_unemb17 {v : Fin 19} (h6 : v ≠ (6 : Fin 19)) (h12 : v ≠ (12 : Fin 19)) : emb17 (unemb17 v) = v := by
  have h6v : v.val ≠ 6 := fun h => h6 (Fin.ext h)
  have h12v : v.val ≠ 12 := fun h => h12 (Fin.ext h)
  apply Fin.ext; unfold emb17 unemb17; have hv := v.isLt; split_ifs <;> simp only at * <;> omega

theorem unemb17_emb17 (x : Fin 17) : unemb17 (emb17 x) = x := by revert x; decide

theorem unemb17_zero : unemb17 (0 : Fin 19) = (0 : Fin 17) := rfl

theorem unemb17_ne_zero {v : Fin 19} (h0 : v ≠ (0 : Fin 19)) (h6 : v ≠ (6 : Fin 19)) (h12 : v ≠ (12 : Fin 19)) :
    unemb17 v ≠ (0 : Fin 17) := fun h => h0 (by rw [← emb17_unemb17 h6 h12, h]; rfl)

noncomputable def tailEmb17 (x : Fin 17) : Fin 19 := if x = (0 : Fin 17) then (12 : Fin 19) else emb17 x

noncomputable def adjB2 (u v : Fin 17) : Prop :=
  u ≠ (0 : Fin 17) ∧ Edge5 (emb17 u) (emb17 v) ∧ ¬ IsKUV19 (emb17 u) (emb17 v)
instance (u v : Fin 17) : Decidable (adjB2 u v) := by unfold adjB2; infer_instance

noncomputable def headSigB2 (x : Fin 17) : Fin 3 := if x.val < 6 then 0 else if 11 ≤ x.val then 1 else 2
noncomputable def tailSigB2 (x : Fin 17) : Fin 3 := if x.val = 0 then 1 else if x.val < 6 then 0 else if 11 ≤ x.val then 1 else 2
noncomputable def endTypeOfFin3 : Fin 3 → EndType | ⟨0, _⟩ => .U | ⟨1, _⟩ => .V | ⟨2, _⟩ => .dead
noncomputable def fin3OfEndType : EndType → Fin 3 | .U => 0 | .V => 1 | .dead => 2

theorem endTypeOfFin3_eq_iff (a : Fin 3) (e : EndType) : endTypeOfFin3 a = e ↔ fin3OfEndType e = a := by
  fin_cases a <;> cases e <;> decide

noncomputable def orderB2Fn : Fin 17 → Fin 17
  | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 6 | ⟨3, _⟩ => 11
  | ⟨4, _⟩ => 2 | ⟨5, _⟩ => 7 | ⟨6, _⟩ => 12
  | ⟨7, _⟩ => 3 | ⟨8, _⟩ => 8 | ⟨9, _⟩ => 13
  | ⟨10, _⟩ => 4 | ⟨11, _⟩ => 9 | ⟨12, _⟩ => 14
  | ⟨13, _⟩ => 5 | ⟨14, _⟩ => 10 | ⟨15, _⟩ => 15 | _ => 16

noncomputable def orderB2Inv : Fin 17 → Fin 17
  | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 4 | ⟨3, _⟩ => 7 | ⟨4, _⟩ => 10 | ⟨5, _⟩ => 13
  | ⟨6, _⟩ => 2 | ⟨7, _⟩ => 5 | ⟨8, _⟩ => 8 | ⟨9, _⟩ => 11 | ⟨10, _⟩ => 14
  | ⟨11, _⟩ => 3 | ⟨12, _⟩ => 6 | ⟨13, _⟩ => 9 | ⟨14, _⟩ => 12 | ⟨15, _⟩ => 15 | _ => 16

noncomputable def orderB2 : Equiv.Perm (Fin 17) := ⟨orderB2Fn, orderB2Inv, by decide, by decide⟩

noncomputable def stepInfoB2 : ℕ → Fin 3 → Bool × Fin 3
  | 0 | 1 | 4 | 7 | 10 | 13 => infoU
  | 2 | 5 | 8 | 11 | 14 => infoC
  | _ => infoV

noncomputable def newHeadB2 : ℕ → Fin 3
  | 0 | 1 | 4 | 7 | 10 | 13 => 0
  | 2 | 5 | 8 | 11 | 14 => 2
  | _ => 1

noncomputable def newTailB2 : ℕ → Fin 3
  | 0 => 1
  | 1 | 4 | 7 | 10 | 13 => 0
  | 2 | 5 | 8 | 11 | 14 => 2
  | _ => 1

noncomputable def schedB2 : DirSigSchedule adjB2 orderB2 (Fin 3) where
  headSig _ := headSigB2; tailSig _ := tailSigB2
  stepHead := stepInfoB2; stepTail := stepInfoB2
  newHead := newHeadB2; newTail := newTailB2
  adjHead_spec s hs u hu := by
    rw [mem_prefixSet] at hu
    exact (show ∀ (s u : Fin 17), (orderB2.symm u).val < s.val →
      ((stepInfoB2 s.val (headSigB2 u)).1 = true ↔ adjB2 (orderB2 s) u) by decide) ⟨s, hs⟩ u hu
  adjTail_spec s hs u hu := by
    rw [mem_prefixSet] at hu
    exact (show ∀ (s u : Fin 17), (orderB2.symm u).val < s.val →
      ((stepInfoB2 s.val (tailSigB2 u)).1 = true ↔ adjB2 u (orderB2 s)) by decide) ⟨s, hs⟩ u hu
  nextHead_spec s hs u _ := (show ∀ (s : Fin 17) (a : Fin 3), (stepInfoB2 s.val a).2 = a by decide) ⟨s, hs⟩ (headSigB2 u)
  nextTail_spec s hs u _ := (show ∀ (s : Fin 17) (a : Fin 3), (stepInfoB2 s.val a).2 = a by decide) ⟨s, hs⟩ (tailSigB2 u)
  newHead_spec s hs := (show ∀ (s : Fin 17), headSigB2 (orderB2 s) = newHeadB2 s.val by decide) ⟨s, hs⟩
  newTail_spec s hs := (show ∀ (s : Fin 17), tailSigB2 (orderB2 s) = newTailB2 s.val by decide) ⟨s, hs⟩

noncomputable def canConsumeB2 : ℕ → Bool
  | 3 | 6 | 9 | 12 | 15 | 16 => true
  | _ => false

noncomputable def keepB2 (s : ℕ) (M : Multiset (Fin 3 × Fin 3)) : Bool :=
  if s < 17 then
    decide (countHead (2 : Fin 3) M ≤ 1 + remFlagCount canConsumeB2 17 s ∧
      countTail (2 : Fin 3) M ≤ 1 + remFlagCount canConsumeB2 17 s)
  else
    decide (countHead (2 : Fin 3) M ≤ 1 ∧ countTail (2 : Fin 3) M ≤ 1 ∧ ((2 : Fin 3), (2 : Fin 3)) ∉ M)

noncomputable def termValidB2 (M : Multiset (Fin 3 × Fin 3)) : Prop :=
  countHead (2 : Fin 3) M ≤ 1 ∧ countTail (2 : Fin 3) M ≤ 1 ∧ ((2 : Fin 3), (2 : Fin 3)) ∉ M

theorem keepB2_of_canReach :
    ∀ s ≤ 17, ∀ M, AllSigsInImage schedB2 s M → CanReach schedB2 termValidB2 s M → keepB2 s M = true := by
  intro s hs M himg hreach; unfold keepB2
  split_ifs with hlt
  · have hdl := canReach_deadline_bound schedB2 termValidB2 (fun _ a => a = 2) canConsumeB2 1
      (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
      (fun k hk u hu hP hadj => by
        rw [mem_prefixSet] at hu
        exact (show ∀ (k u : Fin 17), (orderB2.symm u).val < k.val → headSigB2 u = 2 →
          adjB2 (orderB2 k) u → canConsumeB2 k.val = true by decide) ⟨k, hk⟩ u hu hP hadj)
      (fun k hk u hu hP hadj => by
        rw [mem_prefixSet] at hu
        exact (show ∀ (k u : Fin 17), (orderB2.symm u).val < k.val → tailSigB2 u = 2 →
          adjB2 u (orderB2 k) → canConsumeB2 k.val = true by decide) ⟨k, hk⟩ u hu hP hadj)
      (fun _ _ hv => ⟨hv.1, hv.2.1⟩) himg hreach
    rw [decide_eq_true_eq]
    simpa [countHead, countTail] using hdl
  · have hseq : s = 17 := by omega
    subst hseq
    rw [decide_eq_true_eq]
    simpa [termValidB2] using canReach_final_termValid schedB2 termValidB2 hreach

noncomputable def HasEdge19 (a b : Fin 19) (L : List (Fin 19)) : Prop :=
  ∃ (j : ℕ) (hj : j + 1 < L.length), L[j] = a ∧ L[j + 1] = b

noncomputable def H3Perm :=
  { p : Equiv.Perm (Fin 19) //
    (∀ i j : Fin 19, j.val + 1 = i.val → (5 : ℤ) < |((p i).val : ℤ) - ((p j).val : ℤ)|) ∧
    (∃ j : Fin 18, p j.castSucc = (6 : Fin 19) ∧ p j.succ = (12 : Fin 19)) ∧
    (∃ j : Fin 18, p j.castSucc = (0 : Fin 19) ∧ p j.succ = (6 : Fin 19)) ∧
    ¬ (∃ j : Fin 18, p j.castSucc = (12 : Fin 19) ∧ p j.succ = (18 : Fin 19)) }

noncomputable instance : Fintype H3Perm := by classical unfold H3Perm; infer_instance

noncomputable def H3List :=
  { L : List (Fin 19) //
    L.Nodup ∧ (∀ v : Fin 19, v ∈ L) ∧ L.IsChain Edge5 ∧
    HasEdge19 6 12 L ∧ HasEdge19 0 6 L ∧ ¬ HasEdge19 12 18 L }

private theorem h3List_length (L : H3List) : L.val.length = 19 := by
  have hfin : L.val.toFinset = Finset.univ := by ext v; simp [L.property.2.1 v]
  have hc := List.toFinset_card_of_nodup L.property.1
  rw [hfin, Finset.card_univ, Fintype.card_fin] at hc; exact hc.symm

noncomputable def h3PermEquivList : H3Perm ≃ H3List where
  toFun p :=
    let L := List.ofFn p.val
    have hlen : L.length = 19 := List.length_ofFn
    have hhe : ∀ a b : Fin 19, (∃ j : Fin 18, p.val j.castSucc = a ∧ p.val j.succ = b) ↔ HasEdge19 a b L := fun a b =>
      ⟨fun ⟨j, h1, h2⟩ => ⟨j.val, by omega,
          by change (List.ofFn p.val)[j.val]'(by rw [List.length_ofFn]; omega) = a; rw [List.getElem_ofFn]; exact h1,
          by change (List.ofFn p.val)[j.val + 1]'(by rw [List.length_ofFn]; omega) = b; rw [List.getElem_ofFn]; exact h2⟩,
       fun ⟨j, hj, h1, h2⟩ => ⟨⟨j, by omega⟩,
          by change p.val ⟨j, by omega⟩ = a; rw [← List.getElem_ofFn (f := p.val) (i := j) (by rw [List.length_ofFn]; omega)]; exact h1,
          by change p.val ⟨j + 1, by omega⟩ = b; rw [← List.getElem_ofFn (f := p.val) (i := j + 1) (by rw [List.length_ofFn]; omega)]; exact h2⟩⟩
    ⟨L, List.nodup_ofFn.mpr p.val.injective, fun v => List.mem_ofFn.mpr (p.val.surjective v),
      by rw [List.isChain_ofFn]; intro i hi; exact (edge5_symm _ _).mpr (p.property.1 ⟨i + 1, by omega⟩ ⟨i, by omega⟩ rfl),
      (hhe 6 12).mp p.property.2.1, (hhe 0 6).mp p.property.2.2.1, fun h => p.property.2.2.2 ((hhe 12 18).mpr h)⟩
  invFun L :=
    let hlen := h3List_length L
    let f : Fin 19 → Fin 19 := fun i => L.val[i.val]'(by omega)
    let p : Equiv.Perm (Fin 19) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp fun i j hij =>
      Fin.ext ((List.Nodup.getElem_inj_iff L.property.1).mp hij))
    have hhe : ∀ a b : Fin 19, (∃ j : Fin 18, p j.castSucc = a ∧ p j.succ = b) ↔ HasEdge19 a b L.val := fun a b =>
      ⟨fun ⟨j, h1, h2⟩ => ⟨j.val, by omega, h1, h2⟩, fun ⟨j, hj, h1, h2⟩ => ⟨⟨j, by omega⟩, h1, h2⟩⟩
    ⟨p, fun i j hij => by
        have hch := List.isChain_iff_getElem.mp L.property.2.2.1 j.val (by omega)
        have hi' : L.val[i.val]'(by omega) = L.val[j.val + 1]'(by omega) := by congr 1; exact hij.symm
        change Edge5 (L.val[i.val]'(by omega)) (L.val[j.val]'(by omega))
        rw [hi']; exact (edge5_symm _ _).mp hch,
      (hhe 6 12).mpr L.property.2.2.2.1, (hhe 0 6).mpr L.property.2.2.2.2.1,
      fun h => L.property.2.2.2.2.2 ((hhe 12 18).mp h)⟩
  left_inv p := by
    apply Subtype.ext; apply Equiv.ext; intro i
    change (List.ofFn p.val)[i.val]'(by rw [List.length_ofFn]; exact i.isLt) = p.val i
    rw [List.getElem_ofFn]
  right_inv L := by
    apply Subtype.ext; apply List.ext_getElem
    · rw [List.length_ofFn, h3List_length L]
    · intro i hi1 hi2
      rw [List.getElem_ofFn]
      rfl

noncomputable instance : Fintype H3List := Fintype.ofEquiv H3Perm h3PermEquivList

noncomputable def cutB2 (u v : Fin 19) : Bool := decide (IsKUV19 u v ∨ u = (12 : Fin 19))

noncomputable def ValidB2Forest :=
  { F : LinearForest adjB2 Finset.univ //
    termValidB2 (F.paths.val.map (fun p => (headSigB2 p.head, tailSigB2 p.tail))) }

noncomputable instance : Fintype ValidB2Forest := by classical unfold ValidB2Forest; infer_instance

noncomputable def headB2 (F : ValidB2Forest) (p : F.val.paths) : EndType := endTypeOfFin3 (headSigB2 p.val.head)
noncomputable def tailB2 (F : ValidB2Forest) (p : F.val.paths) : EndType := endTypeOfFin3 (tailSigB2 p.val.tail)

noncomputable def expandVert (x : Fin 17) : List (Fin 19) :=
  if x = (0 : Fin 17) then [(0 : Fin 19), (6 : Fin 19), (12 : Fin 19)] else [emb17 x]

noncomputable def expandList (l : List (Fin 17)) : List (Fin 19) := (l.map expandVert).flatten

noncomputable def contractList (q : List (Fin 19)) : List (Fin 17) :=
  (q.filter (fun v => v != (6 : Fin 19) && v != (12 : Fin 19))).map unemb17

noncomputable def partOfPath (F : ValidB2Forest) (p : F.val.paths) : List (Fin 19) := expandList p.val.verts

private theorem contractList_append (a b : List (Fin 19)) :
    contractList (a ++ b) = contractList a ++ contractList b := by
  simp [contractList, List.filter_append, List.map_append]

private theorem contractList_expandVert (x : Fin 17) : contractList (expandVert x) = [x] := by
  unfold expandVert
  split_ifs with hx
  · subst hx; decide
  · unfold contractList
    have h6 : (emb17 x != (6 : Fin 19)) = true := by simp [emb17_ne_6 x]
    have h12 : (emb17 x != (12 : Fin 19)) = true := by simp [emb17_ne_12 x]
    simp [h6, h12, unemb17_emb17]

theorem contractList_expandList (l : List (Fin 17)) : contractList (expandList l) = l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [expandList, List.map_cons, List.flatten_cons] at ih ⊢
    rw [contractList_append, contractList_expandVert, ih]; rfl

theorem expandList_inj : Function.Injective expandList := fun a b h => by
  rw [← contractList_expandList a, ← contractList_expandList b, h]

theorem partOfPath_inj (F : ValidB2Forest) : Function.Injective (partOfPath F) := fun a b h =>
  Subtype.ext (DirPath.ext (expandList_inj h))

theorem expandVert_ne_nil (x : Fin 17) : expandVert x ≠ [] := by
  unfold expandVert; split_ifs <;> simp

theorem expandList_ne_nil {l : List (Fin 17)} (hl : l ≠ []) : expandList l ≠ [] := by
  cases l with
  | nil => exact absurd rfl hl
  | cons x xs => simp only [expandList, List.map_cons, List.flatten_cons]; exact List.append_ne_nil_of_left_ne_nil (expandVert_ne_nil x) _

theorem partOfPath_ne_nil (F : ValidB2Forest) (p : F.val.paths) : partOfPath F p ≠ [] :=
  expandList_ne_nil p.val.ne_nil

theorem expandList_append (a b : List (Fin 17)) : expandList (a ++ b) = expandList a ++ expandList b := by
  simp [expandList, List.map_append, List.flatten_append]

theorem expandList_head {l : List (Fin 17)} (hl : l ≠ []) :
    (expandList l).head (expandList_ne_nil hl) = emb17 (l.head hl) := by
  cases l with
  | nil => exact absurd rfl hl
  | cons x xs =>
    simp only [expandList, List.map_cons, List.flatten_cons, List.head_cons]
    unfold expandVert; split_ifs with hx
    · subst hx; rfl
    · rfl

theorem expandList_getLast {l : List (Fin 17)} (hl : l ≠ []) :
    (expandList l).getLast (expandList_ne_nil hl) = tailEmb17 (l.getLast hl) := by
  have hsp : l = l.dropLast ++ [l.getLast hl] := (List.dropLast_append_getLast hl).symm
  have hne : expandVert (l.getLast hl) ≠ [] := expandVert_ne_nil _
  have heq : expandList l = expandList l.dropLast ++ expandVert (l.getLast hl) := by
    conv_lhs => rw [hsp]
    simp [expandList]
  have hgl : (expandList l).getLast (expandList_ne_nil hl) = (expandVert (l.getLast hl)).getLast hne := by
    have haux : ∀ (a b : List (Fin 19)) (hb : b ≠ []),
        (a ++ b).getLast (by simp [hb]) = b.getLast hb := by
      intro a b hb
      induction a with
      | nil => rfl
      | cons x xs ih =>
        have hxs : xs ++ b ≠ [] := by simp [hb]
        simpa [List.cons_append, List.getLast_cons hxs] using ih
    simpa [heq] using haux (expandList l.dropLast) (expandVert (l.getLast hl)) hne
  rw [hgl]; unfold expandVert tailEmb17; split_ifs <;> rfl

theorem mem_expandVert_iff (x : Fin 17) (v : Fin 19) :
    v ∈ expandVert x ↔ (if v = (6 : Fin 19) ∨ v = (12 : Fin 19) then x = (0 : Fin 17) else x = unemb17 v) := by
  unfold expandVert
  split_ifs with hx h612 h612
  · subst hx; simp only [List.mem_cons, List.not_mem_nil, or_false]; rcases h612 with rfl | rfl <;> simp
  · subst hx; push_neg at h612
    simp only [List.mem_cons, List.not_mem_nil, or_false, h612.1, h612.2, or_false]
    exact ⟨fun hv => by subst hv; rfl, fun hv => by rw [← emb17_unemb17 h612.1 h612.2, ← hv]; rfl⟩
  · simp only [List.mem_singleton]
    rcases h612 with rfl | rfl
    · exact ⟨fun h => False.elim (emb17_ne_6 x h.symm), fun h => False.elim (hx h)⟩
    · exact ⟨fun h => False.elim (emb17_ne_12 x h.symm), fun h => False.elim (hx h)⟩
  · push_neg at h612; simp only [List.mem_singleton]
    exact ⟨fun hv => by subst hv; exact (unemb17_emb17 x).symm, fun hv => by rw [hv, emb17_unemb17 h612.1 h612.2]⟩

theorem mem_expandList_iff (l : List (Fin 17)) (v : Fin 19) :
    v ∈ expandList l ↔ (if v = (6 : Fin 19) ∨ v = (12 : Fin 19) then (0 : Fin 17) ∈ l else unemb17 v ∈ l) := by
  simp only [expandList, List.mem_flatten, List.mem_map]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, hv⟩
    rw [mem_expandVert_iff] at hv; split_ifs at hv ⊢ <;> [exact hv ▸ hx; exact hv ▸ hx]
  · intro hv; split_ifs at hv with h612
    · exact ⟨expandVert 0, ⟨0, hv, rfl⟩, (mem_expandVert_iff 0 v).mpr (by simp [h612])⟩
    · exact ⟨expandVert (unemb17 v), ⟨unemb17 v, hv, rfl⟩, (mem_expandVert_iff _ v).mpr (by simp [h612])⟩

theorem expandList_nodup {l : List (Fin 17)} (hnd : l.Nodup) : (expandList l).Nodup := by
  induction l with
  | nil => simp [expandList]
  | cons x xs ih =>
    rcases List.nodup_cons.mp hnd with ⟨hnot, hxs⟩
    simp only [expandList, List.map_cons, List.flatten_cons]
    rw [List.nodup_append]
    have hnd_v : (expandVert x).Nodup := by
      unfold expandVert
      by_cases hx : x = 0
      · rw [if_pos hx]; decide
      · rw [if_neg hx]; exact List.nodup_singleton _
    refine ⟨hnd_v, ih hxs, fun a ha b hb hab => ?_⟩
    subst hab; rw [mem_expandVert_iff] at ha
    change a ∈ expandList xs at hb; rw [mem_expandList_iff] at hb
    split_ifs at ha hb <;> [exact hnot (ha ▸ hb); exact hnot (ha ▸ hb)]

theorem expandList_isChain {l : List (Fin 17)} (hch : l.IsChain adjB2) :
    (expandList l).IsChain (fun a b => Edge5 a b ∧ cutB2 a b = false) := by
  induction l with
  | nil => simp [expandList]
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp only [expandList, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
      unfold expandVert; split_ifs
      · decide
      · simp
    | cons y ys =>
      rcases List.isChain_cons_cons.mp hch with ⟨hadj, hrest⟩
      have hx0 : x ≠ (0 : Fin 17) := hadj.1
      have hsub : expandList (x :: y :: ys) = emb17 x :: expandList (y :: ys) := by
        simp [expandList, expandVert, hx0]
      rw [hsub]
      have hne : expandList (y :: ys) ≠ [] := expandList_ne_nil (List.cons_ne_nil y ys)
      cases hfl : expandList (y :: ys) with
      | nil => exact absurd hfl hne
      | cons z zs =>
        have hz : z = emb17 y := by
          have := expandList_head (List.cons_ne_nil y ys)
          simpa [hfl] using this
        subst hz
        exact List.isChain_cons_cons.mpr ⟨⟨hadj.2.1, by simp [cutB2, hadj.2.2, emb17_ne_12 x]⟩, hfl ▸ ih hrest⟩

private theorem hasEdge19_of_mem_flatten {a b : Fin 19} {parts : List (List (Fin 19))}
    {p : List (Fin 19)} (hp : p ∈ parts) (h : HasEdge19 a b p) : HasEdge19 a b parts.flatten := by
  induction parts with
  | nil => simp at hp
  | cons q qs ih =>
    rcases List.mem_cons.mp hp with rfl | hqs
    · rcases h with ⟨j, hj, h1, h2⟩
      exact ⟨j, by simp only [List.flatten_cons, List.length_append]; omega,
        by simp only [List.flatten_cons]; rw [List.getElem_append_left (by omega)]; exact h1,
        by simp only [List.flatten_cons]; rw [List.getElem_append_left hj]; exact h2⟩
    · rcases ih hqs with ⟨j, hj, h1, h2⟩
      exact ⟨q.length + j, by simp only [List.flatten_cons, List.length_append]; omega,
        by simp only [List.flatten_cons]; rw [List.getElem_append_right (Nat.le_add_right _ _)]; simpa using h1,
        by simp only [List.flatten_cons]; rw [List.getElem_append_right (show q.length ≤ q.length + j + 1 by omega)]; simpa [show q.length + j + 1 - q.length = j + 1 by omega] using h2⟩

private theorem boundary_hasEdge {parts : List (List (Fin 19))} {i : ℕ} (hi : i + 1 < parts.length)
    (h1 : parts[i]'(by omega) ≠ []) (h2 : parts[i + 1]'hi ≠ []) :
    HasEdge19 ((parts[i]'(by omega)).getLast h1) ((parts[i + 1]'hi).head h2) parts.flatten := by
  have hs : parts = parts.take i ++ [parts[i]'(by omega), parts[i + 1]'hi] ++ parts.drop (i + 2) := by
    conv_lhs => rw [← List.take_append_drop i parts]
    rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons hi]
    simp [List.append_assoc]
  have hfl : parts.flatten = ((parts.take i).flatten ++ (parts[i]'(by omega)).dropLast) ++
      (parts[i]'(by omega)).getLast h1 :: (parts[i + 1]'hi).head h2 ::
        ((parts[i + 1]'hi).tail ++ (parts.drop (i + 2)).flatten) := by
    have hflat_s : (parts.take i ++ [parts[i]'(by omega), parts[i + 1]'hi] ++ parts.drop (i + 2)).flatten =
        ((parts.take i).flatten ++ (parts[i]'(by omega)).dropLast) ++
        (parts[i]'(by omega)).getLast h1 :: (parts[i + 1]'hi).head h2 ::
          ((parts[i + 1]'hi).tail ++ (parts.drop (i + 2)).flatten) := by
      calc (parts.take i ++ [parts[i]'(by omega), parts[i + 1]'hi] ++ parts.drop (i + 2)).flatten
          = (parts.take i).flatten ++ parts[i]'(by omega) ++ (parts[i + 1]'hi ++ (parts.drop (i + 2)).flatten) := by
              simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
        _ = (parts.take i).flatten ++ ((parts[i]'(by omega)).dropLast ++ [(parts[i]'(by omega)).getLast h1]) ++
              (((parts[i + 1]'hi).head h2 :: (parts[i + 1]'hi).tail) ++ (parts.drop (i + 2)).flatten) := by
              rw [List.dropLast_append_getLast h1, List.cons_head_tail h2]
        _ = _ := by simp only [List.append_assoc, List.cons_append, List.nil_append]
    exact (congrArg List.flatten hs).trans hflat_s
  set pre := (parts.take i).flatten ++ (parts[i]'(by omega)).dropLast
  set post := (parts[i + 1]'hi).tail ++ (parts.drop (i + 2)).flatten
  refine ⟨pre.length, by rw [hfl]; simp, ?_, ?_⟩
  · have hget : (pre ++ (parts[i]'(by omega)).getLast h1 :: (parts[i + 1]'hi).head h2 :: post)[pre.length]'(by simp) =
        (parts[i]'(by omega)).getLast h1 := by
      rw [List.getElem_append_right (le_refl _)]; simp
    simpa [hfl] using hget
  · have hget : (pre ++ (parts[i]'(by omega)).getLast h1 :: (parts[i + 1]'hi).head h2 :: post)[pre.length + 1]'(by simp) =
        (parts[i + 1]'hi).head h2 := by
      rw [List.getElem_append_right (by omega)]; simp
    simpa [hfl] using hget

private theorem exists_part_0612 {L : H3List} :
    ∃ p0 ∈ cutList cutB2 L.val, ∃ init : List (Fin 19), p0 = init ++ [(0 : Fin 19), (6 : Fin 19), (12 : Fin 19)] := by
  set parts := cutList cutB2 L.val
  have hflat := cutList_flatten cutB2 L.val
  have hne := cutList_mem_ne_nil cutB2 L.val
  have hint := cutList_isChain_internal cutB2 L.property.2.2.1
  have hbnd := cutList_isChain_boundary cutB2 L.val
  have hcut_out12 : ∀ b : Fin 19, cutB2 12 b = true := fun _ => by simp [cutB2]
  rcases List.mem_flatten.mp (hflat ▸ L.property.2.1 0) with ⟨p0, hp0, h0p0⟩
  rcases List.append_of_mem hp0 with ⟨p1, p2, hp_split⟩
  rcases List.append_of_mem h0p0 with ⟨init, rest, hp0_eq⟩
  have hfl : L.val = (p1.flatten ++ init) ++ (0 : Fin 19) :: (rest ++ p2.flatten) := by
    rw [← hflat, hp_split, List.flatten_append, List.flatten_cons, hp0_eq]; simp [List.append_assoc]
  rcases L.property.2.2.2.2.1 with ⟨idx0, hidx0, hL0, hL6⟩
  have hidx0_eq : idx0 = (p1.flatten ++ init).length :=
    (List.Nodup.getElem_inj_iff L.property.1).mp (hL0.trans (by simp [hfl] : L.val[(p1.flatten ++ init).length]'(by rw [hfl]; simp) = 0).symm)
  subst hidx0_eq
  have hlen_fl : L.val.length = (p1.flatten ++ init).length + 1 + (rest ++ p2.flatten).length := by
    rw [hfl]; simp only [List.length_append, List.length_cons]; omega
  have hnext6 : (rest ++ p2.flatten)[0]'(by omega) = (6 : Fin 19) := by
    have h1 : ((p1.flatten ++ init) ++ (0 : Fin 19) :: (rest ++ p2.flatten))[(p1.flatten ++ init).length + 1]'(by rw [← hfl]; exact hidx0) =
        (rest ++ p2.flatten)[0]'(by omega) := by
      rw [List.getElem_append_right (by omega)]; simp
    rw [← h1]
    have hL6' : ((p1.flatten ++ init) ++ (0 : Fin 19) :: (rest ++ p2.flatten))[(p1.flatten ++ init).length + 1]'(by rw [← hfl]; exact hidx0) =
        L.val[(p1.flatten ++ init).length + 1]'hidx0 := by simp only [hfl]
    exact hL6'.trans hL6
  cases rest with
  | nil =>
    cases p2 with
    | nil => simp only [List.append_nil, List.flatten_nil, List.length_nil, Nat.add_zero] at hlen_fl; omega
    | cons q qs =>
      cases hq : q with
      | nil => exact absurd hq (hne q (by rw [hp_split]; simp))
      | cons y ys =>
        have hy6 : y = (6 : Fin 19) := by simpa [hq] using hnext6
        subst hy6; rw [hp_split, hp0_eq, hq] at hbnd
        rcases (List.isChain_cons_cons.mp (List.isChain_append.mp hbnd).2.1).1 with ⟨_, _, hcut⟩
        exact False.elim (by simp [show cutB2 0 6 = false by decide] at hcut)
  | cons y rest2 =>
    have hy6 : y = (6 : Fin 19) := by simpa using hnext6
    subst hy6
    have hfl2 : L.val = (p1.flatten ++ init ++ [(0 : Fin 19)]) ++ (6 : Fin 19) :: (rest2 ++ p2.flatten) := by
      rw [hfl]; simp [List.append_assoc]
    rcases L.property.2.2.2.1 with ⟨idx6, hidx6, hL6', hL12⟩
    have hidx6_eq : idx6 = (p1.flatten ++ init ++ [(0 : Fin 19)]).length :=
      (List.Nodup.getElem_inj_iff L.property.1).mp (hL6'.trans (by simp [hfl2] : L.val[(p1.flatten ++ init ++ [(0 : Fin 19)]).length]'(by rw [hfl2]; simp) = 6).symm)
    subst hidx6_eq
    have hlen_fl2 : L.val.length = (p1.flatten ++ init ++ [(0 : Fin 19)]).length + 1 + (rest2 ++ p2.flatten).length := by
      rw [hfl2]; simp only [List.length_append, List.length_cons]; omega
    have hnext12 : (rest2 ++ p2.flatten)[0]'(by omega) = (12 : Fin 19) := by
      have h1 : ((p1.flatten ++ init ++ [(0 : Fin 19)]) ++ (6 : Fin 19) :: (rest2 ++ p2.flatten))[(p1.flatten ++ init ++ [(0 : Fin 19)]).length + 1]'(by rw [← hfl2]; exact hidx6) =
          (rest2 ++ p2.flatten)[0]'(by omega) := by
        rw [List.getElem_append_right (by omega)]; simp
      rw [← h1]
      have hL12' : ((p1.flatten ++ init ++ [(0 : Fin 19)]) ++ (6 : Fin 19) :: (rest2 ++ p2.flatten))[(p1.flatten ++ init ++ [(0 : Fin 19)]).length + 1]'(by rw [← hfl2]; exact hidx6) =
          L.val[(p1.flatten ++ init ++ [(0 : Fin 19)]).length + 1]'hidx6 := by simp only [hfl2]
      exact hL12'.trans hL12
    cases rest2 with
    | nil =>
      cases p2 with
      | nil => simp only [List.append_nil, List.flatten_nil, List.length_nil, Nat.add_zero] at hlen_fl2; omega
      | cons q qs =>
        cases hq : q with
        | nil => exact absurd hq (hne q (by rw [hp_split]; simp))
        | cons z zs =>
          have hz12 : z = (12 : Fin 19) := by simpa [hq] using hnext12
          subst hz12; rw [hp_split, hp0_eq, hq] at hbnd
          rcases (List.isChain_cons_cons.mp (List.isChain_append.mp hbnd).2.1).1 with ⟨_, _, hcut⟩
          exact False.elim (by simp [show cutB2 6 12 = false by decide] at hcut)
    | cons z rest3 =>
      have hz12 : z = (12 : Fin 19) := by simpa using hnext12
      subst hz12
      cases rest3 with
      | nil => exact ⟨p0, hp0, init, hp0_eq⟩
      | cons w ws =>
        have hch := hint p0 hp0; rw [hp0_eq] at hch
        have h12w := (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp (List.isChain_append.mp hch).2.1).2).2).1.2
        rw [hcut_out12] at h12w; exact False.elim (Bool.noConfusion h12w)

private theorem expandList_contractList_no0612 {q : List (Fin 19)}
    (h0 : (0 : Fin 19) ∉ q) (h6 : (6 : Fin 19) ∉ q) (h12 : (12 : Fin 19) ∉ q) :
    expandList (contractList q) = q := by
  induction q with
  | nil => rfl
  | cons v vs ih =>
    have hv0 : v ≠ 0 := fun h => h0 (h ▸ List.mem_cons_self)
    have hv6 : v ≠ 6 := fun h => h6 (h ▸ List.mem_cons_self)
    have hv12 : v ≠ 12 := fun h => h12 (h ▸ List.mem_cons_self)
    have hfilt : (v != (6 : Fin 19) && v != (12 : Fin 19)) = true := by simp [hv6, hv12]
    have hcons : contractList (v :: vs) = unemb17 v :: contractList vs := by
      simp [contractList, hfilt]
    rw [hcons]; simp only [expandList, List.map_cons, List.flatten_cons]
    have hun0 : unemb17 v ≠ (0 : Fin 17) := unemb17_ne_zero hv0 hv6 hv12
    simp only [expandVert, hun0, ↓reduceIte, emb17_unemb17 hv6 hv12, List.singleton_append]
    exact congrArg (v :: ·) (ih (fun h => h0 (List.mem_cons_of_mem _ h))
      (fun h => h6 (List.mem_cons_of_mem _ h)) (fun h => h12 (List.mem_cons_of_mem _ h)))

private theorem isChain_contractList_no0612 {q : List (Fin 19)}
    (hch : q.IsChain (fun a b => Edge5 a b ∧ cutB2 a b = false))
    (h0 : (0 : Fin 19) ∉ q) (h6 : (6 : Fin 19) ∉ q) (h12 : (12 : Fin 19) ∉ q) :
    (contractList q).IsChain adjB2 := by
  have hfilt : q.filter (fun v => v != (6 : Fin 19) && v != (12 : Fin 19)) = q :=
    List.filter_eq_self.mpr fun v hv => by simp [show v ≠ 6 from fun h => h6 (h ▸ hv), show v ≠ 12 from fun h => h12 (h ▸ hv)]
  unfold contractList; rw [hfilt]
  exact List.isChain_iff_getElem.mpr fun i hi => by
    simp only [List.length_map] at hi; simp only [List.getElem_map]
    have hc := List.isChain_iff_getElem.mp hch i hi
    have ha := List.getElem_mem (show i < q.length by omega); have hb := List.getElem_mem hi
    have ha0 : q[i]'(by omega) ≠ 0 := fun h => h0 (h ▸ ha)
    have ha6 : q[i]'(by omega) ≠ 6 := fun h => h6 (h ▸ ha)
    have ha12 : q[i]'(by omega) ≠ 12 := fun h => h12 (h ▸ ha)
    have hb6 : q[i + 1]'hi ≠ 6 := fun h => h6 (h ▸ hb)
    have hb12 : q[i + 1]'hi ≠ 12 := fun h => h12 (h ▸ hb)
    refine ⟨unemb17_ne_zero ha0 ha6 ha12, ?_, ?_⟩
    · rw [emb17_unemb17 ha6 ha12, emb17_unemb17 hb6 hb12]; exact hc.1
    · rw [emb17_unemb17 ha6 ha12, emb17_unemb17 hb6 hb12]
      exact fun hk => Bool.noConfusion ((by simp [cutB2, hk] : cutB2 _ _ = true).symm.trans hc.2)

private theorem isChain_contractList_init0612 {init : List (Fin 19)}
    (hch : (init ++ [(0 : Fin 19), (6 : Fin 19), (12 : Fin 19)]).IsChain (fun a b => Edge5 a b ∧ cutB2 a b = false))
    (h0 : (0 : Fin 19) ∉ init) (h6 : (6 : Fin 19) ∉ init) (h12 : (12 : Fin 19) ∉ init) :
    (contractList (init ++ [(0 : Fin 19), (6 : Fin 19), (12 : Fin 19)])).IsChain adjB2 := by
  have hfilt : (init ++ [(0 : Fin 19), (6 : Fin 19), (12 : Fin 19)]).filter
      (fun v => v != (6 : Fin 19) && v != (12 : Fin 19)) = init ++ [(0 : Fin 19)] := by
    rw [List.filter_append]
    have h1 : init.filter (fun v => v != (6 : Fin 19) && v != (12 : Fin 19)) = init :=
      List.filter_eq_self.mpr fun v hv => by simp [show v ≠ 6 from fun h => h6 (h ▸ hv), show v ≠ 12 from fun h => h12 (h ▸ hv)]
    have h2 : [(0 : Fin 19), (6 : Fin 19), (12 : Fin 19)].filter (fun v => v != (6 : Fin 19) && v != (12 : Fin 19)) = [(0 : Fin 19)] := by decide
    rw [h1, h2]
  unfold contractList; rw [hfilt]
  have hch_pre : (init ++ [(0 : Fin 19)]).IsChain (fun a b => Edge5 a b ∧ cutB2 a b = false) := by
    have hsp : init ++ [(0 : Fin 19), (6 : Fin 19), (12 : Fin 19)] = (init ++ [(0 : Fin 19)]) ++ [(6 : Fin 19), (12 : Fin 19)] := by simp
    rw [hsp] at hch; exact (List.isChain_append.mp hch).1
  exact List.isChain_iff_getElem.mpr fun i hi => by
    simp only [List.length_map] at hi; simp only [List.getElem_map]
    have hc := List.isChain_iff_getElem.mp hch_pre i hi
    have hi_lt : i < init.length := by simp at hi; omega
    have ha_eq : (init ++ [(0 : Fin 19)])[i]'(by omega) = init[i] := List.getElem_append_left hi_lt
    have ha_m : init[i] ∈ init := List.getElem_mem hi_lt
    have ha0 : (init ++ [(0 : Fin 19)])[i]'(by omega) ≠ 0 := by rw [ha_eq]; exact fun h => h0 (h ▸ ha_m)
    have ha6 : (init ++ [(0 : Fin 19)])[i]'(by omega) ≠ 6 := by rw [ha_eq]; exact fun h => h6 (h ▸ ha_m)
    have ha12 : (init ++ [(0 : Fin 19)])[i]'(by omega) ≠ 12 := by rw [ha_eq]; exact fun h => h12 (h ▸ ha_m)
    have hb_m := List.getElem_mem hi
    have hb6 : (init ++ [(0 : Fin 19)])[i + 1]'hi ≠ 6 := fun h => by
      rw [h, List.mem_append, List.mem_singleton] at hb_m
      rcases hb_m with hm | hm
      · exact h6 hm
      · exact (by decide : (6 : Fin 19) ≠ 0) hm
    have hb12 : (init ++ [(0 : Fin 19)])[i + 1]'hi ≠ 12 := fun h => by
      rw [h, List.mem_append, List.mem_singleton] at hb_m
      rcases hb_m with hm | hm
      · exact h12 hm
      · exact (by decide : (12 : Fin 19) ≠ 0) hm
    refine ⟨unemb17_ne_zero ha0 ha6 ha12, ?_, ?_⟩
    · rw [emb17_unemb17 ha6 ha12, emb17_unemb17 hb6 hb12]; exact hc.1
    · rw [emb17_unemb17 ha6 ha12, emb17_unemb17 hb6 hb12]
      exact fun hk => Bool.noConfusion ((by simp [cutB2, hk] : cutB2 _ _ = true).symm.trans hc.2)

private theorem list_head_eq_of_eq {α : Type*} {l₁ l₂ : List α} (h : l₁ = l₂) (h1 : l₁ ≠ []) (h2 : l₂ ≠ []) :
    l₁.head h1 = l₂.head h2 := by subst h; rfl

private theorem list_getLast_eq_of_eq {α : Type*} {l₁ l₂ : List α} (h : l₁ = l₂) (h1 : l₁ ≠ []) (h2 : l₂ ≠ []) :
    l₁.getLast h1 = l₂.getLast h2 := by subst h; rfl

private noncomputable def h3ListToSigmaAux (L : H3List) :
    { x : Σ F : ValidB2Forest, GluingList (headB2 F) (tailB2 F) //
      (∀ p : DirPath adjB2, p ∈ x.1.val.paths ↔ expandList p.verts ∈ cutList cutB2 L.val) ∧
      x.2.val.map (partOfPath x.1) = cutList cutB2 L.val } := by
  classical
  let parts := cutList cutB2 L.val
  have hflat := cutList_flatten cutB2 L.val
  have hne := cutList_mem_ne_nil cutB2 L.val
  have hnd_all := List.nodup_flatten.mp (hflat ▸ L.property.1)
  have hparts_nd : parts.Nodup := List.pairwise_iff_getElem.mpr fun i j hi hj hlt heq => by
    have hd := List.pairwise_iff_getElem.mp hnd_all.2 i j hi hj hlt
    rcases List.exists_mem_of_ne_nil _ (hne _ (List.getElem_mem hi)) with ⟨x, hx⟩
    exact hd hx (heq ▸ hx)
  have hint := cutList_isChain_internal cutB2 L.property.2.2.1
  have hbnd := cutList_isChain_boundary cutB2 L.val
  have hdisj : ∀ p ∈ parts, ∀ q ∈ parts, p ≠ q → List.Disjoint p q := fun p hp q hq hne_pq => by
    rcases List.getElem_of_mem hp with ⟨i, hi, rfl⟩; rcases List.getElem_of_mem hq with ⟨j, hj, rfl⟩
    rcases lt_trichotomy i j with hlt | heq | hgt
    · exact List.pairwise_iff_getElem.mp hnd_all.2 i j hi hj hlt
    · subst heq; exact absurd rfl hne_pq
    · exact (List.pairwise_iff_getElem.mp hnd_all.2 j i hj hi hgt).symm
  have hex0612 := exists_part_0612 (L := L)
  let p0 := hex0612.choose
  have hp0 : p0 ∈ parts := hex0612.choose_spec.1
  let init0 := hex0612.choose_spec.2.choose
  have hp0_eq : p0 = init0 ++ [(0 : Fin 19), (6 : Fin 19), (12 : Fin 19)] := hex0612.choose_spec.2.choose_spec
  have hinit0_nd : (0 : Fin 19) ∉ init0 ∧ (6 : Fin 19) ∉ init0 ∧ (12 : Fin 19) ∉ init0 := by
    have hnd0 := hnd_all.1 p0 hp0; rw [hp0_eq, List.nodup_append] at hnd0
    exact ⟨fun h => hnd0.2.2 0 h 0 (by simp) rfl, fun h => hnd0.2.2 6 h 6 (by simp) rfl, fun h => hnd0.2.2 12 h 12 (by simp) rfl⟩
  have hno0612 : ∀ p ∈ parts, p ≠ p0 → (0 : Fin 19) ∉ p ∧ (6 : Fin 19) ∉ p ∧ (12 : Fin 19) ∉ p := fun p hp hnep =>
    ⟨fun h => hdisj p hp p0 hp0 hnep h (by rw [hp0_eq]; simp),
     fun h => hdisj p hp p0 hp0 hnep h (by rw [hp0_eq]; simp),
     fun h => hdisj p hp p0 hp0 hnep h (by rw [hp0_eq]; simp)⟩
  have hexp_con : ∀ p ∈ parts, expandList (contractList p) = p := fun p hp => by
    by_cases hpp0 : p = p0
    · subst hpp0; rw [hp0_eq, contractList_append, expandList_append]
      rw [expandList_contractList_no0612 hinit0_nd.1 hinit0_nd.2.1 hinit0_nd.2.2]; rfl
    · have ⟨h0, h6, h12⟩ := hno0612 p hp hpp0
      exact expandList_contractList_no0612 h0 h6 h12
  let liftPath : (p : List (Fin 19)) → p ∈ parts → DirPath adjB2 := fun p hp =>
    { verts := contractList p
      ne_nil := fun he => by
        have := hexp_con p hp; rw [he] at this; exact hne p hp this.symm
      nodup := (List.nodup_map_iff_inj_on ((hnd_all.1 p hp).filter _)).mpr fun a ha b hb hab => by
        have ha' := (List.mem_filter.mp ha).2; have hb' := (List.mem_filter.mp hb).2
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at ha' hb'
        rw [← emb17_unemb17 ha'.1 ha'.2, ← emb17_unemb17 hb'.1 hb'.2, hab]
      chain := by
        by_cases hpp0 : p = p0
        · subst hpp0; rw [hp0_eq]; exact isChain_contractList_init0612 (hp0_eq ▸ hint p0 hp0) hinit0_nd.1 hinit0_nd.2.1 hinit0_nd.2.2
        · have ⟨h0, h6, h12⟩ := hno0612 p hp hpp0
          exact isChain_contractList_no0612 (hint p hp) h0 h6 h12 }
  let Fraw : LinearForest adjB2 Finset.univ :=
    { paths := (parts.attach.map fun x => liftPath x.val x.property).toFinset
      pairwise_disjoint := fun p1 hp1 p2 hp2 hne12 x hx1 hx2 => by
        simp only [List.mem_toFinset, List.mem_map, List.mem_attach, true_and] at hp1 hp2
        rcases hp1 with ⟨⟨q1, hq1⟩, rfl⟩; rcases hp2 with ⟨⟨q2, hq2⟩, rfl⟩
        have hqn : q1 ≠ q2 := fun heq => hne12 (DirPath.ext (by simp [liftPath, heq]))
        have hm1 : emb17 x ∈ q1 := by
          rw [← hexp_con q1 hq1, mem_expandList_iff]
          simp [emb17_ne_6 x, emb17_ne_12 x, unemb17_emb17 x, liftPath] at hx1 ⊢; exact hx1
        have hm2 : emb17 x ∈ q2 := by
          rw [← hexp_con q2 hq2, mem_expandList_iff]
          simp [emb17_ne_6 x, emb17_ne_12 x, unemb17_emb17 x, liftPath] at hx2 ⊢; exact hx2
        exact hdisj q1 hq1 q2 hq2 hqn hm1 hm2
      subset_verts := fun _ _ _ _ => Finset.mem_univ _
      cover := fun v _ => by
        rcases List.mem_flatten.mp (hflat ▸ L.property.2.1 (emb17 v)) with ⟨q, hq, hvq⟩
        refine ⟨liftPath q hq, by simp only [List.mem_toFinset, List.mem_map, List.mem_attach, true_and]; exact ⟨⟨q, hq⟩, rfl⟩, ?_⟩
        rw [← hexp_con q hq, mem_expandList_iff] at hvq
        simpa [emb17_ne_6 v, emb17_ne_12 v, unemb17_emb17 v, liftPath] using hvq }
  have hFraw_iff : ∀ p : DirPath adjB2, p ∈ Fraw.paths ↔ expandList p.verts ∈ parts := fun p => by
    simp only [Fraw, List.mem_toFinset, List.mem_map, List.mem_attach, true_and]
    exact ⟨fun ⟨⟨q, hq⟩, hpeq⟩ => by subst hpeq; simpa [liftPath, hexp_con q hq] using hq,
      fun hm => ⟨⟨expandList p.verts, hm⟩, DirPath.ext (contractList_expandList p.verts)⟩⟩
  have hstep_bip : ∀ i (hi : i + 1 < parts.length),
      ∃ (h1 : parts[i]'(by omega) ≠ []) (h2 : parts[i + 1]'hi ≠ []),
        ((parts[i]'(by omega) = p0 → ((parts[i + 1]'hi).head h2).val < 6) ∧
         (parts[i]'(by omega) ≠ p0 → IsKUV19 ((parts[i]'(by omega)).getLast h1) ((parts[i + 1]'hi).head h2))) := fun i hi => by
    rcases List.isChain_iff_getElem.mp hbnd i hi with ⟨h1, h2, hcut⟩
    have hbe := boundary_hasEdge hi h1 h2; rw [hflat] at hbe
    rcases hbe with ⟨j, hj, hg1, hg2⟩
    have he5 : Edge5 ((parts[i]'(by omega)).getLast h1) ((parts[i + 1]'hi).head h2) := by
      simpa [hg1, hg2] using List.isChain_iff_getElem.mp L.property.2.2.1 j hj
    refine ⟨h1, h2, ?_, ?_⟩
    · intro hq1
      have hlast : (parts[i]'(by omega)).getLast h1 = (12 : Fin 19) := by
        exact (list_getLast_eq_of_eq (hq1.trans hp0_eq) h1 (by simp)).trans (by simp)
      have hq2n : parts[i + 1]'hi ≠ p0 := fun h => by have := (List.Nodup.getElem_inj_iff hparts_nd).mp (hq1.trans h.symm); omega
      have hbn6 : (parts[i + 1]'hi).head h2 ≠ (6 : Fin 19) := fun h => (hno0612 _ (List.getElem_mem hi) hq2n).2.1 (h ▸ List.head_mem h2)
      have hbn18 : (parts[i + 1]'hi).head h2 ≠ (18 : Fin 19) := fun h => L.property.2.2.2.2.2 ⟨j, hj, hg1.trans hlast, hg2.trans h⟩
      rw [hlast, edge5_iff] at he5
      have : ((parts[i + 1]'hi).head h2).val ≠ 6 := fun h => hbn6 (Fin.ext h)
      have : ((parts[i + 1]'hi).head h2).val ≠ 18 := fun h => hbn18 (Fin.ext h)
      have := ((parts[i + 1]'hi).head h2).isLt; omega
    · intro hq1
      have ha12 : (parts[i]'(by omega)).getLast h1 ≠ (12 : Fin 19) := fun h => (hno0612 _ (List.getElem_mem _) hq1).2.2 (h ▸ List.getLast_mem h1)
      dsimp only [parts] at ha12
      simp only [cutB2, decide_eq_true_eq, ha12, or_false] at hcut; exact hcut
  have hF_tv : termValidB2 (Fraw.paths.val.map (fun p => (headSigB2 p.head, tailSigB2 p.tail))) := by
    have hhd_nd : ∀ i (hi : i < parts.length), 0 < i → ∀ p : DirPath adjB2, expandList p.verts = parts[i] → headSigB2 p.head ≠ 2 := by
      intro i hi hpos p hp_eq; rcases hstep_bip (i - 1) (by omega) with ⟨h1, h2, hA, hC⟩
      have hhd_eq : (parts[i - 1 + 1]'(by omega)).head h2 = emb17 p.head :=
        (list_head_eq_of_eq (by rw [hp_eq]; congr 1; omega) h2 (expandList_ne_nil p.ne_nil)).trans (expandList_head p.ne_nil)
      by_cases hq1 : parts[i - 1]'(by omega) = p0
      · have hlt := hA hq1; rw [hhd_eq] at hlt; unfold emb17 at hlt; unfold headSigB2; split_ifs at hlt ⊢ <;> simp only at hlt <;> omega
      · have hk := hC hq1; rw [hhd_eq] at hk; unfold IsKUV19 emb17 at hk; unfold headSigB2; split_ifs at hk ⊢ <;> simp only at hk <;> omega
    have htl_nd : ∀ i (hi : i + 1 < parts.length), ∀ p : DirPath adjB2, expandList p.verts = parts[i]'(by omega) → tailSigB2 p.tail ≠ 2 := by
      intro i hi p hp_eq; rcases hstep_bip i hi with ⟨h1, h2, _, hC⟩
      have htl_eq : (parts[i]'(by omega)).getLast h1 = tailEmb17 p.tail :=
        (list_getLast_eq_of_eq hp_eq.symm h1 (expandList_ne_nil p.ne_nil)).trans (expandList_getLast p.ne_nil)
      by_cases hq1 : parts[i]'(by omega) = p0
      · have h12 : tailEmb17 p.tail = (12 : Fin 19) := htl_eq.symm.trans ((list_getLast_eq_of_eq (hq1.trans hp0_eq) h1 (by simp)).trans (by simp))
        have hp0t : p.tail = (0 : Fin 17) := by
          by_contra hne0; unfold tailEmb17 at h12; simp only [hne0, ↓reduceIte] at h12; exact emb17_ne_12 _ h12
        rw [hp0t]; decide
      · have hk := hC hq1; rw [htl_eq] at hk
        by_cases hp0t : p.tail = (0 : Fin 17)
        · rw [hp0t]; decide
        · unfold tailEmb17 at hk; simp only [hp0t, ↓reduceIte] at hk
          unfold IsKUV19 emb17 at hk; unfold tailSigB2; split_ifs at hk ⊢ <;> simp only at hk <;> omega
    refine ⟨?_, ?_, ?_⟩
    · unfold countHead countPredHead; rw [Multiset.filter_map, Multiset.card_map]
      change (Fraw.paths.filter (fun p => headSigB2 p.head = 2)).card ≤ 1; rw [Finset.card_le_one]
      intro p1 hp1 p2 hp2
      have hp1' := Finset.mem_filter.mp hp1; have hp2' := Finset.mem_filter.mp hp2
      rcases List.getElem_of_mem ((hFraw_iff p1).mp hp1'.1) with ⟨i1, hi1, he1⟩
      rcases List.getElem_of_mem ((hFraw_iff p2).mp hp2'.1) with ⟨i2, hi2, he2⟩
      have hi10 : i1 = 0 := by by_contra h; exact hhd_nd i1 hi1 (Nat.pos_of_ne_zero h) p1 he1.symm hp1'.2
      have hi20 : i2 = 0 := by by_contra h; exact hhd_nd i2 hi2 (Nat.pos_of_ne_zero h) p2 he2.symm hp2'.2
      have hpeq : parts[i1] = parts[i2] := by congr 1; omega
      exact DirPath.ext (expandList_inj (he1.symm.trans (hpeq.trans he2)))
    · unfold countTail countPredTail; rw [Multiset.filter_map, Multiset.card_map]
      change (Fraw.paths.filter (fun p => tailSigB2 p.tail = 2)).card ≤ 1; rw [Finset.card_le_one]
      intro p1 hp1 p2 hp2
      have hp1' := Finset.mem_filter.mp hp1; have hp2' := Finset.mem_filter.mp hp2
      rcases List.getElem_of_mem ((hFraw_iff p1).mp hp1'.1) with ⟨i1, hi1, he1⟩
      rcases List.getElem_of_mem ((hFraw_iff p2).mp hp2'.1) with ⟨i2, hi2, he2⟩
      have hi1l : i1 + 1 = parts.length := by by_contra h; exact htl_nd i1 (by omega) p1 he1.symm hp1'.2
      have hi2l : i2 + 1 = parts.length := by by_contra h; exact htl_nd i2 (by omega) p2 he2.symm hp2'.2
      have hpeq : parts[i1] = parts[i2] := by congr 1; omega
      exact DirPath.ext (expandList_inj (he1.symm.trans (hpeq.trans he2)))
    · intro hmem; rw [Multiset.mem_map] at hmem; rcases hmem with ⟨p, hp, hpeq⟩
      rcases Prod.mk.inj hpeq with ⟨hph, hpt⟩
      rcases List.getElem_of_mem ((hFraw_iff p).mp hp) with ⟨i, hi, hei⟩
      have hi0 : i = 0 := by by_contra h; exact hhd_nd i hi (Nat.pos_of_ne_zero h) p hei.symm hph
      have hil : i + 1 = parts.length := by by_contra h; exact htl_nd i (by omega) p hei.symm hpt
      rcases List.getElem_of_mem hp0 with ⟨j, hj, hjp0⟩
      have hpp0 : expandList p.verts = p0 := hei.symm.trans ((by congr 1; omega : parts[i] = parts[j]).trans hjp0)
      have hlast : (expandList p.verts).getLast (expandList_ne_nil p.ne_nil) = (12 : Fin 19) :=
        (list_getLast_eq_of_eq (hpp0.trans hp0_eq) (expandList_ne_nil p.ne_nil) (by simp)).trans (by simp)
      rw [expandList_getLast p.ne_nil] at hlast
      have hp0t : p.tail = (0 : Fin 17) := by
        change tailEmb17 p.tail = (12 : Fin 19) at hlast
        by_contra hne0; unfold tailEmb17 at hlast; rw [if_neg hne0] at hlast; exact emb17_ne_12 _ hlast
      rw [hp0t] at hpt; exact (by decide : tailSigB2 0 ≠ 2) hpt
  let F : ValidB2Forest := ⟨Fraw, hF_tv⟩
  let glList : List F.val.paths := parts.attach.map fun x =>
    ⟨liftPath x.val x.property, by rw [hFraw_iff]; simpa [liftPath, hexp_con x.val x.property] using x.property⟩
  have hgl_map : glList.map (partOfPath F) = parts := by
    simp only [glList, List.map_map, Function.comp_def, partOfPath, liftPath]
    have hcongr : parts.attach.map (fun x => expandList (contractList x.val)) = parts.attach.map (fun x => id x.val) :=
      List.map_congr_left fun x _ => hexp_con x.val x.property
    rw [hcongr, List.attach_map_val, List.map_id]
  have hgl_nd : glList.Nodup := List.Nodup.of_map (partOfPath F) (hgl_map ▸ hparts_nd)
  have hgl_cov : ∀ o : F.val.paths, o ∈ glList := fun o => by
    have hm : partOfPath F o ∈ parts := (hFraw_iff o.val).mp o.property
    rw [← hgl_map, List.mem_map] at hm; rcases hm with ⟨o', ho', heq⟩; exact (partOfPath_inj F heq) ▸ ho'
  have hgl_ch : glList.IsChain (fun a b => BipartiteStep (tailB2 F a) (headB2 F b)) :=
    List.isChain_iff_getElem.mpr fun i hi => by
      have hlen : glList.length = parts.length := by simpa using congrArg List.length hgl_map
      rcases hstep_bip i (by omega) with ⟨h1, h2, hA, hC⟩
      set pa := glList[i]'(by omega)
      set pb := glList[i + 1]'hi
      have hgi : expandList pa.val.verts = parts[i]'(by omega) := by
        have h1' : (glList.map (partOfPath F))[i]'(by rw [List.length_map]; omega) = expandList pa.val.verts := List.getElem_map _
        rw [← h1']; simp only [hgl_map]
      have hgi1 : expandList pb.val.verts = parts[i + 1]'(by omega) := by
        have h1' : (glList.map (partOfPath F))[i + 1]'(by rw [List.length_map]; omega) = expandList pb.val.verts := List.getElem_map _
        rw [← h1']; simp only [hgl_map]
      have hhd : (parts[i + 1]'(by omega)).head h2 = emb17 pb.val.head :=
        (list_head_eq_of_eq hgi1.symm h2 (expandList_ne_nil pb.val.ne_nil)).trans (expandList_head pb.val.ne_nil)
      have htl : (parts[i]'(by omega)).getLast h1 = tailEmb17 pa.val.tail :=
        (list_getLast_eq_of_eq hgi.symm h1 (expandList_ne_nil pa.val.ne_nil)).trans (expandList_getLast pa.val.ne_nil)
      by_cases hq1 : parts[i]'(by omega) = p0
      · have hlt := hA hq1; rw [hhd] at hlt
        have h12 : tailEmb17 pa.val.tail = (12 : Fin 19) := htl.symm.trans ((list_getLast_eq_of_eq (hq1.trans hp0_eq) h1 (by simp)).trans (by simp))
        have hp0t : pa.val.tail = (0 : Fin 17) := by
          by_contra hne0; unfold tailEmb17 at h12; simp only [hne0, ↓reduceIte] at h12; exact emb17_ne_12 _ h12
        right; refine ⟨by unfold tailB2; rw [hp0t]; rfl, ?_⟩
        unfold headB2 headSigB2 endTypeOfFin3; unfold emb17 at hlt
        split_ifs at hlt ⊢ <;> simp only at hlt <;> first | rfl | omega
      · have hk := hC hq1; rw [htl, hhd] at hk
        have hp0t : pa.val.tail ≠ (0 : Fin 17) := fun h0 => by
          have h12 : (parts[i]'(by omega)).getLast h1 = (12 : Fin 19) := by rw [htl, h0]; rfl
          exact (hno0612 _ (List.getElem_mem _) hq1).2.2 (h12 ▸ List.getLast_mem h1)
        unfold tailEmb17 at hk; simp only [hp0t, ↓reduceIte] at hk
        unfold BipartiteStep tailB2 headB2 tailSigB2 headSigB2 endTypeOfFin3; unfold IsKUV19 emb17 at hk
        have hp0v : pa.val.tail.val ≠ 0 := fun h => hp0t (Fin.ext h)
        rcases hk with ⟨hL, hR⟩ | ⟨hL, hR⟩
        · left; split_ifs at hL hR ⊢ <;> simp only at hL hR <;> first | exact ⟨rfl, rfl⟩ | omega
        · right; split_ifs at hL hR ⊢ <;> simp only at hL hR <;> first | exact ⟨rfl, rfl⟩ | omega
  exact ⟨⟨F, ⟨glList, hgl_nd, hgl_cov, hgl_ch⟩⟩, hFraw_iff, hgl_map⟩

private noncomputable def h3SigmaToList (x : Σ F : ValidB2Forest, GluingList (headB2 F) (tailB2 F)) : H3List := by
  rcases x with ⟨F, g⟩
  let parts := g.val.map (partOfPath F)
  have hflat_nd : parts.flatten.Nodup := List.nodup_flatten.mpr
    ⟨fun q hq => by rcases List.mem_map.mp hq with ⟨p, _, rfl⟩; exact expandList_nodup p.val.nodup,
     List.pairwise_iff_getElem.mpr fun i j hi hj hlt => by
       have hnep : g.val[i]'(by simpa [parts] using hi) ≠ g.val[j]'(by simpa [parts] using hj) := fun h => by
         have := (List.Nodup.getElem_inj_iff g.property.1).mp h; omega
       simp only [parts, List.getElem_map, partOfPath]
       intro x hx1 hx2
       rw [mem_expandList_iff] at hx1 hx2
       have hne_val : (g.val[i]'(by simpa [parts] using hi)).val ≠ (g.val[j]'(by simpa [parts] using hj)).val :=
         fun h => hnep (Subtype.ext h)
       split_ifs at hx1 hx2
       · exact F.val.pairwise_disjoint _ (g.val[i]'(by simpa [parts] using hi)).property _ (g.val[j]'(by simpa [parts] using hj)).property hne_val hx1 hx2
       · exact F.val.pairwise_disjoint _ (g.val[i]'(by simpa [parts] using hi)).property _ (g.val[j]'(by simpa [parts] using hj)).property hne_val hx1 hx2⟩
  have hflat_cov : ∀ v : Fin 19, v ∈ parts.flatten := fun v => by
    by_cases h612 : v = (6 : Fin 19) ∨ v = (12 : Fin 19)
    · rcases F.val.cover (0 : Fin 17) (Finset.mem_univ _) with ⟨p, hp, h0p⟩
      exact List.mem_flatten.mpr ⟨expandList p.verts, List.mem_map.mpr ⟨⟨p, hp⟩, g.property.2.1 _, rfl⟩,
        (mem_expandList_iff p.verts v).mpr (by simp [h612, h0p])⟩
    · rcases F.val.cover (unemb17 v) (Finset.mem_univ _) with ⟨p, hp, hvp⟩
      exact List.mem_flatten.mpr ⟨expandList p.verts, List.mem_map.mpr ⟨⟨p, hp⟩, g.property.2.1 _, rfl⟩,
        (mem_expandList_iff p.verts v).mpr (by simp [h612, hvp])⟩
  have hsp : ∀ a b : F.val.paths, a ≠ b → BipartiteStep (tailB2 F a) (headB2 F b) →
      let u := (partOfPath F a).getLast (partOfPath_ne_nil F a)
      let v := (partOfPath F b).head (partOfPath_ne_nil F b)
      Edge5 u v ∧ cutB2 u v = true ∧ ¬ (u = (12 : Fin 19) ∧ v = (18 : Fin 19)) := fun a b hneab hbip => by
    have hu_eq : (partOfPath F a).getLast (partOfPath_ne_nil F a) = tailEmb17 a.val.tail := expandList_getLast a.val.ne_nil
    have hv_eq : (partOfPath F b).head (partOfPath_ne_nil F b) = emb17 b.val.head := expandList_head b.val.ne_nil
    dsimp only; rw [hu_eq, hv_eq]
    rcases hbip with ⟨hau, hbv⟩ | ⟨hav, hbu⟩
    · have ha_t : tailSigB2 a.val.tail = 0 := ((endTypeOfFin3_eq_iff _ .U).mp hau).symm
      have hb_h : headSigB2 b.val.head = 1 := ((endTypeOfFin3_eq_iff _ .V).mp hbv).symm
      have ha0 : a.val.tail ≠ (0 : Fin 17) := fun h => by rw [h] at ha_t; exact (by decide : tailSigB2 0 ≠ 0) ha_t
      have halt : a.val.tail.val < 6 := by unfold tailSigB2 at ha_t; split_ifs at ha_t <;> omega
      have hbge : 11 ≤ b.val.head.val := by unfold headSigB2 at hb_h; split_ifs at hb_h <;> omega
      have hta : tailEmb17 a.val.tail = emb17 a.val.tail := by simp [tailEmb17, ha0]
      rw [hta]
      have hea : (emb17 a.val.tail).val = a.val.tail.val := by unfold emb17; simp [halt]
      have heb : (emb17 b.val.head).val = b.val.head.val + 2 := by unfold emb17; split_ifs <;> simp only <;> omega
      refine ⟨by rw [edge5_iff]; omega, by simp only [cutB2, decide_eq_true_eq]; left; left; omega,
        fun ⟨h1, _⟩ => by have := congrArg Fin.val h1; simp [hea] at this; omega⟩
    · have ha_t : tailSigB2 a.val.tail = 1 := ((endTypeOfFin3_eq_iff _ .V).mp hav).symm
      have hb_h : headSigB2 b.val.head = 0 := ((endTypeOfFin3_eq_iff _ .U).mp hbu).symm
      have hblt : b.val.head.val < 6 := by unfold headSigB2 at hb_h; split_ifs at hb_h <;> omega
      have heb : (emb17 b.val.head).val = b.val.head.val := by unfold emb17; simp [hblt]
      by_cases ha0 : a.val.tail = (0 : Fin 17)
      · have hta : tailEmb17 a.val.tail = (12 : Fin 19) := by simp [tailEmb17, ha0]
        rw [hta]
        refine ⟨by rw [edge5_iff]; simp only [heb]; omega,
          by simp [cutB2], fun ⟨_, h2⟩ => by have := congrArg Fin.val h2; simp [heb] at this; omega⟩
      · have hage : 11 ≤ a.val.tail.val := by
          have ha0v : a.val.tail.val ≠ 0 := fun h => ha0 (Fin.ext h)
          unfold tailSigB2 at ha_t; split_ifs at ha_t <;> omega
        have hta : tailEmb17 a.val.tail = emb17 a.val.tail := by simp [tailEmb17, ha0]
        rw [hta]
        have hea : (emb17 a.val.tail).val = a.val.tail.val + 2 := by unfold emb17; split_ifs <;> simp only <;> omega
        refine ⟨by rw [edge5_iff]; omega, by simp only [cutB2, decide_eq_true_eq]; left; right; omega,
          fun ⟨h1, _⟩ => by have := congrArg Fin.val h1; simp [hea] at this; omega⟩
  have hparts_int : ∀ q ∈ parts, q.IsChain (fun a b => Edge5 a b ∧ cutB2 a b = false) := fun q hq => by
    rcases List.mem_map.mp hq with ⟨p, _, rfl⟩; exact expandList_isChain p.val.chain
  have hparts_e5 : parts.IsChain (fun p q => ∃ (hp : p ≠ []) (hq : q ≠ []), Edge5 (p.getLast hp) (q.head hq)) :=
    List.isChain_iff_getElem.mpr fun i hi => by
      have hi' : i + 1 < g.val.length := by simpa [parts] using hi
      have hneab : g.val[i]'(by omega) ≠ g.val[i + 1]'hi' := fun h => by
        have := (List.Nodup.getElem_inj_iff g.property.1).mp h; omega
      have hbip := List.isChain_iff_getElem.mp g.property.2.2 i hi'
      simp only [parts, List.getElem_map]
      exact ⟨partOfPath_ne_nil F _, partOfPath_ne_nil F _, (hsp _ _ hneab hbip).1⟩
  have hfl_e5 : parts.flatten.IsChain Edge5 := by
    have haux : ∀ qs : List (List (Fin 19)), (∀ q ∈ qs, q.IsChain Edge5) →
        qs.IsChain (fun p q => ∃ (hp : p ≠ []) (hq : q ≠ []), Edge5 (p.getLast hp) (q.head hq)) →
        qs.flatten.IsChain Edge5 := by
      intro qs; induction qs with
      | nil => intros; simp
      | cons q qs ih =>
        intro hint' hbnd'
        cases qs with
        | nil => simpa using hint' q (by simp)
        | cons r rs =>
          rcases List.isChain_cons_cons.mp hbnd' with ⟨⟨hqn, hrn, he5⟩, hrest⟩
          have htail := ih (fun x hx => hint' x (List.mem_cons_of_mem _ hx)) hrest
          have hqch := hint' q (by simp)
          rw [List.flatten_cons, List.isChain_append]
          refine ⟨hqch, htail, fun a ha b hb => ?_⟩
          have ha' : a = q.getLast hqn := Option.some.inj (ha.symm.trans (List.getLast?_eq_some_getLast hqn))
          have hrf : (r :: rs).flatten = r ++ rs.flatten := List.flatten_cons
          have hb' : b = r.head hrn := Option.some.inj (hb.symm.trans (by rw [hrf, List.head?_append_of_ne_nil _ hrn, List.head?_eq_some_head hrn]))
          rw [ha', hb']; exact he5
    exact haux parts (fun q hq => (hparts_int q hq).imp fun _ _ h => h.1) hparts_e5
  have h06_12 : HasEdge19 6 12 parts.flatten ∧ HasEdge19 0 6 parts.flatten := by
    rcases F.val.cover (0 : Fin 17) (Finset.mem_univ _) with ⟨p, hp, h0p⟩
    rcases List.append_of_mem h0p with ⟨l1, l2, hpeq⟩
    have hexp : expandList p.verts = expandList l1 ++ (0 : Fin 19) :: (6 : Fin 19) :: (12 : Fin 19) :: expandList l2 := by
      rw [hpeq, expandList_append]; simp [expandList, expandVert]
    have hmem : expandList p.verts ∈ parts := List.mem_map.mpr ⟨⟨p, hp⟩, g.property.2.1 _, rfl⟩
    set n1 := (expandList l1).length
    have hget0 : (expandList p.verts)[n1]'(by rw [hexp]; simp [n1]) = (0 : Fin 19) := by
      have h : (expandList l1 ++ (0 : Fin 19) :: (6 : Fin 19) :: (12 : Fin 19) :: expandList l2)[n1]'(by simp [n1]) = (0 : Fin 19) := by
        rw [List.getElem_append_right (le_refl _)]; simp [n1]
      simpa [hexp] using h
    have hget6 : (expandList p.verts)[n1 + 1]'(by rw [hexp]; simp [n1]) = (6 : Fin 19) := by
      have h : (expandList l1 ++ (0 : Fin 19) :: (6 : Fin 19) :: (12 : Fin 19) :: expandList l2)[n1 + 1]'(by simp [n1]) = (6 : Fin 19) := by
        rw [List.getElem_append_right (by omega)]; simp [n1]
      simpa [hexp] using h
    have hget12 : (expandList p.verts)[n1 + 2]'(by rw [hexp]; simp [n1]) = (12 : Fin 19) := by
      have h : (expandList l1 ++ (0 : Fin 19) :: (6 : Fin 19) :: (12 : Fin 19) :: expandList l2)[n1 + 2]'(by simp [n1]) = (12 : Fin 19) := by
        rw [List.getElem_append_right (by omega)]; simp [n1]
      simpa [hexp] using h
    refine ⟨hasEdge19_of_mem_flatten hmem ⟨n1 + 1, by rw [hexp]; simp [n1]; omega, hget6, hget12⟩,
            hasEdge19_of_mem_flatten hmem ⟨n1, by rw [hexp]; simp [n1], hget0, hget6⟩⟩
  have hno_1218 : ¬ HasEdge19 12 18 parts.flatten := by
    rintro ⟨j, hj, h1, h2⟩
    have hpair : ∀ (qs : List (List (Fin 19))) (idx : ℕ) (hidx : idx + 1 < qs.flatten.length),
        (∀ q ∈ qs, q.IsChain (fun a b => Edge5 a b ∧ cutB2 a b = false)) →
        qs.IsChain (fun p q => ∃ (hp : p ≠ []) (hq : q ≠ []), ¬ (p.getLast hp = (12 : Fin 19) ∧ q.head hq = (18 : Fin 19))) →
        ¬ (qs.flatten[idx]'(by omega) = (12 : Fin 19) ∧ qs.flatten[idx + 1]'hidx = (18 : Fin 19)) := by
      intro qs; induction qs with
      | nil => intro _ h; simp at h
      | cons q rs ih =>
        intro idx hidx hi_int hi_bnd ⟨he1, he2⟩
        simp only [List.flatten_cons] at hidx he1 he2
        by_cases hlt1 : idx + 1 < q.length
        · have hc := List.isChain_iff_getElem.mp (hi_int q (by simp)) idx hlt1
          rw [List.getElem_append_left (by omega : idx < q.length)] at he1
          rw [he1] at hc; exact Bool.noConfusion ((by simp [cutB2] : cutB2 12 _ = true).symm.trans hc.2)
        · by_cases hlt0 : idx < q.length
          · have hidx_eq : idx = q.length - 1 := by omega
            have hqn : q ≠ [] := List.ne_nil_of_length_pos (by omega)
            have hq_last : q.getLast hqn = (12 : Fin 19) := by
              rw [List.getLast_eq_getElem]
              rw [List.getElem_append_left hlt0] at he1
              simpa [hidx_eq] using he1
            cases rs with
            | nil => simp at hidx; omega
            | cons r rs' =>
              rcases List.isChain_cons_cons.mp hi_bnd with ⟨⟨_, hrn, hnb⟩, _⟩
              have hr_hd : r.head hrn = (18 : Fin 19) := by
                have h0 : (r :: rs').flatten[0]'(by simp only [List.length_append] at hidx; omega) = (18 : Fin 19) := by
                  rw [List.getElem_append_right (by omega : q.length ≤ idx + 1)] at he2
                  simpa [show idx + 1 - q.length = 0 by omega] using he2
                simpa [List.flatten_cons, List.getElem_append_left (List.length_pos_of_ne_nil hrn), List.head_eq_getElem] using h0
              exact hnb ⟨hq_last, hr_hd⟩
          · rw [List.getElem_append_right (by omega : q.length ≤ idx)] at he1
            rw [List.getElem_append_right (by omega : q.length ≤ idx + 1)] at he2
            exact ih (idx - q.length) (by simp only [List.length_append] at hidx; omega)
              (fun x hx => hi_int x (List.mem_cons_of_mem _ hx)) (List.IsChain.tail hi_bnd)
              ⟨he1, by simpa [show idx + 1 - q.length = idx - q.length + 1 by omega] using he2⟩
    exact hpair parts j hj hparts_int (List.isChain_iff_getElem.mpr fun i hi => by
      have hi' : i + 1 < g.val.length := by simpa [parts] using hi
      have hneab : g.val[i]'(by omega) ≠ g.val[i + 1]'hi' := fun h => by
        have := (List.Nodup.getElem_inj_iff g.property.1).mp h; omega
      have hbip := List.isChain_iff_getElem.mp g.property.2.2 i hi'
      simp only [parts, List.getElem_map]
      exact ⟨partOfPath_ne_nil F _, partOfPath_ne_nil F _, (hsp _ _ hneab hbip).2.2⟩) ⟨h1, h2⟩
  exact ⟨parts.flatten, hflat_nd, hflat_cov, hfl_e5, h06_12.1, h06_12.2, hno_1218⟩

private theorem h3SigmaToList_val (x : Σ F : ValidB2Forest, GluingList (headB2 F) (tailB2 F)) :
    (h3SigmaToList x).val = (x.2.val.map (partOfPath x.1)).flatten := by
  rcases x with ⟨F, g⟩; rfl

noncomputable def h3ListEquivSigma : H3List ≃ Σ F : ValidB2Forest, GluingList (headB2 F) (tailB2 F) where
  toFun L := (h3ListToSigmaAux L).val
  invFun x := h3SigmaToList x
  left_inv L := by
    apply Subtype.ext
    rw [h3SigmaToList_val, (h3ListToSigmaAux L).property.2, cutList_flatten]
  right_inv := fun ⟨F, g⟩ => by
    let parts := g.val.map (partOfPath F)
    have hLval : (h3SigmaToList ⟨F, g⟩).val = parts.flatten := h3SigmaToList_val ⟨F, g⟩
    have hcut : cutList cutB2 (h3SigmaToList ⟨F, g⟩).val = parts := by
      rw [hLval]
      exact cutList_flatten_eq cutB2 parts (fun q hq => by rcases List.mem_map.mp hq with ⟨p, _, rfl⟩; exact partOfPath_ne_nil F p)
        (fun q hq => by rcases List.mem_map.mp hq with ⟨p, _, rfl⟩; exact (expandList_isChain p.val.chain).imp fun _ _ h => h.2)
        (List.isChain_iff_getElem.mpr fun i hi => by
          have hi' : i + 1 < g.val.length := by simpa [parts] using hi
          have hbip := List.isChain_iff_getElem.mp g.property.2.2 i hi'
          simp only [parts, List.getElem_map]
          refine ⟨partOfPath_ne_nil F _, partOfPath_ne_nil F _, ?_⟩
          have hu_eq : (partOfPath F (g.val[i]'(by omega))).getLast (partOfPath_ne_nil F _) = tailEmb17 (g.val[i]'(by omega)).val.tail := expandList_getLast _
          have hv_eq : (partOfPath F (g.val[i + 1]'hi')).head (partOfPath_ne_nil F _) = emb17 (g.val[i + 1]'hi').val.head := expandList_head _
          rw [hu_eq, hv_eq]
          rcases hbip with ⟨hau, hbv⟩ | ⟨hav, hbu⟩
          · have ha_t : tailSigB2 (g.val[i]'(by omega)).val.tail = 0 := ((endTypeOfFin3_eq_iff _ .U).mp hau).symm
            have hb_h : headSigB2 (g.val[i + 1]'hi').val.head = 1 := ((endTypeOfFin3_eq_iff _ .V).mp hbv).symm
            have ha0 : (g.val[i]'(by omega)).val.tail ≠ 0 := fun h => by rw [h] at ha_t; exact (by decide : tailSigB2 0 ≠ 0) ha_t
            have halt : (g.val[i]'(by omega)).val.tail.val < 6 := by unfold tailSigB2 at ha_t; split_ifs at ha_t <;> omega
            have hbge : 11 ≤ (g.val[i + 1]'hi').val.head.val := by unfold headSigB2 at hb_h; split_ifs at hb_h <;> omega
            simp only [tailEmb17, ha0, ↓reduceIte, cutB2, decide_eq_true_eq]; left; left; unfold emb17; split_ifs <;> simp <;> omega
          · have ha_t : tailSigB2 (g.val[i]'(by omega)).val.tail = 1 := ((endTypeOfFin3_eq_iff _ .V).mp hav).symm
            have hb_h : headSigB2 (g.val[i + 1]'hi').val.head = 0 := ((endTypeOfFin3_eq_iff _ .U).mp hbu).symm
            have hblt : (g.val[i + 1]'hi').val.head.val < 6 := by unfold headSigB2 at hb_h; split_ifs at hb_h <;> omega
            by_cases ha0 : (g.val[i]'(by omega)).val.tail = 0
            · simp [tailEmb17, ha0, cutB2]
            · have ha0v : (g.val[i]'(by omega)).val.tail.val ≠ 0 := fun h => ha0 (Fin.ext h)
              have hage : 11 ≤ (g.val[i]'(by omega)).val.tail.val := by unfold tailSigB2 at ha_t; split_ifs at ha_t <;> omega
              simp only [tailEmb17, ha0, ↓reduceIte, cutB2, decide_eq_true_eq]; left; right; unfold emb17; split_ifs <;> simp <;> omega)
    have hF_eq : (h3ListToSigmaAux (h3SigmaToList ⟨F, g⟩)).val.1 = F := by
      apply Subtype.ext; apply LinearForest.ext; ext p
      rw [(h3ListToSigmaAux _).property.1, hcut]
      simp only [parts, List.mem_map, partOfPath]
      constructor
      · rintro ⟨pb, _, hpeq⟩
        have hveq : pb.val = p := DirPath.ext (expandList_inj hpeq)
        exact hveq ▸ pb.property
      · intro hp
        exact ⟨⟨p, hp⟩, g.property.2.1 _, rfl⟩
    have hcast : ∀ (F1 F2 : ValidB2Forest) (hF : F1 = F2) (g1 : GluingList (headB2 F1) (tailB2 F1))
        (g2 : GluingList (headB2 F2) (tailB2 F2)),
        g1.val.map (partOfPath F1) = g2.val.map (partOfPath F2) → HEq g1 g2 := fun F1 F2 hF => by
      subst hF; intro g1 g2 hm; exact heq_of_eq (Subtype.ext (List.map_injective_iff.mpr (partOfPath_inj F1) hm))
    exact Sigma.ext hF_eq (hcast _ F hF_eq _ g (((h3ListToSigmaAux _).property.2).trans hcut))

theorem sigOf_headB2_tailB2 (F : ValidB2Forest) :
    sigOf (headB2 F) (tailB2 F) = multisetToState8 0 (F.val.paths.val.map (fun p => (headSigB2 p.head, tailSigB2 p.tail))) := by
  have hcp : ∀ h t : EndType,
      countPair (headB2 F) (tailB2 F) h t =
        (F.val.paths.val.map (fun p => (headSigB2 p.head, tailSigB2 p.tail))).count (fin3OfEndType h, fin3OfEndType t) := by
    intro h t; unfold countPair
    rw [Multiset.count_eq_card_filter_eq, Multiset.filter_map, Multiset.card_map]
    change (Finset.univ.filter (fun p : F.val.paths => headB2 F p = h ∧ tailB2 F p = t)).card =
      (F.val.paths.filter (fun p => (fin3OfEndType h, fin3OfEndType t) = (headSigB2 p.head, tailSigB2 p.tail))).card
    refine Finset.card_bij (fun p _ => p.val) ?_ (fun _ _ _ _ heq => Subtype.ext heq) ?_
    · intro p hp
      have hp' := (Finset.mem_filter.mp hp).2
      rw [Finset.mem_filter]
      exact ⟨p.property, Prod.ext ((endTypeOfFin3_eq_iff _ _).mp hp'.1) ((endTypeOfFin3_eq_iff _ _).mp hp'.2)⟩
    · intro p hp
      have hp' := Finset.mem_filter.mp hp
      refine ⟨⟨p, hp'.1⟩, ?_, rfl⟩
      rw [Finset.mem_filter]
      rcases Prod.mk.inj hp'.2 with ⟨hh, ht⟩
      exact ⟨Finset.mem_univ _, (endTypeOfFin3_eq_iff _ _).mpr hh, (endTypeOfFin3_eq_iff _ _).mpr ht⟩
  apply State8.ext <;> simp only [sigOf, multisetToState8, hcp, fin3OfEndType, Nat.add_zero]

private theorem multiset_filter_card_fin3 (P : Fin 3 × Fin 3 → Prop) [DecidablePred P]
    (N : Multiset (Fin 3 × Fin 3)) :
    (N.filter P).card = ∑ p : Fin 3 × Fin 3, if P p then N.count p else 0 := by
  induction N using Multiset.induction_on with
  | empty => simp
  | cons x xs ih =>
    rw [Multiset.filter_cons]
    by_cases hx : P x
    · simp only [hx, ↓reduceIte, Multiset.card_add, Multiset.card_singleton, ih]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
      simp only [hx, ↓reduceIte, Multiset.count_cons_self]
      have hrest : ∑ y ∈ Finset.univ.erase x, (if P y then (x ::ₘ xs).count y else 0) =
          ∑ y ∈ Finset.univ.erase x, (if P y then xs.count y else 0) :=
        Finset.sum_congr rfl fun y hy => by rw [Multiset.count_cons_of_ne (Finset.ne_of_mem_erase hy)]
      rw [hrest]; omega
    · simp only [hx, ↓reduceIte, zero_add, ih]
      exact Finset.sum_congr rfl fun y _ => by
        by_cases hyx : y = x
        · subst hyx; simp [hx]
        · rw [Multiset.count_cons_of_ne hyx]

theorem h3_card_eq_prunedDP :
    (Finset.univ.filter (fun p : Equiv.Perm (Fin 19) =>
      (∀ i j : Fin 19, j.val + 1 = i.val → (5 : ℤ) < |((p i).val : ℤ) - ((p j).val : ℤ)|) ∧
      (∃ j : Fin 18, p j.castSucc = (6 : Fin 19) ∧ p j.succ = (12 : Fin 19)) ∧
      (∃ j : Fin 18, p j.castSucc = (0 : Fin 19) ∧ p j.succ = (6 : Fin 19)) ∧
      ¬ (∃ j : Fin 18, p j.castSucc = (12 : Fin 19) ∧ p j.succ = (18 : Fin 19)))).card =
    ∑ M ∈ (prunedDP schedB2 keepB2 17).support,
      prunedDP schedB2 keepB2 17 M * closeKUV (multisetToState8 0 M) := by
  classical
  have h1 : (Finset.univ.filter (fun p : Equiv.Perm (Fin 19) =>
      (∀ i j : Fin 19, j.val + 1 = i.val → (5 : ℤ) < |((p i).val : ℤ) - ((p j).val : ℤ)|) ∧
      (∃ j : Fin 18, p j.castSucc = (6 : Fin 19) ∧ p j.succ = (12 : Fin 19)) ∧
      (∃ j : Fin 18, p j.castSucc = (0 : Fin 19) ∧ p j.succ = (6 : Fin 19)) ∧
      ¬ (∃ j : Fin 18, p j.castSucc = (12 : Fin 19) ∧ p j.succ = (18 : Fin 19)))).card = Fintype.card H3Perm := by
    exact (Fintype.card_subtype _).symm
  rw [h1, Fintype.card_congr h3PermEquivList, Fintype.card_congr h3ListEquivSigma, Fintype.card_sigma]
  have hgl_card : ∀ F : ValidB2Forest,
      Fintype.card (GluingList (headB2 F) (tailB2 F)) =
        closeKUV (multisetToState8 0 (F.val.paths.val.map (fun p => (headSigB2 p.head, tailSigB2 p.tail)))) := fun F => by
    rw [← sigOf_headB2_tailB2 F]
    have hpos : 0 < Fintype.card F.val.paths := by
      rcases F.val.cover (0 : Fin 17) (Finset.mem_univ _) with ⟨p, hp, _⟩
      exact @Fintype.card_pos _ _ ⟨⟨p, hp⟩⟩
    refine card_gluingList_eq_closeKUV (headB2 F) (tailB2 F) hpos ?_ ?_ ?_
    · intro p ⟨hh, ht⟩
      apply F.property.2.2; rw [Multiset.mem_map]
      refine ⟨p.val, p.property, Prod.ext ?_ ?_⟩
      · exact ((endTypeOfFin3_eq_iff _ .dead).mp hh).symm
      · exact ((endTypeOfFin3_eq_iff _ .dead).mp ht).symm
    · rw [sigOf_headB2_tailB2 F]; unfold multisetToState8; dsimp only
      have hH := F.property.1; unfold countHead countPredHead at hH
      rw [multiset_filter_card_fin3] at hH; simp [Fintype.sum_prod_type, Fin.sum_univ_three] at hH; omega
    · rw [sigOf_headB2_tailB2 F]; unfold multisetToState8; dsimp only
      have hT := F.property.2.1; unfold countTail countPredTail at hT
      rw [multiset_filter_card_fin3] at hT; simp [Fintype.sum_prod_type, Fin.sum_univ_three] at hT; omega
  simp_rw [hgl_card]
  let proj : ValidB2Forest → Multiset (Fin 3 × Fin 3) := fun F => F.val.paths.val.map (fun p => (headSigB2 p.head, tailSigB2 p.tail))
  let S_all : Finset (Multiset (Fin 3 × Fin 3)) := (prunedDP schedB2 keepB2 17).support ∪ Finset.univ.image proj
  have hfib : (∑ F : ValidB2Forest, closeKUV (multisetToState8 0 (proj F))) =
      ∑ M ∈ S_all, (Finset.univ.filter (fun F : ValidB2Forest => proj F = M)).card * closeKUV (multisetToState8 0 M) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := proj) (fun F _ => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ F)))]
    exact Finset.sum_congr rfl fun M _ => by
      rw [Finset.sum_congr rfl (fun F hF => by rw [(Finset.mem_filter.mp hF).2]), Finset.sum_const, smul_eq_mul]
  rw [hfib]
  have hcnt : ∀ M ∈ S_all, (Finset.univ.filter (fun F : ValidB2Forest => proj F = M)).card = prunedDP schedB2 keepB2 17 M := fun M _ => by
    by_cases hval : termValidB2 M
    · rw [prunedDP_terminal_eq_forestCount schedB2 termValidB2 keepB2 keepB2_of_canReach M hval]
      unfold forestCount; rw [← Fintype.card_subtype]
      let eCast := LinearForest.cast (adj := adjB2) (prefixSet_full orderB2)
      exact Fintype.card_congr
        { toFun := fun ⟨F, hF⟩ => ⟨eCast.symm F.val, by simpa [forestProj, schedB2, proj, eCast, LinearForest.cast] using hF⟩
          invFun := fun ⟨F, hF⟩ =>
            have hF' : (eCast F).paths.val.map (fun p => (headSigB2 p.head, tailSigB2 p.tail)) = M := by
              simpa [forestProj, schedB2, eCast, LinearForest.cast] using hF
            ⟨⟨eCast F, hF'.symm ▸ hval⟩, hF'⟩
          left_inv := fun ⟨F, _⟩ => Subtype.ext (Subtype.ext (eCast.apply_symm_apply F.val))
          right_inv := fun ⟨F, _⟩ => Subtype.ext (eCast.symm_apply_apply F) }
    · have h0 : prunedDP schedB2 keepB2 17 M = 0 := by
        unfold prunedDP; rw [filterDist_apply]; have hk : keepB2 17 M = false := by simp [keepB2, termValidB2] at hval ⊢; exact hval
        simp [hk]
      rw [h0, Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro F _ hF; exact hval (hF ▸ F.property)
  rw [Finset.sum_congr rfl fun M hM => by rw [hcnt M hM]]
  exact (Finset.sum_subset Finset.subset_union_left fun M _ hnot => by rw [Finsupp.notMem_support_iff.mp hnot, Nat.zero_mul]).symm


private theorem finsupp_sum_eq_single {α : Type*} [DecidableEq α] (d : α →₀ ℕ)
    (f : α → ℕ) (q0 : α) (c0 : ℕ)
    (h0 : ∀ q, q ≠ q0 → f q = 0) (hq : f q0 = c0) :
    (∑ q ∈ d.support, d q * f q) = c0 * d q0 := by
  by_cases hm : q0 ∈ d.support
  · rw [Finset.sum_eq_single q0 (fun q _ hne => by rw [h0 q hne, Nat.mul_zero]) (fun hn => absurd hm hn), hq, Nat.mul_comm]
  · rw [Finset.sum_eq_zero (fun q hq' => by rw [h0 q (fun h => hm (h ▸ hq')), Nat.mul_zero]),
        Finsupp.notMem_support_iff.mp hm, Nat.mul_zero]

private theorem stepDist_infoU_eq (wH wT : Fin 3) (d : Multiset (Fin 3 × Fin 3) →₀ ℕ)
    (M : Multiset (Fin 3 × Fin 3)) :
    stepDist infoU infoU wH wT d M = if (wH, wT) ∈ M then d (M.erase (wH, wT)) else 0 := by
  rw [stepDist_apply]
  have hraw : ∀ Q : Multiset (Fin 3 × Fin 3),
      (rawTransitions infoU infoU wH wT Q).count M = if (wH, wT) ::ₘ Q = M then 1 else 0 := fun Q => by
    unfold rawTransitions infoU
    simp only [Bool.false_eq_true, false_and, Multiset.filter_false, Multiset.map_zero,
      Multiset.add_zero, Multiset.map_id', Multiset.count_singleton]
    by_cases h : (wH, wT) ::ₘ Q = M <;> simp [h, Ne.symm]
  simp_rw [hraw]
  by_cases hm : (wH, wT) ∈ M
  · simp only [hm, ↓reduceIte]
    have heq := finsupp_sum_eq_single d (fun Q => if (wH, wT) ::ₘ Q = M then 1 else 0) (M.erase (wH, wT)) 1
      (fun Q hne => by
        simp only [ite_eq_right_iff]; intro hcons
        exact absurd (by rw [← hcons, Multiset.erase_cons_head]) hne)
      (by simp [Multiset.cons_erase hm])
    simpa using heq
  · simp only [hm, ↓reduceIte]
    exact Finset.sum_eq_zero fun Q _ => by
      have hne : (wH, wT) ::ₘ Q ≠ M := fun h => hm (h ▸ Multiset.mem_cons_self _ _)
      simp [hne]

private noncomputable def stB2 (t w : Fin 3) (g : Multiset (Fin 3 × Fin 3) → ℕ) (M : Multiset (Fin 3 × Fin 3)) : ℕ :=
  let E := M.erase
  (if (w, w) ∈ M then g (E (w, w)) else 0) +
  ∑ a : Fin 3, (
    (if (a, w) ∈ M then (M.count (a, t) + 1) * g (E (a, w) + {(a, t)}) else 0) +
    (if (w, a) ∈ M then (M.count (t, a) + 1) * g (E (w, a) + {(t, a)}) else 0) +
    ∑ d : Fin 3, if (a, d) ∈ M then
      let Q := E (a, d) + {(a, t)} + {(t, d)}
      Q.count (a, t) * (Q.count (t, d) - (if a = t ∧ d = t then 1 else 0)) * g Q
    else 0)

private theorem stepDist_eq_stB2 (t w : Fin 3) (hne : t ≠ w) (d : Multiset (Fin 3 × Fin 3) →₀ ℕ)
    (M : Multiset (Fin 3 × Fin 3)) :
    stepDist (fun a => (a == t, a)) (fun a => (a == t, a)) w w d M = stB2 t w (fun Q => d Q) M := by
  rw [stepDist_apply]
  simp_rw [rawTransitions_fin3_count t w]
  simp only [Nat.mul_add, Finset.sum_add_distrib]
  have hp1 : (∑ Q ∈ d.support, d Q * (if (w, w) ::ₘ Q = M then 1 else 0)) =
      if (w, w) ∈ M then d (M.erase (w, w)) else 0 := by
    by_cases hm : (w, w) ∈ M
    · simp only [hm, ↓reduceIte]
      simpa using finsupp_sum_eq_single d (fun Q => if (w, w) ::ₘ Q = M then 1 else 0) (M.erase (w, w)) 1
        (fun Q hnq => by simp only [ite_eq_right_iff]; intro h; exact absurd (by rw [← h, Multiset.erase_cons_head]) hnq)
        (by simp [Multiset.cons_erase hm])
    · simp only [hm, ↓reduceIte]
      exact Finset.sum_eq_zero fun Q _ => by simp [show (w, w) ::ₘ Q ≠ M from fun h => hm (h ▸ Multiset.mem_cons_self _ _)]
  have hp2 : (∑ Q ∈ d.support, d Q * ∑ x : Fin 3 × Fin 3, if (x.1, w) ::ₘ Q.erase x = M then (if x.2 = t then Q.count x else 0) else 0) =
      ∑ a : Fin 3, if (a, w) ∈ M then (M.count (a, t) + 1) * d (M.erase (a, w) + {(a, t)}) else 0 := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro a _
    have hkill : ∀ b : Fin 3, b ≠ t →
        (∑ Q ∈ d.support, d Q * (if (a, w) ::ₘ Q.erase (a, b) = M then (if b = t then Q.count (a, b) else 0) else 0)) = 0 :=
      fun b hb => Finset.sum_eq_zero fun Q _ => by simp [hb]
    rw [Finset.sum_eq_single t (fun b _ hb => hkill b hb) (fun h => absurd (Finset.mem_univ t) h)]
    simp only [↓reduceIte]
    by_cases hm : (a, w) ∈ M
    · simp only [hm, ↓reduceIte]
      have hne_pair : (a, t) ≠ (a, w) := fun h => hne (Prod.mk.inj h).2
      refine finsupp_sum_eq_single d (fun Q => if (a, w) ::ₘ Q.erase (a, t) = M then Q.count (a, t) else 0)
        (M.erase (a, w) + {(a, t)}) (M.count (a, t) + 1) (fun Q hnq => ?_) ?_
      · by_cases heq : (a, w) ::ₘ Q.erase (a, t) = M
        · simp only [heq, ↓reduceIte]
          by_contra hc
          have hmem : (a, t) ∈ Q := Multiset.count_pos.mp (Nat.pos_of_ne_zero hc)
          have hQ : Q = M.erase (a, w) + {(a, t)} := by
            have := congrArg (Multiset.erase · (a, w)) heq
            rw [Multiset.erase_cons_head] at this
            rw [← this, add_comm, Multiset.singleton_add, Multiset.cons_erase hmem]
          exact hnq hQ
        · simp [heq]
      · have her : (M.erase (a, w) + {(a, t)}).erase (a, t) = M.erase (a, w) := by
          rw [add_comm, Multiset.singleton_add, Multiset.erase_cons_head]
        rw [her, Multiset.cons_erase hm, if_pos rfl, Multiset.count_add, Multiset.count_erase_of_ne hne_pair,
          Multiset.count_singleton_self]
    · simp only [hm, ↓reduceIte]
      exact Finset.sum_eq_zero fun Q _ => by simp [show (a, w) ::ₘ Q.erase (a, t) ≠ M from fun h => hm (h ▸ Multiset.mem_cons_self _ _)]
  have hp3 : (∑ Q ∈ d.support, d Q * ∑ x : Fin 3 × Fin 3, if (w, x.2) ::ₘ Q.erase x = M then (if x.1 = t then Q.count x else 0) else 0) =
      ∑ a : Fin 3, if (w, a) ∈ M then (M.count (t, a) + 1) * d (M.erase (w, a) + {(t, a)}) else 0 := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm, Fintype.sum_prod_type_right]
    apply Finset.sum_congr rfl; intro a _
    have hkill : ∀ b : Fin 3, b ≠ t →
        (∑ Q ∈ d.support, d Q * (if (w, a) ::ₘ Q.erase (b, a) = M then (if b = t then Q.count (b, a) else 0) else 0)) = 0 :=
      fun b hb => Finset.sum_eq_zero fun Q _ => by simp [hb]
    rw [Finset.sum_eq_single t (fun b _ hb => hkill b hb) (fun h => absurd (Finset.mem_univ t) h)]
    simp only [↓reduceIte]
    by_cases hm : (w, a) ∈ M
    · simp only [hm, ↓reduceIte]
      have hne_pair : (t, a) ≠ (w, a) := fun h => hne (Prod.mk.inj h).1
      refine finsupp_sum_eq_single d (fun Q => if (w, a) ::ₘ Q.erase (t, a) = M then Q.count (t, a) else 0)
        (M.erase (w, a) + {(t, a)}) (M.count (t, a) + 1) (fun Q hnq => ?_) ?_
      · by_cases heq : (w, a) ::ₘ Q.erase (t, a) = M
        · simp only [heq, ↓reduceIte]
          by_contra hc
          have hmem : (t, a) ∈ Q := Multiset.count_pos.mp (Nat.pos_of_ne_zero hc)
          have hQ : Q = M.erase (w, a) + {(t, a)} := by
            have := congrArg (Multiset.erase · (w, a)) heq
            rw [Multiset.erase_cons_head] at this
            rw [← this, add_comm, Multiset.singleton_add, Multiset.cons_erase hmem]
          exact hnq hQ
        · simp [heq]
      · have her : (M.erase (w, a) + {(t, a)}).erase (t, a) = M.erase (w, a) := by
          rw [add_comm, Multiset.singleton_add, Multiset.erase_cons_head]
        rw [her, Multiset.cons_erase hm, if_pos rfl, Multiset.count_add, Multiset.count_erase_of_ne hne_pair,
          Multiset.count_singleton_self]
    · simp only [hm, ↓reduceIte]
      exact Finset.sum_eq_zero fun Q _ => by simp [show (w, a) ::ₘ Q.erase (t, a) ≠ M from fun h => hm (h ▸ Multiset.mem_cons_self _ _)]
  have hp4 : (∑ Q ∈ d.support, d Q * ∑ x : Fin 3 × Fin 3, ∑ y : Fin 3 × Fin 3,
        if x.2 = t ∧ y.1 = t ∧ (x.1, y.2) ::ₘ (Q.erase x).erase y = M then
          Q.count x * (if y = x then Q.count x - 1 else Q.count y) else 0) =
      ∑ a : Fin 3, ∑ b : Fin 3, if (a, b) ∈ M then
        let Q := M.erase (a, b) + {(a, t)} + {(t, b)}
        Q.count (a, t) * (Q.count (t, b) - (if a = t ∧ b = t then 1 else 0)) * d Q
      else 0 := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro a _
    rw [Finset.sum_eq_single t (fun c _ hc => Finset.sum_eq_zero fun Q _ => Finset.sum_eq_zero fun y _ => by simp [hc])
      (fun h => absurd (Finset.mem_univ t) h)]
    rw [Finset.sum_comm, Fintype.sum_prod_type_right]
    apply Finset.sum_congr rfl; intro b _
    rw [Finset.sum_eq_single t (fun e _ he => Finset.sum_eq_zero fun Q _ => by simp [he])
      (fun h => absurd (Finset.mem_univ t) h)]
    have hyx : ∀ Q : Multiset (Fin 3 × Fin 3),
        (if ((t, b) : Fin 3 × Fin 3) = (a, t) then Q.count (a, t) - 1 else Q.count (t, b)) =
        Q.count (t, b) - (if a = t ∧ b = t then 1 else 0) := fun Q => by
      by_cases h : a = t ∧ b = t
      · rcases h with ⟨rfl, rfl⟩; simp
      · have hne' : ((t, b) : Fin 3 × Fin 3) ≠ (a, t) := fun heq => h ⟨(Prod.mk.inj heq).1.symm, (Prod.mk.inj heq).2⟩
        simp [h, hne']
    simp only [true_and, hyx]
    by_cases hm : (a, b) ∈ M
    · simp only [hm, ↓reduceIte]
      set Q0 : Multiset (Fin 3 × Fin 3) := M.erase (a, b) + {(a, t)} + {(t, b)}
      refine finsupp_sum_eq_single d
        (fun Q => if (a, b) ::ₘ (Q.erase (a, t)).erase (t, b) = M then Q.count (a, t) * (Q.count (t, b) - if a = t ∧ b = t then 1 else 0) else 0)
        Q0 (Q0.count (a, t) * (Q0.count (t, b) - if a = t ∧ b = t then 1 else 0)) (fun Q hnq => ?_) ?_
      · by_cases heq : (a, b) ::ₘ (Q.erase (a, t)).erase (t, b) = M
        · simp only [heq, ↓reduceIte]
          by_contra hc
          have hpos := Nat.pos_of_ne_zero hc
          have h1 : 0 < Q.count (a, t) := Nat.pos_of_mul_pos_right hpos
          have h2 : 0 < Q.count (t, b) - (if a = t ∧ b = t then 1 else 0) := Nat.pos_of_mul_pos_left hpos
          have hm1 : (a, t) ∈ Q := Multiset.count_pos.mp h1
          have hm2 : (t, b) ∈ Q.erase (a, t) := by
            rw [← Multiset.count_pos]
            by_cases hab : a = t ∧ b = t
            · rcases hab with ⟨rfl, rfl⟩; rw [Multiset.count_erase_self]; simp at h2; omega
            · have hne' : ((t, b) : Fin 3 × Fin 3) ≠ (a, t) := fun he => hab ⟨(Prod.mk.inj he).1.symm, (Prod.mk.inj he).2⟩
              rw [Multiset.count_erase_of_ne hne']; simp [hab] at h2; exact h2
          have hQ : Q = Q0 := by
            have := congrArg (Multiset.erase · (a, b)) heq
            rw [Multiset.erase_cons_head] at this
            dsimp only [Q0]; rw [← this]
            rw [add_assoc, add_comm ({(a, t)} : Multiset _), ← add_assoc]
            rw [add_comm _ ({(t, b)} : Multiset _), Multiset.singleton_add, Multiset.cons_erase hm2]
            rw [add_comm _ ({(a, t)} : Multiset _), Multiset.singleton_add, Multiset.cons_erase hm1]
          exact hnq hQ
        · simp [heq]
      · have her : (Q0.erase (a, t)).erase (t, b) = M.erase (a, b) := by
          dsimp only [Q0]
          rw [Multiset.erase_comm, add_comm _ ({(t, b)} : Multiset _), Multiset.singleton_add, Multiset.erase_cons_head]
          rw [add_comm _ ({(a, t)} : Multiset _), Multiset.singleton_add, Multiset.erase_cons_head]
        rw [her, Multiset.cons_erase hm, if_pos rfl]
    · simp only [hm, ↓reduceIte]
      exact Finset.sum_eq_zero fun Q _ => by simp [show (a, b) ::ₘ (Q.erase (a, t)).erase (t, b) ≠ M from fun h => hm (h ▸ Multiset.mem_cons_self _ _)]
  rw [hp1, hp2, hp3, hp4]; unfold stB2; simp only [Finset.sum_add_distrib, add_assoc]

private theorem ok_eq_prunedDP (f : ℕ → Multiset (Fin 3 × Fin 3) → ℕ)
    (hf0 : ∀ M, f 0 M = if M = 0 then 1 else 0)
    (hfs : ∀ s < 17, ∀ M, f (s + 1) M =
      let l := 1 + ([3, 6, 9, 12, 15, 16].countP (Nat.blt s))
      if M.countP (·.1 = 2) ≤ l ∧ M.countP (·.2 = 2) ≤ l ∧ (s = 16 → (2, 2) ∉ M) then
        (if s = 0 then (if (0, 1) ∈ M then f 0 (M.erase (0, 1)) else 0)
         else if s ∈ [1, 4, 7, 10, 13] then (if (0, 0) ∈ M then f s (M.erase (0, 0)) else 0)
         else if s ∈ [2, 5, 8, 11, 14] then stB2 0 2 (f s) M
         else stB2 2 1 (f s) M)
      else 0) :
    ∀ s ≤ 17, ∀ M, f s M = prunedDP schedB2 keepB2 s M := by
  have hrem : ∀ s : Fin 17, remFlagCount canConsumeB2 17 (s.val + 1) = [3, 6, 9, 12, 15, 16].countP (Nat.blt s.val) := by decide
  intro s hs
  induction s with
  | zero =>
    intro M; rw [hf0]; unfold prunedDP; rw [filterDist_apply]
    by_cases hM : M = 0
    · subst hM
      have hk : keepB2 0 0 = true := by decide
      simp [hk]
    · simp [Finsupp.single_eq_of_ne hM, hM]
  | succ s ih =>
    have hs17 : s < 17 := Nat.lt_of_succ_le hs
    have ih' : f s = fun Q => prunedDP schedB2 keepB2 s Q := funext (ih (Nat.le_of_lt hs17))
    intro M; rw [hfs s hs17 M]; dsimp only
    unfold prunedDP; rw [filterDist_apply]
    have hch : M.countP (·.1 = 2) = countHead (2 : Fin 3) M := Multiset.countP_eq_card_filter _ M
    have hct : M.countP (·.2 = 2) = countTail (2 : Fin 3) M := Multiset.countP_eq_card_filter _ M
    have hkeep_iff : (keepB2 (s + 1) M = true) ↔
        (M.countP (·.1 = 2) ≤ 1 + [3, 6, 9, 12, 15, 16].countP (Nat.blt s) ∧
         M.countP (·.2 = 2) ≤ 1 + [3, 6, 9, 12, 15, 16].countP (Nat.blt s) ∧
         (s = 16 → ((2 : Fin 3), (2 : Fin 3)) ∉ M)) := by
      have hr := hrem ⟨s, hs17⟩; dsimp only at hr
      unfold keepB2; rw [hch, hct, ← hr]
      by_cases h16 : s = 16
      · subst h16; simp [show remFlagCount canConsumeB2 17 17 = 0 by decide]
      · have hlt : s + 1 < 17 := by omega
        simp [hlt, h16]
    by_cases hcond : M.countP (·.1 = 2) ≤ 1 + [3, 6, 9, 12, 15, 16].countP (Nat.blt s) ∧
        M.countP (·.2 = 2) ≤ 1 + [3, 6, 9, 12, 15, 16].countP (Nat.blt s) ∧
        (s = 16 → ((2 : Fin 3), (2 : Fin 3)) ∉ M)
    · rw [if_pos hcond, if_pos (hkeep_iff.mpr hcond)]
      have hcases : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨
          s = 8 ∨ s = 9 ∨ s = 10 ∨ s = 11 ∨ s = 12 ∨ s = 13 ∨ s = 14 ∨ s = 15 ∨ s = 16 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false, Nat.reduceEqDiff, ↓reduceIte, or_true]
      · rw [ih']; exact (stepDist_infoU_eq 0 1 _ M).symm
      · rw [ih']; exact (stepDist_infoU_eq 0 0 _ M).symm
      · rw [ih']; exact (stepDist_eq_stB2 0 2 (by decide) _ M).symm
      · rw [ih']; exact (stepDist_eq_stB2 2 1 (by decide) _ M).symm
      · rw [ih']; exact (stepDist_infoU_eq 0 0 _ M).symm
      · rw [ih']; exact (stepDist_eq_stB2 0 2 (by decide) _ M).symm
      · rw [ih']; exact (stepDist_eq_stB2 2 1 (by decide) _ M).symm
      · rw [ih']; exact (stepDist_infoU_eq 0 0 _ M).symm
      · rw [ih']; exact (stepDist_eq_stB2 0 2 (by decide) _ M).symm
      · rw [ih']; exact (stepDist_eq_stB2 2 1 (by decide) _ M).symm
      · rw [ih']; exact (stepDist_infoU_eq 0 0 _ M).symm
      · rw [ih']; exact (stepDist_eq_stB2 0 2 (by decide) _ M).symm
      · rw [ih']; exact (stepDist_eq_stB2 2 1 (by decide) _ M).symm
      · rw [ih']; exact (stepDist_infoU_eq 0 0 _ M).symm
      · rw [ih']; exact (stepDist_eq_stB2 0 2 (by decide) _ M).symm
      · rw [ih']; exact (stepDist_eq_stB2 2 1 (by decide) _ M).symm
      · rw [ih']; exact (stepDist_eq_stB2 2 1 (by decide) _ M).symm
    · rw [if_neg hcond, if_neg (mt hkeep_iff.mp hcond)]

private theorem K_eq_ofKey9 (k : ℕ) :
    (∑ a : Fin 3, ∑ b : Fin 3, Multiset.replicate ((k / 8 ^ (3 * a.val + b.val)) % 8) (a, b)) = ofKey9 k := by
  simp only [Fin.sum_univ_three, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, ofKey9]
  norm_num only
  simp only [Nat.div_one, add_assoc]

private theorem prunedDP_17_count_lt8 {M : Multiset (Fin 3 × Fin 3)}
    (hM : M ∈ (prunedDP schedB2 keepB2 17).support) (p : Fin 3 × Fin 3) : M.count p < 8 := by
  have hpos : 0 < unprunedDP schedB2 17 M := by
    have h1 := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hM)
    have h2 := prunedDP_le_unprunedDP schedB2 keepB2 17 M; omega
  rw [unprunedDP_eq_forestCount schedB2 17 le_rfl M] at hpos
  rcases Fintype.card_pos_iff.mp hpos with ⟨⟨F, hF⟩⟩
  rw [← hF]; unfold forestProj schedB2; dsimp only
  have hle1 : (F.paths.val.map (fun q => (headSigB2 q.head, tailSigB2 q.tail))).count p ≤
      (F.paths.filter (fun q => headSigB2 q.head = p.1)).card := by
    rw [Multiset.count_eq_card_filter_eq, Multiset.filter_map, Multiset.card_map]
    change (F.paths.filter (fun q => p = (headSigB2 q.head, tailSigB2 q.tail))).card ≤ _
    exact Finset.card_le_card fun q hq => by
      have hq' := Finset.mem_filter.mp hq
      exact Finset.mem_filter.mpr ⟨hq'.1, (Prod.mk.inj hq'.2).1.symm⟩
  have hle2 : (F.paths.filter (fun q => headSigB2 q.head = p.1)).card ≤
      (Finset.univ.filter (fun v : Fin 17 => headSigB2 v = p.1)).card := by
    refine Finset.card_le_card_of_injOn (fun q => q.head) ?_ ?_
    · intro q hq
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩
    · intro q1 hq1 q2 hq2 heq
      dsimp only at heq
      by_contra hne
      exact F.pairwise_disjoint q1 (Finset.mem_filter.mp hq1).1 q2 (Finset.mem_filter.mp hq2).1 hne
        q1.head_mem (by rw [heq]; exact q2.head_mem)
  have hle3 : (Finset.univ.filter (fun v : Fin 17 => headSigB2 v = p.1)).card < 8 :=
    (show ∀ a : Fin 3, (Finset.univ.filter (fun v : Fin 17 => headSigB2 v = a)).card < 8 by decide) p.1
  omega

private noncomputable def rfB2 (m r : ℕ) : ℕ := ∏ i ∈ Finset.range r, (m + i)

private noncomputable def coreB2 (a b c d x y : ℕ) : ℕ :=
  if a + y = d + x then a.factorial * d.factorial * rfB2 (a + 1 - x) c * rfB2 (a + y) b else 0

private noncomputable def cwsB2 (a b c d x u v : ℕ) : ℕ :=
  if u + v = 0 then
    if a + b + c + d = 0 then 1
    else a * coreB2 (a - 1) b c d x 1 + b * coreB2 a (b - 1) c d x 1 +
         c * coreB2 a b (c - 1) d x 0 + d * coreB2 a b c (d - 1) x 0
  else coreB2 a b c d x u

private noncomputable def clsB2 (M : Multiset (Fin 3 × Fin 3)) : ℕ :=
  let a := M.count (0, 0); let b := M.count (0, 1); let c := M.count (1, 0); let d := M.count (1, 1)
  let su := M.count (2, 0); let ut := M.count (0, 2); let sv := M.count (2, 1); let vt := M.count (1, 2)
  if a + b + c + d + su + ut + sv + vt = 0 then 0
  else if su + sv = 0 then
    if a + b + c + d + ut + vt = 1 then 1
    else a * cwsB2 (a - 1) b c d 0 ut vt + b * cwsB2 a (b - 1) c d 1 ut vt +
         c * cwsB2 a b (c - 1) d 0 ut vt + d * cwsB2 a b c (d - 1) 1 ut vt
  else cwsB2 a b c d sv ut vt

private theorem coreB2_eq_coreKUV (a b c d x y : ℕ) (hx : x ≤ 1) (hy : y ≤ 1) :
    coreB2 a b c d x y = coreKUV a b c d (decide (x = 1)) (decide (y = 1)) := by
  have hd0 : decide (0 = 1) = false := by decide
  have hd1 : decide (1 = 1) = true := by decide
  unfold coreB2 rfB2
  rcases (show x = 0 ∨ x = 1 by omega) with rfl | rfl <;> rcases (show y = 0 ∨ y = 1 by omega) with rfl | rfl
  · rw [hd0]; simp only [coreKUV, rf_eq_prod, Nat.add_zero, Nat.sub_zero]
  · rw [hd0, hd1]; simp only [coreKUV, rf_eq_prod, Nat.add_zero, Nat.sub_zero]
    by_cases h : a + 1 = d
    · rw [if_pos h, if_pos h.symm, h]
    · rw [if_neg h, if_neg (Ne.symm h)]
  · rw [hd1, hd0]; simp only [coreKUV, rf_eq_prod, Nat.add_zero, Nat.add_sub_cancel]
  · rw [hd1]; simp only [coreKUV, rf_eq_prod, Nat.add_sub_cancel]
    by_cases h : a + 1 = d + 1
    · have h' : a = d := by omega
      rw [if_pos h, if_pos h']
    · have h' : a ≠ d := by omega
      rw [if_neg h, if_neg h']

private theorem cwsB2_eq_closeWithStart (a b c d x u v : ℕ) (hx : x ≤ 1) (huv : u + v ≤ 1) :
    cwsB2 a b c d x u v = closeWithStart a b c d (decide (x = 1)) u v := by
  have hmul0 : ∀ n z : ℕ, (if n = 0 then 0 else n * z) = n * z := fun n z => by cases n <;> simp
  have hd0 : decide (0 = 1) = false := by decide
  have hd1 : decide (1 = 1) = true := by decide
  unfold cwsB2 closeWithStart
  by_cases h0 : u + v = 0
  · simp only [h0, ↓reduceIte]
    by_cases hab : a + b + c + d = 0
    · simp [hab]
    · simp only [hab, ↓reduceIte, hmul0]
      rw [coreB2_eq_coreKUV (a - 1) b c d x 1 hx (by omega),
          coreB2_eq_coreKUV a (b - 1) c d x 1 hx (by omega),
          coreB2_eq_coreKUV a b (c - 1) d x 0 hx (by omega),
          coreB2_eq_coreKUV a b c (d - 1) x 0 hx (by omega), hd0, hd1]
  · simp only [h0, ↓reduceIte]
    exact coreB2_eq_coreKUV a b c d x u hx (by omega)

private theorem clsB2_eq_closeKUV (M : Multiset (Fin 3 × Fin 3))
    (hstart : M.count (2, 0) + M.count (2, 1) ≤ 1)
    (hend : M.count (0, 2) + M.count (1, 2) ≤ 1) :
    clsB2 M = closeKUV (multisetToState8 0 M) := by
  have hmul0 : ∀ n z : ℕ, (if n = 0 then 0 else n * z) = n * z := fun n z => by cases n <;> simp
  have hd0 : decide (0 = 1) = false := by decide
  have hd1 : decide (1 = 1) = true := by decide
  unfold clsB2 closeKUV multisetToState8 State8.totalComps
  dsimp only; simp only [Nat.add_zero]
  set a := M.count (0, 0); set b := M.count (0, 1); set c := M.count (1, 0); set d := M.count (1, 1)
  set su := M.count (2, 0); set ut := M.count (0, 2); set sv := M.count (2, 1); set vt := M.count (1, 2)
  by_cases htot : a + b + c + d + su + ut + sv + vt = 0
  · simp [htot]
  · simp only [htot, ↓reduceIte]
    by_cases hs0 : su + sv = 0
    · have hsu0 : su = 0 := by omega
      have hsv0 : sv = 0 := by omega
      simp only [hs0, ↓reduceIte]
      simp only [hsu0, hsv0, Nat.add_zero]
      by_cases htot1 : a + b + c + d + ut + vt = 1
      · simp [htot1]
      · simp only [htot1, ↓reduceIte, hmul0]
        rw [cwsB2_eq_closeWithStart (a - 1) b c d 0 ut vt (by omega) hend,
            cwsB2_eq_closeWithStart a (b - 1) c d 1 ut vt (by omega) hend,
            cwsB2_eq_closeWithStart a b (c - 1) d 0 ut vt (by omega) hend,
            cwsB2_eq_closeWithStart a b c (d - 1) 1 ut vt (by omega) hend, hd0, hd1]
    · simp only [hs0, ↓reduceIte]
      exact cwsB2_eq_closeWithStart a b c d sv ut vt (by omega) hend

private theorem h3_r1_h1_aux
    (f : ℕ → Multiset (Fin 3 × Fin 3) → ℕ)
    (hf0 : ∀ M, f 0 M = if M = 0 then 1 else 0)
    (hfs : ∀ s < 17, ∀ M, f (s + 1) M =
      let l := 1 + ([3, 6, 9, 12, 15, 16].countP (Nat.blt s))
      if M.countP (·.1 = 2) ≤ l ∧ M.countP (·.2 = 2) ≤ l ∧ (s = 16 → (2, 2) ∉ M) then
        (if s = 0 then (if (0, 1) ∈ M then f 0 (M.erase (0, 1)) else 0)
         else if s ∈ [1, 4, 7, 10, 13] then (if (0, 0) ∈ M then f s (M.erase (0, 0)) else 0)
         else if s ∈ [2, 5, 8, 11, 14] then stB2 0 2 (f s) M
         else stB2 2 1 (f s) M)
      else 0) :
    (Finset.univ.filter fun p : Equiv.Perm (Fin 19) =>
      (∀ i j : Fin 19, j.1 + 1 = i.1 → (5 : ℤ) < |((p i).1 : ℤ) - ((p j).1 : ℤ)|) ∧
      (∃ j : Fin 18, p j.castSucc = 6 ∧ p j.succ = 12) ∧
      (∃ j : Fin 18, p j.castSucc = 0 ∧ p j.succ = 6) ∧
      ¬ (∃ j : Fin 18, p j.castSucc = 12 ∧ p j.succ = 18)).card =
    ∑ k ∈ Finset.range 134217728,
      f 17 (∑ a : Fin 3, ∑ b : Fin 3, Multiset.replicate ((k / 8 ^ (3 * a.1 + b.1)) % 8) (a, b)) *
        clsB2 (∑ a : Fin 3, ∑ b : Fin 3, Multiset.replicate ((k / 8 ^ (3 * a.1 + b.1)) % 8) (a, b)) := by
  have hfeq : ∀ M, f 17 M = prunedDP schedB2 keepB2 17 M := ok_eq_prunedDP f hf0 hfs 17 le_rfl
  rw [h3_card_eq_prunedDP]
  let d := prunedDP schedB2 keepB2 17
  have hkeep17 : ∀ M ∈ d.support, M.count (2, 0) + M.count (2, 1) ≤ 1 ∧ M.count (0, 2) + M.count (1, 2) ≤ 1 := by
    intro M hM
    have hnz : d M ≠ 0 := Finsupp.mem_support_iff.mp hM
    have hk : keepB2 17 M = true := by
      by_contra hf; apply hnz; unfold d prunedDP; rw [filterDist_apply, Bool.eq_false_iff.mpr hf]; simp
    unfold keepB2 at hk; simp only [lt_self_iff_false, ↓reduceIte, decide_eq_true_eq] at hk
    have hcH : M.count (2, 0) + M.count (2, 1) ≤ countHead (2 : Fin 3) M := by
      unfold countHead countPredHead
      rw [multiset_filter_card_fin3]
      simp [Fintype.sum_prod_type, Fin.sum_univ_three]
    have hcT : M.count (0, 2) + M.count (1, 2) ≤ countTail (2 : Fin 3) M := by
      unfold countTail countPredTail
      rw [multiset_filter_card_fin3]
      simp [Fintype.sum_prod_type, Fin.sum_univ_three]
    omega
  have hsum_eq : (∑ M ∈ d.support, d M * closeKUV (multisetToState8 0 M)) =
      ∑ k ∈ Finset.range 134217728, d (ofKey9 k) * closeKUV (multisetToState8 0 (ofKey9 k)) := by
    have hsub : d.support.image pack9M ⊆ Finset.range 134217728 := fun k hk => by
      rcases Finset.mem_image.mp hk with ⟨M, hM, rfl⟩
      exact Finset.mem_range.mpr (pack9M_lt (prunedDP_17_count_lt8 hM))
    rw [← Finset.sum_subset hsub (fun k hk hnot => by
      have h0 : d (ofKey9 k) = 0 := by
        by_contra hnz
        have hmem : ofKey9 k ∈ d.support := Finsupp.mem_support_iff.mpr hnz
        exact hnot (Finset.mem_image.mpr ⟨ofKey9 k, hmem, pack9M_ofKey9 (Finset.mem_range.mp hk)⟩)
      rw [h0, Nat.zero_mul])]
    rw [Finset.sum_image (fun M1 hM1 M2 hM2 heq => by
      rw [← ofKey9_pack9M (prunedDP_17_count_lt8 hM1), ← ofKey9_pack9M (prunedDP_17_count_lt8 hM2), heq])]
    exact Finset.sum_congr rfl fun M hM => by rw [ofKey9_pack9M (prunedDP_17_count_lt8 hM)]
  rw [hsum_eq]
  apply Finset.sum_congr rfl; intro k _
  rw [K_eq_ofKey9 k, hfeq (ofKey9 k)]
  by_cases h0 : d (ofKey9 k) = 0
  · change d (ofKey9 k) * _ = d (ofKey9 k) * _
    rw [h0, Nat.zero_mul, Nat.zero_mul]
  · have hm : ofKey9 k ∈ d.support := Finsupp.mem_support_iff.mpr h0
    have hst := hkeep17 (ofKey9 k) hm
    rw [clsB2_eq_closeKUV (ofKey9 k) hst.1 hst.2]

theorem h3_r1_h1_main : OMA.R_oeis_a179967_R1_H3_R1_H3_R1.H1 :=
  fun f ⟨hf0, hfs⟩ => h3_r1_h1_aux f hf0 hfs


end A179967N5H3

theorem A179967N5H3.h3_r1_h3_r1_h1 : OMA.R_oeis_a179967_R1_H3_R1_H3_R1.H1 :=
  A179967N5H3.h3_r1_h1_main
