import Conjectures.FiveFlow.EightCycleFarkasCertificate.Basic
import Conjectures.FiveFlow.EightCycleFarkasCertificate.OrbitWitness

namespace Conjectures.FiveFlow.EightCycleFarkasCertificateAux

open Finset
open scoped Classical

def maskOf (B : Finset (Fin 8)) : Nat := ∑ i ∈ B, 2 ^ i.val

private def bitSum (n : ℕ) (P : ℕ → Prop) [DecidablePred P] : ℕ :=
  ∑ k ∈ Finset.range n, if P k then 2 ^ k else 0

private lemma bitSum_lt (n : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    bitSum n P < 2 ^ n := by
  induction n with
  | zero => simp [bitSum]
  | succ n ih =>
    rw [bitSum, Finset.sum_range_succ]
    change bitSum n P + (if P n then 2 ^ n else 0) < 2 ^ (n + 1)
    rw [pow_succ']
    split_ifs <;> omega

private lemma bitSum_div_mod (n : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ∀ k : ℕ, k < n → (bitSum n P / 2 ^ k) % 2 = if P k then 1 else 0 := by
  induction n with
  | zero => intro k hk; omega
  | succ n ih =>
    intro k hk
    rw [bitSum, Finset.sum_range_succ]
    change (bitSum n P + if P n then 2 ^ n else 0) / 2 ^ k % 2 = if P k then 1 else 0
    have hlt := bitSum_lt n P
    by_cases hkn : k = n
    · subst hkn
      have hdiv : bitSum k P / 2 ^ k = 0 := Nat.div_eq_of_lt hlt
      split_ifs with hp
      · rw [Nat.add_div_right _ (pow_pos (by decide) k), hdiv]
      · rw [add_zero, hdiv]
    · have hkn' : k < n := by omega
      have ihk := ih k hkn'
      by_cases hpn : P n
      · simp only [hpn, ↓reduceIte]
        have hexp : 2 ^ n = 2 ^ k * (2 * 2 ^ (n - 1 - k)) := by
          rw [← pow_succ', ← Nat.pow_add]
          congr 1
          omega
        rw [hexp, Nat.add_mul_div_left _ _ (pow_pos (by decide) k)]
        rw [Nat.add_mul_mod_self_left]
        exact ihk
      · simp only [hpn, ↓reduceIte, add_zero]
        exact ihk

private lemma maskOf_eq_bitSum (B : Finset (Fin 8)) :
    maskOf B = bitSum 8 (fun k => ∃ h : k < 8, (⟨k, h⟩ : Fin 8) ∈ B) := by
  dsimp [maskOf, bitSum]
  rw [← Finset.sum_filter (p := fun k => ∃ h : k < 8, (⟨k, h⟩ : Fin 8) ∈ B)]
  refine Finset.sum_bij (fun i _ => i.val) ?_ ?_ ?_ ?_
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.isLt, ⟨i.isLt, hi⟩⟩
  · intro a _ b _ hab
    exact Fin.ext hab
  · intro k hk
    obtain ⟨_, h, hmem⟩ := Finset.mem_filter.mp hk
    exact ⟨⟨k, h⟩, hmem, rfl⟩
  · intro _ _; rfl

lemma maskOf_testBit (B : Finset (Fin 8)) (i : Fin 8) :
    (maskOf B / 2 ^ i.val) % 2 = if i ∈ B then 1 else 0 := by
  rw [maskOf_eq_bitSum, bitSum_div_mod 8 _ i.val i.isLt]
  have heq : (∃ h : i.val < 8, (⟨i.val, h⟩ : Fin 8) ∈ B) ↔ i ∈ B := by
    constructor
    · rintro ⟨_, hm⟩; exact hm
    · intro hm; exact ⟨i.isLt, hm⟩
  simp only [heq]

lemma maskOf_inj {B₁ B₂ : Finset (Fin 8)} (h : maskOf B₁ = maskOf B₂) : B₁ = B₂ := by
  ext i
  have h1 := maskOf_testBit B₁ i
  have h2 := maskOf_testBit B₂ i
  rw [h] at h1
  have h3 : (if i ∈ B₁ then 1 else 0) = (if i ∈ B₂ then 1 else 0) := h1.symm.trans h2
  split_ifs at h3 with a b <;> simp_all

def insertSorted (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertSorted x ys

def sortNats : List Nat → List Nat
  | [] => []
  | x :: xs => insertSorted x (sortNats xs)

private lemma mem_insertSorted {x y : Nat} {xs : List Nat} :
    y ∈ insertSorted x xs ↔ y = x ∨ y ∈ xs := by
  induction xs with
  | nil => simp [insertSorted]
  | cons z zs ih =>
    dsimp [insertSorted]
    split_ifs
    · simp only [List.mem_cons]
    · simp only [List.mem_cons, ih]; tauto

private lemma mem_sortNats {x : Nat} {xs : List Nat} :
    x ∈ sortNats xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [sortNats]
  | cons y ys ih =>
    simp [sortNats, mem_insertSorted, ih]

private lemma nodup_insertSorted {x : Nat} {xs : List Nat} (hx : x ∉ xs) (hn : xs.Nodup) :
    (insertSorted x xs).Nodup := by
  induction xs with
  | nil => simp [insertSorted]
  | cons y ys ih =>
    dsimp [insertSorted]
    split_ifs
    · exact List.nodup_cons.mpr ⟨hx, hn⟩
    · refine List.nodup_cons.mpr ⟨?_, ih (fun h => hx (by simp [h])) hn.of_cons⟩
      intro hm
      rcases mem_insertSorted.mp hm with rfl | hys
      · exact hx (by simp)
      · exact (List.nodup_cons.mp hn).1 hys

def allSublists : List Nat → List (List Nat)
  | [] => [[]]
  | x :: xs =>
    let s := allSublists xs
    s ++ s.map (x :: ·)

def allNonemptySublists (xs : List Nat) : List (List Nat) :=
  (allSublists xs).filter (fun s => !s.isEmpty)

def sumPow2 (xs : List Nat) : Nat := (xs.map (fun x => 2 ^ x)).sum

def genPartMasksFuel : ℕ → List Nat → List (List Nat)
  | 0, [] => [[]]
  | 0, _ => []
  | _ + 1, [] => [[]]
  | _ + 1, [_] => []
  | fuel + 1, b :: rest =>
    (allNonemptySublists rest).flatMap fun sub =>
      let rem' := rest.filter (fun x => !sub.contains x)
      let m := sumPow2 (b :: sub)
      (genPartMasksFuel fuel rem').map (fun tail => insertSorted m tail)

private lemma mem_allSublists_of_filter (xs : List Nat) (p : Nat → Bool) :
    xs.filter p ∈ allSublists xs := by
  induction xs with
  | nil => simp [allSublists]
  | cons y ys ih =>
    simp only [allSublists, List.filter_cons, List.mem_append, List.mem_map]
    cases p y
    · exact Or.inl ih
    · exact Or.inr ⟨ys.filter p, ih, rfl⟩

private lemma mem_allNonemptySublists_of_filter {xs : List Nat} {p : Nat → Bool}
    (hne : (xs.filter p).isEmpty = false) :
    xs.filter p ∈ allNonemptySublists xs := by
  simp only [allNonemptySublists, List.mem_filter, Bool.not_eq_true']
  exact ⟨mem_allSublists_of_filter xs p, hne⟩

def blockToFinset (b : List (Fin 8)) : Finset (Fin 8) := b.toFinset

def blocksToFinset (bl : List (List (Fin 8))) : Finset (Finset (Fin 8)) :=
  (bl.map blockToFinset).toFinset

def partRepFinsets : List (Finset (Finset (Fin 8))) :=
  partRepLists.map blocksToFinset

def partRepMasks : List (List Nat) :=
  partRepLists.map (fun bl => sortNats (bl.map (fun b => sumPow2 (b.map (fun i => i.val)))))

private lemma partRepMasksLit_eq : partRepMasksLit = partRepMasks := by
  decide

private lemma maskOf_blockToFinset {b : List (Fin 8)} (hnd : b.Nodup) :
    maskOf (blockToFinset b) = sumPow2 (b.map (fun i => i.val)) := by
  dsimp [maskOf, blockToFinset, sumPow2]
  rw [List.sum_toFinset _ hnd, List.map_map]
  rfl

def FinsetFromNats (rem : List Nat) : Finset (Fin 8) :=
  (Finset.univ : Finset (Fin 8)).filter (fun i => i.val ∈ rem)

def IsSubPart2 (S : Finset (Fin 8)) (P : Finset (Finset (Fin 8))) : Prop :=
  (∀ B ∈ P, 2 ≤ B.card ∧ B ⊆ S) ∧
  (∀ B ∈ P, ∀ C ∈ P, B ≠ C → Disjoint B C) ∧
  (∀ i ∈ S, ∃ B ∈ P, i ∈ B)

private lemma isPart2_iff_isSubPart2 {P : Finset (Finset (Fin 8))} :
    IsPart2 P ↔ IsSubPart2 (FinsetFromNats [0, 1, 2, 3, 4, 5, 6, 7]) P := by
  have huniv : FinsetFromNats [0, 1, 2, 3, 4, 5, 6, 7] = Finset.univ := by
    ext i
    simp only [FinsetFromNats, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    fin_cases i <;> decide
  rw [huniv]
  simp only [IsPart2, IsSubPart2, Finset.subset_univ, and_true, Finset.mem_univ, forall_true_left]

private lemma sumPow2_filter_eq_maskOf {rem : List Nat} (hnd : rem.Nodup) (hlt : ∀ x ∈ rem, x < 8)
    {B : Finset (Fin 8)} (hBS : B ⊆ FinsetFromNats rem) :
    sumPow2 (rem.filter (fun x => decide (∃ h : x < 8, (⟨x, h⟩ : Fin 8) ∈ B))) = maskOf B := by
  dsimp [sumPow2, maskOf]
  have hndf : (rem.filter (fun x => decide (∃ h : x < 8, (⟨x, h⟩ : Fin 8) ∈ B))).Nodup :=
    hnd.filter _
  rw [← List.sum_toFinset _ hndf]
  refine Finset.sum_bij (fun x hx => ⟨x, hlt x (List.mem_filter.mp (List.mem_toFinset.mp hx)).1⟩) ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨_, hex⟩ := List.mem_filter.mp (List.mem_toFinset.mp hx)
    rw [decide_eq_true_eq] at hex
    exact hex.2
  · intro a _ b _ hab
    exact congrArg Fin.val hab
  · intro i hi
    have his := hBS hi
    simp only [FinsetFromNats, Finset.mem_filter, Finset.mem_univ, true_and] at his
    refine ⟨i.val, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨his, ?_⟩), Fin.eta i i.isLt⟩
    rw [decide_eq_true_eq]
    exact ⟨i.isLt, hi⟩
  · intro _ _; rfl

private lemma mem_genPartMasksFuel_aux :
    ∀ (n : ℕ) (rem : List Nat), rem.length ≤ n → rem.Nodup → (∀ x ∈ rem, x < 8) →
      ∀ (P : Finset (Finset (Fin 8))), IsSubPart2 (FinsetFromNats rem) P →
        ∃ L ∈ genPartMasksFuel n rem, L.Nodup ∧ (∀ m, m ∈ L ↔ m ∈ P.image maskOf) := by
  intro n
  induction n with
  | zero =>
    intro rem hlen _ _ P hP
    have hrem : rem = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    subst hrem
    have hS : FinsetFromNats [] = ∅ := by ext i; simp [FinsetFromNats]
    have hPe : P = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.mpr fun B hB => ?_
      obtain ⟨h2, hsub⟩ := hP.1 B hB
      rw [hS, Finset.subset_empty] at hsub
      subst hsub
      simp at h2
    subst hPe
    exact ⟨[], by simp [genPartMasksFuel], List.nodup_nil, by simp⟩
  | succ n ih =>
    intro rem hlen hnd hlt P hP
    rcases rem with _ | ⟨b, rest⟩
    · have hS : FinsetFromNats [] = ∅ := by ext i; simp [FinsetFromNats]
      have hPe : P = ∅ := by
        refine Finset.eq_empty_iff_forall_notMem.mpr fun B hB => ?_
        obtain ⟨h2, hsub⟩ := hP.1 B hB
        rw [hS, Finset.subset_empty] at hsub
        subst hsub
        simp at h2
      subst hPe
      exact ⟨[], by simp [genPartMasksFuel], List.nodup_nil, by simp⟩
    · rcases rest with _ | ⟨c, rest'⟩
      · exfalso
        have hb8 : b < 8 := hlt b (by simp)
        have hbS : (⟨b, hb8⟩ : Fin 8) ∈ FinsetFromNats [b] := by
          simp [FinsetFromNats]
        obtain ⟨B, hBP, hbB⟩ := hP.2.2 ⟨b, hb8⟩ hbS
        obtain ⟨hB2, hBS⟩ := hP.1 B hBP
        have hScard : (FinsetFromNats [b]).card ≤ 1 := by
          have : FinsetFromNats [b] ⊆ ({⟨b, hb8⟩} : Finset (Fin 8)) := by
            intro j hj
            simp only [FinsetFromNats, Finset.mem_filter, Finset.mem_univ, true_and,
              List.mem_singleton] at hj
            simp only [Finset.mem_singleton]
            exact Fin.ext hj
          exact (Finset.card_le_card this).trans (by simp)
        have := (Finset.card_le_card hBS).trans hScard
        omega
      · set rest0 := c :: rest'
        have hb8 : b < 8 := hlt b (by simp)
        have hbS : (⟨b, hb8⟩ : Fin 8) ∈ FinsetFromNats (b :: rest0) := by
          simp [FinsetFromNats]
        obtain ⟨B, hBP, hbB⟩ := hP.2.2 ⟨b, hb8⟩ hbS
        obtain ⟨hB2, hBS⟩ := hP.1 B hBP
        let p : Nat → Bool := fun x => decide (∃ h : x < 8, (⟨x, h⟩ : Fin 8) ∈ B)
        let sub := rest0.filter p
        have hsub_ne : sub.isEmpty = false := by
          by_contra hmt
          have hsub_nil : sub = [] := List.isEmpty_iff.mp (by simpa using hmt)
          have hBsub : B ⊆ {⟨b, hb8⟩} := by
            intro j hj
            have hjS := hBS hj
            simp only [FinsetFromNats, Finset.mem_filter, Finset.mem_univ, true_and,
              List.mem_cons] at hjS
            rcases hjS with hj_eq | hj_rest
            · simp only [Finset.mem_singleton]
              exact Fin.ext hj_eq
            · exfalso
              have hin : j.val ∈ sub := by
                refine List.mem_filter.mpr ⟨hj_rest, ?_⟩
                rw [decide_eq_true_eq]
                exact ⟨j.isLt, hj⟩
              rw [hsub_nil] at hin
              simp at hin
          have := Finset.card_le_card hBsub
          simp at this
          omega
        have hsub_mem := mem_allNonemptySublists_of_filter hsub_ne
        let rem' := rest0.filter (fun x => !sub.contains x)
        have hrem'_len : rem'.length ≤ n := by
          have h1 : rem'.length ≤ rest0.length := List.length_filter_le _ _
          have h2 : (b :: rest0).length ≤ n + 1 := hlen
          simp only [List.length_cons] at h2
          omega
        have hrem'_nd : rem'.Nodup := (List.nodup_cons.mp hnd).2.filter _
        have hrem'_lt : ∀ x ∈ rem', x < 8 := fun x hx =>
          hlt x (List.mem_cons_of_mem b (List.mem_filter.mp hx).1)
        have hrem'_iff : ∀ x, x ∈ rem' ↔ x ∈ rest0 ∧ ¬ p x := by
          intro x
          simp only [rem', List.mem_filter, Bool.not_eq_true', List.contains_eq_mem,
            decide_eq_false_iff_not, sub]
          constructor
          · rintro ⟨hx, hnot⟩
            exact ⟨hx, fun hp => hnot ⟨hx, hp⟩⟩
          · rintro ⟨hx, hnp⟩
            exact ⟨hx, fun ⟨_, hp⟩ => hnp hp⟩
        have hS'_eq : FinsetFromNats rem' = FinsetFromNats (b :: rest0) \ B := by
          ext i
          simp only [FinsetFromNats, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
            true_and, hrem'_iff, List.mem_cons]
          constructor
          · rintro ⟨hi_rest, hnp⟩
            refine ⟨Or.inr hi_rest, fun hiB => hnp ?_⟩
            simp only [p, decide_eq_true_eq]
            exact ⟨i.isLt, hiB⟩
          · rintro ⟨hi_or, hi_nB⟩
            rcases hi_or with hi_eq | hi_rest
            · exfalso
              have : i = ⟨b, hb8⟩ := Fin.ext hi_eq
              rw [this] at hi_nB
              exact hi_nB hbB
            · refine ⟨hi_rest, fun hp => hi_nB ?_⟩
              simp only [p, decide_eq_true_eq] at hp
              exact hp.2
        have hP'_sub : IsSubPart2 (FinsetFromNats rem') (P.erase B) := by
          rw [hS'_eq]
          refine ⟨fun C hC => ?_, fun C hC D hD hCD => ?_, fun i hi => ?_⟩
          · obtain ⟨hCB, hCP⟩ := Finset.mem_erase.mp hC
            obtain ⟨h2, hCS⟩ := hP.1 C hCP
            refine ⟨h2, Finset.subset_sdiff.mpr ⟨hCS, hP.2.1 C hCP B hBP hCB⟩⟩
          · exact hP.2.1 C (Finset.mem_erase.mp hC).2 D (Finset.mem_erase.mp hD).2 hCD
          · obtain ⟨hiS, hinB⟩ := Finset.mem_sdiff.mp hi
            obtain ⟨C, hCP, hiC⟩ := hP.2.2 i hiS
            refine ⟨C, Finset.mem_erase.mpr ⟨?_, hCP⟩, hiC⟩
            rintro rfl
            exact hinB hiC
        obtain ⟨L', hL'_mem, hL'_nd, hL'_iff⟩ :=
          ih rem' hrem'_len hrem'_nd hrem'_lt (P.erase B) hP'_sub
        have hmb_filter : (b :: rest0).filter p = b :: sub := by
          have hpb : p b = true := by
            simp only [p, decide_eq_true_eq]
            exact ⟨hb8, hbB⟩
          rw [List.filter_cons, hpb]
          rfl
        have hm_eq : sumPow2 (b :: sub) = maskOf B := by
          rw [← hmb_filter]
          exact sumPow2_filter_eq_maskOf hnd hlt hBS
        have hm_not_L' : maskOf B ∉ L' := by
          intro hmem
          obtain ⟨C, hCP', hCm⟩ := Finset.mem_image.mp ((hL'_iff (maskOf B)).mp hmem)
          have hCB := maskOf_inj hCm
          rw [hCB] at hCP'
          exact (Finset.mem_erase.mp hCP').1 rfl
        refine ⟨insertSorted (sumPow2 (b :: sub)) L', ?_, ?_, ?_⟩
        · change insertSorted (sumPow2 (b :: sub)) L' ∈
            (allNonemptySublists rest0).flatMap fun sub =>
              (genPartMasksFuel n (rest0.filter (fun x => !sub.contains x))).map
                (fun tail => insertSorted (sumPow2 (b :: sub)) tail)
          simp only [List.mem_flatMap, List.mem_map]
          exact ⟨sub, hsub_mem, L', hL'_mem, rfl⟩
        · rw [hm_eq]
          exact nodup_insertSorted hm_not_L' hL'_nd
        · intro m
          rw [mem_insertSorted, hm_eq, hL'_iff]
          constructor
          · rintro (rfl | hm')
            · exact Finset.mem_image_of_mem maskOf hBP
            · obtain ⟨C, hCP', rfl⟩ := Finset.mem_image.mp hm'
              exact Finset.mem_image_of_mem maskOf (Finset.mem_erase.mp hCP').2
          · intro hmP
            obtain ⟨C, hCP, rfl⟩ := Finset.mem_image.mp hmP
            by_cases hCB : C = B
            · subst hCB; exact Or.inl rfl
            · exact Or.inr (Finset.mem_image_of_mem maskOf (Finset.mem_erase.mpr ⟨hCB, hCP⟩))

def actMask (r : Bool) (s : Fin 8) (m : Nat) : Nat :=
  ((List.finRange 8).map (fun i => if (m / 2 ^ i.val) % 2 == 1 then 2 ^ (dihPerm r s i).val else 0)).sum

def actPartMasks (r : Bool) (s : Fin 8) (L : List Nat) : List Nat :=
  sortNats (L.map (actMask r s))

private lemma actMask_maskOf (r : Bool) (s : Fin 8) (B : Finset (Fin 8)) :
    actMask r s (maskOf B) = maskOf (B.image (dihPerm r s)) := by
  dsimp only [actMask]
  rw [← Fin.sum_univ_def (fun i : Fin 8 =>
    if (maskOf B / 2 ^ i.val) % 2 == 1 then 2 ^ (dihPerm r s i).val else 0)]
  have hterm : (fun i : Fin 8 =>
      if (maskOf B / 2 ^ i.val) % 2 == 1 then 2 ^ (dihPerm r s i).val else 0) =
      (fun i : Fin 8 => if i ∈ B then 2 ^ (dihPerm r s i).val else 0) := by
    ext i
    rw [maskOf_testBit B i]
    split_ifs <;> simp_all
  rw [hterm, ← Finset.sum_filter]
  have hflt : (Finset.univ : Finset (Fin 8)).filter (· ∈ B) = B := by ext i; simp
  rw [hflt]
  dsimp only [maskOf]
  rw [Finset.sum_image]
  intro a _ b _ hab
  exact (dihPerm r s).injective hab

def dihIdx (r : Bool) (s : Nat) (i : Nat) : Nat :=
  let j := (i + s) % 8
  if r then 7 - j else j

private lemma dihPerm_val (r : Bool) (s i : Fin 8) :
    (dihPerm r s i).val = dihIdx r s.val i.val := by
  revert r s i; decide

def actMaskFast (r : Bool) (s : Nat) (m : Nat) : Nat :=
  (if m % 2 == 1 then 2 ^ dihIdx r s 0 else 0) +
  (if (m / 2) % 2 == 1 then 2 ^ dihIdx r s 1 else 0) +
  (if (m / 4) % 2 == 1 then 2 ^ dihIdx r s 2 else 0) +
  (if (m / 8) % 2 == 1 then 2 ^ dihIdx r s 3 else 0) +
  (if (m / 16) % 2 == 1 then 2 ^ dihIdx r s 4 else 0) +
  (if (m / 32) % 2 == 1 then 2 ^ dihIdx r s 5 else 0) +
  (if (m / 64) % 2 == 1 then 2 ^ dihIdx r s 6 else 0) +
  (if (m / 128) % 2 == 1 then 2 ^ dihIdx r s 7 else 0)

def actPartMasksFast (r : Bool) (s : Nat) (L : List Nat) : List Nat :=
  sortNats (L.map (actMaskFast r s))

private lemma actMaskFast_eq_actMask (r : Bool) (s : Fin 8) (m : Nat) :
    actMaskFast r s.val m = actMask r s m := by
  dsimp only [actMask]
  rw [← Fin.sum_univ_def (fun i : Fin 8 =>
    if (m / 2 ^ i.val) % 2 == 1 then 2 ^ (dihPerm r s i).val else 0)]
  rw [Fin.sum_univ_eight]
  dsimp only [actMaskFast]
  rw [dihPerm_val r s 0, dihPerm_val r s 1, dihPerm_val r s 2, dihPerm_val r s 3,
      dihPerm_val r s 4, dihPerm_val r s 5, dihPerm_val r s 6, dihPerm_val r s 7]
  have hdiv0 : m / 2 ^ (0 : Fin 8).val = m := Nat.div_one m
  rw [hdiv0]
  rfl

private lemma actPartMasksFast_eq_actPartMasks (r : Bool) (s : Fin 8) (L : List Nat) :
    actPartMasksFast r s.val L = actPartMasks r s L := by
  dsimp only [actPartMasksFast, actPartMasks]
  congr 1
  exact List.map_congr_left fun m _ => actMaskFast_eq_actMask r s m

def checkOrbitWitness : List (List Nat) → List (Bool × Nat × Nat) → Bool
  | [], [] => true
  | L :: Ls, (r, s, idx) :: ws =>
    decide (s < 8) &&
    match partRepMasksLit[idx]? with
    | some R => (actPartMasksFast r s L == R) && checkOrbitWitness Ls ws
    | none => false
  | _, _ => false

private lemma checkOrbitWitness_sound :
    ∀ Ls ws, checkOrbitWitness Ls ws = true →
      ∀ L ∈ Ls, ∃ (r : Bool) (s : Fin 8), actPartMasks r s L ∈ partRepMasksLit
  | [], [], _, _, hL => absurd hL List.not_mem_nil
  | [], _ :: _, _, _, hL => absurd hL List.not_mem_nil
  | _ :: _, [], h, _, _ => by simp [checkOrbitWitness] at h
  | L :: Ls, (r, s, idx) :: ws, h, L', hL' => by
    dsimp only [checkOrbitWitness] at h
    rcases hopt : partRepMasksLit[idx]? with _ | R
    · simp [hopt] at h
    · rw [hopt] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      rcases h with ⟨hs, hact, hrest⟩
      rcases List.mem_cons.mp hL' with rfl | hmem
      · refine ⟨r, ⟨s, hs⟩, ?_⟩
        rw [← actPartMasksFast_eq_actPartMasks r ⟨s, hs⟩ L', hact]
        exact List.mem_of_getElem? hopt
      · exact checkOrbitWitness_sound Ls ws hrest L' hmem

def partSubGroups : List (List (List Nat)) :=
  (allNonemptySublists [1, 2, 3, 4, 5, 6, 7]).map fun sub =>
    let rem' := [1, 2, 3, 4, 5, 6, 7].filter (fun x => !sub.contains x)
    let m := sumPow2 (0 :: sub)
    (genPartMasksFuel 7 rem').map (fun tail => insertSorted m tail)

def checkOrbitGroups : List (List (List Nat)) → List (List (Bool × Nat × Nat)) → Bool
  | [], [] => true
  | g :: gs, wg :: wgs => checkOrbitWitness g wg && checkOrbitGroups gs wgs
  | _, _ => false

private lemma checkOrbitGroups_sound :
    ∀ gs wgs, checkOrbitGroups gs wgs = true →
      ∀ g ∈ gs, ∀ L ∈ g, ∃ (r : Bool) (s : Fin 8), actPartMasks r s L ∈ partRepMasksLit
  | [], [], _, _, hg => absurd hg List.not_mem_nil
  | [], _ :: _, _, _, hg => absurd hg List.not_mem_nil
  | _ :: _, [], h, _, _ => by simp [checkOrbitGroups] at h
  | g :: gs, wg :: wgs, h, g', hg' => by
    dsimp only [checkOrbitGroups] at h
    simp only [Bool.and_eq_true] at h
    rcases List.mem_cons.mp hg' with rfl | hmem
    · exact checkOrbitWitness_sound g' wg h.1
    · exact checkOrbitGroups_sound gs wgs h.2 g' hmem

private lemma orbit_groups_ok :
    checkOrbitGroups partSubGroups orbitWitnessGroups = true := by
  decide

private lemma partRepLists_nodup_blocks :
    partRepLists.all (fun bl => bl.all (fun b => b.Nodup)) = true := by
  decide

lemma exists_dihedral_partRep {P : Finset (Finset (Fin 8))} (hP : IsPart2 P) :
    ∃ (r : Bool) (s : Fin 8) (Q : Finset (Finset (Fin 8))),
      Q ∈ partRepFinsets ∧ P.image (Finset.image (dihPerm r s)) = Q := by
  have hsub := isPart2_iff_isSubPart2.mp hP
  obtain ⟨L, hL_mem, _, hL_iff⟩ :=
    mem_genPartMasksFuel_aux 8 [0, 1, 2, 3, 4, 5, 6, 7] le_rfl (by decide) (by decide) P hsub
  have hL_grp : ∃ g ∈ partSubGroups, L ∈ g := by
    change L ∈ (allNonemptySublists [1, 2, 3, 4, 5, 6, 7]).flatMap (fun sub =>
      (genPartMasksFuel 7 ([1, 2, 3, 4, 5, 6, 7].filter (fun x => !sub.contains x))).map
        (fun tail => insertSorted (sumPow2 (0 :: sub)) tail)) at hL_mem
    rw [List.mem_flatMap] at hL_mem
    rcases hL_mem with ⟨sub, hsub', hmem⟩
    exact ⟨_, List.mem_map_of_mem hsub', hmem⟩
  obtain ⟨g, hg_mem, hLg⟩ := hL_grp
  obtain ⟨r, s, hr_lit⟩ := checkOrbitGroups_sound _ _ orbit_groups_ok g hg_mem L hLg
  have hr : actPartMasks r s L ∈ partRepMasks := by rwa [← partRepMasksLit_eq]
  obtain ⟨bl, hbl_mem, hbl_eq⟩ := List.mem_map.mp hr
  refine ⟨r, s, blocksToFinset bl, List.mem_map.mpr ⟨bl, hbl_mem, rfl⟩, ?_⟩
  have hnd_bl : ∀ b ∈ bl, b.Nodup := by
    intro b hb
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp partRepLists_nodup_blocks bl hbl_mem) b hb
    simpa [decide_eq_true_eq] using h1
  let fImg := Finset.image (dihPerm r s)
  let Q := blocksToFinset bl
  have himg_eq : (P.image fImg).image maskOf = Q.image maskOf := by
    ext m
    have hL_side : m ∈ (P.image fImg).image maskOf ↔ m ∈ actPartMasks r s L := by
      simp only [actPartMasks, mem_sortNats, List.mem_map, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨B, hBP, rfl⟩, rfl⟩
        refine ⟨maskOf B, (hL_iff (maskOf B)).mpr (Finset.mem_image_of_mem maskOf hBP), ?_⟩
        exact actMask_maskOf r s B
      · rintro ⟨m0, hm0, rfl⟩
        obtain ⟨B, hBP, rfl⟩ := Finset.mem_image.mp ((hL_iff m0).mp hm0)
        exact ⟨fImg B, ⟨B, hBP, rfl⟩, (actMask_maskOf r s B).symm⟩
    have hQ_side : m ∈ Q.image maskOf ↔
        m ∈ sortNats (bl.map (fun b => sumPow2 (b.map (fun i => i.val)))) := by
      simp only [mem_sortNats, List.mem_map, Finset.mem_image]
      constructor
      · rintro ⟨C, hCQ, rfl⟩
        obtain ⟨b, hb_mem, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hCQ)
        exact ⟨b, hb_mem, (maskOf_blockToFinset (hnd_bl b hb_mem)).symm⟩
      · rintro ⟨b, hb_mem, rfl⟩
        refine ⟨blockToFinset b, List.mem_toFinset.mpr (List.mem_map.mpr ⟨b, hb_mem, rfl⟩), ?_⟩
        exact maskOf_blockToFinset (hnd_bl b hb_mem)
    rw [hL_side, hQ_side, hbl_eq]
  ext C
  constructor
  · intro hC
    have hm : maskOf C ∈ Q.image maskOf := by
      rw [← himg_eq]
      exact Finset.mem_image_of_mem maskOf hC
    obtain ⟨D, hDQ, hDm⟩ := Finset.mem_image.mp hm
    rwa [← maskOf_inj hDm]
  · intro hC
    have hm : maskOf C ∈ (P.image fImg).image maskOf := by
      rw [himg_eq]
      exact Finset.mem_image_of_mem maskOf hC
    obtain ⟨D, hDP, hDm⟩ := Finset.mem_image.mp hm
    rwa [← maskOf_inj hDm]

lemma sum_eq_of_dihedral_part {P Q : Finset (Finset (Fin 8))} {r : Bool} {s : Fin 8}
    (hPQ : P.image (Finset.image (dihPerm r s)) = Q) :
    (∑ a : Fin 8 → K, if NZ0 a then y a * PartInd P a else (0 : ℤ)) =
      ∑ b : Fin 8 → K, if NZ0 b then y b * PartInd Q b else (0 : ℤ) := by
  let σ := dihPerm r s
  let e : (Fin 8 → K) ≃ (Fin 8 → K) :=
    { toFun := fun b i => b (σ i)
      invFun := fun a i => a (σ.symm i)
      left_inv := fun b => by ext i; simp
      right_inv := fun a => by ext i; simp }
  rw [← Equiv.sum_comp e (fun a : Fin 8 → K => if NZ0 a then y a * PartInd P a else (0 : ℤ))]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hnz_iff : NZ0 (e b) ↔ NZ0 b := by
    constructor
    · intro h
      have := nz0_comp_perm h σ.symm
      convert this using 1
      ext i; simp [e]
    · intro h
      exact nz0_comp_perm h σ
  by_cases hb : NZ0 b
  · have heb : NZ0 (e b) := hnz_iff.mpr hb
    simp only [heb, hb, ↓reduceIte]
    change y (fun i => b (σ i)) * PartInd P (fun i => b (σ i)) = y b * PartInd Q b
    rw [y_dihPerm r s hb]
    have hpart : PartInd P (fun i => b (σ i)) = PartInd Q b := by
      dsimp [PartInd]
      have hiff : (∀ B ∈ P, ∑ i ∈ B, b (σ i) = 0) ↔ (∀ C ∈ Q, ∑ j ∈ C, b j = 0) := by
        rw [← hPQ]
        constructor
        · intro h C hC
          obtain ⟨B, hBP, rfl⟩ := Finset.mem_image.mp hC
          rw [Finset.sum_image (fun x _ y _ hxy => σ.injective hxy)]
          exact h B hBP
        · intro h B hBP
          rw [← Finset.sum_image (fun x _ y _ hxy => σ.injective hxy)]
          exact h (B.image σ) (Finset.mem_image_of_mem _ hBP)
      simp only [hiff]
    rw [hpart]
  · have hneb : ¬ NZ0 (e b) := fun h => hb (hnz_iff.mp h)
    simp only [hneb, hb, ↓reduceIte]

end Conjectures.FiveFlow.EightCycleFarkasCertificateAux
