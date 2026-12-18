import Conjectures.ArxivProblems.KalaiTriangulations.EarIntersectingTriangulations.Main
import Conjectures.ArxivProblems.KalaiTriangulations.KalaiMeagher.PathCertificateData
import Conjectures.ArxivProblems.KalaiTriangulations.KalaiMeagher.IntervalCertificateData
import Conjectures.ArxivProblems.KalaiTriangulations.KalaiMeagher.BlockWalk
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.Ring.Abs

noncomputable section
open Finset EarIntersectingTriangulations
open scoped Classical

namespace KalaiMeagher

abbrev Family (n : ℕ) := Finset (Triangulation n)
abbrev Record := Finset ℕ
variable {n s : ℕ}

def MeetsOn (E : Finset (Chord n)) (F : Family n) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, A ≠ B → ∃ d ∈ E, d ∈ A.val ∧ d ∈ B.val

def FullStar (F : Family n) : Prop :=
  ∃ e : Chord n, IsEar e ∧ IsEarStar e F

theorem ear_case (hn : 4 ≤ n) {F : Family n} (h : MeetsOn (allEars n hn) F) :
    IsEarIntersecting F := by
  apply (isEarIntersecting_iff_allEars hn F).mpr
  intro A ha B hb
  by_cases he : A = B
  · subst B
    obtain ⟨v, hv⟩ := exists_ear_mem hn A
    exact ⟨_, earChord_mem_allEars n hn v, hv, hv⟩
  exact h A ha B hb he

theorem fullStar_card (hn : 4 ≤ n) {F : Family n} (h : FullStar F) :
    F.card = catalan (n - 3) := by
  obtain ⟨e, he, hF⟩ := h
  rw [(isEarStar_iff_eq_earStar e F).mp hF,
    card_earStar hn ((isEar_iff_mem_allEars hn e).mp he)]
  unfold polyTriangCount
  exact congrArg catalan (by omega)

def positions (s : ℕ) : Record := Ico 1 s
def Adj (i j : ℕ) : Prop := i + 1 = j ∨ j + 1 = i
instance (i j : ℕ) : Decidable (Adj i j) := inferInstanceAs (Decidable (_ ∨ _))

theorem Adj.symm {i j : ℕ} : Adj i j → Adj j i := Or.symm

def Stable (S : Record) : Prop := ∀ i ∈ S, i + 1 ∉ S

instance (S : Record) : Decidable (Stable S) := decidableDforallFinset

def records (s : ℕ) := (positions s).powerset.filter Stable
def moves (s : ℕ) (S : Record) : Record :=
  (positions s).filter fun i => i ∉ S ∧ Stable (insert i S)

def tips (s : ℕ) (a : Fin n) (T : Triangulation n) : Record :=
  (positions s).filter fun i =>
    ∃ hn : 4 ≤ n, earChord n hn (cyclicShift i a) ∈ T.val

def countAt (s r : ℕ) (S : Record) : ℕ :=
  (univ.filter fun T : Triangulation (r+1) => tips s 0 T = S).card

def u (s : ℕ) (S : Record) : ℤ := countAt s s S
def w (s : ℕ) (S : Record) : ℤ := countAt s (s+1) S

def p (s i : ℕ) : ℤ := if i = 1 ∨ i + 1 = s then 3 else 4
def mass (s : ℕ) (S : Record) : ℤ := ∑ i ∈ S, p s i
def total (s : ℕ) := mass s (positions s)
def excess (s : ℕ) (S : Record) := total s * u s S - mass s S * w s S

theorem mem_positions {i : ℕ} : i ∈ positions s ↔ 1 ≤ i ∧ i < s :=
  mem_Ico

theorem mem_records {S : Record} : S ∈ records s ↔ S ⊆ positions s ∧ Stable S := by
  simp [records]

theorem insert_stable {S : Record} {i : ℕ} (h : Stable S)
    (hne : ∀ j ∈ S, ¬ Adj i j) : Stable (insert i S) := by
  intro j hj hj'
  rcases mem_insert.mp hj with rfl | hj <;> rcases mem_insert.mp hj' with he | hj'
  · omega
  · exact hne _ hj' (Or.inl rfl)
  · exact hne _ hj (Or.inr he)
  · exact h _ hj hj'

theorem moves_iff {S : Record} {i : ℕ} (hs : Stable S) :
    i ∈ moves s S ↔ i ∈ positions s ∧ i ∉ S ∧ ∀ j ∈ S, ¬ Adj i j := by
  simp only [moves, mem_filter]
  constructor
  · rintro ⟨hi, hni, ht⟩
    refine ⟨hi, hni, fun j hj h => ?_⟩
    rcases h with he | he
    · exact ht i (mem_insert_self _ _) (he ▸ mem_insert_of_mem hj)
    · exact ht j (mem_insert_of_mem hj) (he.symm ▸ mem_insert_self _ _)
  · rintro ⟨hi, hni, hne⟩
    exact ⟨hi, hni, insert_stable hs hne⟩

theorem move_record {S : Record} {i : ℕ} (hS : S ∈ records s) (hi : i ∈ moves s S) :
    insert i S ∈ records s := by
  obtain ⟨hi, _, ht⟩ := mem_filter.mp hi
  exact mem_records.mpr ⟨insert_subset_iff.mpr ⟨hi, (mem_records.mp hS).1⟩, ht⟩

theorem erase_move {S : Record} {i : ℕ} (hS : S ∈ records s) (hi : i ∈ S) :
    S.erase i ∈ records s ∧ i ∈ moves s (S.erase i) := by
  obtain ⟨hpos, hstab⟩ := mem_records.mp hS
  exact ⟨mem_records.mpr
    ⟨(erase_subset _ _).trans hpos, fun j hj hj' =>
      hstab j (mem_of_mem_erase hj) (mem_of_mem_erase hj')⟩,
    mem_filter.mpr ⟨hpos hi, notMem_erase _ _, by simpa only [insert_erase hi] using hstab⟩⟩

theorem p_eq_sub (s i : ℕ) :
    p s i = 4 - (if i = 1 ∨ i+1 = s then 1 else 0) := by
  unfold p
  split_ifs <;> decide

theorem endpoints_filter (hs : 3 ≤ s) :
    (positions s).filter (fun i => i = 1 ∨ i+1 = s) = {1, s-1} := by
  ext i
  simp only [mem_filter, mem_positions, mem_insert, mem_singleton]
  omega

theorem total_eq (hs : 3 ≤ s) : total s = 4 * (s : ℤ) - 6 := by
  simp only [total, mass, p_eq_sub, sum_sub_distrib, sum_const, nsmul_eq_mul,
    ← sum_filter]
  rw [endpoints_filter hs, card_pair (by omega),
    positions, Nat.card_Ico]
  simp only [Nat.cast_ofNat, mul_one]
  omega

theorem offset_ear_vals {sides : ℕ} (hn : 4 ≤ sides)
    {i : ℕ} (hi : 1 ≤ i) (hj : i+1 < sides) :
    (earChord sides hn (cyclicShift i (⟨0, by omega⟩ : Fin sides))).lo.val = i-1 ∧
    (earChord sides hn (cyclicShift i (⟨0, by omega⟩ : Fin sides))).hi.val = i+1 := by
  have hv : (cyclicShift i (⟨0, by omega⟩ : Fin sides)).val = i := by
    rw [cyclicShift_val]
    exact (by simpa only [zero_add] using Nat.mod_eq_of_lt (by omega : i < sides))
  simpa only [hv] using earChord_interior_vals hn (cyclicShift i (⟨0, by omega⟩ : Fin sides))
    (hv.symm ▸ hi) (hv.symm ▸ hj)

theorem offset_ears_cross_iff {sides : ℕ} (hn : 4 ≤ sides)
    {i j : ℕ} (hi : 1 ≤ i) (hi' : i+1 < sides) (hj : 1 ≤ j) (hj' : j+1 < sides) :
    ChordsCross (earChord sides hn (cyclicShift i (⟨0, by omega⟩ : Fin sides)))
      (earChord sides hn (cyclicShift j (⟨0, by omega⟩ : Fin sides))) ↔ Adj i j := by
  unfold ChordsCross Adj
  have ⟨hlo, hhi⟩ := offset_ear_vals hn hi hi'
  have ⟨hlo', hhi'⟩ := offset_ear_vals hn hj hj'
  change (_ < _ ∧ _ < _ ∧ _ < _) ∨ (_ < _ ∧ _ < _ ∧ _ < _) ↔ _
  simp only [hlo, hhi, hlo', hhi']
  omega

theorem tips_mem {sides : ℕ} (hn : 4 ≤ sides) (h : s < sides) (a : Fin sides)
    (T : Triangulation sides) : tips s a T ∈ records s := by
  refine mem_records.mpr ⟨filter_subset _ _, ?_⟩
  intro i hi hj
  obtain ⟨hi, hni, hTi⟩ := mem_filter.mp hi
  obtain ⟨hj, hnj, hTj⟩ := mem_filter.mp hj
  have hx := mem_positions.mp hi
  have hy := mem_positions.mp hj
  have hcross := (offset_ears_cross_iff hn hx.1 (by omega) hy.1 (by omega)).mpr (Or.inl rfl)
  have eq (k : ℕ) : rotateVertex sides a.val (cyclicShift k (⟨0, by omega⟩ : Fin sides)) = cyclicShift k a := by
    apply Fin.ext
    simp only [rotateVertex_apply, cyclicShift_val, zero_add]
    rw [Nat.mod_add_mod, Nat.add_comm]
  have hcross' := (chordsCross_rotateChord_iff sides a.val _ _).mpr hcross
  rw [rotateChord_earChord, rotateChord_earChord, eq, eq] at hcross'
  exact T.property.2 _ hTi _ hTj hcross'

theorem countAt_upper {r : ℕ} (hs : 3 ≤ s) (hr : s ≤ r) {D : Record}
    (hD : D ∈ records s) :
    ∑ S ∈ (records s).filter (D ⊆ ·), countAt s r S = catalan (r-1-D.card) := by
  let ear := fun i : ℕ => earChord (r+1) (by omega) (cyclicShift i (0 : Fin (r+1)))
  obtain ⟨hpos, hstab⟩ := mem_records.mp hD
  have hvals (i : ℕ) (hi : i ∈ D) :
      (ear i).lo.val = i-1 ∧ (ear i).hi.val = i+1 := by
    obtain ⟨hl, hlt⟩ := mem_positions.mp (hpos hi)
    exact offset_ear_vals _ hl (by omega)
  have hcard : (D.image ear).card = D.card :=
    card_image_of_injOn fun i hi j hj eq => by
      have hp := congrArg (fun c : Chord (r+1) => c.hi.val) eq
      rw [(hvals i hi).2, (hvals j hj).2] at hp
      omega
  have hears : D.image ear ⊆ allEars (r+1) (by omega) := by
    intro c hc
    obtain ⟨i, _, rfl⟩ := mem_image.mp hc
    exact earChord_mem_allEars _ _ _
  have hnc : ∀ c ∈ D.image ear, ∀ d ∈ D.image ear, ¬ ChordsCross c d := by
    intro c hc d hd hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hc
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hd
    obtain ⟨hil, hir⟩ := mem_positions.mp (hpos hi)
    obtain ⟨hjl, hjr⟩ := mem_positions.mp (hpos hj)
    have ha := (offset_ears_cross_iff (by omega : 4 ≤ r+1) hil (by omega)
      hjl (by omega)).mp hx
    rcases ha with he | he
    · exact hstab i hi (he.symm ▸ hj)
    · exact hstab j hj (he.symm ▸ hi)
  have hmem (T : Triangulation (r+1)) :
      tips s 0 T ∈ (records s).filter (D ⊆ ·) ↔ D.image ear ⊆ T.val := by
    rw [mem_filter]
    constructor
    · rintro ⟨_, ht⟩ c hc
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hc
      obtain ⟨_, _, hm⟩ := mem_filter.mp (ht hi)
      exact hm
    · intro ht
      refine ⟨tips_mem (by omega) (by omega) _ _, ?_⟩
      intro i hi
      exact mem_filter.mpr ⟨hpos hi, by omega, ht (mem_image_of_mem ear hi)⟩
  simp only [countAt, sum_card_fiberwise_eq_card_filter]
  simp_rw [hmem]
  rw [card_triangulations_superset_noncrossing _ _ _ hears hnc, hcard, polyTriangCount]
  exact congrArg catalan (by omega)

theorem prescribed (hs : 3 ≤ s) {D : Record} (hD : D ∈ records s) :
    (∑ S ∈ (records s).filter (D ⊆ ·), u s S) = (catalan (s-1-D.card) : ℤ) ∧
    (∑ S ∈ (records s).filter (D ⊆ ·), w s S) = (catalan (s-D.card) : ℤ) := by
  constructor
  · unfold u
    exact_mod_cast (countAt_upper hs (Nat.le_refl s) hD)
  · unfold w
    have h := countAt_upper hs (show s ≤ s+1 by omega) hD
    rw [Nat.add_sub_cancel] at h
    exact_mod_cast h

theorem u_pos_nonempty (hs : 3 ≤ s) {S : Record} (h : 0 < u s S) : S.Nonempty := by
  unfold u at h
  obtain ⟨T, hT⟩ := card_pos.mp (show 0 < countAt s s S by exact_mod_cast h)
  have heq := (mem_filter.mp hT).2
  obtain ⟨v, hv, hv', hmem⟩ := exists_interior_ear (s+1) (by omega) T
  refine ⟨v.val, heq ▸ (mem_filter.mpr ⟨mem_positions.mpr ⟨hv, by omega⟩, by omega, ?_⟩ :
    v.val ∈ tips s 0 T)⟩
  have hval : cyclicShift v.val (0 : Fin (s+1)) = v := by
    apply Fin.ext
    simp [cyclicShift_val, Nat.mod_eq_of_lt v.isLt]
  simpa only [hval, mem_triangulation_iff] using hmem

def exits (s : ℕ) (M : Finset Record) (S : Record) :=
  (moves s S).filter fun i => insert i S ∉ M

def PathBound (s : ℕ) : Prop :=
  ∀ M : Finset Record, M ⊆ records s →
    3 * (∑ S ∈ M, excess s S) ≤ 
      (if s ≤ 12 then 6 else 8) * ∑ S ∈ M, ∑ _i ∈ exits s M S, w s S

def force (S : Record) (i : ℕ) : Record :=
  insert i (S.filter fun j => ¬ Adj i j)

theorem stable_subset {A B : Record} (hB : Stable B) (h : A ⊆ B) :
    Stable A := fun i hi hj => hB i (h hi) (h hj)

theorem stable_not_adj {S : Record} (hS : Stable S) {i j : ℕ}
    (hi : i ∈ S) (hj : j ∈ S) : ¬ Adj i j := by
  rintro (h | h)
  · exact hS i hi (h.symm ▸ hj)
  · exact hS j hj (h.symm ▸ hi)

theorem record_subset {A B : Record} (hB : B ∈ records s) (h : A ⊆ B) :
    A ∈ records s :=
  mem_records.mpr ⟨h.trans (mem_records.mp hB).1, stable_subset (mem_records.mp hB).2 h⟩

theorem exact_of_upper {C : Finset Record} {f g : Record → ℤ}
    (h : ∀ D ∈ C, (∑ S ∈ C.filter (D ⊆ ·), f S) = ∑ S ∈ C.filter (D ⊆ ·), g S) :
    ∀ D ∈ C, f D = g D := by
  intro D hD
  by_contra hn
  obtain ⟨T, hT, hmax⟩ := (C.filter (fun S => f S ≠ g S)).exists_max_image card
    ⟨D, mem_filter.mpr ⟨hD, hn⟩⟩
  obtain ⟨hTC, hTne⟩ := mem_filter.mp hT
  have ht : T ∈ C.filter (T ⊆ ·) := mem_filter.mpr ⟨hTC, Subset.rfl⟩
  have heq : (∑ S ∈ (C.filter (T ⊆ ·)).erase T, f S) =
      ∑ S ∈ (C.filter (T ⊆ ·)).erase T, g S := by
    apply sum_congr rfl
    intro S hS
    obtain ⟨hne, hS⟩ := mem_erase.mp hS
    obtain ⟨hSC, hsub⟩ := mem_filter.mp hS
    by_contra hne'
    exact (not_le_of_gt (card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, Ne.symm hne⟩)))
      (hmax S (mem_filter.mpr ⟨hSC, hne'⟩))
  have hf := sum_erase_add (C.filter (T ⊆ ·)) f ht
  have hg := sum_erase_add (C.filter (T ⊆ ·)) g ht
  have hu := h T hTC
  omega

theorem force_record {i : ℕ} (hi : i ∈ positions s) {S : Record} (hS : S ∈ records s) :
    force S i ∈ records s := by
  obtain ⟨hsp, hst⟩ := mem_records.mp hS
  exact mem_records.mpr ⟨insert_subset_iff.mpr ⟨hi, (filter_subset _ _).trans hsp⟩,
    insert_stable (stable_subset hst (filter_subset _ _)) fun j hj => (mem_filter.mp hj).2⟩

theorem subset_force_iff {D S : Record} {i : ℕ} (hD : Stable D) (hi : i ∈ D) :
    D ⊆ force S i ↔ D.erase i ⊆ S := by
  constructor
  · intro h j hj
    rcases mem_insert.mp (h (mem_of_mem_erase hj)) with he | hs
    · exact ((mem_erase.mp hj).1 he).elim
    · exact (mem_filter.mp hs).1
  · intro h j hj
    by_cases he : j = i
    · subst j
      exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_filter.mpr
        ⟨h (mem_erase.mpr ⟨he, hj⟩), stable_not_adj hD hi hj⟩)

theorem forcing (hs : 3 ≤ s) {T : Record} (hT : T ∈ records s)
    {i : ℕ} (hi : i ∈ T) :
    ∑ S ∈ (records s).filter (fun S => force S i = T), u s S = w s T := by
  let C := (records s).filter (i ∈ ·)
  have hi' := (mem_records.mp hT).1 hi
  apply exact_of_upper (C := C) (g := w s) _ T (mem_filter.mpr ⟨hT, hi⟩)
  intro D hD
  obtain ⟨hD, hiD⟩ := mem_filter.mp hD
  change (∑ A ∈ C.filter (D ⊆ ·),
    ∑ S ∈ (records s).filter (fun S => force S i = A), u s S) = _
  rw [sum_fiberwise_eq_sum_filter]
  have leftEq : ((records s).filter (fun S => force S i ∈ C.filter (D ⊆ ·))) =
      (records s).filter (D.erase i ⊆ ·) := by
    apply filter_congr
    intro S hS
    simp [C, force_record hi' hS,
      show i ∈ force S i from mem_insert_self _ _,
      subset_force_iff (mem_records.mp hD).2 hiD]
  have rightEq : C.filter (D ⊆ ·) = (records s).filter (D ⊆ ·) := by
    ext S
    simp only [C, mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2 hiD⟩, h.2⟩⟩
  rw [leftEq, rightEq, (prescribed hs (erase_move hD hiD).1).1, (prescribed hs hD).2,
    card_erase_of_mem hiD]
  have := card_pos.mpr ⟨i, hiD⟩
  congr 2
  omega

def outside (S : Record) (i j : ℕ) : Record :=
  S.filter fun k => k ≠ i ∧ k ≠ j ∧ ¬ Adj i k ∧ ¬ Adj j k

theorem outside_record {S : Record} (hS : S ∈ records s) (i j : ℕ) :
    outside S i j ∈ records s := record_subset hS (filter_subset _ _)

theorem outside_self {S : Record} {i j : ℕ} : outside (outside S i j) i j = outside S i j := by
  simp [outside]

theorem outside_symm {S : Record} {i j : ℕ} : outside S i j = outside S j i := by
  ext k
  simp only [outside, mem_filter]
  tauto

theorem sum_at_outside_upper (hs : 3 ≤ s) {i j : ℕ} (hi : i ∈ positions s)
    {D : Record} (hD : D ∈ records s) (hfix : outside D i j = D) :
    (∑ U ∈ ((records s).filter (i ∈ ·)).filter (fun S => D ⊆ outside S i j), u s U) =
      (catalan (s-2-D.card) : ℤ) := by
  have hout {k : ℕ} (hk : k ∈ D) : k ≠ i ∧ k ≠ j ∧ ¬ Adj i k ∧ ¬ Adj j k :=
    (mem_filter.mp (hfix.symm ▸ hk : k ∈ outside D i j)).2
  have hni : i ∉ D := fun h => (hout h).1 rfl
  have hrec : insert i D ∈ records s := move_record hD (moves_iff (mem_records.mp hD).2 |>.mpr
    ⟨hi, hni, fun k hk => (hout hk).2.2.1⟩)
  have heq : ((records s).filter (i ∈ ·)).filter (fun S => D ⊆ outside S i j) =
      (records s).filter (insert i D ⊆ ·) := by
    ext S
    simp only [mem_filter, insert_subset_iff]
    constructor
    · rintro ⟨⟨hS, hiS⟩, hsub⟩
      exact ⟨hS, hiS, hsub.trans (filter_subset _ _)⟩
    · rintro ⟨hS, hiS, hsub⟩
      exact ⟨⟨hS, hiS⟩, fun k hk => mem_filter.mpr ⟨hsub hk, hout hk⟩⟩
  rw [heq, (prescribed hs hrec).1, card_insert_of_notMem hni]
  congr 2
  omega

theorem swap_counts (hs : 3 ≤ s) {i j : ℕ} (hi : i ∈ positions s)
    (hj : j ∈ positions s) (_hij : Adj i j) (D : Record) :
    (∑ S ∈ (records s).filter (fun S => outside S i j = D ∧ i ∈ S), u s S) =
    (∑ S ∈ (records s).filter (fun S => outside S i j = D ∧ j ∈ S), u s S) := by
  let C := (records s).filter (fun U => outside U i j = U)
  change (∑ S ∈ (records s).filter (fun S => outside S i j = D ∧ i ∈ S), u s S) = _
  have hone (k : ℕ) : ((records s).filter (fun S => outside S i j = D ∧ k ∈ S)) =
      ((records s).filter (k ∈ ·)).filter (fun S => outside S i j = D) := by
    ext S
    simp only [mem_filter]
    tauto
  rw [hone i, hone j]
  by_cases hD : D ∈ C
  · apply exact_of_upper (C := C) _ D hD
    intro U hU
    obtain ⟨hU, hfix⟩ := mem_filter.mp hU
    rw [sum_fiberwise_eq_sum_filter, sum_fiberwise_eq_sum_filter]
    simp only [C, filter_filter, mem_filter]
    have haux (k : ℕ) :
        ((records s).filter fun S => k ∈ S ∧
          outside S i j ∈ records s ∧ outside (outside S i j) i j = outside S i j ∧
            U ⊆ outside S i j) =
        ((records s).filter (k ∈ ·)).filter (fun S => U ⊆ outside S i j) := by
      simp only [filter_filter]
      apply filter_congr
      intro S hS
      simp [outside_record hS, outside_self]
    rw [haux i, haux j, sum_at_outside_upper hs hi hU hfix]
    rw [outside_symm (i := i) (j := j)] at hfix
    simp_rw [outside_symm (i := i) (j := j)]
    exact (sum_at_outside_upper hs hj hU hfix).symm
  · have hempty (k : ℕ) : (((records s).filter (k ∈ ·)).filter
        (fun S => outside S i j = D)) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro S hS
      obtain ⟨hS, he⟩ := mem_filter.mp hS
      exact hD (he ▸ mem_filter.mpr
        ⟨outside_record (mem_filter.mp hS).1 i j, outside_self⟩)
    simp only [hempty, sum_empty]

def V (s : ℕ) (S : Record) (i : ℕ) : ℤ :=
  if i ∈ moves s S then u s (insert i S) else 0

def X (s : ℕ) (S : Record) (i : ℕ) : ℤ :=
  p s i * u s S + ∑ j ∈ (positions s).filter (Adj i),
    ((p s i - 2) * V s S j - (p s j - 2) * V s S i)

theorem force_departures (hs : 3 ≤ s) (h : Record → ℤ) :
    (∑ S ∈ records s, excess s S * h S) =
      ∑ i ∈ positions s, ∑ S ∈ records s, p s i * u s S * (h S - h (force S i)) := by
  have harr (i : ℕ) (hi : i ∈ positions s) :
      (∑ S ∈ records s, u s S * h (force S i)) =
        ∑ T ∈ (records s).filter (i ∈ ·), w s T * h T := by
    have hf (S : Record) (hS : S ∈ records s) :
        force S i ∈ (records s).filter (i ∈ ·) :=
      mem_filter.mpr ⟨force_record hi hS, mem_insert_self _ _⟩
    rw [← sum_fiberwise_of_maps_to hf]
    apply sum_congr rfl
    intro T hT
    rw [← forcing hs (mem_filter.mp hT).1 (mem_filter.mp hT).2, Finset.sum_mul]
    apply sum_congr rfl
    intro S hS
    rw [(mem_filter.mp hS).2]
  have hmiddle : (∑ i ∈ positions s, p s i * (∑ T ∈ (records s).filter (i ∈ ·), w s T*h T)) =
      ∑ T ∈ records s, mass s T * w s T * h T := by
    simp only [Finset.mul_sum, sum_filter, mul_ite, mul_zero]
    rw [sum_comm]
    apply sum_congr rfl
    intro T hT
    simp only [mass, Finset.sum_mul, ← sum_filter, mul_assoc]
    have ht : (positions s).filter (· ∈ T) = T := by
      ext i
      exact ⟨fun hi => (mem_filter.mp hi).2, fun hi =>
        mem_filter.mpr ⟨(mem_records.mp hT).1 hi, hi⟩⟩
    rw [ht]
  have hdep : (∑ i ∈ positions s, ∑ S ∈ records s, p s i * u s S * h S) =
      ∑ S ∈ records s, total s * u s S * h S := by
    rw [sum_comm]
    simp only [total, mass, Finset.sum_mul]
  have hin : (∑ i ∈ positions s, ∑ S ∈ records s, p s i * u s S * h (force S i)) =
      ∑ S ∈ records s, mass s S * w s S * h S := by
    rw [← hmiddle]
    apply sum_congr rfl
    intro i hi
    simp only [Finset.mul_sum, ← harr i hi, mul_assoc]
  simp only [excess, sub_mul, sum_sub_distrib, mul_sub, hdep, hin]

theorem swap_weighted (hs : 3 ≤ s) {i j : ℕ} (hi : i ∈ positions s)
    (hj : j ∈ positions s) (hij : Adj i j) (g : Record → ℤ) :
    (∑ S ∈ (records s).filter (i ∈ ·), u s S * g (outside S i j)) =
      ∑ S ∈ (records s).filter (j ∈ ·), u s S * g (outside S i j) := by
  have hf (k : ℕ) : ∀ S ∈ (records s).filter (k ∈ ·), outside S i j ∈ records s :=
    fun S hS => outside_record (mem_filter.mp hS).1 i j
  rw [← sum_fiberwise_of_maps_to (hf i), ← sum_fiberwise_of_maps_to (hf j)]
  apply sum_congr rfl
  intro D hD
  have hsubs (k : ℕ) : (((records s).filter (k ∈ ·)).filter (fun S => outside S i j = D)) =
      (records s).filter (fun S => outside S i j = D ∧ k ∈ S) := by
    ext S; simp only [mem_filter]; tauto
  have hsum (k : ℕ) :
      (∑ S ∈ ((records s).filter (k ∈ ·)).filter (fun S => outside S i j = D),
        u s S * g (outside S i j)) =
      (∑ S ∈ (records s).filter (fun S => outside S i j = D ∧ k ∈ S), u s S)*g D := by
    rw [← hsubs, Finset.sum_mul]
    exact sum_congr rfl fun S hS => by rw [(mem_filter.mp hS).2]
  rw [hsum i, hsum j, swap_counts hs hi hj hij D]

def choices (s : ℕ) : Finset (ℕ × ℕ) :=
  ((positions s) ×ˢ (positions s)).filter fun ij => Adj ij.1 ij.2

theorem mem_choices {ij : ℕ × ℕ} :
    ij ∈ choices s ↔ ij.1 ∈ positions s ∧ ij.2 ∈ positions s ∧ Adj ij.1 ij.2 := by
  simp only [choices, mem_filter, mem_product]
  tauto

theorem neighbors (s i : ℕ) :
    (positions s).filter (Adj i) = ({i-1, i+1} : Record) ∩ positions s := by
  ext j
  simp only [mem_filter, mem_inter, mem_insert, mem_singleton, mem_positions, Adj]
  omega

theorem sum_first_choice {i : ℕ} (hi : i ∈ positions s) (f : ℕ × ℕ → ℤ) :
    (∑ ij ∈ (choices s).filter (fun ij => ij.1 = i), f ij) =
      ∑ j ∈ (positions s).filter (Adj i), f (i,j) := by
  refine sum_nbij' Prod.snd (fun j => (i,j)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨a,b⟩ hab
    have hh := mem_filter.mp hab
    rcases hh.2 with rfl
    exact mem_filter.mpr ⟨(mem_choices.mp hh.1).2.1, (mem_choices.mp hh.1).2.2⟩
  · intro j hj
    exact mem_filter.mpr ⟨mem_choices.mpr ⟨hi, mem_filter.mp hj⟩, rfl⟩
  · rintro ⟨a,b⟩ hab
    have he := (mem_filter.mp hab).2
    dsimp at he
    subst i
    rfl
  · intro j hj; rfl
  · rintro ⟨a,b⟩ hab
    have he := (mem_filter.mp hab).2
    dsimp at he
    subst i
    rfl

theorem swaps_cancel (hs : 3 ≤ s) (h : Record → ℤ) :
    (∑ ij ∈ choices s, ∑ S ∈ (records s).filter (ij.2 ∈ ·),
      2 * u s S * (h (insert ij.2 (outside S ij.1 ij.2)) -
                   h (insert ij.1 (outside S ij.1 ij.2)))) = 0 := by
  let f := fun ij : ℕ × ℕ => ∑ S ∈ (records s).filter (ij.2 ∈ ·),
    2 * u s S * (h (insert ij.2 (outside S ij.1 ij.2)) -
                 h (insert ij.1 (outside S ij.1 ij.2)))
  have hswap (ij : ℕ × ℕ) (hi : ij ∈ choices s) : ij.swap ∈ choices s := by
    obtain ⟨hi, hj, ha⟩ := mem_choices.mp hi
    exact mem_choices.mpr ⟨hj, hi, ha.symm⟩
  have hf (ij : ℕ × ℕ) (hi : ij ∈ choices s) : f ij = -f ij.swap := by
    obtain ⟨hi, hj, ha⟩ := mem_choices.mp hi
    dsimp [f]
    simp_rw [mul_assoc, ← Finset.mul_sum]
    rw [← swap_weighted hs hi hj ha (fun U => h (insert ij.2 U) - h (insert ij.1 U))]
    rw [← mul_neg, ← sum_neg_distrib]
    congr 1
    apply sum_congr rfl
    intro S hS
    rw [outside_symm (i := ij.2) (j := ij.1)]
    ring
  have hsum : ∑ ij ∈ choices s, f ij = ∑ ij ∈ choices s, -f ij :=
    sum_nbij' Prod.swap Prod.swap hswap hswap (fun _ _ => rfl) (fun _ _ => rfl) hf
  rw [sum_neg_distrib] at hsum
  change (∑ ij ∈ choices s, f ij) = 0
  omega

theorem sum_insert_as_erase (f : Record → ℕ → ℤ) :
    (∑ S ∈ records s, ∑ i ∈ moves s S, f S i) =
      ∑ T ∈ records s, ∑ i ∈ T, f (T.erase i) i := by
  simp only [sum_sigma']
  refine sum_nbij' (fun a => ⟨insert a.2 a.1, a.2⟩) (fun b => ⟨b.1.erase b.2, b.2⟩)
    (fun a ha => ?_) (fun b hb => ?_) (fun a ha => ?_) (fun b hb => ?_) (fun a ha => ?_)
  · obtain ⟨hS, hi⟩ := mem_sigma.mp ha
    exact mem_sigma.mpr ⟨move_record hS hi, mem_insert_self _ _⟩
  · exact mem_sigma.mpr (erase_move (mem_sigma.mp hb).1 (mem_sigma.mp hb).2)
  · simp [erase_insert (mem_filter.mp (mem_sigma.mp ha).2).2.1]
  · simp [insert_erase (mem_sigma.mp hb).2]
  · rw [erase_insert (mem_filter.mp (mem_sigma.mp ha).2).2.1]

def blockers (S : Record) (i : ℕ) : Record := S.filter (Adj i)

def edgeDifference (h : Record → ℤ) (S : Record) (i : ℕ) : ℤ :=
  h S - h (insert i S)

theorem blockers_cases {i : ℕ} (hi : 1 ≤ i) (S : Record) :
    blockers S i = ∅ ∨ (∃ j, blockers S i = {j}) ∨ blockers S i = {i-1,i+1} := by
  have hN : blockers S i = ({i-1,i+1} : Record) ∩ S := by
    ext j
    have hAdj : Adj i j ↔ j = i-1 ∨ j = i+1 := by unfold Adj; omega
    simp only [blockers, mem_filter, mem_inter, mem_insert, mem_singleton, hAdj, and_comm]
  rw [hN]
  by_cases hl : i-1 ∈ S <;> by_cases hr : i+1 ∈ S
  · right; right
    exact inter_eq_left.mpr (insert_subset_iff.mpr ⟨hl, singleton_subset_iff.mpr hr⟩)
  · right; left
    exact ⟨i-1, by ext j; simp [hl,hr]⟩
  · right; left
    exact ⟨i+1, by ext j; simp [hl,hr]⟩
  · left
    ext j
    simp [hl,hr]

theorem outside_eq_sdiff {S : Record} {i j : ℕ}
    (hS : Stable S) (hj : j ∈ blockers S i) :
    outside S i j = S \ blockers S i := by
  obtain ⟨hjS, hij⟩ := mem_filter.mp hj
  ext k
  simp only [outside, blockers, mem_filter, mem_sdiff]
  constructor
  · rintro ⟨hk, _, _, ha, _⟩
    exact ⟨hk, fun hh => ha hh.2⟩
  · rintro ⟨hk, hh⟩
    exact ⟨hk, fun he => (stable_not_adj hS hjS hk) (he ▸ hij.symm),
      fun he => hh ⟨hk, he ▸ hij⟩, fun ha => hh ⟨hk, ha⟩, stable_not_adj hS hjS hk⟩

theorem force_eq_insert_sdiff (S : Record) (i : ℕ) :
    force S i = insert i (S \ blockers S i) := by
  unfold force
  congr 1
  ext j
  simp only [blockers, mem_filter, mem_sdiff]
  tauto

theorem move_iff_clear {s i : ℕ} {S : Record} (hi : i ∈ positions s)
    (hS : Stable S) : i ∈ moves s S ↔ i ∉ S ∧ blockers S i = ∅ := by
  rw [moves_iff hS, and_iff_right hi, eq_empty_iff_forall_notMem]
  simp only [blockers, mem_filter, not_and]

theorem force_route {i : ℕ} {S : Record} (hS : S ∈ records s) (hi : i ∈ positions s)
    (h : Record → ℤ) :
    p s i * (h S - h (force S i)) =
      (if i ∈ moves s S then p s i * edgeDifference h S i else 0) +
      ∑ j ∈ blockers S i,
        ((p s i - 2) * (h S - h (S.erase j)) +
         (if i ∈ moves s (S.erase j) then (p s i - 2) * edgeDifference h (S.erase j) i else 0) +
         2 * (h (insert j (outside S i j)) - h (insert i (outside S i j)))) := by
  obtain ⟨hpos, hst⟩ := mem_records.mp hS
  have he (j : ℕ) (hj : j ∈ blockers S i) := outside_eq_sdiff hst hj
  rcases blockers_cases (mem_positions.mp hi).1 S with hh | ⟨j, hh⟩ | hh
  · rw [force_eq_insert_sdiff]
    by_cases hm : i ∈ S
    · have hn : i ∉ moves s S := fun hm' => ((move_iff_clear hi hst).mp hm').1 hm
      simp [hh, hn, insert_eq_of_mem hm]
    · have hm' := (move_iff_clear hi hst).mpr ⟨hm, hh⟩
      simp [hh, hm', edgeDifference]
  · have hj : j ∈ blockers S i := hh.symm ▸ mem_singleton_self _
    obtain ⟨hjS, hji⟩ := mem_filter.mp hj
    have hni := fun hm => stable_not_adj hst hm hjS hji
    have hclear : blockers (S.erase j) i = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro k hk
      obtain ⟨hk', hka⟩ := mem_filter.mp hk
      have hn : k ∈ blockers S i := mem_filter.mpr ⟨mem_of_mem_erase hk', hka⟩
      exact (mem_erase.mp hk').1 (mem_singleton.mp (hh ▸ hn))
    have hmi : i ∈ moves s (S.erase j) := (move_iff_clear hi
      (stable_subset hst (erase_subset _ _))).mpr ⟨fun hm => hni (mem_of_mem_erase hm), hclear⟩
    have hmi' : i ∉ moves s S := fun hm => by
      have hs' := ((move_iff_clear hi hst).mp hm).2
      exact notMem_empty j (hs' ▸ hj)
    rw [force_eq_insert_sdiff, hh, sum_singleton, he j hj]
    simp only [hh, sdiff_singleton_eq_erase, insert_erase hjS,
      ite_eq_right hmi', ite_eq_left hmi, edgeDifference, zero_add]
    ring
  · have hj : i-1 ∈ blockers S i := hh.symm ▸ mem_insert_self _ _
    have hk : i+1 ∈ blockers S i := hh.symm ▸ mem_insert_of_mem (mem_singleton_self _)
    obtain ⟨hjS, hji⟩ := mem_filter.mp hj
    obtain ⟨hkS, hki⟩ := mem_filter.mp hk
    have hjk : i-1 ≠ i+1 := by omega
    have hp : p s i = 4 := by
      have hj' := mem_positions.mp (hpos hjS)
      have hk' := mem_positions.mp (hpos hkS)
      unfold p
      rw [ite_eq_right (by omega)]
    have hmi' : i ∉ moves s S := fun hm => (notMem_empty (i-1))
      (((move_iff_clear hi hst).mp hm).2 ▸ hj)
    have hmj : i ∉ moves s (S.erase (i-1)) := fun hm =>
      (moves_iff (stable_subset hst (erase_subset _ _))).mp hm |>.2.2 _
        (mem_erase.mpr ⟨Ne.symm hjk,hkS⟩) hki
    have hmk : i ∉ moves s (S.erase (i+1)) := fun hm =>
      (moves_iff (stable_subset hst (erase_subset _ _))).mp hm |>.2.2 _
        (mem_erase.mpr ⟨hjk,hjS⟩) hji
    have hrj : insert (i-1) (S \ blockers S i) = S.erase (i+1) := by
      ext x
      rw [hh]
      simp only [mem_insert, mem_sdiff, mem_singleton, mem_erase]
      by_cases hx : x = i-1
      · simp [hx,hjk,hjS]
      · simp [hx, and_comm]
    have hrk : insert (i+1) (S \ blockers S i) = S.erase (i-1) := by
      ext x
      rw [hh]
      simp only [mem_insert, mem_sdiff, mem_singleton, mem_erase]
      by_cases hx : x = i+1
      · simp [hx,Ne.symm hjk,hkS]
      · simp [hx, and_comm]
    rw [force_eq_insert_sdiff, hp, ite_eq_right hmi']
    conv_rhs => rw [hh, sum_pair hjk]
    rw [he _ hj, he _ hk, hrj, hrk, ite_eq_right hmj, ite_eq_right hmk]
    ring

theorem sum_blockers (f : ℕ → Record → ℕ → ℤ) :
    (∑ i ∈ positions s, ∑ S ∈ records s, ∑ j ∈ blockers S i, f i S j) =
      ∑ S ∈ records s, ∑ j ∈ S, ∑ i ∈ (positions s).filter (Adj j), f i S j := by
  rw [sum_comm]
  apply sum_congr rfl
  intro S hS
  simp only [blockers, sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by
    by_cases ha : Adj i j
    · simp [ha,ha.symm]
    · have ha' : ¬ Adj j i := fun hb => ha hb.symm
      simp [ha,ha']

theorem sum_exchange (hs : 3 ≤ s) (h : Record → ℤ) :
    (∑ i ∈ positions s, ∑ S ∈ records s, ∑ j ∈ blockers S i,
      2*u s S*(h (insert j (outside S i j)) - h (insert i (outside S i j)))) = 0 := by
  let f := fun i S j => 2*u s S*(h (insert j (outside S i j)) - h (insert i (outside S i j)))
  have he : (∑ i ∈ positions s, ∑ S ∈ records s, ∑ j ∈ blockers S i, f i S j) =
      ∑ i ∈ positions s, ∑ j ∈ (positions s).filter (Adj i),
        ∑ S ∈ (records s).filter (j ∈ ·), f i S j := by
    apply sum_congr rfl
    intro i hi
    have hb (S : Record) (hS : S ∈ records s) :
        blockers S i = ((positions s).filter (Adj i)).filter (· ∈ S) := by
      ext j
      simp only [blockers, mem_filter]
      have hsub := (mem_records.mp hS).1
      exact ⟨fun h => ⟨⟨hsub h.1, h.2⟩,h.1⟩,fun h => ⟨h.2,h.1.2⟩⟩
    calc
      _ = ∑ S ∈ records s, ∑ j ∈ (positions s).filter (Adj i),
          if j ∈ S then f i S j else 0 := by
        apply sum_congr rfl
        intro S hS
        rw [hb S hS, sum_filter]
      _ = _ := by rw [sum_comm]; simp only [sum_filter]
  rw [he]
  calc
    _ = ∑ i ∈ positions s, ∑ ij ∈ (choices s).filter (fun ij => ij.1 = i),
        ∑ S ∈ (records s).filter (ij.2 ∈ ·), f ij.1 S ij.2 := by
      exact sum_congr rfl fun i hi =>
        (sum_first_choice hi (fun ij => ∑ S ∈ (records s).filter (ij.2 ∈ ·), f ij.1 S ij.2)).symm
    _ = _ := by
      rw [sum_fiberwise_of_maps_to (fun ij hij => (mem_choices.mp hij).1)]
      exact swaps_cancel hs h

theorem sum_erase_as_insert (f : Record → ℕ → ℤ) :
    (∑ S ∈ records s, ∑ j ∈ S, f S j) =
      ∑ S ∈ records s, ∑ j ∈ moves s S, f (insert j S) j := by
  rw [sum_insert_as_erase]
  exact sum_congr rfl fun S _ => sum_congr rfl fun j hj => by rw [insert_erase hj]

def erasureTerm (s : ℕ) (h : Record → ℤ) (i : ℕ) (S : Record) (j : ℕ) :=
  (p s i-2) * u s S * (h S - h (S.erase j))

def insertionTerm (s : ℕ) (h : Record → ℤ) (i : ℕ) (S : Record) (j : ℕ) :=
  if i ∈ moves s (S.erase j) then (p s i-2) * u s S * edgeDifference h (S.erase j) i else 0

theorem sum_erasure (h : Record → ℤ) :
    (∑ i ∈ positions s, ∑ S ∈ records s, ∑ j ∈ blockers S i, erasureTerm s h i S j) =
      -(∑ S ∈ records s, ∑ j ∈ moves s S, ∑ i ∈ (positions s).filter (Adj j),
        (p s i-2) * V s S j * edgeDifference h S j) := by
  rw [sum_blockers, sum_erase_as_insert]
  simp only [← sum_neg_distrib]
  apply sum_congr rfl
  intro S hS
  apply sum_congr rfl
  intro j hj
  apply sum_congr rfl
  intro i hi
  simp only [erasureTerm, V, edgeDifference, ite_eq_left hj,
    erase_insert (mem_filter.mp hj).2.1]
  ring

theorem sum_mask_mem (A B : Record) (hB : B ⊆ A) (f : ℕ → ℤ) :
    (∑ x ∈ A, if x ∈ B then f x else 0) = ∑ x ∈ B, f x := by
  rw [← sum_filter]
  congr 1
  ext x
  exact ⟨fun hx => (mem_filter.mp hx).2, fun hx => mem_filter.mpr ⟨hB hx,hx⟩⟩

theorem sum_insertion (h : Record → ℤ) :
    (∑ i ∈ positions s, ∑ S ∈ records s, ∑ j ∈ blockers S i, insertionTerm s h i S j) =
      ∑ S ∈ records s, ∑ i ∈ moves s S, ∑ j ∈ (positions s).filter (Adj i),
        (p s i-2) * V s S j * edgeDifference h S i := by
  rw [sum_blockers, sum_erase_as_insert]
  apply sum_congr rfl
  intro S hS
  let f := fun i j => (p s i-2) * V s S j * edgeDifference h S i
  calc
    _ = ∑ j ∈ moves s S, ∑ i ∈ moves s S, if Adj j i then f i j else 0 := by
      apply sum_congr rfl
      intro j hj
      simp only [insertionTerm, V, f, ite_eq_left hj, erase_insert (mem_filter.mp hj).2.1,
        sum_filter]
      rw [← sum_mask_mem (positions s) (moves s S) (filter_subset _ _) (fun i =>
        if Adj j i then (p s i-2)*u s (insert j S)*edgeDifference h S i else 0)]
      exact sum_congr rfl fun i _ => by
        by_cases ha : Adj j i <;> simp [ha]
    _ = ∑ i ∈ moves s S, ∑ j ∈ moves s S, if Adj i j then f i j else 0 := by
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
        simp only [show Adj j i ↔ Adj i j from ⟨Adj.symm,Adj.symm⟩]
    _ = _ := by
      apply sum_congr rfl
      intro i hi
      rw [← sum_filter]
      apply sum_subset_zero_on_sdiff (filter_subset_filter _ (filter_subset _ _))
      · intro j hj
        have hn : j ∉ moves s S := fun hm =>
          (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨hm,(mem_filter.mp (mem_sdiff.mp hj).1).2⟩)
        simp [V,hn]
      · intro j hj
        rfl

theorem sum_direct (h : Record → ℤ) :
    (∑ i ∈ positions s, ∑ S ∈ records s,
      if i ∈ moves s S then p s i * u s S * edgeDifference h S i else 0) =
      ∑ S ∈ records s, ∑ i ∈ moves s S, p s i * u s S * edgeDifference h S i := by
  rw [sum_comm]
  apply sum_congr rfl
  intro S hS
  exact sum_mask_mem _ _ (filter_subset _ _) _

theorem force_route_weighted {i : ℕ} {S : Record} (hS : S ∈ records s) (hi : i ∈ positions s)
    (h : Record → ℤ) :
    p s i * u s S * (h S - h (force S i)) =
      (if i ∈ moves s S then p s i * u s S * edgeDifference h S i else 0) +
      (∑ j ∈ blockers S i, erasureTerm s h i S j) +
      (∑ j ∈ blockers S i, insertionTerm s h i S j) +
      (∑ j ∈ blockers S i, 2*u s S*(h (insert j (outside S i j)) -
        h (insert i (outside S i j)))) := by
  have he := congrArg (fun x : ℤ => u s S * x) (force_route hS hi h)
  simp only [erasureTerm, insertionTerm, mul_add, Finset.mul_sum, sum_add_distrib, mul_ite,
    mul_zero, mul_assoc, mul_left_comm, mul_comm] at he ⊢
  omega

theorem cancellation (hs : 3 ≤ s) (h : Record → ℤ) :
    (∑ S ∈ records s, excess s S * h S) =
    ∑ S ∈ records s, ∑ i ∈ moves s S, X s S i * (h S - h (insert i S)) := by
  rw [force_departures hs h]
  have he := sum_congr rfl (fun i (hi : i ∈ positions s) =>
    sum_congr rfl (fun S (hS : S ∈ records s) => force_route_weighted hS hi h))
  rw [he]
  simp only [sum_add_distrib, sum_direct, sum_erasure, sum_insertion, sum_exchange hs h, add_zero]
  simp only [← sum_neg_distrib, ← sum_add_distrib, edgeDifference, X, add_mul, Finset.sum_mul]
  apply sum_congr rfl
  intro S hS
  apply sum_congr rfl
  intro i hi
  rw [add_assoc, ← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro j hj
  ring

def used (S : Record) : Record := S ∪ S.image (fun i => i+1)
def IsGap (s : ℕ) (S : Record) (a L : ℕ) : Prop :=
  1 ≤ L ∧ a+L+1 ≤ s ∧
  (∀ k ∈ Icc (a+1) (a+L+1), k ∉ used S) ∧
  (a = 0 ∨ a ∈ used S) ∧ (a+L+1 = s ∨ a+L+2 ∈ used S)

def Rows (m : ℕ) (R : ℕ → ℤ) : Prop :=
  ∃ H : ℕ, ∃ c : ℕ → ℕ, ∀ j, R j = ∑ h ∈ range H, (c h : ℤ) * walk m h j

def layers (L : ℕ) (R : ℕ → ℤ) (i : ℕ) : ℤ :=
  ∑ a ∈ range (min i (L+1-i)), R (L-1-2*a)

def GapProfile (s : ℕ) (S : Record) (a L : ℕ) : Prop :=
  ∃ R : ℕ → ℤ, Rows (s-2) R ∧
    (S = ∅ → ∀ j, R j = (walk (s-2) 0 j : ℤ)) ∧
    u s S = R (L+1) ∧ ∀ i ∈ Icc 1 L, V s S (a+i) = layers L R i

def GapProfiles (s : ℕ) : Prop :=
  ∀ S ∈ records s, ∀ a L, IsGap s S a L → GapProfile s S a L

theorem walk_zero_of_far (m h j : ℕ) (hx : h > m+j) :
    walk m h j = 0 := by
  induction m generalizing j with
  | zero => simp [walk, show h ≠ j by omega]
  | succ m ih =>
    rw [walk, ih (j+1) (by omega)]
    split_ifs with hj
    · rfl
    · simpa only [zero_add] using ih (j-1) (by omega)

theorem walk_zero_of_high (m h j : ℕ) (hx : j > m+h) :
    walk m h j = 0 := by
  induction m generalizing j with
  | zero => simp [walk, show h ≠ j by omega]
  | succ m ih =>
    rw [walk, ih (j+1) (by omega), ite_eq_right (by omega : j ≠ 0), ih (j-1) (by omega)]

theorem walk_zero_of_parity (m h j : ℕ) (hx : (m+h) % 2 ≠ j % 2) :
    walk m h j = 0 := by
  induction m generalizing j with
  | zero => simp [walk, show h ≠ j by omega]
  | succ m ih =>
    rw [walk, ih (j+1) (by omega)]
    split_ifs with hj
    · rfl
    · simpa only [zero_add] using ih (j-1) (by omega)

theorem walk_convolution (a b h H j : ℕ) (hH : h+a < H) :
    walk (a+b) h j = ∑ k ∈ range H, walk a h k * walk b k j := by
  induction b generalizing j with
  | zero =>
    simp only [Nat.add_zero, walk, mul_ite, mul_one, mul_zero]
    rw [sum_ite_eq' _ _ _]
    split_ifs with hj
    · rfl
    · exact walk_zero_of_high _ _ _ (by have := not_lt.mp (fun e => hj (mem_range.mpr e)); omega)
  | succ b ih =>
    rw [Nat.add_succ, walk, ih]
    simp only [walk, mul_add, sum_add_distrib]
    by_cases hj : j = 0
    · simp [hj]
    · simp only [hj, ite_false]
      rw [ih]

theorem rows_shorten {m r : ℕ} {R : ℕ → ℤ} (h : Rows m R) (hr : r ≤ m) :
    Rows r R := by
  obtain ⟨H, c, hc⟩ := h
  refine ⟨H+(m-r), fun k => ∑ h ∈ range H, c h * walk (m-r) h k, ?_⟩
  intro j
  rw [hc]
  have hconv (k : ℕ) (hk : k ∈ range H) :
      walk m k j = ∑ h ∈ range (H+(m-r)), walk (m-r) k h * walk r h j := by
    have hh := mem_range.mp hk
    rw [← walk_convolution _ _ _ _ _ (by omega : k+(m-r) < H+(m-r))]
    congr 1
    omega
  calc
    _ = ∑ k ∈ range H, ∑ h ∈ range (H+(m-r)),
        (c k : ℤ) * walk (m-r) k h * walk r h j := by
      apply sum_congr rfl
      intro k hk
      simp only [hconv k hk, Nat.cast_sum, Nat.cast_mul, Finset.mul_sum, mul_assoc]
    _ = _ := by rw [sum_comm]; simp only [Nat.cast_sum, Nat.cast_mul, Finset.sum_mul]

def chooseInt (m : ℕ) (k : ℤ) : ℤ :=
  if 0 ≤ k then (m.choose k.toNat : ℤ) else 0

theorem chooseInt_step (m : ℕ) (k : ℤ) :
    chooseInt (m+1) k = chooseInt m (k-1) + chooseInt m k := by
  by_cases hn : k < 0
  · simp only [chooseInt, ite_eq_right (show ¬ 0 ≤ k by omega),
      ite_eq_right (show ¬ 0 ≤ k-1 by omega), add_zero]
  by_cases he : k = 0
  · subst k
    simp [chooseInt]
  have hk : k.toNat = (k-1).toNat + 1 := by omega
  simp only [chooseInt, ite_eq_left (show 0 ≤ k by omega),
    ite_eq_left (show 0 ≤ k-1 by omega)]
  rw [hk, Nat.choose_succ_succ]
  push_cast
  rfl

theorem walk_binomial (m j : ℕ) (hp : j % 2 = m % 2) :
    (walk m 0 j : ℤ) = chooseInt m (((m : ℤ)-j)/2) -
      chooseInt m (((m : ℤ)-j)/2-1) := by
  induction m generalizing j with
  | zero =>
    cases j with
    | zero => decide
    | succ j =>
      rw [walk, ite_eq_right (Ne.symm (Nat.succ_ne_zero j))]
      unfold chooseInt
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      rfl
  | succ m ih =>
    rw [walk]
    by_cases hz : j = 0
    · subst j
      simp only [ite_true, add_zero, Nat.cast_zero, sub_zero, Nat.cast_succ]
      rw [ih 1 (by omega), chooseInt_step m ((m+1 : ℤ)/2),
        chooseInt_step m ((m+1 : ℤ)/2-1)]
      have he : (m+1 : ℤ)/2-1 = ((m : ℤ)-1)/2 := by omega
      have hsym : chooseInt m ((m+1 : ℤ)/2) = chooseInt m (((m : ℤ)-1)/2) := by
        have hm : 1 ≤ m := by omega
        simp only [chooseInt, ite_eq_left (show 0 ≤ (m+1 : ℤ)/2 by omega),
          ite_eq_left (show 0 ≤ ((m : ℤ)-1)/2 by omega)]
        have ht : m - (((m : ℤ)-1)/2).toNat = ((m+1 : ℤ)/2).toNat := by omega
        rw [← ht, Nat.choose_symm (by omega)]
      simp only [Nat.cast_succ, he]
      rw [hsym]
      simp only [Nat.cast_zero, zero_add]
      omega
    · rw [ite_eq_right hz, Nat.cast_add, ih _ (by omega), ih _ (by omega)]
      simp only [Nat.cast_succ]
      let k : ℤ := ((m+1 : ℤ)-j)/2
      have hk1 : ((m : ℤ)-((j : ℤ)+1))/2 = k-1 := by dsimp [k]; omega
      have hk2 : ((m : ℤ)-(↑(j-1) : ℤ))/2 = k := by dsimp [k]; omega
      rw [hk1, hk2]
      change _ = chooseInt (m+1) k - chooseInt (m+1) (k-1)
      rw [chooseInt_step, chooseInt_step]
      omega

theorem walk_reflect (m j : ℕ) (hp : j % 2 = m % 2) (hj : j ≤ m) :
    walk m 0 j + (if (m-j)/2 = 0 then 0 else m.choose ((m-j)/2-1)) =
      m.choose ((m-j)/2) := by
  have h := walk_binomial m j hp
  have hk : (((m : ℤ)-j)/2).toNat = (m-j)/2 := by omega
  simp only [chooseInt, ite_eq_left (show 0 ≤ ((m : ℤ)-j)/2 by omega), hk] at h
  split_ifs with hz
  · have hn : ¬ 0 ≤ ((m : ℤ)-j)/2-1 := by omega
    rw [ite_eq_right hn, sub_zero] at h
    omega
  · have hn : 0 ≤ ((m : ℤ)-j)/2-1 := by omega
    have hk' : (((m : ℤ)-j)/2-1).toNat = (m-j)/2-1 := by omega
    rw [ite_eq_left hn, hk'] at h
    omega

theorem walk_order (m lo hi : ℕ) (hstart : lo ≤ hi)
    {k j : ℕ} (hle : k ≤ j) (hp : k % 2 = j % 2) :
    walk m hi k * walk m lo j ≤ walk m hi j * walk m lo k := by
  induction m generalizing k j with
  | zero =>
    by_cases he : k = j
    · subst j; exact le_rfl
    simp only [walk]
    by_cases h1 : hi = k <;> by_cases h2 : lo = j <;> simp [h1, h2]
    omega
  | succ m ih =>
    by_cases he : k = j
    · subst j; exact le_rfl
    have hsep : k+2 ≤ j := by omega
    have h11 := ih (k := k+1) (j := j+1) (by omega) (by omega)
    have h12 := ih (k := k+1) (j := j-1) (by omega) (by omega)
    have hJ : j ≠ 0 := by omega
    cases k with
    | zero =>
      simp only [walk, hJ, ite_false, ite_true, add_zero, Nat.zero_add]
      simpa only [Nat.mul_add, ← Nat.add_mul] using Nat.add_le_add h11 h12
    | succ k =>
      have h21 := ih (k := k) (j := j+1) (by omega) (by omega)
      have h22 := ih (k := k) (j := j-1) (by omega) (by omega)
      simp only [walk, hJ, Nat.succ_ne_zero, ite_false, Nat.succ_sub_one,
        Nat.mul_add, Nat.add_mul]
      omega

theorem tail_exchange (m h j : ℕ) (hj : 2 ≤ j) (_hp : (m+h) % 2 = j % 2) :
    walk m h (j-2) * walk m (h % 2) j ≤ walk m h j * walk m (h % 2) (j-2) := by
  exact walk_order m (h % 2) h (Nat.mod_le _ _) (by omega) (by omega)

theorem walk_ballot_mul (m j : ℕ) (hj : j ≤ m) (hp : j % 2 = m % 2) :
    ((m : ℤ)+1) * walk m 0 j =
      ((j : ℤ)+1) * (m+1).choose ((m-j)/2) := by
  let k := (m-j)/2
  have hk : k ≤ m := by dsimp [k]; omega
  have hk' : (j : ℤ)+1 = (m : ℤ)+1-2*k := by dsimp [k]; omega
  have hx := walk_binomial m j hp
  change (walk m 0 j : ℤ) = chooseInt m _ - chooseInt m _ at hx
  have he : ((m : ℤ)-j)/2 = k := by dsimp [k]; omega
  rw [he] at hx
  have hx' : (walk m 0 j : ℤ) = 2*chooseInt m k - chooseInt (m+1) k := by
    rw [chooseInt_step]
    linarith only [hx]
  have hy : ((m : ℤ)+1) * (m.choose k : ℤ) =
      ((m : ℤ)+1-k) * ((m+1).choose k : ℤ) := by
    have h := congrArg (fun z : ℕ => (z : ℤ)) (Nat.choose_mul_succ_eq m k)
    simpa only [Nat.cast_mul, Nat.cast_succ, Nat.cast_sub (show k ≤ m+1 by omega), mul_comm] using h
  have hn (m : ℕ) : chooseInt m k = (m.choose k : ℤ) := by simp [chooseInt]
  rw [hn, hn] at hx'
  rw [hx', hk']
  change _ = _ * ((m+1).choose k : ℤ)
  calc
    _ = 2*(((m : ℤ)+1)*(m.choose k : ℤ)) - ((m : ℤ)+1)*((m+1).choose k : ℤ) := by ring
    _ = _ := by rw [hy]; ring

namespace BlockWalk

def dropPositions (k : ℕ) (S : Record) : Record :=
  (S.filter (k < ·)).image (· - k)

def addPositions (k : ℕ) (S : Record) : Record := S.image (· + k)

def leftPositions (i : ℕ) (S : Record) : Record := S.filter (· < i)

theorem mem_dropPositions {k j : ℕ} {S : Record} :
    j ∈ dropPositions k S ↔ 1 ≤ j ∧ j+k ∈ S := by
  simp only [dropPositions,mem_image,mem_filter]
  constructor
  · rintro ⟨i,⟨hi,hik⟩,he⟩
    exact ⟨by omega,(show i = j+k by omega) ▸ hi⟩
  · rintro ⟨hj,hi⟩
    exact ⟨j+k,⟨hi,by omega⟩,by omega⟩

theorem mem_addPositions {k j : ℕ} {S : Record} :
    j ∈ addPositions k S ↔ k ≤ j ∧ j-k ∈ S := by
  simp only [addPositions,mem_image]
  constructor
  · rintro ⟨i,hi,he⟩
    exact ⟨by omega,(show i = j-k by omega) ▸ hi⟩
  · rintro ⟨hj,hi⟩
    exact ⟨j-k,hi,by omega⟩

theorem addPositions_card (k : ℕ) (S : Record) :
    (addPositions k S).card = S.card :=
  card_image_of_injective S (fun _ _ h => Nat.add_right_cancel h)

theorem dropPositions_record {s k : ℕ} {S : Record} (hS : S ∈ records s) :
    dropPositions k S ∈ records (s-k) := by
  obtain ⟨hpos,hstable⟩ := mem_records.mp hS
  refine mem_records.mpr ⟨?_,?_⟩
  · intro j hj
    obtain ⟨hj,hjk⟩ := mem_dropPositions.mp hj
    have := mem_positions.mp (hpos hjk)
    exact mem_positions.mpr (by omega)
  · intro j hj hn
    have hj' := (mem_dropPositions.mp hj).2
    have hn' := (mem_dropPositions.mp hn).2
    exact hstable (j+k) hj' ((show j+1+k = j+k+1 by omega) ▸ hn')

theorem addPositions_record {s k : ℕ} {S : Record} (hS : S ∈ records s) :
    addPositions k S ∈ records (s+k) := by
  obtain ⟨hpos,hstable⟩ := mem_records.mp hS
  refine mem_records.mpr ⟨?_,?_⟩
  · intro j hj
    obtain ⟨hj,hjk⟩ := mem_addPositions.mp hj
    have := mem_positions.mp (hpos hjk)
    exact mem_positions.mpr (by omega)
  · intro j hj hn
    obtain ⟨hj,hjk⟩ := mem_addPositions.mp hj
    have hn' := (mem_addPositions.mp hn).2
    exact hstable (j-k) hjk ((show j+1-k = j-k+1 by omega) ▸ hn')

theorem drop_addPositions {s k : ℕ} {S : Record} (hS : S ∈ records s) :
    dropPositions k (addPositions k S) = S := by
  ext i
  simp only [mem_dropPositions,mem_addPositions,Nat.add_sub_cancel,Nat.le_add_left,true_and]
  exact ⟨And.right, fun hi => ⟨(mem_positions.mp ((mem_records.mp hS).1 hi)).1,hi⟩⟩

theorem add_dropPositions {k : ℕ} {S : Record} (hS : ∀ i ∈ S, k < i) :
    addPositions k (dropPositions k S) = S := by
  ext i
  simp only [mem_addPositions,mem_dropPositions]
  constructor
  · rintro ⟨hi,_,hm⟩
    rwa [Nat.sub_add_cancel hi] at hm
  · intro hi
    have hk := hS i hi
    exact ⟨by omega,by omega,by rwa [Nat.sub_add_cancel (by omega : k ≤ i)]⟩

theorem dropPositions_dropPositions (a b : ℕ) (S : Record) :
    dropPositions a (dropPositions b S) = dropPositions (a+b) S := by
  ext i
  simp only [mem_dropPositions,Nat.add_assoc]
  constructor
  · rintro ⟨hi,_,hm⟩
    exact ⟨hi,hm⟩
  · rintro ⟨hi,hm⟩
    exact ⟨hi,by omega,hm⟩

theorem dropPositions_leftPositions {k i : ℕ} {S : Record} (hki : k ≤ i) :
    dropPositions k (leftPositions i S) = leftPositions (i-k) (dropPositions k S) := by
  ext j
  simp only [leftPositions,mem_filter,mem_dropPositions]
  constructor
  · rintro ⟨hi,hm,hlt⟩
    exact ⟨⟨hi,hm⟩,by omega⟩
  · rintro ⟨⟨hi,hm⟩,hlt⟩
    exact ⟨hi,hm,by omega⟩

theorem leftPositions_record {s i : ℕ} {S : Record} (hS : S ∈ records s) (hi : i ∈ S) :
    leftPositions i S ∈ records (i-1) := by
  obtain ⟨hsp,hst⟩ := mem_records.mp hS
  refine mem_records.mpr ⟨?_,?_⟩
  · intro j hj
    obtain ⟨hj,hji⟩ := mem_filter.mp hj
    have hjpos := mem_positions.mp (hsp hj)
    have hne : j+1 ≠ i := fun h => hst j hj (h.symm ▸ hi)
    exact mem_positions.mpr (by omega)
  · intro j hj hnext
    exact hst j (mem_filter.mp hj).1 (mem_filter.mp hnext).1

def joinPositions (i : ℕ) (A B : Record) : Record :=
  insert i (A ∪ addPositions (i+1) B)

theorem joinPositions_record {s i : ℕ} (hi : i ∈ positions s)
    {A B : Record} (hA : A ∈ records (i-1)) (hB : B ∈ records (s-i-1)) :
    joinPositions i A B ∈ records s := by
  obtain ⟨hip,his⟩ := mem_positions.mp hi
  obtain ⟨hap,has⟩ := mem_records.mp hA
  obtain ⟨hbp,hbs⟩ := mem_records.mp (addPositions_record (k := i+1) hB)
  have hright (j : ℕ) (hj : j ∈ addPositions (i+1) B) : i+2 ≤ j ∧ j < s := by
    obtain ⟨hj',hm⟩ := mem_addPositions.mp hj
    have h := mem_positions.mp ((mem_records.mp hB).1 hm)
    omega
  refine mem_records.mpr ⟨?_,?_⟩
  · intro j hj
    rcases mem_insert.mp hj with rfl | hj
    · exact hi
    rcases mem_union.mp hj with hj | hj
    · have := mem_positions.mp (hap hj)
      exact mem_positions.mpr (by omega)
    · have := hright j hj
      exact mem_positions.mpr (by omega)
  · intro j hj hn
    have cases_mem (k : ℕ) (hk : k ∈ joinPositions i A B) :
        (k = i) ∨ (k ∈ A ∧ k < i-1) ∨ (k∈addPositions (i+1) B ∧ i+2 ≤ k) := by
      rcases mem_insert.mp hk with rfl | hk
      · exact Or.inl rfl
      rcases mem_union.mp hk with hk | hk
      · exact Or.inr (Or.inl ⟨hk,(mem_positions.mp (hap hk)).2⟩)
      · exact Or.inr (Or.inr ⟨hk,(hright k hk).1⟩)
    rcases cases_mem j hj with h | ⟨h,hl⟩ | ⟨h,hr⟩ <;>
      rcases cases_mem (j+1) hn with h' | ⟨h',hl'⟩ | ⟨h',hr'⟩
    all_goals first | exact has j h h' | exact hbs j h h' | omega

theorem split_joinPositions {s i : ℕ} {A B : Record}
    (hA : A ∈ records (i-1)) (hB : B ∈ records (s-i-1)) :
    leftPositions i (joinPositions i A B) = A ∧
      dropPositions (i+1) (joinPositions i A B) = B := by
  have hap (j : ℕ) (h : j ∈ A) := mem_positions.mp ((mem_records.mp hA).1 h)
  have hbp (j : ℕ) (h : j ∈ B) := mem_positions.mp ((mem_records.mp hB).1 h)
  constructor
  · ext j
    simp only [leftPositions,joinPositions,mem_filter,mem_insert,mem_union,mem_addPositions]
    constructor
    · rintro ⟨rfl | h | ⟨h,_⟩,hi⟩
      · omega
      · exact h
      · omega
    · intro h
      exact ⟨Or.inr (Or.inl h),by have := hap j h; omega⟩
  · ext j
    simp only [mem_dropPositions,joinPositions,mem_insert,mem_union,mem_addPositions,
      Nat.add_sub_cancel,Nat.le_add_left,true_and]
    constructor
    · rintro ⟨_,h | h | h⟩
      · omega
      · have := hap _ h
        omega
      · exact h
    · intro h
      exact ⟨(hbp j h).1,Or.inr (Or.inr h)⟩

theorem join_splitPositions {S : Record} {s i : ℕ} (hS : S ∈ records s) (hi : i ∈ S) :
    joinPositions i (leftPositions i S) (dropPositions (i+1) S) = S := by
  ext j
  simp only [joinPositions,leftPositions,mem_insert,mem_union,mem_filter,mem_addPositions,
    mem_dropPositions]
  constructor
  · rintro (rfl | ⟨hj,_⟩ | ⟨hle,_,hj⟩)
    · exact hi
    · exact hj
    · rwa [Nat.sub_add_cancel hle] at hj
  · intro hj
    have hn : j ≠ i+1 := fun he => (mem_records.mp hS).2 i hi (he ▸ hj)
    rcases (show j = i ∨ j < i ∨ i+2 ≤ j by omega) with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨hj,h⟩)
    · exact Or.inr (Or.inr ⟨by omega,by omega,(Nat.sub_add_cancel (by omega : i+1 ≤ j)).symm ▸ hj⟩)

theorem joinPositions_card {s i : ℕ} {A B : Record}
    (hA : A ∈ records (i-1)) (_hB : B ∈ records (s-i-1)) :
    (joinPositions i A B).card = A.card+B.card+1 := by
  have hap (j : ℕ) (h : j ∈ A) := mem_positions.mp ((mem_records.mp hA).1 h)
  have hn : i ∉ A ∪ addPositions (i+1) B := by
    simp only [mem_union,mem_addPositions]
    rintro (h | h)
    · have := hap i h
      omega
    · omega
  have hd : Disjoint A (addPositions (i+1) B) := by
    rw [disjoint_left]
    intro j ha hb
    have := hap j ha
    have := (mem_addPositions.mp hb).1
    omega
  rw [joinPositions,card_insert_of_notMem hn,card_union_of_disjoint hd,addPositions_card]

theorem records_zero : records 0 = {∅} := by
  ext S
  simp only [mem_records,mem_singleton]
  constructor
  · rintro ⟨h,_⟩
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    have := mem_positions.mp (h hi)
    omega
  · rintro rfl
    simp [Stable]

theorem records_one : records 1 = {∅} := by
  ext S
  simp only [mem_records,mem_singleton]
  constructor
  · rintro ⟨h,_⟩
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    have := mem_positions.mp (h hi)
    omega
  · rintro rfl
    simp [Stable]

def recordPoly : ℕ → ℕ → Record → Polynomial ℤ
  | g, 0, _ => block g
  | g, 1, _ => block (g+1)
  | g, k+2, S => if 1 ∈ S then block g * recordPoly 0 k (dropPositions 2 S)
    else recordPoly (g+1) (k+1) (dropPositions 1 S)

theorem recordPoly_take {g s : ℕ} {S : Record} (hs : 2 ≤ s) (h : 1 ∈ S) :
    recordPoly g s S = block g * recordPoly 0 (s-2) (dropPositions 2 S) := by
  obtain ⟨k,rfl⟩ : ∃ k, s = k+2 := ⟨s-2,by omega⟩
  simp [recordPoly,h]

theorem recordPoly_skip {g s : ℕ} {S : Record} (hs : 1 ≤ s) (h : 1 ∉ S) :
    recordPoly g s S = recordPoly (g+1) (s-1) (dropPositions 1 S) := by
  rcases s with _ | _ | s
  · omega
  · rfl
  · simp [recordPoly,h]

theorem recordPoly_empty (g s : ℕ) : recordPoly g s ∅ = block (g+s) := by
  induction s using Nat.strong_induction_on generalizing g with
  | ind s ih =>
    rcases s with _ | _ | s
    · simp [recordPoly]
    · rfl
    · rw [recordPoly_skip (by omega) (notMem_empty _)]
      simp only [dropPositions,filter_empty,image_empty]
      rw [ih _ (by omega)]
      congr 1
      omega

theorem recordPoly_positive (g s : ℕ) (S : Record) : BlockPositive (recordPoly g s S) := by
  induction s using Nat.strong_induction_on generalizing g S with
  | ind s ih =>
    rcases s with _ | _ | s
    · exact BlockPositive.of_block _
    · exact BlockPositive.of_block _
    · by_cases h : 1∈S
      · rw [recordPoly_take (by omega) h]
        exact (BlockPositive.of_block _).mul (ih _ (by omega) _ _)
      · rw [recordPoly_skip (by omega) h]
        exact ih _ (by omega) _ _

theorem recordPoly_split {s i : ℕ} {S : Record} (g : ℕ)
    (hS : S ∈ records s) (hi : i ∈ S) :
    recordPoly g s S =
      recordPoly g (i-1) (leftPositions i S) *
        recordPoly 0 (s-i-1) (dropPositions (i+1) S) := by
  induction s using Nat.strong_induction_on generalizing i S g with
  | ind s ih =>
    have hip := mem_positions.mp ((mem_records.mp hS).1 hi)
    by_cases he : i = 1
    · subst i
      rw [recordPoly_take (by omega) hi,show s-1-1 = s-2 by omega]
      rfl
    have h₁ (k : ℕ) (hk : k < i) :
        i-k ∈ dropPositions k S := mem_dropPositions.mpr ⟨by omega,by rwa [Nat.sub_add_cancel hk.le]⟩
    by_cases hm : 1∈S
    · have hn : i ≠ 2 := by
        intro h
        exact (mem_records.mp hS).2 1 hm (by simpa [h] using hi)
      rw [recordPoly_take (s := s) (by omega) hm,
        recordPoly_take (by omega : 2 ≤ i-1) (S := leftPositions i S) (mem_filter.mpr ⟨hm,by omega⟩),
        ih (s-2) (by omega) 0 (dropPositions_record hS) (h₁ 2 (by omega)),mul_assoc,
        dropPositions_leftPositions (by omega),dropPositions_dropPositions,
        show i-1-2 = i-2-1 by omega,show s-2-(i-2)-1 = s-i-1 by omega,
        show i-2+1+2 = i+1 by omega]
    · rw [recordPoly_skip (s := s) (by omega) hm,
        recordPoly_skip (by omega : 1 ≤ i-1) (S := leftPositions i S) (fun h => hm (mem_filter.mp h).1),
        ih (s-1) (by omega) (g+1) (dropPositions_record hS) (h₁ 1 (by omega)),
        dropPositions_leftPositions (by omega),dropPositions_dropPositions,
        show s-1-(i-1)-1 = s-i-1 by omega,show i-1+1+1 = i+1 by omega]

theorem joinPositions_mono {i : ℕ} {A A' B B' : Record}
    (ha : A ⊆ A') (hb : B ⊆ B') : joinPositions i A B ⊆ joinPositions i A' B' := by
  intro j hj
  simp only [joinPositions,mem_insert,mem_union,mem_addPositions] at hj ⊢
  exact hj.imp_right (fun h => h.imp (fun h => ha h) (fun h => ⟨h.1,hb h.2⟩))

theorem leftPositions_mono {i : ℕ} {A B : Record} (h : A ⊆ B) :
    leftPositions i A ⊆ leftPositions i B :=
  fun _ hj => mem_filter.mpr ⟨h (mem_filter.mp hj).1,(mem_filter.mp hj).2⟩

theorem dropPositions_mono {i : ℕ} {A B : Record} (h : A ⊆ B) :
    dropPositions i A ⊆ dropPositions i B :=
  fun _ hj => mem_dropPositions.mpr ⟨(mem_dropPositions.mp hj).1,h (mem_dropPositions.mp hj).2⟩

theorem records_first_present (s : ℕ) :
    (records (s+2)).filter (1 ∈ ·) = (records s).image (joinPositions 1 ∅) := by
  ext T
  simp only [mem_filter,mem_image]
  constructor
  · rintro ⟨hT,h₁⟩
    have hl := leftPositions_record hT h₁
    simp only [Nat.sub_self,records_zero,mem_singleton] at hl
    refine ⟨dropPositions 2 T,?_,?_⟩
    · simpa using (dropPositions_record (k := 2) hT)
    · simpa only [hl] using join_splitPositions hT h₁
  · rintro ⟨B,hB,rfl⟩
    refine ⟨joinPositions_record (mem_positions.mpr (by omega)) ?_ ?_,
      mem_insert_self _ _⟩
    · simp [records_zero]
    · simpa using hB

set_option maxHeartbeats 500000 in
theorem records_first_absent (s : ℕ) :
    (records (s+2)).filter (1 ∉ ·) = (records (s+1)).image (addPositions 1) := by
  ext T
  simp only [mem_filter,mem_image]
  constructor
  · rintro ⟨hT,h₁⟩
    refine ⟨dropPositions 1 T,?_,add_dropPositions ?_⟩
    · simpa using (dropPositions_record (k := 1) hT)
    · intro i hi
      have hpos := mem_positions.mp ((mem_records.mp hT).1 hi)
      have hn : i ≠ 1 := fun h => h₁ (h ▸ hi)
      omega
  · rintro ⟨B,hB,rfl⟩
    have hT := addPositions_record (k := 1) hB
    refine ⟨hT,?_⟩
    intro he
    have hm := (mem_addPositions.mp he).2
    have := mem_positions.mp ((mem_records.mp hB).1 hm)
    omega

def totalPoly (g s : ℕ) : Polynomial ℤ := ∑ S ∈ records s, recordPoly g s S

theorem totalPoly_step (g s : ℕ) :
    totalPoly g (s+2) = block g * totalPoly 0 s + totalPoly (g+1) (s+1) := by
  unfold totalPoly
  rw [← sum_filter_add_sum_filter_not (records (s+2)) (1 ∈ ·) (recordPoly g (s+2)),
    records_first_present,records_first_absent]
  have htake :
      (∑ x ∈ (records s).image (joinPositions 1 ∅), recordPoly g (s+2) x) =
        block g * ∑ S ∈ records s, recordPoly 0 s S := by
    rw [sum_image,Finset.mul_sum]
    · apply sum_congr rfl
      intro T hT
      have h := (split_joinPositions (s := s+2) (i := 1) (A := ∅) (B := T)
        (by simp [records_zero]) (by simpa using hT)).2
      rw [recordPoly_take (S := joinPositions 1 ∅ T) (by omega) (mem_insert_self _ _),h,Nat.add_sub_cancel]
    · intro A hA B hB he
      have hA' := (split_joinPositions (s := s+2) (i := 1) (A := ∅) (B := A)
        (by simp [records_zero]) (by simpa using hA)).2
      have hB' := (split_joinPositions (s := s+2) (i := 1) (A := ∅) (B := B)
        (by simp [records_zero]) (by simpa using hB)).2
      rw [← hA',← hB',he]
  have hskip :
      (∑ x ∈ (records (s+1)).image (addPositions 1), recordPoly g (s+2) x) =
        ∑ S ∈ records (s+1), recordPoly (g+1) (s+1) S := by
    rw [sum_image]
    · apply sum_congr rfl
      intro T hT
      have hn : 1 ∉ addPositions 1 T := fun h => by
        have := mem_positions.mp ((mem_records.mp hT).1 (mem_addPositions.mp h).2)
        omega
      rw [recordPoly_skip (by omega) hn, drop_addPositions hT,show s+2-1 = s+1 by omega]
    · intro A hA B hB he
      rw [← drop_addPositions (k := 1) hA,← drop_addPositions (k := 1) hB,he]
  rw [htake,hskip]

theorem totalPoly_succ (g s : ℕ) :
    totalPoly g (s+1) =
      block g*Polynomial.X^(s+1) - (if g = 0 then 0 else block (g-1)*Polynomial.X^s) := by
  induction s using Nat.strong_induction_on generalizing g with
  | ind s ih =>
    rcases s with _ | s
    ·
      rw [totalPoly,records_one,sum_singleton]
      simp only [recordPoly,pow_zero,mul_one]
      cases g with
      | zero => simp
      | succ g =>
        rw [show g+1+1 = g+2 by omega,block_succ_succ]
        simp [mul_comm]
    · rw [totalPoly_step g s, ih s (by omega) (g+1)]
      have h₀ : totalPoly 0 s = Polynomial.X^s := by
        cases s with
        | zero => simp [totalPoly,records_zero,recordPoly]
        | succ s => simpa using ih s (by omega) 0
      rw [h₀]
      simp only [Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel]
      rw [add_comm (block g * Polynomial.X^s), sub_add_cancel]
      cases g with
      | zero => simp [pow_succ']
      | succ g =>
        rw [show g+1+1 = g+2 by omega,block_succ_succ,pow_succ' Polynomial.X (s+1)]
        simp only [Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel]
        ring

theorem totalPoly_zero_prefix (s : ℕ) : totalPoly 0 s = Polynomial.X^s := by
  cases s with
  | zero => simp [totalPoly,records_zero,recordPoly]
  | succ s => simpa using totalPoly_succ 0 s

theorem record_double_card {s : ℕ} {D : Record} (hD : D ∈ records s) :
    2*D.card ≤ s := by
  obtain ⟨hpos,hstab⟩ := mem_records.mp hD
  have hd : Disjoint D (addPositions 1 D) := by
    rw [disjoint_left]
    intro j hj hk
    obtain ⟨h,jh⟩ := mem_addPositions.mp hk
    exact hstab (j-1) jh ((show j = j-1+1 by omega) ▸ hj)
  have hsub : D ∪ addPositions 1 D ⊆ Icc 1 s := by
    intro j hj
    rcases mem_union.mp hj with hj | hj
    · have := mem_positions.mp (hpos hj)
      exact mem_Icc.mpr (by omega)
    · obtain ⟨hj,hj'⟩ := mem_addPositions.mp hj
      have := mem_positions.mp (hpos hj')
      exact mem_Icc.mpr (by omega)
  have h := card_le_card hsub
  rw [card_union_of_disjoint hd,addPositions_card,Nat.card_Icc,Nat.add_sub_cancel] at h
  omega

theorem recordPoly_upper {s : ℕ} {D : Record} (hD : D ∈ records s) :
    (∑ S ∈ (records s).filter (D ⊆ ·), recordPoly 0 s S) = Polynomial.X^(s-2*D.card) := by
  induction s using Nat.strong_induction_on generalizing D with
  | ind s ih =>
    by_cases hd : D=∅
    · subst D
      simpa [totalPoly] using totalPoly_zero_prefix s
    obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr hd
    have hip := (mem_records.mp hD).1 hi
    have hip' := mem_positions.mp hip
    let A := leftPositions i D
    let B := dropPositions (i+1) D
    have ha : A ∈ records (i-1) := leftPositions_record hD hi
    have hb : B ∈ records (s-i-1) := by
      simpa only [Nat.sub_add_eq] using (dropPositions_record (k := i+1) hD)
    have hb_record {T : Record} (hT : T∈records s) :
        dropPositions (i+1) T ∈ records (s-i-1) := by
      simpa only [Nat.sub_add_eq] using (dropPositions_record (k := i+1) hT)
    let left := (records (i-1)).filter (A ⊆ ·)
    let right := (records (s-i-1)).filter (B ⊆ ·)
    have hsum :
        (∑ S ∈ (records s).filter (D ⊆ ·), recordPoly 0 s S) =
          ∑ p ∈ left ×ˢ right, recordPoly 0 (i-1) p.1 * recordPoly 0 (s-i-1) p.2 := by
      apply sum_bij (fun T _ => (leftPositions i T,dropPositions (i+1) T))
      · intro T hT
        obtain ⟨hT,hsub⟩ := mem_filter.mp hT
        exact mem_product.mpr ⟨mem_filter.mpr ⟨leftPositions_record hT (hsub hi),
          leftPositions_mono hsub⟩,mem_filter.mpr ⟨hb_record hT,dropPositions_mono hsub⟩⟩
      · intro S hS T hT he
        obtain ⟨hS,hsubS⟩ := mem_filter.mp hS
        obtain ⟨hT,hsubT⟩ := mem_filter.mp hT
        have hs := join_splitPositions hS (hsubS hi)
        have ht := join_splitPositions hT (hsubT hi)
        rw [← hs,← ht]
        exact congrArg (fun p : Record×Record => joinPositions i p.1 p.2) he
      · rintro ⟨C,E⟩ hCE
        obtain ⟨hC,hE⟩ := mem_product.mp hCE
        obtain ⟨hC,hAC⟩ := mem_filter.mp hC
        obtain ⟨hE,hBE⟩ := mem_filter.mp hE
        have hu : D ⊆ joinPositions i C E := by
          rw [← join_splitPositions hD hi]
          exact joinPositions_mono hAC hBE
        obtain ⟨hL,hR⟩ := split_joinPositions hC hE
        exact ⟨joinPositions i C E, mem_filter.mpr ⟨joinPositions_record hip hC hE,hu⟩,
          Prod.ext hL hR⟩
      · intro T hT
        obtain ⟨hT,hsub⟩ := mem_filter.mp hT
        exact recordPoly_split 0 hT (hsub hi)
    rw [hsum,sum_product]
    simp only [← Finset.mul_sum,← Finset.sum_mul]
    dsimp only [left,right]
    rw [ih (i-1) (by omega) ha,ih (s-i-1) (by omega) hb,← pow_add]
    have hcard : D.card = A.card+B.card+1 := by
      have h := joinPositions_card ha hb
      rw [join_splitPositions hD hi] at h
      exact h
    have ha' := record_double_card ha
    have hb' := record_double_card hb
    congr 1
    omega

end BlockWalk

theorem walk_catalan (r : ℕ) : (walk (2*r) 0 0 : ℤ) = catalan r := by
  have hw := walk_ballot_mul (2*r) 0 (by omega) (by omega)
  simp only [Nat.cast_zero,zero_add,one_mul,Nat.sub_zero,Nat.mul_div_cancel_left _ (by omega : 0 < 2)] at hw
  have hc := Nat.choose_mul_succ_eq (2*r) r
  rw [show 2*r+1-r=r+1 by omega] at hc
  have hc' := congrArg (fun k : ℕ => (k : ℤ)) hc
  push_cast at hc'
  have hC := congrArg (fun k : ℕ => (k : ℤ)) (succ_mul_catalan_eq_centralBinom r)
  simp only [Nat.centralBinom,Nat.cast_mul,Nat.cast_add,Nat.cast_one] at hC
  apply (mul_right_inj' (show ((2*r : ℕ) : ℤ)+1 ≠ 0 by omega)).mp
  apply (mul_right_inj' (show (r : ℤ)+1 ≠ 0 by omega)).mp
  push_cast at hw ⊢
  rw [hw]
  calc
    _ = ((2*r+1).choose r : ℤ) * ((r : ℤ)+1) := by ring
    _ = ((2*r).choose r : ℤ) * (2*(r : ℤ)+1) := hc'.symm
    _ = _ := by rw [← hC]; ring

namespace BlockWalk

def recordValue (s m : ℕ) (S : Record) : ℤ :=
  value (recordPoly 0 s S*Polynomial.X^m) 0 0

theorem recordValue_upper {s m : ℕ} {D : Record} (hD : D ∈ records s) :
    (∑ S ∈ (records s).filter (D ⊆ ·), recordValue s m S) = (walk (s-2*D.card+m) 0 0 : ℤ) := by
  unfold recordValue
  rw [← value_sum,← Finset.sum_mul,recordPoly_upper hD,← pow_add,value_X_pow]

theorem count_model {s : ℕ} (hs : 3 ≤ s) {S : Record} (hS : S ∈ records s) :
    u s S = recordValue s (s-2) S ∧ w s S = recordValue s s S := by
  constructor
  · refine exact_of_upper (C := records s) ?_ S hS
    intro D hD
    rw [(prescribed hs hD).1,recordValue_upper hD]
    have := record_double_card hD
    rw [show s-2*D.card+(s-2)=2*(s-1-D.card) by omega,walk_catalan]
  · refine exact_of_upper (C := records s) ?_ S hS
    intro D hD
    rw [(prescribed hs hD).2,recordValue_upper hD]
    have := record_double_card hD
    rw [show s-2*D.card+s=2*(s-D.card) by omega,walk_catalan]

theorem recordValue_combination (m : ℕ) {s H : ℕ} {S : Record} {c : ℕ → ℕ}
    (hc : recordPoly 0 s S = ∑ j ∈ range H, c j • block j) :
    recordValue s m S = ∑ j ∈ range H, (c j : ℤ)*walk m 0 j := by
  unfold recordValue
  rw [hc,Finset.sum_mul,value_sum]
  apply sum_congr rfl
  intro j hj
  rw [smul_mul_assoc,value_nsmul,mul_comm (block j),value_mul_block,value_X_pow]

end BlockWalk

theorem mem_used_of_mem {S : Record} {i : ℕ} (hi : i ∈ S) : i ∈ used S :=
  mem_union_left _ hi

theorem succ_mem_used {S : Record} {i : ℕ} (hi : i ∈ S) : i+1 ∈ used S :=
  mem_union_right _ (mem_image_of_mem _ hi)

theorem moves_iff_unused {S : Record} (hS : S ∈ records s) {i : ℕ} :
    i ∈ moves s S ↔ i ∈ positions s ∧ i ∉ used S ∧ i+1 ∉ used S := by
  rw [moves_iff (mem_records.mp hS).2]
  constructor
  · rintro ⟨hi,hnot,hAdj⟩
    refine ⟨hi,?_,?_⟩
    · simp only [used,mem_union,mem_image]
      rintro (hn | ⟨j,hj,he⟩)
      · exact hnot hn
      · exact hAdj j hj (Or.inr he)
    · simp only [used,mem_union,mem_image]
      rintro (hn | ⟨j,hj,he⟩)
      · exact hAdj (i+1) hn (Or.inl rfl)
      · exact hnot (show i ∈ S from (show j=i by omega) ▸ hj)
  · rintro ⟨hi,hfree,hfree'⟩
    refine ⟨hi,fun h => hfree (mem_used_of_mem h),?_⟩
    intro j hj ha
    rcases ha with he | he
    · exact hfree' (he.symm ▸ mem_used_of_mem hj)
    · exact hfree (he ▸ succ_mem_used hj)

theorem gap_left_border {S : Record} (hS : S ∈ records s) {a L : ℕ}
    (g : IsGap s S a L) (ha : a ≠ 0) :
    a-1 ∈ S ∧ 2 ≤ a ∧ a ∈ positions s ∧ p s a = 4 ∧ V s S a = 0 := by
  obtain ⟨hL,hr,hfree,hl,_⟩ := g
  have haUsed := hl.resolve_left ha
  have haNot : a ∉ S := fun h => hfree (a+1) (mem_Icc.mpr (by omega)) (succ_mem_used h)
  rcases mem_union.mp haUsed with h | h
  · exact (haNot h).elim
  obtain ⟨i,hi,he⟩ := mem_image.mp h
  have hip := mem_positions.mp ((mem_records.mp hS).1 hi)
  have hap : a ∈ positions s := mem_positions.mpr (by omega)
  refine ⟨(show i=a-1 by omega) ▸ hi,by omega,hap,?_,?_⟩
  · simp [p,show a ≠ 1 by omega, show a+1 ≠ s by omega]
  · exact ite_eq_right (fun hu => (moves_iff_unused hS).mp hu |>.2.1 <| haUsed)

theorem gap_right_border {S : Record} (hS : S ∈ records s) {a L : ℕ}
    (g : IsGap s S a L) (hr : a+L+1 ≠ s) :
    a+L+2 ∈ S ∧ a+L+3 ≤ s ∧ (a+L+1) ∈ positions s ∧
      p s (a+L+1) = 4 ∧ V s S (a+L+1) = 0 := by
  obtain ⟨hL,hr',hfree,_,hused⟩ := g
  have hu := hused.resolve_left hr
  have hmem : a+L+2 ∈ S := by
    rcases mem_union.mp hu with h | h
    · exact h
    obtain ⟨i,hi,he⟩ := mem_image.mp h
    exact (hfree i (mem_Icc.mpr (by omega)) (mem_used_of_mem hi)).elim
  have hp := mem_positions.mp ((mem_records.mp hS).1 hmem)
  refine ⟨hmem,by omega,mem_positions.mpr (by omega),?_,?_⟩
  · rw [p,ite_eq_right (by omega : ¬(a+L+1=1 ∨ a+L+1+1=s))]
  · exact ite_eq_right (fun hm => (moves_iff_unused hS).mp hm |>.2.2 <|
      (show a+L+2=a+L+1+1 by omega) ▸ hu)

theorem gap_empty_record {S : Record} (hS : S ∈ records s) {a L : ℕ}
    (g : IsGap s S a L) : S = ∅ ↔ L+1=s := by
  constructor
  · intro h
    have h' : used S = ∅ := by simp [used,h]
    obtain ⟨_,_,_,hl,hr⟩ := g
    simp only [h',notMem_empty,or_false] at hl hr
    omega
  · intro h
    have ha : a=0 := by have := g.2.1; omega
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    have hp := mem_positions.mp ((mem_records.mp hS).1 hi)
    exact g.2.2.1 i (mem_Icc.mpr (by omega)) (mem_used_of_mem hi)

theorem gap_move {S : Record} (hS : S ∈ records s) {a L i : ℕ}
    (g : IsGap s S a L) (hi : i ∈ Icc (a+1) (a+L)) : i ∈ moves s S := by
  have hi' := mem_Icc.mp hi
  have hr := g.2.1
  exact (moves_iff_unused hS).mpr ⟨mem_positions.mpr (by omega),
    g.2.2.1 i (mem_Icc.mpr (by omega)),g.2.2.1 (i+1) (mem_Icc.mpr (by omega))⟩

namespace BlockWalk

theorem recordPoly_singleton {s i : ℕ} (hi : i ∈ positions s) :
    recordPoly 0 s {i} = block (i-1) * block (s-i-1) := by
  have hS : ({i} : Record) ∈ records s := mem_records.mpr
    ⟨by simpa using hi,by simp [Stable]⟩
  have hl : leftPositions i {i} = ∅ := by
    ext j
    simp only [leftPositions,mem_filter,mem_singleton,notMem_empty,iff_false]
    omega
  have hr : dropPositions (i+1) {i} = ∅ := by
    ext j
    simp only [mem_dropPositions,mem_singleton,notMem_empty,iff_false]
    omega
  rw [recordPoly_split 0 hS (mem_singleton_self i),hl,hr,recordPoly_empty,recordPoly_empty]
  simp

theorem recordPoly_initial {s W : ℕ} {S : Record} (hS : S ∈ records s)
    (hW : W ≤ s) (hfree : ∀ i ∈ S, W < i) (hr : W = s ∨ W+1 ∈ S) :
    ∃ p : Polynomial ℤ, BlockPositive p ∧ (S=∅ → p=1) ∧
      recordPoly 0 s S = p * block W ∧
      ∀ i, 1 ≤ i → i+1 ≤ W →
        recordPoly 0 s (insert i S) = p * (block (i-1)*block (W-i-1)) := by
  rcases hr with rfl | hr
  · have he : S=∅ := eq_empty_iff_forall_notMem.mpr fun i hi => by
      have := hfree _ hi
      have := mem_positions.mp ((mem_records.mp hS).1 hi)
      omega
    subst S
    refine ⟨1,BlockPositive.one,fun _ => rfl,by simp [recordPoly_empty],?_⟩
    intro i hi hip
    rw [insert_empty,one_mul,recordPoly_singleton (mem_positions.mpr (by omega))]
  · let p := recordPoly 0 (s-(W+1)-1) (dropPositions (W+2) S)
    have hl : leftPositions (W+1) S = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨hi,hil⟩ := mem_filter.mp hi
      have := hfree i hi
      omega
    refine ⟨p,recordPoly_positive _ _ _,?_,?_,?_⟩
    · rintro rfl
      exact (notMem_empty _ hr).elim
    · rw [recordPoly_split 0 hS hr,hl,recordPoly_empty,show 0+(W+1-1)=W by omega]
      exact mul_comm _ _
    · intro i hi hik
      have hi' : i ∈ positions s := mem_positions.mpr (by omega)
      have hm : i ∈ moves s S := by
        apply (moves_iff (mem_records.mp hS).2).mpr
        refine ⟨hi',fun h => by have := hfree i h; omega,?_⟩
        intro j hj hn
        have := hfree j hj
        unfold Adj at hn
        omega
      have left : leftPositions (W+1) (insert i S) = {i} := by
        ext j
        simp only [leftPositions,mem_filter,mem_insert,mem_singleton]
        constructor
        · rintro ⟨rfl | hj,hn⟩
          · rfl
          · have := hfree j hj
            omega
        · rintro rfl
          exact ⟨Or.inl rfl,by omega⟩
      have right : dropPositions (W+2) (insert i S) = dropPositions (W+2) S := by
        ext j
        simp only [mem_dropPositions,mem_insert]
        constructor
        · rintro ⟨hj,he | hj'⟩
          · omega
          · exact ⟨hj,hj'⟩
        · rintro ⟨hj,hj'⟩
          exact ⟨hj,Or.inr hj'⟩
      rw [recordPoly_split 0 (move_record hS hm) (mem_insert_of_mem hr),left,
        show W+1-1=W by omega,recordPoly_singleton (mem_positions.mpr (by omega)),
        show W+1+1=W+2 by omega,right]
      exact mul_comm _ _

theorem dropPositions_insert {a i : ℕ} {S : Record} (hi : 1 ≤ i) :
    dropPositions a (insert (a+i) S) = insert i (dropPositions a S) := by
  ext j
  simp only [mem_dropPositions,mem_insert]
  constructor
  · rintro ⟨hj,he | hm⟩
    · exact Or.inl (by omega)
    · exact Or.inr ⟨hj,hm⟩
  · rintro (rfl | ⟨hj,hm⟩)
    · exact ⟨hi,Or.inl (by omega)⟩
    · exact ⟨hj,Or.inr hm⟩

theorem leftPositions_insert {b i : ℕ} {S : Record} (h : b ≤ i) :
    leftPositions b (insert i S) = leftPositions b S := by
  ext j
  simp only [leftPositions,mem_filter,mem_insert]
  constructor
  · rintro ⟨rfl | hj,hj'⟩
    · omega
    · exact ⟨hj,hj'⟩
  · rintro ⟨hj,hj'⟩
    exact ⟨Or.inr hj,hj'⟩

theorem recordPoly_gap {s a L : ℕ} {S : Record} (hS : S ∈ records s)
    (g : IsGap s S a L) :
    ∃ p : Polynomial ℤ, BlockPositive p ∧ (S=∅ → p=1) ∧
      recordPoly 0 s S = p*block (L+1) ∧
      ∀ i ∈ Icc 1 L, recordPoly 0 s (insert (a+i) S) =
        p*(block (i-1)*block (L-i)) := by
  have hL := g.1
  have hW := g.2.1
  have hr : a+L+1=s ∨ a+L+2∈S := by
    by_cases h : a+L+1=s
    · exact Or.inl h
    · exact Or.inr (gap_right_border hS g h).1
  by_cases ha : a=0
  · subst a
    simp only [zero_add] at hr hW ⊢
    have hf (i : ℕ) (hi : i ∈ S) : L+1 < i := by
      have hp := mem_positions.mp ((mem_records.mp hS).1 hi)
      by_contra! he
      exact g.2.2.1 i (mem_Icc.mpr (by omega)) (mem_used_of_mem hi)
    obtain ⟨p,hp,hempty,h,hins⟩ := recordPoly_initial (W := L+1) hS hW hf hr
    refine ⟨p,hp,hempty,h,?_⟩
    intro i hi
    have hi' := mem_Icc.mp hi
    simpa only [show L+1-i-1=L-i by omega] using hins i hi'.1 (by omega)
  · obtain ⟨hb,ha₂,_,_,_⟩ := gap_left_border hS g ha
    let T := dropPositions a S
    have hT : T ∈ records (s-a) := dropPositions_record hS
    have hf (i : ℕ) (hi : i ∈ T) : L+1 < i := by
      obtain ⟨hi,hiS⟩ := mem_dropPositions.mp hi
      by_contra! he
      exact g.2.2.1 (i+a) (mem_Icc.mpr (by omega)) (mem_used_of_mem hiS)
    have htr : L+1=s-a ∨ L+1+1∈T := by
      rcases hr with h | h
      · exact Or.inl (by omega)
      · exact Or.inr (mem_dropPositions.mpr ⟨by omega,by rwa [show L+1+1+a=a+L+2 by omega]⟩)
    obtain ⟨q,hq,_,ht,hins⟩ := recordPoly_initial (W := L+1) hT (by omega) hf htr
    let r := recordPoly 0 (a-2) (leftPositions (a-1) S)
    have hsplit (U : Record) (hU : U ∈ records s) (hu : a-1 ∈ U) :
        recordPoly 0 s U = recordPoly 0 (a-2) (leftPositions (a-1) U) *
          recordPoly 0 (s-a) (dropPositions a U) := by
      simpa only [show a-1-1=a-2 by omega,show s-(a-1)-1=s-a by omega,
        show a-1+1=a by omega] using recordPoly_split 0 hU hu
    refine ⟨r*q,(recordPoly_positive _ _ _).mul hq,?_,?_,?_⟩
    · rintro rfl
      exact (notMem_empty _ hb).elim
    · rw [hsplit S hS hb]
      change r * recordPoly 0 (s-a) T = _
      rw [ht,mul_assoc]
    · intro i hi
      have hi' := mem_Icc.mp hi
      have hmove := gap_move hS g (i := a+i) (mem_Icc.mpr (by omega))
      rw [hsplit _ (move_record hS hmove) (mem_insert_of_mem hb),
        leftPositions_insert (by omega),dropPositions_insert hi'.1]
      change r * recordPoly 0 (s-a) (insert i T) = _
      rw [hins i hi'.1 (by omega),show L+1-i-1=L-i by omega,mul_assoc]

theorem polynomial_rows (m : ℕ) {p : Polynomial ℤ} (hp : BlockPositive p) :
    Rows m (fun j => value (p*Polynomial.X^m) 0 j) := by
  obtain ⟨H,c,rfl⟩ := hp.coefficients
  refine ⟨H,c,?_⟩
  intro j
  simp only [Finset.sum_mul,value_sum,smul_mul_assoc,value_nsmul,value_block_mul,value_X_pow]

end BlockWalk

theorem gap_profile (hs : 3 ≤ s) {S : Record} (hS : S ∈ records s)
    {a L : ℕ} (g : IsGap s S a L) : GapProfile s S a L := by
  obtain ⟨p,hp,hempty,hgap,hinsert⟩ := BlockWalk.recordPoly_gap hS g
  let R := fun j => BlockWalk.value (p*Polynomial.X^(s-2)) 0 j
  refine ⟨R,BlockWalk.polynomial_rows _ hp,?_,?_,?_⟩
  · intro h j
    simp only [R,hempty h,one_mul,BlockWalk.value_X_pow]
  · rw [(BlockWalk.count_model hs hS).1,BlockWalk.recordValue,hgap]
    rw [mul_right_comm,BlockWalk.value_mul_block]
  · intro i hi
    have hi' := mem_Icc.mp hi
    have hm := gap_move hS g (i := a+i) (mem_Icc.mpr (by omega))
    rw [V,ite_eq_left hm,(BlockWalk.count_model hs (move_record hS hm)).1,BlockWalk.recordValue,
      hinsert i hi,BlockWalk.block_mul, mul_right_comm,Finset.mul_sum,BlockWalk.value_sum]
    unfold layers
    rw [show min (i-1) (L-i)+1=min i (L+1-i) by omega]
    apply sum_congr rfl
    intro k hk
    rw [show i-1+(L-i)-2*k=L-1-2*k by omega,BlockWalk.value_mul_block]

theorem walk_baseline_pos (m j : ℕ) (hj : j ≤ m) (hp : j % 2 = m % 2) :
    0 < (walk m 0 j : ℤ) := by
  have hh := walk_ballot_mul m j hj hp
  have hpos : (0 : ℤ) < ((j : ℤ)+1) * (m+1).choose ((m-j)/2) :=
    mul_pos (by omega) (by exact_mod_cast Nat.choose_pos (n := m+1) (k := (m-j)/2) (by omega))
  rw [← hh] at hpos
  exact pos_of_mul_pos_right hpos (by omega)

theorem walk_baseline_ratio (m j : ℕ) (hj : 2 ≤ j) (hjm : j ≤ m)
    (hp : j % 2 = m % 2) :
    ((j : ℤ)+1) * ((m : ℤ)-j+2) * (walk m 0 (j-2) : ℤ) =
      ((j : ℤ)-1) * ((m : ℤ)+j+2) * (walk m 0 j : ℤ) := by
  let k := (m-j)/2
  have he : (m-(j-2))/2 = k+1 := by dsimp [k]; omega
  have ha := walk_ballot_mul m j hjm hp
  have hb := walk_ballot_mul m (j-2) (by omega) (by omega)
  change ((m : ℤ)+1) * _ = _ * ((m+1).choose k : ℤ) at ha
  rw [he, Nat.cast_sub hj] at hb
  have hn : k ≤ m+1 := by dsimp [k]; omega
  have hc : ((m+1).choose (k+1) : ℤ) * ((k : ℤ)+1) =
      ((m+1).choose k : ℤ) * ((m : ℤ)+1-k) := by
    have hz := congrArg (fun x : ℕ => (x : ℤ)) (Nat.choose_succ_right_eq (m+1) k)
    simpa only [Nat.cast_mul, Nat.cast_succ, Nat.cast_sub hn] using hz

  have hk1 : (m : ℤ)-j+2 = 2*((k : ℤ)+1) := by dsimp [k]; omega
  have hk2 : (m : ℤ)+j+2 = 2*((m : ℤ)+1-k) := by dsimp [k]; omega
  apply (mul_right_inj' (show (m : ℤ)+1 ≠ 0 by omega)).mp
  rw [hk1, hk2]
  calc
    _ = 2*((j : ℤ)+1)*((k : ℤ)+1)*(((m : ℤ)+1)*(walk m 0 (j-2) : ℤ)) := by ring
    _ = 2*((j : ℤ)+1)*((j : ℤ)-1)*(((m+1).choose (k+1) : ℤ)*((k : ℤ)+1)) := by
      rw [hb]
      push_cast
      ring
    _ = 2*((j : ℤ)-1)*((m : ℤ)+1-k)*(((j : ℤ)+1)*((m+1).choose k : ℤ)) := by
      rw [hc]
      ring
    _ = _ := by rw [← ha]; ring


end KalaiMeagher
