import Conjectures.FiveFlow.EightCycleFarkasCertificate.Partitions

namespace Conjectures.FiveFlow.EightCycleFarkasCertificateAux

open Finset
open scoped Classical

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

def updateFin8 (f : Fin 8 → Fin 4) (i : Fin 8) (c : Fin 4) : Fin 8 → Fin 4 :=
  fun j => if j = i then c else f j

private def to4N (r : Nat) : Fin 4 :=
  ⟨(r % 5 - 1) % 4, Nat.mod_lt _ (by decide)⟩

def foldBlock (cont : (Fin 8 → Fin 4) → ℤ) (s : Nat) (f : Fin 8 → Fin 4) : List (Fin 8) → ℤ
  | [] => 0
  | [last] =>
    let r := s % 5
    if r == 0 then 0
    else if last == 0 then (if r == 4 then cont (updateFin8 f 0 0) else 0)
    else cont (updateFin8 f last (to4N (5 - r)))
  | i :: rest =>
    if i == 0 then
      foldBlock cont (s + 1) (updateFin8 f 0 0) rest
    else
      foldBlock cont (s + 1) (updateFin8 f i 0) rest +
      foldBlock cont (s + 2) (updateFin8 f i 1) rest +
      foldBlock cont (s + 3) (updateFin8 f i 2) rest +
      foldBlock cont (s + 4) (updateFin8 f i 3) rest

def evalFin4 (f : Fin 8 → Fin 4) : ℤ :=
  wTable (f 1) (f 2) (f 3) (f 4) (f 5) (f 6)

def blockSumAux (f : Fin 8 → Fin 4) : List (List (Fin 8)) → ℤ
  | [] => evalFin4 f
  | b :: bl => foldBlock (fun f' => blockSumAux f' bl) 0 f b

def blockSum (bl : List (List (Fin 8))) : ℤ :=
  blockSumAux (fun _ => 0) bl

private lemma valOf4_eq_cast (c : Fin 4) : valOf4 c = ((c.val + 1 : ℕ) : K) := rfl

private lemma valOf4_to4N {x : K} (hx : x ≠ 0) :
    valOf4 (to4N (5 - x.val)) = -x := by
  fin_cases x
  · exact absurd rfl hx
  · rfl
  · rfl
  · rfl
  · rfl

private lemma unique_fin4_neg (x : K) (hx : x ≠ 0) (c : Fin 4) :
    x + valOf4 c = 0 ↔ c = to4N (5 - x.val) := by
  constructor
  · intro h
    have hvc : valOf4 c = -x := eq_neg_of_add_eq_zero_right h
    rw [← valOf4_to4N hx] at hvc
    have := congrArg to4 hvc
    simpa [to4_valOf4] using this
  · rintro rfl
    rw [valOf4_to4N hx]
    ring

def ExtFin4 (f₀ : Fin 8 → Fin 4) (S : Finset (Fin 8)) : Finset (Fin 8 → Fin 4) :=
  (Finset.univ : Finset (Fin 8 → Fin 4)).filter (fun g => ∀ i, i ∉ S → g i = f₀ i)

private lemma extFin4_univ (f₀ : Fin 8 → Fin 4) : ExtFin4 f₀ Finset.univ = Finset.univ := by
  ext g
  simp [ExtFin4]

private lemma sum_extFin4_split {S₁ S₂ : Finset (Fin 8)} (hdisj : Disjoint S₁ S₂)
    (f₀ : Fin 8 → Fin 4) (F : (Fin 8 → Fin 4) → ℤ) :
    (∑ g ∈ ExtFin4 f₀ (S₁ ∪ S₂), F g) =
      ∑ g₁ ∈ ExtFin4 f₀ S₁, ∑ g₂ ∈ ExtFin4 g₁ S₂, F g₂ := by
  let proj : (Fin 8 → Fin 4) → (Fin 8 → Fin 4) := fun g i => if i ∈ S₁ then g i else f₀ i
  have hmaps : Set.MapsTo proj ↑(ExtFin4 f₀ (S₁ ∪ S₂)) ↑(ExtFin4 f₀ S₁) := by
    intro g hg
    simp only [Finset.mem_coe, ExtFin4, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    intro i hi
    simp [proj, hi]
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun g₁ hg₁ => ?_
  have hg₁' : ∀ i, i ∉ S₁ → g₁ i = f₀ i := (Finset.mem_filter.mp hg₁).2
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext g
  simp only [Finset.mem_filter, ExtFin4, Finset.mem_univ, true_and, Finset.mem_union, not_or]
  constructor
  · rintro ⟨hg_out, hproj⟩ i hi2
    by_cases hi1 : i ∈ S₁
    · have := congrFun hproj i
      simpa [proj, hi1] using this
    · rw [hg_out i ⟨hi1, hi2⟩, hg₁' i hi1]
  · intro hg2
    refine ⟨fun i ⟨hi1, hi2⟩ => (hg2 i hi2).trans (hg₁' i hi1), ?_⟩
    funext i
    dsimp [proj]
    split_ifs with hi1
    · exact hg2 i (Finset.disjoint_left.mp hdisj hi1)
    · exact (hg₁' i hi1).symm

private lemma sum_extFin4_singleton (f₀ : Fin 8 → Fin 4) (i : Fin 8) (F : (Fin 8 → Fin 4) → ℤ) :
    (∑ g ∈ ExtFin4 f₀ {i}, F g) = ∑ c : Fin 4, F (updateFin8 f₀ i c) := by
  refine (Finset.sum_bij (fun g _ => g i) ?_ ?_ ?_ ?_)
  · intro _ _; exact Finset.mem_univ _
  · intro g₁ hg₁ g₂ hg₂ hgi
    funext j
    by_cases hj : j = i
    · subst hj; exact hgi
    · exact ((Finset.mem_filter.mp hg₁).2 j (by simp [hj])).trans
        ((Finset.mem_filter.mp hg₂).2 j (by simp [hj])).symm
  · intro c _
    refine ⟨updateFin8 f₀ i c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj => ?_⟩, ?_⟩
    · simp only [Finset.mem_singleton] at hj; simp [updateFin8, hj]
    · simp [updateFin8]
  · intro g hg
    congr 1
    ext j
    by_cases hj : j = i
    · subst hj; simp [updateFin8]
    · simp [updateFin8, hj, (Finset.mem_filter.mp hg).2 j (by simp [hj])]

private lemma sum_fin4_split (F : Fin 4 → ℤ) :
    (∑ c : Fin 4, F c) = F 0 + F 1 + F 2 + F 3 := by
  rw [Fin.sum_univ_four]

private lemma foldBlock_eq_sum :
    ∀ (b : List (Fin 8)), b ≠ [] → b.Nodup →
      ∀ (s : Nat) (f₀ : Fin 8 → Fin 4) (cont : (Fin 8 → Fin 4) → ℤ),
        foldBlock cont s f₀ b =
          ∑ g ∈ ExtFin4 f₀ b.toFinset,
            if ((s : K) + ∑ i ∈ b.toFinset, valOf4 (g i) = 0 ∧ (0 ∈ b.toFinset → g 0 = 0))
            then cont g else 0 := by
  intro b
  induction b with
  | nil => intro hne; exact absurd rfl hne
  | cons i rest ih =>
    intro _ hnd s f₀ cont
    obtain ⟨hi_nmem, hnd_rest⟩ := List.nodup_cons.mp hnd
    rcases rest with _ | ⟨j, rest'⟩
    · have hsing : ([i] : List (Fin 8)).toFinset = {i} := by simp
      simp only [hsing, Finset.sum_singleton]
      rw [sum_extFin4_singleton]
      dsimp only [foldBlock]
      have hsr : ((s % 5 == 0) = true) ↔ (s : K) = 0 := by
        simp only [beq_iff_eq, ZMod.natCast_eq_zero_iff]
        exact ⟨fun h => Nat.dvd_of_mod_eq_zero h, fun h => Nat.mod_eq_zero_of_dvd h⟩
      by_cases h0 : (s : K) = 0
      · have hsr' : (s % 5 == 0) = true := hsr.mpr h0
        rw [if_pos hsr']
        symm
        refine Finset.sum_eq_zero fun c _ => ?_
        rw [if_neg]
        rintro ⟨hc, _⟩
        rw [updateFin8, if_pos rfl, h0, zero_add] at hc
        exact valOf4_ne_zero c hc
      · have hsr' : (s % 5 == 0) ≠ true := fun h => h0 (hsr.mp h)
        rw [if_neg hsr']
        have hs_val : (s : K).val = s % 5 := ZMod.val_natCast 5 s
        by_cases hi0 : i = 0
        · subst hi0
          simp only [beq_self_eq_true, ↓reduceIte, Finset.mem_singleton, true_implies]
          have hr4 : ((s % 5 == 4) = true) ↔ (s : K) + valOf4 0 = 0 := by
            rw [← hs_val]
            generalize (s : K) = x
            fin_cases x <;> decide
          by_cases h4 : (s : K) + valOf4 0 = 0
          · rw [if_pos (hr4.mpr h4)]
            rw [Finset.sum_eq_single (0 : Fin 4)]
            · simp [updateFin8, h4]
            · intro c _ hc0
              rw [if_neg]
              rintro ⟨_, hzero⟩
              exact hc0 (by simpa [updateFin8] using hzero)
            · intro hmem; exact absurd (Finset.mem_univ 0) hmem
          · rw [if_neg (fun h => h4 (hr4.mp h))]
            symm
            refine Finset.sum_eq_zero fun c _ => ?_
            rw [if_neg]
            rintro ⟨hsum, hzero⟩
            have hc0 : c = 0 := by simpa [updateFin8] using hzero
            subst hc0
            simp only [updateFin8, ↓reduceIte] at hsum
            exact h4 hsum
        · have hi0_b : (i == 0) ≠ true := by simp [hi0]
          rw [if_neg hi0_b]
          have hmem0 : ¬ (0 ∈ ({i} : Finset (Fin 8))) := by simp [Ne.symm hi0]
          let c₀ := to4N (5 - s % 5)
          have hc₀_eq : valOf4 c₀ = -(s : K) := by
            dsimp [c₀]; rw [← hs_val]; exact valOf4_to4N h0
          rw [Finset.sum_eq_single c₀]
          · simp only [c₀, updateFin8, ↓reduceIte, hc₀_eq, add_neg_cancel, hmem0, false_implies,
              and_self, ↓reduceIte]
          · intro c _ hne
            rw [if_neg]
            rintro ⟨hc, _⟩
            simp only [updateFin8, ↓reduceIte] at hc
            have hc' : c = to4N (5 - (s : K).val) := (unique_fin4_neg (s : K) h0 c).mp hc
            rw [hs_val] at hc'
            exact hne hc'
          · intro hmem; exact absurd (Finset.mem_univ c₀) hmem
    · set tail := j :: rest'
      have htail_ne : tail ≠ [] := by simp [tail]
      have hdisj : Disjoint ({i} : Finset (Fin 8)) tail.toFinset := by
        rw [Finset.disjoint_singleton_left, List.mem_toFinset]
        exact hi_nmem
      have hto : (i :: tail).toFinset = {i} ∪ tail.toFinset := by
        ext x; simp [List.mem_toFinset]
      rw [hto, sum_extFin4_split hdisj, sum_extFin4_singleton]
      have hbranch : ∀ c : Fin 4, (i = 0 → c = 0) →
          foldBlock cont (s + (c.val + 1)) (updateFin8 f₀ i c) tail =
            ∑ g ∈ ExtFin4 (updateFin8 f₀ i c) tail.toFinset,
              if ((s : K) + ∑ x ∈ ({i} ∪ tail.toFinset), valOf4 (g x) = 0 ∧
                (0 ∈ ({i} ∪ tail.toFinset) → g 0 = 0))
              then cont g else 0 := by
        intro c hi_cond
        rw [ih htail_ne hnd_rest (s + (c.val + 1)) (updateFin8 f₀ i c) cont]
        refine Finset.sum_congr rfl fun g hg => ?_
        have hgi : g i = c := by
          have := (Finset.mem_filter.mp hg).2 i (by simp [List.mem_toFinset, hi_nmem])
          simpa [updateFin8] using this
        have hsum_eq : (((s + (c.val + 1) : ℕ) : K) + ∑ x ∈ tail.toFinset, valOf4 (g x)) =
            (s : K) + ∑ x ∈ ({i} ∪ tail.toFinset), valOf4 (g x) := by
          rw [Finset.sum_union hdisj, Finset.sum_singleton, hgi, valOf4_eq_cast]
          push_cast; ring
        have h0_iff : (0 ∈ tail.toFinset → g 0 = 0) ↔
            (0 ∈ ({i} ∪ tail.toFinset) → g 0 = 0) := by
          constructor
          · intro h0 hx
            rcases Finset.mem_union.mp hx with hx1 | hx2
            · have h0i : 0 = i := Finset.mem_singleton.mp hx1
              subst h0i
              rw [hgi, hi_cond rfl]
            · exact h0 hx2
          · intro h0 hx
            exact h0 (Finset.mem_union_right _ hx)
        simp only [hsum_eq, h0_iff]
      by_cases hi0 : i = 0
      · subst hi0
        dsimp only [foldBlock, tail]
        simp only [beq_self_eq_true, ↓reduceIte]
        have hb0 : foldBlock cont (s + 1) (updateFin8 f₀ 0 0) tail = _ :=
          hbranch 0 (fun _ => rfl)
        rw [hb0]
        symm
        refine Finset.sum_eq_single (0 : Fin 4) ?_ ?_
        · intro c _ hc0
          refine Finset.sum_eq_zero fun g hg => ?_
          have hgi : g 0 = c := by
            have := (Finset.mem_filter.mp hg).2 0 (by simpa [tail, List.mem_toFinset] using hi_nmem)
            simpa [updateFin8] using this
          rw [if_neg]
          rintro ⟨_, hzero⟩
          have hg0 := hzero (Finset.mem_union_left _ (Finset.mem_singleton_self 0))
          exact hc0 (hgi.symm.trans hg0)
        · intro hmem; exact absurd (Finset.mem_univ 0) hmem
      · dsimp only [foldBlock, tail]
        have hi0_b : (i == 0) ≠ true := by simp [hi0]
        rw [if_neg hi0_b]
        rw [sum_fin4_split]
        have hb0 : foldBlock cont (s + 1) (updateFin8 f₀ i 0) tail = _ :=
          hbranch 0 (fun h => absurd h hi0)
        have hb1 : foldBlock cont (s + 2) (updateFin8 f₀ i 1) tail = _ :=
          hbranch 1 (fun h => absurd h hi0)
        have hb2 : foldBlock cont (s + 3) (updateFin8 f₀ i 2) tail = _ :=
          hbranch 2 (fun h => absurd h hi0)
        have hb3 : foldBlock cont (s + 4) (updateFin8 f₀ i 3) tail = _ :=
          hbranch 3 (fun h => absurd h hi0)
        rw [hb0, hb1, hb2, hb3]

private lemma blockSumAux_eq_sum :
    ∀ (bl : List (List (Fin 8))), (∀ b ∈ bl, b ≠ []) → bl.flatten.Nodup →
      ∀ f₀ : Fin 8 → Fin 4,
        blockSumAux f₀ bl =
          ∑ g ∈ ExtFin4 f₀ bl.flatten.toFinset,
            if ((∀ b ∈ bl, ∑ i ∈ b.toFinset, valOf4 (g i) = 0) ∧
                (0 ∈ bl.flatten.toFinset → g 0 = 0))
            then evalFin4 g else 0 := by
  intro bl
  induction bl with
  | nil =>
    intro _ _ f₀
    have hflat : (([] : List (List (Fin 8))).flatten.toFinset) = ∅ := by simp
    rw [hflat]
    simp only [blockSumAux, ExtFin4, Finset.notMem_empty, not_false_eq_true, forall_true_left]
    have hsing : (Finset.univ : Finset (Fin 8 → Fin 4)).filter (fun g => ∀ i, g i = f₀ i) = {f₀} := by
      ext g; simp [funext_iff]
    rw [hsing, Finset.sum_singleton]
    simp
  | cons b bl' ih =>
    intro hne hnd f₀
    have hnd_app : (b ++ bl'.flatten).Nodup := by simpa [List.flatten] using hnd
    have hnd_b : b.Nodup := hnd_app.of_append_left
    have hnd_bl' : bl'.flatten.Nodup := hnd_app.of_append_right
    have hdisj_list : List.Disjoint b bl'.flatten := List.disjoint_of_nodup_append hnd_app
    have hdisj : Disjoint b.toFinset bl'.flatten.toFinset := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact hdisj_list (List.mem_toFinset.mp hx1) (List.mem_toFinset.mp hx2)
    have hflat : (b :: bl').flatten.toFinset = b.toFinset ∪ bl'.flatten.toFinset := by
      ext x; simp [List.flatten, List.mem_toFinset]
    rw [hflat, sum_extFin4_split hdisj]
    dsimp only [blockSumAux]
    rw [foldBlock_eq_sum b (hne b (by simp)) hnd_b 0 f₀ (fun f' => blockSumAux f' bl')]
    refine Finset.sum_congr rfl fun g₁ hg₁ => ?_
    rw [ih (fun c hc => hne c (List.mem_cons_of_mem b hc)) hnd_bl' g₁]
    by_cases hcond1 : (∑ i ∈ b.toFinset, valOf4 (g₁ i) = 0 ∧ (0 ∈ b.toFinset → g₁ 0 = 0))
    · have hcond1' : ((0 : ℕ) : K) + ∑ i ∈ b.toFinset, valOf4 (g₁ i) = 0 ∧
          (0 ∈ b.toFinset → g₁ 0 = 0) := by simpa using hcond1
      rw [if_pos hcond1']
      refine Finset.sum_congr rfl fun g₂ hg₂ => ?_
      have hag : ∀ i ∈ b.toFinset, g₂ i = g₁ i := fun i hi =>
        (Finset.mem_filter.mp hg₂).2 i (Finset.disjoint_left.mp hdisj hi)
      have hb_eq : ∑ i ∈ b.toFinset, valOf4 (g₂ i) = ∑ i ∈ b.toFinset, valOf4 (g₁ i) :=
        Finset.sum_congr rfl fun i hi => by rw [hag i hi]
      have hiff : ((∀ c ∈ b :: bl', ∑ i ∈ c.toFinset, valOf4 (g₂ i) = 0) ∧
            (0 ∈ b.toFinset ∪ bl'.flatten.toFinset → g₂ 0 = 0)) ↔
          ((∀ c ∈ bl', ∑ i ∈ c.toFinset, valOf4 (g₂ i) = 0) ∧
            (0 ∈ bl'.flatten.toFinset → g₂ 0 = 0)) := by
        constructor
        · rintro ⟨hc, h0⟩
          exact ⟨fun c hc' => hc c (List.mem_cons_of_mem b hc'),
            fun hx => h0 (Finset.mem_union_right _ hx)⟩
        · rintro ⟨hc, h0⟩
          refine ⟨fun c hc' => ?_, fun hx => ?_⟩
          · rcases List.mem_cons.mp hc' with rfl | hc''
            · rw [hb_eq]; exact hcond1.1
            · exact hc c hc''
          · rcases Finset.mem_union.mp hx with hx1 | hx2
            · rw [hag 0 hx1]; exact hcond1.2 hx1
            · exact h0 hx2
      simp only [hiff]
    · have hcond1' : ¬ (((0 : ℕ) : K) + ∑ i ∈ b.toFinset, valOf4 (g₁ i) = 0 ∧
          (0 ∈ b.toFinset → g₁ 0 = 0)) := by simpa using hcond1
      rw [if_neg hcond1']
      symm
      refine Finset.sum_eq_zero fun g₂ hg₂ => ?_
      rw [if_neg]
      have hag : ∀ i ∈ b.toFinset, g₂ i = g₁ i := fun i hi =>
        (Finset.mem_filter.mp hg₂).2 i (Finset.disjoint_left.mp hdisj hi)
      have hb_eq : ∑ i ∈ b.toFinset, valOf4 (g₂ i) = ∑ i ∈ b.toFinset, valOf4 (g₁ i) :=
        Finset.sum_congr rfl fun i hi => by rw [hag i hi]
      rintro ⟨hc, h0⟩
      apply hcond1
      refine ⟨?_, fun hx => ?_⟩
      · rw [← hb_eq]; exact hc b (by simp)
      · rw [← hag 0 hx]; exact h0 (Finset.mem_union_left _ hx)

def validBlockList (bl : List (List (Fin 8))) : Bool :=
  bl.all (fun b => 2 ≤ b.length) && bl.flatten.Nodup &&
  (List.finRange 8).all (fun i => bl.flatten.contains i)

lemma partRepLists_valid : partRepLists.all validBlockList = true := by
  decide

private lemma sum_flatten_eq_zero :
    ∀ (L : List (List (Fin 8))) (h : Fin 8 → K),
      L.flatten.Nodup → (∀ b ∈ L, ∑ i ∈ b.toFinset, h i = 0) →
      ∑ i ∈ L.flatten.toFinset, h i = 0 := by
  intro L h
  induction L with
  | nil => intro _ _; simp
  | cons b L' ih =>
    intro hnd hzero
    have hnd_app : (b ++ L'.flatten).Nodup := by simpa [List.flatten] using hnd
    have hdisj : Disjoint b.toFinset L'.flatten.toFinset := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact List.disjoint_of_nodup_append hnd_app (List.mem_toFinset.mp hx1) (List.mem_toFinset.mp hx2)
    have hflat : (b :: L').flatten.toFinset = b.toFinset ∪ L'.flatten.toFinset := by
      ext x; simp [List.flatten, List.mem_toFinset]
    rw [hflat, Finset.sum_union hdisj, hzero b (by simp), zero_add]
    exact ih hnd_app.of_append_right fun c hc => hzero c (List.mem_cons_of_mem b hc)

lemma sum_nz0_eq_four_mul_blockSum {bl : List (List (Fin 8))} (hbl : bl ∈ partRepLists) :
    (∑ a : Fin 8 → K, if NZ0 a then y a * PartInd (blocksToFinset bl) a else (0 : ℤ)) =
      4 * blockSum bl := by
  have hval := List.all_eq_true.mp partRepLists_valid bl hbl
  dsimp [validBlockList] at hval
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hval
  obtain ⟨⟨hlen2, hnd⟩, hcov⟩ := hval
  have hne : ∀ b ∈ bl, b ≠ [] := by
    intro b hb
    have h2 : 2 ≤ b.length := by simpa using List.all_eq_true.mp hlen2 b hb
    exact List.ne_nil_of_length_pos (by omega)
  have huniv : bl.flatten.toFinset = Finset.univ := by
    ext i
    simp only [List.mem_toFinset, Finset.mem_univ, iff_true]
    have hc := List.all_eq_true.mp hcov i (List.mem_finRange i)
    rwa [List.contains_eq_mem, decide_eq_true_eq] at hc
  have hbs : blockSum bl =
      ∑ g : Fin 8 → Fin 4,
        if ((∀ b ∈ bl, ∑ i ∈ b.toFinset, valOf4 (g i) = 0) ∧ g 0 = 0)
        then evalFin4 g else 0 := by
    dsimp [blockSum]
    rw [blockSumAux_eq_sum bl hne hnd (fun _ => 0)]
    rw [huniv, extFin4_univ]
    refine Finset.sum_congr rfl fun g _ => ?_
    simp only [Finset.mem_univ, true_implies]
  have h4 : 4 * blockSum bl =
      ∑ p ∈ (Finset.univ : Finset (Fin 4 × (Fin 8 → Fin 4))).filter (fun p => p.2 0 = 0),
        if (∀ b ∈ bl, ∑ i ∈ b.toFinset, valOf4 (p.2 i) = 0) then evalFin4 p.2 else 0 := by
    rw [hbs, Finset.sum_filter, Fintype.sum_prod_type]
    have hsum4 : ∀ T : (Fin 8 → Fin 4) → ℤ,
        (4 : ℤ) * (∑ g : Fin 8 → Fin 4, T g) = ∑ _ : Fin 4, ∑ g : Fin 8 → Fin 4, T g := by
      intro T
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_cast
    rw [hsum4]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun g _ => ?_
    by_cases hg0 : g 0 = 0
    · simp [hg0]
    · simp [hg0]
  rw [h4]
  let G0 := (Finset.univ : Finset (Fin 4 × (Fin 8 → Fin 4))).filter (fun p => p.2 0 = 0)
  let F_K := (Finset.univ : Finset (Fin 8 → K)).filter (fun a => ∀ i, a i ≠ 0)
  have hsum_K : (∑ a : Fin 8 → K, if NZ0 a then y a * PartInd (blocksToFinset bl) a else (0 : ℤ)) =
      ∑ a ∈ F_K, if (∑ i : Fin 8, a i) = 0 then y a * PartInd (blocksToFinset bl) a else (0 : ℤ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs <;> simp_all [NZ0]
  rw [hsum_K]
  have valOf4_inj : ∀ {c₁ c₂ : Fin 4}, valOf4 c₁ = valOf4 c₂ → c₁ = c₂ := by
    intro c₁ c₂ h
    have := congrArg to4 h
    simpa [to4_valOf4] using this
  let mapK : Fin 4 × (Fin 8 → Fin 4) → (Fin 8 → K) := fun p i => valOf4 p.1 * valOf4 (p.2 i)
  refine (Finset.sum_bij (fun p _ => mapK p) ?_ ?_ ?_ ?_).symm
  · intro p _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i =>
      mul_ne_zero (valOf4_ne_zero p.1) (valOf4_ne_zero (p.2 i))⟩
  · intro p1 hp1 p2 hp2 hmap
    have hp1_0 : p1.2 0 = 0 := (Finset.mem_filter.mp hp1).2
    have hp2_0 : p2.2 0 = 0 := (Finset.mem_filter.mp hp2).2
    have h0 : mapK p1 0 = mapK p2 0 := congrFun hmap 0
    dsimp [mapK] at h0
    rw [hp1_0, hp2_0] at h0
    have hv0 : valOf4 (0 : Fin 4) = 1 := rfl
    rw [hv0, mul_one, mul_one] at h0
    have hv_eq : p1.1 = p2.1 := valOf4_inj h0
    have hg_eq : p1.2 = p2.2 := by
      funext i
      have hi := congrFun hmap i
      dsimp [mapK] at hi
      rw [hv_eq] at hi
      exact valOf4_inj (mul_left_cancel₀ (valOf4_ne_zero p2.1) hi)
    exact Prod.ext hv_eq hg_eq
  · intro a ha
    have ha_nz : ∀ i, a i ≠ 0 := (Finset.mem_filter.mp ha).2
    let v := to4 (a 0)
    let g : Fin 8 → Fin 4 := fun i => to4 ((a 0)⁻¹ * a i)
    refine ⟨(v, g), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · dsimp [g]; rw [inv_mul_cancel₀ (ha_nz 0)]; rfl
    · funext i
      dsimp [mapK, v, g]
      rw [valOf4_to4 (ha_nz 0), valOf4_to4 (mul_ne_zero (inv_ne_zero (ha_nz 0)) (ha_nz i))]
      rw [← mul_assoc, mul_inv_cancel₀ (ha_nz 0), one_mul]
  · intro p hp
    have hp0 : p.2 0 = 0 := (Finset.mem_filter.mp hp).2
    have hg0_val : valOf4 (p.2 0) = 1 := by rw [hp0]; rfl
    have hy_eq : y (mapK p) = evalFin4 p.2 := by
      have hsc := y_scale (valOf4_ne_zero p.1) (a := fun i => valOf4 (p.2 i))
        (valOf4_ne_zero (p.2 0))
      have hm : (fun i => valOf4 p.1 * valOf4 (p.2 i)) = mapK p := rfl
      rw [hm] at hsc
      rw [hsc]
      dsimp [y, evalFin4]
      simp only [hg0_val, inv_one, one_mul, to4_valOf4]
    by_cases hall : ∀ b ∈ bl, ∑ i ∈ b.toFinset, valOf4 (p.2 i) = 0
    · have hsum_g : (∑ i : Fin 8, valOf4 (p.2 i)) = 0 := by
        rw [← huniv]
        exact sum_flatten_eq_zero bl (fun i => valOf4 (p.2 i)) hnd hall
      have hsum_m : (∑ i : Fin 8, mapK p i) = 0 := by
        change (∑ i : Fin 8, valOf4 p.1 * valOf4 (p.2 i)) = 0
        rw [← Finset.mul_sum, hsum_g, mul_zero]
      have hpart : PartInd (blocksToFinset bl) (mapK p) = 1 := by
        dsimp [PartInd]
        rw [if_pos]
        intro B hB
        obtain ⟨b, hb_mem, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hB)
        change (∑ i ∈ b.toFinset, valOf4 p.1 * valOf4 (p.2 i)) = 0
        rw [← Finset.mul_sum, hall b hb_mem, mul_zero]
      rw [if_pos hall, if_pos hsum_m, hpart, mul_one, hy_eq]
    · rw [if_neg hall]
      by_cases hsum_m : (∑ i : Fin 8, mapK p i) = 0
      · rw [if_pos hsum_m]
        have hpart0 : PartInd (blocksToFinset bl) (mapK p) = 0 := by
          dsimp [PartInd]
          rw [if_neg]
          intro hB_all
          apply hall
          intro b hb_mem
          have hB := hB_all (blockToFinset b)
            (List.mem_toFinset.mpr (List.mem_map.mpr ⟨b, hb_mem, rfl⟩))
          change (∑ i ∈ b.toFinset, valOf4 p.1 * valOf4 (p.2 i)) = 0 at hB
          rw [← Finset.mul_sum] at hB
          exact (mul_eq_zero.mp hB).resolve_left (valOf4_ne_zero p.1)
        rw [hpart0, mul_zero]
      · rw [if_neg hsum_m]

end Conjectures.FiveFlow.EightCycleFarkasCertificateAux
