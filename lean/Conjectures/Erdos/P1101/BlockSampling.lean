import Mathlib

open scoped Classical BigOperators

namespace Conjectures.Erdos.P1101
noncomputable section

structure BlockSchedule where
  J : ℕ
  D : ℕ
  H : ℕ
  M : ℕ
  m : ℕ
  K : ℕ
  hK : 1 ≤ K
  hD : 4 ≤ D
  hH : 16 * (J + 2) ≤ H
  hM : 1000 * K * H * D ^ J ≤ M
  hm : 2 * M ≤ m

namespace BlockSchedule

variable (B : BlockSchedule) {i j d : ℕ}

def c (j : ℕ) := B.D ^ (B.J - j) * (B.m / B.M)

def l_pos (j : ℕ) := ∑ i ∈ Finset.range j, B.c i

def s_total := B.l_pos (B.J + 1)

def top (j : ℕ) := B.l_pos j + 2 * B.H * B.c j

abbrev Noise := ∀ j : Fin (B.J + 1), Fin (B.H * B.c j.val + 1)

def noiseAt (h : B.Noise) (j : ℕ) :=
  if hj : j ≤ B.J then (h ⟨j, Nat.lt_succ_of_le hj⟩).val else 0

def endPt (h : B.Noise) (j d : ℕ) := B.l_pos j + B.H * B.c j + B.noiseAt h j - d

theorem noiseAt_le (h : B.Noise) (j : ℕ) : B.noiseAt h j ≤ B.H * B.c j := by
  unfold noiseAt
  split
  · exact Nat.le_of_lt_succ (h _).isLt
  · exact Nat.zero_le _

theorem noiseAt_fin (h : B.Noise) (j : Fin (B.J + 1)) : B.noiseAt h j.val = (h j).val := by
  simp [noiseAt, Nat.le_of_lt_succ j.isLt]

theorem H_pos : 0 < B.H := by have := B.hH; omega

theorem M_pos : 0 < B.M := by
  have := B.hK
  have := B.H_pos
  have := B.hD
  exact lt_of_lt_of_le (by positivity) B.hM

theorem c_pos (j : ℕ) : 0 < B.c j := by
  have hd := B.hD
  have hq : 2 ≤ B.m / B.M := (Nat.le_div_iff_mul_le B.M_pos).2 B.hm
  unfold c
  positivity

theorem c_last : B.c B.J = B.m / B.M := by simp [c]

theorem c_last_lower : B.m / (2 * B.M) ≤ B.c B.J := by
  rw [B.c_last, Nat.le_div_iff_mul_le B.M_pos]
  exact le_trans (Nat.mul_le_mul_left _ (by omega : B.M ≤ 2 * B.M)) (Nat.div_mul_le_self _ _)

theorem c_last_mul : B.m ≤ 2 * B.M * B.c B.J := by
  have hmod := Nat.mod_lt B.m B.M_pos
  have hsum := Nat.mod_add_div B.m B.M
  have hm := B.hm
  rw [B.c_last, mul_assoc]
  omega

theorem c_step (hj : j < B.J) : B.c j = B.D * B.c (j + 1) := by
  unfold c
  rw [show B.J - j = B.J - (j + 1) + 1 by omega, pow_succ', mul_assoc]

theorem four_c_next (hj : j < B.J) : 4 * B.c (j + 1) ≤ B.c j := by
  rw [B.c_step hj]
  exact Nat.mul_le_mul_right _ B.hD

theorem l_zero : B.l_pos 0 = 0 := by simp [l_pos]

theorem l_succ (j : ℕ) : B.l_pos (j + 1) = B.l_pos j + B.c j := by
  exact Finset.sum_range_succ _ _

theorem l_mono : Monotone B.l_pos := by
  apply monotone_nat_of_le_succ
  intro j
  rw [B.l_succ]
  omega

theorem l_le_s (hj : j ≤ B.J + 1) : B.l_pos j ≤ B.s_total := B.l_mono hj

theorem tail_le (hj : j ≤ B.J) : B.s_total - B.l_pos j ≤ 2 * B.c j := by
  induction hj using Nat.decreasingInduction with
  | self => unfold s_total; rw [B.l_succ]; omega
  | of_succ j hj ih =>
    rw [B.l_succ] at ih
    have := B.four_c_next hj
    omega

theorem s_le_two_c : B.s_total ≤ 2 * B.c 0 := by
  simpa [B.l_zero] using B.tail_le (Nat.zero_le B.J)

theorem Hc_room (j : ℕ) : 16 * B.c j + 16 * (B.J + 1) ≤ B.H * B.c j := by
  have hb := Nat.mul_le_mul_right (B.c j) B.hH
  have ha := Nat.mul_le_mul_left (B.J + 1) (B.c_pos j)
  nlinarith

theorem half_room (hj : j ≤ B.J) :
    2 * (B.s_total - B.l_pos j) ≤ B.H * B.c j - (B.J + 1) := by
  have := B.tail_le hj
  have := B.Hc_room j
  omega

theorem next_room (hj : j < B.J) :
    B.c j + 2 * B.H * B.c (j + 1) + (B.J + 1) ≤ B.H * B.c j := by
  have hb := Nat.mul_le_mul_left B.H (B.four_c_next hj)
  have ha := B.Hc_room j
  nlinarith

theorem top_next (hj : j < B.J) :
    B.top (j + 1) ≤ B.l_pos j + B.H * B.c j - (B.J + 1) := by
  unfold top
  rw [B.l_succ]
  have := B.next_room hj
  omega

theorem top_anti (hij : i ≤ j) (hj : j ≤ B.J) : B.top j ≤ B.top i := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih =>
    apply le_trans _ (ih (by omega))
    have := B.top_next hj
    unfold top at *
    rw [mul_assoc]
    nlinarith [Nat.sub_le (B.l_pos j + B.H * B.c j) (B.J + 1)]

theorem top_zero : B.top 0 = 2 * B.H * B.c 0 := by simp [top, B.l_zero]

theorem initial_bound : 2 * B.H * B.c 0 ≤ B.m / (500 * B.K) := by
  have hk := B.hK
  rw [Nat.le_div_iff_mul_le (by omega : 0 < 500 * B.K)]
  calc
    _ = (B.m / B.M) * (1000 * B.K * B.H * B.D ^ B.J) := by unfold c; rw [Nat.sub_zero]; ring
    _ ≤ (B.m / B.M) * B.M := Nat.mul_le_mul_left _ B.hM
    _ ≤ B.m := Nat.div_mul_le_self _ _

theorem top_zero_le : B.top 0 ≤ B.m := by
  rw [B.top_zero]
  exact B.initial_bound.trans (Nat.div_le_self _ _)

theorem top_zero_lt {size : ℕ} (hm : B.m < size) : B.top 0 < size := B.top_zero_le.trans_lt hm

theorem two_c_le_quarter : 2 * B.c 0 ≤ B.m / 4 := by
  have ha := B.Hc_room 0
  have hb := B.top_zero_le
  rw [B.top_zero, mul_assoc] at hb
  omega

theorem s_quarter : B.s_total ≤ B.m / 4 := B.s_le_two_c.trans B.two_c_le_quarter

theorem end_le_top (h : B.Noise) (j d : ℕ) : B.endPt h j d ≤ B.top j := by
  unfold endPt top
  rw [mul_assoc]
  have := B.noiseAt_le h j
  omega

theorem end_succ (h : B.Noise) (j d : ℕ) : B.endPt h j (d + 1) = B.endPt h j d - 1 := by
  unfold endPt
  omega

theorem end_room (h : B.Noise) (hj : j ≤ B.J) (hd : d ≤ B.J + 1) :
    B.l_pos j + 2 * (B.s_total - B.l_pos j) ≤ B.endPt h j d := by
  have := B.half_room hj
  have := B.Hc_room j
  unfold endPt
  omega

theorem s_le_end (h : B.Noise) (hj : j ≤ B.J) (hd : d ≤ B.J + 1) :
    B.s_total ≤ B.endPt h j d := by
  have := B.end_room h hj hd
  omega

theorem s_le_top (hj : j ≤ B.J) : B.s_total ≤ B.top j := by
  have := B.Hc_room j
  have := B.tail_le hj
  unfold top
  rw [mul_assoc]
  omega

theorem top_le_end (h : B.Noise) (hij : i < j) (hj : j ≤ B.J) (hd : d ≤ B.J + 1) :
    B.top j ≤ B.endPt h i d := by
  apply (B.top_anti hij hj).trans
  apply (B.top_next (hij.trans_le hj)).trans
  unfold endPt
  omega

theorem end_le (h : B.Noise) (hj : j ≤ B.J) (d : ℕ) : B.endPt h j d ≤ B.m :=
  (B.end_le_top h j d).trans ((B.top_anti (Nat.zero_le _) hj).trans B.top_zero_le)

end BlockSchedule

abbrev PoolOrder (U : Finset ℕ) := Fin U.card ≃ ↥U

variable {U : Finset ℕ}

def elem (π : PoolOrder U) (pos : Fin U.card) : ℕ := (π pos).val

def slicePos (size start stop : ℕ) : Finset (Fin size) :=
  Finset.univ.filter fun pos => start ≤ pos.val ∧ pos.val < stop

def sliceSet (π : PoolOrder U) (start stop : ℕ) := (slicePos U.card start stop).image (elem π)

namespace BlockSampling

variable {size start mid stop left right : ℕ}

theorem order_card (U : Finset ℕ) : Fintype.card (PoolOrder U) = U.card.factorial := by
  rw [Fintype.card_equiv U.equivFin.symm, Fintype.card_fin]

theorem elem_inj (π : PoolOrder U) : Function.Injective (elem π) :=
  Subtype.val_injective.comp π.injective

theorem elem_mem (π : PoolOrder U) (pos : Fin U.card) : elem π pos ∈ U := (π pos).property

theorem mem_pos {pos : Fin size} : pos ∈ slicePos size start stop ↔
    start ≤ pos.val ∧ pos.val < stop := by simp [slicePos]

theorem card_pos (hstop : stop ≤ size) : (slicePos size start stop).card = stop - start := by
  rw [← Nat.card_Ico]
  apply Finset.card_bij (fun pos _ => pos.val)
  · intro pos hpos
    exact Finset.mem_Ico.mpr (mem_pos.mp hpos)
  · exact fun _ _ _ _ heq => Fin.ext heq
  · intro val hval
    obtain ⟨hl, hr⟩ := Finset.mem_Ico.mp hval
    exact ⟨⟨val, hr.trans_le hstop⟩, mem_pos.mpr ⟨hl, hr⟩, rfl⟩

theorem mem_slice {π : PoolOrder U} {val : ℕ} : val ∈ sliceSet π start stop ↔
    ∃ pos, (start ≤ pos.val ∧ pos.val < stop) ∧ elem π pos = val := by
  simp only [sliceSet, Finset.mem_image, mem_pos]

theorem elem_slice (π : PoolOrder U) (pos : Fin U.card) : elem π pos ∈ sliceSet π start stop ↔
    start ≤ pos.val ∧ pos.val < stop := by
  rw [mem_slice]
  exact ⟨fun ⟨idx, hidx, heq⟩ => elem_inj π heq ▸ hidx, fun hp => ⟨pos, hp, rfl⟩⟩

theorem card_slice (π : PoolOrder U) (hstop : stop ≤ U.card) :
    (sliceSet π start stop).card = stop - start := by
  rw [sliceSet, Finset.card_image_of_injective _ (elem_inj π), card_pos hstop]

theorem slice_pool (π : PoolOrder U) (start stop : ℕ) : sliceSet π start stop ⊆ U := by
  intro val hv
  obtain ⟨pos, _, rfl⟩ := mem_slice.mp hv
  exact elem_mem π pos

theorem slice_full (π : PoolOrder U) : sliceSet π 0 U.card = U := by
  apply Finset.eq_of_subset_of_card_le (slice_pool π _ _)
  simp [card_slice π le_rfl]

theorem slice_subset (π : PoolOrder U) (hl : left ≤ start) (hr : stop ≤ right) :
    sliceSet π start stop ⊆ sliceSet π left right := by
  intro val hv
  obtain ⟨pos, ⟨ha, hb⟩, rfl⟩ := mem_slice.mp hv
  exact (elem_slice π pos).mpr ⟨hl.trans ha, hb.trans_le hr⟩

theorem slice_disjoint (π : PoolOrder U) (hgap : stop ≤ left) :
    Disjoint (sliceSet π start stop) (sliceSet π left right) := by
  rw [Finset.disjoint_left]
  intro val ha hb
  obtain ⟨pos, hp, rfl⟩ := mem_slice.mp ha
  rw [elem_slice] at hb
  omega

theorem slice_union (π : PoolOrder U) (hl : start ≤ mid) (hr : mid ≤ stop) :
    sliceSet π start mid ∪ sliceSet π mid stop = sliceSet π start stop := by
  apply Finset.Subset.antisymm (Finset.union_subset (slice_subset π le_rfl hr) (slice_subset π hl le_rfl))
  intro val hv
  obtain ⟨pos, hp, rfl⟩ := mem_slice.mp hv
  rw [Finset.mem_union, elem_slice, elem_slice]
  omega

theorem slice_suffix (π : PoolOrder U) (hmid : mid ≤ U.card) :
    sliceSet π mid U.card = U \ sliceSet π 0 mid := by
  have hs := slice_union π (Nat.zero_le mid) hmid
  rw [slice_full] at hs
  have hd : Disjoint (sliceSet π 0 mid) (sliceSet π mid U.card) := slice_disjoint π le_rfl
  rw [Finset.disjoint_left] at hd
  ext val
  rw [Finset.mem_sdiff]
  constructor
  · exact fun hv => ⟨slice_pool π _ _ hv, fun hh => hd hh hv⟩
  · rintro ⟨hv, hn⟩
    rw [← hs, Finset.mem_union] at hv
    exact hv.resolve_left hn

end BlockSampling

namespace BlockSchedule
open BlockSampling

variable (B : BlockSchedule) (π : PoolOrder U) {i j d : ℕ}

def N_set (j : ℕ) := sliceSet π 0 (B.l_pos j)

def C_set (j : ℕ) := sliceSet π (B.l_pos j) (B.l_pos (j + 1))

def S_set (j : ℕ) := sliceSet π (B.l_pos j) B.s_total

def A_set (h : B.Noise) (j d : ℕ) := sliceSet π (B.l_pos j) (B.endPt h j d)

def blockPos (size j : ℕ) := slicePos size (B.l_pos j) (B.l_pos (j + 1))

theorem s_le_m : B.s_total ≤ B.m := B.s_quarter.trans (Nat.div_le_self _ _)

theorem blockPos_card {size : ℕ} (hu : B.m ≤ size) (hj : j ≤ B.J) :
    (B.blockPos size j).card = B.c j := by
  have hr := (B.l_le_s (Nat.succ_le_succ hj)).trans (B.s_le_m.trans hu)
  rw [blockPos, card_pos hr, B.l_succ, Nat.add_sub_cancel_left]

theorem blockPos_mem {size : ℕ} {pos : Fin size} : pos ∈ B.blockPos size j ↔
    B.l_pos j ≤ pos.val ∧ pos.val < B.l_pos (j + 1) := mem_pos

theorem blockPos_lt {size : ℕ} {pos : Fin size} (hj : j ≤ B.J) (hp : pos ∈ B.blockPos size j) :
    pos.val < B.s_total := (B.blockPos_mem.mp hp).2.trans_le (B.l_le_s (Nat.succ_le_succ hj))

theorem N_card (hu : B.m ≤ U.card) (hj : j ≤ B.J + 1) :
    (B.N_set π j).card = B.l_pos j := by
  rw [N_set, card_slice π ((B.l_le_s hj).trans (B.s_le_m.trans hu)), Nat.sub_zero]

theorem C_card (hu : B.m ≤ U.card) (hj : j ≤ B.J) : (B.C_set π j).card = B.c j := by
  rw [C_set, sliceSet, Finset.card_image_of_injective _ (elem_inj π)]
  exact B.blockPos_card hu hj

theorem S_card (hu : B.m ≤ U.card) (j : ℕ) : (B.S_set π j).card = B.s_total - B.l_pos j :=
  card_slice π (B.s_le_m.trans hu)

theorem A_card (h : B.Noise) (hu : B.m ≤ U.card) (hj : j ≤ B.J) (d : ℕ) :
    (B.A_set π h j d).card = B.H * B.c j + B.noiseAt h j - d := by
  rw [A_set, card_slice π ((B.end_le h hj d).trans hu)]
  unfold endPt
  omega

theorem S_half_A (h : B.Noise) (hu : B.m ≤ U.card) (hj : j ≤ B.J) (hd : d ≤ B.J + 1) :
    2 * (B.S_set π j).card ≤ (B.A_set π h j d).card := by
  rw [B.S_card π hu, B.A_card π h hu hj]
  have := B.half_room hj
  omega

theorem N_union_C (j : ℕ) : B.N_set π j ∪ B.C_set π j = B.N_set π (j + 1) :=
  slice_union π (Nat.zero_le _) (B.l_mono (Nat.le_succ j))

theorem N_union_S (hj : j ≤ B.J + 1) : B.N_set π j ∪ B.S_set π j = sliceSet π 0 B.s_total :=
  slice_union π (Nat.zero_le _) (B.l_le_s hj)

theorem C_union_S (hj : j ≤ B.J) : B.C_set π j ∪ B.S_set π (j + 1) = B.S_set π j :=
  slice_union π (B.l_mono (Nat.le_succ j)) (B.l_le_s (Nat.succ_le_succ hj))

theorem N_union_A (h : B.Noise) (hj : j ≤ B.J) (hd : d ≤ B.J + 1) :
    B.N_set π j ∪ B.A_set π h j d = sliceSet π 0 (B.endPt h j d) :=
  slice_union π (Nat.zero_le _) ((B.l_le_s (by omega)).trans (B.s_le_end h hj hd))

theorem N_disjoint_A (h : B.Noise) (j d : ℕ) : Disjoint (B.N_set π j) (B.A_set π h j d) :=
  slice_disjoint π le_rfl

theorem N_disjoint_S (j : ℕ) : Disjoint (B.N_set π j) (B.S_set π j) := slice_disjoint π le_rfl

theorem C_disjoint_S (j : ℕ) : Disjoint (B.C_set π j) (B.S_set π (j + 1)) := slice_disjoint π le_rfl

theorem C_sub_S (hj : j ≤ B.J) : B.C_set π j ⊆ B.S_set π j :=
  slice_subset π le_rfl (B.l_le_s (Nat.succ_le_succ hj))

theorem S_sub_A (h : B.Noise) (hij : i ≤ j) (hj : j ≤ B.J) (hd : d ≤ B.J + 1) :
    B.S_set π j ⊆ B.A_set π h i d :=
  slice_subset π (B.l_mono hij) (B.s_le_end h (hij.trans hj) hd)

theorem C_sub_A (h : B.Noise) (hij : i ≤ j) (hj : j ≤ B.J) (hd : d ≤ B.J + 1) :
    B.C_set π j ⊆ B.A_set π h i d := (B.C_sub_S π hj).trans (B.S_sub_A π h hij hj hd)

theorem A_sub_A (h : B.Noise) (hij : i < j) (hj : j ≤ B.J) (hd : d ≤ B.J + 1) :
    B.A_set π h j d ⊆ B.A_set π h i d :=
  slice_subset π (B.l_mono hij.le) ((B.end_le_top h j d).trans (B.top_le_end h hij hj hd))

end BlockSchedule

namespace BlockSampling

variable {α : Type*} {k r n : ℕ}

theorem count_containing [DecidableEq α] {A M : Finset α} (hM : M ⊆ A) (hk : M.card ≤ k) :
    ((A.powersetCard k).filter (fun S => M ⊆ S)).card = (A.card - M.card).choose (k - M.card) := by
  rw [← Finset.card_sdiff_of_subset hM, ← Finset.card_powersetCard]
  apply Finset.card_bij (fun S _ => S \ M)
  · intro S hS
    obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1
    have hm := (Finset.mem_filter.mp hS).2
    refine Finset.mem_powersetCard.mpr ⟨?_, by rw [Finset.card_sdiff_of_subset hm, hcard]⟩
    exact fun val hv => Finset.mem_sdiff.mpr
      ⟨hsub (Finset.mem_sdiff.mp hv).1, (Finset.mem_sdiff.mp hv).2⟩
  · intro S hS T hT heq
    have hs := (Finset.mem_filter.mp hS).2
    have ht := (Finset.mem_filter.mp hT).2
    exact (Finset.sdiff_union_of_subset hs).symm.trans
      ((congrArg (fun sel => sel ∪ M) heq).trans (Finset.sdiff_union_of_subset ht))
  · intro T hT
    obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hT
    have hd : Disjoint T M := Finset.disjoint_left.mpr fun _ hv => (Finset.mem_sdiff.mp (hsub hv)).2
    refine ⟨T ∪ M, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩,
      Finset.subset_union_right⟩, Finset.union_sdiff_cancel_right hd⟩
    · exact Finset.union_subset (fun _ hv => (Finset.mem_sdiff.mp (hsub hv)).1) hM
    · rw [Finset.card_union_of_disjoint hd, hcard, Nat.sub_add_cancel hk]

theorem count_containing_zero [DecidableEq α] {A M : Finset α} (hk : k < M.card) :
    ((A.powersetCard k).filter (fun S => M ⊆ S)).card = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_of_forall_notMem
  intro S hS
  obtain ⟨hs, hm⟩ := Finset.mem_filter.mp hS
  exact hk.not_ge ((Finset.card_le_card hm).trans_eq (Finset.mem_powersetCard.mp hs).2)

theorem choose_half (hk : 2 * k ≤ n) (hr : r ≤ k) :
    2 ^ r * (n - r).choose (k - r) ≤ n.choose k := by
  induction r generalizing k n with
  | zero => simp
  | succ r ih =>
    obtain _ | k := k
    · omega
    obtain _ | n := n
    · omega
    rw [Nat.succ_sub_succ_eq_sub, Nat.succ_sub_succ_eq_sub, pow_succ', mul_assoc]
    apply (Nat.mul_le_mul_left 2 (ih (by omega : 2 * k ≤ n) (by omega))).trans
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos k)
    rw [← Nat.add_one_mul_choose_eq]
    calc
      _ = 2 * (k + 1) * n.choose k := by rw [Nat.succ_eq_add_one]; ring
      _ ≤ _ := Nat.mul_le_mul_right _ hk

theorem containing_bound [DecidableEq α] (A M : Finset α) (hk : 2 * k ≤ A.card) :
    (((A.powersetCard k).filter (fun S => M ⊆ S)).card : ℝ) / (A.powersetCard k).card ≤
      ((2 : ℝ)⁻¹) ^ M.card := by
  have hpos : 0 < ((A.powersetCard k).card : ℝ) := by
    rw [Finset.card_powersetCard]
    exact_mod_cast Nat.choose_pos (by omega : k ≤ A.card)
  by_cases hM : M ⊆ A
  · by_cases hr : M.card ≤ k
    · rw [div_le_iff₀ hpos, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity),
        count_containing hM hr, Finset.card_powersetCard, mul_comm]
      exact_mod_cast choose_half hk hr
    · rw [count_containing_zero (lt_of_not_ge hr)]
      simp
  · have he : (A.powersetCard k).filter (fun S => M ⊆ S) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro S hS
      obtain ⟨hs, hm⟩ := Finset.mem_filter.mp hS
      exact hM (hm.trans (Finset.mem_powersetCard.mp hs).1)
    rw [he]
    simp

def prob [Fintype α] (event : α → Prop) : ℝ := 𝔼 sample, if event sample then (1 : ℝ) else 0

theorem prob_card [Fintype α] (event : α → Prop) [DecidablePred event] :
    prob event = ((Finset.univ.filter event).card : ℝ) / Fintype.card α := by
  have he : prob event = 𝔼 sample, if event sample then (1 : ℝ) else 0 := by
    apply Finset.expect_congr rfl
    intro sample _
    by_cases hs : event sample <;> simp [hs]
  rw [he, Fintype.expect_eq_sum_div_card, Finset.sum_boole]

theorem expect_event (pool : Finset α) (event : α → Prop) [DecidablePred event] :
    (𝔼 sample ∈ pool, if event sample then (1 : ℝ) else 0) =
      ((pool.filter event).card : ℝ) / pool.card := by
  rw [Finset.expect_eq_sum_div_card, Finset.sum_boole]

theorem uniform_expect [Fintype α] [Nonempty α] {β : Type*} [DecidableEq β]
    (sample : α → β) (target : Finset β) (hmem : ∀ pt, sample pt ∈ target)
    (hmove : ∀ X ∈ target, ∀ Y ∈ target, ∃ move : Equiv.Perm α,
      ∀ pt, sample pt = X → sample (move pt) = Y) (test : β → ℝ) :
    (𝔼 pt, test (sample pt)) = 𝔼 val ∈ target, test val := by
  let fiber := fun val => Finset.univ.filter fun pt => sample pt = val
  have hle : ∀ X ∈ target, ∀ Y ∈ target, (fiber X).card ≤ (fiber Y).card := by
    intro X hx Y hy
    obtain ⟨move, hm⟩ := hmove X hx Y hy
    apply Finset.card_le_card_of_injOn move _ move.injective.injOn
    intro pt hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm pt (Finset.mem_filter.mp hp).2⟩
  obtain ⟨base⟩ := ‹Nonempty α›
  let count := (fiber (sample base)).card
  have hcount : ∀ val ∈ target, (fiber val).card = count := fun val hv =>
    le_antisymm (hle val hv _ (hmem base)) (hle _ (hmem base) val hv)
  have hc : (count : ℝ) ≠ 0 := by
    have hp : 0 < count := Finset.card_pos.mpr
      ⟨base, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    positivity
  have hmap : ∀ pt ∈ (Finset.univ : Finset α), sample pt ∈ target := fun pt _ => hmem pt
  have hsize : Fintype.card α = count * target.card := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := sample) (t := target) hmap,
      Finset.sum_const_nat hcount, mul_comm]
  have hsum : (∑ pt, test (sample pt)) = count * ∑ val ∈ target, test val := by
    rw [← Finset.sum_fiberwise_of_maps_to hmap, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro val hv
    rw [← hcount val hv, ← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_congr rfl
    intro pt hp
    rw [(Finset.mem_filter.mp hp).2]
  rw [Fintype.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card, hsum, hsize,
    Nat.cast_mul, mul_div_mul_left _ _ hc]

variable {size start mid stop left right : ℕ}

def reorder (σ : Equiv.Perm (Fin U.card)) : Equiv.Perm (PoolOrder U) :=
  σ.symm.equivCongr (Equiv.refl ↥U)

theorem elem_reorder (σ : Equiv.Perm (Fin U.card)) (π : PoolOrder U) (pos : Fin U.card) :
    elem (reorder σ π) pos = elem π (σ pos) := rfl

def Supported (σ : Equiv.Perm (Fin size)) (start stop : ℕ) :=
  ∀ pos, pos ∉ slicePos size start stop → σ pos = pos

theorem Supported.maps {σ : Equiv.Perm (Fin size)} (hs : Supported σ start stop)
    {pos : Fin size} (hp : pos ∈ slicePos size start stop) : σ pos ∈ slicePos size start stop := by
  by_contra hnot
  exact hnot ((σ.injective (hs _ hnot)).symm ▸ hp)

theorem slice_congr {π π' : PoolOrder U}
    (he : ∀ pos : Fin U.card, start ≤ pos.val → pos.val < stop → elem π pos = elem π' pos) :
    sliceSet π start stop = sliceSet π' start stop := by
  apply Finset.image_congr
  intro pos hp
  exact he pos (mem_pos.mp hp).1 (mem_pos.mp hp).2

theorem Supported.before {σ : Equiv.Perm (Fin U.card)} (hs : Supported σ start stop)
    (π : PoolOrder U) (hr : right ≤ start) :
    sliceSet (reorder σ π) left right = sliceSet π left right := by
  apply slice_congr
  intro pos _ hp
  rw [elem_reorder, hs pos (by rw [mem_pos]; omega)]

theorem Supported.cover {σ : Equiv.Perm (Fin U.card)} (hs : Supported σ start stop)
    (π : PoolOrder U) (hl : left ≤ start) (hr : stop ≤ right) :
    sliceSet (reorder σ π) left right = sliceSet π left right := by
  apply Finset.eq_of_subset_of_card_le
  · intro val hv
    obtain ⟨pos, hp, rfl⟩ := mem_slice.mp hv
    rw [elem_reorder, elem_slice]
    by_cases hin : pos ∈ slicePos U.card start stop
    · have := mem_pos.mp (hs.maps hin)
      omega
    · rw [hs pos hin]; exact hp
  · simp only [sliceSet, Finset.card_image_of_injective _ (elem_inj _), le_refl]

abbrev Internal (size start stop : ℕ) := Equiv.Perm ↥(slicePos size start stop)

def inside (σ : Internal size start stop) : Equiv.Perm (Fin size) := Equiv.Perm.ofSubtype σ

theorem inside_supported (σ : Internal size start stop) : Supported (inside σ) start stop :=
  fun _ hp => Equiv.Perm.ofSubtype_apply_of_not_mem σ hp

theorem inside_apply (σ : Internal size start stop) {pos : Fin size}
    (hp : pos ∈ slicePos size start stop) : inside σ pos = (σ ⟨pos, hp⟩).val :=
  Equiv.Perm.ofSubtype_apply_of_mem σ hp

theorem internal_average (start stop : ℕ) (test : PoolOrder U → ℝ) :
    (𝔼 π, test π) = 𝔼 π, 𝔼 σ : Internal U.card start stop, test (reorder (inside σ) π) := by
  rw [Finset.expect_comm]
  symm
  apply Eq.trans _ (Fintype.expect_const (ι := Internal U.card start stop) (𝔼 π, test π))
  apply Finset.expect_congr rfl
  intro σ _
  exact Fintype.expect_equiv (reorder (inside σ)) _ _ (fun _ => rfl)

theorem internal_transport (π : PoolOrder U) {X Y : Finset ℕ}
    (hx : X ⊆ sliceSet π start stop) (hy : Y ⊆ sliceSet π start stop) (hc : X.card = Y.card) :
    ∃ τ : Internal U.card start stop, ∀ pos : ↥(slicePos U.card start stop),
      elem π pos.val ∈ X → elem π (τ pos).val ∈ Y := by
  have hpick : ∀ val : ↥(sliceSet π start stop), ∃ pos : ↥(slicePos U.card start stop),
      elem π pos.val = val.val := by
    intro val
    obtain ⟨pos, hp, he⟩ := Finset.mem_image.mp val.property
    exact ⟨⟨pos, hp⟩, he⟩
  choose pick he using hpick
  have hinj : Function.Injective pick := by
    intro val other hval
    apply Subtype.ext
    rw [← he val, ← he other, hval]
  let link := X.equivOfCardEq hc
  let src : ↥X → ↥(sliceSet π start stop) := fun val => ⟨val.val, hx val.property⟩
  let dst : ↥Y → ↥(sliceSet π start stop) := fun val => ⟨val.val, hy val.property⟩
  have hs : Function.Injective src := fun _ _ heq =>
    Subtype.ext (congrArg (fun pt : ↥(sliceSet π start stop) => pt.val) heq)
  have ht : Function.Injective dst := fun _ _ heq =>
    Subtype.ext (congrArg (fun pt : ↥(sliceSet π start stop) => pt.val) heq)
  obtain ⟨τ, hτ⟩ := Equiv.Perm.exists_extending_pair _ _ (hinj.comp hs) (hinj.comp (ht.comp link.injective))
  refine ⟨τ, ?_⟩
  intro pos hp
  let val : ↥X := ⟨elem π pos.val, hp⟩
  have heq : pick (src val) = pos := Subtype.ext (elem_inj π (he (src val)))
  have hτ' : τ (pick (src val)) = pick (dst (link val)) := hτ val
  rw [← heq, hτ', he]
  exact (link val).property

theorem internal_law (π : PoolOrder U) (_hl : start ≤ mid) (hr : mid ≤ stop) (hu : stop ≤ U.card)
    (test : Finset ℕ → ℝ) :
    (𝔼 σ : Internal U.card start stop, test (sliceSet (reorder (inside σ) π) start mid)) =
      𝔼 sel ∈ (sliceSet π start stop).powersetCard (mid - start), test sel := by
  apply uniform_expect (fun σ : Internal U.card start stop => sliceSet (reorder (inside σ) π) start mid)
  · intro σ
    apply Finset.mem_powersetCard.mpr
    refine ⟨?_, card_slice _ (hr.trans hu)⟩
    rw [← (inside_supported σ).cover π le_rfl le_rfl]
    exact slice_subset _ le_rfl hr
  · intro X hx Y hy
    obtain ⟨hs, hcx⟩ := Finset.mem_powersetCard.mp hx
    obtain ⟨ht, hcy⟩ := Finset.mem_powersetCard.mp hy
    obtain ⟨τ, hτ⟩ := internal_transport π hs ht (hcx.trans hcy.symm)
    refine ⟨Equiv.mulLeft τ, ?_⟩
    intro σ hσ
    apply Finset.eq_of_subset_of_card_le
    · intro val hv
      obtain ⟨pos, hp, rfl⟩ := mem_slice.mp hv
      have hin : pos ∈ slicePos U.card start stop := mem_pos.mpr ⟨hp.1, hp.2.trans_le hr⟩
      have hx' : elem (reorder (inside σ) π) pos ∈ X := by
        rw [← hσ]
        exact (elem_slice _ _).mpr hp
      rw [elem_reorder, inside_apply σ hin] at hx'
      rw [elem_reorder, inside_apply _ hin]
      exact hτ (σ ⟨pos, hin⟩) hx'
    · rw [hcy, card_slice _ (hr.trans hu)]

theorem conditional_law (hl : start ≤ mid) (hr : mid ≤ stop) (hu : stop ≤ U.card)
    (test : PoolOrder U → Finset ℕ → ℝ)
    (hinv : ∀ π σ, Supported σ start stop → ∀ sel, test (reorder σ π) sel = test π sel) :
    (𝔼 π, test π (sliceSet π start mid)) =
      𝔼 π, 𝔼 sel ∈ (sliceSet π start stop).powersetCard (mid - start), test π sel := by
  rw [internal_average start stop]
  apply Finset.expect_congr rfl
  intro π _
  rw [← internal_law π hl hr hu]
  exact Finset.expect_congr rfl (fun σ _ => hinv π _ (inside_supported σ) _)

theorem prefix_expect (hk : k ≤ U.card) (test : Finset ℕ → ℝ) :
    (𝔼 π : PoolOrder U, test (sliceSet π 0 k)) = 𝔼 sel ∈ U.powersetCard k, test sel := by
  let _ : Nonempty (PoolOrder U) := ⟨U.equivFin.symm⟩
  rw [conditional_law (Nat.zero_le k) hk le_rfl (fun _ : PoolOrder U => test) (by intros; rfl)]
  simp only [slice_full, Nat.sub_zero, Fintype.expect_const]

theorem expect_pair {β : Type*} [Fintype α] [Fintype β] (test : α × β → ℝ) :
    (𝔼 pt, test pt) = 𝔼 first, 𝔼 second, test (first, second) := by
  rw [← Finset.univ_product_univ, Finset.expect_product]

theorem prefix_marginal (B : BlockSchedule) (hk : k ≤ U.card) (P : Finset ℕ → Prop) [DecidablePred P] :
    prob (fun pt : PoolOrder U × B.Noise => P (sliceSet pt.1 0 k)) =
      (((U.powersetCard k).filter P).card : ℝ) / (U.powersetCard k).card := by
  rw [prob, expect_pair, ← expect_event]
  refine Eq.trans ?_ (prefix_expect hk (fun sel => if P sel then (1 : ℝ) else 0))
  apply Finset.expect_congr rfl
  intro π _
  by_cases hp : P (sliceSet π 0 k) <;> simp [hp]

def swapOrder (y_pos last : Fin U.card) : Equiv.Perm (PoolOrder U) := reorder (Equiv.swap y_pos last)

theorem swap_involutive (y_pos last : Fin U.card) : Function.Involutive (swapOrder (U := U) y_pos last) := by
  intro π
  apply Equiv.ext
  intro pos
  change π (Equiv.swap y_pos last (Equiv.swap y_pos last pos)) = π pos
  simp

theorem swap_fixed (π : PoolOrder U) {y_pos last pos : Fin U.card} (hy : pos ≠ y_pos) (hl : pos ≠ last) :
    elem (swapOrder y_pos last π) pos = elem π pos := by
  rw [swapOrder, elem_reorder, Equiv.swap_apply_of_ne_of_ne hy hl]

theorem swap_last (π : PoolOrder U) (y_pos last : Fin U.card) :
    elem (swapOrder y_pos last π) last = elem π y_pos := by
  rw [swapOrder, elem_reorder, Equiv.swap_apply_right]

theorem swap_supported {y_pos last : Fin size} (hy : y_pos ∈ slicePos size start stop)
    (hl : last ∈ slicePos size start stop) : Supported (Equiv.swap y_pos last) start stop := by
  intro pos hp
  exact Equiv.swap_apply_of_ne_of_ne (fun heq => hp (heq.symm ▸ hy)) (fun heq => hp (heq.symm ▸ hl))

theorem slice_erase (π : PoolOrder U) (σ : Equiv.Perm (Fin U.card)) {pos : Fin U.card}
    (hp : start ≤ pos.val ∧ pos.val < stop) (hu : stop ≤ U.card)
    (hmap : ∀ idx, start ≤ idx.val → idx.val < stop - 1 →
      σ idx ≠ pos ∧ (start ≤ (σ idx).val ∧ (σ idx).val < stop)) :
    sliceSet (reorder σ π) start (stop - 1) = (sliceSet π start stop).erase (elem π pos) := by
  apply Finset.eq_of_subset_of_card_le
  · intro val hv
    obtain ⟨idx, ⟨hlo, hhi⟩, rfl⟩ := mem_slice.mp hv
    obtain ⟨hne, hin⟩ := hmap idx hlo hhi
    rw [elem_reorder, Finset.mem_erase, elem_slice]
    exact ⟨(elem_inj π).ne hne, hin⟩
  · rw [Finset.card_erase_of_mem ((elem_slice π pos).mpr hp), card_slice π hu,
      card_slice _ (by omega : stop - 1 ≤ U.card)]
    omega

theorem swap_erase (π : PoolOrder U) {y_pos last : Fin U.card}
    (hy : start ≤ y_pos.val ∧ y_pos.val < stop) (hl : last.val + 1 = stop) :
    sliceSet (swapOrder y_pos last π) start (stop - 1) = (sliceSet π start stop).erase (elem π y_pos) := by
  apply slice_erase π _ hy (by omega)
  intro idx hlo hhi
  have hne : idx ≠ last := by omega
  by_cases heq : idx = y_pos
  · subst idx
    rw [Equiv.swap_apply_left]
    exact ⟨hne.symm, by omega⟩
  · rw [Equiv.swap_apply_of_ne_of_ne heq hne]
    exact ⟨heq, by omega⟩

def shiftPos (x_pos idx : Fin size) : Fin size :=
  ⟨if idx.val < x_pos.val then idx.val else if idx.val + 1 < size then idx.val + 1 else x_pos.val,
   by split_ifs <;> omega⟩

theorem shift_injective (x_pos : Fin size) : Function.Injective (shiftPos x_pos) := by
  intro idx other heq
  have hv := congrArg Fin.val heq
  simp only [shiftPos] at hv
  apply Fin.ext
  split_ifs at hv <;> omega

def shiftPerm (x_pos : Fin size) : Equiv.Perm (Fin size) :=
  Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (shift_injective x_pos))

def shiftDelete (x_pos : Fin U.card) : Equiv.Perm (PoolOrder U) := reorder (shiftPerm x_pos)

theorem shift_elem (π : PoolOrder U) (x_pos idx : Fin U.card) :
    elem (shiftDelete x_pos π) idx = elem π (shiftPos x_pos idx) := rfl

theorem shift_fixed (π : PoolOrder U) {x_pos idx : Fin U.card} (hp : idx.val < x_pos.val) :
    elem (shiftDelete x_pos π) idx = elem π idx := by
  rw [shift_elem, show shiftPos x_pos idx = idx by apply Fin.ext; simp [shiftPos, hp]]

theorem shift_left (π : PoolOrder U) {x_pos idx next : Fin U.card} (hp : x_pos.val ≤ idx.val)
    (hn : next.val = idx.val + 1) : elem (shiftDelete x_pos π) idx = elem π next := by
  rw [shift_elem]
  congr 1
  apply Fin.ext
  simp only [shiftPos]
  split_ifs <;> omega

theorem shift_last (π : PoolOrder U) (x_pos : Fin U.card) {last : Fin U.card}
    (hl : last.val + 1 = U.card) : elem (shiftDelete x_pos π) last = elem π x_pos := by
  rw [shift_elem]
  congr 1
  apply Fin.ext
  simp only [shiftPos]
  split_ifs <;> omega

theorem shift_before (π : PoolOrder U) {x_pos : Fin U.card} (hp : stop ≤ x_pos.val) :
    sliceSet (shiftDelete x_pos π) start stop = sliceSet π start stop :=
  slice_congr (fun _ _ hi => shift_fixed π (hi.trans_le hp))

theorem shift_erase (π : PoolOrder U) {x_pos : Fin U.card}
    (hx : start ≤ x_pos.val ∧ x_pos.val < stop) (hu : stop ≤ U.card) :
    sliceSet (shiftDelete x_pos π) start (stop - 1) = (sliceSet π start stop).erase (elem π x_pos) := by
  apply slice_erase π _ hx hu
  intro idx hlo hhi
  change shiftPos x_pos idx ≠ x_pos ∧ _
  have hval : (shiftPerm x_pos idx).val = (shiftPos x_pos idx).val := rfl
  rw [hval, Ne, Fin.ext_iff]
  simp only [shiftPos]
  split_ifs <;> omega

end BlockSampling

namespace BlockSchedule
open BlockSampling

variable (B : BlockSchedule) (π : PoolOrder U) (h : B.Noise) {i j d : ℕ}

theorem internal_N {σ : Equiv.Perm (Fin U.card)} (hs : Supported σ (B.l_pos j) (B.endPt h j d)) :
    B.N_set (reorder σ π) j = B.N_set π j := hs.before π le_rfl

theorem internal_C {σ : Equiv.Perm (Fin U.card)} (hs : Supported σ (B.l_pos j) (B.endPt h j d))
    (hij : i < j) : B.C_set (reorder σ π) i = B.C_set π i := hs.before π (B.l_mono hij)

theorem internal_A {σ : Equiv.Perm (Fin U.card)} (hs : Supported σ (B.l_pos j) (B.endPt h j d))
    (hij : i ≤ j) (hj : j ≤ B.J) (hd : d ≤ B.J + 1) :
    B.A_set (reorder σ π) h i d = B.A_set π h i d := by
  apply hs.cover π (B.l_mono hij)
  rcases hij.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact (B.end_le_top h j d).trans (B.top_le_end h hlt hj hd)

theorem internal_S (hu : B.m ≤ U.card) (hj : j ≤ B.J) (hd : d ≤ B.J + 1) (test : Finset ℕ → ℝ) :
    (𝔼 σ : Internal U.card (B.l_pos j) (B.endPt h j d), test (B.S_set (reorder (inside σ) π) j)) =
      𝔼 sel ∈ (B.A_set π h j d).powersetCard (B.s_total - B.l_pos j), test sel :=
  internal_law π (B.l_le_s (by omega)) (B.s_le_end h hj hd) ((B.end_le h hj d).trans hu) test

theorem sampling_law (hu : B.m ≤ U.card) (hj : j ≤ B.J) (hd : d ≤ B.J + 1)
    (test : PoolOrder U → Finset ℕ → ℝ)
    (hinv : ∀ π σ, Supported σ (B.l_pos j) (B.endPt h j d) → ∀ sel, test (reorder σ π) sel = test π sel) :
    (𝔼 π, test π (B.S_set π j)) =
      𝔼 π, 𝔼 sel ∈ (B.A_set π h j d).powersetCard (B.s_total - B.l_pos j), test π sel :=
  conditional_law (B.l_le_s (by omega)) (B.s_le_end h hj hd) ((B.end_le h hj d).trans hu) test hinv

theorem endpoint_exists (hu : B.m ≤ U.card) (hi : i ≤ B.J) (hd : d ≤ B.J + 1) :
    ∃ last : Fin U.card, last.val + 1 = B.endPt h i d := by
  have hlo := B.l_le_s (Nat.succ_le_succ hi)
  rw [B.l_succ] at hlo
  have := B.c_pos i
  have := B.s_le_end h hi hd
  have := (B.end_le h hi d).trans hu
  exact ⟨⟨B.endPt h i d - 1, by omega⟩, by simp; omega⟩

theorem swap_inside {y_pos last : Fin U.card} (hi : i ≤ B.J) (hd : d ≤ B.J + 1)
    (hy : y_pos ∈ B.blockPos U.card i) (hl : last.val + 1 = B.endPt h i d) :
    Supported (Equiv.swap y_pos last) (B.l_pos i) (B.endPt h i d) := by
  have := (B.blockPos_lt hi hy).trans_le (B.s_le_end h hi hd)
  have := (B.blockPos_mem.mp hy).1
  apply swap_supported <;> rw [mem_pos] <;> omega

theorem swap_A_erase {y_pos last : Fin U.card} (hi : i ≤ B.J) (hd : d ≤ B.J + 1)
    (hy : y_pos ∈ B.blockPos U.card i) (hl : last.val + 1 = B.endPt h i d) :
    sliceSet (swapOrder y_pos last π) (B.l_pos i) (B.endPt h i d - 1) =
      (B.A_set π h i d).erase (elem π y_pos) :=
  swap_erase π ⟨(B.blockPos_mem.mp hy).1, (B.blockPos_lt hi hy).trans_le (B.s_le_end h hi hd)⟩ hl

theorem swap_mark {x_pos y_pos last : Fin U.card} (hij : i < j) (hj : j ≤ B.J) (hd : d ≤ B.J)
    (hy : y_pos ∈ B.blockPos U.card i) (hx : x_pos ∈ B.blockPos U.card j)
    (hl : last.val + 1 = B.endPt h i d) : elem (swapOrder y_pos last π) x_pos = elem π x_pos := by
  have hxy := (B.blockPos_mem.mp hy).2.trans_le ((B.l_mono hij).trans (B.blockPos_mem.mp hx).1)
  have hx' := (B.blockPos_lt hj hx).trans_le (B.s_le_end h (hij.le.trans hj) (Nat.succ_le_succ hd))
  rw [B.end_succ] at hx'
  apply swap_fixed <;> omega

theorem shift_N {x_pos : Fin U.card} (hx : x_pos ∈ B.blockPos U.card j) (hij : i ≤ j) :
    B.N_set (shiftDelete x_pos π) i = B.N_set π i :=
  shift_before π ((B.l_mono hij).trans (B.blockPos_mem.mp hx).1)

theorem shift_C {x_pos : Fin U.card} (hx : x_pos ∈ B.blockPos U.card j) (hij : i < j) :
    B.C_set (shiftDelete x_pos π) i = B.C_set π i :=
  shift_before π ((B.l_mono hij).trans (B.blockPos_mem.mp hx).1)

theorem shift_A {x_pos : Fin U.card} (hu : B.m ≤ U.card) (hx : x_pos ∈ B.blockPos U.card j)
    (hij : i ≤ j) (hj : j ≤ B.J) (hd : d ≤ B.J + 1) :
    B.A_set (shiftDelete x_pos π) h i (d + 1) = (B.A_set π h i d).erase (elem π x_pos) := by
  rw [A_set, B.end_succ]
  exact shift_erase π ⟨(B.l_mono hij).trans (B.blockPos_mem.mp hx).1,
    (B.blockPos_lt hj hx).trans_le (B.s_le_end h (hij.trans hj) hd)⟩ ((B.end_le h (hij.trans hj) d).trans hu)

end BlockSchedule

namespace BlockSampling

variable {α β : Type*} {cut : ℕ} {ε : ℝ}

theorem expect_reindex [Fintype α] (move : Equiv.Perm α) (test : α → ℝ) :
    (𝔼 pt, test (move pt)) = 𝔼 pt, test pt := Fintype.expect_equiv move _ _ (fun _ => rfl)

theorem prob_reindex [Fintype α] (move : Equiv.Perm α) (event : α → Prop) :
    prob (fun pt => event (move pt)) = prob event := by
  unfold prob
  exact Fintype.expect_equiv move _ _ (fun _ => rfl)

theorem prob_pair [Fintype α] [Fintype β] (event : α × β → Prop) :
    prob event = 𝔼 snd, prob (fun fst => event (fst, snd)) := by
  rw [prob, expect_pair, Finset.expect_comm]
  rfl

def AgreeFirst (π π' : PoolOrder U) (cut : ℕ) :=
  ∀ pos, pos.val < cut → elem π pos = elem π' pos

theorem AgreeFirst.slice {π π' : PoolOrder U} {start stop : ℕ} (ha : AgreeFirst π π' cut)
    (hstop : stop ≤ cut) : sliceSet π start stop = sliceSet π' start stop :=
  slice_congr (fun pos _ hp => ha pos (hp.trans_le hstop))

theorem suffix_card (π : PoolOrder U) (hc : cut ≤ U.card) :
    (U \ sliceSet π 0 cut).card = U.card - cut := by
  rw [← slice_suffix π hc, card_slice π le_rfl]

theorem suffix_law (hc : cut < U.card) {last : Fin U.card} (hl : last.val + 1 = U.card)
    (test : PoolOrder U → ℕ → ℝ)
    (hfirst : ∀ π π', AgreeFirst π π' cut → ∀ val, test π val = test π' val) :
    (𝔼 π, test π (elem π last)) = 𝔼 π, 𝔼 val ∈ U \ sliceSet π 0 cut, test π val := by
  let rest := slicePos U.card cut U.card
  have hr : rest.Nonempty := ⟨last, mem_pos.mpr (by omega)⟩
  have hrest : ∀ π, (𝔼 val ∈ U \ sliceSet π 0 cut, test π val) = 𝔼 pos ∈ rest, test π (elem π pos) := by
    intro π
    rw [← slice_suffix π hc.le, sliceSet, Finset.expect_image (elem_inj π).injOn]
  simp_rw [hrest]
  rw [Finset.expect_comm]
  symm
  apply Eq.trans _ (Finset.expect_const hr (𝔼 π, test π (elem π last)))
  apply Finset.expect_congr rfl
  intro pos hp
  apply Fintype.expect_equiv (swapOrder pos last)
  intro π
  rw [swap_last]
  apply hfirst
  intro idx hi
  have := (mem_pos.mp hp).1
  exact (swap_fixed π (by omega : idx ≠ pos) (by omega : idx ≠ last)).symm

theorem suffix_failure (hc : cut < U.card) {last : Fin U.card} (hl : last.val + 1 = U.card)
    (prior : PoolOrder U → Prop) (fails : PoolOrder U → ℕ → Prop) (he : 0 ≤ ε)
    (hprior : ∀ π π', AgreeFirst π π' cut → (prior π ↔ prior π'))
    (hfail : ∀ π π', AgreeFirst π π' cut → ∀ val, fails π val ↔ fails π' val)
    (hcount : ∀ π, prior π → ((U.filter (fails π)).card : ℝ) ≤ ε * (U.card - cut : ℕ)) :
    prob (fun π => prior π ∧ fails π (elem π last)) ≤ ε := by
  let _ : Nonempty (PoolOrder U) := ⟨U.equivFin.symm⟩
  let test := fun π val => if prior π ∧ fails π val then (1 : ℝ) else 0
  have hfirst : ∀ π π', AgreeFirst π π' cut → ∀ val, test π val = test π' val := by
    intro π π' ha val
    simp only [test, hprior π π' ha, hfail π π' ha]
  have heq : prob (fun π => prior π ∧ fails π (elem π last)) = 𝔼 π, test π (elem π last) := by
    apply Finset.expect_congr rfl
    intro π _
    by_cases hp : prior π ∧ fails π (elem π last) <;> simp [test, hp]
  rw [heq, suffix_law hc hl test hfirst]
  apply Finset.expect_le Finset.univ_nonempty
  intro π _
  by_cases hp : prior π
  · simp only [test, hp, true_and]
    rw [expect_event, suffix_card π hc.le]
    have hpos : 0 < ((U.card - cut : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hc
    apply (div_le_iff₀ hpos).mpr
    refine le_trans ?_ (hcount π hp)
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro val hv
    obtain ⟨hs, hf⟩ := Finset.mem_filter.mp hv
    exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hs).1, hf⟩
  · simpa [test, hp] using he

theorem shifted_failure (x_pos : Fin U.card) (hc : cut < U.card)
    (prior : PoolOrder U → Prop) (fails : PoolOrder U → ℕ → Prop) (he : 0 ≤ ε)
    (hprior : ∀ π π', AgreeFirst π π' cut → (prior π ↔ prior π'))
    (hfail : ∀ π π', AgreeFirst π π' cut → ∀ val, fails π val ↔ fails π' val)
    (hcount : ∀ π, prior π → ((U.filter (fails π)).card : ℝ) ≤ ε * (U.card - cut : ℕ)) :
    prob (fun π => prior (shiftDelete x_pos π) ∧ fails (shiftDelete x_pos π) (elem π x_pos)) ≤ ε := by
  let last : Fin U.card := ⟨U.card - 1, by omega⟩
  have hl : last.val + 1 = U.card := by dsimp [last]; omega
  have hb := suffix_failure hc hl prior fails he hprior hfail hcount
  rw [← prob_reindex (shiftDelete x_pos)] at hb
  simpa only [shift_last _ x_pos hl] using hb

end BlockSampling

namespace BlockSchedule
open BlockSampling

variable (B : BlockSchedule) {i j d : ℕ}

theorem agree_C {π π' : PoolOrder U} (ha : AgreeFirst π π' (B.top 0)) (hj : j ≤ B.J) :
    B.C_set π j = B.C_set π' j :=
  ha.slice ((B.l_le_s (Nat.succ_le_succ hj)).trans (B.s_le_top (Nat.zero_le _)))

theorem agree_A {π π' : PoolOrder U} (ha : AgreeFirst π π' (B.top 0)) (h : B.Noise)
    (hj : j ≤ B.J) (d : ℕ) : B.A_set π h j d = B.A_set π' h j d :=
  ha.slice ((B.end_le_top h j d).trans (B.top_anti (Nat.zero_le _) hj))

theorem shifted_test_bound (hu : B.m < U.card) (x_pos : Fin U.card) {ε : ℝ} (he : 0 ≤ ε)
    (prior : PoolOrder U → B.Noise → Prop) (fails : PoolOrder U → B.Noise → ℕ → Prop)
    (hprior : ∀ π π', AgreeFirst π π' (B.top 0) → ∀ h, prior π h ↔ prior π' h)
    (hfail : ∀ π π', AgreeFirst π π' (B.top 0) → ∀ h val, fails π h val ↔ fails π' h val)
    (hcount : ∀ π h, prior π h → ((U.filter (fails π h)).card : ℝ) ≤ ε * (U.card - B.top 0 : ℕ)) :
    prob (fun pt : PoolOrder U × B.Noise => prior (shiftDelete x_pos pt.1) pt.2 ∧
      fails (shiftDelete x_pos pt.1) pt.2 (elem pt.1 x_pos)) ≤ ε := by
  rw [prob_pair]
  apply Finset.expect_le Finset.univ_nonempty
  intro h _
  exact shifted_failure x_pos (B.top_zero_lt hu) (fun π => prior π h) (fun π => fails π h) he
    (fun π π' ha => hprior π π' ha h) (fun π π' ha => hfail π π' ha h) (fun π => hcount π h)

abbrev Coord (idx : Fin (B.J + 1)) := Fin (B.H * B.c idx.val + 1)

def exchange (idx : Fin (B.J + 1)) : Equiv.Perm (B.Noise × B.Coord idx) where
  toFun pt := (Function.update pt.1 idx pt.2, pt.1 idx)
  invFun pt := (Function.update pt.1 idx pt.2, pt.1 idx)
  left_inv := by intro pt; simp [Function.update_idem]
  right_inv := by intro pt; simp [Function.update_idem]

theorem noise_average (idx : Fin (B.J + 1)) (test : B.Noise → ℝ) :
    (𝔼 h, test h) = 𝔼 h, 𝔼 r : B.Coord idx, test (Function.update h idx r) := by
  have he := expect_reindex (B.exchange idx) (fun pt => test pt.1)
  rw [expect_pair, expect_pair (fun pt : B.Noise × B.Coord idx => test pt.1)] at he
  simp only [Fintype.expect_const] at he
  exact he.symm

theorem A_update_ne (π : PoolOrder U) (h : B.Noise) (idx : Fin (B.J + 1)) (r : B.Coord idx)
    (hne : i ≠ idx.val) (d : ℕ) : B.A_set π (Function.update h idx r) i d = B.A_set π h i d := by
  have he : B.noiseAt (Function.update h idx r) i = B.noiseAt h i := by
    unfold noiseAt
    split
    · rw [Function.update_of_ne (by exact fun heq => hne (congrArg Fin.val heq))]
    · rfl
  simp only [A_set, endPt, he]

theorem end_update_step (h : B.Noise) (idx : Fin (B.J + 1)) (r : Fin (B.H * B.c idx.val)) (d : ℕ) :
    B.endPt (Function.update h idx r.succ) idx.val d - 1 =
      B.endPt (Function.update h idx r.castSucc) idx.val d := by
  simp only [endPt, B.noiseAt_fin, Function.update_self, Fin.val_succ, Fin.val_castSucc]
  omega

theorem swap_update (π : PoolOrder U) (h : B.Noise) (idx : Fin (B.J + 1)) (r : Fin (B.H * B.c idx.val))
    {y_pos last : Fin U.card} (hd : d ≤ B.J + 1) (hy : y_pos ∈ B.blockPos U.card idx.val)
    (hl : last.val + 1 = B.endPt (Function.update h idx r.succ) idx.val d) :
    B.A_set (swapOrder y_pos last π) (Function.update h idx r.castSucc) idx.val d =
      (B.A_set π (Function.update h idx r.succ) idx.val d).erase (elem π y_pos) := by
  rw [A_set, ← B.end_update_step]
  exact B.swap_A_erase π _ (Nat.le_of_lt_succ idx.isLt) hd hy hl

end BlockSchedule

namespace BlockSampling

variable {α β : Type*} {n H count : ℕ} {cap : ℝ}

theorem telescope (base removed : Fin (n + 1) → ℝ)
    (hstep : ∀ r : Fin n, removed r.succ = base r.castSucc) :
    (𝔼 r, (base r - removed r)) = (base (Fin.last n) - removed 0) / (n + 1 : ℕ) := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin, Finset.sum_sub_distrib,
    Fin.sum_univ_castSucc base, Fin.sum_univ_succ removed]
  simp_rw [hstep]
  ring

theorem telescoping_bound [Fintype α] [Nonempty α] (base removed : α → Fin (n + 1) → ℝ)
    (hbase : ∀ pt, base pt (Fin.last n) ≤ cap) (hrem : ∀ pt, 0 ≤ removed pt 0)
    (hstep : ∀ r : Fin n, (𝔼 pt, removed pt r.succ) = 𝔼 pt, base pt r.castSucc) :
    (𝔼 pt, 𝔼 r, (base pt r - removed pt r)) ≤ cap / (n + 1 : ℕ) := by
  rw [Finset.expect_comm]
  simp_rw [Finset.expect_sub_distrib (Finset.univ : Finset α)]
  rw [telescope (fun r => 𝔼 pt, base pt r) (fun r => 𝔼 pt, removed pt r) hstep]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (sub_le_self _ (Finset.expect_nonneg (fun pt _ => hrem pt))).trans
    (Finset.expect_le Finset.univ_nonempty (fun pt _ => hbase pt))

theorem charge_bound [Fintype α] [Nonempty α] (rows : Finset β)
    (base : α → Fin (n + 1) → ℝ) (removed : β → α → Fin (n + 1) → ℝ)
    (hbase : ∀ pt, base pt (Fin.last n) ≤ cap) (hrem : ∀ row ∈ rows, ∀ pt, 0 ≤ removed row pt 0)
    (hstep : ∀ row ∈ rows, ∀ r : Fin n, (𝔼 pt, removed row pt r.succ) = 𝔼 pt, base pt r.castSucc) :
    (𝔼 pt, 𝔼 r, ∑ row ∈ rows, (base pt r - removed row pt r)) ≤ rows.card * cap / (n + 1 : ℕ) := by
  calc
    _ = ∑ row ∈ rows, 𝔼 pt, 𝔼 r, (base pt r - removed row pt r) := by
      simp_rw [Finset.expect_sum_comm]
    _ ≤ ∑ _row ∈ rows, cap / (n + 1 : ℕ) := Finset.sum_le_sum fun row hr =>
      telescoping_bound base (removed row) hbase (hrem row hr) (hstep row hr)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_div_assoc]

theorem charge_div_le (count : ℕ) (hh : 0 < H) (hk : 0 ≤ cap) :
    count * cap / (H * count + 1 : ℕ) ≤ cap / H := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast
  linarith

end BlockSampling

namespace BlockSchedule
open BlockSampling

variable (B : BlockSchedule) {j d : ℕ} {cap : ℝ}

theorem noise_charge_bound (hu : B.m ≤ U.card) (idx : Fin (B.J + 1))
    (base : PoolOrder U → B.Noise → ℝ) (removed : Fin U.card → PoolOrder U → B.Noise → ℝ)
    (hbase : ∀ π h, base π h ≤ cap)
    (hrem : ∀ row ∈ B.blockPos U.card idx.val, ∀ π h, 0 ≤ removed row π h)
    (hstep : ∀ h, ∀ row ∈ B.blockPos U.card idx.val, ∀ r : Fin (B.H * B.c idx.val),
      (𝔼 π, removed row π (Function.update h idx r.succ)) = 𝔼 π, base π (Function.update h idx r.castSucc)) :
    (𝔼 pt : PoolOrder U × B.Noise, ∑ row ∈ B.blockPos U.card idx.val,
      (base pt.1 pt.2 - removed row pt.1 pt.2)) ≤ B.c idx.val * cap / (B.H * B.c idx.val + 1 : ℕ) := by
  let _ : Nonempty (PoolOrder U) := ⟨U.equivFin.symm⟩
  rw [expect_pair, Finset.expect_comm, B.noise_average idx]
  apply Finset.expect_le Finset.univ_nonempty
  intro h _
  rw [Finset.expect_comm]
  have hb := charge_bound (n := B.H * B.c idx.val) (cap := cap) (B.blockPos U.card idx.val)
    (fun π r => base π (Function.update h idx r)) (fun row π r => removed row π (Function.update h idx r))
    (fun π => hbase π _) (fun row hr π => hrem row hr π _) (hstep h)
  rw [B.blockPos_card hu (Nat.le_of_lt_succ idx.isLt)] at hb
  exact hb

def charge (margin : PoolOrder U → B.Noise → Finset ℕ → ℝ) (i d : ℕ) (pt : PoolOrder U × B.Noise) : ℝ :=
  ∑ row ∈ B.blockPos U.card i, (margin pt.1 pt.2 (B.A_set pt.1 pt.2 i d) -
    margin pt.1 pt.2 ((B.A_set pt.1 pt.2 i d).erase (elem pt.1 row)))

theorem charge_sum (margin : PoolOrder U → B.Noise → Finset ℕ → ℝ) (i d : ℕ) (π : PoolOrder U) (h : B.Noise) :
    B.charge margin i d (π, h) = ∑ val ∈ B.C_set π i,
      (margin π h (B.A_set π h i d) - margin π h ((B.A_set π h i d).erase val)) := by
  rw [C_set, sliceSet, Finset.sum_image (elem_inj π).injOn]
  rfl

theorem deletion_charge (hu : B.m ≤ U.card) (idx : Fin (B.J + 1)) (hij : idx.val < j) (hj : j ≤ B.J)
    (hd : d ≤ B.J) {x_pos : Fin U.card} (hx : x_pos ∈ B.blockPos U.card j)
    (margin : PoolOrder U → B.Noise → Finset ℕ → ℝ)
    (hstable : ∀ π π' h h', elem π x_pos = elem π' x_pos →
      (∀ stage < idx.val, B.C_set π stage = B.C_set π' stage) →
      (∀ stage < idx.val, B.A_set π h stage d = B.A_set π' h' stage d) →
      ∀ sel, margin π h sel = margin π' h' sel)
    (hbase : ∀ π h, margin π h (B.A_set π h idx.val d) ≤ cap)
    (hrem : ∀ row ∈ B.blockPos U.card idx.val, ∀ π h,
      0 ≤ margin π h ((B.A_set π h idx.val d).erase (elem π row))) :
    (𝔼 pt, B.charge margin idx.val d pt) ≤ B.c idx.val * cap / (B.H * B.c idx.val + 1 : ℕ) := by
  apply B.noise_charge_bound hu idx (fun π h => margin π h (B.A_set π h idx.val d))
    (fun row π h => margin π h ((B.A_set π h idx.val d).erase (elem π row))) hbase hrem
  intro h row hr r
  have hi := Nat.le_of_lt_succ idx.isLt
  have hd' : d ≤ B.J + 1 := by omega
  obtain ⟨last, hl⟩ := B.endpoint_exists (Function.update h idx r.succ) hu hi hd'
  apply Fintype.expect_equiv (swapOrder row last)
  intro π
  have hs := B.swap_inside _ hi hd' hr hl
  rw [B.swap_update π h idx r hd' hr hl]
  apply hstable
  · exact (B.swap_mark π _ hij hj hd hr hx hl).symm
  · intro stage hk
    exact (B.internal_C π _ hs hk).symm
  · intro stage hk
    rw [B.A_update_ne π h idx _ hk.ne, B.A_update_ne _ h idx _ hk.ne]
    have ha := B.internal_A π _ hs hk.le hi hd'
    rw [B.A_update_ne _ h idx _ hk.ne, B.A_update_ne π h idx _ hk.ne] at ha
    exact ha.symm

end BlockSchedule

namespace BlockSampling

variable {α β : Type*} [Fintype α] {p ε threshold : ℝ} {J j d : ℕ}

theorem prob_nonneg (event : α → Prop) : 0 ≤ prob event := by
  apply Finset.expect_nonneg
  intro pt _
  split <;> norm_num

theorem prob_mono {P Q : α → Prop} (himp : ∀ pt, P pt → Q pt) : prob P ≤ prob Q := by
  apply Finset.expect_le_expect
  intro pt _
  by_cases hp : P pt
  · simp [hp, himp pt hp]
  · simp only [hp, ↓reduceIte]
    split <;> norm_num

theorem prob_union (P Q : α → Prop) : prob (fun pt => P pt ∨ Q pt) ≤ prob P + prob Q := by
  unfold prob
  rw [← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro pt _
  by_cases hp : P pt <;> by_cases hq : Q pt <;> norm_num [hp, hq]

theorem prob_exists (rows : Finset β) (event : β → α → Prop) :
    prob (fun pt => ∃ row ∈ rows, event row pt) ≤ ∑ row ∈ rows, prob (event row) := by
  unfold prob
  rw [← Finset.expect_sum_comm]
  apply Finset.expect_le_expect
  intro pt _
  split
  · rename_i hex
    obtain ⟨row, hr, he⟩ := hex
    refine le_trans (le_of_eq (by simp [he] : (1 : ℝ) = if event row pt then 1 else 0)) ?_
    exact Finset.single_le_sum (f := fun idx => if event idx pt then (1 : ℝ) else 0)
      (fun _ _ => by split <;> norm_num) hr
  · exact Finset.sum_nonneg (fun _ _ => by split <;> norm_num)

theorem prob_any (rows : Finset β) (event : β → α → Prop) (hb : ∀ row ∈ rows, prob (event row) ≤ ε) :
    prob (fun pt => ∃ row ∈ rows, event row pt) ≤ rows.card * ε := by
  refine (prob_exists rows event).trans ?_
  simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hb

theorem markov (f : α → ℝ) (hf : ∀ pt, 0 ≤ f pt) (hp : (𝔼 pt, f pt) ≤ p) (ht : 0 < threshold) :
    prob (fun pt => threshold ≤ f pt) ≤ p / threshold := by
  rw [le_div_iff₀ ht, prob, Finset.expect_mul]
  apply le_trans _ hp
  apply Finset.expect_le_expect
  intro pt _
  split
  · rename_i he
    simpa using he
  · simpa using hf pt

theorem markov_half (f : α → ℝ) (hf : ∀ pt, 0 ≤ f pt) (hp : (𝔼 pt, f pt) ≤ p) :
    prob (fun pt => (1 : ℝ) / 2 ≤ f pt) ≤ 2 * p := by
  exact (markov f hf hp (by norm_num : (0 : ℝ) < 1 / 2)).trans_eq (by ring)

theorem block_markov (rows : Finset β) (hr : rows.Nonempty) (fails : α → β → Prop)
    (hmean : (𝔼 row ∈ rows, prob (fun pt => fails pt row)) ≤ p) :
    prob (fun pt => rows.card ≤ 2 * (rows.filter (fails pt)).card) ≤ 2 * p := by
  let rate := fun pt => 𝔼 row ∈ rows, if fails pt row then (1 : ℝ) else 0
  have hn : ∀ pt, 0 ≤ rate pt := by
    intro pt
    exact Finset.expect_nonneg (fun _ _ => by split <;> norm_num)
  have havg : (𝔼 pt, rate pt) ≤ p := by
    unfold rate
    rw [Finset.expect_comm]
    exact hmean
  refine le_trans (prob_mono ?_) (markov_half rate hn havg)
  intro pt hp
  have hc : (0 : ℝ) < rows.card := by exact_mod_cast Finset.card_pos.mpr hr
  unfold rate
  rw [expect_event, div_le_div_iff₀ (by norm_num) hc, one_mul, mul_comm]
  exact_mod_cast hp

theorem per_row_markov (rows : Finset β) (hr : rows.Nonempty) (fails : α → β → Prop)
    (hrow : ∀ row ∈ rows, prob (fun pt => fails pt row) ≤ p) :
    prob (fun pt => rows.card ≤ 2 * (rows.filter (fails pt)).card) ≤ 2 * p :=
  block_markov rows hr fails (Finset.expect_le hr hrow)

theorem marked_failure (bad priorBad testBad : α → Prop) (chargeBad : ℕ → α → Prop)
    (himp : ∀ pt, bad pt → priorBad pt ∨ testBad pt ∨ ∃ i < j, chargeBad i pt)
    (htest : prob testBad ≤ ε) (hcharge : ∀ i < j, prob (chargeBad i) ≤ ε) :
    prob bad ≤ prob priorBad + (j + 1 : ℕ) * ε := by
  have hunion := prob_any (Finset.range j) chargeBad (fun i hi => hcharge i (Finset.mem_range.mp hi))
  simp only [Finset.mem_range, Finset.card_range] at hunion
  refine (prob_mono himp).trans ((prob_union _ _).trans ?_)
  have hb := prob_union testBad (fun pt => ∃ i < j, chargeBad i pt)
  push_cast
  linarith

theorem failure_recursion (fail : ℕ → ℕ → ℝ) (he : 0 ≤ ε)
    (hzero : ∀ d ≤ J + 1, fail 0 d = 0)
    (hstep : ∀ j d, d + j ≤ J → fail (j + 1) d ≤ 2 * (fail j (d + 1) + (J + 1 : ℕ) * ε))
    (hd : d + j ≤ J + 1) : fail j d ≤ 4 ^ j * (J + 1 : ℕ) * ε := by
  induction j generalizing d with
  | zero => rw [hzero d (by omega)]; positivity
  | succ j ih =>
    have hp := ih (d := d + 1) (by omega)
    have hg : (J + 1 : ℕ) * ε ≤ (4 : ℝ) ^ j * (J + 1 : ℕ) * ε := by
      rw [mul_assoc]
      exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
    apply (hstep j d (by omega)).trans
    rw [pow_succ]
    linarith

theorem final_exclusion (clue priorBad : α → Prop) (energyBad : ℕ → α → Prop)
    (himp : ∀ pt, clue pt → priorBad pt ∨ ∃ i < J, energyBad i pt)
    (hprior : prob priorBad ≤ 4 ^ (J + 1) * (J + 1 : ℕ) * ε)
    (henergy : ∀ i < J, prob (energyBad i) ≤ ε) :
    prob clue ≤ (4 ^ (J + 1) * (J + 1 : ℕ) + J : ℝ) * ε := by
  have hu := prob_any (Finset.range J) energyBad (fun i hi => henergy i (Finset.mem_range.mp hi))
  simp only [Finset.mem_range, Finset.card_range] at hu
  refine (prob_mono himp).trans ((prob_union _ _).trans ?_)
  rw [add_mul]
  exact add_le_add hprior hu

end BlockSampling

namespace BlockSchedule
open BlockSampling

variable (B : BlockSchedule) {i j d : ℕ} {p cap threshold ε : ℝ}

theorem charge_probability (margin : PoolOrder U → B.Noise → Finset ℕ → ℝ)
    (hcap : 0 ≤ cap) (ht : 0 < threshold)
    (hn : ∀ pt, 0 ≤ B.charge margin i d pt)
    (hmean : (𝔼 pt, B.charge margin i d pt) ≤ B.c i * cap / (B.H * B.c i + 1 : ℕ)) :
    prob (fun pt => threshold < B.charge margin i d pt) ≤ cap / (B.H * threshold) := by
  have hm := hmean.trans (charge_div_le (B.c i) B.H_pos hcap)
  rw [div_mul_eq_div_div]
  exact (prob_mono (fun _ hp => le_of_lt hp)).trans (markov _ hn hm ht)

theorem prior_shift (x_pos : Fin U.card) (prior : PoolOrder U → B.Noise → Prop) :
    prob (fun pt : PoolOrder U × B.Noise => ¬prior (shiftDelete x_pos pt.1) pt.2) =
      prob (fun pt : PoolOrder U × B.Noise => ¬prior pt.1 pt.2) :=
  prob_reindex (Equiv.prodCongr (shiftDelete x_pos) (Equiv.refl B.Noise)) (fun pt => ¬prior pt.1 pt.2)

theorem block_half (hu : B.m ≤ U.card) (hj : j ≤ B.J)
    (fails : PoolOrder U × B.Noise → Fin U.card → Prop)
    (hrow : ∀ row ∈ B.blockPos U.card j, prob (fun pt => fails pt row) ≤ p) :
    prob (fun pt => B.c j ≤ 2 * ((B.blockPos U.card j).filter (fails pt)).card) ≤ 2 * p := by
  have hc := B.blockPos_card hu hj
  have hr := Finset.card_pos.mp (hc.symm ▸ B.c_pos j : 0 < (B.blockPos U.card j).card)
  have hb := per_row_markov _ hr fails hrow
  rw [hc] at hb
  exact hb

theorem prior_recursion (hu : B.m ≤ U.card) (he : 0 ≤ ε)
    (prior : ℕ → ℕ → PoolOrder U × B.Noise → Prop)
    (fails : ℕ → ℕ → PoolOrder U × B.Noise → Fin U.card → Prop)
    (hzero : ∀ d ≤ B.J + 1, ∀ pt, prior 0 d pt)
    (hhalf : ∀ j d, d + j ≤ B.J → ∀ pt, ¬prior (j + 1) d pt →
      B.c j ≤ 2 * ((B.blockPos U.card j).filter (fails j d pt)).card)
    (hrow : ∀ j d, d + j ≤ B.J → ∀ row ∈ B.blockPos U.card j,
      prob (fun pt => fails j d pt row) ≤ prob (fun pt => ¬prior j (d + 1) pt) + (j + 1 : ℕ) * ε)
    (hd : d + j ≤ B.J + 1) :
    prob (fun pt => ¬prior j d pt) ≤ 4 ^ j * (B.J + 1 : ℕ) * ε := by
  apply failure_recursion (fun j d => prob (fun pt => ¬prior j d pt)) he _ _ hd
  · intro depth hdepth
    simp [prob, hzero depth hdepth]
  · intro stage depth hsd
    have hs : stage ≤ B.J := by omega
    refine (prob_mono (hhalf stage depth hsd)).trans (B.block_half hu hs (fails stage depth) ?_)
    intro row hr
    apply (hrow stage depth hsd row hr).trans
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) he)

theorem prefix_fraction (hu : B.m ≤ U.card) (P : Finset ℕ → Prop) [DecidablePred P] :
    ((Finset.univ.filter (fun pt : PoolOrder U × B.Noise => P (sliceSet pt.1 0 B.s_total))).card : ℝ) /
        Fintype.card (PoolOrder U × B.Noise) =
      (((U.powersetCard B.s_total).filter P).card : ℝ) / (U.powersetCard B.s_total).card := by
  rw [← prob_card, prefix_marginal B (B.s_le_m.trans hu)]

theorem internal_containing (π : PoolOrder U) (h : B.Noise) (hu : B.m ≤ U.card)
    (hj : j ≤ B.J) (hd : d ≤ B.J + 1) (marked : Finset ℕ) :
    prob (fun σ : Internal U.card (B.l_pos j) (B.endPt h j d) =>
      marked ⊆ B.S_set (reorder (inside σ) π) j) ≤ ((2 : ℝ)⁻¹) ^ marked.card := by
  have hh := B.S_half_A π h hu hj hd
  rw [B.S_card π hu] at hh
  have hb := containing_bound (B.A_set π h j d) marked hh
  rw [← expect_event, ← B.internal_S π h hu hj hd] at hb
  refine le_trans (le_of_eq ?_) hb
  apply Finset.expect_congr rfl
  intro σ _
  by_cases hm : marked ⊆ B.S_set (reorder (inside σ) π) j <;> simp [hm]

def sameBackground (π π' : PoolOrder U) (h : B.Noise) (j d : ℕ) :=
  B.A_set π h j d = B.A_set π' h j d ∧
    ∀ pos, pos ∉ slicePos U.card (B.l_pos j) (B.endPt h j d) → elem π pos = elem π' pos

theorem background_invariant (π ref : PoolOrder U) (h : B.Noise) {σ : Equiv.Perm (Fin U.card)}
    (hs : Supported σ (B.l_pos j) (B.endPt h j d)) :
    B.sameBackground (reorder σ π) ref h j d ↔ B.sameBackground π ref h j d := by
  unfold sameBackground A_set
  rw [hs.cover π le_rfl le_rfl]
  apply and_congr_right
  intro _
  exact forall_congr' fun pos => imp_congr_right fun hp => by rw [elem_reorder, hs pos hp]

theorem conditional_S (ref : PoolOrder U) (h : B.Noise) (hu : B.m ≤ U.card)
    (hj : j ≤ B.J) (hd : d ≤ B.J + 1) (P : Finset ℕ → Prop) [DecidablePred P] :
    prob (fun π => B.sameBackground π ref h j d ∧ P (B.S_set π j)) =
      prob (fun π => B.sameBackground π ref h j d) *
        ((((B.A_set ref h j d).powersetCard (B.s_total - B.l_pos j)).filter P).card : ℝ) /
        ((B.A_set ref h j d).powersetCard (B.s_total - B.l_pos j)).card := by
  let test := fun π sel => if B.sameBackground π ref h j d ∧ P sel then (1 : ℝ) else 0
  have hinv : ∀ π σ, Supported σ (B.l_pos j) (B.endPt h j d) → ∀ sel,
      test (reorder σ π) sel = test π sel := by
    intro π σ hs sel
    simp only [test, B.background_invariant π ref h hs]
  have heq : prob (fun π => B.sameBackground π ref h j d ∧ P (B.S_set π j)) =
      𝔼 π, test π (B.S_set π j) := by
    apply Finset.expect_congr rfl
    intro π _
    by_cases he : B.sameBackground π ref h j d ∧ P (B.S_set π j) <;> simp [test, he]
  rw [heq, B.sampling_law h hu hj hd test hinv, mul_div_assoc, prob, Finset.expect_mul]
  apply Finset.expect_congr rfl
  intro π _
  by_cases hb : B.sameBackground π ref h j d
  · simp only [test, hb, true_and, ↓reduceIte, one_mul, hb.1]
    exact expect_event _ P
  · simp [test, hb]

end BlockSchedule

end
end Conjectures.Erdos.P1101
