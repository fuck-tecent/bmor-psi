import Conjectures.Erdos.P838.BandCounts
import Conjectures.Erdos.P838.Scale

/- A finite encoding of the two rectangular paths from Section 2 of
Howe, Huffman, Kohlmeyer and Kruer. A component of the encoding is
the largest opposite rank at an event above a horizontal threshold. -/
noncomputable section
open Finset Filter
open scoped Classical Topology
namespace Erdos838

lemma large_fiber {α β : Type} [Fintype β] [Nonempty β] (S : Finset α) (F : α → β) :
    ∃ T ⊆ S, S.card ≤ Fintype.card β * T.card ∧ ∀ a ∈ T, ∀ b ∈ T, F a = F b := by
  obtain ⟨y,_,hm⟩ := (univ : Finset β).exists_max_image
    (fun t => (S.filter (fun a => F a = t)).card) univ_nonempty
  refine ⟨S.filter (fun a => F a = y),filter_subset _ _,?_,?_⟩
  · have he := sum_card_fiberwise_eq_card_filter S (univ : Finset β) F
    rw [filter_true_of_mem (by simp)] at he
    rw [← he]
    refine (sum_le_sum hm).trans ?_
    simp
  · intro a ha b hb
    exact (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm

lemma chain_logs {P : Finset Pt} (hP : P.Nonempty) :
    lnN (prodCount P) = lnN (chains true P).card + lnN (chains false P).card :=
  lnN_mul (chains_pos true hP) (chains_pos false hP)

lemma chain_log_le (cap : Bool) (P : Finset Pt) :
    lnN (chains cap P).card ≤ lnN (prodCount P) := by
  rcases P.eq_empty_or_nonempty with e|h
  · subst P
    have h0 (b : Bool) : chains b ∅ = ∅ := by ext A; simp [chains]; aesop
    simp [prodCount,h0]
  rw [chain_logs h]
  cases cap
  · exact le_add_of_nonneg_left (lnN_nonneg _)
  · exact le_add_of_nonneg_right (lnN_nonneg _)

lemma endLog_bound (cap : Bool) {P : Finset Pt} {v : Pt} (hv : v ∈ P) (t : ℝ) :
    endLog cap P v t ≤ lnN (prodCount P) :=
  (endLog_le cap hv t).trans (chain_log_le _ _)

namespace Profiles

def events (cap : Bool) (P : Finset Pt) : Finset ℝ :=
  (P ×ˢ P).image (fun z => time cap z.1 z.2)

def snaps (cap : Bool) (P : Finset Pt) (v : Pt) (c : ℝ) : Finset ℝ :=
  (events cap P).filter fun t => c ≤ endLog cap P v t

def heightBin (cap : Bool) (P : Finset Pt) (v : Pt) (t : ℝ) : ℕ :=
  ⌊2 * endLog (!cap) P v (-t)⌋₊

def entry (cap : Bool) (P : Finset Pt) (v : Pt) (c : ℝ) : ℕ :=
  (snaps cap P v c).sup (heightBin cap P v)

variable {P : Finset Pt} {a b : Pt} {K J : ℕ} {s t c : ℝ}

lemma entry_le (cap : Bool) (hv : a ∈ P) (c : ℝ) :
    entry cap P a c ≤ ⌊2 * lnN (prodCount P)⌋₊ := by
  apply Finset.sup_le
  intro t _
  exact Nat.floor_mono (mul_le_mul_of_nonneg_left (endLog_bound _ hv _) (by norm_num))

lemma before (cap : Bool) (hv : a ∈ P) (hl : endLog cap P a t < c) :
    entry cap P a c ≤ heightBin cap P a t := by
  apply Finset.sup_le
  intro u hu
  have hh := (mem_filter.mp hu).2
  have htu : t ≤ u := le_of_not_gt fun he => (not_le_of_gt hl)
    (hh.trans (endLog_mono cap hv he.le))
  exact Nat.floor_mono (mul_le_mul_of_nonneg_left
    (endLog_mono (!cap) hv (neg_le_neg htu)) (by norm_num))

lemma after (cap : Bool) (ha : a ∈ P) (hb : b ∈ P)
    (hl : c ≤ endLog cap P b (time cap a b)) :
    heightBin cap P b (time cap a b) ≤ entry cap P b c :=
  Finset.le_sup (f := heightBin cap P b) (mem_filter.mpr
    ⟨mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,rfl⟩,hl⟩ :
      time cap a b ∈ snaps cap P b c)

lemma heightBin_lt (cap : Bool) (hP : Regular P) (ha : a ∈ P) (hb : b ∈ P)
    (hab : x a < x b) :
    heightBin cap P a (time cap a b) < heightBin cap P b (time cap a b) := by
  have he : time (!cap) a b = -time cap a b := by cases cap <;> simp [time]
  have h := gap_ge_log_two (cap := !cap) hP ha hb hab
  rw [gap,he] at h
  unfold heightBin
  have ha0 := endLog_nonneg (!cap) ha (-time cap a b)
  refine Nat.succ_le_iff.mp ((Nat.le_floor ?_))
  rw [Nat.cast_succ]
  linarith [Nat.floor_le (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) ha0),Real.log_two_gt_d9]

def code (P : Finset Pt) (K J : ℕ) (s : ℝ) (a : Pt) :
    Bool × Fin K → Fin (J+1) :=
  fun u => ⟨min J (entry u.1 P a (s * ((u.2.val : ℝ)+1))), Nat.lt_succ_of_le (min_le_left _ _)⟩

lemma code_gap (cap : Bool) (hP : Regular P) (ha : a ∈ P) (hb : b ∈ P)
    (hab : x a < x b) (hs : 0 < s) (hu : lnN (prodCount P) ≤ s * K)
    (hj : ⌊2 * lnN (prodCount P)⌋₊ ≤ J) (hc : code P K J s a = code P K J s b) :
    gap cap P a b ≤ s := by
  let t := time cap a b
  let w := endLog cap P a t
  have hw : 0 ≤ w := endLog_nonneg cap ha t
  by_contra! h
  change s < endLog cap P b t - w at h
  let i := ⌊w/s⌋₊
  have hi : (i : ℝ) * s ≤ w := (le_div_iff₀ hs).mp (Nat.floor_le (div_nonneg hw hs.le))
  have hi' : i < K := by
    apply (Nat.cast_lt (α := ℝ)).mp
    apply (mul_lt_mul_iff_of_pos_right hs).mp
    linarith [endLog_bound cap hb t]
  let c := s * ((i : ℝ)+1)
  have hl : w < c := by
    unfold c
    rw [mul_comm]
    exact (div_lt_iff₀ hs).mp (Nat.lt_floor_add_one (w/s))
  have hm : c ≤ endLog cap P b t := by unfold c; nlinarith
  have hc' := congrArg Fin.val (congrFun hc (cap,⟨i,hi'⟩))
  change min J (entry cap P a c) = min J (entry cap P b c) at hc'
  rw [min_eq_right ((entry_le cap ha c).trans hj),
      min_eq_right ((entry_le cap hb c).trans hj)] at hc'
  have hp : entry cap P a c ≤ heightBin cap P a t := before cap ha hl
  have hq : heightBin cap P b t ≤ entry cap P b c := after cap ha hb hm
  exact (heightBin_lt cap hP ha hb hab).not_ge (hq.trans (hc' ▸ hp))

theorem select (hP : Regular P) (hs : 0 < s) (hu : lnN (prodCount P) ≤ s * K)
    (hj : ⌊2 * lnN (prodCount P)⌋₊ ≤ J) :
    ∃ T ⊆ P, P.card ≤ (J+1)^(2*K) * T.card ∧
      ∀ cap : Bool, ∀ a ∈ T, ∀ b ∈ T, x a < x b → gap cap P a b ≤ s := by
  obtain ⟨T,ht,hc,he⟩ := large_fiber P (code P K J s)
  simp only [Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at hc
  exact ⟨T,ht,hc,fun cap a ha b hb hab => code_gap cap hP (ht ha) (ht hb) hab hs hu hj
    (he a ha b hb)⟩

end Profiles
end Erdos838
