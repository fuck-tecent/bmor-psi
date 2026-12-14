import Conjectures.Erdos.P838.Profiles
import Conjectures.Erdos.P838.BandSplice

/- One contraction step. The mesh width and the number of iterations will
be fixed before the ambient cardinality tends to infinity. -/
noncomputable section
open Finset Filter
open scoped Classical Topology
namespace Erdos838
namespace Contract

variable {P T A B : Finset Pt} {s M : ℝ} {K J : ℕ}

def rooted (start cap : Bool) (P : Finset Pt) (a : Pt) :=
  if start then rootStarts cap P a else rootEnds cap P a

def load (start cap : Bool) (P : Finset Pt) (a : Pt) :=
  lnN (rooted start cap P a).card

lemma rooted_nonempty (start cap : Bool) {a : Pt} (ha : a ∈ P) :
    (rooted start cap P a).Nonempty := by
  cases start
  · exact rootEnds_nonempty cap ha
  · exact rootStarts_nonempty cap ha

lemma load_le (start cap : Bool) (P : Finset Pt) (a : Pt) :
    load start cap P a ≤ lnN (prodCount P) := by
  apply le_trans _ (chain_log_le cap P)
  apply lnN_mono
  apply card_le_card
  cases start <;> exact filter_subset _ _

lemma exists_root (start cap : Bool) (hs : T ⊆ A) {C : Finset Pt} (hc : C ∈ chains cap T) :
    ∃ a ∈ T, C ∈ rooted start cap A a := by
  have h := chains_mono cap hs hc
  obtain ⟨hsub,hn,_⟩ := mem_filter.mp hc
  cases start
  · obtain ⟨a,ha,hm⟩ := C.exists_max_image x hn
    exact ⟨a,mem_powerset.mp hsub ha,mem_filter.mpr ⟨h,ha,hm⟩⟩
  · obtain ⟨a,ha,hm⟩ := C.exists_min_image x hn
    exact ⟨a,mem_powerset.mp hsub ha,mem_filter.mpr ⟨h,ha,hm⟩⟩

lemma log_count (start cap : Bool) (hs : T ⊆ A) (hne : T.Nonempty)
    (h : ∀ a ∈ T, load start cap A a ≤ M) :
    lnN (chains cap T).card ≤ lnN T.card + M := by
  obtain ⟨a,ha,hm⟩ := T.exists_max_image (fun p => (rooted start cap A p).card) hne
  have hm' : (chains cap T).card ≤ T.card * (rooted start cap A a).card := by
    have he : chains cap T ⊆ T.biUnion (rooted start cap A) :=
      fun _ hc => mem_biUnion.mpr (exists_root start cap hs hc)
    refine ((card_le_card he).trans card_biUnion_le).trans ((sum_le_sum hm).trans ?_)
    simp
  have hi := lnN_mono hm'
  rw [lnN_mul (card_pos.mpr hne) (card_pos.mpr (rooted_nonempty start cap (hs ha)))] at hi
  exact hi.trans (add_le_add_right (h a ha) _)

lemma group_roots (start : Bool) (hA : A.Nonempty)
    (hb : lnN (prodCount A) ≤ J)
    (h : ∀ a ∈ A, load start true A a + load start false A a ≤ M) :
    ∃ T ⊆ A, A.card ≤ (J+1) * T.card ∧
      lnN (prodCount T) ≤ M + 1 + 2*lnN T.card := by
  let F : Pt → Fin (J+1) := fun a =>
    ⟨min J ⌊load start true A a⌋₊,Nat.lt_succ_of_le (min_le_left _ _)⟩
  obtain ⟨T,hT,hc,he⟩ := large_fiber A F
  rw [Fintype.card_fin] at hc
  have hn : T.Nonempty := card_pos.mp (Nat.pos_of_mul_pos_left ((card_pos.mpr hA).trans_le hc))
  obtain ⟨p,hp⟩ := (show T.Nonempty from hn)
  have hF (a : Pt) : (F a).val = ⌊load start true A a⌋₊ :=
    min_eq_right (Nat.floor_le_of_le (by exact hb.trans' (load_le _ _ _ _)))
  let u : ℝ := ⌊load start true A p⌋₊
  have hfloor (a : Pt) (ha : a ∈ T) : (⌊load start true A a⌋₊ : ℝ) = u := by
    unfold u
    exact_mod_cast (hF a).symm.trans ((congrArg Fin.val (he a ha p hp)).trans (hF p))
  have h1 : lnN (chains true T).card ≤ lnN T.card + (u+1) := by
    apply log_count start true hT hn
    intro a ha
    rw [←hfloor a ha]
    exact (Nat.lt_floor_add_one _).le
  have h2 : lnN (chains false T).card ≤ lnN T.card + (M-u) := by
    apply log_count start false hT hn
    intro a ha
    have hz : 0 ≤ load start true A a := lnN_nonneg _
    linarith [Nat.floor_le hz,hfloor a ha,h a (hT ha)]
  refine ⟨T,hT,hc,?_⟩
  rw [chain_logs hn]
  linarith

lemma split (h : Regular T) (hn : 2 ≤ T.card) :
    ∃ A ⊆ T, ∃ B ⊆ T, T.card ≤ 3 * A.card ∧ T.card ≤ 3 * B.card ∧
      ∀ a ∈ A, ∀ b ∈ B, x a < x b := by
  obtain ⟨A,hA,hc⟩ := exists_subset_card_eq (show T.card / 2 ≤ T.card from Nat.div_le_self _ _)
  let k := T.card / 2
  obtain ⟨D,hD,hmax⟩ := ((T.powersetCard k).exists_min_image (fun D => ∑ a ∈ D, x a)
    ⟨A,mem_powersetCard.mpr ⟨hA,hc⟩⟩)
  obtain ⟨hd,he⟩ := mem_powersetCard.mp hD
  refine ⟨D,hd,T \ D,sdiff_subset,?_,?_,?_⟩
  · unfold k at he
    omega
  · rw [card_sdiff_of_subset hd]
    unfold k at he
    omega
  intro a ha b hb
  obtain ⟨hbt,hbd⟩ := mem_sdiff.mp hb
  have hne : a ≠ b := fun e => hbd (e ▸ ha)
  have hbin : b ∉ D.erase a := fun h => hbd (mem_of_mem_erase h)
  have hnew : insert b (D.erase a) ∈ T.powersetCard k := by
    rw [mem_powersetCard,card_insert_of_notMem hbin,card_erase_of_mem ha]
    have h0 := card_pos.mpr (show D.Nonempty from ⟨a,ha⟩)
    exact ⟨insert_subset hbt ((erase_subset _ _).trans hd), by omega⟩
  have hi := hmax _ hnew
  rw [sum_insert hbin] at hi
  have hp := add_sum_erase D x ha
  exact lt_of_le_of_ne (by linarith) (fun e => hne (h.inj (hd ha) hbt e))

def Splice : Prop :=
  ∀ (P A B : Finset Pt) (s : ℝ), Regular P → A ⊆ P → B ⊆ P →
    (∀ a ∈ A, ∀ b ∈ B, x a < x b) →
    (∀ cap : Bool, ∀ a ∈ A, ∀ b ∈ B, gap cap P a b ≤ s) →
    ∀ p ∈ A, ∀ q ∈ B,
    load true true A p + load true false A p + load false true B q + load false false B q ≤
      lnN (numConvex P) + lnN (prodCount P) + 2*s

def factor (K J : ℕ) := (J+1)^(2*K) * 3 * (J+1)

lemma factor_pos (K J : ℕ) : 0 < factor K J := by unfold factor; positivity

lemma shrink (hsplice : Splice) (hP : Regular P)
    (hs : 0 < s) (hu : lnN (prodCount P) ≤ s*K) (hj : 2 * lnN (prodCount P) ≤ J)
    (hsize : factor K J < P.card) :
    ∃ W ⊆ P, P.card ≤ factor K J * W.card ∧
      lnN (prodCount W) ≤ (lnN (numConvex P) + lnN (prodCount P))/2 + s + 1 + 2*lnN W.card := by
  obtain ⟨T,ht,hc,hg⟩ := Profiles.select (J := J) hP hs hu (Nat.floor_le_of_le hj)
  have h2 : 2 ≤ T.card := by
    by_contra! h
    have he := Nat.mul_le_mul_left ((J+1)^(2*K)) (show T.card ≤ 1 by omega)
    have hh : (J+1)^(2*K) ≤ factor K J := by
      unfold factor
      nlinarith [Nat.zero_le ((J+1)^(2*K)*3*J)]
    omega
  obtain ⟨A,ha,B,hb,hsA,hsB,hsep⟩ := split (hP.mono ht) h2
  have hnA : A.Nonempty := card_pos.mp (by omega)
  have hnB : B.Nonempty := card_pos.mp (by omega)
  let C := (lnN (numConvex P) + lnN (prodCount P))/2 + s
  have alt : (∀ p ∈ A, load true true A p + load true false A p ≤ C) ∨
      (∀ q ∈ B, load false true B q + load false false B q ≤ C) := by
    by_contra! h
    obtain ⟨⟨p,hp,hp'⟩,q,hq,hq'⟩ := h
    have hi := hsplice P A B s hP (ha.trans ht) (hb.trans ht) hsep
      (fun cap a h1 b h2 => hg cap a (ha h1) b (hb h2) (hsep a h1 b h2)) p hp q hq
    unfold C at hp' hq'
    linarith
  have finish (Y : Finset Pt) (hy : Y ⊆ T) (hsY : T.card ≤ 3 * Y.card)
      (hne : Y.Nonempty) (start : Bool)
      (h : ∀ p ∈ Y, load start true Y p + load start false Y p ≤ C) :
      ∃ W ⊆ P, P.card ≤ factor K J * W.card ∧ lnN (prodCount W) ≤ C + 1 + 2*lnN W.card := by
    have hj' := lnN_mono (prodCount_mono (hy.trans ht))
    obtain ⟨W,hw,hwc,he⟩ := group_roots (J := J) start hne
      (by linarith [lnN_nonneg (prodCount P)]) h
    refine ⟨W,hw.trans (hy.trans ht),hc.trans ?_,he⟩
    rw [factor, Nat.mul_assoc, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (hsY.trans (Nat.mul_le_mul_left 3 hwc))
  exact alt.elim (finish A ha hsA hnA true) (finish B hb hsB hnB false)

end Contract
end Erdos838
