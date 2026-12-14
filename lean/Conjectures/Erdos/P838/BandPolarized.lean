import Conjectures.Erdos.P838.BandBits
import Conjectures.Erdos.P838.TreeAverage

noncomputable section
open Finset
open scoped Classical BigOperators
namespace Erdos838

theorem BandData.reversal_onBand {P S : Finset Pt} {step ell w : ℝ} (d : BandData P S step ell w)
    (r : Fin (bandCount P step)) {a b : Pt} (ha : a ∈ S) (hb : b ∈ S)
    (h : d.reversal r a b) :
    OnBand P (breakAt P step r) (breakAt P step (r.val+1)) a b := by
  rcases lt_trichotomy (x a) (x b) with hlt | heq | hgt
  · exact (d.event_iff_ranks r.isLt ha hb hlt).mpr h
  · obtain rfl : a = b := d.regularS.inj ha hb heq
    exact (lt_irrefl _ h.1).elim
  · have h₀ := (d.rank_rev_iff r.isLt.le hb ha hgt).mp h.1
    have h₁ := (d.rank_forward_iff r.isLt hb ha hgt).mp h.2
    exact (h₀.not_ge ((breakAt_mono P d.step_pos.le (Nat.le_succ _)).trans h₁)).elim

theorem BandData.cellOrder_reversal {P S s : Finset Pt} {step ell w : ℝ} (d : BandData P S step ell w)
    (hs : s ⊆ S) {μ : Pt → ℝ} (hμ : Poset.IsLaw s μ) (r : Fin (bandCount P step)) (m : ℕ)
    {a b : Pt} (ha : a ∈ s) (hb : b ∈ s)
    (hc : Poset.cellOrder (Poset.cellAt s μ (d.rank r) (d.rank (r.val+1)) m a)
      (Poset.cellAt s μ (d.rank r) (d.rank (r.val+1)) m b)) :
    d.reversal r a b :=
  ⟨rankBin_order hμ ((d.rank_injOn r.isLt.le).mono hs) m ha hb hc.1,
    rankBin_order hμ ((d.rank_injOn r.isLt).mono hs) m hb ha hc.2⟩

theorem BandData.reversal_at_cut {P S : Finset Pt} {step ell w : ℝ} (d : BandData P S step ell w)
    (r : Fin (bandCount P step)) {a b : Pt} (ha : a ∈ S) (hb : b ∈ S)
    (h : d.reversal r a b) {k : ℕ} (hk : k ≤ bandCount P step) :
    (k ≤ r.val → d.rank k a < d.rank k b) ∧ (r.val < k → d.rank k b < d.rank k a) := by
  have hB := d.reversal_onBand r ha hb h
  have hMono := breakAt_mono P d.step_pos.le
  exact ⟨fun hr => (d.rank_forward_iff hk ha hb hB.1).mpr ((hMono hr).trans hB.2.1),
    fun hr => (d.rank_rev_iff hk ha hb hB.1).mpr (hB.2.2.trans_le (hMono hr))⟩

theorem BandData.bit_polarized {P S : Finset Pt} {step ell w : ℝ} (d : BandData P S step ell w)
    (X : Tree.State) (hs : X.s ⊆ S) (A : Tree.Plan X) (r : Fin (bandCount P step))
    (hA : ∀ a ∈ X.s, ∀ b ∈ X.s, Poset.cellOrder (A.f a) (A.f b) → d.reversal r a b)
    {b : CutBit} (hb : d.isBit b) : A.polarized b.2 := by
  have handle (k : ℕ) (hk : k ≤ bandCount P step)
      (hp : ∀ a ∈ S, ∀ c ∈ S, d.rank k a < d.rank k c → b.2 a ≤ b.2 c) :
      A.polarized b.2 := by
    rcases le_or_gt k r.val with h | h
    · exact Or.inl (fun a ha c hc hh => hp a (hs ha) c (hs hc)
        ((d.reversal_at_cut r (hs ha) (hs hc) (hA a ha c hc hh) hk).1 h))
    · exact Or.inr (fun a ha c hc hh => neg_le_neg (hp c (hs hc) a (hs ha)
        ((d.reversal_at_cut r (hs ha) (hs hc) (hA a ha c hc hh) hk).2 h)))
  rcases hb.2.2 with h | h
  · exact handle b.1 hb.1.le h
  · exact handle (b.1+1) hb.1 h

end Erdos838
