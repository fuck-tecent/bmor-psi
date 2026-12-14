import Conjectures.Erdos.P838.BandSparseBins
import Conjectures.Erdos.P838.BandSparsePotential

noncomputable section
open Finset
open scoped Classical BigOperators
namespace Erdos838

def BandData.reversal {P S : Finset Pt} {step ell w : ℝ} (d : BandData P S step ell w)
    (r : Fin (bandCount P step)) : Pt → Pt → Prop :=
  Poset.reversal (d.rank r) (d.rank (r.val+1))

def BandData.bandPair {P S : Finset Pt} {step ell w : ℝ} (d : BandData P S step ell w)
    (r : Fin (bandCount P step)) (a b : Pt) : Prop :=
  d.reversal r a b ∨ d.reversal r b a

def BandData.potential {P S : Finset Pt} {step ell w : ℝ} (d : BandData P S step ell w)
    (s : Finset Pt) : ℕ :=
  Poset.bandPotential s univ d.bandPair

theorem BandData.potential_mono {P S s t : Finset Pt} {step ell w : ℝ} (d : BandData P S step ell w)
    (hst : s ⊆ t) : d.potential s ≤ d.potential t :=
  Poset.bandPotential_mono hst univ d.bandPair

theorem BandData.bandPair_symm {P S : Finset Pt} {step ell w : ℝ} (d : BandData P S step ell w)
    (r : Fin (bandCount P step)) {a b : Pt} (h : d.bandPair r a b) : d.bandPair r b a :=
  h.symm

theorem BandData.bandPair_event_iff {P S : Finset Pt} {step ell w : ℝ} (d : BandData P S step ell w)
    (r : Fin (bandCount P step)) {a b : Pt} (ha : a ∈ S) (hb : b ∈ S) (hab : x a < x b) :
    d.bandPair r a b ↔ OnBand P (breakAt P step r) (breakAt P step (r.val+1)) a b := by
  have hi := d.event_iff_ranks r.isLt ha hb hab
  refine ⟨fun h => ?_, fun h => Or.inl (hi.mp h)⟩
  rcases h with h | h
  · exact hi.mpr h
  · have h₁ := (d.rank_rev_iff r.isLt.le ha hb hab).mp h.1
    have h₂ := (d.rank_forward_iff r.isLt ha hb hab).mp h.2
    exact (h₁.not_ge ((breakAt_mono P d.step_pos.le (Nat.le_succ r.val)).trans h₂)).elim

theorem BandData.unique_bandPair {P S : Finset Pt} {step ell w : ℝ} (d : BandData P S step ell w)
    {a b : Pt} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) :
    ∃! r : Fin (bandCount P step), d.bandPair r a b := by
  have H : ∀ (a b : Pt), a ∈ S → b ∈ S → x a < x b →
      ∃! r : Fin (bandCount P step), d.bandPair r a b := by
    intro a b ha hb hab
    obtain ⟨r,hr,hu⟩ := d.unique_band ha hb hab
    refine ⟨⟨r,hr.1⟩, (d.bandPair_event_iff _ ha hb hab).mpr hr.2, fun t ht => ?_⟩
    exact Fin.ext (hu t.val ⟨t.isLt,(d.bandPair_event_iff t ha hb hab).mp ht⟩)
  rcases lt_trichotomy (x a) (x b) with h | h | h
  · exact H a b ha hb h
  · exact (hab (d.regularS.inj ha hb h)).elim
  · obtain ⟨r,hr,hu⟩ := H b a hb ha h
    exact ⟨r,d.bandPair_symm r hr,fun t ht => hu t (d.bandPair_symm t ht)⟩

theorem BandData.bandPair_unique {P S : Finset Pt} {step ell w : ℝ} (d : BandData P S step ell w)
    {a b : Pt} (ha : a ∈ S) (hb : b ∈ S) {r t : Fin (bandCount P step)}
    (hr : d.bandPair r a b) (ht : d.bandPair t a b) : r = t := by
  have hab : a ≠ b := by
    rintro rfl
    exact hr.elim (fun h => (lt_irrefl _) h.1) (fun h => (lt_irrefl _) h.1)
  obtain ⟨j,_,hj⟩ := d.unique_bandPair ha hb hab
  exact (hj r hr).trans (hj t ht).symm

theorem BandData.sparse_step {P S s : Finset Pt} {step ell w : ℝ}
    (d : BandData P S step ell w) (hs : s ⊆ S) {μ : Pt → ℝ} (hμ : Poset.IsLaw s μ)
    {R : ℕ} (hR : 24 * (bandCount P step + 1) ≤ R) {η : ℝ} (hη : 0 < η)
    (hAtom : ∀ a ∈ s, μ a ≤ 1/4)
    (hSmall : ∀ r, Poset.comparableProb s (d.reversal r) μ ≤ η) :
    ∃ f : Pt → Finset (Fin (bandCount P step + 1) × Fin R),
      (s.image f).card ≤ ((bandCount P step + 1)*R + 1)^2 ∧
      1 / (16 * Real.sqrt η) ≤
        ∑ a ∈ s, μ a * ((d.potential s : ℝ) - d.potential (Poset.profileFiber s f a)) := by
  let q := bandCount P step
  have hR' : 0 < R := by omega
  have hRr : 0 < (R : ℝ) := by exact_mod_cast hR'
  let J := Fin (q+1)
  let bin : J → Pt → ℕ := fun i => rankBin s μ (d.rank i) R
  obtain ⟨f,hf,hProfile⟩ := d.exists_sparse_profile hs hμ hR'
  let Bad := fun a b => ∃ i ∈ (univ : Finset J), a ≠ b ∧ bin i a = bin i b
  have hBad : Poset.pairMass s μ Bad ≤ 1/8 := by
    refine (Poset.pairMass_exists_le hμ (univ : Finset J) _).trans ?_
    have ht : ∀ i : J, Poset.pairMass s μ (fun a b => a ≠ b ∧ bin i a = bin i b) ≤ 3/R := by
      intro i
      exact pairMass_distinct_rankBin_tie_le hμ ((d.rank_injOn (Nat.le_of_lt_succ i.isLt)).mono hs) hR'
    refine (sum_le_sum (fun i _ => ht i)).trans ?_
    simp only [sum_const,nsmul_eq_mul,card_univ]
    have hH : (24:ℝ)*((q:ℝ)+1) ≤ R := by exact_mod_cast hR
    change (Fintype.card (Fin (q+1)) : ℝ) * (3/R) ≤ 1/8
    rw [Fintype.card_fin, ← mul_div_assoc, div_le_iff₀ hRr]
    push_cast
    linarith
  have hsmall : ∀ (r : Fin q), r ∈ (univ : Finset (Fin q)) → Poset.pairMass s μ (d.bandPair r) ≤ η := by
    intro r _
    exact (Poset.pairMass_comparable (d.reversal r)).trans_le (hSmall r)
  have hUnique : ∀ a ∈ s, ∀ b ∈ s, ∀ (r : Fin q), r ∈ (univ : Finset (Fin q)) →
      ∀ t ∈ (univ : Finset (Fin q)), d.bandPair r a b → d.bandPair t a b → r = t :=
    fun a ha b hb _ _ _ _ hr ht => d.bandPair_unique (hs ha) (hs hb) hr ht
  have hCover : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → ¬Bad a b →
      ∃ r ∈ (univ : Finset (Fin q)), d.bandPair r a b ∧ d.bandPair r b a ∧
        Poset.crossIncident s f (d.bandPair r) a ∧ Poset.crossIncident s f (d.bandPair r) b := by
    intro a ha b hb hab hN
    have hB : ∀ i : J, bin i a ≠ bin i b :=
      fun i h => hN ⟨i, mem_univ _, hab, h⟩
    have hNE : f a ≠ f b := fun h => hB ⟨0, Nat.zero_lt_succ _⟩ ((hProfile a ha b hb).mp h _)
    obtain ⟨r, hr, _⟩ := d.unique_bandPair (hs ha) (hs hb) hab
    have hCross : ∀ i ∈ Poset.profileFiber s f a, ∀ j ∈ Poset.profileFiber s f b, d.bandPair r i j := by
      let i₀ : J := ⟨r.val,Nat.lt_succ_of_lt r.isLt⟩
      let i₁ : J := ⟨r.val+1,Nat.succ_lt_succ r.isLt⟩
      have hCal : ∀ (k : J), ∀ a ∈ s, ∀ b ∈ s, d.rank k a < d.rank k b → bin k a ≤ bin k b :=
        fun k _ ha _ hb h => (Poset.gridBin_monotone R) (Poset.midrank_lt_of_lt hμ ha hb h).le
      have hInv : ∀ (k : J), ∀ a ∈ s, ∀ b ∈ s, bin k a < bin k b → d.rank k a < d.rank k b :=
        fun k _ ha _ hb h =>
          rankBin_order hμ ((d.rank_injOn (Nat.le_of_lt_succ k.isLt)).mono hs) R ha hb h
      intro i hi j hj
      obtain ⟨his, hif⟩ := Poset.mem_profileFiber.mp hi
      obtain ⟨hjs, hjf⟩ := Poset.mem_profileFiber.mp hj
      have hiBin (k : J) : bin k i = bin k a := (hProfile i his a ha).mp hif k
      have hjBin (k : J) : bin k j = bin k b := (hProfile j hjs b hb).mp hjf k
      rcases hr with h | h
      · have h₀ : bin i₀ a < bin i₀ b :=
          lt_of_le_of_ne (hCal i₀ a ha b hb h.1) (hB i₀)
        have h₁ : bin i₁ b < bin i₁ a :=
          lt_of_le_of_ne (hCal i₁ b hb a ha h.2) (hB i₁).symm
        exact Or.inl ⟨hInv i₀ i his j hjs (by rwa [hiBin, hjBin]),
          hInv i₁ j hjs i his (by rwa [hiBin, hjBin])⟩
      · have h₀ : bin i₀ b < bin i₀ a :=
          lt_of_le_of_ne (hCal i₀ b hb a ha h.1) (hB i₀).symm
        have h₁ : bin i₁ a < bin i₁ b :=
          lt_of_le_of_ne (hCal i₁ a ha b hb h.2) (hB i₁)
        exact Or.inr ⟨hInv i₀ j hjs i his (by rwa [hiBin, hjBin]),
          hInv i₁ i his j hjs (by rwa [hiBin, hjBin])⟩
    exact ⟨r, mem_univ _, hr, d.bandPair_symm r hr,
      ⟨b, hb, hNE, hCross⟩, ⟨a,ha,hNE.symm,fun i hi j hj => d.bandPair_symm r (hCross j hj i hi)⟩⟩
  exact ⟨f,hf, Poset.sparse_drop_bound hμ univ d.bandPair f Bad hBad hAtom hη hsmall hUnique hCover⟩

end Erdos838
