import Conjectures.ArxivProblems.DeanGeneral.Reduction
import Conjectures.ArxivProblems.DeanGeneral.ThreeCycle

/- Open Math Agents #213188, PhantasticUniverse and Ali Uyar, Apache 2.0.
   Use the modulus three theorem on a maximum cut. -/
/-! A maximum cut retains at least half the edges incident to each vertex. -/

namespace DeanSix
open SimpleGraph Finset
variable {V : Type} [Fintype V] [DecidableEq V]

def cut (G : SimpleGraph V) (c : V → Bool) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ c x ≠ c y
  symm := ⟨fun _ _ h => ⟨h.1.symm, Ne.symm h.2⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

instance (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Bool) :
    DecidableRel (cut G c).Adj := fun x y => inferInstanceAs (Decidable (G.Adj x y ∧ c x ≠ c y))

def entry (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) : ℕ :=
  if G.Adj x y then 1 else 0

omit [DecidableEq V] in
lemma row_sum (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    ∑ y, entry G v y = G.degree v := by
  simp only [entry, Finset.sum_boole, ← G.card_neighborFinset_eq_degree]
  apply congrArg Finset.card
  ext y
  simp

def score (G : SimpleGraph V) [DecidableRel G.Adj] := ∑ x, ∑ y, entry G x y

lemma score_split (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    score G = (∑ x ∈ univ.erase v, ∑ y ∈ univ.erase v, entry G x y) + 2 * G.degree v := by
  have split (f : V → ℕ) : ∑ x, f x = (∑ x ∈ univ.erase v, f x) + f v :=
    (Finset.sum_erase_add _ _ (mem_univ v)).symm
  have column : (∑ x ∈ univ.erase v, entry G x v) = G.degree v := by
    have h := split (fun x => entry G v x)
    rw [row_sum] at h
    have diag : entry G v v = 0 := by simp [entry]
    rw [diag, Nat.add_zero] at h
    rw [h]
    apply sum_congr rfl
    intro x _
    by_cases hx : G.Adj x v
    · simp [entry, hx, hx.symm]
    · have hv : ¬ G.Adj v x := fun e => hx e.symm
      simp [entry, hx, hv]
  unfold score
  rw [split, row_sum]
  conv_lhs => enter [1, 2, x]; rw [split]
  rw [Finset.sum_add_distrib, column]
  omega

lemma max_cut (G : SimpleGraph V) [DecidableRel G.Adj] (hG : 6 ≤ G.minDegree) :
    ∃ c : V → Bool, ∀ v, 3 ≤ (cut G c).degree v := by
  classical
  obtain ⟨c, _, hmax⟩ := univ.exists_max_image (fun c : V → Bool => score (cut G c))
    univ_nonempty
  refine ⟨c, fun v => ?_⟩
  let d : V → Bool := Function.update c v (!c v)
  have hm := hmax d (mem_univ d)
  rw [score_split _ v, score_split _ v] at hm
  have same : (∑ x ∈ univ.erase v, ∑ y ∈ univ.erase v, entry (cut G d) x y) =
      ∑ x ∈ univ.erase v, ∑ y ∈ univ.erase v, entry (cut G c) x y := by
    apply sum_congr rfl
    intro x hx
    apply sum_congr rfl
    intro y hy
    by_cases ha : G.Adj x y <;> by_cases he : c x = c y <;>
      simp [entry, cut, d, ha, he, Function.update_of_ne (mem_erase.mp hx).1,
        Function.update_of_ne (mem_erase.mp hy).1]
  rw [same] at hm
  have partition : (cut G d).degree v + (cut G c).degree v = G.degree v := by
    rw [← row_sum, ← row_sum, ← row_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro y _
    by_cases hyv : y = v
    · subst y
      simp [entry]
    · by_cases h : G.Adj v y <;> cases hv : c v <;> cases hy : c y <;>
        simp [entry, cut, d, h, hv, hy, Function.update_of_ne hyv]
  have hd := hG.trans (G.minDegree_le_degree v)
  omega

omit [Fintype V] [DecidableEq V] in
lemma parity (G : SimpleGraph V) (c : V → Bool) {x y : V} (w : (cut G c).Walk x y) :
    w.length % 2 = 0 ↔ c x = c y := by
  induction w with
  | nil => simp
  | @cons x z y h w ih =>
    have hx : c x ≠ c z := h.2
    rw [Walk.length_cons]
    cases h1 : c x <;> cases h2 : c z <;> cases h3 : c y <;>
      simp_all <;> omega

end DeanSix

theorem deanSix : OMA.R_Arxiv_2605_02731_dean_conjecture_R1_H3_R1.H1 := by
  intro V _ _ G _ hconn hdeg
  obtain ⟨c, hc⟩ := DeanSix.max_cut G hdeg
  have : Nonempty V := hconn.nonempty
  have hmin : 3 ≤ (DeanSix.cut G c).minDegree :=
    (DeanSix.cut G c).le_minDegree_of_forall_le_degree 3 hc
  obtain ⟨_, ⟨v, w, hw, rfl⟩, h3⟩ := deanThree (DeanSix.cut G c) hmin
  have h2 := (DeanSix.parity G c w).2 rfl
  have leG : DeanSix.cut G c ≤ G := fun _ _ h => h.1
  refine ⟨w.length, ⟨v, w.mapLe leG, hw.map Function.injective_id, by simp⟩, ?_⟩
  omega
