import Conjectures.Cuts.Refute5023cbbf53653f336df83ccd.MajorityTransfer
import Conjectures.Cuts.Refute5023cbbf53653f336df83ccd.SawinCompat


/-!
A finite adapter for the Sawin variant of Erdős 90.  The endpoint below is
conditional only on the displayed numerical statement.  The separate file
SawinTo959.lean supplies that premise using the port of OMA.solution.

Upstream statement references:
https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/90.lean
https://github.com/lefttosolve2/open-math-agents/blob/8afb54f7fbd1707e55a938c10322e1ec0c97665f/proofs/Erdos90.erdos_90.variants.sawin_explicit.lean
-/

noncomputable section
open scoped Classical
open Finset Function P959Vote

namespace P959Sawin

def unordered (U : Finset Plane) := U.sym2.filter (fun q : Sym2 Plane => dist q.out.1 q.out.2 = 1)
def ordered (U : Finset Plane) := U.offDiag.filter (fun p => dist p.1 p.2 = 1)
def counts (n : ℕ) : Set ℕ := {(unordered U).card | (U : Finset Plane) (_ : U.card = n)}
def maxPairs (n : ℕ) := sSup (counts n)
def Sawin : Prop := {n : ℕ | (n : ℝ) ^ (1.014114 : ℝ) ≤ (maxPairs n : ℝ)}.Infinite

/-- Every extremal value is attained by an actual planar set.  The
definition of the supremum, by itself, does not prove this. -/
theorem attained (n : ℕ) : ∃ U : Finset Plane, U.card = n ∧ (unordered U).card = maxPairs n := by
  have inj : Injective (fun i : ℕ => vec (i:ℂ)) := by
    intro i j hij
    have he := congrArg embed hij
    simp only [embed_vec] at he
    exact_mod_cast he
  have hne : (counts n).Nonempty := by
    let U := (range n).image (fun i : ℕ => vec (i:ℂ))
    have hU : U.card = n := by unfold U; rw [card_image_of_injective _ inj,card_range]
    exact ⟨_, U, hU, rfl⟩
  have hb : BddAbove (counts n) := by
    refine ⟨(n+1).choose 2,?_⟩
    rintro _ ⟨U,hU,rfl⟩
    exact (card_filter_le _ _).trans (by rw [card_sym2,hU])
  obtain ⟨U,hU,hu⟩ := Nat.sSup_mem hne hb
  exact ⟨U,hU,hu⟩

def orient (p : Sym2 Plane × Bool) : Plane × Plane :=
  if p.2 then p.1.out else p.1.out.swap

theorem rep (q : Sym2 Plane) : s(q.out.1,q.out.2) = q := Quot.out_eq q

theorem rep_orient (p : Sym2 Plane × Bool) : s((orient p).1,(orient p).2) = p.1 := by
  rcases p with ⟨q,b⟩
  cases b
  · exact Sym2.eq_swap.trans (rep q)
  · exact rep q

theorem rep_mem {U : Finset Plane} {q : Sym2 Plane} (hq : q ∈ unordered U) :
    q.out.1 ∈ U ∧ q.out.2 ∈ U ∧ q.out.1 ≠ q.out.2 ∧ dist q.out.1 q.out.2 = 1 := by
  obtain ⟨hs,hd⟩ := mem_filter.mp hq
  have ha := mem_sym2_iff.mp hs
  have hne : q.out.1 ≠ q.out.2 := by
    intro he
    rw [he,dist_self] at hd
    norm_num at hd
  refine ⟨ha _ ?_,ha _ ?_,hne,hd⟩
  · exact Eq.mp (congrArg (fun a : Sym2 Plane => q.out.1 ∈ a) (rep q)) (Sym2.mem_iff.mpr (Or.inl rfl))
  · exact Eq.mp (congrArg (fun a : Sym2 Plane => q.out.2 ∈ a) (rep q)) (Sym2.mem_iff.mpr (Or.inr rfl))

theorem twice (U : Finset Plane) : 2 * (unordered U).card = (ordered U).card := by
  have hcard : ((unordered U) ×ˢ (univ : Finset Bool)).card = 2 * (unordered U).card := by
    simp [mul_comm]
  rw [← hcard]
  apply card_bij (fun p _ => orient p)
  · rintro ⟨q,b⟩ hp
    have hq : q ∈ unordered U := (mem_product.mp hp).1
    obtain ⟨ha,hb,hn,hd⟩ := rep_mem hq
    cases b
    · exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨hb,ha,hn.symm⟩,(dist_comm _ _).trans hd⟩
    · exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨ha,hb,hn⟩,hd⟩
  · rintro ⟨q,b⟩ hp ⟨r,c⟩ _ he
    have hq : q ∈ unordered U := (mem_product.mp hp).1
    change orient (q,b) = orient (r,c) at he
    have heq : q = r := by
      have h₁ := rep_orient (q,b)
      rw [he] at h₁
      exact h₁.symm.trans (rep_orient (r,c))
    subst r
    have hn := (rep_mem hq).2.2.1
    cases b <;> cases c
    · rfl
    · exact False.elim (hn (congrArg Prod.snd he))
    · exact False.elim (hn (congrArg Prod.fst he))
    · rfl
  · rintro ⟨x,y⟩ hp
    obtain ⟨hu,hd⟩ := mem_filter.mp hp
    obtain ⟨hx,hy,_⟩ := mem_offDiag.mp hu
    let q : Sym2 Plane := s(x,y)
    have hm : q ∈ U.sym2 := by
      apply mem_sym2_iff.mpr
      intro z hz
      rcases Sym2.mem_iff.mp hz with h|h
      · rw [h]; exact hx
      · rw [h]; exact hy
    have he : s(q.out.1,q.out.2) = s(x,y) := rep q
    rcases Sym2.eq_iff.mp he with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · have hq : q ∈ unordered U := mem_filter.mpr ⟨hm,by rw [ha,hb]; exact hd⟩
      exact ⟨(q,true),mem_product.mpr ⟨hq,mem_univ _⟩,Prod.ext ha hb⟩
    · have hq : q ∈ unordered U :=
        mem_filter.mpr ⟨hm,by rw [ha,hb,dist_comm]; exact hd⟩
      exact ⟨(q,false),mem_product.mpr ⟨hq,mem_univ _⟩,Prod.ext hb ha⟩

theorem exact_count (U : Finset Plane) :
    (ordered U).card / 2 = (unordered U).card := by
  rw [←twice,Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

theorem sawin_to_eval (hs : Sawin) : Eval90 := by
  refine ⟨0.014114, by norm_num, ?_⟩
  intro L
  obtain ⟨n,hn,hl⟩ := Set.infinite_iff_exists_gt.mp hs L
  obtain ⟨U,hU,hu⟩ := attained n
  refine ⟨n,U,hl.le,hU,?_⟩
  change (n:ℝ) ^ (1 + 0.014114 : ℝ) ≤ (((ordered U).card / 2 : ℕ) : ℝ)
  rw [exact_count,hu,show (1 + 0.014114 : ℝ) = (1.014114:ℝ) by norm_num]
  exact hn

theorem refute (hs : Sawin) : ¬ P959Official.Official :=
  P959Vote.official_iff_90.mpr (sawin_to_eval hs)

end P959Sawin
end


/- Frozen source statement SHA-256: 8316d74a9e428ef76b8f0115ade5e87ba96fdf904e0c466a85632e0c1047e62e -/
theorem P959Sawin.same_input : Erdos90.SawinExplicitStatement ↔ P959Sawin.Sawin := Iff.rfl

theorem P959Sawin.refute_of_compat (h : Erdos90.SawinExplicitStatement) : ¬ ((
letI := Classical.propDecidable;
let dist2 (p q : ℝ × ℝ) : ℝ := Real.sqrt ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2);
let pairs (n : ℕ) : Finset (Fin n × Fin n) :=
  (Finset.univ ×ˢ Finset.univ).filter fun ij => ij.1 < ij.2;
let freq (n : ℕ) (P : Fin n → ℝ × ℝ) (d : ℝ) : ℕ :=
  ((pairs n).filter fun ij => dist2 (P ij.1) (P ij.2) = d).card;
let vals (n : ℕ) (P : Fin n → ℝ × ℝ) : Finset ℝ :=
  (pairs n).image fun ij => dist2 (P ij.1) (P ij.2);
let gap (n : ℕ) (P : Fin n → ℝ × ℝ) : ℕ :=
  (vals n P).sup fun d => freq n P d - ((vals n P).erase d).sup (freq n P);
let M (n : ℕ) : ℝ :=
  sSup {x : ℝ | ∃ P : Fin n → ℝ × ℝ, Function.Injective P ∧ 2 ≤ (vals n P).card ∧ x = (gap n P : ℝ)};
∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop, M n ≤ (n : ℝ) ^ (1 + ε)
)) :=
  P959Sawin.refute (P959Sawin.same_input.mp h)
