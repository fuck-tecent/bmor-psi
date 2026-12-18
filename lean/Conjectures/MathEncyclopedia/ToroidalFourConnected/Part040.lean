import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part014
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part021
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part035
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part036
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- Adapted from Alex Gu's Grunbaum–Nash-Williams formalization.
-- https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/tree/1e2125380378bbc64f20a7c2848604f490f4463f/grunbaum-nash-williams/lean
-- SPDX-License-Identifier: Apache-2.0. Modified grouping, imports and declarations.

section Source_TorusFiveDiscWSplit
open Classical

namespace GNW

namespace PDisc

variable {V : Type*} {n : ℕ} (D : PDisc V n) (j : Fin n)

 
def splitR (p : ℕ) (R : V → V → Prop) (x y : Option V) : Prop :=
  D.splitAdj j p x y ∧ R (D.splitProj j x) (D.splitProj j y)

variable {D j}

lemma ws_t_of_old (i : Fin n) : ∃ i' : Fin (n + 1), D.splitT j i' = some (D.t i) := by
  by_cases hi : i.val ≤ j.val
  · refine ⟨Fin.castSucc i, ?_⟩
    have hne : Fin.castSucc i ≠ j.succ := fun e => by
      have := congrArg Fin.val e; simp at this; omega
    rw [splitT_of_ne hne]
    congr 2
    apply Fin.ext
    rw [splitIdx_val, if_pos (by simpa using hi)]
    simp
  · refine ⟨i.succ, ?_⟩
    have hne : i.succ ≠ j.succ := fun e => hi (by rw [Fin.succ_inj] at e; rw [e])
    rw [splitT_of_ne hne]
    congr 2
    apply Fin.ext
    rw [splitIdx_val, if_neg (by simp; omega)]
    simp

 
theorem exists_linkage_split (R : V → V → Prop)
    (hadj : ∀ u v, R u v → D.Γ.adj u v)
    (hω : ∀ u, ¬ R u D.ω)
    (hout : ∀ u v w, u ≠ D.t j → R u v → R u w → v = w)
    (hin : ∀ u v w, R u w → R v w → u = v)
    (hbal : ∀ v, (∀ i, D.t i ≠ v) → ((∃ u, R u v) ↔ ∃ w, R v w))
    (hend : ∀ i, (∃ u, R u (D.t i)) → ∀ w, ¬ R (D.t i) w)
    {a b : V} (ha : R (D.t j) a) (hb : R (D.t j) b) (hab : a ≠ b)
    (hj : ∀ w, R (D.t j) w → w = a ∨ w = b) :
    ∃ p, ∃ hp : D.SplitOK j p, ∃ (Q : Pairing (n + 1)) (L : (D.splitEnd j p hp).Linkage Q),
      (∀ i, (∃ w, R (D.t (splitIdx j i)) w) →
        ((L.path i).map (D.splitProj j)).IsChain R ∧ ∃ u, R u (D.t (splitIdx j (Q.π i)))) ∧
      (∀ i, (∃ u, R u (D.t (splitIdx j i))) →
        ((L.path i).map (D.splitProj j)).reverse.IsChain R ∧
          ∃ w, R (D.t (splitIdx j (Q.π i))) w) ∧
      (∀ i, (∀ w, ¬ R (D.t (splitIdx j i)) w) → (∀ u, ¬ R u (D.t (splitIdx j i))) → Q.π i = i) := by
  
  have hjin : ∀ x, ¬ R x (D.t j) := fun x hx => hend j ⟨x, hx⟩ a ha
  have haω : a ≠ D.ω := fun e => hω _ (e ▸ ha)
  have hbω : b ≠ D.ω := fun e => hω _ (e ▸ hb)
  obtain ⟨p, hp, hAB⟩ := exists_splitOK (hadj _ _ ha) (hadj _ _ hb) haω hbω hab
  
  have hA1 : ∀ w, R (D.t j) w → D.InA j p w → ∀ w', R (D.t j) w' → D.InA j p w' → w = w' := by
    intro w hw hwA w' hw' hw'A
    rcases hAB with ⟨haA, hbB⟩ | ⟨hbA, haB⟩
    · rcases hj w hw with rfl | rfl <;> rcases hj w' hw' with rfl | rfl
      · rfl
      · exact absurd hw'A hbB.2.2
      · exact absurd hwA hbB.2.2
      · rfl
    · rcases hj w hw with rfl | rfl <;> rcases hj w' hw' with rfl | rfl
      · rfl
      · exact absurd hwA haB.2.2
      · exact absurd hw'A haB.2.2
      · rfl
  have hB1 : ∀ w, R (D.t j) w → D.InB j p w → ∀ w', R (D.t j) w' → D.InB j p w' → w = w' := by
    intro w hw hwB w' hw' hw'B
    rcases hAB with ⟨haA, hbB⟩ | ⟨hbA, haB⟩
    · rcases hj w hw with rfl | rfl <;> rcases hj w' hw' with rfl | rfl
      · rfl
      · exact absurd haA hwB.2.2
      · exact absurd haA hw'B.2.2
      · rfl
    · rcases hj w hw with rfl | rfl <;> rcases hj w' hw' with rfl | rfl
      · rfl
      · exact absurd hbA hw'B.2.2
      · exact absurd hbA hwB.2.2
      · rfl
  set R' := D.splitR j p R with hR'
  
  have hsome : ∀ {y : Option V}, D.splitProj j y ≠ D.t j → y = some (D.splitProj j y) :=
    fun h => splitProj_eq_some rfl h
  have hR'adj : ∀ {x y}, R' x y → (D.splitEnd j p hp).Γ.adj x y := fun h => h.1
  have hR'ω : ∀ x, ¬ R' x (D.splitEnd j p hp).ω := fun x h => hω _ h.2
  have hR'out : ∀ {x y z}, R' x y → R' x z → y = z := by
    intro x y z hy hz
    have hy' : D.splitProj j y ≠ D.t j := fun e => hjin _ (e ▸ hy.2)
    have hz' : D.splitProj j z ≠ D.t j := fun e => hjin _ (e ▸ hz.2)
    rw [hsome hy', hsome hz']
    by_cases hx : D.splitProj j x = D.t j
    · rcases splitProj_eq_t_iff.1 hx with rfl | rfl
      · 
        have h1 := (splitAdj_B_iff _).1 (show D.splitAdj j p none (some (D.splitProj j y)) from
          hsome hy' ▸ hy.1)
        have h2 := (splitAdj_B_iff _).1 (show D.splitAdj j p none (some (D.splitProj j z)) from
          hsome hz' ▸ hz.1)
        have hyω : D.splitProj j y ≠ D.ω := fun e => hω _ (e ▸ hy.2)
        have hzω : D.splitProj j z ≠ D.ω := fun e => hω _ (e ▸ hz.2)
        rw [hB1 _ hy.2 (h1.resolve_left hyω) _ hz.2 (h2.resolve_left hzω)]
      · have h1 := (splitAdj_A_iff hp _).1 (show D.splitAdj j p (some (D.t j))
          (some (D.splitProj j y)) from hsome hy' ▸ hy.1)
        have h2 := (splitAdj_A_iff hp _).1 (show D.splitAdj j p (some (D.t j))
          (some (D.splitProj j z)) from hsome hz' ▸ hz.1)
        have hyω : D.splitProj j y ≠ D.ω := fun e => hω _ (e ▸ hy.2)
        have hzω : D.splitProj j z ≠ D.ω := fun e => hω _ (e ▸ hz.2)
        rw [hA1 _ hy.2 (h1.resolve_left hyω) _ hz.2 (h2.resolve_left hzω)]
    · rw [hout _ _ _ hx hy.2 hz.2]
  have hR'in : ∀ {x y z}, R' x z → R' y z → x = y := by
    intro x y z hx hy
    have hz' : D.splitProj j z ≠ D.t j := fun e => hjin _ (e ▸ hx.2)
    have hzω : D.splitProj j z ≠ D.ω := fun e => hω _ (e ▸ hx.2)
    have hxy := hin _ _ _ hx.2 hy.2
    by_cases hxt : D.splitProj j x = D.t j
    · have hyt : D.splitProj j y = D.t j := hxy ▸ hxt
      have hzs := hsome hz'
      have cls : ∀ {w : Option V}, D.splitProj j w = D.t j → D.splitAdj j p w z →
          (w = none ∧ D.InB j p (D.splitProj j z)) ∨
            (w = some (D.t j) ∧ D.InA j p (D.splitProj j z)) := by
        intro w hw hwz
        rcases splitProj_eq_t_iff.1 hw with rfl | rfl
        · exact Or.inl ⟨rfl, ((splitAdj_B_iff _).1 (hzs ▸ hwz)).resolve_left hzω⟩
        · exact Or.inr ⟨rfl, ((splitAdj_A_iff hp _).1 (hzs ▸ hwz)).resolve_left hzω⟩
      rcases cls hxt hx.1 with ⟨rfl, hB⟩ | ⟨rfl, hA⟩ <;>
        rcases cls hyt hy.1 with ⟨rfl, hB'⟩ | ⟨rfl, hA'⟩
      · rfl
      · exact absurd hA' hB.2.2
      · exact absurd hA hB'.2.2
      · rfl
    · have hyt : D.splitProj j y ≠ D.t j := hxy ▸ hxt
      rw [hsome hxt, hsome hyt, hxy]
  
  have hR'bal : ∀ v', (∀ i, (D.splitEnd j p hp).t i ≠ v') →
      ((∃ u', R' u' v') ↔ ∃ w', R' v' w') := by
    intro v' hv'
    cases v' with
    | none => exact absurd splitT_succ (hv' j.succ)
    | some v =>
      have hvt : ∀ i, D.t i ≠ v := by
        intro i e
        obtain ⟨i', hi'⟩ := ws_t_of_old (D := D) (j := j) i
        exact hv' i' (by rw [splitEnd_t, hi', e])
      have hvj : v ≠ D.t j := fun e => hvt j e.symm
      by_cases hvω : v = D.ω
      · subst hvω
        constructor
        · rintro ⟨u', hu'⟩
          exact absurd hu'.2 (hω _)
        · rintro ⟨w', hw'⟩
          obtain ⟨u, hu⟩ := (hbal _ hvt).2 ⟨_, hw'.2⟩
          exact absurd hu (hω _)
      · have hlift : ∀ z, D.Γ.adj v z → D.splitAdj j p (some v) (D.splitLift j p v z) := by
          intro z hz
          refine (splitAdj_gen_iff hvω hvj _).2 ⟨by rw [splitProj_lift]; exact hz, ?_⟩
          rw [splitProj_lift]
        constructor
        · rintro ⟨u', hu'⟩
          obtain ⟨w, hw⟩ := (hbal _ hvt).1 ⟨_, hu'.2⟩
          exact ⟨D.splitLift j p v w, hlift w (hadj _ _ hw), by rw [splitProj_lift]; exact hw⟩
        · rintro ⟨w', hw'⟩
          obtain ⟨u, hu⟩ := (hbal _ hvt).2 ⟨_, hw'.2⟩
          exact ⟨D.splitLift j p v u, splitAdj_symm (hlift u (D.Γ.adj_symm (hadj _ _ hu))),
            by rw [splitProj_lift]; exact hu⟩
  have hR'end : ∀ i, (∃ u', R' u' ((D.splitEnd j p hp).t i)) →
      ∀ w', ¬ R' ((D.splitEnd j p hp).t i) w' := by
    intro i ⟨u', hu'⟩ w' hw'
    rw [splitEnd_t] at hu' hw'
    have h1 := hu'.2
    have h2 := hw'.2
    rw [splitT_proj] at h1 h2
    exact hend _ ⟨_, h1⟩ _ h2
  obtain ⟨Q, L, h1, h2, h3⟩ := exists_linkage_of_digraph (D.splitEnd j p hp) R' hR'adj hR'ω
    hR'out hR'in hR'bal hR'end
  
  have hto : ∀ i, (∃ w, R (D.t (splitIdx j i)) w) → ∃ w', R' (D.splitT j i) w' := by
    intro i ⟨w, hw⟩
    by_cases hij : splitIdx j i = j
    · 
      have hi : i = Fin.castSucc j ∨ i = j.succ := by
        have := congrArg Fin.val hij
        rw [splitIdx_val] at this
        split_ifs at this with hle
        · left; exact Fin.ext (by simpa using this)
        · right; exact Fin.ext (by simp; omega)
      rcases hi with rfl | rfl
      · rw [splitT_castSucc]
        rcases hAB with ⟨haA, -⟩ | ⟨hbA, -⟩
        · exact ⟨some a, (splitAdj_A_iff hp _).2 (Or.inr haA), ha⟩
        · exact ⟨some b, (splitAdj_A_iff hp _).2 (Or.inr hbA), hb⟩
      · rw [splitT_succ]
        rcases hAB with ⟨-, hbB⟩ | ⟨-, haB⟩
        · exact ⟨some b, (splitAdj_B_iff _).2 (Or.inr hbB), hb⟩
        · exact ⟨some a, (splitAdj_B_iff _).2 (Or.inr haB), ha⟩
    · have hne : i ≠ j.succ := fun e => hij (by rw [e, splitIdx_succ])
      rw [splitT_of_ne hne]
      have hwω : w ≠ D.ω := fun e => hω _ (e ▸ hw)
      have hti : D.t (splitIdx j i) ≠ D.t j := fun e => hij (D.t_inj e)
      have hti' : D.t (splitIdx j i) ≠ D.ω := sp_tk_ne_ω _
      exact ⟨D.splitLift j p (D.t (splitIdx j i)) w, (splitAdj_gen_iff hti' hti _).2
        ⟨by rw [splitProj_lift]; exact hadj _ _ hw, by rw [splitProj_lift]⟩,
        by rw [splitProj_lift]; exact hw⟩
  have hti_in : ∀ i, (∃ u, R u (D.t (splitIdx j i))) → ∃ u', R' u' (D.splitT j i) := by
    intro i ⟨u, hu⟩
    have hij : splitIdx j i ≠ j := fun e => hjin u (e ▸ hu)
    have hne : i ≠ j.succ := fun e => hij (by rw [e, splitIdx_succ])
    rw [splitT_of_ne hne]
    have hti : D.t (splitIdx j i) ≠ D.t j := fun e => hij (D.t_inj e)
    have hti' : D.t (splitIdx j i) ≠ D.ω := sp_tk_ne_ω _
    exact ⟨D.splitLift j p (D.t (splitIdx j i)) u, splitAdj_symm ((splitAdj_gen_iff hti' hti _).2
      ⟨by rw [splitProj_lift]; exact D.Γ.adj_symm (hadj _ _ hu), by rw [splitProj_lift]⟩),
      by rw [splitProj_lift]; exact hu⟩
  have hchain : ∀ l : List (Option V), l.IsChain R' → (l.map (D.splitProj j)).IsChain R := by
    intro l hl
    rw [List.isChain_map]
    exact hl.imp fun _ _ h => h.2
  refine ⟨p, hp, Q, L, fun i hi => ?_, fun i hi => ?_, fun i hno hni => ?_⟩
  · obtain ⟨hc, u', hu'⟩ := h1 i (hto i hi)
    refine ⟨hchain _ hc, D.splitProj j u', ?_⟩
    have := hu'.2
    rwa [splitEnd_t, splitT_proj] at this
  · obtain ⟨hc, w', hw'⟩ := h2 i (hti_in i hi)
    refine ⟨?_, D.splitProj j w', ?_⟩
    · rw [← List.map_reverse]; exact hchain _ hc
    · have := hw'.2
      rwa [splitEnd_t, splitT_proj] at this
  · refine h3 i (fun w' hw' => ?_) (fun u' hu' => ?_)
    · have := hw'.2
      rw [splitEnd_t, splitT_proj] at this
      exact hno _ this
    · have := hu'.2
      rw [splitEnd_t, splitT_proj] at this
      exact hni _ this

end PDisc

end GNW
end Source_TorusFiveDiscWSplit

section Source_DiscOuterShort
open Classical

namespace GNW

namespace OuterP

variable {V : Type*} {G : PGraph V} {ω a b : V}

 
private lemma shortcut_seg {Q : List V} {t : V → Prop} {i j : ℕ}
    (hstep : ∀ l, i < l → l + 1 < j → (t (Q.getD l ω) ↔ t (Q.getD (l + 1) ω))) :
    ∀ l, i < l → l < j → (t (Q.getD l ω) ↔ t (Q.getD (i + 1) ω)) := by
  intro l
  induction l with
  | zero => intro h; omega
  | succ m ih =>
    intro h1 h2
    rcases Nat.lt_or_ge i m with hm | hm
    · exact (hstep m hm h2).symm.trans (ih hm (by omega))
    · have hmi : m = i := by omega
      subst hmi
      exact Iff.rfl

 
theorem shortcut (hfree : Free G ω) (hrot : G.rot ω a = b) (hωa : G.adj ω a) (hωb : G.adj ω b)
    (hab : a ≠ b) {Q P : List V} {i j : ℕ} {s s' : V → Prop}
    (hQ : G.IsPathFT Q a b) (hQω : ω ∉ Q) (hs : IsSide G ω a b Q s)
    (hij : i < j) (hj : j < Q.length)
    (hQ' : G.IsPathFT (splice Q P i j) a b) (hQ'ω : ω ∉ splice Q P i j)
    (hs' : IsSide G ω a b (splice Q P i j) s')
    (hP : ∀ z ∈ P, z ∈ G.verts ∧ z ≠ ω ∧ z ∉ Q ∧ ¬ s z) (hPnd : P.Nodup)
    (hne : P ≠ [] ∨ i + 2 ≤ j)
    (harc : G.InArc (Q.getD i ω) (Q.getD (i + 1) ω) ((ω :: Q).getD i ω)
        ((P ++ [Q.getD j ω]).getD 0 ω) ∨
      G.InArc (Q.getD j ω) (Q.getD (j + 1) ω) ((ω :: Q).getD j ω)
        (((Q.getD i ω) :: P).getLast (List.cons_ne_nil _ _))) :
    2 * (inSet G ω (splice Q P i j) s').card + (splice Q P i j).length <
      2 * (inSet G ω Q s).card + Q.length := by
  have hnd : Q.Nodup := hQ.1.2.2.1
  have hPQ : ∀ z ∈ P, z ∉ Q := fun z hz => (hP z hz).2.2.1
  have hi : i < Q.length := by omega
  have hqω : ∀ l, l < Q.length → Q.getD l ω ≠ ω := by
    intro l hl h
    have hm := getD_mem (ω := ω) hl
    rw [h] at hm
    exact hQω hm
  have hin : ∀ l, i < l → l < j → Q.getD l ω ∉ splice Q P i j :=
    fun l h1 h2 => not_mem_splice hnd hPQ h1 h2 hj
  have hpvj : (ω :: Q).getD j ω = Q.getD (j - 1) ω := by
    obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
    simp
  
  have ti := tri_props G hQ hQω hωa hωb hab (tri_index (ω := ω) hi)
  have tj := tri_props G hQ hQω hωa hωb hab (tri_index (ω := ω) hj)
  have ti' := tri_props G hQ' hQ'ω hωa hωb hab (splice_tri_i (P := P) (ω := ω) hij hj)
  have tj' := tri_props G hQ' hQ'ω hωa hωb hab (splice_tri_j (P := P) (ω := ω) hij hj)
  
  have step1 : i + 2 ≤ j → ∀ l, i < l → l < j → s' (Q.getD l ω) := by
    intro hij2
    have hseg := shortcut_seg (Q := Q) (ω := ω) (t := s') (i := i) (j := j) (fun l h1 h2 =>
      hs'.adj_iff _ _ (adj_getD_succ G hQ.1 (by omega)) (hin l h1 (by omega))
        (hqω l (by omega)) (hin (l + 1) (by omega) h2) (hqω (l + 1) (by omega)))
    have hseed : s' (Q.getD (i + 1) ω) := by
      rcases harc with h | h
      · have h' := inArc_rotl ti.2.1 ti.1 (Ne.symm ti.2.2.1) h
        exact (hs'.arc _ _ _ (splice_tri_i hij hj) _ ti.2.1 (hin (i + 1) (by omega) (by omega))
          (hqω (i + 1) (by omega))).1 h'
      · have h' := inArc_rotr tj.2.1 tj.1 (Ne.symm tj.2.2.1) h
        have hpQ' : (ω :: Q).getD j ω ∉ splice Q P i j := by
          rw [hpvj]; exact hin (j - 1) (by omega) (by omega)
        have hpω : (ω :: Q).getD j ω ≠ ω := by
          rw [hpvj]; exact hqω (j - 1) (by omega)
        have := (hs'.arc _ _ _ (splice_tri_j hij hj) _ tj.1 hpQ' hpω).1 h'
        rw [hpvj] at this
        exact (hseg (j - 1) (by omega) (by omega)).1 this
    intro l h1 h2
    exact (hseg l h1 h2).2 hseed
  
  have hki_mem : P ≠ [] → (P ++ [Q.getD j ω]).getD 0 ω ∈ P := by
    intro hPne
    obtain ⟨p, t, rfl⟩ := List.exists_cons_of_ne_nil hPne
    simp
  have hkj_mem : P ≠ [] → ((Q.getD i ω) :: P).getLast (List.cons_ne_nil _ _) ∈ P := by
    intro hPne
    rw [List.getLast_cons hPne]
    exact List.getLast_mem _
  have harc_i : P ≠ [] → G.InArc (Q.getD i ω) (Q.getD (i + 1) ω) ((ω :: Q).getD i ω)
      ((P ++ [Q.getD j ω]).getD 0 ω) := by
    intro hPne
    have hk := hP _ (hki_mem hPne)
    exact hs.inArc_of_not hQ hQω hωa hωb hab (tri_index hi) ti'.2.1 hk.2.2.1 hk.2.1 hk.2.2.2
  have harc_j : P ≠ [] → G.InArc (Q.getD j ω) (Q.getD (j + 1) ω) ((ω :: Q).getD j ω)
      (((Q.getD i ω) :: P).getLast (List.cons_ne_nil _ _)) := by
    intro hPne
    have hk := hP _ (hkj_mem hPne)
    exact hs.inArc_of_not hQ hQω hωa hωb hab (tri_index hj) tj'.1 hk.2.2.1 hk.2.1 hk.2.2.2
  
  have step2i : ∀ w, G.InArc (Q.getD i ω) ((P ++ [Q.getD j ω]).getD 0 ω) ((ω :: Q).getD i ω) w →
      G.InArc (Q.getD i ω) (Q.getD (i + 1) ω) ((ω :: Q).getD i ω) w := by
    intro w hw
    by_cases hk : G.InArc (Q.getD i ω) (Q.getD (i + 1) ω) ((ω :: Q).getD i ω)
        ((P ++ [Q.getD j ω]).getD 0 ω)
    · exact inArc_sub_right ti.2.1 ti.1 (Ne.symm ti.2.2.1) hk hw
    · exfalso
      have hP0 : P = [] := by
        by_contra hPne
        exact hk (harc_i hPne)
      have hij2 : i + 2 ≤ j := by
        rcases hne with h | h
        · exact absurd hP0 h
        · exact h
      have hki : (P ++ [Q.getD j ω]).getD 0 ω = Q.getD j ω := by
        subst hP0; simp
      have hwy : (P ++ [Q.getD j ω]).getD 0 ω ≠ Q.getD (i + 1) ω := by
        rw [hki]
        intro h
        have := index_inj hnd hj (by omega) h
        omega
      rcases inArc_dich ti.1 ti.2.1 ti'.2.1 ti.2.2.1 (Ne.symm ti'.2.2.1) hwy with h1 | h1
      · have h2 := inArc_rotr ti.1 ti.2.1 ti.2.2.1 h1
        have h3 := (hs'.arc _ _ _ (splice_tri_i hij hj) _ ti.2.1 (hin (i + 1) (by omega)
          (by omega)) (hqω (i + 1) (by omega))).2 h2
        exact h3 (step1 hij2 (i + 1) (by omega) (by omega))
      · exact hk h1
  have step2j : ∀ w, G.InArc (Q.getD j ω) (Q.getD (j + 1) ω)
      (((Q.getD i ω) :: P).getLast (List.cons_ne_nil _ _)) w →
      G.InArc (Q.getD j ω) (Q.getD (j + 1) ω) ((ω :: Q).getD j ω) w := by
    intro w hw
    by_cases hk : G.InArc (Q.getD j ω) (Q.getD (j + 1) ω) ((ω :: Q).getD j ω)
        (((Q.getD i ω) :: P).getLast (List.cons_ne_nil _ _))
    · exact inArc_sub_left tj.2.1 tj.1 (Ne.symm tj.2.2.1) hk hw
    · exfalso
      have hP0 : P = [] := by
        by_contra hPne
        exact hk (harc_j hPne)
      have hij2 : i + 2 ≤ j := by
        rcases hne with h | h
        · exact absurd hP0 h
        · exact h
      have hkj : ((Q.getD i ω) :: P).getLast (List.cons_ne_nil _ _) = Q.getD i ω := by
        subst hP0; simp
      have hwx : ((Q.getD i ω) :: P).getLast (List.cons_ne_nil _ _) ≠ (ω :: Q).getD j ω := by
        rw [hkj, hpvj]
        intro h
        have := index_inj hnd hi (by omega) h
        omega
      rcases inArc_dich tj.1 tj.2.1 tj'.1 tj.2.2.1 hwx tj'.2.2.1 with h1 | h1
      · have h2 := inArc_rotl tj.1 tj.2.1 tj.2.2.1 h1
        have hpQ' : (ω :: Q).getD j ω ∉ splice Q P i j := by
          rw [hpvj]; exact hin (j - 1) (by omega) (by omega)
        have hpω : (ω :: Q).getD j ω ≠ ω := by
          rw [hpvj]; exact hqω (j - 1) (by omega)
        have h3 := (hs'.arc _ _ _ (splice_tri_j hij hj) _ tj.1 hpQ' hpω).2 h2
        rw [hpvj] at h3
        exact h3 (step1 hij2 (j - 1) (by omega) (by omega))
      · exact hk h1
  
  have ha' : a ∈ splice Q P i j := List.mem_of_mem_head? hQ'.2.1
  have hb' : b ∈ splice Q P i j := List.mem_of_getLast? hQ'.2.2
  have step3 : ∀ x ∈ inSet G ω (splice Q P i j) s', x ∈ inSet G ω Q s ∧ x ∉ P := by
    intro x hx
    rw [mem_inSet] at hx
    obtain ⟨hxv, hxω, hxQ', hxs'⟩ := hx
    have hxP : x ∉ P := fun h => hxQ' (mem_splice_of_mem h)
    have hxQ : x ∉ Q := by
      intro h
      obtain ⟨l, hl, rfl⟩ := exists_index_of_mem (ω := ω) h
      rcases Nat.lt_or_ge i l with h1 | h1
      · rcases Nat.lt_or_ge l j with h2 | h2
        · exact hxs' (step1 (by omega) l h1 h2)
        · exact hxQ' (mem_splice_of_ge h2 hl)
      · exact hxQ' (mem_splice_of_le h1 hl)
    refine ⟨(mem_inSet G ω).2 ⟨hxv, hxω, hxQ, ?_⟩, hxP⟩
    intro hsx
    obtain ⟨w, hωw, hwx⟩ := hfree x hxv hxω
    have hxw := G.reachIn_symm hwx
    have hxB : x ∉ {z | z ∈ Q ∨ z ∈ P} := fun h => h.elim hxQ hxP
    have hA'Q : ∀ z ∈ {z | z ∈ {z | z ∈ G.verts ∧ z ≠ ω} ∧ z ∉ {z | z ∈ Q ∨ z ∈ P}},
        z ∉ Q ∧ z ≠ ω := by
      intro z hz
      exact ⟨fun h => hz.2 (Or.inl h), hz.1.2⟩
    have hA'Q' : ∀ z ∈ {z | z ∈ {z | z ∈ G.verts ∧ z ≠ ω} ∧ z ∉ {z | z ∈ Q ∨ z ∈ P}},
        z ∉ splice Q P i j ∧ z ≠ ω := by
      intro z hz
      refine ⟨fun h => hz.2 (mem_splice h), hz.1.2⟩
    have hxA' : x ∈ {z | z ∈ {z | z ∈ G.verts ∧ z ≠ ω} ∧ z ∉ {z | z ∈ Q ∨ z ∈ P}} :=
      ⟨⟨hxv, hxω⟩, hxB⟩
    rcases reachIn_firstHit G hxw hxB with h | ⟨y, z, hxy, hyB, hyz, hzA, hzB⟩
    · have hwA' := G.reachIn_mem_of_mem h hxA'
      have hws' := hs'.omega_nbr hωa hωb hab hrot ha' hb' hωw (hA'Q' w hwA').1
      exact hxs' ((hs'.iff_of_reachIn hA'Q' h).2 hws')
    · have hyA' := G.reachIn_mem_of_mem hxy hxA'
      have hsy : s y := (hs.iff_of_reachIn hA'Q hxy).1 hsx
      have hns'y : ¬ s' y := fun h => hxs' ((hs'.iff_of_reachIn hA'Q' hxy).2 h)
      have hyQ : y ∉ Q := (hA'Q y hyA').1
      have hyω : y ≠ ω := (hA'Q y hyA').2
      have hyQ' : y ∉ splice Q P i j := (hA'Q' y hyA').1
      have hcmp : ∀ l (p' n' : V), l < Q.length → Tri (splice Q P i j) ω p' (Q.getD l ω) n' →
          G.adj (Q.getD l ω) y →
          (∀ w, G.InArc (Q.getD l ω) n' p' w →
            G.InArc (Q.getD l ω) (Q.getD (l + 1) ω) ((ω :: Q).getD l ω) w) → ¬ s y :=
        fun l p' n' hl ht hadj hsub =>
          (hs.arc _ _ _ (tri_index hl) y hadj hyQ hyω).2
            (hsub y (hs'.inArc_of_not hQ' hQ'ω hωa hωb hab ht hadj hyQ' hyω hns'y))
      rcases hzB with hzQ | hzP
      · obtain ⟨l, hl, rfl⟩ := exists_index_of_mem (ω := ω) hzQ
        have hadj : G.adj (Q.getD l ω) y := G.adj_symm hyz
        rcases lt_trichotomy l i with h1 | h1 | h1
        · exact hcmp l _ _ hl (splice_tri_lt hij hj h1) hadj (fun _ h => h) hsy
        · subst h1
          exact hcmp l _ _ hl (splice_tri_i hij hj) hadj step2i hsy
        · rcases lt_trichotomy l j with h2 | h2 | h2
          · have hzQ' := not_mem_splice (ω := ω) hnd hPQ h1 h2 hj
            have hiff := hs'.adj_iff y _ hyz hyQ' hyω hzQ' hzA.2
            exact hns'y (hiff.2 (step1 (by omega) l h1 h2))
          · subst h2
            exact hcmp l _ _ hl (splice_tri_j hij hj) hadj step2j hsy
          · exact hcmp l _ _ hl (splice_tri_gt hij hj h2 hl) hadj (fun _ h => h) hsy
      · have hz := hP z hzP
        exact hz.2.2.2 ((hs.adj_iff y z hyz hyQ hyω hz.2.2.1 hz.2.1).1 hsy)
  
  have hsub : inSet G ω (splice Q P i j) s' ⊆ inSet G ω Q s \ P.toFinset := by
    intro x hx
    obtain ⟨h1, h2⟩ := step3 x hx
    exact Finset.mem_sdiff.2 ⟨h1, by simpa using h2⟩
  have hPsub : P.toFinset ⊆ inSet G ω Q s := by
    intro z hz
    rw [List.mem_toFinset] at hz
    exact (mem_inSet G ω).2 (hP z hz)
  have hc1 := Finset.card_le_card hsub
  rw [Finset.card_sdiff_of_subset hPsub, List.toFinset_card_of_nodup hPnd] at hc1
  have hc2 := Finset.card_le_card hPsub
  rw [List.toFinset_card_of_nodup hPnd] at hc2
  rw [splice_length hij hj.le]
  have hpos : 0 < P.length ∨ i + 2 ≤ j := by
    rcases hne with h | h
    · exact Or.inl (List.length_pos_iff.2 h)
    · exact Or.inr h
  omega

end OuterP

end GNW
end Source_DiscOuterShort

section Source_EmbeddingBridgeMetric
open Function Set

namespace GNW.Bridge


 

section Rel

variable {P : Type*}

lemma rtg_mono {r p : P → P → Prop} {a b : P} (h : Relation.ReflTransGen r a b)
    (hrp : ∀ x y, r x y → p x y) : Relation.ReflTransGen p a b := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c _ hbc ih => exact ih.tail (hrp _ _ hbc)

lemma rtg_symm {r : P → P → Prop} (hsym : ∀ x y, r x y → r y x) {a b : P}
    (h : Relation.ReflTransGen r a b) : Relation.ReflTransGen r b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c _ hbc ih => exact Relation.ReflTransGen.head (hsym _ _ hbc) ih

 
lemma exists_exit_rel (r : P → P → Prop) (Pr : P → Prop) {p q : P}
    (h : Relation.ReflTransGen r p q) (hp : Pr p) (hq : ¬ Pr q) :
    ∃ a b, r a b ∧ Pr a ∧ ¬ Pr b := by
  induction h with
  | refl => exact absurd hp hq
  | @tail b c _ hbc ih =>
    by_cases hb : Pr b
    · exact ⟨b, c, hbc, hb, hq⟩
    · exact ih hb

 
theorem exists_cross (r : P → P → Prop) (W : P → Prop) (Su Sv : Set P)
    (hdisj : ∀ p, p ∈ Su → p ∉ Sv) {a b : P} (ha : a ∈ Su) (hb : b ∈ Sv)
    (h : Relation.ReflTransGen (fun x y => r x y ∧ W y) a b) :
    ∃ Mid : Set P, (∀ m ∈ Mid, W m ∧ m ∉ Su ∧ m ∉ Sv) ∧
      (∀ m ∈ Mid, Relation.ReflTransGen (fun x y => r x y ∧ (y ∈ Su ∨ y ∈ Mid)) a m) ∧
      ∃ x y, (x ∈ Su ∨ x ∈ Mid) ∧ y ∈ Sv ∧ r x y := by
  let R2 : P → P → Prop := fun x y => r x y ∧ W y ∧ y ∉ Sv
  let Mid : Set P := {m | Relation.ReflTransGen R2 a m ∧ m ∉ Su}
  have hreach : ∀ m, Relation.ReflTransGen R2 a m → m ∈ Su ∨ m ∈ Mid := by
    intro m hm
    by_cases h' : m ∈ Su
    · exact Or.inl h'
    · exact Or.inr ⟨hm, h'⟩
  refine ⟨Mid, ?_, ?_, ?_⟩
  · rintro m ⟨hm, hmu⟩
    rcases Relation.ReflTransGen.cases_tail hm with rfl | ⟨c, _, hc⟩
    · exact absurd ha hmu
    · exact ⟨hc.2.1, hmu, hc.2.2⟩
  · rintro m ⟨hm, -⟩
    induction hm with
    | refl => exact Relation.ReflTransGen.refl
    | @tail c d hac hcd ih =>
      exact ih.tail ⟨hcd.1, hreach d (hac.tail hcd)⟩
  · have key : ∀ c, Relation.ReflTransGen (fun x y => r x y ∧ W y) a c →
        Relation.ReflTransGen R2 a c ∨
          ∃ x y, Relation.ReflTransGen R2 a x ∧ r x y ∧ y ∈ Sv := by
      intro c hc
      induction hc with
      | refl => exact Or.inl Relation.ReflTransGen.refl
      | @tail c d _ hcd ih =>
        rcases ih with ih | ih
        · by_cases hd : d ∈ Sv
          · exact Or.inr ⟨c, d, ih, hcd.1, hd⟩
          · exact Or.inl (ih.tail ⟨hcd.1, hcd.2, hd⟩)
        · exact Or.inr ih
    rcases key b h with hb' | ⟨x, y, hx, hxy, hy⟩
    · exfalso
      rcases Relation.ReflTransGen.cases_tail hb' with rfl | ⟨c, _, hc⟩
      · exact hdisj _ ha hb
      · exact hc.2.2 hb
    · exact ⟨x, y, hreach x hx, hy, hxy⟩

 
theorem exists_part_of_seed {V : Type*} [Fintype P] [DecidableEq P] (r : P → P → Prop)
    (hr : ∀ a b, r a b → r b a) (hconn : ∀ p q, Relation.ReflTransGen r p q)
    (seed : P → Option V) (p0 : P) (hp0 : (seed p0).isSome)
    (hseed : ∀ u p q, seed p = some u → seed q = some u →
      Relation.ReflTransGen (fun a b => r a b ∧ seed a = some u ∧ seed b = some u) p q) :
    ∃ part : P → V, (∀ p u, seed p = some u → part p = u) ∧
      ∀ p q, part p = part q → Relation.ReflTransGen (fun a b => r a b ∧ part a = part b) p q := by
  classical
  suffices H : ∀ n (seed : P → Option V), (seed p0).isSome →
      (∀ u p q, seed p = some u → seed q = some u →
        Relation.ReflTransGen (fun a b => r a b ∧ seed a = some u ∧ seed b = some u) p q) →
      (Finset.univ.filter (fun p => seed p = none)).card = n →
      ∃ part : P → V, (∀ p u, seed p = some u → part p = u) ∧
        ∀ p q, part p = part q →
          Relation.ReflTransGen (fun a b => r a b ∧ part a = part b) p q from
    H _ seed hp0 hseed rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro seed hp0 hseed hn
    by_cases hall : ∀ p, (seed p).isSome
    · let v0 : V := (seed p0).get hp0
      refine ⟨fun p => (seed p).getD v0, ?_, ?_⟩
      · intro p u hp
        simp [hp]
      · intro p q hpq
        obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (hall p)
        have hq : seed q = some u := by
          obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (hall q)
          simp only [hu, hw, Option.getD_some] at hpq
          rw [hw, hpq]
        refine rtg_mono (hseed u p q hu hq) ?_
        rintro a b ⟨hab, ha, hb⟩
        exact ⟨hab, by simp [ha, hb]⟩
    push Not at hall
    obtain ⟨q0, hq0⟩ := hall
    have hq0' : seed q0 = none := Option.not_isSome_iff_eq_none.1 hq0
    obtain ⟨a, b, hab, ha, hb⟩ :=
      exists_exit_rel r (fun p => (seed p).isSome) (hconn p0 q0) hp0 hq0
    have hb' : seed b = none := Option.not_isSome_iff_eq_none.1 hb
    let ua : V := (seed a).get ha
    have hua : seed a = some ua := Option.eq_some_of_isSome ha
    have hab' : a ≠ b := by rintro rfl; exact hb ha
    let seed' : P → Option V := Function.update seed b (some ua)
    have hs'b : seed' b = some ua := by simp [seed']
    have hs'ne : ∀ x, x ≠ b → seed' x = seed x := fun x hx => by simp [seed', hx]
    have hsome : ∀ x u, seed x = some u → seed' x = some u := by
      intro x u hx
      have hxb : x ≠ b := by rintro rfl; rw [hb'] at hx; exact absurd hx (by simp)
      rw [hs'ne x hxb, hx]
    
    have hold : ∀ u p q, seed p = some u → seed q = some u →
        Relation.ReflTransGen (fun a b => r a b ∧ seed' a = some u ∧ seed' b = some u) p q := by
      intro u p q hp hq
      refine rtg_mono (hseed u p q hp hq) ?_
      rintro x y ⟨hxy, hx, hy⟩
      exact ⟨hxy, hsome x u hx, hsome y u hy⟩
    have hbase : ∀ x u, seed' x = some u → ∃ y, seed y = some u ∧
        Relation.ReflTransGen (fun a b => r a b ∧ seed' a = some u ∧ seed' b = some u) y x := by
      intro x u hx
      by_cases hxb : x = b
      · subst hxb
        have hu : u = ua := by rw [hs'b] at hx; exact (Option.some_injective _ hx).symm
        subst hu
        refine ⟨a, hua, Relation.ReflTransGen.single ⟨hab, hsome a _ hua, hs'b⟩⟩
      · rw [hs'ne x hxb] at hx
        exact ⟨x, hx, Relation.ReflTransGen.refl⟩
    have hsymm : ∀ u x y, (fun a b => r a b ∧ seed' a = some u ∧ seed' b = some u) x y →
        (fun a b => r a b ∧ seed' a = some u ∧ seed' b = some u) y x :=
      fun u x y ⟨hxy, hx, hy⟩ => ⟨hr _ _ hxy, hy, hx⟩
    have hseed' : ∀ u p q, seed' p = some u → seed' q = some u →
        Relation.ReflTransGen (fun a b => r a b ∧ seed' a = some u ∧ seed' b = some u) p q := by
      intro u p q hp hq
      obtain ⟨yp, hyp, hp'⟩ := hbase p u hp
      obtain ⟨yq, hyq, hq'⟩ := hbase q u hq
      exact (rtg_symm (hsymm u) hp').trans
        ((hold u yp yq hyp hyq).trans hq')
    have hp0' : (seed' p0).isSome := by
      by_cases h0 : p0 = b
      · rw [h0, hs'b]; rfl
      · rw [hs'ne p0 h0]; exact hp0
    have hcard : (Finset.univ.filter (fun p => seed' p = none)).card < n := by
      rw [← hn]
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨b, by simp [hb'], by simp [hs'b]⟩
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        by_cases hxb : x = b
        · rw [hxb, hs'b] at hx; exact absurd hx (by simp)
        · rwa [hs'ne x hxb] at hx
    obtain ⟨part, hpart, hconn'⟩ := ih _ hcard seed' hp0' hseed' rfl
    exact ⟨part, fun p u hp => hpart p u (hsome p u hp), hconn'⟩

end Rel

 

variable {N : ℕ} [NeZero N]

 
noncomputable def gpt (p : GPt N) : Torus := fun i => ZMod.toAddCircle (p i)

lemma gpt_sub_apply (p q : GPt N) (i : Fin 2) :
    gpt p i - gpt q i = ZMod.toAddCircle (p i - q i) := by
  simp [gpt, map_sub]

lemma natCast_pos : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)

lemma norm_toAddCircle (z : ZMod N) :
    ‖(ZMod.toAddCircle z : UnitAddCircle)‖ = |(z.valMinAbs : ℝ)| / N := by
  have hN := natCast_pos (N := N)
  have hk := ZMod.valMinAbs_mem_Ioc z
  have h1 : (-(N : ℝ)) < (z.valMinAbs : ℝ) * 2 := by exact_mod_cast hk.1
  have h2 : (z.valMinAbs : ℝ) * 2 ≤ N := by exact_mod_cast hk.2
  have habs : |(z.valMinAbs : ℝ)| ≤ N / 2 := abs_le.2 ⟨by linarith, by linarith⟩
  conv_lhs => rw [← ZMod.coe_valMinAbs z]
  rw [ZMod.toAddCircle_intCast]
  have hb : |(z.valMinAbs : ℝ) / N| ≤ |(1 : ℝ)| / 2 := by
    rw [abs_div, Nat.abs_cast, abs_one, div_le_iff₀ hN]
    linarith
  rw [(AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).2 hb, abs_div, Nat.abs_cast]

lemma dist_gpt_le_iff {p q : GPt N} {r : ℝ} (hr : 0 ≤ r) :
    dist (gpt p) (gpt q) ≤ r ↔ ∀ i, ‖(ZMod.toAddCircle (p i - q i) : UnitAddCircle)‖ ≤ r := by
  rw [dist_pi_le_iff hr]
  simp only [dist_eq_norm, gpt_sub_apply]

lemma norm_le_dist_gpt (p q : GPt N) (i : Fin 2) :
    ‖(ZMod.toAddCircle (p i - q i) : UnitAddCircle)‖ ≤ dist (gpt p) (gpt q) := by
  rw [← gpt_sub_apply, ← dist_eq_norm]
  exact dist_le_pi_dist (gpt p) (gpt q) i

 

 
lemma step1d (z : ZMod N) (hz : z ≠ 0) :
    ∃ s : ZMod N, (s = 1 ∨ s = -1) ∧ |(z + s).valMinAbs| + 1 = |z.valMinAbs| := by
  set k := z.valMinAbs with hk
  have hk0 : k ≠ 0 := by rw [hk, Ne, ZMod.valMinAbs_eq_zero]; exact hz
  have hI := ZMod.valMinAbs_mem_Ioc z
  rw [← hk] at hI
  obtain ⟨hI1, hI2⟩ := hI
  rcases lt_or_gt_of_ne hk0 with hneg | hpos
  · refine ⟨1, Or.inl rfl, ?_⟩
    have : (z + 1).valMinAbs = k + 1 := by
      rw [ZMod.valMinAbs_spec]
      refine ⟨by rw [hk]; simp [ZMod.coe_valMinAbs], ?_, ?_⟩ <;> push_cast <;> omega
    rw [this, abs_of_neg hneg, abs_of_nonpos (by omega)]
    ring
  · refine ⟨-1, Or.inr rfl, ?_⟩
    have : (z + -1).valMinAbs = k - 1 := by
      rw [ZMod.valMinAbs_spec]
      refine ⟨by rw [hk]; simp [ZMod.coe_valMinAbs, sub_eq_add_neg], ?_, ?_⟩ <;> push_cast <;>
        omega
    rw [this, abs_of_pos hpos, abs_of_nonneg (by omega)]
    ring

lemma exists_dir_single (i : Fin 2) (s : ZMod N) (hs : s = 1 ∨ s = -1) :
    ∃ k, dir N k = Pi.single i s := by
  rcases hs with rfl | rfl <;> fin_cases i
  · exact ⟨0, by ext j; fin_cases j <;> simp [dir]⟩
  · exact ⟨1, by ext j; fin_cases j <;> simp [dir]⟩
  · exact ⟨2, by ext j; fin_cases j <;> simp [dir]⟩
  · exact ⟨3, by ext j; fin_cases j <;> simp [dir]⟩

 
lemma walk_coord (i : Fin 2) (q : GPt N) : ∀ (n : ℕ) (p : GPt N),
    (|(p i - q i).valMinAbs|).toNat = n →
    Relation.ReflTransGen (fun a b => gstep N a b ∧
      ∀ j, ‖(ZMod.toAddCircle (b j - q j) : UnitAddCircle)‖ ≤
        ‖(ZMod.toAddCircle (p j - q j) : UnitAddCircle)‖) p (Function.update p i (q i)) := by
  intro n
  induction n with
  | zero =>
    intro p hp
    have h0 : (p i - q i).valMinAbs = 0 := by
      have := abs_nonneg (p i - q i).valMinAbs
      have h' : |(p i - q i).valMinAbs| = 0 := by omega
      exact abs_eq_zero.1 h'
    rw [ZMod.valMinAbs_eq_zero, sub_eq_zero] at h0
    have : Function.update p i (q i) = p := by rw [← h0]; exact Function.update_eq_self i p
    rw [this]
  | succ n ih =>
    intro p hp
    have hz : p i - q i ≠ 0 := by
      intro h0
      rw [h0, ZMod.valMinAbs_zero] at hp
      simp at hp
    obtain ⟨s, hs, hsabs⟩ := step1d _ hz
    obtain ⟨k, hk⟩ := exists_dir_single i s hs
    set p' := p + Pi.single i s with hp'
    have hp'i : p' i - q i = p i - q i + s := by rw [hp']; simp; ring
    have hp'j : ∀ j, j ≠ i → p' j = p j := by
      intro j hj; rw [hp']; simp [Pi.single_apply, hj]
    have hnorm : ∀ j, ‖(ZMod.toAddCircle (p' j - q j) : UnitAddCircle)‖ ≤
        ‖(ZMod.toAddCircle (p j - q j) : UnitAddCircle)‖ := by
      intro j
      by_cases hj : j = i
      · subst hj
        rw [hp'i, norm_toAddCircle, norm_toAddCircle]
        apply div_le_div_of_nonneg_right _ natCast_pos.le
        have : (|(p j - q j + s).valMinAbs| : ℤ) ≤ |(p j - q j).valMinAbs| := by omega
        exact_mod_cast this
      · rw [hp'j j hj]
    have hmeas : (|(p' i - q i).valMinAbs|).toNat = n := by
      rw [hp'i]; omega
    have hupd : Function.update p' i (q i) = Function.update p i (q i) := by
      ext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [Function.update_of_ne hj, hp'j j hj]
    have hrest := ih p' hmeas
    rw [hupd] at hrest
    refine Relation.ReflTransGen.head ⟨⟨k, by rw [hk]⟩, hnorm⟩ (rtg_mono hrest ?_)
    rintro a b ⟨hab, hb⟩
    exact ⟨hab, fun j => (hb j).trans (hnorm j)⟩

 
theorem mono_walk (p q : GPt N) :
    Relation.ReflTransGen (fun a b => gstep N a b ∧ dist (gpt b) (gpt q) ≤ dist (gpt p) (gpt q))
      p q := by
  set p1 := Function.update p 0 (q 0) with hp1
  have h1 := walk_coord 0 q _ p rfl
  have h2 := walk_coord 1 q _ p1 rfl
  have hq : Function.update p1 1 (q 1) = q := by
    ext j; fin_cases j <;> simp [hp1]
  rw [hq] at h2
  have hp1n : ∀ j, ‖(ZMod.toAddCircle (p1 j - q j) : UnitAddCircle)‖ ≤
      ‖(ZMod.toAddCircle (p j - q j) : UnitAddCircle)‖ := by
    intro j; fin_cases j <;> simp [hp1]
  have conv : ∀ b, (∀ j, ‖(ZMod.toAddCircle (b j - q j) : UnitAddCircle)‖ ≤
      ‖(ZMod.toAddCircle (p j - q j) : UnitAddCircle)‖) →
      dist (gpt b) (gpt q) ≤ dist (gpt p) (gpt q) := by
    intro b hb
    rw [dist_gpt_le_iff dist_nonneg]
    exact fun j => (hb j).trans (norm_le_dist_gpt p q j)
  refine (rtg_mono h1 ?_).trans (rtg_mono h2 ?_)
  · rintro a b ⟨hab, hb⟩; exact ⟨hab, conv b hb⟩
  · rintro a b ⟨hab, hb⟩; exact ⟨hab, conv b fun j => (hb j).trans (hp1n j)⟩

 

 
noncomputable def crep (x : UnitAddCircle) : ℝ := (QuotientAddGroup.mk_surjective x).choose

lemma crep_spec (x : UnitAddCircle) : ((crep x : ℝ) : UnitAddCircle) = x :=
  (QuotientAddGroup.mk_surjective x).choose_spec

 
noncomputable def crnd (N : ℕ) (x : UnitAddCircle) : ZMod N := ((⌊crep x * N⌋ : ℤ) : ZMod N)

lemma norm_coe_le_abs (t : ℝ) : ‖(t : UnitAddCircle)‖ ≤ |t| := by
  rw [UnitAddCircle.norm_eq]
  simpa using round_le t 0

lemma norm_sub_crnd (x : UnitAddCircle) :
    ‖x - (ZMod.toAddCircle (crnd N x) : UnitAddCircle)‖ < 1 / N := by
  have hN := natCast_pos (N := N)
  have key : x - (ZMod.toAddCircle (crnd N x) : UnitAddCircle) =
      ((crep x - (⌊crep x * N⌋ : ℝ) / N : ℝ) : UnitAddCircle) := by
    rw [crnd, ZMod.toAddCircle_intCast, AddCircle.coe_sub, crep_spec x]
  rw [key]
  refine (norm_coe_le_abs _).trans_lt ?_
  have h1 := Int.floor_le (crep x * N)
  have h2 := Int.lt_floor_add_one (crep x * N)
  have e : crep x - (⌊crep x * N⌋ : ℝ) / N = (crep x * N - ⌊crep x * N⌋) / N := by
    field_simp
  rw [e, abs_div, Nat.abs_cast, div_lt_div_iff_of_pos_right hN, abs_lt]
  constructor <;> linarith

 
noncomputable def rnd (N : ℕ) (x : Torus) : GPt N := fun i => crnd N (x i)

lemma dist_rnd (x : Torus) : dist x (gpt (rnd N x)) < 1 / N := by
  rw [dist_pi_lt_iff (by have := natCast_pos (N := N); positivity)]
  intro i
  rw [dist_eq_norm]
  exact norm_sub_crnd (x i)

 

 
theorem path_walk {a b : Torus} (γ : Path a b) :
    Relation.ReflTransGen (fun p q => gstep N p q ∧ ∃ t, dist (gpt q) (γ t) < 4 / N)
      (rnd N a) (rnd N b) := by
  have hN := natCast_pos (N := N)
  set R : GPt N → GPt N → Prop := fun p q => gstep N p q ∧ ∃ t, dist (gpt q) (γ t) < 4 / N
  let good : Set unitInterval := {t | Relation.ReflTransGen R (rnd N a) (rnd N (γ t))}
  have hnear : ∀ s t, dist (γ s) (γ t) < 1 / N → s ∈ good → t ∈ good := by
    intro s t hst hs
    refine Relation.ReflTransGen.trans hs (rtg_mono (mono_walk _ _) ?_)
    rintro x y ⟨hxy, hy⟩
    refine ⟨hxy, t, ?_⟩
    have e1 := dist_rnd (N := N) (γ s)
    have e2 := dist_rnd (N := N) (γ t)
    have e3 : dist (gpt (rnd N (γ s))) (gpt (rnd N (γ t))) < 3 / N := by
      calc dist (gpt (rnd N (γ s))) (gpt (rnd N (γ t)))
          ≤ dist (gpt (rnd N (γ s))) (γ s) + dist (γ s) (γ t) + dist (γ t) (gpt (rnd N (γ t))) :=
            dist_triangle4 _ _ _ _
        _ < 1 / N + 1 / N + 1 / N := by rw [dist_comm] at e1; gcongr
        _ = 3 / N := by ring
    calc dist (gpt y) (γ t) ≤ dist (gpt y) (gpt (rnd N (γ t))) + dist (gpt (rnd N (γ t))) (γ t) :=
          dist_triangle _ _ _
      _ < 3 / N + 1 / N := by rw [dist_comm] at e2; linarith
      _ = 4 / N := by ring
  have hcont := Metric.continuous_iff.1 γ.continuous
  have hpos : (0 : ℝ) < 1 / N := by positivity
  have hopen : IsOpen good := by
    rw [Metric.isOpen_iff]
    intro t ht
    obtain ⟨δ, hδ, hδ'⟩ := hcont t _ hpos
    refine ⟨δ, hδ, fun s hs => ?_⟩
    have := hδ' s (Metric.mem_ball.1 hs)
    exact hnear t s (by rw [dist_comm]; exact this) ht
  have hclosed : IsClosed good := by
    rw [← isOpen_compl_iff, Metric.isOpen_iff]
    intro t ht
    obtain ⟨δ, hδ, hδ'⟩ := hcont t _ hpos
    refine ⟨δ, hδ, fun s hs hsg => ht ?_⟩
    exact hnear s t (hδ' s (Metric.mem_ball.1 hs)) hsg
  have h0 : (0 : unitInterval) ∈ good := by
    show Relation.ReflTransGen R (rnd N a) (rnd N (γ 0))
    rw [γ.source]
  have huniv := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨0, h0⟩
  have h1 : (1 : unitInterval) ∈ good := by rw [huniv]; trivial
  have h1' : Relation.ReflTransGen R (rnd N a) (rnd N (γ 1)) := h1
  rwa [γ.target] at h1'

end GNW.Bridge
end Source_EmbeddingBridgeMetric
