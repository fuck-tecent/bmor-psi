import Conjectures.Erdos.Ms19VojtaProductCount.Arithmetic
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaManySortedSearch.EffectiveVojta_ManySortedModel_Formulas

/-
Adapted from OpenAI, openai/math, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
Modified for the published arithmetic libraries and explicit proof terms.
-/

-- Standard Elements

section

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.ManySortedModel

universe u

variable (C : Type u)

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
def exists_intCast_of_limited : Event fun M : ManySortedModel C =>
    ∀ [M.Basic] {x : M.Z}, Limited (M.ofInt x : M.R) → ∃ z : ℤ, x = z := by
  let code0 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := Fam.int) (Shallow.F.ex (A := Fam.nat) (Shallow.F.or (Shallow.F.eq (A := Fam.int) (Shallow.T.var Shallow.V.zero.succ) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat Fam.int) (Tag.atom 489419801062688034669203832) (fun c n => ↑n)) (Shallow.T.var Shallow.V.zero))) (Shallow.F.eq (A := Fam.int) (Shallow.T.var Shallow.V.zero.succ) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.int Fam.int) (Tag.atom 1000119000788001423) (fun c a => -a)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat Fam.int) (Tag.atom 489419801062688034669203832) (fun c n => ↑n)) (Shallow.T.var Shallow.V.zero)))))))
  refine Event.mono (Shallow.transfer code0 ?std0) ?package
  case package =>
    intro M ht0
    intro _ x hx
    have h : ∃ y : M.N, x = M.ofNat y ∨ x = -M.ofNat y := by
      exact @ht0 (x)
    obtain ⟨y, e⟩ := h
    have hy : Limited (M.ofNat y : M.R) := by
      rcases e with rfl | rfl
      · rwa [ofInt_ofNat] at hx
      · rw [ofInt_neg, ofInt_ofNat] at hx
        exact neg_neg (M.ofNat y : M.R) ▸ hx.neg
    obtain ⟨n, rfl⟩ := M.exists_natCast_of_limited hy
    rw [ofNat_natCast] at e
    rcases e with h | h
    · exact ⟨n, by rwa [Int.cast_natCast]⟩
    · exact ⟨-n, by rwa [Int.cast_neg, Int.cast_natCast]⟩
  case std0 =>
    dsimp only [code0, Shallow.pred, Shallow.F.all, Shallow.F.ex, Shallow.F.eq, Shallow.F.truth, Shallow.F.like, Shallow.F.imp, Shallow.F.and, Shallow.F.or, Shallow.F.iff, Shallow.F.true, Shallow.F.false, Shallow.T.app, Shallow.T.var, Shallow.T.fn, Shallow.V.zero, Shallow.V.succ, std, Fam.arr, Fam.nat, Fam.int, Fam.rat, Fam.real, Fam.prop]
    exact fun _ x => ⟨_, Int.natAbs_eq x⟩

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
def exists_st : Event fun M : ManySortedModel C =>
    ∀ [M.Basic] (r : ℝ), ∃ x : M.R, Limited x ∧ st x = r := by
  let code0 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := Fam.real) (Shallow.F.all (A := Fam.real) (Shallow.F.ex (A := (Fam.arr Fam.real Fam.prop)) (Shallow.F.all (A := Fam.real) (Shallow.F.iff (Shallow.F.truth (Shallow.T.app (Shallow.T.var Shallow.V.zero.succ) (Shallow.T.var Shallow.V.zero))) (Shallow.F.and (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real (Fam.arr Fam.real Fam.prop)) (Tag.atom 1000114000434) (fun c a b => a ≤ b)) (Shallow.T.var Shallow.V.zero.succ.succ.succ)) (Shallow.T.var Shallow.V.zero))) (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real (Fam.arr Fam.real Fam.prop)) (Tag.atom 1000114000434) (fun c a b => a ≤ b)) (Shallow.T.var Shallow.V.zero)) (Shallow.T.var Shallow.V.zero.succ.succ)))))))))
  refine Event.mono (Event.and (Shallow.transfer code0 ?std0)
      ((saturated C))) ?package
  case package =>
    intro M allEvents
    obtain ⟨ht0,he0⟩ := allEvents
    have := he0
    have internal : ∀ a b : M.R, M.Internal fun x => a ≤ x ∧ x ≤ b := by
      exact @ht0
    intro _ r
    let ι := {p : ℚ × ℚ // (p.1 : ℝ) ≤ r ∧ r ≤ p.2}
    let mem (i : ι) (x : M.R) := i.val.1 ≤ x ∧ x ≤ i.val.2
    have fin (s : Finset ι) : ∃ x, ∀ i ∈ s, mem i x := by
      rcases s.eq_empty_or_nonempty with rfl | hs
      · exact ⟨0, by simp⟩
      obtain ⟨t, _, ht⟩ := s.exists_max_image (fun i => i.val.1) hs
      exact ⟨_, fun i hi => ⟨Rat.cast_le.mpr (ht i hi),
        Rat.cast_le.mpr (Rat.cast_le.mp (t.property.1.trans i.property.2))⟩⟩
    obtain ⟨x, hx⟩ := M.saturate mem (fun i => internal _ _) fin
    obtain ⟨a, ha⟩ := exists_rat_lt r
    obtain ⟨b, hb⟩ := exists_rat_gt r
    obtain ⟨hax, hxb⟩ := hx ⟨(a, b), ha.le, hb.le⟩
    have h : Limited x := Limited.of_le_of_le (.ratCast a) (.ratCast b) hax hxb
    refine ⟨x, h, ?_⟩
    apply le_antisymm
    · by_contra! hlt
      obtain ⟨q, hq, hq'⟩ := exists_rat_btwn hlt
      have hxq : x ≤ q := (hx ⟨(a, q), ha.le, hq.le⟩).2
      exact hxq.not_gt ((Limited.ratCast q).lt h (by rwa [st_ratCast]))
    · by_contra! hlt
      obtain ⟨q, hq, hq'⟩ := exists_rat_btwn hlt
      have hqx : (q : M.R) ≤ x := (hx ⟨(q, b), hq'.le, hb.le⟩).1
      exact hqx.not_gt (h.lt (.ratCast q) (by rwa [st_ratCast]))
  case std0 =>
    dsimp only [code0, Shallow.pred, Shallow.F.all, Shallow.F.ex, Shallow.F.eq, Shallow.F.truth, Shallow.F.like, Shallow.F.imp, Shallow.F.and, Shallow.F.or, Shallow.F.iff, Shallow.F.true, Shallow.F.false, Shallow.T.app, Shallow.T.var, Shallow.T.fn, Shallow.V.zero, Shallow.V.succ, std, Fam.arr, Fam.nat, Fam.int, Fam.rat, Fam.real, Fam.prop]
    exact fun _ a b => ⟨fun x => a ≤ x ∧ x ≤ b, fun _ => Iff.rfl⟩

end OAI.NumberTheory.EffectiveVojta.ManySortedModel
