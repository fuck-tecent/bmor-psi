import Mathlib
import Conjectures.Goldbach.OaiDec12B14AlgebraicindependentLogarithms.B14P045
import Conjectures.Goldbach.OaiDec12B14AlgebraicindependentLogarithms.B14P038
import Conjectures.Goldbach.OaiDec12B14AlgebraicindependentLogarithms.B14Scale
import Conjectures.Goldbach.OaiDec12B14AlgebraicindependentLogarithms.B14P039
import Conjectures.Goldbach.OaiDec12B14AlgebraicindependentLogarithms.B14P036
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore
-- OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0 (see LICENSE).
-- Modified for version 4.36.0. Merged, pruned and adapted for B14. Expanded bound proofs into ordinary terms.

private def boundNat0 : ℕ := 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def boundNat1 : ℕ := 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

-- Tensor.Diagonal.PhaseASpeed
section
section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open Codec

abbrev Scale.loomBudget (s : Scale) := s.B (10^20)

namespace Loom

variable {s : Scale}


structure Fast (L : Loom s) (row : Codec L.R) : Prop where
  dim : Nat.card L.D ≤ s.B 1
  row_fast : row.Fast (s.mesoWidth) (s.loomBudget)
  test : Test (s.mesoWidth) row.env.src (s.loomBudget) L.test
  mark : Bit (s.mesoWidth) row.src (s.loomBudget) L.mark
  label : (Soup.inputCodec s).Easy (s.mesoWidth) row.src (s.loomBudget) L.label
  weight : Digits (s.mesoWidth) row.src (s.loomBudget) L.weight
  exp : Digits (s.mesoWidth) row.src (s.loomBudget) L.exp
  exp_small (r) : (L.exp r).natAbs ≤ 2^(s.loomBudget)
  charge (d) : Digits (s.mesoWidth) row.src (s.loomBudget) (fun r => L.charge r d)
  charge_small (r d) : (L.charge r d).natAbs ≤ 2^(s.loomBudget)

variable {L : Loom s} {row : Codec L.R}


private theorem row_fast (h : L.Fast row) (P : L.CutParams)
    (hn : ∀ {σ : Type} {S : Signals σ} {f : σ → L.R}, row.Easy (s.mesoWidth) S 0 f →
      ((Codec.fin s.mesoNames)).Easy (s.mesoWidth) S 0 (fun i => P.name (f i))) :
    (((row.prod P.sep.codec).env).subtype P.good).Fast (s.mesoWidth) (s.B (10^200)) := by
  let σ := Env P.Color
  let src := (row.prod P.sep.codec).env.src
  have self : (row.prod P.sep.codec).env.Easy (s.mesoWidth) src 0 id := .id _
  have first : row.env.Easy (s.mesoWidth) src 0 (fun e : σ => e.map Prod.fst) :=
    easy_env_iff.mpr ⟨self.self.fst, fun i => (self.nbr i).fst.fst.prod (self.nbr i).snd⟩
  have second : (((Codec.fin s.mesoNames)).prod P.sep.codec).env.Easy (s.mesoWidth) src 0
      (fun e : σ => e.map fun p => (P.name p.1,p.2)) :=
    easy_env_iff.mpr ⟨(hn self.self.fst).prod self.self.snd, fun i =>
      ((hn (self.nbr i).fst.fst).prod (self.nbr i).fst.snd).prod (self.nbr i).snd⟩
  have t := (h.test.comp first).and (P.sep.test_easy.comp second)
  exact (((h.row_fast.prod P.sep.fast).env).subtype t).mono (by
    simp only [Nat.mul_zero, Nat.zero_add]; exact (let bdPrf0 := (R_add s true (s.loomBudget + s.mesoBudget) 1 ⟨0,boundNat0,0,2⟩ 2 1 (R_add s true s.loomBudget s.mesoBudget ⟨0,boundNat0,0,1⟩ 1 1 (R_trans true s.loomBudget (v s ⟨0,100000000000000000000,0,1⟩) (v s ⟨0,boundNat0,0,1⟩) (R_of_eq true (s.B (10 ^ 20)) (v s ⟨0,100000000000000000000,0,1⟩) (v_B s 100000000000000000000)) (Nat.le_of_lt (lt_of_dom s ⟨0,100000000000000000000,0,1⟩ ⟨0,boundNat0,0,1⟩ (Eq.refl true)))) (R_of_eq true (s.B (10 ^ 100)) (v s ⟨0,boundNat0,0,1⟩) (v_B s boundNat0))) (R_trans true 1 (v s ⟨0,0,0,1⟩) (v s ⟨0,boundNat0,0,1⟩) (R_of_eq true 1 (v s ⟨0,0,0,1⟩) (v_lit s 1)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,boundNat0,0,1⟩ (Eq.refl true))))); Nat.le_trans (R_add s true (5 * (s.loomBudget + s.mesoBudget + 1) + 24 + (s.loomBudget + s.mesoBudget + 1)) 1 ⟨0,boundNat0,0,19⟩ 19 1 (R_add s true (5 * (s.loomBudget + s.mesoBudget + 1) + 24) (s.loomBudget + s.mesoBudget + 1) ⟨0,boundNat0,0,16⟩ 16 3 (R_add s true (5 * (s.loomBudget + s.mesoBudget + 1)) 24 ⟨0,boundNat0,0,15⟩ 15 1 (BoundCore.R_mul s true 5 (s.loomBudget + s.mesoBudget + 1) ⟨0,0,0,5⟩ ⟨0,boundNat0,0,3⟩ (R_of_eq true 5 (v s ⟨0,0,0,5⟩) (v_lit s 5)) bdPrf0) (R_trans true 24 (v s ⟨0,0,0,24⟩) (v s ⟨0,boundNat0,0,1⟩) (R_of_eq true 24 (v s ⟨0,0,0,24⟩) (v_lit s 24)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,24⟩ ⟨0,boundNat0,0,1⟩ (Eq.refl true))))) bdPrf0) (R_trans true 1 (v s ⟨0,0,0,1⟩) (v s ⟨0,boundNat0,0,1⟩) (R_of_eq true 1 (v s ⟨0,0,0,1⟩) (v_lit s 1)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,boundNat0,0,1⟩ (Eq.refl true))))) (Nat.le_trans (Nat.le_of_lt (lt_of_dom s ⟨0,boundNat0,0,20⟩ ⟨0,boundNat1,0,1⟩ (Eq.refl true))) (R_of_eq false (s.B (10 ^ 200)) (v s ⟨0,boundNat1,0,1⟩) (v_B s boundNat1)))))

private theorem ticket_easy {σ : Type} {S : Signals σ} {b : σ → Bool} {a : σ → s.pid × Bool}
    (hb : Bit (s.mesoWidth) S (s.loomBudget) b) (ha : (Soup.inputCodec s).Easy (s.mesoWidth) S (s.loomBudget) a)
    (v : Bool → ℤ) (hv : ∀ i, (v i).natAbs ≤ 1) :
    ((bool.prod (Soup.inputCodec s))).Emits (s.mesoWidth) S ((s.loomBudget)+1+((s.loomBudget)+1)) (fun x => ticket (v (b x)) (a x)) := by
  have key (p : Bool) : ((bool.prod (Soup.inputCodec s))).Easy (s.mesoWidth) S ((s.loomBudget)+1) (fun x => (p,a x)) :=
    Easy.prod (.const _) (ha.mono (Nat.le_succ _))
  have bound (i) : (v i).natAbs ≤ 2^((s.loomBudget)+1) := (hv i).trans (Nat.one_le_pow _ _ (by decide))
  exact Emits.add
    (.single (key true) (fun i => hb.map (fun j => (v j).testBit i))
      (fun x => bound _) (Nat.zero_lt_succ _))
    (.single (key false) (fun i => hb.map (fun j => (-v j).testBit i))
      (fun x => by simpa using bound (b x)) (Nat.zero_lt_succ _))

private theorem tiny_fast (h : L.Fast row) : (tiny L.D).Fast (s.mesoWidth) (s.loomBudget) := by
  have len : (tiny L.D).len ≤ s.B 1 := by
    rw [len_tiny, Nat.clog_le_iff_le_pow (by decide)]
    exact h.dim.trans Nat.lt_two_pow_self.le
  exact (fast_short (len.trans ((show s.B 1 ≤ (s.mesoWidth) by exact (Nat.le_trans (R_of_eq true (s.B 1) (v s ⟨0,1,0,1⟩) (v_B s 1)) (Nat.le_trans (Nat.le_of_lt (lt_of_dom s ⟨0,1,0,1⟩ ⟨0,1000,0,1⟩ (Eq.refl true))) (R_of_eq false (s.B 1000) (v s ⟨0,1000,0,1⟩) (v_B s 1000))))).trans
    (le_max_right ..)))).mono (by exact (Nat.le_trans (R_add s true (tiny L.D).len 1 ⟨0,1,0,1⟩ 1 1 (R_trans true (tiny L.D).len (s.B 1) (v s ⟨0,1,0,1⟩) len (R_of_eq true (s.B 1) (v s ⟨0,1,0,1⟩) (v_B s 1))) (R_trans true 1 (v s ⟨0,0,0,1⟩) (v s ⟨0,1,0,1⟩) (R_of_eq true 1 (v s ⟨0,0,0,1⟩) (v_lit s 1)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,1,0,1⟩ (Eq.refl true))))) (Nat.le_trans (Nat.le_of_lt (lt_of_dom s ⟨0,1,0,2⟩ ⟨0,100000000000000000000,0,1⟩ (Eq.refl true))) (R_of_eq false (s.B (10 ^ 20)) (v s ⟨0,100000000000000000000,0,1⟩) (v_B s 100000000000000000000)))))

private theorem fastA (h : L.Fast row) (P : L.CutParams)
    (hn : ∀ {σ : Type} {S : Signals σ} {f : σ → L.R}, row.Easy (s.mesoWidth) S 0 f →
      ((Codec.fin s.mesoNames)).Easy (s.mesoWidth) S 0 (fun i => P.name (f i))) :
    P.soup.FastA := by
  let color := row.prod P.sep.codec
  let dart := color.prod port
  let rowC := color.env.subtype P.good
  let coord := ((bool.prod (Soup.inputCodec s))).sum ((tiny L.D).sum (dart.prod dart))
  have rk : row.len * 0 + (s.loomBudget) ≤ (s.loomBudget) := by rw [Nat.mul_zero, Nat.zero_add]
  have kc : (s.loomBudget) ≤ (s.B (10^200)) := by exact (Nat.le_trans (R_of_eq true (s.B (10 ^ 20)) (v s ⟨0,100000000000000000000,0,1⟩) (v_B s 100000000000000000000)) (Nat.le_trans (Nat.le_of_lt (lt_of_dom s ⟨0,100000000000000000000,0,1⟩ ⟨0,boundNat1,0,1⟩ (Eq.refl true))) (R_of_eq false (s.B (10 ^ 200)) (v s ⟨0,boundNat1,0,1⟩) (v_B s boundNat1))))
  have input : rowC.Easy (s.mesoWidth) rowC.src 0 id := .id _
  have self : color.env.Easy (s.mesoWidth) rowC.src 0 (fun r : P.Row => r.val) := input.val
  have base : row.Easy (s.mesoWidth) rowC.src 0 P.base := self.self.fst
  refine ⟨{
    row := rowC
    key := (Codec.fin s.mesoNames)
    coord := coord
    row_fast := row_fast h P hn
    key_fast := ?_
    coord_fast := ?_
    key_easy := (P.sep.key_easy.comp self.self.snd).mono (by
      rw [Nat.mul_zero, Nat.zero_add]; exact (Nat.le_trans (R_of_eq true (s.B (10 ^ 100)) (v s ⟨0,boundNat0,0,1⟩) (v_B s boundNat0)) (Nat.le_trans (Nat.le_of_lt (lt_of_dom s ⟨0,boundNat0,0,1⟩ ⟨0,boundNat1,0,1⟩ (Eq.refl true))) (R_of_eq false (s.B (10 ^ 200)) (v s ⟨0,boundNat1,0,1⟩) (v_B s boundNat1)))))
    threshold_easy := .const false
    weight_easy := (h.weight.comp base).mono (rk.trans kc)
    exp_small := fun r => (h.exp_small _).trans (Nat.pow_le_pow_right (by decide) kc)
    exp_easy := (h.exp.comp base).mono (rk.trans kc)
    charge_emits := ?_
    ext_emits := ?_
  }⟩
  · have clog : Nat.clog 2 s.mesoNames ≤ s.loomBudget :=
      (Nat.clog_le_iff_le_pow (by decide)).mpr le_rfl
    exact (fast_fin _).mono (by exact (Nat.le_trans (BoundCore.R_mul s true (Nat.clog 2 s.mesoNames + 3) 3 ⟨0,100000000000000000000,0,2⟩ ⟨0,0,0,3⟩ (R_add s true (Nat.clog 2 s.mesoNames) 3 ⟨0,100000000000000000000,0,1⟩ 1 1 (R_trans true (Nat.clog 2 s.mesoNames) s.loomBudget (v s ⟨0,100000000000000000000,0,1⟩) clog (R_of_eq true (s.B (10 ^ 20)) (v s ⟨0,100000000000000000000,0,1⟩) (v_B s 100000000000000000000))) (R_trans true 3 (v s ⟨0,0,0,3⟩) (v s ⟨0,100000000000000000000,0,1⟩) (R_of_eq true 3 (v s ⟨0,0,0,3⟩) (v_lit s 3)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,3⟩ ⟨0,100000000000000000000,0,1⟩ (Eq.refl true))))) (R_of_eq true 3 (v s ⟨0,0,0,3⟩) (v_lit s 3))) (Nat.le_trans (Nat.le_of_lt (lt_of_dom s ⟨0,100000000000000000000,0,6⟩ ⟨0,boundNat1,0,1⟩ (Eq.refl true))) (R_of_eq false (s.B (10 ^ 200)) (v s ⟨0,boundNat1,0,1⟩) (v_B s boundNat1)))))
  · have r : ((bool.prod (Soup.inputCodec s))).Fast (s.mesoWidth) (s.loomBudget) :=
      (fast_bool.prod ((fast_word _).prod fast_bool)).mono (by rw [Nat.card_fin]; exact (let bdPrf0 := (R_trans true 1 (v s ⟨0,0,0,1⟩) (v s ⟨0,1000000,0,1⟩) (R_of_eq true 1 (v s ⟨0,0,0,1⟩) (v_lit s 1)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,1000000,0,1⟩ (Eq.refl true)))); Nat.le_trans (R_add s true (1 + (s.L + 1 + 1)) 1 ⟨0,1000000,0,4⟩ 4 1 (R_add s true 1 (s.L + 1 + 1) ⟨0,1000000,0,1⟩ 1 3 bdPrf0 (R_add s true (s.L + 1) 1 ⟨0,1000000,0,2⟩ 2 1 (R_add s true s.L 1 ⟨0,1000000,0,1⟩ 1 1 (R_of_eq true (s.B 1000000) (v s ⟨0,1000000,0,1⟩) (v_B s 1000000)) bdPrf0) bdPrf0)) bdPrf0) (Nat.le_trans (Nat.le_of_lt (lt_of_dom s ⟨0,1000000,0,5⟩ ⟨0,100000000000000000000,0,1⟩ (Eq.refl true))) (R_of_eq false (s.B (10 ^ 20)) (v s ⟨0,100000000000000000000,0,1⟩) (v_B s 100000000000000000000)))))
    have d := (h.row_fast.prod P.sep.fast).prod fast_port
    exact (r.sum ((tiny_fast h).sum (d.prod d))).mono (by exact (let bdPrf0 := (R_add s true (s.loomBudget + s.mesoBudget + 1 + 3) 1 ⟨0,boundNat0,0,4⟩ 4 1 (R_add s true (s.loomBudget + s.mesoBudget + 1) 3 ⟨0,boundNat0,0,3⟩ 3 1 (R_add s true (s.loomBudget + s.mesoBudget) 1 ⟨0,boundNat0,0,2⟩ 2 1 (R_add s true s.loomBudget s.mesoBudget ⟨0,boundNat0,0,1⟩ 1 1 (R_trans true s.loomBudget (v s ⟨0,100000000000000000000,0,1⟩) (v s ⟨0,boundNat0,0,1⟩) (R_of_eq true (s.B (10 ^ 20)) (v s ⟨0,100000000000000000000,0,1⟩) (v_B s 100000000000000000000)) (Nat.le_of_lt (lt_of_dom s ⟨0,100000000000000000000,0,1⟩ ⟨0,boundNat0,0,1⟩ (Eq.refl true)))) (R_of_eq true (s.B (10 ^ 100)) (v s ⟨0,boundNat0,0,1⟩) (v_B s boundNat0))) (R_trans true 1 (v s ⟨0,0,0,1⟩) (v s ⟨0,boundNat0,0,1⟩) (R_of_eq true 1 (v s ⟨0,0,0,1⟩) (v_lit s 1)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,boundNat0,0,1⟩ (Eq.refl true))))) (R_trans true 3 (v s ⟨0,0,0,3⟩) (v s ⟨0,boundNat0,0,1⟩) (R_of_eq true 3 (v s ⟨0,0,0,3⟩) (v_lit s 3)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,3⟩ ⟨0,boundNat0,0,1⟩ (Eq.refl true))))) (R_trans true 1 (v s ⟨0,0,0,1⟩) (v s ⟨0,boundNat0,0,1⟩) (R_of_eq true 1 (v s ⟨0,0,0,1⟩) (v_lit s 1)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,boundNat0,0,1⟩ (Eq.refl true))))); let bdPrf1 := (R_trans true s.loomBudget (v s ⟨0,100000000000000000000,0,1⟩) (v s ⟨0,boundNat0,0,1⟩) (R_of_eq true (s.B (10 ^ 20)) (v s ⟨0,100000000000000000000,0,1⟩) (v_B s 100000000000000000000)) (Nat.le_of_lt (lt_of_dom s ⟨0,100000000000000000000,0,1⟩ ⟨0,boundNat0,0,1⟩ (Eq.refl true)))); let bdPrf2 := (R_trans true 5 (v s ⟨0,0,0,5⟩) (v s ⟨0,boundNat0,0,1⟩) (R_of_eq true 5 (v s ⟨0,0,0,5⟩) (v_lit s 5)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,5⟩ ⟨0,boundNat0,0,1⟩ (Eq.refl true)))); Nat.le_trans (R_add s true (3 * (s.loomBudget + (3 * (s.loomBudget + (s.loomBudget + s.mesoBudget + 1 + 3 + 1 + (s.loomBudget + s.mesoBudget + 1 + 3 + 1) + 1)) + 5))) 5 ⟨0,boundNat0,0,114⟩ 114 1 (BoundCore.R_mul s true 3 (s.loomBudget + (3 * (s.loomBudget + (s.loomBudget + s.mesoBudget + 1 + 3 + 1 + (s.loomBudget + s.mesoBudget + 1 + 3 + 1) + 1)) + 5)) ⟨0,0,0,3⟩ ⟨0,boundNat0,0,38⟩ (R_of_eq true 3 (v s ⟨0,0,0,3⟩) (v_lit s 3)) (R_add s true s.loomBudget (3 * (s.loomBudget + (s.loomBudget + s.mesoBudget + 1 + 3 + 1 + (s.loomBudget + s.mesoBudget + 1 + 3 + 1) + 1)) + 5) ⟨0,boundNat0,0,1⟩ 1 37 bdPrf1 (R_add s true (3 * (s.loomBudget + (s.loomBudget + s.mesoBudget + 1 + 3 + 1 + (s.loomBudget + s.mesoBudget + 1 + 3 + 1) + 1))) 5 ⟨0,boundNat0,0,36⟩ 36 1 (BoundCore.R_mul s true 3 (s.loomBudget + (s.loomBudget + s.mesoBudget + 1 + 3 + 1 + (s.loomBudget + s.mesoBudget + 1 + 3 + 1) + 1)) ⟨0,0,0,3⟩ ⟨0,boundNat0,0,12⟩ (R_of_eq true 3 (v s ⟨0,0,0,3⟩) (v_lit s 3)) (R_add s true s.loomBudget (s.loomBudget + s.mesoBudget + 1 + 3 + 1 + (s.loomBudget + s.mesoBudget + 1 + 3 + 1) + 1) ⟨0,boundNat0,0,1⟩ 1 11 bdPrf1 (R_add s true (s.loomBudget + s.mesoBudget + 1 + 3 + 1 + (s.loomBudget + s.mesoBudget + 1 + 3 + 1)) 1 ⟨0,boundNat0,0,10⟩ 10 1 (R_add s true (s.loomBudget + s.mesoBudget + 1 + 3 + 1) (s.loomBudget + s.mesoBudget + 1 + 3 + 1) ⟨0,boundNat0,0,5⟩ 5 5 bdPrf0 bdPrf0) (R_trans true 1 (v s ⟨0,0,0,1⟩) (v s ⟨0,boundNat0,0,1⟩) (R_of_eq true 1 (v s ⟨0,0,0,1⟩) (v_lit s 1)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,boundNat0,0,1⟩ (Eq.refl true))))))) bdPrf2))) bdPrf2) (Nat.le_trans (Nat.le_of_lt (lt_of_dom s ⟨0,boundNat0,0,115⟩ ⟨0,boundNat1,0,1⟩ (Eq.refl true))) (R_of_eq false (s.B (10 ^ 200)) (v s ⟨0,boundNat1,0,1⟩) (v_B s boundNat1)))))
  · let := Fintype.ofFinite L.D
    have m := ticket_easy ((h.mark.comp base).mono rk) ((h.label.comp base).mono rk)
      (fun b => if b then 1 else 0) (by decide)
    have c : (tiny L.D).Emits (s.mesoWidth) rowC.src (s.loomBudget) (fun r => L.charge (P.base r)) :=
      Emits.dense (fun d => ((h.charge d).comp base).mono rk)
        (fun r d => h.charge_small _ _) (by rw [← Nat.card_eq_fintype_card]; exact (Nat.le_trans (R_trans true (Nat.card L.D) (s.B 1) (v s ⟨0,1,0,1⟩) h.dim (R_of_eq true (s.B 1) (v s ⟨0,1,0,1⟩) (v_B s 1))) (Nat.le_trans (Nat.le_of_lt (lt_of_dom s ⟨0,1,0,1⟩ ⟨0,100000000000000000000,0,1⟩ (Eq.refl true))) (R_of_eq false (s.B (10 ^ 20)) (v s ⟨0,100000000000000000000,0,1⟩) (v_B s 100000000000000000000)))))
    have p (i) : (dart.prod dart).Easy (s.mesoWidth) rowC.src 1 (fun r => P.sock r i) :=
      ((self.self.prod (.const i)).prod (self.nbr i)).mono (by decide)
    exact (m.sumElim (c.sumElim (emits_socketCharge p le_rfl))).mono (by exact (let bdPrf0 := (R_add s true s.loomBudget 1 ⟨0,100000000000000000000,0,1⟩ 1 1 (R_of_eq true (s.B (10 ^ 20)) (v s ⟨0,100000000000000000000,0,1⟩) (v_B s 100000000000000000000)) (R_trans true 1 (v s ⟨0,0,0,1⟩) (v s ⟨0,100000000000000000000,0,1⟩) (R_of_eq true 1 (v s ⟨0,0,0,1⟩) (v_lit s 1)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,100000000000000000000,0,1⟩ (Eq.refl true))))); Nat.le_trans (R_add s true (s.loomBudget + 1 + (s.loomBudget + 1)) (s.loomBudget + 4 * (1 + 1)) ⟨0,100000000000000000000,0,4⟩ 4 2 (R_add s true (s.loomBudget + 1) (s.loomBudget + 1) ⟨0,100000000000000000000,0,2⟩ 2 2 bdPrf0 bdPrf0) (R_add s true s.loomBudget (4 * (1 + 1)) ⟨0,100000000000000000000,0,1⟩ 1 1 (R_of_eq true (s.B (10 ^ 20)) (v s ⟨0,100000000000000000000,0,1⟩) (v_B s 100000000000000000000)) (R_trans true (4 * (1 + 1)) (v s ⟨0,0,0,8⟩) (v s ⟨0,100000000000000000000,0,1⟩) (BoundCore.R_mul s true 4 (1 + 1) ⟨0,0,0,4⟩ ⟨0,0,0,2⟩ (R_of_eq true 4 (v s ⟨0,0,0,4⟩) (v_lit s 4)) (R_add s true 1 1 ⟨0,0,0,1⟩ 1 1 (R_of_eq true 1 (v s ⟨0,0,0,1⟩) (v_lit s 1)) (R_of_eq true 1 (v s ⟨0,0,0,1⟩) (v_lit s 1)))) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,8⟩ ⟨0,100000000000000000000,0,1⟩ (Eq.refl true)))))) (Nat.le_trans (Nat.le_of_lt (lt_of_dom s ⟨0,100000000000000000000,0,6⟩ ⟨0,boundNat1,0,1⟩ (Eq.refl true))) (R_of_eq false (s.B (10 ^ 200)) (v s ⟨0,boundNat1,0,1⟩) (v_B s boundNat1)))))
  · exact ((ticket_easy (.const true) (.id _) (fun _ => -1) (by decide)).inl _).mono
      (by exact (Nat.le_trans (R_add s true (s.loomBudget + 1) (s.loomBudget + 1) ⟨0,100000000000000000000,0,2⟩ 2 2 (R_add s true s.loomBudget 1 ⟨0,100000000000000000000,0,1⟩ 1 1 (R_of_eq true (s.B (10 ^ 20)) (v s ⟨0,100000000000000000000,0,1⟩) (v_B s 100000000000000000000)) (R_trans true 1 (v s ⟨0,0,0,1⟩) (v s ⟨0,100000000000000000000,0,1⟩) (R_of_eq true 1 (v s ⟨0,0,0,1⟩) (v_lit s 1)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,100000000000000000000,0,1⟩ (Eq.refl true))))) (R_add s true s.loomBudget 1 ⟨0,100000000000000000000,0,1⟩ 1 1 (R_of_eq true (s.B (10 ^ 20)) (v s ⟨0,100000000000000000000,0,1⟩) (v_B s 100000000000000000000)) (R_trans true 1 (v s ⟨0,0,0,1⟩) (v s ⟨0,100000000000000000000,0,1⟩) (R_of_eq true 1 (v s ⟨0,0,0,1⟩) (v_lit s 1)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,100000000000000000000,0,1⟩ (Eq.refl true)))))) (Nat.le_trans (Nat.le_of_lt (lt_of_dom s ⟨0,100000000000000000000,0,4⟩ ⟨0,boundNat1,0,1⟩ (Eq.refl true))) (R_of_eq false (s.B (10 ^ 200)) (v s ⟨0,boundNat1,0,1⟩) (v_B s boundNat1)))))

theorem exists_soup [HasMeso] (h : L.Fast row) (hr : L.Regular) :
    ∃ A : Soup s, A.SmallA ∧ A.FastA ∧ ∀ x, A.val x = L.val x := by
  have hm : 2^row.len ≤ s.mesoNames :=
    Nat.pow_le_pow_right (by decide) h.row_fast.len_le
  obtain ⟨sep⟩ := HasMeso.scheme s
  let P : L.CutParams := ⟨sep, row.embedFin hm⟩
  exact ⟨P.soup, P.smallA hr h.dim, fastA h P ((easy_embedFin_iff hm).mpr), P.soup_val hr⟩

end Loom

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

-- Tensor.Diagonal.PhaseALoomHost
section
section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace Bus

variable {s : Scale}

structure Small (B : Bus s) : Prop where
  dim : Nat.card B.D ≤ s.B 1
  rows : Nat.card B.kit.R ≤ 2^(s.B 200)
  charge (r : B.kit.R) (d : B.D) : |B.kit.charge r d| ≤ 2^(s.B 1)
  slope (d : B.D) : |B.gate.slope d| ≤ 1
  limit (d : B.D) : |B.gate.limit d| ≤ s.D

variable {B : Bus s}

open Codec

abbrev recordCodec (B : Bus s) : Codec B.Record :=
  s.headerCodec.prod (tiny _)

namespace Small


theorem tile_len (h : B.Small) : (tiny B.kit.R).len ≤ s.B 200 := by
  rw [len_tiny, Nat.clog_le_iff_le_pow (by decide)]
  exact h.rows

theorem narrow (h : B.Small) : (tiny B.kit.R).len ≤ max 4 (s.mesoWidth) :=
  le_trans (by exact (Nat.le_trans (R_trans true (tiny B.kit.R).len (s.B 200) (v s ⟨0,200,0,1⟩) (tile_len h) (R_of_eq true (s.B 200) (v s ⟨0,200,0,1⟩) (v_B s 200))) (Nat.le_trans (Nat.le_of_lt (lt_of_dom s ⟨0,200,0,1⟩ ⟨0,1000,0,1⟩ (Eq.refl true))) (R_of_eq false (s.B 1000) (v s ⟨0,1000,0,1⟩) (v_B s 1000))))) (le_max_right _ (s.mesoWidth))

variable {σ : Type} {S : Signals σ}

theorem preamble (h : B.Small) {r : σ → B.Record} (hr : B.recordCodec.Easy (s.mesoWidth) S 0 r) :
    Test (s.mesoWidth) S (s.B (10^9)) (fun x => B.Preamble (r x)) := by
  have first (a) : Bit (s.mesoWidth) S 0 (fun x => s.headerBit (r x).1 a) := hr.fst _
  let check (a) := (hr.snd.gate_test h.narrow (fun t => B.kit.terminal t = some (s.early a))).imp
    ((hr.snd.gate h.narrow B.kit.bit).eq (first a))
  have hl : s.headerLen ≤ 3*s.L+2 := s.header_len
  exact (Test.all check).mono (by
    rw [Nat.card_fin, Nat.mul_zero]
    exact (let bdPrf0 := (R_add s true 0 1 ⟨0,0,0,0⟩ 0 1 (R_of_eq true 0 (v s ⟨0,0,0,0⟩) (v_lit s 0)) (R_of_eq true 1 (v s ⟨0,0,0,1⟩) (v_lit s 1))); Nat.le_trans (BoundCore.R_mul s true s.headerLen (0 + 1 + (0 + 1 + 0 + 1) + 1 + 1) ⟨0,1000000,0,4⟩ ⟨0,0,0,5⟩ (R_trans true s.headerLen (3 * s.L + 2) (v s ⟨0,1000000,0,4⟩) hl (R_add s true (3 * s.L) 2 ⟨0,1000000,0,3⟩ 3 1 (BoundCore.R_mul s true 3 s.L ⟨0,0,0,3⟩ ⟨0,1000000,0,1⟩ (R_of_eq true 3 (v s ⟨0,0,0,3⟩) (v_lit s 3)) (R_of_eq true (s.B 1000000) (v s ⟨0,1000000,0,1⟩) (v_B s 1000000))) (R_trans true 2 (v s ⟨0,0,0,2⟩) (v s ⟨0,1000000,0,1⟩) (R_of_eq true 2 (v s ⟨0,0,0,2⟩) (v_lit s 2)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,2⟩ ⟨0,1000000,0,1⟩ (Eq.refl true)))))) (R_add s true (0 + 1 + (0 + 1 + 0 + 1) + 1) 1 ⟨0,0,0,4⟩ 4 1 (R_add s true (0 + 1 + (0 + 1 + 0 + 1)) 1 ⟨0,0,0,3⟩ 3 1 (R_add s true (0 + 1) (0 + 1 + 0 + 1) ⟨0,0,0,1⟩ 1 2 bdPrf0 (R_add s true (0 + 1 + 0) 1 ⟨0,0,0,1⟩ 1 1 (R_add s true (0 + 1) 0 ⟨0,0,0,1⟩ 1 0 bdPrf0 (R_of_eq true 0 (v s ⟨0,0,0,0⟩) (v_lit s 0))) (R_of_eq true 1 (v s ⟨0,0,0,1⟩) (v_lit s 1)))) (R_of_eq true 1 (v s ⟨0,0,0,1⟩) (v_lit s 1))) (R_of_eq true 1 (v s ⟨0,0,0,1⟩) (v_lit s 1)))) (Nat.le_trans (Nat.le_of_lt (lt_of_dom s ⟨0,1000000,0,20⟩ ⟨0,1000000000,0,1⟩ (Eq.refl true))) (R_of_eq false (s.B (10 ^ 9)) (v s ⟨0,1000000000,0,1⟩) (v_B s 1000000000)))))

theorem link (h : B.Small) {d d' : σ → Dart B.Record}
    (hd : (B.recordCodec.prod port).Easy (s.mesoWidth) S 0 d)
    (hd' : (B.recordCodec.prod port).Easy (s.mesoWidth) S 0 d') :
    Test (s.mesoWidth) S (s.B (10^10)) (fun x => B.Linked (d x) (d' x)) := by
  have tiles := (hd.fst.snd.prod hd.snd).prod (hd'.fst.snd.prod hd'.snd)
  have hr := hd.fst.fst
  have hr' := hd'.fst.fst
  have gate (p : Dart B.kit.R × Dart B.kit.R → Prop) :
      Test (s.mesoWidth) S 1 (fun x => p (B.forget (d x), B.forget (d' x))) :=
    (tiles.gate_test (by
      apply le_trans _ (le_max_right _ _)
      simp only [len_prod, len_port]
      change (tiny B.kit.R).len + 2 + ((tiny B.kit.R).len + 2) ≤ (s.mesoWidth)
      exact (Nat.le_trans (R_add s true ((tiny B.kit.R).len + 2) ((tiny B.kit.R).len + 2) ⟨0,200,0,2⟩ 2 2 (R_add s true (tiny B.kit.R).len 2 ⟨0,200,0,1⟩ 1 1 (R_trans true (tiny B.kit.R).len (s.B 200) (v s ⟨0,200,0,1⟩) (tile_len h) (R_of_eq true (s.B 200) (v s ⟨0,200,0,1⟩) (v_B s 200))) (R_trans true 2 (v s ⟨0,0,0,2⟩) (v s ⟨0,200,0,1⟩) (R_of_eq true 2 (v s ⟨0,0,0,2⟩) (v_lit s 2)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,2⟩ ⟨0,200,0,1⟩ (Eq.refl true))))) (R_add s true (tiny B.kit.R).len 2 ⟨0,200,0,1⟩ 1 1 (R_trans true (tiny B.kit.R).len (s.B 200) (v s ⟨0,200,0,1⟩) (tile_len h) (R_of_eq true (s.B 200) (v s ⟨0,200,0,1⟩) (v_B s 200))) (R_trans true 2 (v s ⟨0,0,0,2⟩) (v s ⟨0,200,0,1⟩) (R_of_eq true 2 (v s ⟨0,0,0,2⟩) (v_lit s 2)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,2⟩ ⟨0,200,0,1⟩ (Eq.refl true)))))) (Nat.le_trans (Nat.le_of_lt (lt_of_dom s ⟨0,200,0,4⟩ ⟨0,1000,0,1⟩ (Eq.refl true))) (R_of_eq false (s.B 1000) (v s ⟨0,1000,0,1⟩) (v_B s 1000))))) p).mono (by simp)
  have outer (i) :=
    (gate (fun a => B.Bridge a.1 a.2 i)).and
      ((hr'.fst.eq (s.easy_neighbor hr.fst i)).and (hr'.snd.snd.eq hr.snd.snd))
  have inner := (gate (fun a => B.Internal a.1 a.2)).and (hr'.eq hr)
  exact (inner.or (Test.ex outer)).mono (by
    rw [Nat.card_fin]
    exact (let bdPrf0 := (R_trans true 1 (v s ⟨0,0,0,1⟩) (v s ⟨0,1000000,0,1⟩) (R_of_eq true 1 (v s ⟨0,0,0,1⟩) (v_lit s 1)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,1000000,0,1⟩ (Eq.refl true)))); let bdPrf1 := (R_add s true (0 + 0) 2 ⟨0,0,0,0⟩ 0 2 (R_add s true 0 0 ⟨0,0,0,0⟩ 0 0 (R_of_eq true 0 (v s ⟨0,0,0,0⟩) (v_lit s 0)) (R_of_eq true 0 (v s ⟨0,0,0,0⟩) (v_lit s 0))) (R_of_eq true 2 (v s ⟨0,0,0,2⟩) (v_lit s 2))); let bdPrf2 := (R_of_eq true (s.B 1000000) (v s ⟨0,1000000,0,1⟩) (v_B s 1000000)); Nat.le_trans (R_add s true (1 + s.headerCodec.len * (0 + 0 + 2) + 1 + s.L * (1 + (s.pidCodec.len * (0 + (0 + 1) + 2) + s.pinCodec.len * (0 + 0 + 2) + 1) + 1 + 1)) 1 ⟨0,2000000,0,14⟩ 14 1 (R_add s true (1 + s.headerCodec.len * (0 + 0 + 2) + 1) (s.L * (1 + (s.pidCodec.len * (0 + (0 + 1) + 2) + s.pinCodec.len * (0 + 0 + 2) + 1) + 1 + 1)) ⟨0,2000000,0,1⟩ 1 13 (R_trans true (1 + s.headerCodec.len * (0 + 0 + 2) + 1) (v s ⟨0,1000000,0,10⟩) (v s ⟨0,2000000,0,1⟩) (R_add s true (1 + s.headerCodec.len * (0 + 0 + 2)) 1 ⟨0,1000000,0,9⟩ 9 1 (R_add s true 1 (s.headerCodec.len * (0 + 0 + 2)) ⟨0,1000000,0,1⟩ 1 8 bdPrf0 (BoundCore.R_mul s true s.headerCodec.len (0 + 0 + 2) ⟨0,1000000,0,4⟩ ⟨0,0,0,2⟩ (R_trans true s.headerCodec.len (3 * s.L + 2) (v s ⟨0,1000000,0,4⟩) (Scale.header_len s) (R_add s true (3 * s.L) 2 ⟨0,1000000,0,3⟩ 3 1 (BoundCore.R_mul s true 3 s.L ⟨0,0,0,3⟩ ⟨0,1000000,0,1⟩ (R_of_eq true 3 (v s ⟨0,0,0,3⟩) (v_lit s 3)) bdPrf2) (R_trans true 2 (v s ⟨0,0,0,2⟩) (v s ⟨0,1000000,0,1⟩) (R_of_eq true 2 (v s ⟨0,0,0,2⟩) (v_lit s 2)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,2⟩ ⟨0,1000000,0,1⟩ (Eq.refl true)))))) bdPrf1)) bdPrf0) (Nat.le_of_lt (lt_of_dom s ⟨0,1000000,0,10⟩ ⟨0,2000000,0,1⟩ (Eq.refl true)))) (BoundCore.R_mul s true s.L (1 + (s.pidCodec.len * (0 + (0 + 1) + 2) + s.pinCodec.len * (0 + 0 + 2) + 1) + 1 + 1) ⟨0,1000000,0,1⟩ ⟨0,1000000,0,13⟩ bdPrf2 (R_add s true (1 + (s.pidCodec.len * (0 + (0 + 1) + 2) + s.pinCodec.len * (0 + 0 + 2) + 1) + 1) 1 ⟨0,1000000,0,12⟩ 12 1 (R_add s true (1 + (s.pidCodec.len * (0 + (0 + 1) + 2) + s.pinCodec.len * (0 + 0 + 2) + 1)) 1 ⟨0,1000000,0,11⟩ 11 1 (R_add s true 1 (s.pidCodec.len * (0 + (0 + 1) + 2) + s.pinCodec.len * (0 + 0 + 2) + 1) ⟨0,1000000,0,1⟩ 1 10 bdPrf0 (R_add s true (s.pidCodec.len * (0 + (0 + 1) + 2) + s.pinCodec.len * (0 + 0 + 2)) 1 ⟨0,1000000,0,9⟩ 9 1 (R_add s true (s.pidCodec.len * (0 + (0 + 1) + 2)) (s.pinCodec.len * (0 + 0 + 2)) ⟨0,1000000,0,3⟩ 3 6 (BoundCore.R_mul s true s.pidCodec.len (0 + (0 + 1) + 2) ⟨0,1000000,0,1⟩ ⟨0,0,0,3⟩ (R_trans true s.pidCodec.len s.L (v s ⟨0,1000000,0,1⟩) (Eq.le (Scale.pid_len s)) bdPrf2) (R_add s true (0 + (0 + 1)) 2 ⟨0,0,0,1⟩ 1 2 (R_add s true 0 (0 + 1) ⟨0,0,0,0⟩ 0 1 (R_of_eq true 0 (v s ⟨0,0,0,0⟩) (v_lit s 0)) (R_add s true 0 1 ⟨0,0,0,0⟩ 0 1 (R_of_eq true 0 (v s ⟨0,0,0,0⟩) (v_lit s 0)) (R_of_eq true 1 (v s ⟨0,0,0,1⟩) (v_lit s 1)))) (R_of_eq true 2 (v s ⟨0,0,0,2⟩) (v_lit s 2)))) (BoundCore.R_mul s true s.pinCodec.len (0 + 0 + 2) ⟨0,1000000,0,3⟩ ⟨0,0,0,2⟩ (R_trans true s.pinCodec.len (2 * s.L + 1) (v s ⟨0,1000000,0,3⟩) (Scale.pin_len s) (R_add s true (2 * s.L) 1 ⟨0,1000000,0,2⟩ 2 1 (BoundCore.R_mul s true 2 s.L ⟨0,0,0,2⟩ ⟨0,1000000,0,1⟩ (R_of_eq true 2 (v s ⟨0,0,0,2⟩) (v_lit s 2)) bdPrf2) bdPrf0)) bdPrf1)) bdPrf0)) bdPrf0) bdPrf0))) (R_trans true 1 (v s ⟨0,0,0,1⟩) (v s ⟨0,2000000,0,1⟩) (R_of_eq true 1 (v s ⟨0,0,0,1⟩) (v_lit s 1)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,2000000,0,1⟩ (Eq.refl true))))) (Nat.le_trans (Nat.le_of_lt (lt_of_dom s ⟨0,2000000,0,15⟩ ⟨0,10000000000,0,1⟩ (Eq.refl true))) (R_of_eq false (s.B (10 ^ 10)) (v s ⟨0,10000000000,0,1⟩) (v_B s 10000000000)))))

theorem test (h : B.Small) :
    Test (s.mesoWidth) B.recordCodec.env.src (s.loomBudget) B.loom.test := by
  have hr : B.recordCodec.env.Easy (s.mesoWidth) B.recordCodec.env.src 0 id := .id _
  exact ((h.preamble hr.self).and
    (Test.all fun i => h.link (hr.self.prod (.const i)) (hr.nbr i))).mono (by
      rw [Nat.card_fin]; exact (let bdPrf0 := (R_trans true 1 (v s ⟨0,0,0,1⟩) (v s ⟨0,10000000000,0,1⟩) (R_of_eq true 1 (v s ⟨0,0,0,1⟩) (v_lit s 1)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,10000000000,0,1⟩ (Eq.refl true)))); Nat.le_trans (R_add s true (s.B (10 ^ 9) + 4 * (s.B (10 ^ 10) + 1)) 1 ⟨0,10000000000,0,9⟩ 9 1 (R_add s true (s.B (10 ^ 9)) (4 * (s.B (10 ^ 10) + 1)) ⟨0,10000000000,0,1⟩ 1 8 (R_trans true (s.B (10 ^ 9)) (v s ⟨0,1000000000,0,1⟩) (v s ⟨0,10000000000,0,1⟩) (R_of_eq true (s.B (10 ^ 9)) (v s ⟨0,1000000000,0,1⟩) (v_B s 1000000000)) (Nat.le_of_lt (lt_of_dom s ⟨0,1000000000,0,1⟩ ⟨0,10000000000,0,1⟩ (Eq.refl true)))) (BoundCore.R_mul s true 4 (s.B (10 ^ 10) + 1) ⟨0,0,0,4⟩ ⟨0,10000000000,0,2⟩ (R_of_eq true 4 (v s ⟨0,0,0,4⟩) (v_lit s 4)) (R_add s true (s.B (10 ^ 10)) 1 ⟨0,10000000000,0,1⟩ 1 1 (R_of_eq true (s.B (10 ^ 10)) (v s ⟨0,10000000000,0,1⟩) (v_B s 10000000000)) bdPrf0))) bdPrf0) (Nat.le_trans (Nat.le_of_lt (lt_of_dom s ⟨0,10000000000,0,10⟩ ⟨0,100000000000000000000,0,1⟩ (Eq.refl true))) (R_of_eq false (s.B (10 ^ 20)) (v s ⟨0,100000000000000000000,0,1⟩) (v_B s 100000000000000000000)))))

theorem pin_bound (i : s.Pin) : (i.val : ℤ).natAbs ≤ s.D := by
  simpa using Nat.le_of_lt_succ i.isLt

theorem step_bound (h : B.Small) (i : s.Pin) (d : B.D) :
    (B.gate.slope d * s.shift i).natAbs ≤ s.D := by
  rw [Int.natAbs_mul, Scale.shift, Int.natAbs_neg]
  have h₁ : (B.gate.slope d).natAbs ≤ 1 := by
    apply Int.ofNat_le.mp; simpa using h.slope d
  exact (Nat.mul_le_mul h₁ (pin_bound i)).trans_eq (Nat.one_mul _)

theorem offset_bound (h : B.Small) (i : s.Pin) (d : B.D) :
    (B.offset i d).natAbs ≤ s.D + s.D := by
  have h₂ : (B.gate.limit d).natAbs ≤ s.D := by
    apply Int.ofNat_le.mp; simpa using h.limit d
  exact (Int.natAbs_sub_le ..).trans (Nat.add_le_add (h.step_bound i d) h₂)

theorem charge_tile (h : B.Small) (t : B.kit.R) (d : B.D) :
    (B.kit.charge t d).natAbs ≤ 2^(s.B 1) := by
  have : ((B.kit.charge t d).natAbs : ℤ) ≤ ((2^(s.B 1) : ℕ) : ℤ) := by
    simpa using h.charge t d
  exact Int.ofNat_le.mp this

theorem exp_bound (h : B.Small) (r : B.Record) :
    (B.loom.exp r).natAbs ≤ 2^(s.B (10^9)) := by
  have hs : (B.bonus s.shift r).natAbs ≤ s.D := by
    rw [bonus]
    split
    · rw [Scale.shift, Int.natAbs_neg]
      exact pin_bound _
    · exact Nat.zero_le _
  exact (Int.natAbs_add_le ..).trans
    ((Nat.add_le_add hs (h.charge_tile ..)).trans (by exact (Nat.le_trans (R_trans true (s.D + 2 ^ s.B 1) (Nat.pow 2 ((v s ⟨0,1000000,0,2⟩).add 1)) (Nat.pow 2 (v s ⟨0,1000000,0,3⟩)) (L_add s.D (2 ^ s.B 1) (v s ⟨0,1000000,0,2⟩) (L_pow s true s.N 2 ⟨0,1000000,0,1⟩ ⟨0,0,0,2⟩ (R_of_eq true s.N (Nat.pow 2 (v s ⟨0,1000000,0,1⟩)) (L_N s)) (R_of_eq true 2 (v s ⟨0,0,0,2⟩) (v_lit s 2))) (R_trans true (2 ^ s.B 1) (Nat.pow 2 (v s ⟨0,1,0,1⟩)) (Nat.pow 2 (v s ⟨0,1000000,0,2⟩)) (L_pow s true 2 (s.B 1) ⟨0,0,0,1⟩ ⟨0,1,0,1⟩ (L_lit_hi s 2 1 (Eq.refl true)) (R_of_eq true (s.B 1) (v s ⟨0,1,0,1⟩) (v_B s 1))) (Nat.le_of_lt (two_lt (lt_of_dom s ⟨0,1,0,1⟩ ⟨0,1000000,0,2⟩ (Eq.refl true)))))) (R_two true ((v s ⟨0,1000000,0,2⟩).add 1) (v s ⟨0,1000000,0,3⟩) (R_add s true (v s ⟨0,1000000,0,2⟩) 1 ⟨0,1000000,0,2⟩ 2 1 (Nat.le_refl (v s ⟨0,1000000,0,2⟩)) (R_trans true 1 (v s ⟨0,0,0,1⟩) (v s ⟨0,1000000,0,1⟩) (R_of_eq true 1 (v s ⟨0,0,0,1⟩) (v_lit s 1)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,1000000,0,1⟩ (Eq.refl true))))))) (Nat.le_trans (Nat.le_of_lt (two_lt (lt_of_dom s ⟨0,1000000,0,3⟩ ⟨0,1000000000,0,1⟩ (Eq.refl true)))) (L_pow s false 2 (s.B (10 ^ 9)) ⟨0,0,0,1⟩ ⟨0,1000000000,0,1⟩ (L_lit_lo s 2 1 (Eq.refl true)) (R_of_eq false (s.B (10 ^ 9)) (v s ⟨0,1000000000,0,1⟩) (v_B s 1000000000)))))))

theorem charge_bound (h : B.Small) (r : B.Record) (d : B.D) :
    (B.loom.charge r d).natAbs ≤ 2^(s.B (10^9)) := by
  have hs : (B.bonus B.offset r d).natAbs ≤ s.D+s.D := by
    rw [bonus]
    split
    · exact h.offset_bound ..
    · exact Nat.zero_le _
  exact (Int.natAbs_add_le ..).trans
    ((Nat.add_le_add (h.charge_tile ..) hs).trans (by exact (let bdPrf0 := (R_trans true 1 (v s ⟨0,0,0,1⟩) (v s ⟨0,1000000,0,1⟩) (R_of_eq true 1 (v s ⟨0,0,0,1⟩) (v_lit s 1)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,1000000,0,1⟩ (Eq.refl true)))); let bdPrf1 := (L_pow s true s.N 2 ⟨0,1000000,0,1⟩ ⟨0,0,0,2⟩ (R_of_eq true s.N (Nat.pow 2 (v s ⟨0,1000000,0,1⟩)) (L_N s)) (R_of_eq true 2 (v s ⟨0,0,0,2⟩) (v_lit s 2))); Nat.le_trans (R_trans true (2 ^ s.B 1 + (s.D + s.D)) (Nat.pow 2 ((v s ⟨0,1000000,0,3⟩).add 1)) (Nat.pow 2 (v s ⟨0,1000000,0,4⟩)) (L_add (2 ^ s.B 1) (s.D + s.D) (v s ⟨0,1000000,0,3⟩) (R_trans true (2 ^ s.B 1) (Nat.pow 2 (v s ⟨0,1,0,1⟩)) (Nat.pow 2 (v s ⟨0,1000000,0,3⟩)) (L_pow s true 2 (s.B 1) ⟨0,0,0,1⟩ ⟨0,1,0,1⟩ (L_lit_hi s 2 1 (Eq.refl true)) (R_of_eq true (s.B 1) (v s ⟨0,1,0,1⟩) (v_B s 1))) (Nat.le_of_lt (two_lt (lt_of_dom s ⟨0,1,0,1⟩ ⟨0,1000000,0,3⟩ (Eq.refl true))))) (R_trans true (s.D + s.D) (Nat.pow 2 ((v s ⟨0,1000000,0,2⟩).add 1)) (Nat.pow 2 (v s ⟨0,1000000,0,3⟩)) (L_add s.D s.D (v s ⟨0,1000000,0,2⟩) bdPrf1 bdPrf1) (R_two true ((v s ⟨0,1000000,0,2⟩).add 1) (v s ⟨0,1000000,0,3⟩) (R_add s true (v s ⟨0,1000000,0,2⟩) 1 ⟨0,1000000,0,2⟩ 2 1 (Nat.le_refl (v s ⟨0,1000000,0,2⟩)) bdPrf0)))) (R_two true ((v s ⟨0,1000000,0,3⟩).add 1) (v s ⟨0,1000000,0,4⟩) (R_add s true (v s ⟨0,1000000,0,3⟩) 1 ⟨0,1000000,0,3⟩ 3 1 (Nat.le_refl (v s ⟨0,1000000,0,3⟩)) bdPrf0))) (Nat.le_trans (Nat.le_of_lt (two_lt (lt_of_dom s ⟨0,1000000,0,4⟩ ⟨0,1000000000,0,1⟩ (Eq.refl true)))) (L_pow s false 2 (s.B (10 ^ 9)) ⟨0,0,0,1⟩ ⟨0,1000000000,0,1⟩ (L_lit_lo s 2 1 (Eq.refl true)) (R_of_eq false (s.B (10 ^ 9)) (v s ⟨0,1000000000,0,1⟩) (v_B s 1000000000)))))))

theorem fast (h : B.Small) : B.loom.Fast B.recordCodec := by
  let src := B.recordCodec.src
  have r : B.recordCodec.Easy (s.mesoWidth) src 0 id := .id _
  have mark : Bit (s.mesoWidth) src 1 (fun t => B.marked t.2) :=
    (r.snd.gate h.narrow B.marked).mono (by rw [Nat.mul_zero])
  have anchor : Test (s.mesoWidth) src (s.B (10^9)) (fun t => B.marked t.2 ∧ t.1.1 = s.origin) :=
    (mark.test.and (r.fst.fst.eq_const s.origin)).mono (by
      rw [s.pid_len]
      exact (Nat.le_trans (R_add s true (1 + s.L * (0 + 2)) 1 ⟨0,1000000,0,3⟩ 3 1 (R_add s true 1 (s.L * (0 + 2)) ⟨0,1000000,0,1⟩ 1 2 (R_trans true 1 (v s ⟨0,0,0,1⟩) (v s ⟨0,1000000,0,1⟩) (R_of_eq true 1 (v s ⟨0,0,0,1⟩) (v_lit s 1)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,1000000,0,1⟩ (Eq.refl true)))) (BoundCore.R_mul s true s.L (0 + 2) ⟨0,1000000,0,1⟩ ⟨0,0,0,2⟩ (R_of_eq true (s.B 1000000) (v s ⟨0,1000000,0,1⟩) (v_B s 1000000)) (R_add s true 0 2 ⟨0,0,0,0⟩ 0 2 (R_of_eq true 0 (v s ⟨0,0,0,0⟩) (v_lit s 0)) (R_of_eq true 2 (v s ⟨0,0,0,2⟩) (v_lit s 2))))) (R_trans true 1 (v s ⟨0,0,0,1⟩) (v s ⟨0,1000000,0,1⟩) (R_of_eq true 1 (v s ⟨0,0,0,1⟩) (v_lit s 1)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,1000000,0,1⟩ (Eq.refl true))))) (Nat.le_trans (Nat.le_of_lt (lt_of_dom s ⟨0,1000000,0,4⟩ ⟨0,1000000000,0,1⟩ (Eq.refl true))) (R_of_eq false (s.B (10 ^ 9)) (v s ⟨0,1000000000,0,1⟩) (v_B s 1000000000)))))
  have shift : Digits (s.mesoWidth) src (s.B (10^10)) (fun t => s.shift t.1.2.2) :=
    (r.fst.snd.snd.fin_val.cast.neg (s.B (10^9))
      (fun _ => (pin_bound _).trans (by exact (Nat.le_trans (L_pow s true s.N 2 ⟨0,1000000,0,1⟩ ⟨0,0,0,2⟩ (R_of_eq true s.N (Nat.pow 2 (v s ⟨0,1000000,0,1⟩)) (L_N s)) (R_of_eq true 2 (v s ⟨0,0,0,2⟩) (v_lit s 2))) (Nat.le_trans (Nat.le_of_lt (two_lt (lt_of_dom s ⟨0,1000000,0,2⟩ ⟨0,1000000000,0,1⟩ (Eq.refl true)))) (L_pow s false 2 (s.B (10 ^ 9)) ⟨0,0,0,1⟩ ⟨0,1000000000,0,1⟩ (L_lit_lo s 2 1 (Eq.refl true)) (R_of_eq false (s.B (10 ^ 9)) (v s ⟨0,1000000000,0,1⟩) (v_B s 1000000000)))))))).mono (by exact (Nat.le_trans (BoundCore.R_mul s true (s.B (10 ^ 9) + 2) (0 + 3) ⟨0,1000000000,0,2⟩ ⟨0,0,0,3⟩ (R_add s true (s.B (10 ^ 9)) 2 ⟨0,1000000000,0,1⟩ 1 1 (R_of_eq true (s.B (10 ^ 9)) (v s ⟨0,1000000000,0,1⟩) (v_B s 1000000000)) (R_trans true 2 (v s ⟨0,0,0,2⟩) (v s ⟨0,1000000000,0,1⟩) (R_of_eq true 2 (v s ⟨0,0,0,2⟩) (v_lit s 2)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,2⟩ ⟨0,1000000000,0,1⟩ (Eq.refl true))))) (R_add s true 0 3 ⟨0,0,0,0⟩ 0 3 (R_of_eq true 0 (v s ⟨0,0,0,0⟩) (v_lit s 0)) (R_of_eq true 3 (v s ⟨0,0,0,3⟩) (v_lit s 3)))) (Nat.le_trans (Nat.le_of_lt (lt_of_dom s ⟨0,1000000000,0,6⟩ ⟨0,10000000000,0,1⟩ (Eq.refl true))) (R_of_eq false (s.B (10 ^ 10)) (v s ⟨0,10000000000,0,1⟩) (v_B s 10000000000)))))
  have offset (d : B.D) : Digits (s.mesoWidth) src (s.B (10^12)) (fun t => B.offset t.1.2.2 d) := by
    have a : Digits (s.mesoWidth) src 0 (fun _ => B.gate.slope d) := .const _
    have b : Digits (s.mesoWidth) src 0 (fun _ => B.gate.limit d) := .const _
    have c := a.mul shift (s.B (10^9)) (fun _ => (h.step_bound _ d).trans (by exact (Nat.le_trans (L_pow s true s.N 2 ⟨0,1000000,0,1⟩ ⟨0,0,0,2⟩ (R_of_eq true s.N (Nat.pow 2 (v s ⟨0,1000000,0,1⟩)) (L_N s)) (R_of_eq true 2 (v s ⟨0,0,0,2⟩) (v_lit s 2))) (Nat.le_trans (Nat.le_of_lt (two_lt (lt_of_dom s ⟨0,1000000,0,2⟩ ⟨0,1000000000,0,1⟩ (Eq.refl true)))) (L_pow s false 2 (s.B (10 ^ 9)) ⟨0,0,0,1⟩ ⟨0,1000000000,0,1⟩ (L_lit_lo s 2 1 (Eq.refl true)) (R_of_eq false (s.B (10 ^ 9)) (v s ⟨0,1000000000,0,1⟩) (v_B s 1000000000)))))))
    exact (c.sub b (s.B (10^9)) (fun _ => (h.offset_bound _ d).trans (by exact (let bdPrf0 := (L_pow s true s.N 2 ⟨0,1000000,0,1⟩ ⟨0,0,0,2⟩ (R_of_eq true s.N (Nat.pow 2 (v s ⟨0,1000000,0,1⟩)) (L_N s)) (R_of_eq true 2 (v s ⟨0,0,0,2⟩) (v_lit s 2))); Nat.le_trans (R_trans true (s.D + s.D) (Nat.pow 2 ((v s ⟨0,1000000,0,2⟩).add 1)) (Nat.pow 2 (v s ⟨0,1000000,0,3⟩)) (L_add s.D s.D (v s ⟨0,1000000,0,2⟩) bdPrf0 bdPrf0) (R_two true ((v s ⟨0,1000000,0,2⟩).add 1) (v s ⟨0,1000000,0,3⟩) (R_add s true (v s ⟨0,1000000,0,2⟩) 1 ⟨0,1000000,0,2⟩ 2 1 (Nat.le_refl (v s ⟨0,1000000,0,2⟩)) (R_trans true 1 (v s ⟨0,0,0,1⟩) (v s ⟨0,1000000,0,1⟩) (R_of_eq true 1 (v s ⟨0,0,0,1⟩) (v_lit s 1)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,1000000,0,1⟩ (Eq.refl true))))))) (Nat.le_trans (Nat.le_of_lt (two_lt (lt_of_dom s ⟨0,1000000,0,3⟩ ⟨0,1000000000,0,1⟩ (Eq.refl true)))) (L_pow s false 2 (s.B (10 ^ 9)) ⟨0,0,0,1⟩ ⟨0,1000000000,0,1⟩ (L_lit_lo s 2 1 (Eq.refl true)) (R_of_eq false (s.B (10 ^ 9)) (v s ⟨0,1000000000,0,1⟩) (v_B s 1000000000)))))))).mono
      (by exact (let bdPrf0 := (R_add s true (s.B (10 ^ 9)) 2 ⟨0,1000000000,0,1⟩ 1 1 (R_of_eq true (s.B (10 ^ 9)) (v s ⟨0,1000000000,0,1⟩) (v_B s 1000000000)) (R_trans true 2 (v s ⟨0,0,0,2⟩) (v s ⟨0,1000000000,0,1⟩) (R_of_eq true 2 (v s ⟨0,0,0,2⟩) (v_lit s 2)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,2⟩ ⟨0,1000000000,0,1⟩ (Eq.refl true))))); Nat.le_trans (BoundCore.R_mul s true (s.B (10 ^ 9) + 2) ((s.B (10 ^ 9) + 2) * (0 + s.B (10 ^ 10) + 3 * (s.B (10 ^ 9) + 2)) + 0 + 3) ⟨0,1000000000,0,2⟩ ⟨0,11000000000,0,5⟩ bdPrf0 (R_add s true ((s.B (10 ^ 9) + 2) * (0 + s.B (10 ^ 10) + 3 * (s.B (10 ^ 9) + 2)) + 0) 3 ⟨0,11000000000,0,4⟩ 4 1 (R_add s true ((s.B (10 ^ 9) + 2) * (0 + s.B (10 ^ 10) + 3 * (s.B (10 ^ 9) + 2))) 0 ⟨0,11000000000,0,4⟩ 4 0 (BoundCore.R_mul s true (s.B (10 ^ 9) + 2) (0 + s.B (10 ^ 10) + 3 * (s.B (10 ^ 9) + 2)) ⟨0,1000000000,0,2⟩ ⟨0,10000000000,0,2⟩ bdPrf0 (R_add s true (0 + s.B (10 ^ 10)) (3 * (s.B (10 ^ 9) + 2)) ⟨0,10000000000,0,1⟩ 1 1 (R_add s true 0 (s.B (10 ^ 10)) ⟨0,10000000000,0,0⟩ 0 1 (R_trans true 0 (v s ⟨0,0,0,0⟩) (v s ⟨0,10000000000,0,0⟩) (R_of_eq true 0 (v s ⟨0,0,0,0⟩) (v_lit s 0)) (le_of_zeros s ⟨0,0,0,0⟩ ⟨0,10000000000,0,0⟩)) (R_of_eq true (s.B (10 ^ 10)) (v s ⟨0,10000000000,0,1⟩) (v_B s 10000000000))) (R_trans true (3 * (s.B (10 ^ 9) + 2)) (v s ⟨0,1000000000,0,6⟩) (v s ⟨0,10000000000,0,1⟩) (BoundCore.R_mul s true 3 (s.B (10 ^ 9) + 2) ⟨0,0,0,3⟩ ⟨0,1000000000,0,2⟩ (R_of_eq true 3 (v s ⟨0,0,0,3⟩) (v_lit s 3)) bdPrf0) (Nat.le_of_lt (lt_of_dom s ⟨0,1000000000,0,6⟩ ⟨0,10000000000,0,1⟩ (Eq.refl true)))))) (R_trans true 0 (v s ⟨0,0,0,0⟩) (v s ⟨0,11000000000,0,0⟩) (R_of_eq true 0 (v s ⟨0,0,0,0⟩) (v_lit s 0)) (le_of_zeros s ⟨0,0,0,0⟩ ⟨0,11000000000,0,0⟩))) (R_trans true 3 (v s ⟨0,0,0,3⟩) (v s ⟨0,11000000000,0,1⟩) (R_of_eq true 3 (v s ⟨0,0,0,3⟩) (v_lit s 3)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,3⟩ ⟨0,11000000000,0,1⟩ (Eq.refl true)))))) (Nat.le_trans (Nat.le_of_lt (lt_of_dom s ⟨0,12000000000,0,10⟩ ⟨0,1000000000000,0,1⟩ (Eq.refl true))) (R_of_eq false (s.B (10 ^ 12)) (v s ⟨0,1000000000000,0,1⟩) (v_B s 1000000000000)))))
  have zero : Digits (s.mesoWidth) src 0 (fun _ => 0) := .const _
  have tile (d : B.D) : Digits (s.mesoWidth) src 1 (fun t => B.kit.charge t.2 d) :=
    (r.snd.gate_digits h.narrow (fun v => B.kit.charge v d)).mono (by rw [Nat.mul_zero])
  have le : 2^(s.B (10^9)) ≤ 2^(s.loomBudget) := by exact (Nat.le_trans (L_pow s true 2 (s.B (10 ^ 9)) ⟨0,0,0,1⟩ ⟨0,1000000000,0,1⟩ (L_lit_hi s 2 1 (Eq.refl true)) (R_of_eq true (s.B (10 ^ 9)) (v s ⟨0,1000000000,0,1⟩) (v_B s 1000000000))) (Nat.le_trans (Nat.le_of_lt (two_lt (lt_of_dom s ⟨0,1000000000,0,1⟩ ⟨0,100000000000000000000,0,1⟩ (Eq.refl true)))) (L_pow s false 2 s.loomBudget ⟨0,0,0,1⟩ ⟨0,100000000000000000000,0,1⟩ (L_lit_lo s 2 1 (Eq.refl true)) (R_of_eq false (s.B (10 ^ 20)) (v s ⟨0,100000000000000000000,0,1⟩) (v_B s 100000000000000000000)))))
  refine {
    dim := h.dim
    row_fast := (s.fast_headerCodec.prod (fast_short h.narrow)).mono
      (by exact (Nat.le_trans (R_add s true (s.B (10 ^ 9) + ((tiny B.kit.R).len + 1)) 1 ⟨0,1000000000,0,2⟩ 2 1 (R_add s true (s.B (10 ^ 9)) ((tiny B.kit.R).len + 1) ⟨0,1000000000,0,1⟩ 1 1 (R_of_eq true (s.B (10 ^ 9)) (v s ⟨0,1000000000,0,1⟩) (v_B s 1000000000)) (R_trans true ((tiny B.kit.R).len + 1) (v s ⟨0,200,0,2⟩) (v s ⟨0,1000000000,0,1⟩) (R_add s true (tiny B.kit.R).len 1 ⟨0,200,0,1⟩ 1 1 (R_trans true (tiny B.kit.R).len (s.B 200) (v s ⟨0,200,0,1⟩) (tile_len h) (R_of_eq true (s.B 200) (v s ⟨0,200,0,1⟩) (v_B s 200))) (R_trans true 1 (v s ⟨0,0,0,1⟩) (v s ⟨0,200,0,1⟩) (R_of_eq true 1 (v s ⟨0,0,0,1⟩) (v_lit s 1)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,200,0,1⟩ (Eq.refl true))))) (Nat.le_of_lt (lt_of_dom s ⟨0,200,0,2⟩ ⟨0,1000000000,0,1⟩ (Eq.refl true))))) (R_trans true 1 (v s ⟨0,0,0,1⟩) (v s ⟨0,1000000000,0,1⟩) (R_of_eq true 1 (v s ⟨0,0,0,1⟩) (v_lit s 1)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,1000000000,0,1⟩ (Eq.refl true))))) (Nat.le_trans (Nat.le_of_lt (lt_of_dom s ⟨0,1000000000,0,3⟩ ⟨0,100000000000000000000,0,1⟩ (Eq.refl true))) (R_of_eq false (s.B (10 ^ 20)) (v s ⟨0,100000000000000000000,0,1⟩) (v_B s 100000000000000000000)))))
    test := h.test
    mark := mark.mono (s.B_pos _)
    label := (r.fst.fst.prod r.fst.snd.fst).mono (Nat.zero_le _)
    weight := (r.snd.gate_digits h.narrow B.kit.wt).mono (by rw [Nat.mul_zero]; exact (Nat.le_trans (R_add s true 0 1 ⟨0,0,0,0⟩ 0 1 (R_of_eq true 0 (v s ⟨0,0,0,0⟩) (v_lit s 0)) (R_of_eq true 1 (v s ⟨0,0,0,1⟩) (v_lit s 1))) (Nat.le_trans (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,100000000000000000000,0,1⟩ (Eq.refl true))) (R_of_eq false (s.B (10 ^ 20)) (v s ⟨0,100000000000000000000,0,1⟩) (v_B s 100000000000000000000)))))
    exp := ((Digits.ite anchor shift zero).add (tile B.gate.τ) (s.B (10^9)) h.exp_bound).mono (by exact (let bdPrf0 := (R_trans true 1 (v s ⟨0,0,0,1⟩) (v s ⟨0,10000000000,0,1⟩) (R_of_eq true 1 (v s ⟨0,0,0,1⟩) (v_lit s 1)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,10000000000,0,1⟩ (Eq.refl true)))); let bdPrf1 := (R_of_eq true (s.B (10 ^ 9)) (v s ⟨0,1000000000,0,1⟩) (v_B s 1000000000)); Nat.le_trans (BoundCore.R_mul s true (s.B (10 ^ 9) + 2) (s.B (10 ^ 9) + s.B (10 ^ 10) + 0 + 1 + 1 + 2) ⟨0,1000000000,0,2⟩ ⟨0,10000000000,0,5⟩ (R_add s true (s.B (10 ^ 9)) 2 ⟨0,1000000000,0,1⟩ 1 1 bdPrf1 (R_trans true 2 (v s ⟨0,0,0,2⟩) (v s ⟨0,1000000000,0,1⟩) (R_of_eq true 2 (v s ⟨0,0,0,2⟩) (v_lit s 2)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,2⟩ ⟨0,1000000000,0,1⟩ (Eq.refl true))))) (R_add s true (s.B (10 ^ 9) + s.B (10 ^ 10) + 0 + 1 + 1) 2 ⟨0,10000000000,0,4⟩ 4 1 (R_add s true (s.B (10 ^ 9) + s.B (10 ^ 10) + 0 + 1) 1 ⟨0,10000000000,0,3⟩ 3 1 (R_add s true (s.B (10 ^ 9) + s.B (10 ^ 10) + 0) 1 ⟨0,10000000000,0,2⟩ 2 1 (R_add s true (s.B (10 ^ 9) + s.B (10 ^ 10)) 0 ⟨0,10000000000,0,2⟩ 2 0 (R_add s true (s.B (10 ^ 9)) (s.B (10 ^ 10)) ⟨0,10000000000,0,1⟩ 1 1 (R_trans true (s.B (10 ^ 9)) (v s ⟨0,1000000000,0,1⟩) (v s ⟨0,10000000000,0,1⟩) bdPrf1 (Nat.le_of_lt (lt_of_dom s ⟨0,1000000000,0,1⟩ ⟨0,10000000000,0,1⟩ (Eq.refl true)))) (R_of_eq true (s.B (10 ^ 10)) (v s ⟨0,10000000000,0,1⟩) (v_B s 10000000000))) (R_trans true 0 (v s ⟨0,0,0,0⟩) (v s ⟨0,10000000000,0,0⟩) (R_of_eq true 0 (v s ⟨0,0,0,0⟩) (v_lit s 0)) (le_of_zeros s ⟨0,0,0,0⟩ ⟨0,10000000000,0,0⟩))) bdPrf0) bdPrf0) (R_trans true 2 (v s ⟨0,0,0,2⟩) (v s ⟨0,10000000000,0,1⟩) (R_of_eq true 2 (v s ⟨0,0,0,2⟩) (v_lit s 2)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,2⟩ ⟨0,10000000000,0,1⟩ (Eq.refl true)))))) (Nat.le_trans (Nat.le_of_lt (lt_of_dom s ⟨0,11000000000,0,10⟩ ⟨0,100000000000000000000,0,1⟩ (Eq.refl true))) (R_of_eq false (s.B (10 ^ 20)) (v s ⟨0,100000000000000000000,0,1⟩) (v_B s 100000000000000000000)))))
    exp_small := fun t => (h.exp_bound t).trans le
    charge := fun d => ?_
    charge_small := fun t d => (h.charge_bound t d).trans le
  }
  have bonus : Digits (s.mesoWidth) src ((s.B (10^9))+(s.B (10^12))+0+1) (fun t => B.bonus B.offset t d) :=
    (Digits.ite anchor (offset d) zero).congr (by intro t; rw [Bus.bonus]; split <;> rfl)
  exact ((tile d).add bonus (s.B (10^9)) (fun t => h.charge_bound t d)).mono (by exact (let bdPrf0 := (R_trans true 1 (v s ⟨0,0,0,1⟩) (v s ⟨0,1000000000000,0,1⟩) (R_of_eq true 1 (v s ⟨0,0,0,1⟩) (v_lit s 1)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,1000000000000,0,1⟩ (Eq.refl true)))); let bdPrf1 := (R_of_eq true (s.B (10 ^ 9)) (v s ⟨0,1000000000,0,1⟩) (v_B s 1000000000)); Nat.le_trans (BoundCore.R_mul s true (s.B (10 ^ 9) + 2) (1 + (s.B (10 ^ 9) + s.B (10 ^ 12) + 0 + 1) + 2) ⟨0,1000000000,0,2⟩ ⟨0,1000000000000,0,5⟩ (R_add s true (s.B (10 ^ 9)) 2 ⟨0,1000000000,0,1⟩ 1 1 bdPrf1 (R_trans true 2 (v s ⟨0,0,0,2⟩) (v s ⟨0,1000000000,0,1⟩) (R_of_eq true 2 (v s ⟨0,0,0,2⟩) (v_lit s 2)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,2⟩ ⟨0,1000000000,0,1⟩ (Eq.refl true))))) (R_add s true (1 + (s.B (10 ^ 9) + s.B (10 ^ 12) + 0 + 1)) 2 ⟨0,1000000000000,0,4⟩ 4 1 (R_add s true 1 (s.B (10 ^ 9) + s.B (10 ^ 12) + 0 + 1) ⟨0,1000000000000,0,1⟩ 1 3 bdPrf0 (R_add s true (s.B (10 ^ 9) + s.B (10 ^ 12) + 0) 1 ⟨0,1000000000000,0,2⟩ 2 1 (R_add s true (s.B (10 ^ 9) + s.B (10 ^ 12)) 0 ⟨0,1000000000000,0,2⟩ 2 0 (R_add s true (s.B (10 ^ 9)) (s.B (10 ^ 12)) ⟨0,1000000000000,0,1⟩ 1 1 (R_trans true (s.B (10 ^ 9)) (v s ⟨0,1000000000,0,1⟩) (v s ⟨0,1000000000000,0,1⟩) bdPrf1 (Nat.le_of_lt (lt_of_dom s ⟨0,1000000000,0,1⟩ ⟨0,1000000000000,0,1⟩ (Eq.refl true)))) (R_of_eq true (s.B (10 ^ 12)) (v s ⟨0,1000000000000,0,1⟩) (v_B s 1000000000000))) (R_trans true 0 (v s ⟨0,0,0,0⟩) (v s ⟨0,1000000000000,0,0⟩) (R_of_eq true 0 (v s ⟨0,0,0,0⟩) (v_lit s 0)) (le_of_zeros s ⟨0,0,0,0⟩ ⟨0,1000000000000,0,0⟩))) bdPrf0)) (R_trans true 2 (v s ⟨0,0,0,2⟩) (v s ⟨0,1000000000000,0,1⟩) (R_of_eq true 2 (v s ⟨0,0,0,2⟩) (v_lit s 2)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,2⟩ ⟨0,1000000000000,0,1⟩ (Eq.refl true)))))) (Nat.le_trans (Nat.le_of_lt (lt_of_dom s ⟨0,1001000000000,0,10⟩ ⟨0,100000000000000000000,0,1⟩ (Eq.refl true))) (R_of_eq false (s.B (10 ^ 20)) (v s ⟨0,100000000000000000000,0,1⟩) (v_B s 100000000000000000000)))))

end Small
end Bus

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

-- Tensor.Diagonal.DSLRealize
section
section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open scoped Classical

variable {σ τ α β I : Type}
variable {S : Signals σ} {w k l m : ℕ}

variable {J : Type}

namespace WirePlan

abbrev Ref (I : Type) (k : ℕ) := Bool ⊕ I ⊕ Fin k

def read (u : I → Bool) (t : Fin k → Bool) : Ref I k → Bool :=
  Sum.elim id (Sum.elim u t)

end WirePlan

open WirePlan (Ref read)

structure WirePlan (I J : Type) (w k : ℕ) where
  arg : Fin k → Fin (max 4 w) → Ref I k
  op : Fin k → (Fin (max 4 w) → Bool) → Bool
  out : J → Ref I k
  trace : (I → Bool) → Fin k → Bool
  trace_iff (u : I → Bool) (t : Fin k → Bool) :
    t = trace u ↔ ∀ i, t i = op i (fun j => read u t (arg i j))

namespace WirePlan

def eval (P : WirePlan I J w k) (u : I → Bool) (j : J) : Bool :=
  read u (P.trace u) (P.out j)

private def fromIn (k : ℕ) : Bool ⊕ I → Ref I k := Sum.map id Sum.inl

private theorem read_fromIn (u : I → Bool) (t : Fin k → Bool) (a : Bool ⊕ I) :
    read u t (fromIn k a) = Sum.elim id u a := by cases a <;> rfl

private theorem blank (w k : ℕ) (outs : J → Bool ⊕ I) :
    ∃ P : WirePlan I J w k, ∀ u j, P.eval u j = Sum.elim id u (outs j) :=
  ⟨{ arg := fun _ _ => .inl false
     op := fun _ _ => false
     out := fun j => fromIn k (outs j)
     trace := fun _ _ => false
     trace_iff := fun _ _ => funext_iff }, fun _ _ => read_fromIn ..⟩

private def extend (b : Bool) (u : I → Bool) : Option I → Bool :=
  (·.elim b u)

private def shift : Ref (Option I) k → Ref I (k+1)
  | .inl b => .inl b
  | .inr (.inl none) => .inr (.inr 0)
  | .inr (.inl (some i)) => .inr (.inl i)
  | .inr (.inr g) => .inr (.inr g.succ)

private theorem read_shift (u : I → Bool) (t : Fin (k+1) → Bool) (a : Ref (Option I) k) :
    read u t (shift a) = read (extend (t 0) u) (Fin.tail t) a := by
  rcases a with (_|((_|_)|_)) <;> rfl

private theorem cons (A : Fin (max 4 w) → Bool ⊕ I)
    (f : (Fin (max 4 w) → Bool) → Bool)
    (P : WirePlan (Option I) J w k) :
    ∃ Q : WirePlan I J w (k+1), ∀ u,
      Q.eval u = P.eval (extend (f (fun i => Sum.elim id u (A i))) u) := by
  let b (u : I → Bool) := f (fun i => Sum.elim id u (A i))
  let v (u : I → Bool) := extend (b u) u
  let tr (u : I → Bool) : Fin (k+1) → Bool := Fin.cons (b u) (P.trace (v u))
  refine ⟨{ arg := Fin.cons (fun i => fromIn _ (A i)) (fun g i => shift (P.arg g i))
            op := Fin.cons f P.op
            out := fun j => shift (P.out j)
            trace := tr
            trace_iff := ?_ }, ?_⟩
  swap
  · intro u
    funext j
    change read u (tr u) (shift (P.out j)) = read (v u) (P.trace (v u)) (P.out j)
    simp [tr, read_shift, v]
  · intro u t
    rw [Fin.forall_fin_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, read_fromIn, read_shift]
    change t = tr u ↔ t 0 = b u ∧ ∀ i, Fin.tail t i = _
    rw [← P.trace_iff]
    constructor
    · rintro rfl
      simp [tr, v]
    · rintro ⟨h0,h⟩
      calc
        _ = Fin.cons (t 0) (Fin.tail t) := (Fin.cons_self_tail t).symm
        _ = _ := by rw [h,h0]

private theorem from_available {x : σ → I → Bool} {a : σ → Bool}
    (hs : S ⊆ Set.range (fun i s => x s i)) (ha : a ∈ available S) :
    ∃ r, ∀ s, Sum.elim id (x s) r = a s := by
  rcases ha with (ha|⟨b,rfl⟩)
  · obtain ⟨i,rfl⟩ := hs ha
    exact ⟨.inr i, fun _ => rfl⟩
  · exact ⟨.inl b, fun _ => rfl⟩

end WirePlan

open WirePlan in
theorem Makes.realize_from {D : Signals σ} (h : Makes w S k D)
    (x : σ → I → Bool) (hx : S ⊆ Set.range (fun i s => x s i))
    (y : σ → J → Bool) (hy : ∀ j, (y · j) ∈ D) :
    ∃ P : WirePlan I J w k, ∀ s, P.eval (x s) = y s := by
  induction h generalizing I with
  | @stop _ k _ hd =>
    choose r hr using fun j => from_available hx (hd (hy j))
    obtain ⟨P,hP⟩ := blank w k r
    exact ⟨P, fun s => funext (fun j => (hP _ j).trans (hr j s))⟩
  | @step S _ _ n hn A hA f _ ih =>
    let b (s : σ) := f (A · s)
    let v (s : σ) := WirePlan.extend (b s) (x s)
    have hv : insert b S ⊆ Set.range (fun i s => v s i) := by
      rintro a (rfl|ha)
      · exact ⟨none,rfl⟩
      · obtain ⟨i,rfl⟩ := hx ha
        exact ⟨some i,rfl⟩
    obtain ⟨P,hP⟩ := ih v hv hy
    choose r hr using fun i => from_available hx (hA i)
    let R : Fin (max 4 w) → Bool ⊕ I :=
      Function.extend (Fin.castLEEmb hn) r (fun _ => .inl false)
    let F (u : Fin (max 4 w) → Bool) := f (fun i => u (Fin.castLEEmb hn i))
    obtain ⟨Q,hQ⟩ := WirePlan.cons R F P
    refine ⟨Q, fun s => ?_⟩
    have hb : F (fun i => Sum.elim id (x s) (R i)) = b s :=
      congrArg f (funext (fun i => by
        dsimp only
        rw [show R (Fin.castLEEmb hn i) = r i from (Fin.castLEEmb hn).injective.extend_apply ..]
        exact hr i s))
    rw [hQ, hb]
    exact hP s

theorem Makes.realize {y : (I → Bool) → J → Bool}
    (h : Makes w (coords I) k (Set.range (fun j u => y u j))) :
    ∃ P : WirePlan I J w k, P.eval = y := by
  obtain ⟨P,hP⟩ := h.realize_from id Set.Subset.rfl y (fun j => ⟨j,rfl⟩)
  exact ⟨P, funext hP⟩

namespace Codec.Fast

theorem realize {c : Codec α} (h : c.Fast w k)
    (y : α → J → Bool) (hy : Makes w c.src l (Set.range (fun j a => y a j)))
    (hm : k+l ≤ m) :
    ∃ P : WirePlan c.idx (Option J) w m,
      (∀ u, P.eval u none = true ↔ u ∈ Set.range c.val) ∧
      ∀ a j, P.eval (c.val a) (some j) = y a j := by
  obtain ⟨D,hD,hsub⟩ := hy.extend (coords_pull_val c).symm.subset
  choose v hv he using fun j => hsub (Set.mem_range_self j)
  let z (u : c.idx → Bool) : Option J → Bool :=
    (·.elim (decide (u ∈ Set.range c.val)) (fun j => v j u))
  have hz : Makes w (coords c.idx) m (Set.range (fun j u => z u j)) := by
    apply ((Makes.union h.test.bit hD).mono hm).sub
    rintro _ ⟨(_|j),rfl⟩
    · left; exact Set.mem_singleton _
    · exact .inr (hv _)
  obtain ⟨P,hP⟩ := hz.realize
  refine ⟨P, ?_⟩
  rw [hP]
  exact ⟨by simp [z], fun a j => congrFun (he j) a⟩

theorem realize_easy {c : Codec α} (h : c.Fast w k)
    {d : Codec β} {y : α → β} (hy : d.Easy w c.src l y)
    (hm : k+d.len*l ≤ m) :
    ∃ P : WirePlan c.idx (Option d.idx) w m,
      (∀ u, P.eval u none = true ↔ u ∈ Set.range c.val) ∧
      ∀ a j, P.eval (c.val a) (some j) = d.val (y a) j :=
  h.realize (fun a => d.val (y a)) hy.make hm

end Codec.Fast

variable {b n : ℕ}

structure RealizationLoom {α : Type} {b : ℕ} (lab : α → Fin b → Bool)
    (wt : α → ℤ) (n m : ℕ) where
  le : b ≤ m+1
  Word : Type
  [finite : Finite Word]
  ok : Fin (n+1) → Fin (m+1) → Bool → Word → Prop
  bit : Word → Bool
  score : Word → ℤ
  small : ∀ v, (score v).natAbs ≤ 1
  row : α → Fin (n+1) → Bool
  col : α → Fin (m+1) → Word
  inj : Function.Injective row
  valid : ∀ a i j, ok i j (row a i) (col a j)
  onto : ∀ u v, (∀ i j, ok i j (u i) (v j)) → ∃ a, row a = u ∧ col a = v
  score_col : ∀ a j, score (col a j) = wt a
  bit_col : ∀ a j, bit (col a (Fin.castLE le j)) = lab a j

instance b14RealizationLoomfinite {α : Type} {b : ℕ} {lab : α → Fin b → Bool} {wt : α → ℤ} {n m : ℕ} (d : RealizationLoom lab wt n m) : Finite d.Word := d.finite

namespace WirePlan

private abbrev Slot (w : ℕ) :=
  Option (Fin 2 ⊕ Unit ⊕ Unit ⊕ Fin (max 4 w))
private abbrev Word (w : ℕ) := Slot w → Bool

variable (P : WirePlan I (Option (Fin 2 ⊕ Fin b)) w (m+1))

private abbrev smallQ (i : Fin 2) : Slot w := some (.inl i)
private abbrev bitQ : Slot w := some (.inr (.inl ()))
private abbrev rowQ : Slot w := some (.inr (.inr (.inl ())))
private abbrev argQ (i : Fin (max 4 w)) : Slot w := some (.inr (.inr (.inr i)))

private def query (j : Fin (m+1)) : Slot w → Ref I (m+1)
  | none => P.out none
  | some (.inl i) => P.out (some (.inl i))
  | some (.inr (.inl _)) =>
      if h : j.val < b then P.out (some (.inr ⟨j,h⟩)) else .inl false
  | some (.inr (.inr (.inl _))) => .inr (.inr j)
  | some (.inr (.inr (.inr k))) => P.arg j k

private def rows (u : I → Bool) : Ref I (m+1) → Bool := read u (P.trace u)
private def cols (u : I → Bool) (j : Fin (m+1)) : Word w :=
  fun s => rows P u (query P j s)

private def ok (i : Ref I (m+1)) (j : Fin (m+1)) (h : Bool) (v : Word w) : Prop :=
  (∀ d, i = .inl d → h = d) ∧
  (∀ s, i = query P j s → h = v s) ∧
  v none = true ∧ v rowQ = P.op j (v <| argQ ·)

private theorem valid (u : I → Bool) (hu : P.eval u none = true) (i j) :
    ok P i j (rows P u i) (cols P u j) :=
  ⟨by rintro _ rfl; rfl, by rintro _ rfl; rfl, hu, ((P.trace_iff u _).mp rfl) j⟩

private theorem onto (r v) (h : ∀ i j, ok P i j (r i) (v j)) :
    ∃ u, P.eval u none = true ∧ rows P u = r ∧ cols P u = v := by
  let u (i : I) := r (.inr (.inl i))
  let t (j : Fin (m+1)) := r (.inr (.inr j))
  have hr : read u t = r := by
    funext i
    rcases i with (d|(_|_))
    · exact ((h (.inl d) 0).1 d rfl).symm
    · rfl
    · rfl
  have hv (j s) : read u t (query P j s) = v j s := by
    rw [hr]
    exact (h _ j).2.1 s rfl
  have ht : t = P.trace u := by
    apply (P.trace_iff _ _).mpr
    intro j
    exact (hv j rowQ).trans ((h (.inl false) j).2.2.2.trans
      (congrArg _ (funext (fun i => (hv j (argQ i)).symm))))
  rw [ht] at hr hv
  exact ⟨u,(hv 0 none).trans (h (.inl false) 0).2.2.1,hr,funext (fun j => funext (hv j))⟩

private theorem rows_inj : Function.Injective (rows P) :=
  fun _ _ h => funext (fun i => congrFun h (.inr (.inl i)))

private def score (v : Word w) : ℤ :=
  if v (smallQ 1) then -1 else if v (smallQ 0) then 1 else 0

private theorem small (v : Word w) : (score v).natAbs ≤ 1 := by
  unfold score
  split
  · decide
  split <;> decide

private theorem score_of (v : Word w) (z : ℤ) (hz : z.natAbs ≤ 1)
    (hv : ∀ i : Fin 2, v (smallQ i) = z.testBit i.val) :
    score v = z := by
  rw [score, hv, hv]
  have : z = -1 ∨ z = 0 ∨ z = 1 := by omega
  rcases this with (rfl|rfl|rfl) <;> decide

private theorem score_cols (u : I → Bool) (z : ℤ) (hz : z.natAbs ≤ 1)
    (h : ∀ i : Fin 2, P.eval u (some (.inl i)) = z.testBit i.val) (j) :
    score (cols P u j) = z :=
  score_of _ _ hz h

private theorem bit_cols (u : I → Bool) (hb : b ≤ m+1) (j : Fin b) :
    cols P u (Fin.castLE hb j) bitQ = P.eval u (some (.inr j)) := by
  rw [cols]
  simp [query, j.isLt]
  rfl

private theorem card_word (w : ℕ) :
    Nat.card (Word w) ≤ 2^(max 4 w + 5) := by
  simp [Word, Slot, Nat.card_eq_fintype_card]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end WirePlan

open WirePlan in
theorem Codec.Fast.loom {c : Codec α} (h : c.Fast w k)
    {lab : α → Fin b → Bool} (hl : (Codec.word (Fin b)).Easy w c.src k lab)
    {wt : α → ℤ} (hw : Digits w c.src k wt) (hs : ∀ a, (wt a).natAbs ≤ 1)
    (hb : b ≤ m+1) (hm : k + (2+b)*k ≤ m+1) :
    ∃ L : RealizationLoom lab wt (2+c.len+m) m,
      Nat.card L.Word ≤ 2^(max 4 w + 5) := by
  let y (a : α) : Fin 2 ⊕ Fin b → Bool :=
    Sum.elim (fun i => (wt a).testBit i) (lab a)
  have hy (j) : Bit w c.src k (y · j) := by
    cases j with
    | inl i => exact hw i
    | inr i => exact hl i
  obtain ⟨P,hP,hout⟩ := h.realize y (Makes.range hy)
    (m:=m+1) (by simpa [Nat.card_sum] using hm)
  let e : Fin (2+c.len+m+1) ≃ Ref c.idx (m+1) :=
    (Finite.equivFinOfCardEq (by simp [Ref, Nat.card_sum, len, add_assoc])).symm
  refine ⟨{
    le := hb
    Word := Word w
    ok := fun i => ok P (e i)
    bit := (· bitQ)
    score := score
    small := small
    row := fun a i => rows P (c.val a) (e i)
    col := fun a => cols P (c.val a)
    inj := ?_
    valid := fun a i j => valid P _ ((hP _).mpr ⟨a,rfl⟩) _ j
    onto := ?_
    score_col := fun a => score_cols P _ _ (hs a) (fun i => hout a (.inl i))
    bit_col := fun a j => (bit_cols P _ hb j).trans (hout a (.inr j))
  }, card_word _⟩
  · intro a b he
    apply c.inj
    apply rows_inj P
    funext i
    obtain ⟨i,rfl⟩ := e.surjective i
    exact congrFun he i
  · intro r v hv
    obtain ⟨u,hu,hr,hc⟩ := onto P (r ∘ e.symm) v (by
      intro i j
      obtain ⟨i,rfl⟩ := e.surjective i
      simpa using hv i j)
    obtain ⟨a,rfl⟩ := (hP _).mp hu
    exact ⟨a, by simp [hr], hc⟩

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end
