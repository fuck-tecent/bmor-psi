import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior052
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior059
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior070

open OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore

-- Adaptation of OpenAI math commit 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.

private abbrev z402n0 : ℕ := 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev z402n1 : ℕ := 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

-- OpenAI math · OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseASpeed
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




set_option maxRecDepth 5200 in
set_option maxHeartbeats 2000000 in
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
    simp only [Nat.mul_zero, Nat.zero_add]; exact Nat.le_trans (R_add s true (5 * (s.loomBudget + s.mesoBudget + 1) + 24 + (s.loomBudget + s.mesoBudget + 1)) 1 ⟨0,z402n0,0,19⟩ 19 1 (R_add s true (5 * (s.loomBudget + s.mesoBudget + 1) + 24) (s.loomBudget + s.mesoBudget + 1) ⟨0,z402n0,0,16⟩ 16 3 (R_add s true (5 * (s.loomBudget + s.mesoBudget + 1)) 24 ⟨0,z402n0,0,15⟩ 15 1 (BoundCore.R_mul s true 5 (s.loomBudget + s.mesoBudget + 1) ⟨0,0,0,5⟩ ⟨0,z402n0,0,3⟩ (R_of_eq true 5 (v s ⟨0,0,0,5⟩) (v_lit s 5)) (R_add s true (s.loomBudget + s.mesoBudget) 1 ⟨0,z402n0,0,2⟩ 2 1 (R_add s true s.loomBudget s.mesoBudget ⟨0,z402n0,0,1⟩ 1 1 (R_trans true s.loomBudget (v s ⟨0,100000000000000000000,0,1⟩) (v s ⟨0,z402n0,0,1⟩) (R_of_eq true (s.B (10 ^ 20)) (v s ⟨0,100000000000000000000,0,1⟩) (v_B s 100000000000000000000)) (Nat.le_of_lt (lt_of_dom s ⟨0,100000000000000000000,0,1⟩ ⟨0,z402n0,0,1⟩ (Eq.refl true)))) (R_of_eq true (s.B (10 ^ 100)) (v s ⟨0,z402n0,0,1⟩) (v_B s z402n0))) (R_trans true 1 (v s ⟨0,0,0,1⟩) (v s ⟨0,z402n0,0,1⟩) (R_of_eq true 1 (v s ⟨0,0,0,1⟩) (v_lit s 1)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,z402n0,0,1⟩ (Eq.refl true)))))) (R_trans true 24 (v s ⟨0,0,0,24⟩) (v s ⟨0,z402n0,0,1⟩) (R_of_eq true 24 (v s ⟨0,0,0,24⟩) (v_lit s 24)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,24⟩ ⟨0,z402n0,0,1⟩ (Eq.refl true))))) (R_add s true (s.loomBudget + s.mesoBudget) 1 ⟨0,z402n0,0,2⟩ 2 1 (R_add s true s.loomBudget s.mesoBudget ⟨0,z402n0,0,1⟩ 1 1 (R_trans true s.loomBudget (v s ⟨0,100000000000000000000,0,1⟩) (v s ⟨0,z402n0,0,1⟩) (R_of_eq true (s.B (10 ^ 20)) (v s ⟨0,100000000000000000000,0,1⟩) (v_B s 100000000000000000000)) (Nat.le_of_lt (lt_of_dom s ⟨0,100000000000000000000,0,1⟩ ⟨0,z402n0,0,1⟩ (Eq.refl true)))) (R_of_eq true (s.B (10 ^ 100)) (v s ⟨0,z402n0,0,1⟩) (v_B s z402n0))) (R_trans true 1 (v s ⟨0,0,0,1⟩) (v s ⟨0,z402n0,0,1⟩) (R_of_eq true 1 (v s ⟨0,0,0,1⟩) (v_lit s 1)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,z402n0,0,1⟩ (Eq.refl true)))))) (R_trans true 1 (v s ⟨0,0,0,1⟩) (v s ⟨0,z402n0,0,1⟩) (R_of_eq true 1 (v s ⟨0,0,0,1⟩) (v_lit s 1)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,z402n0,0,1⟩ (Eq.refl true))))) (Nat.le_trans (Nat.le_of_lt (lt_of_dom s ⟨0,z402n0,0,20⟩ ⟨0,z402n1,0,1⟩ (Eq.refl true))) (R_of_eq false (s.B (10 ^ 200)) (v s ⟨0,z402n1,0,1⟩) (v_B s z402n1))))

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

set_option maxRecDepth 5200 in
set_option maxHeartbeats 2000000 in
private theorem tiny_fast (h : L.Fast row) : (tiny L.D).Fast (s.mesoWidth) (s.loomBudget) := by
  have len : (tiny L.D).len ≤ s.B 1 := by
    rw [len_tiny, Nat.clog_le_iff_le_pow (by decide)]
    exact h.dim.trans Nat.lt_two_pow_self.le
  exact (fast_short (len.trans ((show s.B 1 ≤ (s.mesoWidth) by exact Nat.le_trans (R_of_eq true (s.B 1) (v s ⟨0,1,0,1⟩) (v_B s 1)) (Nat.le_trans (Nat.le_of_lt (lt_of_dom s ⟨0,1,0,1⟩ ⟨0,1000,0,1⟩ (Eq.refl true))) (R_of_eq false (s.B 1000) (v s ⟨0,1000,0,1⟩) (v_B s 1000)))).trans
    (le_max_right ..)))).mono (by exact Nat.le_trans (R_add s true (tiny L.D).len 1 ⟨0,1,0,1⟩ 1 1 (R_trans true (tiny L.D).len (s.B 1) (v s ⟨0,1,0,1⟩) len (R_of_eq true (s.B 1) (v s ⟨0,1,0,1⟩) (v_B s 1))) (R_trans true 1 (v s ⟨0,0,0,1⟩) (v s ⟨0,1,0,1⟩) (R_of_eq true 1 (v s ⟨0,0,0,1⟩) (v_lit s 1)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,1,0,1⟩ (Eq.refl true))))) (Nat.le_trans (Nat.le_of_lt (lt_of_dom s ⟨0,1,0,2⟩ ⟨0,100000000000000000000,0,1⟩ (Eq.refl true))) (R_of_eq false (s.B (10 ^ 20)) (v s ⟨0,100000000000000000000,0,1⟩) (v_B s 100000000000000000000))))

set_option maxRecDepth 5200 in
set_option maxHeartbeats 2000000 in
private theorem fastA (h : L.Fast row) (P : L.CutParams)
    (hn : ∀ {σ : Type} {S : Signals σ} {f : σ → L.R}, row.Easy (s.mesoWidth) S 0 f →
      ((Codec.fin s.mesoNames)).Easy (s.mesoWidth) S 0 (fun i => P.name (f i))) :
    P.soup.FastA := by
  let color := row.prod P.sep.codec
  let dart := color.prod port
  let rowC := color.env.subtype P.good
  let coord := ((bool.prod (Soup.inputCodec s))).sum ((tiny L.D).sum (dart.prod dart))
  have rk : row.len * 0 + (s.loomBudget) ≤ (s.loomBudget) := by rw [Nat.mul_zero, Nat.zero_add]
  have kc : (s.loomBudget) ≤ (s.B (10^200)) := by exact Nat.le_trans (R_of_eq true (s.B (10 ^ 20)) (v s ⟨0,100000000000000000000,0,1⟩) (v_B s 100000000000000000000)) (Nat.le_trans (Nat.le_of_lt (lt_of_dom s ⟨0,100000000000000000000,0,1⟩ ⟨0,z402n1,0,1⟩ (Eq.refl true))) (R_of_eq false (s.B (10 ^ 200)) (v s ⟨0,z402n1,0,1⟩) (v_B s z402n1)))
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
      rw [Nat.mul_zero, Nat.zero_add]; exact Nat.le_trans (R_of_eq true (s.B (10 ^ 100)) (v s ⟨0,z402n0,0,1⟩) (v_B s z402n0)) (Nat.le_trans (Nat.le_of_lt (lt_of_dom s ⟨0,z402n0,0,1⟩ ⟨0,z402n1,0,1⟩ (Eq.refl true))) (R_of_eq false (s.B (10 ^ 200)) (v s ⟨0,z402n1,0,1⟩) (v_B s z402n1))))
    threshold_easy := .const false
    weight_easy := (h.weight.comp base).mono (rk.trans kc)
    exp_small := fun r => (h.exp_small _).trans (Nat.pow_le_pow_right (by decide) kc)
    exp_easy := (h.exp.comp base).mono (rk.trans kc)
    charge_emits := ?_
    ext_emits := ?_
  }⟩
  · have clog : Nat.clog 2 s.mesoNames ≤ s.loomBudget :=
      (Nat.clog_le_iff_le_pow (by decide)).mpr le_rfl
    exact (fast_fin _).mono (by exact Nat.le_trans (BoundCore.R_mul s true (Nat.clog 2 s.mesoNames + 3) 3 ⟨0,100000000000000000000,0,2⟩ ⟨0,0,0,3⟩ (R_add s true (Nat.clog 2 s.mesoNames) 3 ⟨0,100000000000000000000,0,1⟩ 1 1 (R_trans true (Nat.clog 2 s.mesoNames) s.loomBudget (v s ⟨0,100000000000000000000,0,1⟩) clog (R_of_eq true (s.B (10 ^ 20)) (v s ⟨0,100000000000000000000,0,1⟩) (v_B s 100000000000000000000))) (R_trans true 3 (v s ⟨0,0,0,3⟩) (v s ⟨0,100000000000000000000,0,1⟩) (R_of_eq true 3 (v s ⟨0,0,0,3⟩) (v_lit s 3)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,3⟩ ⟨0,100000000000000000000,0,1⟩ (Eq.refl true))))) (R_of_eq true 3 (v s ⟨0,0,0,3⟩) (v_lit s 3))) (Nat.le_trans (Nat.le_of_lt (lt_of_dom s ⟨0,100000000000000000000,0,6⟩ ⟨0,z402n1,0,1⟩ (Eq.refl true))) (R_of_eq false (s.B (10 ^ 200)) (v s ⟨0,z402n1,0,1⟩) (v_B s z402n1))))
  · have r : ((bool.prod (Soup.inputCodec s))).Fast (s.mesoWidth) (s.loomBudget) :=
      (fast_bool.prod ((fast_word _).prod fast_bool)).mono (by rw [Nat.card_fin]; exact Nat.le_trans (R_add s true (1 + (s.L + 1 + 1)) 1 ⟨0,1000000,0,4⟩ 4 1 (R_add s true 1 (s.L + 1 + 1) ⟨0,1000000,0,1⟩ 1 3 (R_trans true 1 (v s ⟨0,0,0,1⟩) (v s ⟨0,1000000,0,1⟩) (R_of_eq true 1 (v s ⟨0,0,0,1⟩) (v_lit s 1)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,1000000,0,1⟩ (Eq.refl true)))) (R_add s true (s.L + 1) 1 ⟨0,1000000,0,2⟩ 2 1 (R_add s true s.L 1 ⟨0,1000000,0,1⟩ 1 1 (R_of_eq true (s.B 1000000) (v s ⟨0,1000000,0,1⟩) (v_B s 1000000)) (R_trans true 1 (v s ⟨0,0,0,1⟩) (v s ⟨0,1000000,0,1⟩) (R_of_eq true 1 (v s ⟨0,0,0,1⟩) (v_lit s 1)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,1000000,0,1⟩ (Eq.refl true))))) (R_trans true 1 (v s ⟨0,0,0,1⟩) (v s ⟨0,1000000,0,1⟩) (R_of_eq true 1 (v s ⟨0,0,0,1⟩) (v_lit s 1)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,1000000,0,1⟩ (Eq.refl true)))))) (R_trans true 1 (v s ⟨0,0,0,1⟩) (v s ⟨0,1000000,0,1⟩) (R_of_eq true 1 (v s ⟨0,0,0,1⟩) (v_lit s 1)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,1000000,0,1⟩ (Eq.refl true))))) (Nat.le_trans (Nat.le_of_lt (lt_of_dom s ⟨0,1000000,0,5⟩ ⟨0,100000000000000000000,0,1⟩ (Eq.refl true))) (R_of_eq false (s.B (10 ^ 20)) (v s ⟨0,100000000000000000000,0,1⟩) (v_B s 100000000000000000000))))
    have d := (h.row_fast.prod P.sep.fast).prod fast_port
    exact (r.sum ((tiny_fast h).sum (d.prod d))).mono (by exact Nat.le_trans (R_add s true (3 * (s.loomBudget + (3 * (s.loomBudget + (s.loomBudget + s.mesoBudget + 1 + 3 + 1 + (s.loomBudget + s.mesoBudget + 1 + 3 + 1) + 1)) + 5))) 5 ⟨0,z402n0,0,114⟩ 114 1 (BoundCore.R_mul s true 3 (s.loomBudget + (3 * (s.loomBudget + (s.loomBudget + s.mesoBudget + 1 + 3 + 1 + (s.loomBudget + s.mesoBudget + 1 + 3 + 1) + 1)) + 5)) ⟨0,0,0,3⟩ ⟨0,z402n0,0,38⟩ (R_of_eq true 3 (v s ⟨0,0,0,3⟩) (v_lit s 3)) (R_add s true s.loomBudget (3 * (s.loomBudget + (s.loomBudget + s.mesoBudget + 1 + 3 + 1 + (s.loomBudget + s.mesoBudget + 1 + 3 + 1) + 1)) + 5) ⟨0,z402n0,0,1⟩ 1 37 (R_trans true s.loomBudget (v s ⟨0,100000000000000000000,0,1⟩) (v s ⟨0,z402n0,0,1⟩) (R_of_eq true (s.B (10 ^ 20)) (v s ⟨0,100000000000000000000,0,1⟩) (v_B s 100000000000000000000)) (Nat.le_of_lt (lt_of_dom s ⟨0,100000000000000000000,0,1⟩ ⟨0,z402n0,0,1⟩ (Eq.refl true)))) (R_add s true (3 * (s.loomBudget + (s.loomBudget + s.mesoBudget + 1 + 3 + 1 + (s.loomBudget + s.mesoBudget + 1 + 3 + 1) + 1))) 5 ⟨0,z402n0,0,36⟩ 36 1 (BoundCore.R_mul s true 3 (s.loomBudget + (s.loomBudget + s.mesoBudget + 1 + 3 + 1 + (s.loomBudget + s.mesoBudget + 1 + 3 + 1) + 1)) ⟨0,0,0,3⟩ ⟨0,z402n0,0,12⟩ (R_of_eq true 3 (v s ⟨0,0,0,3⟩) (v_lit s 3)) (R_add s true s.loomBudget (s.loomBudget + s.mesoBudget + 1 + 3 + 1 + (s.loomBudget + s.mesoBudget + 1 + 3 + 1) + 1) ⟨0,z402n0,0,1⟩ 1 11 (R_trans true s.loomBudget (v s ⟨0,100000000000000000000,0,1⟩) (v s ⟨0,z402n0,0,1⟩) (R_of_eq true (s.B (10 ^ 20)) (v s ⟨0,100000000000000000000,0,1⟩) (v_B s 100000000000000000000)) (Nat.le_of_lt (lt_of_dom s ⟨0,100000000000000000000,0,1⟩ ⟨0,z402n0,0,1⟩ (Eq.refl true)))) (R_add s true (s.loomBudget + s.mesoBudget + 1 + 3 + 1 + (s.loomBudget + s.mesoBudget + 1 + 3 + 1)) 1 ⟨0,z402n0,0,10⟩ 10 1 (R_add s true (s.loomBudget + s.mesoBudget + 1 + 3 + 1) (s.loomBudget + s.mesoBudget + 1 + 3 + 1) ⟨0,z402n0,0,5⟩ 5 5 (R_add s true (s.loomBudget + s.mesoBudget + 1 + 3) 1 ⟨0,z402n0,0,4⟩ 4 1 (R_add s true (s.loomBudget + s.mesoBudget + 1) 3 ⟨0,z402n0,0,3⟩ 3 1 (R_add s true (s.loomBudget + s.mesoBudget) 1 ⟨0,z402n0,0,2⟩ 2 1 (R_add s true s.loomBudget s.mesoBudget ⟨0,z402n0,0,1⟩ 1 1 (R_trans true s.loomBudget (v s ⟨0,100000000000000000000,0,1⟩) (v s ⟨0,z402n0,0,1⟩) (R_of_eq true (s.B (10 ^ 20)) (v s ⟨0,100000000000000000000,0,1⟩) (v_B s 100000000000000000000)) (Nat.le_of_lt (lt_of_dom s ⟨0,100000000000000000000,0,1⟩ ⟨0,z402n0,0,1⟩ (Eq.refl true)))) (R_of_eq true (s.B (10 ^ 100)) (v s ⟨0,z402n0,0,1⟩) (v_B s z402n0))) (R_trans true 1 (v s ⟨0,0,0,1⟩) (v s ⟨0,z402n0,0,1⟩) (R_of_eq true 1 (v s ⟨0,0,0,1⟩) (v_lit s 1)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,z402n0,0,1⟩ (Eq.refl true))))) (R_trans true 3 (v s ⟨0,0,0,3⟩) (v s ⟨0,z402n0,0,1⟩) (R_of_eq true 3 (v s ⟨0,0,0,3⟩) (v_lit s 3)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,3⟩ ⟨0,z402n0,0,1⟩ (Eq.refl true))))) (R_trans true 1 (v s ⟨0,0,0,1⟩) (v s ⟨0,z402n0,0,1⟩) (R_of_eq true 1 (v s ⟨0,0,0,1⟩) (v_lit s 1)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,z402n0,0,1⟩ (Eq.refl true))))) (R_add s true (s.loomBudget + s.mesoBudget + 1 + 3) 1 ⟨0,z402n0,0,4⟩ 4 1 (R_add s true (s.loomBudget + s.mesoBudget + 1) 3 ⟨0,z402n0,0,3⟩ 3 1 (R_add s true (s.loomBudget + s.mesoBudget) 1 ⟨0,z402n0,0,2⟩ 2 1 (R_add s true s.loomBudget s.mesoBudget ⟨0,z402n0,0,1⟩ 1 1 (R_trans true s.loomBudget (v s ⟨0,100000000000000000000,0,1⟩) (v s ⟨0,z402n0,0,1⟩) (R_of_eq true (s.B (10 ^ 20)) (v s ⟨0,100000000000000000000,0,1⟩) (v_B s 100000000000000000000)) (Nat.le_of_lt (lt_of_dom s ⟨0,100000000000000000000,0,1⟩ ⟨0,z402n0,0,1⟩ (Eq.refl true)))) (R_of_eq true (s.B (10 ^ 100)) (v s ⟨0,z402n0,0,1⟩) (v_B s z402n0))) (R_trans true 1 (v s ⟨0,0,0,1⟩) (v s ⟨0,z402n0,0,1⟩) (R_of_eq true 1 (v s ⟨0,0,0,1⟩) (v_lit s 1)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,z402n0,0,1⟩ (Eq.refl true))))) (R_trans true 3 (v s ⟨0,0,0,3⟩) (v s ⟨0,z402n0,0,1⟩) (R_of_eq true 3 (v s ⟨0,0,0,3⟩) (v_lit s 3)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,3⟩ ⟨0,z402n0,0,1⟩ (Eq.refl true))))) (R_trans true 1 (v s ⟨0,0,0,1⟩) (v s ⟨0,z402n0,0,1⟩) (R_of_eq true 1 (v s ⟨0,0,0,1⟩) (v_lit s 1)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,z402n0,0,1⟩ (Eq.refl true)))))) (R_trans true 1 (v s ⟨0,0,0,1⟩) (v s ⟨0,z402n0,0,1⟩) (R_of_eq true 1 (v s ⟨0,0,0,1⟩) (v_lit s 1)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,z402n0,0,1⟩ (Eq.refl true))))))) (R_trans true 5 (v s ⟨0,0,0,5⟩) (v s ⟨0,z402n0,0,1⟩) (R_of_eq true 5 (v s ⟨0,0,0,5⟩) (v_lit s 5)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,5⟩ ⟨0,z402n0,0,1⟩ (Eq.refl true))))))) (R_trans true 5 (v s ⟨0,0,0,5⟩) (v s ⟨0,z402n0,0,1⟩) (R_of_eq true 5 (v s ⟨0,0,0,5⟩) (v_lit s 5)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,5⟩ ⟨0,z402n0,0,1⟩ (Eq.refl true))))) (Nat.le_trans (Nat.le_of_lt (lt_of_dom s ⟨0,z402n0,0,115⟩ ⟨0,z402n1,0,1⟩ (Eq.refl true))) (R_of_eq false (s.B (10 ^ 200)) (v s ⟨0,z402n1,0,1⟩) (v_B s z402n1))))
  · let := Fintype.ofFinite L.D
    have m := ticket_easy ((h.mark.comp base).mono rk) ((h.label.comp base).mono rk)
      (fun b => if b then 1 else 0) (by decide)
    have c : (tiny L.D).Emits (s.mesoWidth) rowC.src (s.loomBudget) (fun r => L.charge (P.base r)) :=
      Emits.dense (fun d => ((h.charge d).comp base).mono rk)
        (fun r d => h.charge_small _ _) (by rw [← Nat.card_eq_fintype_card]; exact Nat.le_trans (R_trans true (Nat.card L.D) (s.B 1) (v s ⟨0,1,0,1⟩) h.dim (R_of_eq true (s.B 1) (v s ⟨0,1,0,1⟩) (v_B s 1))) (Nat.le_trans (Nat.le_of_lt (lt_of_dom s ⟨0,1,0,1⟩ ⟨0,100000000000000000000,0,1⟩ (Eq.refl true))) (R_of_eq false (s.B (10 ^ 20)) (v s ⟨0,100000000000000000000,0,1⟩) (v_B s 100000000000000000000))))
    have p (i) : (dart.prod dart).Easy (s.mesoWidth) rowC.src 1 (fun r => P.sock r i) :=
      ((self.self.prod (.const i)).prod (self.nbr i)).mono (by decide)
    exact (m.sumElim (c.sumElim (emits_socketCharge p le_rfl))).mono (by exact Nat.le_trans (R_add s true (s.loomBudget + 1 + (s.loomBudget + 1)) (s.loomBudget + 4 * (1 + 1)) ⟨0,100000000000000000000,0,4⟩ 4 2 (R_add s true (s.loomBudget + 1) (s.loomBudget + 1) ⟨0,100000000000000000000,0,2⟩ 2 2 (R_add s true s.loomBudget 1 ⟨0,100000000000000000000,0,1⟩ 1 1 (R_of_eq true (s.B (10 ^ 20)) (v s ⟨0,100000000000000000000,0,1⟩) (v_B s 100000000000000000000)) (R_trans true 1 (v s ⟨0,0,0,1⟩) (v s ⟨0,100000000000000000000,0,1⟩) (R_of_eq true 1 (v s ⟨0,0,0,1⟩) (v_lit s 1)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,100000000000000000000,0,1⟩ (Eq.refl true))))) (R_add s true s.loomBudget 1 ⟨0,100000000000000000000,0,1⟩ 1 1 (R_of_eq true (s.B (10 ^ 20)) (v s ⟨0,100000000000000000000,0,1⟩) (v_B s 100000000000000000000)) (R_trans true 1 (v s ⟨0,0,0,1⟩) (v s ⟨0,100000000000000000000,0,1⟩) (R_of_eq true 1 (v s ⟨0,0,0,1⟩) (v_lit s 1)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,100000000000000000000,0,1⟩ (Eq.refl true)))))) (R_add s true s.loomBudget (4 * (1 + 1)) ⟨0,100000000000000000000,0,1⟩ 1 1 (R_of_eq true (s.B (10 ^ 20)) (v s ⟨0,100000000000000000000,0,1⟩) (v_B s 100000000000000000000)) (R_trans true (4 * (1 + 1)) (v s ⟨0,0,0,8⟩) (v s ⟨0,100000000000000000000,0,1⟩) (BoundCore.R_mul s true 4 (1 + 1) ⟨0,0,0,4⟩ ⟨0,0,0,2⟩ (R_of_eq true 4 (v s ⟨0,0,0,4⟩) (v_lit s 4)) (R_add s true 1 1 ⟨0,0,0,1⟩ 1 1 (R_of_eq true 1 (v s ⟨0,0,0,1⟩) (v_lit s 1)) (R_of_eq true 1 (v s ⟨0,0,0,1⟩) (v_lit s 1)))) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,8⟩ ⟨0,100000000000000000000,0,1⟩ (Eq.refl true)))))) (Nat.le_trans (Nat.le_of_lt (lt_of_dom s ⟨0,100000000000000000000,0,6⟩ ⟨0,z402n1,0,1⟩ (Eq.refl true))) (R_of_eq false (s.B (10 ^ 200)) (v s ⟨0,z402n1,0,1⟩) (v_B s z402n1))))
  · exact ((ticket_easy (.const true) (.id _) (fun _ => -1) (by decide)).inl _).mono
      (by exact Nat.le_trans (R_add s true (s.loomBudget + 1) (s.loomBudget + 1) ⟨0,100000000000000000000,0,2⟩ 2 2 (R_add s true s.loomBudget 1 ⟨0,100000000000000000000,0,1⟩ 1 1 (R_of_eq true (s.B (10 ^ 20)) (v s ⟨0,100000000000000000000,0,1⟩) (v_B s 100000000000000000000)) (R_trans true 1 (v s ⟨0,0,0,1⟩) (v s ⟨0,100000000000000000000,0,1⟩) (R_of_eq true 1 (v s ⟨0,0,0,1⟩) (v_lit s 1)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,100000000000000000000,0,1⟩ (Eq.refl true))))) (R_add s true s.loomBudget 1 ⟨0,100000000000000000000,0,1⟩ 1 1 (R_of_eq true (s.B (10 ^ 20)) (v s ⟨0,100000000000000000000,0,1⟩) (v_B s 100000000000000000000)) (R_trans true 1 (v s ⟨0,0,0,1⟩) (v s ⟨0,100000000000000000000,0,1⟩) (R_of_eq true 1 (v s ⟨0,0,0,1⟩) (v_lit s 1)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,100000000000000000000,0,1⟩ (Eq.refl true)))))) (Nat.le_trans (Nat.le_of_lt (lt_of_dom s ⟨0,100000000000000000000,0,4⟩ ⟨0,z402n1,0,1⟩ (Eq.refl true))) (R_of_eq false (s.B (10 ^ 200)) (v s ⟨0,z402n1,0,1⟩) (v_B s z402n1))))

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
