import Conjectures.Goldbach.OaiDec12A14AlgebraicindependentExpPi.Part014Lindemann

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Exponential.ME.Estimates
-- Arithmetic certificate for entrySize. The evt hypotheses come from Asym.natTop.
namespace OAI.NumberTheory.Transcendence.Exponential.ME
open Param Filter
open OAI.NumberTheory.Transcendence.Arith.LiftBounds
open OAI.NumberTheory.Transcendence.Arith.LiftBounds.Pack
open scoped Real

noncomputable section
private abbrev rc (n : ℕ) : ℝ := n

private abbrev kQ0 : ℕ := 1039645274238954326935580617201764066800209970325259841962084
private abbrev kQ1 : ℕ := 18446744073709551616
private abbrev kQ2 : ℕ := 120213071208666582361309384
private abbrev kQ3 : ℕ := 30053267802166645590327296
private abbrev kQ4 : ℕ := 3756658475270830698790912
private abbrev kQ5 : ℕ := 57322059254010478592
private abbrev kQ6 : ℕ := 1081548287811518464
private abbrev kQ7 : ℕ := 16503117185024
private abbrev kQ8 : ℕ := 30053267802166645590327321
private abbrev kQ9 : ℕ := 10154976884762885068082407628
private abbrev kQ10 : ℕ := 1500344357060624089572358314008743947631422429101468841706031193979355136
private abbrev kQ11 : ℕ := 120213071208666582361309284
private abbrev kQ12 : ℕ := 633825179221532739319795961036900
private abbrev kQ13 : ℕ := 760590239244355679476345149849700
private abbrev kQ14 : ℕ := 126764939130240978693626783334500
private abbrev kQ15 : ℕ := 483570327845851669908686700
private abbrev kQ16 : ℕ := 112589990684262399
private abbrev kQ17 : ℕ := 7737125245533626718119526399
private abbrev kQ18 : ℕ := 4056481920730334084789450257203199
private abbrev kQ19 : ℕ := 37830236869912166399
private abbrev kQ20 : ℕ := 4404019199
private abbrev kQ21 : ℕ := 577243604582399
private abbrev kQ22 : ℕ := 11165685536833964006423540461547683839999
private abbrev kQ23 : ℕ := 5854034938735605320999785181503912065105919999
private abbrev kQ24 : ℕ := 8808038399

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
set_option synthInstance.maxSize 1024 in
theorem bound_entrySize
    (dk : ℕ)
    (hk : 0 < dk)
    (A : ℝ)
    (hA : 1 ≤ A)
    (z : ℕ)
    (m : ℕ)
    (hjet : 0 < jetBound (z, m) A ∧ jetBound (z, m) A ≤ Real.exp ((rc z) * (rc (m * 2 ^ m))))
    (evt737 : Asym.Wide false (@Asym.envelope (@Asym.envelope (@Asym.costOf 1048576 1) (@Asym.envelope (@Asym.costOf 1048576 (@Rules.L false (@Rules.L false A))) (@Asym.costOf 1048576 (@Rules.L false ((Nat.cast dk : ℝ) + 1))))) (@Asym.envelope (@Asym.envelope (@Asym.costOf 1048576 (@Rules.L false (@Rules.L false 2))) (@Asym.costOf 1048576 (@Rules.L false (@Rules.L false (10 ^ 6 * ((1 - 1 / 2) ^ 7)⁻¹))))) (@Asym.envelope (@Asym.costOf 1048576 (@Rules.Scale.K false 1000000 1)) (@Asym.costOf 1048576 (@Rules.Scale.K false 15625 1))))) 3 (rc z))
    (evt781 : Asym.Wide false (@Asym.envelope (@Asym.costOf 1048576 (@Asym.envelope (@Asym.envelope (@Asym.costOf 1048576 1) (@Asym.envelope (@Asym.costOf 1048576 (@Rules.L false (@Rules.L false A))) (@Asym.costOf 1048576 (@Rules.L false ((Nat.cast dk : ℝ) + 1))))) (@Asym.envelope (@Asym.envelope (@Asym.costOf 1048576 (@Rules.L false (@Rules.L false 2))) (@Asym.costOf 1048576 (@Rules.L false (@Rules.L false (10 ^ 6 * ((1 - 1 / 2) ^ 7)⁻¹))))) (@Asym.envelope (@Asym.costOf 1048576 (@Rules.Scale.K false 1000000 1)) (@Asym.costOf 1048576 (@Rules.Scale.K false 15625 1)))))) (@Asym.envelope (@Asym.costOf 1048576 (((Nat.cast (8 * z ^ 53) : ℝ) + 1) ^ (8 * z ^ 53))) (@Asym.costOf 1048576 (Rules.L false (10 ^ 6 * ((1 - 1 / 2) ^ 7)⁻¹) * (Nat.cast (8 * z ^ 53) : ℝ))))) 3 (rc m)) :
    0 < Real.exp (((rc dk) + 1) * ((rc (m * 2 ^ m)) / (rc z) ^ 54)) ^ (8 * z ^ 53) * A ^ 2 ^ m * (Real.exp (((rc dk) + 1) * ((rc (m * 2 ^ m)) / (rc z) ^ 54)) ^ (8 * z ^ 53) * jetBound (z, m) A * ((10 ^ 6 / (1 - 1 / 2) ^ 7) ^ (12 * (m * 2 ^ m) + 8 * z ^ 53) * ((rc (8 * z ^ 53)) + 1) ^ (8 * z ^ 53) * 2 ^ (z ^ 4 * (m * 2 ^ m)))) ∧ Real.exp (((rc dk) + 1) * ((rc (m * 2 ^ m)) / (rc z) ^ 54)) ^ (8 * z ^ 53) * A ^ 2 ^ m * (Real.exp (((rc dk) + 1) * ((rc (m * 2 ^ m)) / (rc z) ^ 54)) ^ (8 * z ^ 53) * jetBound (z, m) A * ((10 ^ 6 / (1 - 1 / 2) ^ 7) ^ (12 * (m * 2 ^ m) + 8 * z ^ 53) * ((rc (8 * z ^ 53)) + 1) ^ (8 * z ^ 53) * 2 ^ (z ^ 4 * (m * 2 ^ m)))) ≤ Real.exp ((rc z) ^ 5 * (rc (m * 2 ^ m))) := by
  exact (
    let count4 : ℕ := 12 * (m * 2 ^ m) + 8 * z ^ 53;
    let count5 : ℕ := z ^ 4 * (m * 2 ^ m);
    let count6 : ℕ := 8 * z ^ 53;
    let count9 : ℕ := m * 2 ^ m;
    let raa := (rc z);
    let rab := (rc count9);
    let rac := (rc count6);
    let rad := (rc dk);
    let rae := (rc m);
    let raf := (rc (2 ^ m));
    let rag := (rc (z ^ 53));
    let rah := (rc 8);
    let rai := (rc (z ^ 4));
    let raj := (rc 2);
    let rak := (rc count5);
    let ral := (rc count4);
    let ram := (rc 12);
    let ran := (rc (12 * count9));
    let waa := @Pack.Slots.nil 4;
    let wab := stack ((10 ^ 6 / (1 - 1 / 2) ^ 7) ^ count4 * (rac + 1) ^ count6) waa;
    let wac := Pack.Env.mk 4 (Pack.up 4 1) wab;
    let wad := @RealTerm.zero;
    let wae := @RealTerm.lt wad ((10 ^ 6 / (1 - 1 / 2) ^ 7) ^ count4 * (rac + 1) ^ count6);
    let waf := @RealTerm.lt wad ((10 ^ 6 / (1 - 1 / 2) ^ 7) ^ count4 * (rac + 1) ^ count6 * 2 ^ count5);
    let wag := @Rules.mul_rules false ((10 ^ 6 / (1 - 1 / 2) ^ 7) ^ count4 * (rac + 1) ^ count6) (2 ^ count5);
    let wah := @Rules.pow_rules false 2 count5;
    let wai := @Pack.Slots.nil 12;
    let waj := stack 2 (stack 1 wai);
    let wak := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 1)) waj;
    let wal := step (start waj);
    let wam := @Rules.one_rule;
    let wan := @Rules.Scale.nat 2;
    let wao := endLT (Pack.zeroP wak) (minusW (start waj)) 0 (sumW (mulW 1 (testLT (Pack.zeroM wak) (plusW wal) wam)) (testRev (sM 2 (minusW wal)) (plusW (start waj)) (@Rules.Scale.linear 2 1 false 2 0 wan))) rfl;
    let wap := @Rules.mul_rules false (Real.exp ((rad + 1) * (rab / raa ^ 54)) ^ count6 * jetBound (z, m) A) ((10 ^ 6 / (1 - 1 / 2) ^ 7) ^ count4 * (rac + 1) ^ count6 * 2 ^ count5);
    let waq := @Rules.mul_rules false (Real.exp ((rad + 1) * (rab / raa ^ 54)) ^ count6) (jetBound (z, m) A);
    let war := (@Rules.pow_rules false (Real.exp ((rad + 1) * (rab / raa ^ 54))) count6).2;
    let was := @Rules.exp_false ((rad + 1) * (rab / raa ^ 54));
    let wat := war.1 was.1;
    let wau := waq.1 wat hjet.1;
    let wav := @Rules.mul_rules false (Real.exp ((rad + 1) * (rab / raa ^ 54)) ^ count6 * A ^ 2 ^ m) (Real.exp ((rad + 1) * (rab / raa ^ 54)) ^ count6 * jetBound (z, m) A * ((10 ^ 6 / (1 - 1 / 2) ^ 7) ^ count4 * (rac + 1) ^ count6 * 2 ^ count5));
    let waw := @Rules.mul_rules false (Real.exp ((rad + 1) * (rab / raa ^ 54)) ^ count6) (A ^ 2 ^ m);
    let wax := (@Rules.pow_rules false A (2 ^ m)).2;
    let way := waw.1 wat (wax.1 (@chainSW wad 1 A wam hA));
    let waz := @Rules.mul_rules false ((10 ^ 6 / (1 - 1 / 2) ^ 7) ^ count4) ((rac + 1) ^ count6);
    let waA := (@Rules.pow_rules false (10 ^ 6 / (1 - 1 / 2) ^ 7) count4).2;
    let waB := stack (10 ^ 6 * ((1 - 1 / 2) ^ 7)⁻¹) (stack (((1 - 1 / 2) ^ 7)⁻¹) (@Pack.Slots.nil 4000004));
    let waC := Pack.Env.mk 4000004 (Pack.up 4000004 (Pack.up 4000004 1)) waB;
    let waD := step (start waB);
    let waE := @Rules.inv_rules false ((1 - 1 / 2) ^ 7);
    let waF := (@Rules.npowLit false (1 - 1 / 2) 7 rfl).2;
    let waG := stack (1 - 1 / 2) (stack 1 wai);
    let waH := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 1)) waG;
    let waI := Pack.zeroP waH;
    let waJ := minusW (start waG);
    let waK := step (start waG);
    let waL := sP 2 (plusW (start waG));
    let waM := stack 1 (@Pack.Slots.nil 24);
    let waN := start (stack (1 - 1 / 2) (stack (1 * 2⁻¹) waM));
    let waO := step (step waN);
    let waP := @RealTerm.scale 2 (1 * 2⁻¹);
    let waQ := @Rules.Scale.linear (1 * 2⁻¹) 1 false 1 1 (@Rules.Scale.mul 1 (2⁻¹) false 1 1 false 1 2 @Rules.Scale.one (@Rules.Scale.inv 2 false 2 1 wan));
    let waR := @RealTerm.eqLe waP 1 waQ;
    let waS := @Rules.sub_rule 1 (1 / 2);
    let waT := testLT (Pack.zeroM waH) (plusW waK) wam;
    let waU := @Rules.Scale.left (10 ^ 6) (((1 - 1 / 2) ^ 7)⁻¹) false 1000000 1 (@Rules.Scale.pow 10 6 10 1 (@Rules.Scale.nat 10));
    let waV := @Rules.pow_rules false (rac + 1) count6;
    let waW := stack (rac + 1) (stack (rac) (stack 1 wai));
    let waX := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 (Pack.up 12 1))) waW;
    let waY := Pack.zeroM waX;
    let waZ := step (start waW);
    let wba := (@Rules.nat_rules count6).1;
    let wbb := @Rules.add_rule (rac) 1;
    let wbc := @Rules.L false (rag);
    let wbd := @Rules.L false (Rules.L false (rac + 1) * rag);
    let wbe := @Rules.L false (rae * raf);
    let wbf := @Rules.L false (raa ^ 53);
    let wbg := @Rules.L false (rac + 1);
    let wbh := @Rules.L false wbg;
    let wbi := @Rules.L false (raa ^ 5);
    let wbj := @Rules.L false (raa ^ 5 * rab);
    let wbk := @Rules.L false (rae * raj ^ m);
    let wbl := @Rules.L false (raa ^ 5 * (rae * raf));
    let wbm := @Rules.L false (rae);
    let wbn := @Rules.L false wbm;
    let wbo := @Rules.L false wbn;
    let wbp := @Asym.costOf 1048576 1;
    let wbq := @Rules.L false A;
    let wbr := @Rules.L false wbq;
    let wbs := @Asym.costOf 1048576 wbr;
    let wbt := @Rules.L false (rad + 1);
    let wbu := @Asym.costOf 1048576 wbt;
    let wbv := @Asym.envelope wbs wbu;
    let wbw := @Asym.envelope wbp wbv;
    let wbx := @Rules.L false 2;
    let wby := @Rules.L false wbx;
    let wbz := @Asym.costOf 1048576 wby;
    let wbA := @Rules.L false (10 ^ 6 * ((1 - 1 / 2) ^ 7)⁻¹);
    let wbB := @Rules.L false wbA;
    let wbC := @Asym.costOf 1048576 wbB;
    let wbD := @Asym.envelope wbz wbC;
    let wbE := @Rules.Scale.K false 1000000 1;
    let wbF := @Asym.costOf 1048576 wbE;
    let wbG := @Rules.Scale.K false 15625 1;
    let wbH := @Asym.costOf 1048576 wbG;
    let wbI := @Asym.envelope wbF wbH;
    let wbJ := @Asym.envelope wbD wbI;
    let wbK := @Asym.envelope wbw wbJ;
    let wbL := @Asym.costOf 1048576 wbK;
    let wbM := @Asym.costOf 1048576 ((rac + 1) ^ count6);
    let wbN := @Asym.costOf 1048576 (Rules.L false (10 ^ 6 * ((1 - 1 / 2) ^ 7)⁻¹) * rac);
    let wbO := @Asym.envelope wbM wbN;
    let wbP := @Asym.envelope wbL wbO;
    let wbQ := @Rules.L false (raj ^ m);
    let wbR := @Rules.L false (raa);
    let wbS := @Rules.L false wbR;
    let wbT := @Rules.L false ((rac + 1) ^ count6);
    let wbU := stack wbc (stack wbd (stack wbe (stack wbf (stack wbh (stack (@Rules.L false (Rules.L false A * raj ^ m)) (stack wbi (stack wbj (stack wbk (stack wbl (stack (rac * Rules.L false (rac + 1)) (stack wbo (stack wbn (stack wbm (stack wbP (stack wbQ
       (stack wbS (stack (Rules.L false (rac + 1) * rag) (stack wbR (stack wbK (stack wbT (stack ((rac + 1) ^ count6) (stack (Rules.L false (rac + 1) * (rah * rag)) (stack wbx (stack wbr (stack (@Rules.L false (raf * Rules.L false A)) (stack 1 (@Pack.Slots.nil
       kQ0)))))))))))))))))))))))))));
    let wbV := step (start wbU);
    let wbW := step (step wbV);
    let wbX := step (step wbW);
    let wbY := step (step wbX);
    let wbZ := step (step wbY);
    let wca := step (step wbZ);
    let wcb := step (step wca);
    let wcc := step (step wcb);
    let wcd := step (step wcc);
    let wce := step (step wcd);
    let wcf := plusW (step wcd);
    let wcg := @Asym.wideTail false wbK 2 (raa) (id evt737);
    let wch := @Asym.wideHead false wbK 2 wbR wcg;
    let wci := step (step wce);
    let wcj := step (step wci);
    let wck := step (step wcj);
    let wcl := plusW (step wck);
    let wcm := minusW (step wck);
    let wcn := @Rules.log_two_false;
    let wco := @Asym.wideTail false wbP 2 (rae) (id evt781);
    let wcp := @Asym.wideTail false wbP 1 wbm wco;
    let wcq := @Asym.wideHead false wbP 0 wbo (@Asym.wideTail false wbP 0 wbn wcp);
    let wcr := minusW (step wcd);
    let wcs := (@Rules.npowLit false (raa) 5 rfl).2;
    let wct := @Rules.nat_pow z 53;
    let wcu := @Rules.compareEq false (rag) (raa ^ 53) wct;
    let wcv := (@Rules.npowLit false (raa) 53 rfl).2;
    let wcw := @Rules.nat_mul m (2 ^ m);
    let wcx := @Monomial.Proof.dist (raa ^ 5) (rab) (rae * raf) (raa ^ 5 * rab) (raa ^ 5 * (rae * raf)) (@Monomial.Proof.rfl' (raa ^ 5 * rab)) (@Monomial.Proof.rfl' (raa ^ 5 * (rae * raf))) wcw;
    let wcy := @Rules.compareEq false (raa ^ 5 * rab) (raa ^ 5 * (rae * raf)) wcx;
    let wcz := @Rules.nat_pow 2 m;
    let wcA := @Rules.compareEq false (rae * raf) (rae * raj ^ m) (@Monomial.Proof.dist (rae) (raf) (raj ^ m) (rae * raf) (rae * raj ^ m) (@Monomial.Proof.rfl' (rae * raf)) (@Monomial.Proof.rfl' (rae * raj ^ m)) wcz);
    let wcB := @Monomial.Proof.single wbq;
    let wcC := @Monomial.Proof.single (raf);
    let wcD := @Monomial.Proof.single wbg;
    let wcE := @Monomial.Proof.single (rac);
    let wcF := @Monomial.Proof.rfl' (Rules.L false (rac + 1) * (rah * rag));
    let wcG := @Rules.nat_mul 8 (z ^ 53);
    let wcH := @Monomial.Proof.dist wbg (rac) (rah * rag) (rac * Rules.L false (rac + 1)) (Rules.L false (rac + 1) * (rah * rag)) (@Monomial.Proof.join (Rules.L false (rac + 1) * rac) (rac * Rules.L false (rac + 1)) (rac * (Rules.L false (rac + 1) * 1))
       (@Monomial.Proof.merge wbg (rac) (Rules.L false (rac + 1) * 1) (rac * 1) (rac * (Rules.L false (rac + 1) * 1)) wcD wcE (@Monomial.Proof.takeR (rac) (Rules.L false (rac + 1) * 1) 1 (Rules.L false (rac + 1) * 1) (@Monomial.Proof.right (Rules.L false (rac
       + 1) * 1)))) (@Monomial.Proof.merge (rac) wbg (rac * 1) (Rules.L false (rac + 1) * 1) (rac * (Rules.L false (rac + 1) * 1)) wcE wcD (@Monomial.Proof.takeL (rac) 1 (Rules.L false (rac + 1) * 1) (Rules.L false (rac + 1) * 1) (@Monomial.Proof.left (Rules.L
       false (rac + 1) * 1))))) wcF wcG;
    let wcI := @Rules.Scale.left (rah) (rag) false 8 1 (@Rules.Scale.nat 8);
    let wcJ := @Rules.Scale.linear (rah * rag) (rag) false 8 0 wcI;
    let wcK := @Monomial.Proof.dist wbg (rah * rag) (@RealTerm.scale 8 (rag)) (Rules.L false (rac + 1) * (rah * rag)) (@RealTerm.scale 8 (Rules.L false (rac + 1) * rag)) wcF (@Monomial.Proof.scale wbg 8 (rag) (Rules.L false (rac + 1) * rag)
       (@Monomial.Proof.rfl' (Rules.L false (rac + 1) * rag))) wcJ;
    let wcL := @RealTerm.reflex wbK;
    let wcM := @Asym.envelopeLeft wbK wbw wbJ wcL;
    let wcN := @Asym.envelopeRight wbK wbp wbv wcM;
    let wcO := @RealTerm.reflex wbP;
    let wcP := @Asym.envelopeRight wbP wbL wbO wcO;
    let wcQ := (@Asym.costSpecs wbP 1048576 ((rac + 1) ^ count6) (@Asym.envelopeLeft wbP wbM wbN wcP)).1;
    let wcR := minusW (step wcc);
    let wcS := sP 1048576 wcl;
    let wcT := @Pack.Slots.nil 4194308;
    let wcU := stack wbK (stack 1 wcT);
    let wcV := Pack.Env.mk 4194308 (Pack.up 4194308 (Pack.up 4194308 1)) wcU;
    let wcW := step (start wcU);
    let wcX := endLT (Pack.zeroP wcV) (minusW (start wcU)) 0 (sumW (mulW 1048575 (testLT (Pack.zeroM wcV) (plusW wcW) wam)) (testLE (sM 1048576 (minusW wcW)) (plusW (start wcU)) ((@Asym.costSpecs wbK 1048576 1 (@Asym.envelopeLeft wbK wbp wbv wcM)).1))) rfl;
    let wcY := @RealTerm.weaken wad wbK wcX;
    let wcZ := @chainWS wad wbK wbR wcY wch;
    let wda := ((@Rules.log_rules false wbR).2).1 (@RealTerm.weaken wad wbR wcZ);
    let wdb := stack wbK (stack wbP wcT);
    let wdc := Pack.Env.mk 4194308 (Pack.up 4194308 (Pack.up 4194308 1)) wdb;
    let wdd := step (start wdb);
    let wde := @RealTerm.weaken wad wbP (endLT (Pack.zeroP wdc) (minusW wdd) 0 (sumW (mulW 1048575 (testLT (Pack.zeroM wdc) (plusW (start wdb)) wcX)) (testLE (sM 1048576 (minusW (start wdb))) (plusW wdd) ((@Asym.costSpecs wbP 1048576 wbK (@Asym.envelopeLeft
       wbP wbL wbO wcO)).1))) rfl);
    let wdf := ((@Rules.log_rules false wbm).2).1 (@RealTerm.weaken wad wbm (@chainWS wad wbP wbm wde (@Asym.wideHead false wbP 2 wbm wco)));
    let wdg := ((@Rules.log_rules false wbn).2).1 (@RealTerm.weaken wad wbn (@chainWS wad wbP wbn wde (@Asym.wideHead false wbP 1 wbn wcp)));
    let wdh := stack (rac) (stack (rac + 1) (stack 1 wai));
    let wdi := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 (Pack.up 12 1))) wdh;
    let wdj := Pack.zeroP wdi;
    let wdk := step (start wdh);
    let wdl := Pack.zeroM wdi;
    let wdm := plusW (start wdh);
    let wdn := plusW (step wdk);
    let wdo := testRev (aM (minusW (start wdh)) (minusW (step wdk))) (plusW wdk) wbb;
    let wdp := ((@Rules.log_rules false ((rac + 1) ^ count6)).2).1 (waV.1 (@RealTerm.weaken wad (rac + 1) (endLT wdj (minusW wdk) 0 (sumW (testLE wdl wdm wba) (sumW (testLT wdl wdn wam) wdo)) rfl)));
    let wdq := @Rules.mul_rules false (rae) (raj ^ m);
    let wdr := @chainWS wad wbP (rae) wde (@Asym.wideHead false wbP 3 (rae) (id evt781));
    let wds := (@Rules.pow_rules false (raj) m).2;
    let wdt := wdq.2.2.2.2.2.2.2.2.2.2.1 (wdq.1 wdr (wds.1 wao));
    let wdu := @Rules.mul_rules false (raa ^ 5) (rae * raf);
    let wdv := @chainWS wad wbK (raa) wcY (@Asym.wideHead false wbK 3 (raa) (id evt737));
    let wdw := (@Rules.mul_rules false (rae) (raf)).1 wdr (@chainSW wad (raj ^ m) (raf) (wds.1 wao) (@RealTerm.eqGe (raf) (raj ^ m) wcz));
    let wdx := wdu.1 (wcs.1 wdv) wdw;
    let wdy := wdu.2.2.2.2.2.2.2.2.2.2.1 wdx;
    let wdz := @RealTerm.scale kQ1 1;
    let wdA := @Rules.L false wbS;
    let wdB := @Rules.L false 1;
    let wdC := @Asym.wideTail false wbK 1 wbR wcg;
    let wdD := @chainWS wad wbK wbS wcY (@Asym.wideHead false wbK 1 wbS wdC);
    let wdE := stack wdA (stack wbx (stack wdB (stack 1 (@Pack.Slots.nil 576555600))));
    let wdF := step (start wdE);
    let wdG := Pack.Env.mk 576555600 (Pack.up 576555600 (Pack.up 576555600 (Pack.up 576555600 (Pack.up 576555600 1)))) wdE;
    let wdH := @Rules.log_one_rule false;
    let wdI := @RealTerm.eqLe wdB wad wdH;
    let wdJ := step (step wdF);
    let wdK := start (stack wbx (stack 1 (@Pack.Slots.nil 680)));
    let wdL := start (stack wbK (stack wbE (stack 1 (@Pack.Slots.nil 15833498624))));
    let wdM := step (step wdL);
    let wdN := @Rules.Scale.K false 2 1;
    let wdO := start (stack wbG (stack wdN (stack 1 (stack wbE (@Pack.Slots.nil 55670000)))));
    let wdP := step (step wdO);
    let wdQ := start (stack wdN (stack wbx (stack 1 (@Pack.Slots.nil 1076))));
    let wdR := step (step wdQ);
    let wdS := @Rules.Scale.K2 false;
    let wdT := @Rules.Scale.K false 5 1;
    let wdU := start (stack wdT (stack wbG (stack 1 (@Pack.Slots.nil 850232))));
    let wdV := step (step wdU);
    let wdW := start (stack wdT (stack wbx (stack 1 (@Pack.Slots.nil 503944))));
    let wdX := step (step wdW);
    let wdY := (@Rules.Scale.enclose false 5 256 594 595 rfl rfl).1;
    let wdZ := @Rules.Scale.Kpower false 15625 6 5 rfl;
    let wea := endLT (sP 61479 (plusW wdV)) (sM 6400 (minusW (step wdU))) 1 (sumW (mulW 5 (testLT (sM 20493 (minusW wdV)) (sP 12800 (plusW wdU)) (endLT (sP 20493 (plusW wdX)) (sM 12800 (minusW wdW)) 1 (sumW (mulW 593 (testLT (sM 69 (minusW wdX)) (sP 100 (plusW
       (step wdW))) wcn.1)) (mulW 99 (testLE (sM 594 (minusW (step wdW))) (sP 256 (plusW wdW)) wdY))) rfl))) (mulW 12799 (testRev (sM 6 (minusW wdU)) (plusW (step wdU)) wdZ))) rfl;
    let web := @Rules.Scale.Kproduct false 1000000 6 2 15625 rfl rfl;
    let wec := @Asym.envelopeRight wbK wbw wbJ wcL;
    let wed := @Asym.envelopeRight wbK wbD wbI wec;
    let wee := @Asym.wideHead false wbK 0 wdA (@Asym.wideTail false wbK 0 wbS wdC);
    let wef := @RealTerm.notLe wbS wdz (@revLe (@RealTerm.le wbS wdz) wdA (@RealTerm.add wdB (@RealTerm.scale 64 wbx)) (@Rules.compareLe false false false 0 64 wbS 1 wdD) (endLT (aP (plusW (step wdF)) (sP 64 (plusW wdF))) (minusW (start wdE)) 9 (sumW (sumW
       (mulW 9 (testLE (minusW (step wdF)) (Pack.zeroP wdG) wdI)) (mulW 63 (testLT (sM 10 (minusW wdF)) (sP 7 (plusW wdJ)) (endLT (sP 10 (plusW wdK)) (sM 7 (minusW (step wdK))) 9 (testLT (sM 100 (minusW wdK)) (sP 70 (plusW (step wdK))) wcn.2) rfl)))) (sumW
       (mulW 9 (testLT (sM 14413824 (minusW wdJ)) (plusW (start wdE)) (@chainSW (@RealTerm.scale 14413824 1) wbK wdA (endLT (sP 14413824 (plusW wdM)) (minusW wdL) 255 (sumW (mulW 1048575 (testLT (sM 3519 (minusW wdM)) (sP 256 (plusW (step wdL))) (endLT (sP
       3519 (plusW wdP)) (sM 256 (minusW (step wdP))) 2499 (sumW (mulW 38399 (testLT (sM 69 (minusW wdP)) (sP 100 (plusW (step wdO))) (endLT (sP 69 (plusW wdR)) (sM 100 (minusW wdQ)) 0 (sumW (testLT (sM 69 (minusW wdR)) (sP 100 (plusW (step wdQ))) wcn.1) (mulW
       99 (testRev (minusW (step wdQ)) (plusW wdQ) wdS))) rfl))) (sumW (mulW 99 (testLT (sM 61479 (minusW wdP)) (sP 6400 (plusW wdO)) wea)) (mulW 639999 (testRev (aM (sM 6 (minusW (step wdO))) (minusW wdO)) (plusW (step wdP)) web)))) rfl))) (mulW 255 (testLE
       (sM 1048576 (minusW (step wdL))) (plusW wdL) ((@Asym.costSpecs wbK 1048576 wbE (@Asym.envelopeLeft wbK wbF wbH wed)).1)))) rfl) (@RealTerm.weaken wbK wdA wee)))) (mulW 144137791 (testLT (Pack.zeroM wdG) (plusW wdJ) wam)))) rfl));
    let weg := @Rules.mul_rules false wbg (rag);
    let weh := stack wbg (stack wbx (stack wdB (@Pack.Slots.nil 264)));
    let wei := Pack.Env.mk 264 (Pack.up 264 (Pack.up 264 (Pack.up 264 1))) weh;
    let wej := Pack.zeroM wei;
    let wek := step (start weh);
    let wel := stack wbx (stack 1 (@Pack.Slots.nil 676));
    let wem := Pack.Env.mk 676 (Pack.up 676 (Pack.up 676 1)) wel;
    let wen := step (start wel);
    let weo := endLT (Pack.zeroP wem) (minusW (start wel)) 99 (sumW (mulW 68 (testLE (Pack.zeroM wem) (plusW wen) (@RealTerm.weaken wad 1 wam))) (testLT (sM 69 (minusW wen)) (sP 100 (plusW (start wel))) wcn.1)) rfl;
    let wep := @RealTerm.weaken wad wbx weo;
    let weq := stack 1 (@Pack.Slots.nil kQ2);
    let wer := stack (rac + 1) weq;
    let wes := step (start wer);
    let wet := start (stack (rac) (stack (rac + 1) (stack 1 (@Pack.Slots.nil 120213071208666582361309484))));
    let weu := step (step wet);
    let wev := start (stack (rac) (stack (rah * rag) weq));
    let wew := step (step wev);
    let wex := start (stack (rag) (stack (rah * rag) (stack 1 (@Pack.Slots.nil 120213071208666582361310084))));
    let wey := step (step wex);
    let wez := start (stack (rag) (stack (raa ^ 53) (stack 1 (@Pack.Slots.nil 15026633901083322795163848))));
    let weA := step (step wez);
    let weB := start (stack wbf (stack (raa ^ 53) (stack 1 (@Pack.Slots.nil 15026633901083322906574948))));
    let weC := step (step weB);
    let weD := start (stack wbR (stack wbf (stack 1 (@Pack.Slots.nil 229288237016041919768))));
    let weE := step (step weD);
    let weF := start (stack wbS (stack wbR (stack 1 (@Pack.Slots.nil 4326193151357485156))));
    let weG := step (step weF);
    let weH := start (stack wdA (stack wbS (stack 1 (@Pack.Slots.nil 66012580151396))));
    let weI := step (step weH);
    let weJ := start (stack wdA (stack wbK (stack 1 (@Pack.Slots.nil 1007272136))));
    let weK := step (step weJ);
    let weL := start (stack wbK (stack wbG (stack 1 (@Pack.Slots.nil 284705186816))));
    let weM := step (step weL);
    let weN := endLT (sP kQ3 (plusW wew)) (sM 25 (minusW wev)) 0 (sumW (testLT (sM kQ3 (minusW wew)) (sP 25 (plusW (step wev))) (endLT (sP kQ3 (plusW wey)) (sM 25 (minusW (step wex))) 0 (sumW (mulW 7 (testLT (sM kQ4 (minusW wey)) (sP 25 (plusW wex)) (endLT (sP
       kQ4 (plusW weA)) (sM 25 (minusW wez)) 0 (sumW (testLT (sM kQ4 (minusW weA)) (sP 25 (plusW (step wez))) (endLT (sP kQ4 (plusW weC)) (sM 25 (minusW (step weB))) 0 (sumW (mulW 65535 (testLT (sM kQ5 (minusW weC)) (sP 25 (plusW weB)) (endLT (sP kQ5 (plusW
       weE)) (sM 25 (minusW (step weD))) 0 (sumW (mulW 52 (testLT (sM kQ6 (minusW weE)) (sP 25 (plusW weD)) (endLT (sP kQ6 (plusW weG)) (sM 25 (minusW (step weF))) 0 (sumW (mulW 65535 (testLT (sM kQ7 (minusW weG)) (sP 25 (plusW weF)) (endLT (sP kQ7 (plusW
       weI)) (sM 25 (minusW (step weH))) 0 (sumW (mulW 65535 (testLT (sM 251817984 (minusW weI)) (sP 25 (plusW weH)) (endLT (sP 251817984 (plusW weK)) (sM 25 (minusW weJ)) 0 (sumW (testLT (sM 251817984 (minusW weK)) (sP 25 (plusW (step weJ))) (endLT (sP
       251817984 (plusW weM)) (sM 25 (minusW weL)) 255 (sumW (mulW 1048575 (testLT (sM 61479 (minusW weM)) (sP 6400 (plusW (step weL))) wea)) (mulW 6399 (testLE (sM 1048576 (minusW (step weL))) (plusW weL) ((@Asym.costSpecs wbK 1048576 wbG (@Asym.envelopeRight
       wbK wbF wbH wed)).1)))) rfl)) (mulW 24 (testLT (minusW (step weJ)) (plusW weJ) wee))) rfl))) (mulW 24 (testLT (sM 65536 (minusW weH)) (aP (plusW (step weH)) (sP 1048576 (plusW weI))) (((@Rules.log_rules false wbS).2).1 (@RealTerm.weaken wad wbS wdD)))))
       rfl))) (mulW 24 (testLT (sM 65536 (minusW weF)) (aP (plusW (step weF)) (sP 1048576 (plusW weG))) wda))) rfl))) (mulW 24 (testRev (sM 53 (minusW weD)) (plusW (step weD)) wcv.2.1))) rfl))) (mulW 24 (testLT (sM 65536 (minusW weB)) (aP (plusW (step weB))
       (sP 1048576 (plusW weC))) (((@Rules.log_rules false (raa ^ 53)).2).1 (@chainWW wad (rag) (raa ^ 53) ((@Rules.nat_rules (z ^ 53)).1) (@RealTerm.eqLe (rag) (raa ^ 53) wct)))))) rfl)) (mulW 24 (testRev (minusW (step wez)) (plusW wez) wct))) rfl))) (mulW 24
       (testRev (sM 8 (minusW wex)) (plusW (step wex)) wcJ))) rfl)) (mulW 24 (testRev (minusW (step wev)) (plusW wev) wcG))) rfl;
    let weO := @chainSW wad (raa ^ 53) (rag) (wcv.1 wdv) (@RealTerm.eqGe (rag) (raa ^ 53) wct);
    let weP := weg.1 (endLT (Pack.zeroP wei) (minusW (start weh)) 0 (sumW (testLE wej (plusW (step wek)) (@RealTerm.eqGe wdB wad wdH)) (sumW (mulW 63 (testLE wej (plusW wek) wep)) (testLT (aM (minusW (step wek)) (sM 64 (minusW wek))) (plusW (start weh))
       (@Rules.compareLt false false false 64 0 1 (rac + 1) wam (endLT (sP kQ1 (plusW wes)) (minusW (start wer)) 24 (sumW (testLT (sM kQ8 (minusW wes)) (sP 25 (plusW (start wer))) (endLT (sP kQ8 (plusW weu)) (sM 25 (minusW (step wet))) 0 (sumW (testLT (sM kQ3
       (minusW weu)) (sP 25 (plusW wet)) weN) (mulW 24 (testRev (aM (minusW wet) (minusW weu)) (plusW (step wet)) wbb))) rfl)) (mulW 30052806633564802851536920 (testLT (Pack.zeroM (Pack.Env.mk kQ2 (Pack.up kQ2 (Pack.up kQ2 1)) wer)) (plusW wes) wam))) rfl)))))
       rfl) weO;
    let weQ := weg.2.2.2.2.2.2.2.2.2.2.1 weP;
    let weR := ((@Rules.log_rules false (Rules.L false (rac + 1) * rag)).2).1 (@RealTerm.weaken wad (Rules.L false (rac + 1) * rag) weP);
    let weS := @Rules.mul_rules false (rae) (@Rules.L false (raj));
    let weT := weS.1 wdr weo;
    let weU := @Rules.Scale.K false 8 1;
    let weV := @Rules.L false (rah * rag);
    let weW := stack wbc (stack wbS (stack wbR (stack (@Rules.L false (rac)) (stack wbf (stack weU (stack wdN (stack wbg (stack wbx (stack weV (stack 1 (@Pack.Slots.nil kQ9)))))))))));
    let weX := step (start weW);
    let weY := plusW (step weX);
    let weZ := step (step weX);
    let wfa := step (step weZ);
    let wfb := step (step wfa);
    let wfc := step (step wfb);
    let wfd := plusW (step wfc);
    let wfe := minusW (step wfc);
    let wff := @Rules.Scale.Kpower false 8 3 2 rfl;
    let wfg := (@Rules.Scale.lift false (rah * rag) (rag) false 8 1 wcI rfl).1 weO;
    let wfh := stack (rag) (stack (rah * rag) (@Pack.Slots.nil 36));
    let wfi := Pack.Env.mk 36 (Pack.up 36 (Pack.up 36 1)) wfh;
    let wfj := step (start wfh);
    let wfk := endLT (Pack.zeroP wfi) (minusW wfj) 0 (sumW (mulW 7 (testLT (Pack.zeroM wfi) (plusW (start wfh)) weO)) (testRev (sM 8 (minusW (start wfh))) (plusW wfj) wcJ)) rfl;
    let wfl := start (stack 1 waa);
    let wfm := Pack.zeroM (Pack.Env.mk 4 (Pack.up 4 1) (stack 1 waa));
    let wfn := @Rules.compareLe false false false 5 0 wbR wbg wcZ (endLE (sP 32 weY) (minusW wfb) 99 (sumW (sumW (sumW (mulW 2538744221190721264680960206 (testLT (Pack.zeroM (Pack.Env.mk kQ9 (Pack.up kQ9 (Pack.up kQ9 (Pack.up kQ9 (Pack.up kQ9 (Pack.up kQ9
       (Pack.up kQ9 (Pack.up kQ9 (Pack.up kQ9 (Pack.up kQ9 (Pack.up kQ9 (Pack.up kQ9 1))))))))))) weW)) wfd wam)) (mulW 2 (testLT (sM 69 wfe) (sP 100 (plusW (step wfb))) wcn.1))) (sumW (mulW 99 (testRev (minusW wfc) (plusW weZ) (@Rules.compareEq false (rac)
       (rah * rag) wcG))) (sumW (mulW 99 (testRev (minusW (step weZ)) (plusW (start weW)) wcu)) (mulW 99 (testRev (sM 53 (minusW (step weX))) (plusW (step weZ)) wcv.2.1))))) (sumW (sumW (mulW 299 (testRev (minusW (step wfb)) (plusW (step wfa)) wdS)) (sumW
       (mulW 99 (testRev (sM 3 (minusW (step wfa))) (plusW wfa) wff)) (mulW 2099 (testLT (sM 65536 (minusW weX)) (aP weY (sP 1048576 wfd)) wda)))) (sumW (mulW 99 (testRev (aM (minusW (start weW)) (minusW wfa)) (plusW wfc) wfg)) (sumW (mulW 137625599 (testLT
       (sM kQ1 wfe) (plusW weX) wef)) (mulW 99 (testLE (minusW weZ) (plusW wfb) (@Rules.compareLe false false false 0 0 (rac) (rac + 1) (@chainSW wad (rah * rag) (rac) wfk (@RealTerm.eqGe (rac) (rah * rag) wcG)) (endLE wdm (minusW wdk) 0 (sumW wdo (testLE (nM
       wdn) wdj (endLE (minusW wfl) wfm 0 (testLT wfm (plusW wfl) wam) rfl))) rfl)))))))) rfl);
    let wfo := @chainSW wad (raa ^ 5 * (rae * raf)) (raa ^ 5 * rab) wdx (@RealTerm.eqGe (raa ^ 5 * rab) (raa ^ 5 * (rae * raf)) wcx);
    let wfp := @Rules.L false (raa ^ 54);
    let wfq := @Rules.L false ((raa ^ 54)⁻¹);
    let wfr := @Rules.L false (Real.exp ((rad + 1) * (rab / raa ^ 54)));
    let wfs := stack wbf (stack wfp (stack wbh (stack (@Rules.L false (rae * Rules.L false raj)) (stack wfq (stack wby (stack (rac * Rules.L false (rac + 1)) (stack (ral * Rules.L false (10 ^ 6 / (1 - 1 / 2) ^ 7)) (stack (rae * Rules.L false raj) (stack wbQ
       (stack (rab * (raa ^ 54)⁻¹) (stack (rak * Rules.L false 2) (stack wbT (stack (@Rules.L false ((10 ^ 6 / (1 - 1 / 2) ^ 7) ^ count4)) (stack ((rac + 1) ^ count6) (stack wbc (stack wbd (stack ((rad + 1) * (rab / raa ^ 54)) (stack wfr (stack wbe (stack
       (@Rules.L false (2 ^ count5)) (stack (@Rules.L false ((10 ^ 6 / (1 - 1 / 2) ^ 7) ^ count4 * (rac + 1) ^ count6)) (stack (@Rules.L false (jetBound (z, m) A)) (stack (raf * Rules.L false A) (stack (rac * Rules.L false (Real.exp ((rad + 1) * (rab / raa ^
       54)))) (stack (@Rules.L false ((10 ^ 6 / (1 - 1 / 2) ^ 7) ^ count4 * (rac + 1) ^ count6 * 2 ^ count5)) (stack (@Rules.L false (Real.exp ((rad + 1) * (rab / raa ^ 54)) ^ count6 * jetBound (z, m) A)) (stack (@Rules.L false ((raa ^ 54)⁻¹ * (rae * raf)))
       (stack (@Rules.L false (A ^ 2 ^ m)) (stack (@Rules.L false (Real.exp ((rad + 1) * (rab / raa ^ 54)) ^ count6)) (stack wbk (stack (@Rules.L false (Real.exp ((rad + 1) * (rab / raa ^ 54)) ^ count6 * jetBound (z, m) A * ((10 ^ 6 / (1 - 1 / 2) ^ 7) ^ count4
       * (rac + 1) ^ count6 * 2 ^ count5))) (stack (@Rules.L false (Real.exp ((rad + 1) * (rab / raa ^ 54)) ^ count6 * A ^ 2 ^ m)) (stack (@Rules.L false ((Real.exp ((rad + 1) * (rab / raa ^ 54)) ^ count6 * A ^ 2 ^ m) * (Real.exp ((rad + 1) * (rab / raa ^ 54))
       ^ count6 * jetBound (z, m) A * ((10 ^ 6 / (1 - 1 / 2) ^ 7) ^ count4 * (rac + 1) ^ count6 * 2 ^ count5)))) (stack (raa ^ 5 * rab) (stack (@Rules.L false (Real.exp (raa ^ 5 * rab))) (stack (raa * rab) (stack (@Rules.L false (Real.exp (raa * rab))) (stack
       wbo (stack wbn (stack (Rules.L false (10 ^ 6 * ((1 - 1 / 2) ^ 7)⁻¹) * (rae * raf)) (stack wbm (stack wbP (stack (Rules.L false (10 ^ 6 * ((1 - 1 / 2) ^ 7)⁻¹) * rab) (stack wbS (stack (Rules.L false (rac + 1) * rag) (stack wbR (stack (Rules.L false (10 ^
       6 * ((1 - 1 / 2) ^ 7)⁻¹) * (ram * rab)) (stack (Rules.L false (rac + 1) * (rah * rag)) (stack (Rules.L false (10 ^ 6 * ((1 - 1 / 2) ^ 7)⁻¹) * rac) (stack wbx (stack (Rules.L false (10 ^ 6 * ((1 - 1 / 2) ^ 7)⁻¹) * ran) (stack ((raa ^ 54)⁻¹ * (rae * raf))
       (stack wdB (stack 1 (@Pack.Slots.nil kQ10)))))))))))))))))))))))))))))))))))))))))))))))))))))));
    let wft := step (start wfs);
    let wfu := step (step wft);
    let wfv := step (step wfu);
    let wfw := step (step wfv);
    let wfx := step (step wfw);
    let wfy := step (step wfx);
    let wfz := step (step wfy);
    let wfA := step (step wfz);
    let wfB := step (step wfA);
    let wfC := step (step wfB);
    let wfD := step (step wfC);
    let wfE := step (step wfD);
    let wfF := step (step wfE);
    let wfG := step (step wfF);
    let wfH := step (step wfG);
    let wfI := step (step wfH);
    let wfJ := step (step wfI);
    let wfK := plusW (step wfJ);
    let wfL := step (step wfJ);
    let wfM := step (step wfL);
    let wfN := step (step wfM);
    let wfO := step (step wfN);
    let wfP := step (step wfO);
    let wfQ := step (step wfP);
    let wfR := step (step wfQ);
    let wfS := step (step wfR);
    let wfT := step (step wfS);
    let wfU := step (step wfT);
    let wfV := minusW (step wfU);
    let wfW := plusW (step wfS);
    let wfX := Pack.zeroM (Pack.Env.mk kQ10 (Pack.up kQ10 (Pack.up kQ10 (Pack.up kQ10 (Pack.up kQ10 (Pack.up kQ10 (Pack.up kQ10 (Pack.up kQ10 (Pack.up kQ10 (Pack.up kQ10 (Pack.up kQ10 (Pack.up kQ10 (Pack.up kQ10 (Pack.up kQ10 (Pack.up kQ10 (Pack.up kQ10
       (Pack.up kQ10 (Pack.up kQ10 (Pack.up kQ10 (Pack.up kQ10 (Pack.up kQ10 (Pack.up kQ10 (Pack.up kQ10 (Pack.up kQ10 (Pack.up kQ10 (Pack.up kQ10 (Pack.up kQ10 (Pack.up kQ10 (Pack.up kQ10 (Pack.up kQ10 (Pack.up kQ10 (Pack.up kQ10 (Pack.up kQ10 (Pack.up kQ10
       (Pack.up kQ10 (Pack.up kQ10 (Pack.up kQ10 (Pack.up kQ10 (Pack.up kQ10 (Pack.up kQ10 (Pack.up kQ10 (Pack.up kQ10 (Pack.up kQ10 (Pack.up kQ10 (Pack.up kQ10 (Pack.up kQ10 (Pack.up kQ10 (Pack.up kQ10 (Pack.up kQ10 (Pack.up kQ10 (Pack.up kQ10 (Pack.up kQ10
       (Pack.up kQ10 (Pack.up kQ10 (Pack.up kQ10 (Pack.up kQ10 1))))))))))))))))))))))))))))))))))))))))))))))))))))))) wfs);
    let wfY := plusW (step wfU);
    let wfZ := @Rules.exp_false (raa ^ 5 * rab);
    let wga := plusW (step wfE);
    let wgb := plusW (step wfy);
    let wgc := @Rules.inv_rules false (raa ^ 54);
    let wgd := plusW (step wfQ);
    let wge := (@Rules.npowLit false (raa) 54 rfl).2;
    let wgf := @Monomial.Proof.single ((raa ^ 54)⁻¹);
    let wgg := @Monomial.Proof.single (rab);
    let wgh := @Monomial.Proof.right ((raa ^ 54)⁻¹ * 1);
    let wgi := @Monomial.Proof.left ((raa ^ 54)⁻¹ * 1);
    let wgj := @Monomial.Proof.merge (rab) ((raa ^ 54)⁻¹) (rab * 1) ((raa ^ 54)⁻¹ * 1) (rab * ((raa ^ 54)⁻¹ * 1)) wgg wgf (@Monomial.Proof.takeL (rab) 1 ((raa ^ 54)⁻¹ * 1) ((raa ^ 54)⁻¹ * 1) wgi);
    let wgk := @Monomial.Proof.single wbA;
    let wgl := @Monomial.Proof.single (ral);
    let wgm := @Monomial.Proof.rfl' (Rules.L false (10 ^ 6 * ((1 - 1 / 2) ^ 7)⁻¹) * ran);
    let wgn := @Monomial.Proof.rfl' (Rules.L false (10 ^ 6 * ((1 - 1 / 2) ^ 7)⁻¹) * (ram * rab));
    let wgo := @Monomial.Proof.rfl' (Rules.L false (10 ^ 6 * ((1 - 1 / 2) ^ 7)⁻¹) * rab);
    let wgp := @Monomial.Proof.dist wbA (rab) (rae * raf) (Rules.L false (10 ^ 6 * ((1 - 1 / 2) ^ 7)⁻¹) * rab) (Rules.L false (10 ^ 6 * ((1 - 1 / 2) ^ 7)⁻¹) * (rae * raf)) wgo (@Monomial.Proof.rfl' (Rules.L false (10 ^ 6 * ((1 - 1 / 2) ^ 7)⁻¹) * (rae * raf)))
       wcw;
    let wgq := plusW (step wfO);
    let wgr := wav.2.2.2.2.2;
    let wgs := minusW (step wfP);
    let wgt := sP 1048576 wfY;
    let wgu := weS.2.2.2.2;
    let wgv := @Rules.mul_rules false ((raa ^ 54)⁻¹) (rae * raf);
    let wgw := wgv.2.2.2.2;
    let wgx := wap.2.2.2.2.2;
    let wgy := wgc.2.1 (wge.1 wdv);
    let wgz := wag.2.2.2.2.2.2;
    let wgA := @RealTerm.le ((10 ^ 6 / (1 - 1 / 2) ^ 7) ^ count4 * (rac + 1) ^ count6 * 2 ^ count5) wad;
    let wgB := @RealTerm.le ((10 ^ 6 / (1 - 1 / 2) ^ 7) ^ count4 * (rac + 1) ^ count6) wad;
    let wgC := stack wbx (stack 1 (@Pack.Slots.nil 1352));
    let wgD := step (start wgC);
    let wgE := @Monomial.Proof.single wfr;
    let wgF := @Monomial.Proof.rfl' 1;
    let wgG := @Monomial.Proof.right (Rules.L false (Real.exp ((rad + 1) * (rab / raa ^ 54))) * 1);
    let wgH := @Monomial.Proof.join (Rules.L false (Real.exp ((rad + 1) * (rab / raa ^ 54))) * rac) (rac * Rules.L false (Real.exp ((rad + 1) * (rab / raa ^ 54)))) (rac * (Rules.L false (Real.exp ((rad + 1) * (rab / raa ^ 54))) * 1)) (@Monomial.Proof.merge wfr
       (rac) (Rules.L false (Real.exp ((rad + 1) * (rab / raa ^ 54))) * 1) (rac * 1) (rac * (Rules.L false (Real.exp ((rad + 1) * (rab / raa ^ 54))) * 1)) wgE wcE (@Monomial.Proof.takeR (rac) (Rules.L false (Real.exp ((rad + 1) * (rab / raa ^ 54))) * 1) 1
       (Rules.L false (Real.exp ((rad + 1) * (rab / raa ^ 54))) * 1) wgG)) (@Monomial.Proof.merge (rac) wfr (rac * 1) (Rules.L false (Real.exp ((rad + 1) * (rab / raa ^ 54))) * 1) (rac * (Rules.L false (Real.exp ((rad + 1) * (rab / raa ^ 54))) * 1)) wcE wgE
       (@Monomial.Proof.takeL (rac) 1 (Rules.L false (Real.exp ((rad + 1) * (rab / raa ^ 54))) * 1) (Rules.L false (Real.exp ((rad + 1) * (rab / raa ^ 54))) * 1) (@Monomial.Proof.left (Rules.L false (Real.exp ((rad + 1) * (rab / raa ^ 54))) * 1))));
    let wgI := stack (rad + 1) (stack (rad) (stack 1 wai));
    let wgJ := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 (Pack.up 12 1))) wgI;
    let wgK := Pack.zeroM wgJ;
    let wgL := step (start wgI);
    let wgM := @Rules.add_rule (rad) 1;
    let wgN := endLT (Pack.zeroP wgJ) (minusW (start wgI)) 0 (sumW (testLE wgK (plusW wgL) ((@Rules.nat_rules dk).1)) (sumW (testLT wgK (plusW (step wgL)) wam) (testRev (aM (minusW wgL) (minusW (step wgL))) (plusW (start wgI)) wgM))) rfl;
    let wgO := @chainSW wad (rae * raf) (rab) wdw (@RealTerm.eqGe (rab) (rae * raf) wcw);
    let wgP := (@Rules.mul_rules false (rab) ((raa ^ 54)⁻¹)).1 wgO wgy;
    let wgQ := (@Rules.mul_rules false (rad + 1) (rab / raa ^ 54)).1 wgN wgP;
    let wgR := stack (rac) (stack 1 (@Pack.Slots.nil kQ11));
    let wgS := step (start wgR);
    let wgT := @Monomial.Proof.single (rad + 1);
    let wgU := @Monomial.Proof.takeL (rad + 1) 1 ((raa ^ 54)⁻¹ * 1) ((raa ^ 54)⁻¹ * 1) wgi;
    let wgV := @Monomial.Proof.merge (rad + 1) (rab * (raa ^ 54)⁻¹) ((rad + 1) * 1) (rab * ((raa ^ 54)⁻¹ * 1)) (rab * ((rad + 1) * ((raa ^ 54)⁻¹ * 1))) wgT wgj (@Monomial.Proof.takeR (rab) ((rad + 1) * 1) ((raa ^ 54)⁻¹ * 1) ((rad + 1) * ((raa ^ 54)⁻¹ * 1))
       wgU);
    let wgW := start (stack (rad + 1) (stack (rad) (stack 1 (@Pack.Slots.nil 16))));
    let wgX := step (step wgW);
    let wgY := stack (rad) (stack ((rc 0)) (stack 1 wai));
    let wgZ := step (start wgY);
    let wha := @RealTerm.scale 128 (Rules.L false (10 ^ 6 * ((1 - 1 / 2) ^ 7)⁻¹) * (rae * raf));
    let whb := @Rules.L false (Rules.L false (10 ^ 6 * ((1 - 1 / 2) ^ 7)⁻¹) * (rae * raf));
    let whc := stack wbl (stack wbe (stack wbS (stack wbR (stack wbK (stack whb (stack (@Rules.L false (Rules.L false (10 ^ 6 * ((1 - 1 / 2) ^ 7)⁻¹) * rab)) (stack wbi (stack wbx (stack wbB (stack wbj (stack (@Rules.L false (rab)) (stack 1 (@Pack.Slots.nil
       kQ12)))))))))))));
    let whd := step (start whc);
    let whe := step (step whd);
    let whf := step (step whe);
    let whg := step (step whf);
    let whh := step (step whg);
    let whi := step (step whh);
    let whj := plusW (step whi);
    let whk := @Asym.envelopeLeft wbK wbD wbI wec;
    let whl := @Rules.mul_rules false wbA (rab);
    let whm := @Rules.L false (((1 - 1 / 2) ^ 7)⁻¹);
    let whn := stack wbA (stack whm (stack wbE wai));
    let who := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 (Pack.up 12 1))) whn;
    let whp := Pack.zeroM who;
    let whq := step (start whn);
    let whr := @Rules.L false ((1 - 1 / 2) ^ 7);
    let whs := stack whr (stack whm (@Pack.Slots.nil 8));
    let wht := Pack.zeroP (Pack.Env.mk 8 (Pack.up 8 (Pack.up 8 1)) whs);
    let whu := step (start whs);
    let whv := @Rules.L false (1 - 1 / 2);
    let whw := @Pack.Slots.nil 32;
    let whx := stack whr (stack whv whw);
    let why := Pack.Env.mk 32 (Pack.up 32 (Pack.up 32 1)) whx;
    let whz := step (start whx);
    let whA := stack whv (stack wbx (stack wdB wai));
    let whB := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 (Pack.up 12 1))) whA;
    let whC := Pack.zeroM whB;
    let whD := step (start whA);
    let whE := start (stack (1 * 2⁻¹) (stack (1 - 1 / 2) waM));
    let whF := step (step whE);
    let whG := minusW (step whE);
    let whH := plusW (step whE);
    let whI := endLT waI waJ 1 (sumW (testLE (minusW waK) waL (endLE (plusW whF) (sM 2 whG) 0 (sumW (testLE (sM 2 (minusW whE)) (plusW whF) waR) (mulW 1 (testRev (aM (minusW whF) (nM (plusW whE))) whH waS))) rfl)) waT) rfl;
    let whJ := stack wbG (stack wdN (stack wbE whw));
    let whK := Pack.Env.mk 32 (Pack.up 32 (Pack.up 32 (Pack.up 32 1))) whJ;
    let whL := step (start whJ);
    let whM := Pack.zeroM whK;
    let whN := stack wdT (stack wbG (@Pack.Slots.nil 28));
    let whO := Pack.Env.mk 28 (Pack.up 28 (Pack.up 28 1)) whN;
    let whP := step (start whN);
    let whQ := stack wdT (stack wbx (@Pack.Slots.nil 3400));
    let whR := Pack.Env.mk 3400 (Pack.up 3400 (Pack.up 3400 1)) whQ;
    let whS := step (start whQ);
    let whT := @RealTerm.scale 32 (rac * Rules.L false (Real.exp ((rad + 1) * (rab / raa ^ 54))));
    let whU := @Rules.L false (rac * Rules.L false (Real.exp ((rad + 1) * (rab / raa ^ 54))));
    let whV := stack wbl (stack wbc (stack wfq (stack whU (stack weU (stack wbe (stack wdN (stack (@Rules.L false (rah * rag * ((rad + 1) * (rab / raa ^ 54)))) (stack wbS (stack wbR (stack wbf (stack wbt (stack wfp (stack wbK (stack (@Rules.L false ((rad + 1)
       * (rab / raa ^ 54))) (stack (@Rules.L false ((rad + 1) * (raa ^ 54)⁻¹)) (stack (@Rules.L false ((rad + 1) * (raa ^ 54)⁻¹ * (rae * raf))) (stack wbi (stack wbx (stack wbj (stack weV (stack 1 (@Pack.Slots.nil kQ13))))))))))))))))))))));
    let whW := step (start whV);
    let whX := step (step whW);
    let whY := step (step whX);
    let whZ := step (step whY);
    let wia := step (step whZ);
    let wib := step (step wia);
    let wic := step (step wib);
    let wid := step (step wic);
    let wie := step (step wid);
    let wif := plusW (step wie);
    let wig := step (step wie);
    let wih := step (step wig);
    let wii := @Monomial.Proof.single (rah * rag);
    let wij := @Rules.mul_rules false (rad + 1) ((raa ^ 54)⁻¹);
    let wik := wij.1 wgN wgy;
    let wil := @Rules.mul_rules false ((rad + 1) * (raa ^ 54)⁻¹) (rae * raf);
    let wim := @Rules.mul_rules false (rah * rag) ((rad + 1) * (rab / raa ^ 54));
    let win := @RealTerm.scale 16 (rak * Rules.L false 2);
    let wio := @Rules.L false (rak * Rules.L false 2);
    let wip := @RealTerm.scale 4 wbx;
    let wiq := stack wbl (stack wby (stack (@Rules.L false (raa ^ 4)) (stack wbe (stack (@Rules.L false (Rules.L false 2 * rai)) (stack wio (stack (@Rules.L false (Rules.L false 2 * rai * (rae * raf))) (stack wbS (stack wbR (stack wbK (stack (@Rules.L false
       (rai)) (stack wbi (stack wbx (stack wbj (stack 1 (@Pack.Slots.nil kQ14)))))))))))))));
    let wir := step (start wiq);
    let wis := step (step wir);
    let wit := step (step wis);
    let wiu := step (step wit);
    let wiv := step (step wiu);
    let wiw := step (step wiv);
    let wix := step (step wiw);
    let wiy := plusW (step wiu);
    let wiz := plusW (step wix);
    let wiA := @Rules.nat_pow z 4;
    let wiB := (@Rules.npowLit false (raa) 4 rfl).2;
    let wiC := @Monomial.Proof.single wbx;
    let wiD := @Monomial.Proof.single (rak);
    let wiE := @Monomial.Proof.single (rai);
    let wiF := @Monomial.Proof.takeR (rab) (rai * 1) 1 (rai * 1) (@Monomial.Proof.right (rai * 1));
    let wiG := @Rules.mul_rules false wbx (rai);
    let wiH := wiG.1 weo (@chainSW wad (raa ^ 4) (rai) (wiB.1 wdv) (@RealTerm.eqGe (rai) (raa ^ 4) wiA));
    let wiI := @Rules.mul_rules false (Rules.L false 2 * rai) (rae * raf);
    let wiJ := @RealTerm.scale 16 (raa * rab);
    let wiK := @Rules.L false (raa * rab);
    let wiL := stack wiK (stack wbl (stack wbe (stack wbm (stack (@Rules.L false (raa * rae)) (stack wbQ (stack (@Rules.L false (raa * rae * raj ^ m)) (stack wbS (stack wbR (stack wbi (stack wbx (stack wbj (stack wbk (stack 1 (@Pack.Slots.nil
       kQ15))))))))))))));
    let wiM := step (start wiL);
    let wiN := step (step wiM);
    let wiO := step (step wiN);
    let wiP := step (step wiO);
    let wiQ := step (step wiP);
    let wiR := step (step wiQ);
    let wiS := step (step wiR);
    let wiT := @Monomial.Proof.single (raa);
    let wiU := @Monomial.Proof.single (rae);
    let wiV := @Monomial.Proof.takeL (rae) 1 (raf * 1) (raf * 1) (@Monomial.Proof.left (raf * 1));
    let wiW := plusW (step wiP);
    let wiX := @Rules.mul_rules false (raa) (rae);
    let wiY := wiX.1 wdv wdr;
    let wiZ := @Rules.mul_rules false (raa * rae) (raj ^ m);
    And.intro (Classical.byContradiction (fun hB383 => endW (sumW (testLE (minusW (start wab)) (Pack.zeroP wac) (@RealTerm.notLt wad ((10 ^ 6 / (1 - 1 / 2) ^ 7) ^ count4 * (rac + 1) ^ count6) (@revLt wae wad ((10 ^ 6 / (1 - 1 / 2) ^ 7) ^ count4 * (rac + 1) ^
       count6 * 2 ^ count5) (@skipGuard wae (@RealTerm.lt wad (2 ^ count5)) waf wag.1 (wah.2.1 wao)) (@RealTerm.notLt wad ((10 ^ 6 / (1 - 1 / 2) ^ 7) ^ count4 * (rac + 1) ^ count6 * 2 ^ count5) (@revLt waf wad (Real.exp ((rad + 1) * (rab / raa ^ 54)) ^ count6
       * jetBound (z, m) A * ((10 ^ 6 / (1 - 1 / 2) ^ 7) ^ count4 * (rac + 1) ^ count6 * 2 ^ count5)) (wap.1 wau) (@RealTerm.notLt wad (Real.exp ((rad + 1) * (rab / raa ^ 54)) ^ count6 * jetBound (z, m) A * ((10 ^ 6 / (1 - 1 / 2) ^ 7) ^ count4 * (rac + 1) ^
       count6 * 2 ^ count5)) (@revLt (@RealTerm.lt wad (Real.exp ((rad + 1) * (rab / raa ^ 54)) ^ count6 * jetBound (z, m) A * ((10 ^ 6 / (1 - 1 / 2) ^ 7) ^ count4 * (rac + 1) ^ count6 * 2 ^ count5))) wad ((Real.exp ((rad + 1) * (rab / raa ^ 54)) ^ count6 * A
       ^ 2 ^ m) * (Real.exp ((rad + 1) * (rab / raa ^ 54)) ^ count6 * jetBound (z, m) A * ((10 ^ 6 / (1 - 1 / 2) ^ 7) ^ count4 * (rac + 1) ^ count6 * 2 ^ count5))) (wav.1 way) (@Asym.realNLt 0 ((Real.exp ((rad + 1) * (rab / raa ^ 54)) ^ count6 * A ^ 2 ^ m) *
       (Real.exp ((rad + 1) * (rab / raa ^ 54)) ^ count6 * jetBound (z, m) A * ((10 ^ 6 / (1 - 1 / 2) ^ 7) ^ count4 * (rac + 1) ^ count6 * 2 ^ count5))) hB383)))))))) (testLT (Pack.zeroM wac) (plusW (start wab)) (waz.1 (waA.1 (endLT (Pack.zeroP waC) (minusW
       (start waB)) 0 (sumW (mulW 999999 (testLT (Pack.zeroM waC) (plusW waD) (waE.2.1 (waF.1 (endLT waI waJ 1 (sumW (testLE (minusW waK) waL (endLE (plusW waO) (sM 2 (minusW waN)) 0 (sumW (testLE (sM 2 (minusW (step waN))) (plusW waO) waR) (mulW 1 (testRev
       (aM (minusW waO) (nM (plusW (step waN)))) (plusW waN) waS))) rfl)) waT) rfl))))) (testRev (sM 1000000 (minusW waD)) (plusW (start waB)) (@Rules.Scale.linear (10 ^ 6 * ((1 - 1 / 2) ^ 7)⁻¹) (((1 - 1 / 2) ^ 7)⁻¹) false 1000000 0 waU))) rfl)) (waV.2.1
       (endLT (Pack.zeroP waX) (minusW (start waW)) 0 (sumW (testLE waY (plusW waZ) wba) (sumW (testLT waY (plusW (step waZ)) wam) (testRev (aM (minusW waZ) (minusW (step waZ))) (plusW (start waW)) wbb))) rfl))))) rfl)) (Classical.byContradiction (fun hB5313
       =>
    let wja := @Asym.realNLe ((Real.exp ((rad + 1) * (rab / raa ^ 54)) ^ count6 * A ^ 2 ^ m) * (Real.exp ((rad + 1) * (rab / raa ^ 54)) ^ count6 * jetBound (z, m) A * ((10 ^ 6 / (1 - 1 / 2) ^ 7) ^ count4 * (rac + 1) ^ count6 * 2 ^ count5))) (Real.exp (raa ^ 5
       * rab)) hB5313;
    let wjb := @chainWS wad (Real.exp (raa ^ 5 * rab)) ((Real.exp ((rad + 1) * (rab / raa ^ 54)) ^ count6 * A ^ 2 ^ m) * (Real.exp ((rad + 1) * (rab / raa ^ 54)) ^ count6 * jetBound (z, m) A * ((10 ^ 6 / (1 - 1 / 2) ^ 7) ^ count4 * (rac + 1) ^ count6 * 2 ^
       count5))) (@RealTerm.weaken wad (Real.exp (raa ^ 5 * rab)) wfZ.1) wja;
    let wjc := @RealTerm.notLe (Real.exp ((rad + 1) * (rab / raa ^ 54)) ^ count6 * jetBound (z, m) A * ((10 ^ 6 / (1 - 1 / 2) ^ 7) ^ count4 * (rac + 1) ^ count6 * 2 ^ count5)) wad (@revLe (@RealTerm.le (Real.exp ((rad + 1) * (rab / raa ^ 54)) ^ count6 *
       jetBound (z, m) A * ((10 ^ 6 / (1 - 1 / 2) ^ 7) ^ count4 * (rac + 1) ^ count6 * 2 ^ count5)) wad) ((Real.exp ((rad + 1) * (rab / raa ^ 54)) ^ count6 * A ^ 2 ^ m) * (Real.exp ((rad + 1) * (rab / raa ^ 54)) ^ count6 * jetBound (z, m) A * ((10 ^ 6 / (1 - 1
       / 2) ^ 7) ^ count4 * (rac + 1) ^ count6 * 2 ^ count5))) wad (wgr.1 (@RealTerm.weaken wad (Real.exp ((rad + 1) * (rab / raa ^ 54)) ^ count6 * A ^ 2 ^ m) way)) wjb);
    let wjd := @RealTerm.notLe ((10 ^ 6 / (1 - 1 / 2) ^ 7) ^ count4 * (rac + 1) ^ count6 * 2 ^ count5) wad (@revLe wgA (Real.exp ((rad + 1) * (rab / raa ^ 54)) ^ count6 * jetBound (z, m) A * ((10 ^ 6 / (1 - 1 / 2) ^ 7) ^ count4 * (rac + 1) ^ count6 * 2 ^
       count5)) wad (wgx.1 (@RealTerm.weaken wad (Real.exp ((rad + 1) * (rab / raa ^ 54)) ^ count6 * jetBound (z, m) A) wau)) wjc);
    endW (sumW (sumW (sumW (sumW (mulW 24 (testLT (minusW wce) wcf wch)) (sumW (mulW 259911318559738581494367948997718536206703165164028843524095 (testLT (Pack.zeroM (Pack.Env.mk kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0
       (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0 (Pack.up kQ0
       (Pack.up kQ0 (Pack.up kQ0 1))))))))))))))))))))))))))) wbU)) wcl wam)) (mulW 202824096036516704239472511811583 (testLT (sM 69 wcm) (sP 100 (plusW wcj)) wcn.1)))) (sumW (mulW kQ16 (testLT (minusW (step wcb)) (plusW wca) wcq)) (sumW (mulW 26214399
       (testRev (sM 5 wcr) (plusW (step wbX)) wcs.2.1)) (mulW kQ17 (testRev (minusW (step wbZ)) (plusW (step wce)) waV.2.2.1))))) (sumW (sumW (mulW kQ18 (testRev (minusW wbW) (plusW (start wbU)) wcu)) (sumW (mulW kQ18 (testRev (sM 53 wcr) (plusW wbW) wcv.2.1))
       (mulW 26214399 (testRev (minusW wbZ) (plusW wbY) wcy)))) (sumW (sumW (mulW 26214399 (testRev (minusW (step wbY)) (plusW (step wbV)) wcA)) (mulW 26214399 (testEq (minusW wck) (plusW wbX) (@Rules.compareEq false (raf * Rules.L false A) (Rules.L false A *
       raj ^ m) (@Monomial.Proof.dist wbq (raf) (raj ^ m) (raf * Rules.L false A) (Rules.L false A * raj ^ m) (@Monomial.Proof.join (Rules.L false A * raf) (raf * Rules.L false A) (raf * (Rules.L false A * 1)) (@Monomial.Proof.merge wbq (raf) (Rules.L false A
       * 1) (raf * 1) (raf * (Rules.L false A * 1)) wcB wcC (@Monomial.Proof.takeR (raf) (Rules.L false A * 1) 1 (Rules.L false A * 1) (@Monomial.Proof.right (Rules.L false A * 1)))) (@Monomial.Proof.merge (raf) wbq (raf * 1) (Rules.L false A * 1) (raf *
       (Rules.L false A * 1)) wcC wcB (@Monomial.Proof.takeL (raf) 1 (Rules.L false A * 1) (Rules.L false A * 1) (@Monomial.Proof.left (Rules.L false A * 1))))) (@Monomial.Proof.rfl' (Rules.L false A * raj ^ m)) wcz))))) (sumW (mulW kQ17 (testRev (minusW (step
       wci)) (plusW (step wbZ)) wcH)) (mulW kQ17 (testRev (sM 8 (minusW wcd)) (plusW (step wci)) wcK)))))) (sumW (sumW (sumW (mulW 24 (testLE (sM 1048576 (minusW (step wcj))) (plusW wce) ((@Asym.costSpecs wbK 1048576 wbr (@Asym.envelopeLeft wbK wbs wbu
       wcN)).1))) (sumW (mulW kQ16 (testLE (sM 1048576 (minusW wci)) (plusW (step wcb)) wcQ)) (mulW 214993541798707706493840863762841574 (testLT (sM 65536 wcR) (aP wcf wcS) wda)))) (sumW (sumW (mulW 26214399 (testLT (sM 65536 (minusW (step wca))) (aP (plusW
       wcb) wcS) wdf)) (mulW 1717986918399 (testLT (sM 65536 (minusW wca)) (aP (plusW (step wca)) wcS) wdg))) (sumW (mulW 118059162071741130342399 (testLT (sM 65536 (minusW (step wce))) (aP (plusW wci) wcS) wdp)) (mulW 26214399 (testRev (aM (minusW wcb)
       (minusW wcc)) (plusW (step wbY)) wdt))))) (sumW (sumW (mulW 26214399 (testRev (aM (minusW (step wbX)) (minusW (step wbV))) (plusW wbZ) wdy)) (sumW (mulW 14089820811802028983114439637011842662399 (testLT (sM kQ1 wcm) (plusW (step wcc)) wef)) (mulW kQ18
       (testRev (aM (minusW (step wbW)) (minusW (start wbU))) (plusW wbV) weQ)))) (sumW (sumW (mulW 61897001964269013744956211199 (testLT (sM 65536 (minusW wbV)) (aP (plusW wcd) wcS) weR)) (mulW 26214399 (testLE (minusW wbX) (aP (plusW (step wcj)) (plusW wcc))
       ((@Rules.weak_mul_rules false wbq (raj ^ m)).1 (@RealTerm.weaken 1 (raj ^ m) (@RealTerm.notLe (raj ^ m) 1 (@revLe (@RealTerm.le (raj ^ m) 1) wbQ wdB (@Rules.compareLe false false false 0 0 (raj ^ m) 1 (wds.1 wao)) (@chainWS wdB wad wbQ wdI (@chainSW wad
       (rae * Rules.L false raj) wbQ weT (@RealTerm.eqGe wbQ (rae * Rules.L false raj) wds.2.1)))))))))) (sumW (mulW kQ18 (testLE (aM wcR (sM 5 (minusW wcj))) (plusW (step wbW)) wfn)) (mulW 26214399 (testLE (minusW wbY) (aP (plusW wck) (sP 4 (plusW wcj)))
       (@Rules.compareLe false false false 0 4 (raa ^ 5 * rab) (raf * Rules.L false A) wfo (endLE wfK (sM 16 (minusW wfE)) 1638399 (sumW (sumW (sumW (sumW (sumW (mulW 292701746936780266049989258696893234556174335 (testLT (sM 69 wfV) (sP 100 wfW) wcn.1)) (sumW
       (mulW 375086089265156022047420435628900409199508194788133554386455808792592383 (testLT wfX wfY wam)) (mulW kQ19 (testRev wfX (plusW wfU) wdH)))) (sumW (mulW 162482109398609667644247244799 (testLT (minusW (step wfO)) (plusW (step wfM)) wcq)) (sumW (mulW
       26214399 (testEq (minusW wfM) (plusW (step wfL)) ((@Rules.exp_false (raa * rab)).2))) (mulW 26214399 (testRev (minusW (step wfJ)) (plusW wfL) wfZ.2))))) (sumW (sumW (mulW 52428799 (testEq (minusW wfH) wga war.2.1)) (sumW (mulW 26214399 (testEq (minusW
       (step wfG)) (plusW wfE) wax.2.1)) (mulW kQ20 (testRev (minusW wfB) (plusW (step wfB)) was.2)))) (sumW (sumW (mulW 26214399 (testEq (minusW (step wfC)) (plusW wfy) wah.2.2.1)) (mulW kQ21 (testRev (minusW (step wfw)) (plusW wfx) wds.2.1))) (sumW (mulW
       26214399 (testEq (minusW wfz) (plusW wfw) waA.2.1)) (mulW kQ22 (testRev (minusW (step wfv)) wgb waV.2.2.1)))))) (sumW (sumW (sumW (mulW kQ23 (testRev (minusW (start wfs)) (plusW wfA) wcu)) (sumW (mulW kQ21 (testRev (nM (plusW wft)) (plusW (step wfu))
       wgc.1)) (mulW kQ23 (testRev (sM 53 (minusW (step wfQ))) (plusW (start wfs)) wcv.2.1)))) (sumW (sumW (mulW kQ21 (testEq (minusW wft) (sP 54 wgd) wge.2.1)) (mulW kQ21 (testRev (minusW (step wfH)) (plusW wfC) wcA))) (sumW (mulW kQ24 (testRev (minusW (step
       wfT)) (plusW (step wfx)) (@Monomial.Proof.dist ((raa ^ 54)⁻¹) (rab) (rae * raf) (rab * (raa ^ 54)⁻¹) ((raa ^ 54)⁻¹ * (rae * raf)) (@Monomial.Proof.join ((raa ^ 54)⁻¹ * rab) (rab * (raa ^ 54)⁻¹) (rab * ((raa ^ 54)⁻¹ * 1)) (@Monomial.Proof.merge ((raa ^
       54)⁻¹) (rab) ((raa ^ 54)⁻¹ * 1) (rab * 1) (rab * ((raa ^ 54)⁻¹ * 1)) wgf wgg (@Monomial.Proof.takeR (rab) ((raa ^ 54)⁻¹ * 1) 1 ((raa ^ 54)⁻¹ * 1) wgh)) wgj) (@Monomial.Proof.rfl' ((raa ^ 54)⁻¹ * (rae * raf))) wcw))) (mulW 26214399 (testEq (minusW wfw)
       (aP (plusW wfT) (plusW wfS)) (@Monomial.Proof.dist wbA (ral) (@RealTerm.add (ran) (rac)) (ral * Rules.L false (10 ^ 6 / (1 - 1 / 2) ^ 7)) (@RealTerm.add (Rules.L false (10 ^ 6 * ((1 - 1 / 2) ^ 7)⁻¹) * ran) (Rules.L false (10 ^ 6 * ((1 - 1 / 2) ^ 7)⁻¹) *
       rac)) (@Monomial.Proof.join (Rules.L false (10 ^ 6 * ((1 - 1 / 2) ^ 7)⁻¹) * ral) (ral * Rules.L false (10 ^ 6 / (1 - 1 / 2) ^ 7)) (ral * (Rules.L false (10 ^ 6 * ((1 - 1 / 2) ^ 7)⁻¹) * 1)) (@Monomial.Proof.merge wbA (ral) (Rules.L false (10 ^ 6 * ((1 -
       1 / 2) ^ 7)⁻¹) * 1) (ral * 1) (ral * (Rules.L false (10 ^ 6 * ((1 - 1 / 2) ^ 7)⁻¹) * 1)) wgk wgl (@Monomial.Proof.takeR (ral) (Rules.L false (10 ^ 6 * ((1 - 1 / 2) ^ 7)⁻¹) * 1) 1 (Rules.L false (10 ^ 6 * ((1 - 1 / 2) ^ 7)⁻¹) * 1) (@Monomial.Proof.right
       (Rules.L false (10 ^ 6 * ((1 - 1 / 2) ^ 7)⁻¹) * 1)))) (@Monomial.Proof.merge (ral) wbA (ral * 1) (Rules.L false (10 ^ 6 * ((1 - 1 / 2) ^ 7)⁻¹) * 1) (ral * (Rules.L false (10 ^ 6 * ((1 - 1 / 2) ^ 7)⁻¹) * 1)) wgl wgk (@Monomial.Proof.takeL (ral) 1
       (Rules.L false (10 ^ 6 * ((1 - 1 / 2) ^ 7)⁻¹) * 1) (Rules.L false (10 ^ 6 * ((1 - 1 / 2) ^ 7)⁻¹) * 1) (@Monomial.Proof.left (Rules.L false (10 ^ 6 * ((1 - 1 / 2) ^ 7)⁻¹) * 1))))) (@Monomial.Proof.add wbA (ran) (rac) (Rules.L false (10 ^ 6 * ((1 - 1 / 2)
       ^ 7)⁻¹) * ran) (Rules.L false (10 ^ 6 * ((1 - 1 / 2) ^ 7)⁻¹) * rac) wgm (@Monomial.Proof.rfl' (Rules.L false (10 ^ 6 * ((1 - 1 / 2) ^ 7)⁻¹) * rac))) (@Rules.nat_add (12 * count9) count6))))))) (sumW (sumW (mulW kQ22 (testRev (minusW (step wfR)) (plusW
       (step wfv)) wcH)) (sumW (mulW 26214399 (testEq (minusW wfT) (plusW wfR) (@Monomial.Proof.dist wbA (ran) (ram * rab) (Rules.L false (10 ^ 6 * ((1 - 1 / 2) ^ 7)⁻¹) * ran) (Rules.L false (10 ^ 6 * ((1 - 1 / 2) ^ 7)⁻¹) * (ram * rab)) wgm wgn (@Rules.nat_mul
       12 count9)))) (mulW kQ22 (testRev (sM 8 (minusW wfQ)) (plusW (step wfR)) wcK)))) (sumW (sumW (mulW 26214399 (testEq (minusW wfR) (sP 12 (plusW wfP)) (@Monomial.Proof.dist wbA (ram * rab) (@RealTerm.scale 12 (rab)) (Rules.L false (10 ^ 6 * ((1 - 1 / 2) ^
       7)⁻¹) * (ram * rab)) (@RealTerm.scale 12 (Rules.L false (10 ^ 6 * ((1 - 1 / 2) ^ 7)⁻¹) * rab)) wgn (@Monomial.Proof.scale wbA 12 (rab) (Rules.L false (10 ^ 6 * ((1 - 1 / 2) ^ 7)⁻¹) * rab) wgo) (@Rules.Scale.linear (ram * rab) (rab) false 12 0
       (@Rules.Scale.left (ram) (rab) false 12 1 (@Rules.Scale.nat 12)))))) (mulW 314572799 (testEq (minusW wfP) (plusW (step wfN)) wgp))) (sumW (mulW 162482109398609667644247244774 (testLE (sM 1048576 (minusW (step wfz))) wgq wcQ)) (mulW 24 (testLE (sM
       1048576 (minusW wfS)) wgq ((@Asym.costSpecs wbP 1048576 (Rules.L false (10 ^ 6 * ((1 - 1 / 2) ^ 7)⁻¹) * rac) (@Asym.envelopeRight wbP wbM wbN wcP)).1)))))))) (sumW (sumW (sumW (sumW (mulW 26214399 (testLE (minusW (step wfD)) (plusW wfM) (@liftLe false
       (jetBound (z, m) A) (Real.exp (raa * rab)) hjet.2 hjet.1))) (sumW (mulW 26214399 (testLT (minusW wfL) (plusW wfJ) (@liftLt false (Real.exp (raa ^ 5 * rab)) ((Real.exp ((rad + 1) * (rab / raa ^ 54)) ^ count6 * A ^ 2 ^ m) * (Real.exp ((rad + 1) * (rab /
       raa ^ 54)) ^ count6 * jetBound (z, m) A * ((10 ^ 6 / (1 - 1 / 2) ^ 7) ^ count4 * (rac + 1) ^ count6 * 2 ^ count5))) wja wfZ.1))) (mulW 26214399 (testEq (minusW wfJ) (aP (plusW (step wfI)) (plusW wfI)) (wgr.2.2.2.2.2.1 wjb))))) (sumW (sumW (mulW
       310263851752987082012988614619676168295966310399 (testLT (sM 65536 wgs) (aP wgd wgt) wda)) (mulW 37830814113516748799 (testLT (sM 65536 (minusW wfN)) (aP (plusW wfO) wgt) wdf))) (sumW (mulW 2479280233743433649356799 (testLT (sM 65536 (minusW (step
       wfM))) (aP (plusW wfN) wgt) wdg)) (mulW 26214399 (testEq (minusW (step wfF)) (aP (plusW wfH) (plusW (step wfD))) (waq.2.2.2.2.2.2.2.2.2.2.1 wau)))))) (sumW (sumW (mulW 170374840344756530859734198937190399 (testLT (sM 65536 (minusW (step wfy))) (aP
       (plusW (step wfz)) wgt) wdp)) (sumW (mulW kQ19 (testRev (aM (minusW wfO) (minusW wfv)) (plusW wfu) (wgu.2.2.2.2.2.2.1 weT))) (mulW kQ21 (testLT (sM 65536 (minusW wfu)) (aP (plusW (step wfw)) wgt) (((@Rules.log_rules false (rae * Rules.L false raj)).2).1
       (wgu.1 ((@Rules.nat_rules m).1) wep)))))) (sumW (sumW (mulW kQ21 (testRev (aM (minusW wfO) (minusW wfx)) (plusW (step wfH)) wdt)) (mulW kQ24 (testLT (sM 65536 (minusW wfG)) (aP (plusW (step wfT)) wgt) (((@Rules.log_rules false ((raa ^ 54)⁻¹ * (rae *
       raf))).2).1 (wgw.1 (wgc.2.2.2.1 ((@Rules.powEvenRules (raa) 54 (@Rules.powEven 27)).1)) (@chainWW wad (rab) (rae * raf) ((@Rules.nat_rules count9).1) (@RealTerm.eqLe (rab) (rae * raf) wcw))))))) (sumW (mulW 26214399 (testEq (minusW (step wfI)) (aP
       (plusW wfH) (plusW (step wfG))) (waw.2.2.2.2.2.2.2.2.2.2.1 way))) (mulW 26214399 (testEq (minusW wfI) (aP (plusW (step wfF)) (plusW wfF)) (wgx.2.2.2.2.2.1 wjc))))))) (sumW (sumW (sumW (mulW kQ21 (testRev (aM (minusW (step wfu)) (minusW wfC)) (plusW wfG)
       (wgw.2.2.2.2.2.2.1 (wgv.1 wgy wdw)))) (sumW (mulW 26214399 (testEq (minusW wfF) (aP (plusW wfD) (plusW (step wfC))) (wgz.2.2.2.2.1 wjd))) (mulW 26214399 (testEq (minusW wfD) (aP (plusW wfz) wgb) (waz.2.2.2.2.2.2.2.2.2.2.1 (@RealTerm.notLe ((10 ^ 6 / (1
       - 1 / 2) ^ 7) ^ count4 * (rac + 1) ^ count6) wad (@revLe wgB ((10 ^ 6 / (1 - 1 / 2) ^ 7) ^ count4 * (rac + 1) ^ count6 * 2 ^ count5) wad (@skipGuard wgB (@RealTerm.le wad (2 ^ count5)) wgA wgz.1 (wah.1 (@RealTerm.weaken wad 2 wao))) wjd))))))) (sumW
       (sumW (mulW kQ19 (testLT (minusW wfU) (aP (plusW wfv) (sP 1 wfW)) (@Rules.compareLt false false false 0 1 1 wbx wam (endLT (plusW wgD) (sM 2 (minusW (start wgC))) 99 (sumW (mulW 1 (testLT (sM 69 (minusW wgD)) (sP 100 (plusW (start wgC))) wcn.1)) (mulW
       37 (testLT (Pack.zeroM (Pack.Env.mk 1352 (Pack.up 1352 (Pack.up 1352 1)) wgC)) (plusW wgD) wam))) rfl)))) (mulW 20333457642518700142408542847500278869356513224294399 (testLT (sM kQ1 wfV) (plusW (step wfP)) wef))) (sumW (mulW kQ23 (testRev (aM (minusW
       (step wft)) (minusW wfA)) (plusW (step wfA)) weQ)) (mulW 89325484294671712051388323692381470719999 (testLT (sM 65536 (minusW (step wfA))) (aP (plusW wfQ) wgt) weR))))) (sumW (sumW (mulW kQ23 (testLE (aM wgs (sM 5 (minusW (step wfS)))) (plusW (step wft))
       wfn)) (sumW (mulW 550502399 (testLE (sM 8 (minusW (step wfB))) wga (@Project.posLe wfr (@RealTerm.scale 8 1) (rac) (@RealTerm.scale 8 wfr) (rac * Rules.L false (Real.exp ((rad + 1) * (rab / raa ^ 54)))) (@Monomial.Proof.scale wfr 8 1 wfr
       (@Monomial.Proof.join (Rules.L false (Real.exp ((rad + 1) * (rab / raa ^ 54))) * 1) wfr (Rules.L false (Real.exp ((rad + 1) * (rab / raa ^ 54))) * 1) (@Monomial.Proof.merge wfr 1 (Rules.L false (Real.exp ((rad + 1) * (rab / raa ^ 54))) * 1) 1 (Rules.L
       false (Real.exp ((rad + 1) * (rab / raa ^ 54))) * 1) wgE wgF wgG) wgE)) wgH (@chainSW wad ((rad + 1) * (rab / raa ^ 54)) wfr wgQ (@RealTerm.eqGe wfr ((rad + 1) * (rab / raa ^ 54)) was.2)) (endLE (sP 8 (plusW wgS)) (minusW (start wgR)) 24 (sumW (testLT
       (sM kQ3 (minusW wgS)) (sP 25 (plusW (start wgR))) weN) (mulW 30053267802166645590327095 (testLT (Pack.zeroM (Pack.Env.mk kQ11 (Pack.up kQ11 (Pack.up kQ11 1)) wgR)) (plusW wgS) wam))) rfl)))) (mulW kQ20 (testLE (sM 2 (minusW (step wfx))) (plusW wfB)
       (@Project.posLe (rab * (raa ^ 54)⁻¹) (@RealTerm.scale 2 1) (rad + 1) (@RealTerm.scale 2 (rab * (raa ^ 54)⁻¹)) ((rad + 1) * (rab / raa ^ 54)) (@Monomial.Proof.scale (rab * (raa ^ 54)⁻¹) 2 1 (rab * (raa ^ 54)⁻¹) (@Monomial.Proof.join (rab * (raa ^ 54)⁻¹ *
       1) (rab * (raa ^ 54)⁻¹) (rab * ((raa ^ 54)⁻¹ * 1)) (@Monomial.Proof.merge (rab * (raa ^ 54)⁻¹) 1 (rab * ((raa ^ 54)⁻¹ * 1)) 1 (rab * ((raa ^ 54)⁻¹ * 1)) wgj wgF (@Monomial.Proof.right (rab * ((raa ^ 54)⁻¹ * 1)))) wgj)) (@Monomial.Proof.join (rab * (raa
       ^ 54)⁻¹ * (rad + 1)) ((rad + 1) * (rab / raa ^ 54)) (rab * ((rad + 1) * ((raa ^ 54)⁻¹ * 1))) (@Monomial.Proof.merge (rab * (raa ^ 54)⁻¹) (rad + 1) (rab * ((raa ^ 54)⁻¹ * 1)) ((rad + 1) * 1) (rab * ((rad + 1) * ((raa ^ 54)⁻¹ * 1))) wgj wgT
       (@Monomial.Proof.takeL (rab) ((raa ^ 54)⁻¹ * 1) ((rad + 1) * 1) ((rad + 1) * ((raa ^ 54)⁻¹ * 1)) (@Monomial.Proof.takeR (rad + 1) ((raa ^ 54)⁻¹ * 1) 1 ((raa ^ 54)⁻¹ * 1) wgh))) wgV) wgP (endLE (sP 2 (plusW wgX)) (minusW wgW) 0 (sumW (testLE (minusW wgX)
       (plusW (step wgW)) (endLE (plusW (step wgZ)) (minusW (start wgY)) 0 (sumW (testLE (Pack.zeroM (Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 (Pack.up 12 1))) wgY)) (plusW wgZ) (@RealTerm.eqGe ((rc 0)) wad (@Rules.Scale.zeroLinear ((rc 0)) 1 false 1
       (@Rules.Scale.nat 0)))) (testLE (aM (minusW wgZ) (minusW (step wgZ))) (plusW (start wgY)) ((@Asym.natLt 0 dk hk).2))) rfl)) (testRev (aM (minusW (step wgW)) (minusW wgX)) (plusW wgW) wgM)) rfl)))))) (sumW (sumW (mulW 2457599 (testLT (sM 128 (minusW
       (step wfN))) wfK (@RealTerm.notLe (raa ^ 5 * rab) wha (@revLe (@RealTerm.le (raa ^ 5 * rab) wha) wbj (@RealTerm.add whb (@RealTerm.scale 7 wbx)) (@Rules.compareLe false false false 0 7 (raa ^ 5 * rab) (Rules.L false (10 ^ 6 * ((1 - 1 / 2) ^ 7)⁻¹) * (rae
       * raf)) wfo) (endLT (aP (plusW whf) (sP 7 (plusW (step whg)))) (minusW (step whh)) 26214399 (sumW (sumW (sumW (mulW 24 (testLT (minusW (step whe)) (plusW whe) wch)) (sumW (mulW 158456294805383184683919477309439 (testLT (Pack.zeroM (Pack.Env.mk kQ12
       (Pack.up kQ12 (Pack.up kQ12 (Pack.up kQ12 (Pack.up kQ12 (Pack.up kQ12 (Pack.up kQ12 (Pack.up kQ12 (Pack.up kQ12 (Pack.up kQ12 (Pack.up kQ12 (Pack.up kQ12 (Pack.up kQ12 (Pack.up kQ12 1))))))))))))) whc)) whj wam)) (mulW 1835007 (testLT (sM 100 (minusW
       (step whg))) (sP 70 whj) wcn.2)))) (sumW (mulW 26214399 (testEq (minusW whi) (plusW whd) (@Rules.compareEq false (rab) (rae * raf) wcw))) (sumW (mulW 26214399 (testRev (sM 5 (minusW whe)) (plusW whg) wcs.2.1)) (mulW 26214399 (testRev (minusW (start
       whc)) (plusW (step whh)) wcy))))) (sumW (sumW (mulW 26214399 (testRev (minusW whf) (plusW (step whf)) (@Rules.compareEq false (Rules.L false (10 ^ 6 * ((1 - 1 / 2) ^ 7)⁻¹) * rab) (Rules.L false (10 ^ 6 * ((1 - 1 / 2) ^ 7)⁻¹) * (rae * raf)) wgp))) (sumW
       (mulW 24 (testLE (sM 1048576 (minusW whh)) (plusW (step whe)) ((@Asym.costSpecs wbK 1048576 wbB (@Asym.envelopeRight wbK wbz wbC whk)).1))) (mulW 131071974 (testLT (sM 65536 (minusW (step whd))) (aP (plusW whe) (sP 1048576 whj)) wda)))) (sumW (mulW
       26214399 (testRev (aM (minusW whg) (minusW whd)) (plusW (start whc)) wdy)) (sumW (mulW 8589932953599 (testLT (sM kQ1 (minusW (step whi))) (plusW (step whd)) wef)) (mulW 26214399 (testEq (minusW (step whf)) (aP (plusW whh) (plusW whi))
       (whl.2.2.2.2.2.2.2.2.2.2.1 (whl.1 (endLT (Pack.zeroP who) (minusW (start whn)) 0 (sumW (testLT whp (plusW whq) (endLT wht (minusW whu) 0 (sumW (testLT (minusW (start whs)) wht (endLT (plusW (start whx)) (Pack.zeroM why) 0 (sumW (mulW 6 (testLT (minusW
       whz) (Pack.zeroP why) (endLT (plusW (start whA)) whC 0 (sumW (testLE (minusW (step whD)) (Pack.zeroP whB) wdI) (sumW (testLT whC (plusW whD) weo) (testLE (aM (minusW (start whA)) (sM 1 (minusW whD))) (plusW (step whD)) (@Rules.compareLe false false
       false 1 0 (1 - 1 / 2) 1 whI (endLE (sP 2 whH) (minusW whF) 0 (sumW (testLE (minusW whF) (sP 2 (plusW whE)) (@RealTerm.eqGe waP 1 waQ)) (mulW 1 (testEq whG (aP (plusW whF) (minusW whE)) waS))) rfl))))) rfl))) (testEq (minusW (start whx)) (sP 7 (plusW
       whz)) waF.2.1)) rfl)) (testRev (nM (plusW (start whs))) (plusW whu) waE.1)) rfl)) (sumW (testLE whp (plusW (step whq)) (@RealTerm.weaken wad wbE (endLT (Pack.zeroP whK) (minusW (step whL)) 0 (sumW (mulW 5 (testLT whM (plusW whL) (@chainSW wad wbx wdN
       weo (@RealTerm.eqGe wdN wbx wdS)))) (sumW (testLE whM (plusW (start whJ)) (@RealTerm.weaken wad wbG (endLT (Pack.zeroP whO) (minusW whP) 0 (sumW (mulW 5 (testLT (Pack.zeroM whO) (plusW (start whN)) (endLT (Pack.zeroP whR) (minusW (start whQ)) 255 (sumW
       (mulW 593 (testLT (Pack.zeroM whR) (plusW whS) weo)) (testLE (sM 594 (minusW whS)) (sP 256 (plusW (start whQ))) wdY)) rfl))) (testRev (sM 6 (minusW (start whN))) (plusW whP) wdZ)) rfl))) (testRev (aM (sM 6 (minusW whL)) (minusW (start whJ))) (plusW
       (step whL)) web))) rfl))) (testRev (aM (minusW whq) (minusW (step whq))) (plusW (start whn)) ((@Rules.Scale.lift false (10 ^ 6 * ((1 - 1 / 2) ^ 7)⁻¹) (((1 - 1 / 2) ^ 7)⁻¹) false 1000000 1 waU rfl).1 (waE.2.1 (waF.1 whI)))))) rfl) wgO)))))))) rfl)))))
       (mulW 18841599 (testLT (sM 32 (minusW (step wfE))) wfK (@RealTerm.notLe (raa ^ 5 * rab) whT (@revLe (@RealTerm.le (raa ^ 5 * rab) whT) wbj (@RealTerm.add whU (@RealTerm.scale 5 wbx)) (@Rules.compareLe false false false 0 5 (raa ^ 5 * rab) (rac * Rules.L
       false (Real.exp ((rad + 1) * (rab / raa ^ 54)))) wfo) (endLT (aP (plusW whX) (sP 5 wif)) (minusW wig) 26214399 (sumW (sumW (sumW (sumW (mulW 24 (testLT (minusW wic) (plusW wia) wch)) (mulW 190147559811088919693849248399359 (testLT (Pack.zeroM
       (Pack.Env.mk kQ13 (Pack.up kQ13 (Pack.up kQ13 (Pack.up kQ13 (Pack.up kQ13 (Pack.up kQ13 (Pack.up kQ13 (Pack.up kQ13 (Pack.up kQ13 (Pack.up kQ13 (Pack.up kQ13 (Pack.up kQ13 (Pack.up kQ13 (Pack.up kQ13 (Pack.up kQ13 (Pack.up kQ13 (Pack.up kQ13 (Pack.up
       kQ13 (Pack.up kQ13 (Pack.up kQ13 (Pack.up kQ13 (Pack.up kQ13 (Pack.up kQ13 1)))))))))))))))))))))) whV)) (plusW wih) wam))) (sumW (mulW 2097151 (testLT (sM 100 (minusW (step wie))) (sP 70 (plusW wih)) wcn.2)) (sumW (mulW 26214399 (testRev (sM 5 (minusW
       wia)) (plusW wie) wcs.2.1)) (mulW 26214399 (testEq (minusW whW) (plusW (step wia)) wcu))))) (sumW (sumW (mulW 26214399 (testEq (minusW (step whW)) (minusW (step wib)) wgc.1)) (mulW 26214399 (testEq (minusW (step wia)) (sP 53 (plusW wia)) wcv.2.1)))
       (sumW (mulW 26214399 (testRev (sM 54 (minusW wia)) (plusW (step wib)) wge.2.1)) (sumW (mulW 78643199 (testEq (minusW (step whY)) wif wdS)) (mulW 26214399 (testRev (minusW (start whV)) (plusW wig) wcy)))))) (sumW (sumW (sumW (mulW 26214399 (testEq
       (minusW (step wic)) (plusW (step wid)) (@Rules.compareEq false ((rad + 1) * (rab / raa ^ 54)) ((rad + 1) * (raa ^ 54)⁻¹ * (rae * raf)) (@Monomial.Proof.dist ((rad + 1) * (raa ^ 54)⁻¹) (rab) (rae * raf) ((rad + 1) * (rab / raa ^ 54)) ((rad + 1) * (raa ^
       54)⁻¹ * (rae * raf)) (@Monomial.Proof.join ((rad + 1) * (raa ^ 54)⁻¹ * rab) ((rad + 1) * (rab / raa ^ 54)) (rab * ((rad + 1) * ((raa ^ 54)⁻¹ * 1))) (@Monomial.Proof.merge ((rad + 1) * (raa ^ 54)⁻¹) (rab) ((rad + 1) * ((raa ^ 54)⁻¹ * 1)) (rab * 1) (rab *
       ((rad + 1) * ((raa ^ 54)⁻¹ * 1))) (@Monomial.Proof.merge (rad + 1) ((raa ^ 54)⁻¹) ((rad + 1) * 1) ((raa ^ 54)⁻¹ * 1) ((rad + 1) * ((raa ^ 54)⁻¹ * 1)) wgT wgf wgU) wgg (@Monomial.Proof.takeR (rab) ((rad + 1) * ((raa ^ 54)⁻¹ * 1)) 1 ((rad + 1) * ((raa ^
       54)⁻¹ * 1)) (@Monomial.Proof.right ((rad + 1) * ((raa ^ 54)⁻¹ * 1))))) wgV) (@Monomial.Proof.rfl' ((rad + 1) * (raa ^ 54)⁻¹ * (rae * raf))) wcw)))) (mulW 26214399 (testEq (minusW whX) (plusW whZ) (@Rules.compareEq false (rac * Rules.L false (Real.exp
       ((rad + 1) * (rab / raa ^ 54)))) (rah * rag * ((rad + 1) * (rab / raa ^ 54))) (@eqComp (rac * Rules.L false (Real.exp ((rad + 1) * (rab / raa ^ 54)))) (Rules.L false (Real.exp ((rad + 1) * (rab / raa ^ 54))) * (rah * rag)) (rah * rag * ((rad + 1) * (rab
       / raa ^ 54))) (@eqFlip (Rules.L false (Real.exp ((rad + 1) * (rab / raa ^ 54))) * (rah * rag)) (rac * Rules.L false (Real.exp ((rad + 1) * (rab / raa ^ 54)))) (@eqFlip (rac * Rules.L false (Real.exp ((rad + 1) * (rab / raa ^ 54)))) (Rules.L false
       (Real.exp ((rad + 1) * (rab / raa ^ 54))) * (rah * rag)) (@Monomial.Proof.dist wfr (rac) (rah * rag) (rac * Rules.L false (Real.exp ((rad + 1) * (rab / raa ^ 54)))) (Rules.L false (Real.exp ((rad + 1) * (rab / raa ^ 54))) * (rah * rag)) wgH
       (@Monomial.Proof.rfl' (Rules.L false (Real.exp ((rad + 1) * (rab / raa ^ 54))) * (rah * rag))) wcG))) (@Monomial.Proof.dist (rah * rag) wfr ((rad + 1) * (rab / raa ^ 54)) (Rules.L false (Real.exp ((rad + 1) * (rab / raa ^ 54))) * (rah * rag)) (rah * rag
       * ((rad + 1) * (rab / raa ^ 54))) (@Monomial.Proof.join (rah * rag * Rules.L false (Real.exp ((rad + 1) * (rab / raa ^ 54)))) (Rules.L false (Real.exp ((rad + 1) * (rab / raa ^ 54))) * (rah * rag)) (Rules.L false (Real.exp ((rad + 1) * (rab / raa ^
       54))) * (rah * rag * 1)) (@Monomial.Proof.merge (rah * rag) wfr (rah * rag * 1) (Rules.L false (Real.exp ((rad + 1) * (rab / raa ^ 54))) * 1) (Rules.L false (Real.exp ((rad + 1) * (rab / raa ^ 54))) * (rah * rag * 1)) wii wgE (@Monomial.Proof.takeR wfr
       (rah * rag * 1) 1 (rah * rag * 1) (@Monomial.Proof.right (rah * rag * 1)))) (@Monomial.Proof.merge wfr (rah * rag) (Rules.L false (Real.exp ((rad + 1) * (rab / raa ^ 54))) * 1) (rah * rag * 1) (Rules.L false (Real.exp ((rad + 1) * (rab / raa ^ 54))) *
       (rah * rag * 1)) wgE wii (@Monomial.Proof.takeL wfr 1 (rah * rag * 1) (rah * rag * 1) (@Monomial.Proof.left (rah * rag * 1))))) (@Monomial.Proof.rfl' (rah * rag * ((rad + 1) * (rab / raa ^ 54)))) was.2)))))) (sumW (mulW 26214399 (testEq (minusW (step
       whX)) (sP 3 (plusW (step whY))) wff)) (sumW (mulW 24 (testLE (sM 1048576 (minusW wib)) (plusW wic) ((@Asym.costSpecs wbK 1048576 wbt (@Asym.envelopeRight wbK wbs wbu wcN)).1))) (mulW 157286374 (testLT (sM 65536 (minusW (step whZ))) (aP (plusW wia) (sP
       1048576 (plusW wih))) wda))))) (sumW (sumW (mulW 26214399 (testRev (aM (minusW wie) (minusW whY)) (plusW (start whV)) wdy)) (sumW (mulW 26214399 (testEq (minusW (step wig)) (aP (plusW whW) (plusW (step whX))) wfg)) (mulW 26214399 (testEq (minusW wid)
       (aP (plusW wib) (plusW (step whW))) (wij.2.2.2.2.2.2.2.2.2.2.1 wik))))) (sumW (mulW 26214399 (testEq (minusW (step wid)) (aP (plusW wid) (plusW whY)) (wil.2.2.2.2.2.2.2.2.2.2.1 (wil.1 wik wdw)))) (sumW (mulW 26214399 (testEq (minusW whZ) (aP (plusW
       (step wig)) (plusW (step wic))) (wim.2.2.2.2.2.2.2.2.2.2.1 (wim.1 wfk wgQ)))) (mulW 10307919871999 (testLT (sM kQ1 (minusW wih)) (plusW (step whZ)) wef))))))) rfl)))))) (sumW (mulW 1638399 (testLT (sM 16 (minusW wfy)) wfK (@RealTerm.notLe (raa ^ 5 *
       rab) win (@revLe (@RealTerm.le (raa ^ 5 * rab) win) wbj (@RealTerm.add wio wip) (@Rules.compareLe false false false 0 4 (raa ^ 5 * rab) (rak * Rules.L false 2) wfo) (endLT (aP (plusW wit) (sP 4 (plusW (step wiw)))) (minusW wix) 26214399 (sumW (sumW
       (sumW (mulW 24 (testLT (minusW wiv) wiy wch)) (sumW (mulW 31691234782560244644200374599679 (testLT (Pack.zeroM (Pack.Env.mk kQ14 (Pack.up kQ14 (Pack.up kQ14 (Pack.up kQ14 (Pack.up kQ14 (Pack.up kQ14 (Pack.up kQ14 (Pack.up kQ14 (Pack.up kQ14 (Pack.up
       kQ14 (Pack.up kQ14 (Pack.up kQ14 (Pack.up kQ14 (Pack.up kQ14 (Pack.up kQ14 (Pack.up kQ14 1))))))))))))))) wiq)) wiz wam)) (mulW 1048575 (testLT (sM 100 (minusW (step wiw))) (sP 70 wiz) wcn.2)))) (sumW (sumW (mulW 26214399 (testRev (sM 5 (minusW (step
       wiu))) (plusW wiw) wcs.2.1)) (mulW 26214399 (testEq (minusW (step wiv)) (plusW (step wir)) (@Rules.compareEq false (rai) (raa ^ 4) wiA)))) (sumW (mulW 26214399 (testEq (minusW (step wir)) (sP 4 wiy) wiB.2.1)) (mulW 26214399 (testRev (minusW (start wiq))
       (plusW wix) wcy))))) (sumW (sumW (mulW 26214399 (testEq (minusW wit) (plusW (step wit)) (@Rules.compareEq false (rak * Rules.L false 2) (Rules.L false 2 * rai * (rae * raf)) (@eqComp (rak * Rules.L false 2) (Rules.L false 2 * (rai * rab)) (Rules.L false
       2 * rai * (rae * raf)) (@eqFlip (Rules.L false 2 * (rai * rab)) (rak * Rules.L false 2) (@eqFlip (rak * Rules.L false 2) (Rules.L false 2 * (rai * rab)) (@Monomial.Proof.dist wbx (rak) (rai * rab) (rak * Rules.L false 2) (Rules.L false 2 * (rai * rab))
       (@Monomial.Proof.join (Rules.L false 2 * rak) (rak * Rules.L false 2) (Rules.L false 2 * (rak * 1)) (@Monomial.Proof.merge wbx (rak) (Rules.L false 2 * 1) (rak * 1) (Rules.L false 2 * (rak * 1)) wiC wiD (@Monomial.Proof.takeL wbx 1 (rak * 1) (rak * 1)
       (@Monomial.Proof.left (rak * 1)))) (@Monomial.Proof.merge (rak) wbx (rak * 1) (Rules.L false 2 * 1) (Rules.L false 2 * (rak * 1)) wiD wiC (@Monomial.Proof.takeR wbx (rak * 1) 1 (rak * 1) (@Monomial.Proof.right (rak * 1))))) (@Monomial.Proof.rfl'
       (Rules.L false 2 * (rai * rab))) (@Rules.nat_mul (z ^ 4) count9)))) (@Monomial.Proof.dist (Rules.L false 2 * rai) (rab) (rae * raf) (Rules.L false 2 * (rai * rab)) (Rules.L false 2 * rai * (rae * raf)) (@Monomial.Proof.join (Rules.L false 2 * rai * rab)
       (Rules.L false 2 * (rai * rab)) (Rules.L false 2 * (rab * (rai * 1))) (@Monomial.Proof.merge (Rules.L false 2 * rai) (rab) (Rules.L false 2 * (rai * 1)) (rab * 1) (Rules.L false 2 * (rab * (rai * 1))) (@Monomial.Proof.merge wbx (rai) (Rules.L false 2 *
       1) (rai * 1) (Rules.L false 2 * (rai * 1)) wiC wiE (@Monomial.Proof.takeL wbx 1 (rai * 1) (rai * 1) (@Monomial.Proof.left (rai * 1)))) wgg (@Monomial.Proof.takeL wbx (rai * 1) (rab * 1) (rab * (rai * 1)) wiF)) (@Monomial.Proof.merge wbx (rai * rab)
       (Rules.L false 2 * 1) (rab * (rai * 1)) (Rules.L false 2 * (rab * (rai * 1))) wiC (@Monomial.Proof.merge (rai) (rab) (rai * 1) (rab * 1) (rab * (rai * 1)) wiE wgg wiF) (@Monomial.Proof.takeL wbx 1 (rab * (rai * 1)) (rab * (rai * 1))
       (@Monomial.Proof.left (rab * (rai * 1)))))) (@Monomial.Proof.rfl' (Rules.L false 2 * rai * (rae * raf))) wcw))))) (sumW (mulW 24 (testLE (sM 1048576 (minusW wir)) (plusW wiv) ((@Asym.costSpecs wbK 1048576 wby (@Asym.envelopeLeft wbK wbz wbC whk)).1)))
       (mulW 26214374 (testLT (sM 65536 (minusW wiu)) (aP wiy (sP 1048576 wiz)) wda)))) (sumW (sumW (mulW 26214399 (testRev (aM (minusW wiw) (minusW wis)) (plusW (start wiq)) wdy)) (mulW 26214399 (testEq (minusW (step wis)) (aP (plusW wir) (plusW (step wiv)))
       (wiG.2.2.2.2.2.2.2.2.2.2.1 wiH)))) (sumW (mulW 26214399 (testEq (minusW (step wit)) (aP (plusW (step wis)) (plusW wis)) (wiI.2.2.2.2.2.2.2.2.2.2.1 (wiI.1 wiH wdw)))) (mulW 1717985279999 (testLT (sM kQ1 (minusW (step wix))) (plusW wiu) wef)))))) rfl)))))
       (mulW 1638399 (testLT (sM 16 (minusW (step wfL))) wfK (@RealTerm.notLe (raa ^ 5 * rab) wiJ (@revLe (@RealTerm.le (raa ^ 5 * rab) wiJ) wbj (@RealTerm.add wiK wip) (@Rules.compareLe false false false 0 4 (raa ^ 5 * rab) (raa * rab) wfo) (endLT (aP (plusW
       (start wiL)) (sP 4 (plusW (step wiQ)))) (minusW wiR) 24 (sumW (sumW (sumW (testLT (sM 100 (minusW (step wiQ))) (sP 70 (plusW wiS)) wcn.2) (sumW (mulW 120892581961462917365759929 (testLT (Pack.zeroM (Pack.Env.mk kQ15 (Pack.up kQ15 (Pack.up kQ15 (Pack.up
       kQ15 (Pack.up kQ15 (Pack.up kQ15 (Pack.up kQ15 (Pack.up kQ15 (Pack.up kQ15 (Pack.up kQ15 (Pack.up kQ15 (Pack.up kQ15 (Pack.up kQ15 (Pack.up kQ15 (Pack.up kQ15 1)))))))))))))) wiL)) (plusW wiS) wam)) (mulW 24 (testRev (sM 5 (minusW (step wiP))) (plusW
       wiQ) wcs.2.1)))) (sumW (mulW 24 (testRev (minusW wiM) (plusW wiR) wcy)) (sumW (mulW 24 (testRev (minusW (step wiR)) (plusW (step wiM)) wcA)) (mulW 24 (testEq (minusW (start wiL)) (plusW (step wiO)) (@Rules.compareEq false (raa * rab) (raa * rae * raj ^
       m) (@eqComp (raa * rab) (raa * (rae * raf)) (raa * rae * raj ^ m) (@eqFlip (raa * (rae * raf)) (raa * rab) (@eqFlip (raa * rab) (raa * (rae * raf)) (@Monomial.Proof.dist (raa) (rab) (rae * raf) (raa * rab) (raa * (rae * raf)) (@Monomial.Proof.rfl' (raa
       * rab)) (@Monomial.Proof.rfl' (raa * (rae * raf))) wcw))) (@Monomial.Proof.dist (raa * rae) (raf) (raj ^ m) (raa * (rae * raf)) (raa * rae * raj ^ m) (@Monomial.Proof.join (raa * rae * raf) (raa * (rae * raf)) (raa * (rae * (raf * 1)))
       (@Monomial.Proof.merge (raa * rae) (raf) (raa * (rae * 1)) (raf * 1) (raa * (rae * (raf * 1))) (@Monomial.Proof.merge (raa) (rae) (raa * 1) (rae * 1) (raa * (rae * 1)) wiT wiU (@Monomial.Proof.takeL (raa) 1 (rae * 1) (rae * 1) (@Monomial.Proof.left (rae
       * 1)))) wcC (@Monomial.Proof.takeL (raa) (rae * 1) (raf * 1) (rae * (raf * 1)) wiV)) (@Monomial.Proof.merge (raa) (rae * raf) (raa * 1) (rae * (raf * 1)) (raa * (rae * (raf * 1))) wiT (@Monomial.Proof.merge (rae) (raf) (rae * 1) (raf * 1) (rae * (raf *
       1)) wiU wcC wiV) (@Monomial.Proof.takeL (raa) 1 (rae * (raf * 1)) (rae * (raf * 1)) (@Monomial.Proof.left (rae * (raf * 1)))))) (@Monomial.Proof.rfl' (raa * rae * raj ^ m)) wcz)))))))) (sumW (sumW (mulW 99 (testLT (sM 65536 (minusW wiP)) (aP wiW (sP
       1048576 (plusW wiS))) wda)) (sumW (mulW 24 (testRev (aM (minusW wiN) (minusW wiO)) (plusW (step wiR)) wdt)) (mulW 24 (testEq (minusW (step wiN)) (aP wiW (plusW wiN)) (wiX.2.2.2.2.2.2.2.2.2.2.1 wiY))))) (sumW (mulW 24 (testRev (aM (minusW wiQ) (minusW
       (step wiM))) (plusW wiM) wdy)) (sumW (mulW 24 (testEq (minusW (step wiO)) (aP (plusW (step wiN)) (plusW wiO)) (wiZ.2.2.2.2.2.2.2.2.2.2.1 (wiZ.1 wiY (wds.1 wao))))) (mulW 6553599 (testLT (sM kQ1 (minusW wiS)) (plusW wiP) wef)))))) rfl)))))))))))
       rfl))))))))) rfl)))

end
end OAI.NumberTheory.Transcendence.Exponential.ME
