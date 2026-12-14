import Conjectures.Goldbach.OaiDec12B12AlgebraicindependentLogarithms.Part116CloseA

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Exponential.Lift.Close
section

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith.LiftBounds OAI.NumberTheory.Transcendence.Arith.LiftBounds.Pack

noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Lift
namespace Config
open Probe Drive PolyAction MatrixApprox Layout Instructions
open Matrix Filter Fintype Real
open scoped Kronecker

variable (P : Config)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 16000 in
set_option synthInstance.maxSize 1024 in
lemma xy_log : logCard P.L.XY ≤ (P.B.b : ℝ) ^ 10120 := by
  rw [logCard_eq_log_fintype_card, card_XY, Nat.cast_pow, log_pow]
  change ((card P.L.Lens * card P.V + card P.V * card P.B.Col : ℕ) : ℝ) * log P.B.n ≤ _
  exact (Classical.byContradiction (fun hyp0 => @strongsplitGuard ((Nat.cast P.B.b : ℝ) ^ 10120)
          (@RealTerm.scale 2 (Rules.L false (Nat.cast P.B.n : ℝ) * ((Nat.cast (card P.L.Lens) : ℝ) * (Nat.cast
          (card P.V) : ℝ)))) (fun hyp1 =>
      let w72 := @Rules.L false ((Nat.cast P.B.n : ℝ));
      let w99 := @Rules.L false ((Nat.cast P.B.b : ℝ) ^ 10010);
      let w114 := @Rules.L false (rexp 1000);
      let w115 := @Rules.L false ((Nat.cast P.B.b : ℝ));
      let w127 := @Rules.L false ((Nat.cast (P.B.b ^ 10010) : ℝ));
      let w159 := stack w99 (stack (@Rules.L false w72) (stack (@Rules.L false ((Nat.cast P.B.b : ℝ) ^ 10120))
          (stack 1000 (stack w114 (stack w115 (stack (@Rules.L false ((Nat.cast P.B.b : ℝ) ^ 101)) (stack w127
          (stack (@Rules.L false (Rules.L false (Nat.cast P.B.n : ℝ) * ((Nat.cast (card P.L.Lens) : ℝ) *
          (Nat.cast (card P.V) : ℝ)))) (stack (@Rules.L false ((Nat.cast (card P.V) : ℝ))) (stack (@Rules.L
          false 2) (stack (@Rules.L false ((Nat.cast (card P.L.Lens) : ℝ))) (stack (@Rules.L false ((Nat.cast
          (card P.L.Lens) : ℝ) * (Nat.cast (card P.V) : ℝ))) (stack 1 (@Pack.Slots.nil 7258400))))))))))))));
      let w252 := step (start w159);
      let w254 := step (step w252);
      let w257 := step (step w254);
      let w260 := @strongRulesexp_false 1000;
      let w262 := @strongliftLe false (rexp 1000) ((Nat.cast P.B.b : ℝ)) P.large w260.1;
      let w268 := step (step w257);
      let w270 := step (step w268);
      let w272 := step (step w270);
      let w274 := step (step w272);
      let w276 := @strongRulesone_rule;
      let w292 := @Rules.compareEq false ((Nat.cast (P.B.b ^ 10010) : ℝ)) ((Nat.cast P.B.b : ℝ) ^ 10010)
          (@Rules.nat_pow P.B.b 10010);
      let w317 := (@strongRulesnpowLit false ((Nat.cast P.B.b : ℝ)) 10120 rfl).2;
      let w331 := (((@strongRulesnpowLit false ((Nat.cast P.B.b : ℝ)) 10010 rfl).2).2).1;
      let w339 := @Rules.Scale.linear 1000 1 false 1000 0 (@Rules.Scale.nat 1000);
      let w365 := @strongRealTermnotLe w72 @RealTerm.zero (@strongrevLe (@RealTerm.le w72 @RealTerm.zero)
          ((Nat.cast (card P.L.Lens * card P.V + card P.V * card P.B.Col) : ℝ) * log (Nat.cast P.B.n : ℝ))
          @RealTerm.zero (((((((@strongRulesmul_rules false ((Nat.cast (card P.L.Lens * card P.V + card P.V *
          card P.B.Col) : ℝ)) (log (Nat.cast P.B.n : ℝ))).2).2).2).2).2).1 ((@strongRulesnat_rules (card
          P.L.Lens * card P.V + card P.V * card P.B.Col)).1)) (@strongchainWS @RealTerm.zero ((Nat.cast P.B.b :
          ℝ) ^ 10120) ((Nat.cast (card P.L.Lens * card P.V + card P.V * card P.B.Col) : ℝ) * log (Nat.cast P.B.n
          : ℝ)) ((@strongRulespowEvenRules ((Nat.cast P.B.b : ℝ)) 10120 (@Rules.powEven 5060)).1)
          (@strongAsymrealNLe ((Nat.cast (card P.L.Lens * card P.V + card P.V * card P.B.Col) : ℝ) * log
          (Nat.cast P.B.n : ℝ)) ((Nat.cast P.B.b : ℝ) ^ 10120) hyp0)));
      let w379 := stack 1000 (stack 1 (@Pack.Slots.nil 4004));
      let w390 := Pack.Env.mk 4004 (Pack.up 4004 (Pack.up 4004 1)) w379;
      let w395 := step (start w379);
      let w407 := @strongchainSW @RealTerm.zero w114 w115 (@strongchainSW @RealTerm.zero 1000 w114 (strongEndLT
          (Pack.zeroP w390) (minusW (start w379)) 0 (sumW (mulW 999 (strongTest (Pack.zeroM w390) (plusW w395)
          w276)) (testRev (sM 1000 (minusW w395)) (plusW (start w379)) w339)) rfl) (@RealTerm.eqGe w114 1000
          w260.2)) w262;
      let w425 := stack w99 (stack w115 (@Pack.Slots.nil 40044));
      let w437 := Pack.Env.mk 40044 (Pack.up 40044 (Pack.up 40044 1)) w425;
      let w442 := step (start w425);
      let w468 := (((((@strongRulesmul_rules false w72 ((Nat.cast (card P.L.Lens) : ℝ) * (Nat.cast (card P.V) :
          ℝ))).2).2).2).2).2;
      let w479 := stack ((Nat.cast P.B.b : ℝ) ^ 10120) (stack (Rules.L false (Nat.cast P.B.n : ℝ) * ((Nat.cast
          (card P.L.Lens) : ℝ) * (Nat.cast (card P.V) : ℝ))) (@Pack.Slots.nil 12));
      let w488 := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 1)) w479;
      let w491 := step (start w479);
      let w496 := w317.1 (@strongchainSW @RealTerm.zero (rexp 1000) ((Nat.cast P.B.b : ℝ)) w260.1 P.large);
      let w503 := strongEndLT (Pack.zeroP w488) (minusW w491) 1 (sumW (strongTest (Pack.zeroM w488) (plusW
          (start w479)) w496) (testLE (minusW (start w479)) (sP 2 (plusW w491)) hyp1)) rfl;
      endW (sumW (sumW (sumW (mulW 799 (testLE (minusW (step w254)) (plusW w257) w262)) (sumW (mulW 799929
          (strongTest (Pack.zeroM (Pack.Env.mk 7258400 (Pack.up 7258400 (Pack.up 7258400 (Pack.up 7258400
          (Pack.up 7258400 (Pack.up 7258400 (Pack.up 7258400 (Pack.up 7258400 (Pack.up 7258400 (Pack.up 7258400
          (Pack.up 7258400 (Pack.up 7258400 (Pack.up 7258400 (Pack.up 7258400 (Pack.up 7258400 1))))))))))))))
          w159)) (plusW w274) w276)) (strongTest (sM 100 (minusW (step w270))) (sP 70 (plusW w274))
          @strongRuleslog_two_false.2))) (sumW (sumW (mulW 99 (testEq (minusW w268) (plusW (start w159)) w292))
          (mulW 99 (testEq (minusW (step w257)) (sP 101 (plusW w257)) ((((@strongRulesnpowLit false ((Nat.cast
          P.B.b : ℝ)) 101 rfl).2).2).1)))) (sumW (mulW 799 (testRev (minusW w254) (plusW (step w254)) w260.2))
          (mulW 99 (testRev (sM 10120 (minusW w257)) (plusW (step w252)) w317.2.1))))) (sumW (sumW (sumW (mulW
          99 (testEq (minusW (start w159)) (sP 10010 (plusW w257)) w331)) (mulW 799 (testRev (sM 1000 (minusW
          w274)) (plusW w254) w339))) (sumW (mulW 99 (testLE (minusW w252) (plusW (step w257)) (@strongliftLe
          false w72 ((Nat.cast P.B.b : ℝ) ^ 101) P.valid.n_high w365))) (mulW 99 (testLE (minusW w270) (plusW
          w257) (@Rules.weak_le false ((Nat.cast (card P.V) : ℝ)) ((Nat.cast P.B.b : ℝ)) (@Asym.natLe (card P.V)
          P.B.b (cardV P)) ((@strongRulesnat_rules (card P.V)).1) (@strongRealTermweaken @RealTerm.zero w115
          w407)))))) (sumW (sumW (mulW 99 (testLE (minusW w272) (plusW w268) (@Rules.weak_le false ((Nat.cast
          (card P.L.Lens) : ℝ)) ((Nat.cast (P.B.b ^ 10010) : ℝ)) (@Asym.natLe (card P.L.Lens) (P.B.b ^ 10010)
          (cardLens P)) ((@strongRulesnat_rules (card P.L.Lens)).1) (@strongRealTermweaken @RealTerm.zero w127
          (@strongchainSW @RealTerm.zero w99 w127 (strongEndLT (Pack.zeroP w437) (minusW (start w425)) 0 (sumW
          (mulW 10009 (strongTest (Pack.zeroM w437) (plusW w442) w407)) (testRev (sM 10010 (minusW w442)) (plusW
          (start w425)) w331)) rfl) (@RealTerm.eqGe w127 w99 w292)))))) (mulW 99 (testEq (minusW (step w268))
          (aP (plusW w252) (plusW (step w272))) (w468.2.2.2.2.2.1 w503)))) (sumW (mulW 99 (testLE (minusW (step
          w252)) (aP (plusW (step w268)) (sP 1 (plusW (step w270)))) (@strongRulescompareLe false false false 0
          1 ((Nat.cast P.B.b : ℝ) ^ 10120) (Rules.L false (Nat.cast P.B.n : ℝ) * ((Nat.cast (card P.L.Lens) : ℝ)
          * (Nat.cast (card P.V) : ℝ))) w496 hyp1))) (mulW 99 (testEq (minusW (step w272)) (aP (plusW w272)
          (plusW w270)) ((((((((((((@strongRulesmul_rules false ((Nat.cast (card P.L.Lens) : ℝ)) ((Nat.cast
          (card P.V) : ℝ))).2).2).2).2).2).2).2).2).2).2).1 (@strongRealTermnotLe ((Nat.cast (card P.L.Lens) :
          ℝ) * (Nat.cast (card P.V) : ℝ)) @RealTerm.zero (@strongrevLe (@RealTerm.le ((Nat.cast (card P.L.Lens)
          : ℝ) * (Nat.cast (card P.V) : ℝ)) @RealTerm.zero) (Rules.L false (Nat.cast P.B.n : ℝ) * ((Nat.cast
          (card P.L.Lens) : ℝ) * (Nat.cast (card P.V) : ℝ))) @RealTerm.zero (w468.1 (@strongRealTermweaken
          @RealTerm.zero w72 w365)) w503))))))))) rfl) (fun hyp1 =>
      let w72 := @Rules.L false ((Nat.cast P.B.n : ℝ));
      let w114 := @Rules.L false (rexp 1000);
      let w115 := @Rules.L false ((Nat.cast P.B.b : ℝ));
      let w260 := @strongRulesexp_false 1000;
      let w262 := @strongliftLe false (rexp 1000) ((Nat.cast P.B.b : ℝ)) P.large w260.1;
      let w276 := @strongRulesone_rule;
      let w317 := (@strongRulesnpowLit false ((Nat.cast P.B.b : ℝ)) 10120 rfl).2;
      let w339 := @Rules.Scale.linear 1000 1 false 1000 0 (@Rules.Scale.nat 1000);
      let w360 := (@strongRulespowEvenRules ((Nat.cast P.B.b : ℝ)) 10120 (@Rules.powEven 5060)).1;
      let w362 := @strongAsymrealNLe ((Nat.cast (card P.L.Lens * card P.V + card P.V * card P.B.Col) : ℝ) * log
          (Nat.cast P.B.n : ℝ)) ((Nat.cast P.B.b : ℝ) ^ 10120) hyp0;
      let w363 := @strongchainWS @RealTerm.zero ((Nat.cast P.B.b : ℝ) ^ 10120) ((Nat.cast (card P.L.Lens * card
          P.V + card P.V * card P.B.Col) : ℝ) * log (Nat.cast P.B.n : ℝ)) w360 w362;
      let w379 := stack 1000 (stack 1 (@Pack.Slots.nil 4004));
      let w390 := Pack.Env.mk 4004 (Pack.up 4004 (Pack.up 4004 1)) w379;
      let w395 := step (start w379);
      let w495 := @strongchainSW @RealTerm.zero (rexp 1000) ((Nat.cast P.B.b : ℝ)) w260.1 P.large;
      let w603 := stack (@Rules.L false ((Nat.cast P.B.b : ℝ) ^ 500)) (stack (@Rules.L false w72) (stack
          (@Rules.L false ((Nat.cast (card P.L.Lens * card P.V + card P.V * card P.B.Col) : ℝ) * log (Nat.cast
          P.B.n : ℝ))) (stack (@Rules.L false ((Nat.cast P.B.b : ℝ) ^ 10120)) (stack 1000 (stack w114 (stack
          w115 (stack (@Rules.L false ((Nat.cast P.B.b : ℝ) ^ 101)) (stack (@Rules.L false ((Nat.cast (P.B.b ^
          500) : ℝ))) (stack (@Rules.L false (Rules.L false (Nat.cast P.B.n : ℝ) * ((Nat.cast (card P.V) : ℝ) *
          (Nat.cast (card P.B.Col) : ℝ)))) (stack (@Rules.L false ((Nat.cast (card P.V * card P.B.Col) : ℝ)))
          (stack (@Rules.L false (Rules.L false (Nat.cast P.B.n : ℝ) * (Nat.cast (card P.V * card P.B.Col) :
          ℝ))) (stack (@Rules.L false ((Nat.cast (card P.B.Col) : ℝ))) (stack (@Rules.L false ((Nat.cast (card
          P.V) : ℝ) * (Nat.cast (card P.B.Col) : ℝ))) (stack (@Rules.L false 2) (stack (@Rules.L false
          ((Nat.cast (card P.V) : ℝ))) (stack 1 (@Pack.Slots.nil 3818867600)))))))))))))))));
      let w706 := step (start w603);
      let w709 := step (step w706);
      let w711 := step (step w709);
      let w713 := step (step w711);
      let w719 := step (step w713);
      let w721 := step (step w719);
      let w723 := step (step w721);
      let w725 := step (step w723);
      let w727 := plusW (step w725);
      let w738 := @Asym.natEq (card P.B.Col) (P.B.b ^ 500) (cardCol P);
      let w746 := @Rules.nat_pow P.B.b 500;
      let w751 := plusW (step w711);
      let w769 := (@strongRulesnpowLit false ((Nat.cast P.B.b : ℝ)) 500 rfl).2;
      let w785 := @Rules.nat_mul (card P.V) (card P.B.Col);
      let w792 := @Monomial.Proof.rfl' (Rules.L false (Nat.cast P.B.n : ℝ) * (Nat.cast (card P.V * card P.B.Col)
          : ℝ));
      let w794 := @Monomial.Proof.dist w72 ((Nat.cast (card P.V * card P.B.Col) : ℝ)) ((Nat.cast (card P.V) : ℝ)
          * (Nat.cast (card P.B.Col) : ℝ)) (Rules.L false (Nat.cast P.B.n : ℝ) * (Nat.cast (card P.V * card
          P.B.Col) : ℝ)) (Rules.L false (Nat.cast P.B.n : ℝ) * ((Nat.cast (card P.V) : ℝ) * (Nat.cast (card
          P.B.Col) : ℝ))) w792 (@Monomial.Proof.rfl' (Rules.L false (Nat.cast P.B.n : ℝ) * ((Nat.cast (card P.V)
          : ℝ) * (Nat.cast (card P.B.Col) : ℝ)))) w785;
      let w879 := start (stack ((Nat.cast (card P.L.Lens * card P.V + card P.V * card P.B.Col) : ℝ) * log
          (Nat.cast P.B.n : ℝ)) (stack ((Nat.cast P.B.b : ℝ) ^ 10120) (stack (Rules.L false (Nat.cast P.B.n : ℝ)
          * ((Nat.cast (card P.V) : ℝ) * (Nat.cast (card P.B.Col) : ℝ))) (stack (Rules.L false (Nat.cast P.B.n :
          ℝ) * ((Nat.cast (card P.L.Lens) : ℝ) * (Nat.cast (card P.V) : ℝ))) (stack (Rules.L false (Nat.cast
          P.B.n : ℝ) * (Nat.cast (card P.V * card P.B.Col) : ℝ)) (stack (Rules.L false (Nat.cast P.B.n : ℝ) *
          (Nat.cast (card P.L.Lens * card P.V) : ℝ)) (@Pack.Slots.nil 44)))))));
      let w883 := step (step w879);
      let w891 := step (step w883);
      let w901 := @Monomial.Proof.single w72;
      let w902 := @Monomial.Proof.single ((Nat.cast (card P.L.Lens * card P.V + card P.V * card P.B.Col) : ℝ));
      let w910 := @Monomial.Proof.rfl' (Rules.L false (Nat.cast P.B.n : ℝ) * (Nat.cast (card P.L.Lens * card
          P.V) : ℝ));
      let w913 := @Monomial.Proof.dist w72 ((Nat.cast (card P.L.Lens * card P.V + card P.V * card P.B.Col) : ℝ))
          (@RealTerm.add ((Nat.cast (card P.L.Lens * card P.V) : ℝ)) ((Nat.cast (card P.V * card P.B.Col) : ℝ)))
          ((Nat.cast (card P.L.Lens * card P.V + card P.V * card P.B.Col) : ℝ) * log (Nat.cast P.B.n : ℝ))
          (@RealTerm.add (Rules.L false (Nat.cast P.B.n : ℝ) * (Nat.cast (card P.L.Lens * card P.V) : ℝ))
          (Rules.L false (Nat.cast P.B.n : ℝ) * (Nat.cast (card P.V * card P.B.Col) : ℝ))) (@Monomial.Proof.join
          (Rules.L false (Nat.cast P.B.n : ℝ) * (Nat.cast (card P.L.Lens * card P.V + card P.V * card P.B.Col) :
          ℝ)) ((Nat.cast (card P.L.Lens * card P.V + card P.V * card P.B.Col) : ℝ) * log (Nat.cast P.B.n : ℝ))
          (@HMul.hMul @Real @Real @Real instHMul w72 ((Nat.cast (card P.L.Lens * card P.V + card P.V * card
          P.B.Col) : ℝ) * 1)) (@Monomial.Proof.merge w72 ((Nat.cast (card P.L.Lens * card P.V + card P.V * card
          P.B.Col) : ℝ)) (Rules.L false (Nat.cast P.B.n : ℝ) * 1) ((Nat.cast (card P.L.Lens * card P.V + card
          P.V * card P.B.Col) : ℝ) * 1) (@HMul.hMul @Real @Real @Real instHMul w72 ((Nat.cast (card P.L.Lens *
          card P.V + card P.V * card P.B.Col) : ℝ) * 1)) w901 w902 (@Monomial.Proof.takeL w72 1 ((Nat.cast (card
          P.L.Lens * card P.V + card P.V * card P.B.Col) : ℝ) * 1) ((Nat.cast (card P.L.Lens * card P.V + card
          P.V * card P.B.Col) : ℝ) * 1) (@Monomial.Proof.left ((Nat.cast (card P.L.Lens * card P.V + card P.V *
          card P.B.Col) : ℝ) * 1)))) (@Monomial.Proof.merge ((Nat.cast (card P.L.Lens * card P.V + card P.V *
          card P.B.Col) : ℝ)) w72 ((Nat.cast (card P.L.Lens * card P.V + card P.V * card P.B.Col) : ℝ) * 1)
          (Rules.L false (Nat.cast P.B.n : ℝ) * 1) (@HMul.hMul @Real @Real @Real instHMul w72 ((Nat.cast (card
          P.L.Lens * card P.V + card P.V * card P.B.Col) : ℝ) * 1)) w902 w901 (@Monomial.Proof.takeR w72
          ((Nat.cast (card P.L.Lens * card P.V + card P.V * card P.B.Col) : ℝ) * 1) 1 ((Nat.cast (card P.L.Lens
          * card P.V + card P.V * card P.B.Col) : ℝ) * 1) (@Monomial.Proof.right ((Nat.cast (card P.L.Lens *
          card P.V + card P.V * card P.B.Col) : ℝ) * 1))))) (@Monomial.Proof.add w72 ((Nat.cast (card P.L.Lens *
          card P.V) : ℝ)) ((Nat.cast (card P.V * card P.B.Col) : ℝ)) (Rules.L false (Nat.cast P.B.n : ℝ) *
          (Nat.cast (card P.L.Lens * card P.V) : ℝ)) (Rules.L false (Nat.cast P.B.n : ℝ) * (Nat.cast (card P.V *
          card P.B.Col) : ℝ)) w910 w792) (@Rules.nat_add (card P.L.Lens * card P.V) (card P.V * card P.B.Col));
      let w921 := @Monomial.Proof.dist w72 ((Nat.cast (card P.L.Lens * card P.V) : ℝ)) ((Nat.cast (card
          P.L.Lens) : ℝ) * (Nat.cast (card P.V) : ℝ)) (Rules.L false (Nat.cast P.B.n : ℝ) * (Nat.cast (card
          P.L.Lens * card P.V) : ℝ)) (Rules.L false (Nat.cast P.B.n : ℝ) * ((Nat.cast (card P.L.Lens) : ℝ) *
          (Nat.cast (card P.V) : ℝ))) w910 (@Monomial.Proof.rfl' (Rules.L false (Nat.cast P.B.n : ℝ) *
          ((Nat.cast (card P.L.Lens) : ℝ) * (Nat.cast (card P.V) : ℝ)))) (@Rules.nat_mul (card P.L.Lens) (card
          P.V));
      let w966 := stack ((Nat.cast (card P.L.Lens * card P.V + card P.V * card P.B.Col) : ℝ) * log (Nat.cast
          P.B.n : ℝ)) (stack ((Nat.cast P.B.b : ℝ) ^ 10120) (stack (Rules.L false (Nat.cast P.B.n : ℝ) *
          ((Nat.cast (card P.L.Lens) : ℝ) * (Nat.cast (card P.V) : ℝ))) (stack (Rules.L false (Nat.cast P.B.n :
          ℝ) * (Nat.cast (card P.V * card P.B.Col) : ℝ)) (stack (Rules.L false (Nat.cast P.B.n : ℝ) * (Nat.cast
          (card P.L.Lens * card P.V) : ℝ)) (@Pack.Slots.nil 40)))));
      let w991 := Pack.Env.mk 40 (Pack.up 40 (Pack.up 40 (Pack.up 40 (Pack.up 40 (Pack.up 40 1))))) w966;
      let w994 := step (start w966);
      let w996 := step (step w994);
      endW (sumW (sumW (sumW (sumW (mulW 99 (testLE (minusW w706) (plusW w713) (@strongliftLe false w72
          ((Nat.cast P.B.b : ℝ) ^ 101) P.valid.n_high (@strongRealTermnotLe w72 @RealTerm.zero (@strongrevLe
          (@RealTerm.le w72 @RealTerm.zero) ((Nat.cast (card P.L.Lens * card P.V + card P.V * card P.B.Col) : ℝ)
          * log (Nat.cast P.B.n : ℝ)) @RealTerm.zero (((((((@strongRulesmul_rules false ((Nat.cast (card
          P.L.Lens * card P.V + card P.V * card P.B.Col) : ℝ)) (log (Nat.cast P.B.n : ℝ))).2).2).2).2).2).1
          ((@strongRulesnat_rules (card P.L.Lens * card P.V + card P.V * card P.B.Col)).1)) w363))))) (mulW
          951799929 (strongTest (Pack.zeroM (Pack.Env.mk 3818867600 (Pack.up 3818867600 (Pack.up 3818867600
          (Pack.up 3818867600 (Pack.up 3818867600 (Pack.up 3818867600 (Pack.up 3818867600 (Pack.up 3818867600
          (Pack.up 3818867600 (Pack.up 3818867600 (Pack.up 3818867600 (Pack.up 3818867600 (Pack.up 3818867600
          (Pack.up 3818867600 (Pack.up 3818867600 (Pack.up 3818867600 (Pack.up 3818867600 (Pack.up 3818867600
          1))))))))))))))))) w603)) w727 w276))) (sumW (strongTest (sM 100 (minusW (step w723))) (sP 70 w727)
          @strongRuleslog_two_false.2) (mulW 99 (testEq (minusW (step w721)) (plusW (step w713))
          (@Rules.compareEq false ((Nat.cast (card P.B.Col) : ℝ)) ((Nat.cast (P.B.b ^ 500) : ℝ)) w738))))) (sumW
          (sumW (mulW 99 (testEq (minusW (step w713)) (plusW (start w603)) (@Rules.compareEq false ((Nat.cast
          (P.B.b ^ 500) : ℝ)) ((Nat.cast P.B.b : ℝ) ^ 500) w746))) (mulW 99 (testEq (minusW w713) (sP 101 w751)
          ((((@strongRulesnpowLit false ((Nat.cast P.B.b : ℝ)) 101 rfl).2).2).1)))) (sumW (mulW 951799 (testRev
          (minusW (step w709)) (plusW w711) w260.2)) (sumW (mulW 99 (testRev (sM 10120 (minusW (step w711)))
          (plusW w709) w317.2.1)) (mulW 99 (testEq (minusW (start w603)) (sP 500 w751) w769.2.1)))))) (sumW
          (sumW (sumW (mulW 951799 (testRev (sM 1000 (minusW (step w725))) (plusW (step w709)) w339)) (mulW 99
          (testEq (minusW (step w719)) (plusW w723) (@Rules.compareEq false ((Nat.cast (card P.V * card P.B.Col)
          : ℝ)) ((Nat.cast (card P.V) : ℝ) * (Nat.cast (card P.B.Col) : ℝ)) w785)))) (sumW (mulW 99 (testRev
          (minusW w719) (plusW w721) (@Rules.compareEq false (Rules.L false (Nat.cast P.B.n : ℝ) * (Nat.cast
          (card P.V * card P.B.Col) : ℝ)) (Rules.L false (Nat.cast P.B.n : ℝ) * ((Nat.cast (card P.V) : ℝ) *
          (Nat.cast (card P.B.Col) : ℝ))) w794))) (mulW 951799 (testLE (minusW w711) w751 w262)))) (sumW (sumW
          (mulW 99 (strongTest (minusW w709) (plusW (step w706)) (@strongliftLt false ((Nat.cast P.B.b : ℝ) ^
          10120) ((Nat.cast (card P.L.Lens * card P.V + card P.V * card P.B.Col) : ℝ) * log (Nat.cast P.B.n :
          ℝ)) w362 (w317.1 w495)))) (mulW 99 (testLE (minusW w723) (aP (plusW w725) (plusW (step w721)))
          ((@Rules.weak_mul_rules false ((Nat.cast (card P.V) : ℝ)) ((Nat.cast (card P.B.Col) : ℝ))).1
          ((@strongRulesnat_rules (card P.B.Col)).2 (@strongchainSW @RealTerm.zero ((Nat.cast (P.B.b ^ 500) :
          ℝ)) ((Nat.cast (card P.B.Col) : ℝ)) (@strongchainSW @RealTerm.zero ((Nat.cast P.B.b : ℝ) ^ 500)
          ((Nat.cast (P.B.b ^ 500) : ℝ)) (w769.1 w495) (@RealTerm.eqGe ((Nat.cast (P.B.b ^ 500) : ℝ)) ((Nat.cast
          P.B.b : ℝ) ^ 500) w746)) (@RealTerm.eqGe ((Nat.cast (card P.B.Col) : ℝ)) ((Nat.cast (P.B.b ^ 500) :
          ℝ)) w738))))))) (sumW (mulW 99 (testLE (minusW w725) w751 (@Rules.weak_le false ((Nat.cast (card P.V)
          : ℝ)) ((Nat.cast P.B.b : ℝ)) (@Asym.natLe (card P.V) P.B.b (cardV P)) ((@strongRulesnat_rules (card
          P.V)).1) (@strongRealTermweaken @RealTerm.zero w115 (@strongchainSW @RealTerm.zero w114 w115
          (@strongchainSW @RealTerm.zero 1000 w114 (strongEndLT (Pack.zeroP w390) (minusW (start w379)) 0 (sumW
          (mulW 999 (strongTest (Pack.zeroM w390) (plusW w395) w276)) (testRev (sM 1000 (minusW w395)) (plusW
          (start w379)) w339)) rfl) (@RealTerm.eqGe w114 1000 w260.2)) w262))))) (sumW (mulW 99 (testLE (minusW
          (step w706)) (aP (plusW w719) (sP 1 (plusW (step w723)))) (@strongRulescompareLe false false false 0 1
          ((Nat.cast (card P.L.Lens * card P.V + card P.V * card P.B.Col) : ℝ) * log (Nat.cast P.B.n : ℝ))
          (Rules.L false (Nat.cast P.B.n : ℝ) * ((Nat.cast (card P.V) : ℝ) * (Nat.cast (card P.B.Col) : ℝ)))
          w363 (endLE (plusW w879) (sM 2 (minusW w883)) 0 (sumW (sumW (strongTest (minusW (step w879)) (plusW
          w879) w362) (mulW 1 (testEq (minusW w879) (aP (plusW (step w891)) (plusW w891)) w913))) (sumW (mulW 1
          (testEq (minusW (step w891)) (plusW (step w883)) w921)) (sumW (mulW 1 (testEq (minusW w891) (plusW
          w883) w794)) (strongTest (sM 2 (minusW (step w883))) (plusW (step w879)) hyp1)))) rfl)))) (mulW 99
          (testEq (minusW w721) (aP (plusW w706) (plusW (step w719))) ((((((((((((@strongRulesmul_rules false
          w72 ((Nat.cast (card P.V * card P.B.Col) : ℝ))).2).2).2).2).2).2).2).2).2).2).1 (strongEndLT
          (Pack.zeroP w991) (minusW w996) 1 (sumW (sumW (testLE (Pack.zeroM w991) (plusW w994) w360) (mulW 1
          (strongTest (minusW w994) (plusW (start w966)) w362))) (sumW (mulW 1 (testEq (minusW (start w966)) (aP
          (plusW (step w996)) (plusW w996)) w913)) (sumW (mulW 1 (testEq (minusW (step w996)) (plusW (step
          w994)) w921)) (strongTest (sM 2 (minusW (step w994))) (plusW w994) hyp1)))) rfl))))))))) rfl)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 16000 in
set_option synthInstance.maxSize 1024 in
lemma aux_log : logCard P.Aux ≤ P.B.r * (P.B.b : ℝ)^200 := by
  rw [logCard_prod]
  exact (Classical.byContradiction (fun hyp0 => @strongsplitGuard ((Nat.cast P.B.r : ℝ) * (Nat.cast P.B.b : ℝ) ^
          200) (@RealTerm.scale 2 (logCard P.L.XY)) (fun hyp1 =>
      let w127 := stack (@Rules.L false ((Nat.cast 2 : ℝ) * (Nat.cast (P.B.b ^ 10000) : ℝ))) (stack (@Rules.L
          false ((Nat.cast (2 * P.B.b ^ 10000) : ℝ))) (stack (@Rules.L false (logCard P.L.XY)) (stack (@Rules.L
          false ((Nat.cast P.B.b : ℝ) ^ 10000)) (stack (@Rules.L false ((Nat.cast P.B.b : ℝ) ^ 200)) (stack
          (@Rules.L false ((Nat.cast P.B.r : ℝ))) (stack (@Rules.L false ((Nat.cast P.B.r : ℝ) * (Nat.cast P.B.b
          : ℝ) ^ 200)) (stack 1000 (stack (@Rules.L false (rexp 1000)) (stack (@Rules.L false ((Nat.cast P.B.b :
          ℝ) ^ 10120)) (stack (@Rules.L false ((Nat.cast P.B.b : ℝ))) (stack (@Rules.L false 2) (stack
          (@Rules.Scale.K false 2 1) (stack (@Rules.L false ((Nat.cast (P.B.b ^ 10000) : ℝ))) (stack 1
          (@Pack.Slots.nil 361484)))))))))))))));
      let w206 := step (start w127);
      let w208 := step (step w206);
      let w210 := step (step w208);
      let w212 := step (step w210);
      let w215 := step (step w212);
      let w217 := plusW (step w215);
      let w219 := @strongRulesexp_false 1000;
      let w226 := step (step w215);
      let w228 := step (step w226);
      let w238 := @Asym.natEq P.B.r (2 * P.B.b ^ 10000) P.valid.r_eq;
      let w255 := @Rules.nat_mul 2 (P.B.b ^ 10000);
      let w276 := minusW (step w215);
      let w280 := (@strongRulesnpowLit false ((Nat.cast P.B.b : ℝ)) 200 rfl).2;
      let w286 := @Rules.nat_pow P.B.b 10000;
      let w294 := (@strongRulesnpowLit false ((Nat.cast P.B.b : ℝ)) 10000 rfl).2;
      let w310 := @Rules.Scale.left ((Nat.cast 2 : ℝ)) ((Nat.cast (P.B.b ^ 10000) : ℝ)) false 2 1
          (@Rules.Scale.nat 2);
      let w312 := @strongchainSW @RealTerm.zero (rexp 1000) ((Nat.cast P.B.b : ℝ)) w219.1 P.large;
      let w315 := @strongchainSW @RealTerm.zero ((Nat.cast P.B.b : ℝ) ^ 10000) ((Nat.cast (P.B.b ^ 10000) : ℝ))
          (w294.1 w312) (@RealTerm.eqGe ((Nat.cast (P.B.b ^ 10000) : ℝ)) ((Nat.cast P.B.b : ℝ) ^ 10000) w286);
      let w323 := @strongRulesmul_rules false ((Nat.cast P.B.r : ℝ)) ((Nat.cast P.B.b : ℝ) ^ 200);
      let w337 := @Pack.Slots.nil 12;
      let w339 := stack ((Nat.cast (P.B.b ^ 10000) : ℝ)) (stack ((Nat.cast 2 : ℝ) * (Nat.cast (P.B.b ^ 10000) :
          ℝ)) w337);
      let w350 := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 1)) w339;
      let w353 := step (start w339);
      let w372 := w323.1 (@strongchainSW @RealTerm.zero ((Nat.cast (2 * P.B.b ^ 10000) : ℝ)) ((Nat.cast P.B.r :
          ℝ)) (@strongchainSW @RealTerm.zero ((Nat.cast 2 : ℝ) * (Nat.cast (P.B.b ^ 10000) : ℝ)) ((Nat.cast (2 *
          P.B.b ^ 10000) : ℝ)) (strongEndLT (Pack.zeroP w350) (minusW w353) 0 (sumW (mulW 1 (strongTest
          (Pack.zeroM w350) (plusW (start w339)) w315)) (testRev (sM 2 (minusW (start w339))) (plusW w353)
          (@Rules.Scale.linear ((Nat.cast 2 : ℝ) * (Nat.cast (P.B.b ^ 10000) : ℝ)) ((Nat.cast (P.B.b ^ 10000) :
          ℝ)) false 2 0 w310))) rfl) (@RealTerm.eqGe ((Nat.cast (2 * P.B.b ^ 10000) : ℝ)) ((Nat.cast 2 : ℝ) *
          (Nat.cast (P.B.b ^ 10000) : ℝ)) w255)) (@RealTerm.eqGe ((Nat.cast P.B.r : ℝ)) ((Nat.cast (2 * P.B.b ^
          10000) : ℝ)) w238)) (w280.1 w312);
      let w380 := stack ((Nat.cast P.B.r : ℝ) * (Nat.cast P.B.b : ℝ) ^ 200) (stack (logCard P.L.XY) w337);
      let w384 := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 1)) w380;
      let w387 := step (start w380);
      endW (sumW (sumW (sumW (mulW 79 (testLE (minusW (step w212)) w217 (@strongliftLe false (rexp 1000)
          ((Nat.cast P.B.b : ℝ)) P.large w219.1))) (sumW (mulW 79999 (strongTest (Pack.zeroM (Pack.Env.mk 361484
          (Pack.up 361484 (Pack.up 361484 (Pack.up 361484 (Pack.up 361484 (Pack.up 361484 (Pack.up 361484
          (Pack.up 361484 (Pack.up 361484 (Pack.up 361484 (Pack.up 361484 (Pack.up 361484 (Pack.up 361484
          (Pack.up 361484 (Pack.up 361484 (Pack.up 361484 1))))))))))))))) w127)) (plusW (step w228))
          @strongRulesone_rule)) (testRev (minusW w206) (plusW w210) (@Rules.compareEq false ((Nat.cast P.B.r :
          ℝ)) ((Nat.cast (2 * P.B.b ^ 10000) : ℝ)) w238)))) (sumW (sumW (testEq (minusW w215) (sP 10120 w217)
          ((((@strongRulesnpowLit false ((Nat.cast P.B.b : ℝ)) 10120 rfl).2).2).1)) (testRev (minusW (start
          w127)) (plusW w206) (@Rules.compareEq false ((Nat.cast (2 * P.B.b ^ 10000) : ℝ)) ((Nat.cast 2 : ℝ) *
          (Nat.cast (P.B.b ^ 10000) : ℝ)) w255))) (sumW (mulW 79 (testRev (minusW w212) (plusW (step w212))
          w219.2)) (mulW 79 (testRev (sM 1000 (minusW (step w228))) (plusW w212) (@Rules.Scale.linear 1000 1
          false 1000 0 (@Rules.Scale.nat 1000))))))) (sumW (sumW (sumW (testRev (sM 200 w276) (plusW (step
          w208)) w280.2.1) (testRev (minusW w208) (plusW w228) (@Rules.compareEq false ((Nat.cast (P.B.b ^
          10000) : ℝ)) ((Nat.cast P.B.b : ℝ) ^ 10000) w286))) (sumW (testRev (sM 10000 w276) (plusW w208)
          w294.2.1) (testRev (minusW w226) (plusW (step w226)) (@Rules.Scale.K2 false)))) (sumW (sumW (testRev
          (aM (minusW w228) (minusW (step w226))) (plusW (start w127)) ((@strongRulesScalelift false ((Nat.cast
          2 : ℝ) * (Nat.cast (P.B.b ^ 10000) : ℝ)) ((Nat.cast (P.B.b ^ 10000) : ℝ)) false 2 1 w310 rfl).1 w315))
          (testRev (aM (minusW w210) (minusW (step w208))) (plusW (step w210)) (w323.2.2.2.2.2.2.2.2.2.2.1
          w372))) (sumW (testLE (minusW (step w206)) (plusW w215) (@strongliftLe false (logCard P.L.XY)
          ((Nat.cast P.B.b : ℝ) ^ 10120) (xy_log P) (strongEndLT (Pack.zeroP w384) (minusW w387) 1 (sumW
          (strongTest (Pack.zeroM w384) (plusW (start w380)) w372) (testLE (minusW (start w380)) (sP 2 (plusW
          w387)) hyp1)) rfl))) (testLE (minusW (step w210)) (aP (plusW (step w206)) (sP 1 (plusW w226)))
          (@strongRulescompareLe false false false 0 1 ((Nat.cast P.B.r : ℝ) * (Nat.cast P.B.b : ℝ) ^ 200)
          (logCard P.L.XY) w372 hyp1)))))) rfl) (fun hyp1 =>
      let w74 := @Rules.L false ((Nat.cast P.B.b : ℝ) ^ 10000);
      let w75 := @Rules.L false ((Nat.cast P.B.b : ℝ) ^ 200);
      let w90 := @Rules.L false (rexp 1000);
      let w96 := @Rules.L false ((Nat.cast P.B.b : ℝ));
      let w106 := @Rules.L false 2;
      let w219 := @strongRulesexp_false 1000;
      let w221 := @strongliftLe false (rexp 1000) ((Nat.cast P.B.b : ℝ)) P.large w219.1;
      let w231 := @strongRulesone_rule;
      let w238 := @Asym.natEq P.B.r (2 * P.B.b ^ 10000) P.valid.r_eq;
      let w255 := @Rules.nat_mul 2 (P.B.b ^ 10000);
      let w264 := @RealTerm.scale 1000 1;
      let w269 := @Rules.Scale.linear 1000 1 false 1000 0 (@Rules.Scale.nat 1000);
      let w280 := (@strongRulesnpowLit false ((Nat.cast P.B.b : ℝ)) 200 rfl).2;
      let w286 := @Rules.nat_pow P.B.b 10000;
      let w294 := (@strongRulesnpowLit false ((Nat.cast P.B.b : ℝ)) 10000 rfl).2;
      let w310 := @Rules.Scale.left ((Nat.cast 2 : ℝ)) ((Nat.cast (P.B.b ^ 10000) : ℝ)) false 2 1
          (@Rules.Scale.nat 2);
      let w312 := @strongchainSW @RealTerm.zero (rexp 1000) ((Nat.cast P.B.b : ℝ)) w219.1 P.large;
      let w314 := @RealTerm.eqGe ((Nat.cast (P.B.b ^ 10000) : ℝ)) ((Nat.cast P.B.b : ℝ) ^ 10000) w286;
      let w315 := @strongchainSW @RealTerm.zero ((Nat.cast P.B.b : ℝ) ^ 10000) ((Nat.cast (P.B.b ^ 10000) : ℝ))
          (w294.1 w312) w314;
      let w323 := @strongRulesmul_rules false ((Nat.cast P.B.r : ℝ)) ((Nat.cast P.B.b : ℝ) ^ 200);
      let w339 := stack ((Nat.cast (P.B.b ^ 10000) : ℝ)) (stack ((Nat.cast 2 : ℝ) * (Nat.cast (P.B.b ^ 10000) :
          ℝ)) (@Pack.Slots.nil 12));
      let w350 := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 1)) w339;
      let w353 := step (start w339);
      let w363 := @Rules.Scale.linear ((Nat.cast 2 : ℝ) * (Nat.cast (P.B.b ^ 10000) : ℝ)) ((Nat.cast (P.B.b ^
          10000) : ℝ)) false 2 0 w310;
      let w367 := @RealTerm.eqGe ((Nat.cast (2 * P.B.b ^ 10000) : ℝ)) ((Nat.cast 2 : ℝ) * (Nat.cast (P.B.b ^
          10000) : ℝ)) w255;
      let w369 := @RealTerm.eqGe ((Nat.cast P.B.r : ℝ)) ((Nat.cast (2 * P.B.b ^ 10000) : ℝ)) w238;
      let w372 := w323.1 (@strongchainSW @RealTerm.zero ((Nat.cast (2 * P.B.b ^ 10000) : ℝ)) ((Nat.cast P.B.r :
          ℝ)) (@strongchainSW @RealTerm.zero ((Nat.cast 2 : ℝ) * (Nat.cast (P.B.b ^ 10000) : ℝ)) ((Nat.cast (2 *
          P.B.b ^ 10000) : ℝ)) (strongEndLT (Pack.zeroP w350) (minusW w353) 0 (sumW (mulW 1 (strongTest
          (Pack.zeroM w350) (plusW (start w339)) w315)) (testRev (sM 2 (minusW (start w339))) (plusW w353)
          w363)) rfl) w367) w369) (w280.1 w312);
      let w457 := stack (@Rules.L false ((Nat.cast 2 : ℝ) * (Nat.cast (P.B.b ^ 10000) : ℝ))) (stack (@Rules.L
          false (logCard P.L.book.Lower + logCard P.L.XY)) (stack (@Rules.L false ((Nat.cast (2 * P.B.b ^ 10000)
          : ℝ))) (stack (@Rules.L false (logCard P.L.book.Lower)) (stack w74 (stack w75 (stack (@Rules.L false
          ((Nat.cast P.B.r : ℝ))) (stack (@Rules.L false ((Nat.cast P.B.r : ℝ) * (Nat.cast P.B.b : ℝ) ^ 200))
          (stack 1000 (stack w90 (stack w96 (stack (@Rules.L false ((Nat.cast P.B.b : ℝ) ^ 610)) (stack w106
          (stack (@Rules.Scale.K false 2 1) (stack (@Rules.L false ((Nat.cast (P.B.b ^ 10000) : ℝ))) (stack 1
          (@Pack.Slots.nil 38477568))))))))))))))));
      let w539 := step (start w457);
      let w541 := step (step w539);
      let w543 := step (step w541);
      let w545 := step (step w543);
      let w547 := step (step w545);
      let w550 := plusW (step w547);
      let w554 := step (step w547);
      let w556 := step (step w554);
      let w558 := step (step w556);
      let w589 := minusW (step w547);
      let w621 := @strongAsymrealNLe (logCard P.L.book.Lower + logCard P.L.XY) ((Nat.cast P.B.r : ℝ) * (Nat.cast
          P.B.b : ℝ) ^ 200) hyp0;
      let w667 := start (stack (logCard P.L.book.Lower + logCard P.L.XY) (stack ((Nat.cast P.B.r : ℝ) *
          (Nat.cast P.B.b : ℝ) ^ 200) (stack (logCard P.L.XY) (stack (logCard P.L.book.Lower) (@Pack.Slots.nil
          28)))));
      let w671 := step (step w667);
      let w682 := @Rules.add_rule (logCard P.L.book.Lower) (logCard P.L.XY);
      let w709 := stack (logCard P.L.book.Lower + logCard P.L.XY) (stack ((Nat.cast P.B.r : ℝ) * (Nat.cast P.B.b
          : ℝ) ^ 200) (stack (logCard P.L.XY) (stack (logCard P.L.book.Lower) (stack ((Nat.cast P.B.b : ℝ) ^
          200) (stack 1 (@Pack.Slots.nil 147573952589676412968))))));
      let w744 := Pack.Env.mk 147573952589676412968 (Pack.up 147573952589676412968 (Pack.up
          147573952589676412968 (Pack.up 147573952589676412968 (Pack.up 147573952589676412968 (Pack.up
          147573952589676412968 (Pack.up 147573952589676412968 1)))))) w709;
      let w747 := step (start w709);
      let w749 := step (step w747);
      let w753 := step (step w749);
      let w769 := @RealTerm.scale 18446744073709551616 1;
      let w774 := @Rules.L false 1;
      let w777 := @RealTerm.add w774 (@RealTerm.scale 64 w106);
      let w788 := stack w75 (stack w106 (stack w774 (stack 1 (@Pack.Slots.nil 8002640))));
      let w822 := Pack.Env.mk 8002640 (Pack.up 8002640 (Pack.up 8002640 (Pack.up 8002640 (Pack.up 8002640 1))))
          w788;
      let w824 := step (start w788);
      let w834 := @RealTerm.eqLe w774 @RealTerm.zero (@Rules.log_one_rule false);
      let w841 := step (step w824);
      let w861 := start (stack w106 (stack 1 (@Pack.Slots.nil 680)));
      let w876 := strongEndLT (sP 10 (plusW w861)) (sM 7 (minusW (step w861))) 9 (strongTest (sM 100 (minusW
          w861)) (sP 70 (plusW (step w861))) @strongRuleslog_two_false.2) rfl;
      let w908 := start (stack w96 (stack w75 (stack 1 (@Pack.Slots.nil 800804))));
      let w910 := step (step w908);
      let w920 := @chainWW w264 w90 w96 (@chainWW w264 1000 w90 (@RealTerm.eqGe 1000 w264 w269) (@RealTerm.eqGe
          w90 1000 w219.2)) w221;
      let w950 := @Monomial.Proof.single ((Nat.cast P.B.b : ℝ) ^ 200);
      let w952 := @Monomial.Proof.right ((Nat.cast P.B.b : ℝ) ^ 200 * 1);
      let w959 := @Monomial.Proof.single ((Nat.cast P.B.r : ℝ));
      let w971 := stack ((Nat.cast P.B.r : ℝ)) (stack 1 (@Pack.Slots.nil 147573952589676412932));
      let w987 := step (start w971);
      let w991 := @RealTerm.scale 36893488147419103232 1;
      let w1017 := start (stack ((Nat.cast (P.B.b ^ 10000) : ℝ)) (stack ((Nat.cast 2 : ℝ) * (Nat.cast (P.B.b ^
          10000) : ℝ)) (stack 1 (@Pack.Slots.nil 147573952589676412940))));
      let w1019 := step (step w1017);
      let w1037 := stack w74 (stack w106 (stack w774 (stack 1 (@Pack.Slots.nil 400002640))));
      let w1065 := Pack.Env.mk 400002640 (Pack.up 400002640 (Pack.up 400002640 (Pack.up 400002640 (Pack.up
          400002640 1)))) w1037;
      let w1067 := step (start w1037);
      let w1080 := step (step w1067);
      let w1114 := start (stack w96 (stack w74 (stack 1 (@Pack.Slots.nil 40040004))));
      let w1116 := step (step w1114);
      endW (sumW (sumW (sumW (sumW (mulW 9589 (testLE (minusW w547) w550 w221)) (mulW 9589999 (strongTest
          (Pack.zeroM (Pack.Env.mk 38477568 (Pack.up 38477568 (Pack.up 38477568 (Pack.up 38477568 (Pack.up
          38477568 (Pack.up 38477568 (Pack.up 38477568 (Pack.up 38477568 (Pack.up 38477568 (Pack.up 38477568
          (Pack.up 38477568 (Pack.up 38477568 (Pack.up 38477568 (Pack.up 38477568 (Pack.up 38477568 (Pack.up
          38477568 (Pack.up 38477568 1)))))))))))))))) w457)) (plusW w558) w231))) (sumW (testRev (minusW (step
          w539)) (plusW (step w543)) (@Rules.compareEq false ((Nat.cast P.B.r : ℝ)) ((Nat.cast (2 * P.B.b ^
          10000) : ℝ)) w238)) (testEq (minusW w554) (sP 610 w550) ((((@strongRulesnpowLit false ((Nat.cast P.B.b
          : ℝ)) 610 rfl).2).2).1)))) (sumW (sumW (testRev (minusW (start w457)) (plusW (step w539))
          (@Rules.compareEq false ((Nat.cast (2 * P.B.b ^ 10000) : ℝ)) ((Nat.cast 2 : ℝ) * (Nat.cast (P.B.b ^
          10000) : ℝ)) w255)) (mulW 9589 (testRev (minusW (step w545)) (plusW w547) w219.2))) (sumW (mulW 9589
          (testRev (sM 1000 (minusW w558)) (plusW (step w545)) w269)) (testRev (sM 200 w589) (plusW w543)
          w280.2.1)))) (sumW (sumW (sumW (testRev (minusW (step w541)) (plusW (step w556)) (@Rules.compareEq
          false ((Nat.cast (P.B.b ^ 10000) : ℝ)) ((Nat.cast P.B.b : ℝ) ^ 10000) w286)) (testRev (sM 10000 w589)
          (plusW (step w541)) w294.2.1)) (sumW (testRev (minusW (step w554)) (plusW w556) (@Rules.Scale.K2
          false)) (testRev (aM (minusW (step w556)) (minusW w556)) (plusW (start w457)) ((@strongRulesScalelift
          false ((Nat.cast 2 : ℝ) * (Nat.cast (P.B.b ^ 10000) : ℝ)) ((Nat.cast (P.B.b ^ 10000) : ℝ)) false 2 1
          w310 rfl).1 w315)))) (sumW (sumW (testRev (aM (minusW (step w543)) (minusW w543)) (plusW w545)
          (w323.2.2.2.2.2.2.2.2.2.2.1 w372)) (strongTest (minusW w545) (plusW w539) (@strongliftLt false
          ((Nat.cast P.B.r : ℝ) * (Nat.cast P.B.b : ℝ) ^ 200) (logCard P.L.book.Lower + logCard P.L.XY) w621
          w372))) (sumW (testLE (minusW w539) (aP (plusW w541) (sP 1 (plusW (step w554))))
          (@strongRulescompareLe false false false 0 1 (logCard P.L.book.Lower + logCard P.L.XY) (logCard
          P.L.book.Lower) (@strongchainWS @RealTerm.zero ((Nat.cast P.B.r : ℝ) * (Nat.cast P.B.b : ℝ) ^ 200)
          (logCard P.L.book.Lower + logCard P.L.XY) (w323.2.2.2.2.1 ((@strongRulesnat_rules P.B.r).1)
          ((@strongRulespowEvenRules ((Nat.cast P.B.b : ℝ)) 200 (@Rules.powEven 100)).1)) w621) (endLE (plusW
          w667) (sM 2 (minusW (step w671))) 0 (sumW (strongTest (minusW (step w667)) (plusW w667) w621) (sumW
          (mulW 1 (testEq (minusW w667) (aP (plusW (step w671)) (plusW w671)) w682)) (strongTest (sM 2 (minusW
          w671)) (plusW (step w667)) hyp1))) rfl))) (testLE (minusW w541) (plusW w554) (@strongRulescompareLe
          false false false 0 0 (logCard P.L.book.Lower) ((Nat.cast P.B.b : ℝ) ^ 610) (strongEndLT (Pack.zeroP
          w744) (minusW w749) 1 (sumW (sumW (mulW 36893488147419103231 (strongTest (Pack.zeroM w744) (plusW
          w753) w231)) (sumW (mulW 1 (strongTest (minusW w747) (plusW (start w709)) w621)) (mulW 1 (testEq
          (minusW (start w709)) (aP (plusW w749) (plusW (step w747))) w682)))) (sumW (mulW 1 (strongTest (sM
          18446744073709551616 (minusW w753)) (plusW (step w749)) (@strongRealTermnotLe ((Nat.cast P.B.b : ℝ) ^
          200) w769 (@strongrevLe (@RealTerm.le ((Nat.cast P.B.b : ℝ) ^ 200) w769) w75 w777
          (@strongRulescompareLe false false false 0 64 ((Nat.cast P.B.b : ℝ) ^ 200) 1 (w280.1 w312))
          (strongEndLT (aP (plusW (step w824)) (sP 64 (plusW w824))) (minusW (start w788)) 9 (sumW (sumW (mulW 9
          (testLE (minusW (step w824)) (Pack.zeroP w822) w834)) (mulW 63 (strongTest (sM 10 (minusW w824)) (sP 7
          (plusW w841)) w876))) (sumW (mulW 9 (testLE (sM 200000 (minusW w841)) (plusW (start w788)) (endLE (sP
          200000 (plusW w910)) (minusW (step w908)) 0 (sumW (mulW 199 (testLE (sM 1000 (minusW w910)) (plusW
          w908) w920)) (testRev (sM 200 (minusW w908)) (plusW (step w908)) w280.2.1)) rfl))) (mulW 1999551
          (strongTest (Pack.zeroM w822) (plusW w841) w231)))) rfl))))) (sumW (strongTest (sM 2 (minusW (step
          w747))) (plusW w747) hyp1) (testLE (sM 2 (minusW (step w749))) (plusW w747) (@strongProjectposLe
          ((Nat.cast P.B.b : ℝ) ^ 200) (@RealTerm.scale 2 1) ((Nat.cast P.B.r : ℝ)) (@RealTerm.scale 2
          ((Nat.cast P.B.b : ℝ) ^ 200)) ((Nat.cast P.B.r : ℝ) * (Nat.cast P.B.b : ℝ) ^ 200)
          (@Monomial.Proof.scale ((Nat.cast P.B.b : ℝ) ^ 200) 2 1 ((Nat.cast P.B.b : ℝ) ^ 200)
          (@Monomial.Proof.join ((Nat.cast P.B.b : ℝ) ^ 200 * 1) ((Nat.cast P.B.b : ℝ) ^ 200) ((Nat.cast P.B.b :
          ℝ) ^ 200 * 1) (@Monomial.Proof.merge ((Nat.cast P.B.b : ℝ) ^ 200) 1 ((Nat.cast P.B.b : ℝ) ^ 200 * 1) 1
          ((Nat.cast P.B.b : ℝ) ^ 200 * 1) w950 (@Monomial.Proof.rfl' 1) w952) w950)) (@Monomial.Proof.join
          ((Nat.cast P.B.b : ℝ) ^ 200 * (Nat.cast P.B.r : ℝ)) ((Nat.cast P.B.r : ℝ) * (Nat.cast P.B.b : ℝ) ^
          200) ((Nat.cast P.B.r : ℝ) * ((Nat.cast P.B.b : ℝ) ^ 200 * 1)) (@Monomial.Proof.merge ((Nat.cast P.B.b
          : ℝ) ^ 200) ((Nat.cast P.B.r : ℝ)) ((Nat.cast P.B.b : ℝ) ^ 200 * 1) ((Nat.cast P.B.r : ℝ) * 1)
          ((Nat.cast P.B.r : ℝ) * ((Nat.cast P.B.b : ℝ) ^ 200 * 1)) w950 w959 (@Monomial.Proof.takeR ((Nat.cast
          P.B.r : ℝ)) ((Nat.cast P.B.b : ℝ) ^ 200 * 1) 1 ((Nat.cast P.B.b : ℝ) ^ 200 * 1) w952))
          (@Monomial.Proof.merge ((Nat.cast P.B.r : ℝ)) ((Nat.cast P.B.b : ℝ) ^ 200) ((Nat.cast P.B.r : ℝ) * 1)
          ((Nat.cast P.B.b : ℝ) ^ 200 * 1) ((Nat.cast P.B.r : ℝ) * ((Nat.cast P.B.b : ℝ) ^ 200 * 1)) w959 w950
          (@Monomial.Proof.takeL ((Nat.cast P.B.r : ℝ)) 1 ((Nat.cast P.B.b : ℝ) ^ 200 * 1) ((Nat.cast P.B.b : ℝ)
          ^ 200 * 1) (@Monomial.Proof.left ((Nat.cast P.B.b : ℝ) ^ 200 * 1))))) (w280.1 w312) (endLE (sP 2
          (plusW w987)) (minusW (start w971)) 0 (sumW (strongTest (sM 36893488147419103232 (minusW w987)) (plusW
          (start w971)) (@strongchainSW w991 ((Nat.cast (2 * P.B.b ^ 10000) : ℝ)) ((Nat.cast P.B.r : ℝ))
          (@strongchainSW w991 ((Nat.cast 2 : ℝ) * (Nat.cast (P.B.b ^ 10000) : ℝ)) ((Nat.cast (2 * P.B.b ^
          10000) : ℝ)) (strongEndLT (sP 36893488147419103232 (plusW w1019)) (minusW (step w1017)) 0 (sumW (mulW
          1 (strongTest (sM 18446744073709551616 (minusW w1019)) (plusW w1017) (@strongchainSW w769 ((Nat.cast
          P.B.b : ℝ) ^ 10000) ((Nat.cast (P.B.b ^ 10000) : ℝ)) (@strongRealTermnotLe ((Nat.cast P.B.b : ℝ) ^
          10000) w769 (@strongrevLe (@RealTerm.le ((Nat.cast P.B.b : ℝ) ^ 10000) w769) w74 w777
          (@strongRulescompareLe false false false 0 64 ((Nat.cast P.B.b : ℝ) ^ 10000) 1 (w294.1 w312))
          (strongEndLT (aP (plusW (step w1067)) (sP 64 (plusW w1067))) (minusW (start w1037)) 9 (sumW (sumW
          (mulW 9 (testLE (minusW (step w1067)) (Pack.zeroP w1065) w834)) (mulW 63 (strongTest (sM 10 (minusW
          w1067)) (sP 7 (plusW w1080)) w876))) (sumW (mulW 9 (testLE (sM 10000000 (minusW w1080)) (plusW (start
          w1037)) (endLE (sP 10000000 (plusW w1116)) (minusW (step w1114)) 0 (sumW (mulW 9999 (testLE (sM 1000
          (minusW w1116)) (plusW w1114) w920)) (testRev (sM 10000 (minusW w1114)) (plusW (step w1114))
          w294.2.1)) rfl))) (mulW 99999551 (strongTest (Pack.zeroM w1065) (plusW w1080) w231)))) rfl))) w314)))
          (testRev (sM 2 (minusW w1017)) (plusW (step w1017)) w363)) rfl) w367) w369)) (mulW
          36893488147419103229 (strongTest (Pack.zeroM (Pack.Env.mk 147573952589676412932 (Pack.up
          147573952589676412932 (Pack.up 147573952589676412932 1)) w971)) (plusW w987) w231))) rfl)))))) rfl)
          (lower_log P))))))) rfl)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 16000 in
set_option synthInstance.maxSize 1024 in
lemma leaf_log : logCard P.L.Leaf ≤ (P.B.b : ℝ) ^ 10610 := by
  rw [logCard_prod, logCard_fun, logCard_fin, Nat.card_eq_fintype_card]
  change _ + (card P.L.Cell : ℝ) * log P.pages ≤ _
  exact (Classical.byContradiction (fun hyp0 => @strongsplitGuard ((Nat.cast P.B.b : ℝ) ^ 10610)
          (@RealTerm.scale 2 ((Nat.cast (card P.L.Cell) : ℝ) * log (Nat.cast P.pages : ℝ))) (fun hyp1 =>
      let w68 := @Rules.L false ((Nat.cast (P.B.b ^ 10502) : ℝ));
      let w69 := @Rules.L false ((Nat.cast P.pages : ℝ));
      let w74 := @Rules.L false ((Nat.cast P.B.b : ℝ) ^ 10502);
      let w88 := @Rules.L false (rexp 1000);
      let w104 := @Rules.L false ((Nat.cast P.B.b : ℝ));
      let w120 := stack w68 (stack (@Rules.L false w69) (stack (@Rules.L false ((Nat.cast (card P.L.Cell) : ℝ)))
          (stack (@Rules.L false ((Nat.cast (card P.L.Cell) : ℝ) * log (Nat.cast P.pages : ℝ))) (stack w74
          (stack (@Rules.L false ((Nat.cast P.B.b : ℝ) ^ 10610)) (stack 1000 (stack w88 (stack (@Rules.L false
          2) (stack (@Rules.L false ((Nat.cast P.B.b : ℝ) ^ 103)) (stack w104 (stack 1 (@Pack.Slots.nil
          6251200))))))))))));
      let w202 := step (start w120);
      let w204 := step (step w202);
      let w206 := step (step w204);
      let w208 := step (step w206);
      let w211 := step (step w208);
      let w213 := plusW (step w211);
      let w215 := @strongRulesexp_false 1000;
      let w217 := @strongliftLe false (rexp 1000) ((Nat.cast P.B.b : ℝ)) P.large w215.1;
      let w222 := step (step w211);
      let w224 := @strongRulesone_rule;
      let w240 := @Rules.compareEq false ((Nat.cast (P.B.b ^ 10502) : ℝ)) ((Nat.cast P.B.b : ℝ) ^ 10502)
          (@Rules.nat_pow P.B.b 10502);
      let w267 := (@strongRulesnpowLit false ((Nat.cast P.B.b : ℝ)) 10610 rfl).2;
      let w278 := (((@strongRulesnpowLit false ((Nat.cast P.B.b : ℝ)) 10502 rfl).2).2).1;
      let w286 := @Rules.Scale.linear 1000 1 false 1000 0 (@Rules.Scale.nat 1000);
      let w296 := (@strongRulesnat_rules (card P.L.Cell)).1;
      let w302 := stack w74 (stack w104 (@Pack.Slots.nil 42012));
      let w314 := Pack.Env.mk 42012 (Pack.up 42012 (Pack.up 42012 1)) w302;
      let w319 := step (start w302);
      let w326 := stack 1000 (stack 1 (@Pack.Slots.nil 4004));
      let w337 := Pack.Env.mk 4004 (Pack.up 4004 (Pack.up 4004 1)) w326;
      let w342 := step (start w326);
      let w379 := (((((@strongRulesmul_rules false ((Nat.cast (card P.L.Cell) : ℝ)) (log (Nat.cast P.pages :
          ℝ))).2).2).2).2).2;
      let w390 := stack ((Nat.cast P.B.b : ℝ) ^ 10610) (stack ((Nat.cast (card P.L.Cell) : ℝ) * log (Nat.cast
          P.pages : ℝ)) (@Pack.Slots.nil 12));
      let w399 := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 1)) w390;
      let w402 := step (start w390);
      let w407 := w267.1 (@strongchainSW @RealTerm.zero (rexp 1000) ((Nat.cast P.B.b : ℝ)) w215.1 P.large);
      let w415 := strongEndLT (Pack.zeroP w399) (minusW w402) 1 (sumW (strongTest (Pack.zeroM w399) (plusW
          (start w390)) w407) (testLE (minusW (start w390)) (sP 2 (plusW w402)) hyp1)) rfl;
      endW (sumW (sumW (sumW (mulW 499 (testLE (minusW w208) w213 w217)) (sumW (mulW 499929 (strongTest
          (Pack.zeroM (Pack.Env.mk 6251200 (Pack.up 6251200 (Pack.up 6251200 (Pack.up 6251200 (Pack.up 6251200
          (Pack.up 6251200 (Pack.up 6251200 (Pack.up 6251200 (Pack.up 6251200 (Pack.up 6251200 (Pack.up 6251200
          (Pack.up 6251200 (Pack.up 6251200 1)))))))))))) w120)) (plusW w222) w224)) (strongTest (sM 100 (minusW
          (step w208))) (sP 70 (plusW w222)) @strongRuleslog_two_false.2))) (sumW (mulW 99 (testEq (minusW
          (start w120)) (plusW (step w204)) w240)) (sumW (mulW 99 (testEq (minusW w211) (sP 103 w213)
          ((((@strongRulesnpowLit false ((Nat.cast P.B.b : ℝ)) 103 rfl).2).2).1))) (mulW 499 (testRev (minusW
          (step w206)) (plusW w208) w215.2))))) (sumW (sumW (mulW 99 (testRev (sM 10610 (minusW (step w211)))
          (plusW w206) w267.2.1)) (sumW (mulW 99 (testEq (minusW (step w204)) (sP 10502 w213) w278)) (mulW 499
          (testRev (sM 1000 (minusW w222)) (plusW (step w206)) w286)))) (sumW (sumW (mulW 99 (testLE (minusW
          (step w202)) (plusW (start w120)) (@Rules.weak_le false ((Nat.cast (card P.L.Cell) : ℝ)) ((Nat.cast
          (P.B.b ^ 10502) : ℝ)) (@Asym.natLe (card P.L.Cell) (P.B.b ^ 10502) (cardCell P)) w296
          (@strongRealTermweaken @RealTerm.zero w68 (@strongchainSW @RealTerm.zero w74 w68 (strongEndLT
          (Pack.zeroP w314) (minusW (start w302)) 0 (sumW (mulW 10501 (strongTest (Pack.zeroM w314) (plusW w319)
          (@strongchainSW @RealTerm.zero w88 w104 (@strongchainSW @RealTerm.zero 1000 w88 (strongEndLT
          (Pack.zeroP w337) (minusW (start w326)) 0 (sumW (mulW 999 (strongTest (Pack.zeroM w337) (plusW w342)
          w224)) (testRev (sM 1000 (minusW w342)) (plusW (start w326)) w286)) rfl) (@RealTerm.eqGe w88 1000
          w215.2)) w217))) (testRev (sM 10502 (minusW w319)) (plusW (start w302)) w278)) rfl) (@RealTerm.eqGe
          w68 w74 w240)))))) (mulW 99 (testEq (minusW w204) (aP (plusW (step w202)) (plusW w202))
          (w379.2.2.2.2.2.1 w415)))) (sumW (mulW 99 (testLE (minusW w206) (aP (plusW w204) (sP 1 (plusW (step
          w208)))) (@strongRulescompareLe false false false 0 1 ((Nat.cast P.B.b : ℝ) ^ 10610) ((Nat.cast (card
          P.L.Cell) : ℝ) * log (Nat.cast P.pages : ℝ)) w407 hyp1))) (mulW 99 (testLE (minusW w202) (plusW w211)
          (@strongliftLe false w69 ((Nat.cast P.B.b : ℝ) ^ 103) (pages_log P) (@strongRealTermnotLe w69
          @RealTerm.zero (@strongrevLe (@RealTerm.le w69 @RealTerm.zero) ((Nat.cast (card P.L.Cell) : ℝ) * log
          (Nat.cast P.pages : ℝ)) @RealTerm.zero (w379.1 w296) w415))))))))) rfl) (fun hyp1 =>
      let w215 := @strongRulesexp_false 1000;
      let w267 := (@strongRulesnpowLit false ((Nat.cast P.B.b : ℝ)) 10610 rfl).2;
      let w473 := stack (@Rules.L false ((Nat.cast P.B.b : ℝ) ^ 610)) (stack (@Rules.L false (logCard
          P.L.book.Lower + (Nat.cast (card P.L.Cell) : ℝ) * log (Nat.cast P.pages : ℝ))) (stack (@Rules.L false
          (logCard P.L.book.Lower)) (stack (@Rules.L false ((Nat.cast P.B.b : ℝ) ^ 10610)) (stack 1000 (stack
          (@Rules.L false (rexp 1000)) (stack (@Rules.L false 2) (stack (@Rules.L false ((Nat.cast P.B.b : ℝ)))
          (stack 1 (@Pack.Slots.nil 4012246000)))))))));
      let w533 := step (start w473);
      let w535 := step (step w533);
      let w537 := step (step w535);
      let w540 := step (step w537);
      let w546 := plusW (step w540);
      let w584 := @strongAsymrealNLe (logCard P.L.book.Lower + (Nat.cast (card P.L.Cell) : ℝ) * log (Nat.cast
          P.pages : ℝ)) ((Nat.cast P.B.b : ℝ) ^ 10610) hyp0;
      let w597 := (@strongRulespowEvenRules ((Nat.cast P.B.b : ℝ)) 10610 (@Rules.powEven 5305)).1;
      let w628 := start (stack (logCard P.L.book.Lower + (Nat.cast (card P.L.Cell) : ℝ) * log (Nat.cast P.pages
          : ℝ)) (stack ((Nat.cast P.B.b : ℝ) ^ 10610) (stack ((Nat.cast (card P.L.Cell) : ℝ) * log (Nat.cast
          P.pages : ℝ)) (stack (logCard P.L.book.Lower) (@Pack.Slots.nil 28)))));
      let w632 := step (step w628);
      let w643 := @Rules.add_rule (logCard P.L.book.Lower) ((Nat.cast (card P.L.Cell) : ℝ) * log (Nat.cast
          P.pages : ℝ));
      let w667 := stack (logCard P.L.book.Lower + (Nat.cast (card P.L.Cell) : ℝ) * log (Nat.cast P.pages : ℝ))
          (stack ((Nat.cast P.B.b : ℝ) ^ 10610) (stack ((Nat.cast (card P.L.Cell) : ℝ) * log (Nat.cast P.pages :
          ℝ)) (stack (logCard P.L.book.Lower) (@Pack.Slots.nil 32))));
      let w687 := Pack.Env.mk 32 (Pack.up 32 (Pack.up 32 (Pack.up 32 (Pack.up 32 1)))) w667;
      let w690 := step (start w667);
      let w692 := step (step w690);
      endW (sumW (sumW (sumW (mulW 999999 (testLE (minusW w537) (plusW w540) (@strongliftLe false (rexp 1000)
          ((Nat.cast P.B.b : ℝ)) P.large w215.1))) (mulW 999999929 (strongTest (Pack.zeroM (Pack.Env.mk
          4012246000 (Pack.up 4012246000 (Pack.up 4012246000 (Pack.up 4012246000 (Pack.up 4012246000 (Pack.up
          4012246000 (Pack.up 4012246000 (Pack.up 4012246000 (Pack.up 4012246000 (Pack.up 4012246000 1)))))))))
          w473)) w546 @strongRulesone_rule))) (sumW (strongTest (sM 100 (minusW (step w537))) (sP 70 w546)
          @strongRuleslog_two_false.2) (sumW (mulW 99 (testEq (minusW (start w473)) (sP 610 (plusW w540))
          ((((@strongRulesnpowLit false ((Nat.cast P.B.b : ℝ)) 610 rfl).2).2).1))) (mulW 999999 (testRev (minusW
          (step w535)) (plusW w537) w215.2))))) (sumW (sumW (mulW 99 (testRev (sM 10610 (minusW w540)) (plusW
          w535) w267.2.1)) (mulW 999999 (testRev (sM 1000 (minusW (step w540))) (plusW (step w535))
          (@Rules.Scale.linear 1000 1 false 1000 0 (@Rules.Scale.nat 1000))))) (sumW (mulW 99 (strongTest
          (minusW w535) (plusW w533) (@strongliftLt false ((Nat.cast P.B.b : ℝ) ^ 10610) (logCard P.L.book.Lower
          + (Nat.cast (card P.L.Cell) : ℝ) * log (Nat.cast P.pages : ℝ)) w584 (w267.1 (@strongchainSW
          @RealTerm.zero (rexp 1000) ((Nat.cast P.B.b : ℝ)) w215.1 P.large))))) (sumW (mulW 99 (testLE (minusW
          w533) (aP (plusW (step w533)) (sP 1 (plusW (step w537)))) (@strongRulescompareLe false false false 0 1
          (logCard P.L.book.Lower + (Nat.cast (card P.L.Cell) : ℝ) * log (Nat.cast P.pages : ℝ)) (logCard
          P.L.book.Lower) (@strongchainWS @RealTerm.zero ((Nat.cast P.B.b : ℝ) ^ 10610) (logCard P.L.book.Lower
          + (Nat.cast (card P.L.Cell) : ℝ) * log (Nat.cast P.pages : ℝ)) w597 w584) (endLE (plusW w628) (sM 2
          (minusW (step w632))) 0 (sumW (strongTest (minusW (step w628)) (plusW w628) w584) (sumW (mulW 1
          (testEq (minusW w628) (aP (plusW (step w632)) (plusW w632)) w643)) (strongTest (sM 2 (minusW w632))
          (plusW (step w628)) hyp1))) rfl)))) (mulW 99 (testLE (minusW (step w533)) (plusW (start w473))
          (@strongRulescompareLe false false false 0 0 (logCard P.L.book.Lower) ((Nat.cast P.B.b : ℝ) ^ 610)
          (strongEndLT (Pack.zeroP w687) (minusW w692) 1 (sumW (sumW (testLE (Pack.zeroM w687) (plusW w690)
          w597) (mulW 1 (strongTest (minusW w690) (plusW (start w667)) w584))) (sumW (mulW 1 (testEq (minusW
          (start w667)) (aP (plusW w692) (plusW (step w690))) w643)) (strongTest (sM 2 (minusW (step w690)))
          (plusW w690) hyp1))) rfl) (lower_log P)))))))) rfl)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 16000 in
set_option synthInstance.maxSize 1024 in
lemma ports_log : 8 * logCard P.H ≤ (P.B.b : ℝ)^2000 := by
  rw [logCard_eq_log_fintype_card]
  change 8 * log (card P.deck.H) ≤ _
  exact (Classical.byContradiction (fun hyp0 =>
      let w69 := @Rules.L false ((Nat.cast (P.B.n * P.A) : ℝ));
      let w71 := @Rules.L false ((Nat.cast P.cost : ℝ) * Rules.L false (Nat.cast (P.B.n * P.A) : ℝ));
      let w72 := @Rules.L false ((Nat.cast P.B.b : ℝ) ^ 2000);
      let w85 := @Rules.L false (rexp 1000);
      let w86 := @Rules.L false ((Nat.cast P.B.b : ℝ));
      let w91 := @Rules.L false ((Nat.cast P.B.b : ℝ) ^ 101);
      let w93 := @Rules.Scale.K false 2 1;
      let w94 := @Rules.Scale.K false 8 1;
      let w95 := @Rules.L false ((Nat.cast (card P.deck.H) : ℝ));
      let w96 := @Rules.L false w95;
      let w97 := @Rules.L false (8 * log (Nat.cast (card P.deck.H) : ℝ));
      let w99 := @Rules.L false ((Nat.cast P.B.n : ℝ));
      let w110 := @Rules.L false 2;
      let w111 := @Rules.L false w69;
      let w112 := @Rules.L false ((Nat.cast P.cost : ℝ));
      let w131 := stack w71 (stack w72 (stack 1000 (stack w85 (stack w86 (stack w91 (stack w93 (stack w94 (stack
          w96 (stack w97 (stack (@Rules.L false w99) (stack w110 (stack w111 (stack w112 (stack 1
          (@Pack.Slots.nil 190381200)))))))))))))));
      let w232 := step (start w131);
      let w234 := step (step w232);
      let w236 := step (step w234);
      let w238 := step (step w236);
      let w240 := step (step w238);
      let w247 := @Rules.L false 1;
      let w258 := @strongchainWS @RealTerm.zero ((Nat.cast 0 : ℝ)) ((Nat.cast P.B.n : ℝ)) (@RealTerm.eqGe
          ((Nat.cast 0 : ℝ)) @RealTerm.zero (@Rules.Scale.zeroLinear ((Nat.cast 0 : ℝ)) 1 false 1
          (@Rules.Scale.nat 0))) ((@strongAsymnatLt 0 P.B.n (pop P)).1);
      let w260 := @strongRulesone_rule;
      let w262 := @chainWW @RealTerm.zero w247 w99 (@RealTerm.eqGe w247 @RealTerm.zero (@Rules.log_one_rule
          false)) (@strongliftLe false 1 ((Nat.cast P.B.n : ℝ)) ((@strongRulesnat_rules P.B.n).2 w258) w260);
      let w268 := stack w86 (stack w91 (@Pack.Slots.nil 408));
      let w279 := Pack.Env.mk 408 (Pack.up 408 (Pack.up 408 1)) w268;
      let w282 := step (start w268);
      let w293 := stack 1000 (stack 1 (@Pack.Slots.nil 4004));
      let w304 := Pack.Env.mk 4004 (Pack.up 4004 (Pack.up 4004 1)) w293;
      let w309 := step (start w293);
      let w313 := @RealTerm.scale 1000 1;
      let w318 := @Rules.Scale.linear 1000 1 false 1000 0 (@Rules.Scale.nat 1000);
      let w322 := @strongRulesexp_false 1000;
      let w324 := @RealTerm.eqGe w85 1000 w322.2;
      let w328 := @strongliftLe false (rexp 1000) ((Nat.cast P.B.b : ℝ)) P.large w322.1;
      let w329 := @strongchainSW @RealTerm.zero w85 w86 (@strongchainSW @RealTerm.zero 1000 w85 (strongEndLT
          (Pack.zeroP w304) (minusW (start w293)) 0 (sumW (mulW 999 (strongTest (Pack.zeroM w304) (plusW w309)
          w260)) (testRev (sM 1000 (minusW w309)) (plusW (start w293)) w318)) rfl) w324) w328;
      let w339 := (((@strongRulesnpowLit false ((Nat.cast P.B.b : ℝ)) 101 rfl).2).2).1;
      let w348 := step (step w240);
      let w350 := step (step w348);
      let w352 := plusW (step w350);
      let w362 := @strongRuleslog_two_false.2;
      let w365 := plusW (step w234);
      let w380 := (@strongRulesnpowLit false ((Nat.cast P.B.b : ℝ)) 2000 rfl).2;
      let w395 := @Rules.Scale.Kpower false 8 3 2 rfl;
      let w403 := @Rules.Scale.K2 false;
      let w413 := @strongAsymrealNLe (8 * log (Nat.cast (card P.deck.H) : ℝ)) ((Nat.cast P.B.b : ℝ) ^ 2000)
          hyp0;
      let w414 := @strongchainSW @RealTerm.zero (rexp 1000) ((Nat.cast P.B.b : ℝ)) w322.1 P.large;
      let w416 := @strongliftLt false ((Nat.cast P.B.b : ℝ) ^ 2000) (8 * log (Nat.cast (card P.deck.H) : ℝ))
          w413 (w380.1 w414);
      let w425 := @Rules.Scale.left 8 (log (Nat.cast (card P.deck.H) : ℝ)) false 8 1 (@Rules.Scale.nat 8);
      let w432 := stack w95 (stack (8 * log (Nat.cast (card P.deck.H) : ℝ)) (@Pack.Slots.nil 36));
      let w441 := Pack.Env.mk 36 (Pack.up 36 (Pack.up 36 1)) w432;
      let w446 := step (start w432);
      let w460 := strongEndLT (Pack.zeroP w441) (minusW (start w432)) 7 (sumW (strongTest (Pack.zeroM w441)
          (plusW w446) (@strongchainWS @RealTerm.zero ((Nat.cast P.B.b : ℝ) ^ 2000) (8 * log (Nat.cast (card
          P.deck.H) : ℝ)) ((@strongRulespowEvenRules ((Nat.cast P.B.b : ℝ)) 2000 (@Rules.powEven 1000)).1)
          w413)) (testEq (minusW w446) (sP 8 (plusW (start w432))) (@Rules.Scale.linear (8 * log (Nat.cast (card
          P.deck.H) : ℝ)) (log (Nat.cast (card P.deck.H) : ℝ)) false 8 0 w425))) rfl;
      let w461 := (@strongRulesScalelift false (8 * log (Nat.cast (card P.deck.H) : ℝ)) (log (Nat.cast (card
          P.deck.H) : ℝ)) false 8 1 w425 rfl).1 w460;
      let w473 := ((@strongRulespow_rules false ((Nat.cast (P.B.n * P.A) : ℝ)) P.cost).2).2;
      let w481 := stack ((Nat.cast (P.B.n * P.A) : ℝ) ^ P.cost) (stack 1 (@Pack.Slots.nil 171797137040867348));
      let w497 := step (start w481);
      let w519 := stack 1 (@Pack.Slots.nil 171797137040867368);
      let w538 := start (stack ((Nat.cast ((P.B.n * P.A) ^ P.cost) : ℝ)) (stack ((Nat.cast (P.B.n * P.A) : ℝ) ^
          P.cost) w519));
      let w540 := step (step w538);
      let w559 := start (stack ((Nat.cast ((P.B.n * P.A) ^ P.cost) : ℝ)) (stack ((Nat.cast (card P.deck.H) : ℝ))
          w519));
      let w561 := step (step w559);
      let w603 := start (stack w95 (stack ((Nat.cast (card P.deck.H) : ℝ)) (stack 1 (@Pack.Slots.nil
          171797137063149588))));
      let w605 := step (step w603);
      let w647 := start (stack w96 (stack w95 (stack 1 (@Pack.Slots.nil 5242877116456))));
      let w649 := step (step w647);
      let w694 := start (stack w94 (stack w96 (stack w97 (stack 1 (@Pack.Slots.nil 80000120)))));
      let w696 := step (step w694);
      let w698 := plusW (step w696);
      let w733 := start (stack w93 (stack w94 (stack 1 (@Pack.Slots.nil 244))));
      let w737 := step (step w733);
      let w769 := start (stack w93 (stack w110 (stack 1 (@Pack.Slots.nil 108))));
      let w773 := step (step w769);
      let w797 := start (stack w110 (stack 1 (@Pack.Slots.nil 680)));
      let w854 := start (stack w72 (stack w86 (stack 1 (@Pack.Slots.nil 8008004))));
      let w856 := step (step w854);
      let w913 := @strongRuleslog_rules false ((Nat.cast (card P.deck.H) : ℝ));
      let w916 := (@strongRulesnat_rules (card P.deck.H)).1;
      let w931 := @Asym.natLe (card P.deck.H) ((P.B.n * P.A) ^ P.cost) P.works.card;
      let w939 := @Rules.nat_pow (P.B.n * P.A) P.cost;
      let w952 := @strongliftLe false ((Nat.cast P.cost : ℝ)) ((Nat.cast P.B.b : ℝ)) (@Asym.natLe P.cost P.B.b
          P.cost_le) (@strongRealTermnotLe ((Nat.cast P.cost : ℝ)) @RealTerm.zero (@strongrevEq (@RealTerm.le
          ((Nat.cast P.cost : ℝ)) @RealTerm.zero) ((Nat.cast (P.B.n * P.A) : ℝ) ^ P.cost) 1 w473.2.1
          (strongEndLT (plusW w497) (minusW (start w481)) 4 (sumW (strongTest (sM 42949284260216832 (minusW
          w497)) (sP 5 (plusW (start w481))) (strongEndLT (sP 42949284260216832 (plusW w540)) (sM 5 (minusW
          (step w538))) 0 (sumW (strongTest (sM 42949284260216832 (minusW w540)) (sP 5 (plusW w538))
          (strongEndLT (sP 42949284260216832 (plusW w561)) (sM 5 (minusW w559)) 0 (sumW (strongTest (sM
          42949284260216832 (minusW w561)) (sP 5 (plusW (step w559))) (strongEndLT (sP 42949284260216832 (plusW
          w605)) (sM 5 (minusW (step w603))) 0 (sumW (mulW 65535 (strongTest (sM 655354068992 (minusW w605)) (sP
          5 (plusW w603)) (strongEndLT (sP 655354068992 (plusW w649)) (sM 5 (minusW (step w647))) 1 (sumW (mulW
          65535 (strongTest (sM 19999979 (minusW w649)) (sP 10 (plusW w647)) (strongEndLT (sP 19999979 w698) (sM
          10 (minusW (step w694))) 0 (sumW (strongTest (sM 10 (minusW w694)) (sP 21 w698) (strongEndLT (sP 10
          (plusW (step w733))) (sM 21 (minusW w737)) 0 (sumW (mulW 2 (strongTest (sM 10 (minusW w733)) (sP 7
          (plusW w737)) (strongEndLT (sP 10 (plusW w769)) (sM 7 (minusW w773)) 0 (sumW (strongTest (sM 10
          (minusW (step w769))) (sP 7 (plusW w773)) (strongEndLT (sP 10 (plusW w797)) (sM 7 (minusW (step
          w797))) 9 (strongTest (sM 100 (minusW w797)) (sP 70 (plusW (step w797))) w362) rfl)) (mulW 9 (testEq
          (minusW w769) (plusW (step w769)) w403))) rfl))) (mulW 9 (testEq (minusW (step w733)) (sP 3 (plusW
          w733)) w395))) rfl)) (sumW (mulW 9 (strongTest (sM 2000000 (minusW (step w696))) (plusW w696)
          (@strongchainWS (@RealTerm.scale 2000000 1) w72 w97 (endLE (sP 2000000 (plusW w856)) (minusW w854) 0
          (sumW (mulW 1999 (testLE (sM 1000 (minusW w856)) (plusW (step w854)) (@chainWW w313 w85 w86 (@chainWW
          w313 1000 w85 (@RealTerm.eqGe 1000 w313 w318) w324) w328))) (testRev (sM 2000 (minusW (step w854)))
          (plusW w854) w380.2.1)) rfl) w416))) (mulW 9 (testEq (minusW w696) (aP (plusW (step w694)) (plusW
          w694)) w461)))) rfl))) (mulW 9 (strongTest (sM 65536 (minusW w647)) (aP (plusW (step w647)) (sP
          1048576 (plusW w649))) (((@strongRuleslog_rules false w95).2).1 (@strongRealTermweaken @RealTerm.zero
          w95 w460))))) rfl))) (mulW 4 (strongTest (sM 65536 (minusW w603)) (aP (plusW (step w603)) (sP 1048576
          (plusW w605))) (w913.2.1 w916)))) rfl)) (mulW 4 (testLE (minusW (step w559)) (plusW w559) w931)))
          rfl)) (mulW 4 (testEq (minusW w538) (plusW (step w538)) w939))) rfl)) (mulW 42949284260216826
          (strongTest (Pack.zeroM (Pack.Env.mk 171797137040867348 (Pack.up 171797137040867348 (Pack.up
          171797137040867348 1)) w481)) (plusW w497) w260))) rfl)));
      let w971 := @Rules.L false ((Nat.cast (P.B.n * P.A) : ℝ) ^ P.cost);
      let w972 := @Rules.L false ((Nat.cast ((P.B.n * P.A) ^ P.cost) : ℝ));
      let w973 := @RealTerm.le ((Nat.cast (card P.deck.H) : ℝ)) @RealTerm.zero;
      let w980 := @strongliftLe false ((Nat.cast (card P.deck.H) : ℝ)) ((Nat.cast ((P.B.n * P.A) ^ P.cost) : ℝ))
          w931 (@strongRealTermnotLe ((Nat.cast (card P.deck.H) : ℝ)) @RealTerm.zero (@strongrevEq w973 w95
          @RealTerm.zero (@skipGuard w973 (@RealTerm.le @RealTerm.zero ((Nat.cast (card P.deck.H) : ℝ)))
          (@RealTerm.eq w95 @RealTerm.zero) w913.1 w916) w460));
      let w982 := @Rules.compareEq false ((Nat.cast ((P.B.n * P.A) ^ P.cost) : ℝ)) ((Nat.cast (P.B.n * P.A) : ℝ)
          ^ P.cost) w939;
      let w988 := (((((((((((@strongRulesmul_rules false ((Nat.cast P.cost : ℝ))
          w69).2).2).2).2).2).2).2).2).2).2).1 (@strongchainSW @RealTerm.zero w971 ((Nat.cast P.cost : ℝ) *
          Rules.L false (Nat.cast (P.B.n * P.A) : ℝ)) (@strongchainSW @RealTerm.zero w972 w971 (@strongchainSW
          @RealTerm.zero w95 w972 w460 w980) (@RealTerm.eqLe w972 w971 w982)) (@RealTerm.eqLe w971 ((Nat.cast
          P.cost : ℝ) * Rules.L false (Nat.cast (P.B.n * P.A) : ℝ)) w473.1));
      let w1017 := start (stack ((Nat.cast P.cost : ℝ) * Rules.L false (Nat.cast (P.B.n * P.A) : ℝ)) (stack w971
          (stack w95 (stack w972 (@Pack.Slots.nil 16)))));
      let w1019 := step (step w1017);
      let w1036 := @strongRulescompareLe false false false 0 0 w95 ((Nat.cast P.cost : ℝ) * Rules.L false
          (Nat.cast (P.B.n * P.A) : ℝ)) w460 (endLE (plusW w1019) (minusW w1017) 0 (sumW (testEq (minusW (step
          w1019)) (plusW (step w1017)) w982) (sumW (testEq (minusW (step w1017)) (plusW w1017) w473.1) (testLE
          (minusW w1019) (plusW (step w1019)) w980))) rfl);
      let w1047 := @Rules.L false ((Nat.cast P.B.n : ℝ) * (Nat.cast P.A : ℝ));
      let w1052 := @Rules.L false ((Nat.cast P.A : ℝ));
      let w1056 := stack w99 (stack w1052 (stack w1047 (@Pack.Slots.nil 12)));
      let w1069 := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 (Pack.up 12 1))) w1056;
      let w1072 := step (start w1056);
      let w1075 := Pack.zeroM w1069;
      let w1084 := @Rules.L false ((Nat.cast (P.B.b ^ 5000) : ℝ));
      let w1086 := @Rules.L false ((Nat.cast P.B.b : ℝ) ^ 5000);
      let w1092 := stack w1086 (stack w86 (@Pack.Slots.nil 20004));
      let w1104 := Pack.Env.mk 20004 (Pack.up 20004 (Pack.up 20004 1)) w1092;
      let w1109 := step (start w1092);
      let w1118 := (@strongRulesnpowLit false ((Nat.cast P.B.b : ℝ)) 5000 rfl).2;
      let w1124 := @Rules.nat_pow P.B.b 5000;
      let w1125 := @Rules.compareEq false ((Nat.cast (P.B.b ^ 5000) : ℝ)) ((Nat.cast P.B.b : ℝ) ^ 5000) w1124;
      let w1129 := @Asym.natEq P.A (P.B.b ^ 5000) P.Aeq;
      let w1130 := @Rules.compareEq false ((Nat.cast P.A : ℝ)) ((Nat.cast (P.B.b ^ 5000) : ℝ)) w1129;
      let w1139 := @strongRulesmul_rules false ((Nat.cast P.B.n : ℝ)) ((Nat.cast P.A : ℝ));
      let w1156 := w1139.2.2.2.2.2.2.2.2.2.2.1 (w1139.1 w258 (@strongchainSW @RealTerm.zero ((Nat.cast (P.B.b ^
          5000) : ℝ)) ((Nat.cast P.A : ℝ)) (@strongchainSW @RealTerm.zero ((Nat.cast P.B.b : ℝ) ^ 5000)
          ((Nat.cast (P.B.b ^ 5000) : ℝ)) (w1118.1 w414) (@RealTerm.eqGe ((Nat.cast (P.B.b ^ 5000) : ℝ))
          ((Nat.cast P.B.b : ℝ) ^ 5000) w1124)) (@RealTerm.eqGe ((Nat.cast P.A : ℝ)) ((Nat.cast (P.B.b ^ 5000) :
          ℝ)) w1129)));
      let w1162 := @Rules.compareEq false ((Nat.cast (P.B.n * P.A) : ℝ)) ((Nat.cast P.B.n : ℝ) * (Nat.cast P.A :
          ℝ)) (@Rules.nat_mul P.B.n P.A);
      let w1164 := @strongchainSW @RealTerm.zero w1047 w69 (strongEndLT (Pack.zeroP w1069) (minusW (step w1072))
          0 (sumW (testLE w1075 (plusW (start w1056)) w262) (sumW (strongTest w1075 (plusW w1072)
          (@strongchainSW @RealTerm.zero w1084 w1052 (@strongchainSW @RealTerm.zero w1086 w1084 (strongEndLT
          (Pack.zeroP w1104) (minusW (start w1092)) 0 (sumW (mulW 4999 (strongTest (Pack.zeroM w1104) (plusW
          w1109) w329)) (testRev (sM 5000 (minusW w1109)) (plusW (start w1092)) w1118.2.1)) rfl) (@RealTerm.eqGe
          w1084 w1086 w1125)) (@RealTerm.eqGe w1052 w1084 w1130))) (testRev (aM (minusW (start w1056)) (minusW
          w1072)) (plusW (step w1072)) w1156))) rfl) (@RealTerm.eqGe w69 w1047 w1162);
      let w1204 := stack w71 (stack w69 (stack w1086 (stack w72 (stack 1000 (stack w85 (stack w86 (stack w93
          (stack w94 (stack w96 (stack w97 (stack w99 (stack w1084 (stack w1052 (stack w110 (stack w1047 (stack
          w111 (stack 1 (stack w112 (@Pack.Slots.nil 13139038090800)))))))))))))))))));
      let w1326 := step (start w1204);
      let w1330 := step (step w1326);
      let w1332 := step (step w1330);
      let w1334 := step (step w1332);
      let w1336 := step (step w1334);
      let w1338 := step (step w1336);
      let w1342 := plusW (step w1332);
      let w1347 := step (step w1338);
      let w1349 := step (step w1347);
      let w1351 := step (step w1349);
      endW (sumW (sumW (sumW (sumW (mulW 24 (testLE (minusW (step w240)) (plusW w236) (@Rules.weak_le false w99
          ((Nat.cast P.B.b : ℝ) ^ 101) P.valid.n_high w262 (@strongRealTermweaken @RealTerm.zero w91
          (strongEndLT (Pack.zeroP w279) (minusW w282) 0 (sumW (mulW 100 (strongTest (Pack.zeroM w279) (plusW
          (start w268)) w329)) (testRev (sM 101 (minusW (start w268))) (plusW w282) w339)) rfl))))) (mulW
          47449929 (strongTest (Pack.zeroM (Pack.Env.mk 190381200 (Pack.up 190381200 (Pack.up 190381200 (Pack.up
          190381200 (Pack.up 190381200 (Pack.up 190381200 (Pack.up 190381200 (Pack.up 190381200 (Pack.up
          190381200 (Pack.up 190381200 (Pack.up 190381200 (Pack.up 190381200 (Pack.up 190381200 (Pack.up
          190381200 (Pack.up 190381200 (Pack.up 190381200 1))))))))))))))) w131)) w352 w260))) (sumW (strongTest
          (sM 100 (minusW w348)) (sP 70 w352) w362) (mulW 24 (testEq (minusW w236) (sP 101 w365) w339)))) (sumW
          (sumW (mulW 47449 (testRev (minusW (step w232)) (plusW w234) w322.2)) (mulW 24 (testRev (sM 2000
          (minusW (step w234))) (plusW w232) w380.2.1))) (sumW (mulW 47449 (testRev (sM 1000 (minusW (step
          w350))) (plusW (step w232)) w318)) (mulW 24 (testEq (minusW w238) (sP 3 (plusW (step w236))) w395)))))
          (sumW (sumW (sumW (mulW 74 (testEq (minusW (step w236)) (plusW w348) w403)) (mulW 47449 (testLE
          (minusW w234) w365 w328))) (sumW (mulW 24 (strongTest (minusW w232) (plusW w240) w416)) (mulW 24
          (testEq (minusW w240) (aP (plusW (step w238)) (plusW w238)) w461)))) (sumW (sumW (mulW 24 (testLE
          (minusW w350) w365 w952)) (mulW 24 (testEq (minusW (start w131)) (aP (plusW w350) (plusW (step w348)))
          w988))) (sumW (mulW 24 (testLE (minusW (step w238)) (plusW (start w131)) w1036)) (mulW 24 (testLE
          (minusW (step w348)) (aP (plusW (step w240)) (sP 1 (plusW w348))) (@strongRulescompareLe false false
          false 0 1 w69 w99 w1164 (endLE (plusW w1326) (sM 2 (minusW w1338)) 24 (sumW (sumW (sumW (sumW (mulW
          3274911599 (testLE (minusW w1332) w1342 w328)) (mulW 3274881944959 (strongTest (Pack.zeroM
          (Pack.Env.mk 13139038090800 (Pack.up 13139038090800 (Pack.up 13139038090800 (Pack.up 13139038090800
          (Pack.up 13139038090800 (Pack.up 13139038090800 (Pack.up 13139038090800 (Pack.up 13139038090800
          (Pack.up 13139038090800 (Pack.up 13139038090800 (Pack.up 13139038090800 (Pack.up 13139038090800
          (Pack.up 13139038090800 (Pack.up 13139038090800 (Pack.up 13139038090800 (Pack.up 13139038090800
          (Pack.up 13139038090800 (Pack.up 13139038090800 (Pack.up 13139038090800 (Pack.up 13139038090800
          1))))))))))))))))))) w1204)) (plusW w1351) w260))) (sumW (mulW 49151 (strongTest (sM 100 (minusW (step
          w1347))) (sP 70 (plusW w1351)) w362)) (mulW 49 (testEq (minusW w1347) (plusW (step w1338)) w1130))))
          (sumW (sumW (mulW 49 (testEq (minusW (step w1338)) (plusW (step w1326)) w1125)) (mulW 3274911599
          (testRev (minusW (step w1330)) (plusW w1332) w322.2))) (sumW (mulW 1638399 (testRev (sM 2000 (minusW
          (step w1332))) (plusW w1330) w380.2.1)) (sumW (mulW 49 (testEq (minusW (step w1326)) (sP 5000 w1342)
          w1118.2.1)) (mulW 3274911599 (testRev (sM 1000 (minusW w1351)) (plusW (step w1330)) w318)))))) (sumW
          (sumW (sumW (mulW 49 (testEq (minusW w1326) (plusW w1349) w1162)) (mulW 1638399 (testEq (minusW (step
          w1334)) (sP 3 (plusW w1334)) w395))) (sumW (mulW 4915199 (testEq (minusW w1334) (plusW (step w1347))
          w403)) (sumW (mulW 1638399 (strongTest (minusW w1330) (plusW (step w1336)) w416)) (mulW 1638399
          (testEq (minusW (step w1336)) (aP (plusW w1336) (plusW (step w1334))) w461))))) (sumW (sumW (mulW 49
          (testEq (minusW w1349) (aP (plusW w1338) (plusW w1347)) w1156)) (mulW 1638399 (testLE (minusW (step
          w1351)) w1342 w952))) (sumW (mulW 1638399 (testEq (minusW (start w1204)) (aP (plusW (step w1351))
          (plusW (step w1349))) w988)) (sumW (mulW 24 (strongTest (sM 65536 (minusW (step w1349))) (aP (plusW
          w1326) (sP 1048576 (plusW w1351))) (((@strongRuleslog_rules false w69).2).1 (@strongRealTermweaken
          @RealTerm.zero w69 w1164)))) (mulW 1638399 (testLE (minusW w1336) (plusW (start w1204)) w1036)))))))
          rfl)))))))) rfl))

/-! ### Cost of drive representation -/

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 16000 in
set_option synthInstance.maxSize 1024 in
lemma rep_lower : (P.B.b : ℝ) ^ 105 ≤ log P.repCost := by
  exact (Classical.byContradiction (fun hyp0 =>
      let w45 := @Rules.L false ((Nat.cast P.B.b : ℝ) ^ 100);
      let w46 := @Rules.L false ((Nat.cast (P.B.n ^ P.B.b ^ 5) : ℝ));
      let w47 := @Rules.L false w46;
      let w49 := @Rules.L false ((Nat.cast P.B.b : ℝ) ^ 5);
      let w51 := @Rules.L false ((Nat.cast P.B.n : ℝ));
      let w52 := @Rules.L false w51;
      let w54 := @Rules.L false ((Nat.cast (P.B.b ^ 5) : ℝ));
      let w58 := @Rules.L false ((Nat.cast (P.B.b ^ 5) : ℝ) * Rules.L false (Nat.cast P.B.n : ℝ));
      let w60 := @Rules.L false ((Nat.cast P.B.b : ℝ));
      let w107 := start (stack w45 (stack w47 (stack w49 (stack w52 (stack w54 (stack w58 (stack (@Rules.L false
          ((Nat.cast P.B.b : ℝ) ^ 105)) (stack w60 (@Pack.Slots.nil 448)))))))));
      let w110 := step (step w107);
      let w112 := step (step w110);
      let w114 := step (step w112);
      let w126 := stack w46 (stack 1 (@Pack.Slots.nil 27520925700));
      let w141 := Pack.Env.mk 27520925700 (Pack.up 27520925700 (Pack.up 27520925700 1)) w126;
      let w148 := step (start w126);
      let w181 := start (stack w47 (stack w46 (stack 1 (@Pack.Slots.nil 27525382148))));
      let w183 := step (step w181);
      let w221 := start (stack w52 (stack w54 (stack w58 (stack 1 (@Pack.Slots.nil 420012)))));
      let w223 := step (step w221);
      let w229 := minusW (step w223);
      let w257 := start (stack w49 (stack w60 (stack 1 (@Pack.Slots.nil 20024))));
      let w259 := step (step w257);
      let w263 := @RealTerm.scale 1000 1;
      let w278 := @Rules.L false (rexp 1000);
      let w282 := @strongRulesexp_false 1000;
      let w289 := @chainWW w263 w278 w60 (@chainWW w263 1000 w278 (@RealTerm.eqGe 1000 w263 (@Rules.Scale.linear
          1000 1 false 1000 0 (@Rules.Scale.nat 1000))) (@RealTerm.eqGe w278 1000 w282.2)) (@strongliftLe false
          (rexp 1000) ((Nat.cast P.B.b : ℝ)) P.large w282.1);
      let w297 := (@strongRulesnpowLit false ((Nat.cast P.B.b : ℝ)) 5 rfl).2;
      let w303 := @Rules.nat_pow P.B.b 5;
      let w304 := @Rules.compareEq false ((Nat.cast (P.B.b ^ 5) : ℝ)) ((Nat.cast P.B.b : ℝ) ^ 5) w303;
      let w335 := start (stack w45 (stack w60 (stack 1 (@Pack.Slots.nil 400404))));
      let w337 := step (step w335);
      let w351 := (@strongRulesnpowLit false ((Nat.cast P.B.b : ℝ)) 100 rfl).2;
      let w359 := @strongchainSW @RealTerm.zero (rexp 1000) ((Nat.cast P.B.b : ℝ)) w282.1 P.large;
      let w361 := @strongliftLe false ((Nat.cast P.B.b : ℝ) ^ 100) w51 P.valid.n_low (w351.1 w359);
      let w369 := @strongRulesmul_rules false ((Nat.cast (P.B.b ^ 5) : ℝ)) w51;
      let w385 := w369.2.2.2.2.2.2.2.2.2.2.1 (w369.1 (@strongchainSW @RealTerm.zero ((Nat.cast P.B.b : ℝ) ^ 5)
          ((Nat.cast (P.B.b ^ 5) : ℝ)) (w297.1 w359) (@RealTerm.eqGe ((Nat.cast (P.B.b ^ 5) : ℝ)) ((Nat.cast
          P.B.b : ℝ) ^ 5) w303)) (@strongchainSW @RealTerm.zero ((Nat.cast P.B.b : ℝ) ^ 100) w51 (w351.1 w359)
          P.valid.n_low));
      let w391 := @Rules.L false ((Nat.cast P.B.n : ℝ) ^ P.B.b ^ 5);
      let w393 := @Rules.compareEq false ((Nat.cast (P.B.n ^ P.B.b ^ 5) : ℝ)) ((Nat.cast P.B.n : ℝ) ^ P.B.b ^ 5)
          (@Rules.nat_pow P.B.n (P.B.b ^ 5));
      let w399 := (((@strongRulespow_rules false ((Nat.cast P.B.n : ℝ)) (P.B.b ^ 5)).2).2).1;
      let w401 := @Rules.compareEq false w46 ((Nat.cast (P.B.b ^ 5) : ℝ) * Rules.L false (Nat.cast P.B.n : ℝ))
          (@eqComp w46 w391 ((Nat.cast (P.B.b ^ 5) : ℝ) * Rules.L false (Nat.cast P.B.n : ℝ)) (@eqFlip w391 w46
          (@eqFlip w46 w391 w393)) w399);
      let w443 := minusW (step w114);
      endW (sumW (sumW (sumW (strongTest (minusW (step w107)) (plusW w114) (@strongliftLt false w46 ((Nat.cast
          P.B.b : ℝ) ^ 105) (@strongAsymrealNLe ((Nat.cast P.B.b : ℝ) ^ 105) (log (Nat.cast (P.B.n ^ P.B.b ^ 5)
          : ℝ)) hyp0) (strongEndLT (Pack.zeroP w141) (minusW (start w126)) 0 (sumW (strongTest (sM 6880231424
          (minusW w148)) (plusW (start w126)) (strongEndLT (sP 6880231424 (plusW w183)) (minusW (step w181)) 0
          (sumW (mulW 65535 (testLE (sM 105000 (minusW w183)) (plusW w181) (@chainWW (@RealTerm.scale 105000 1)
          w58 w47 (endLE (sP 105000 (plusW (step w223))) (minusW w223) 0 (sumW (testLE (sM 5000 w229) (plusW
          (step w221)) (@chainWW (@RealTerm.scale 5000 1) w49 w54 (endLE (sP 5000 (plusW w259)) (minusW w257) 0
          (sumW (mulW 4 (testLE (sM 1000 (minusW w259)) (plusW (step w257)) w289)) (testRev (sM 5 (minusW (step
          w257))) (plusW w257) w297.2.1)) rfl) (@RealTerm.eqGe w54 w49 w304))) (sumW (testLE (sM 100000 w229)
          (plusW w221) (@chainWW (@RealTerm.scale 100000 1) w45 w52 (endLE (sP 100000 (plusW w337)) (minusW
          w335) 0 (sumW (mulW 99 (testLE (sM 1000 (minusW w337)) (plusW (step w335)) w289)) (testRev (sM 100
          (minusW (step w335))) (plusW w335) w351.2.1)) rfl) w361)) (testRev (aM (minusW (step w221)) (minusW
          w221)) (plusW w223) w385))) rfl) (@RealTerm.eqGe w47 w58 w401)))) (strongTest (sM 65536 (minusW w181))
          (aP (plusW (step w181)) (sP 1048576 (plusW w183))) (((@strongRuleslog_rules false w46).2).1 (@chainWW
          @RealTerm.zero w391 w46 (@chainWW @RealTerm.zero ((Nat.cast (P.B.b ^ 5) : ℝ) * Rules.L false (Nat.cast
          P.B.n : ℝ)) w391 (w369.2.2.2.2.1 ((@strongRulesnat_rules (P.B.b ^ 5)).1) (@chainWW @RealTerm.zero
          ((Nat.cast P.B.b : ℝ) ^ 100) w51 ((@strongRulespowEvenRules ((Nat.cast P.B.b : ℝ)) 100 (@Rules.powEven
          50)).1) P.valid.n_low)) (@RealTerm.eqGe w391 ((Nat.cast (P.B.b ^ 5) : ℝ) * Rules.L false (Nat.cast
          P.B.n : ℝ)) w399)) (@RealTerm.eqGe w46 w391 w393))))) rfl)) (mulW 6880231423 (strongTest (Pack.zeroM
          w141) (plusW w148) @strongRulesone_rule))) rfl))) (testRev (sM 100 w443) (plusW w107) w351.2.1)) (sumW
          (testEq (minusW w114) (sP 105 (plusW (step w114))) ((((@strongRulesnpowLit false ((Nat.cast P.B.b :
          ℝ)) 105 rfl).2).2).1)) (testRev (minusW (step w112)) (plusW (step w107)) w401))) (sumW (sumW (testRev
          (minusW w110) (plusW w112) w304) (testRev (sM 5 w443) (plusW w110) w297.2.1)) (sumW (testLE (minusW
          w107) (plusW (step w110)) w361) (testRev (aM (minusW w112) (minusW (step w110))) (plusW (step w112))
          w385)))) rfl))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 16000 in
set_option synthInstance.maxSize 1024 in
lemma rep_upper : log P.repCost ≤ (P.B.b : ℝ) ^ 107 := by
  exact (Classical.byContradiction (fun hyp0 =>
      let w60 := @Rules.L false ((Nat.cast (P.B.n ^ P.B.b ^ 5) : ℝ));
      let w67 := @Rules.L false ((Nat.cast P.B.n : ℝ));
      let w91 := stack (@Rules.L false ((Nat.cast P.B.b : ℝ) ^ 101)) (stack 1000 (stack (@Rules.L false w60)
          (stack (@Rules.L false (rexp 1000)) (stack (@Rules.L false ((Nat.cast P.B.b : ℝ) ^ 5)) (stack
          (@Rules.L false w67) (stack (@Rules.L false ((Nat.cast (P.B.b ^ 5) : ℝ))) (stack (@Rules.L false
          ((Nat.cast (P.B.b ^ 5) : ℝ) * Rules.L false (Nat.cast P.B.n : ℝ))) (stack (@Rules.L false ((Nat.cast
          P.B.b : ℝ) ^ 107)) (stack 1 (stack (@Rules.L false ((Nat.cast P.B.b : ℝ))) (@Pack.Slots.nil
          4464)))))))))));
      let w148 := step (start w91);
      let w150 := step (step w148);
      let w152 := step (step w150);
      let w164 := (((((@strongRulesmul_rules false ((Nat.cast (P.B.b ^ 5) : ℝ)) w67).2).2).2).2).2;
      let w169 := @Rules.L false ((Nat.cast P.B.n : ℝ) ^ P.B.b ^ 5);
      let w172 := @strongRulesnpowLit false ((Nat.cast P.B.b : ℝ)) 107 rfl;
      let w177 := @strongAsymrealNLe (log (Nat.cast (P.B.n ^ P.B.b ^ 5) : ℝ)) ((Nat.cast P.B.b : ℝ) ^ 107) hyp0;
      let w180 := @Rules.compareEq false ((Nat.cast (P.B.n ^ P.B.b ^ 5) : ℝ)) ((Nat.cast P.B.n : ℝ) ^ P.B.b ^ 5)
          (@Rules.nat_pow P.B.n (P.B.b ^ 5));
      let w186 := (((@strongRulespow_rules false ((Nat.cast P.B.n : ℝ)) (P.B.b ^ 5)).2).2).1;
      let w188 := @strongchainSW @RealTerm.zero w169 ((Nat.cast (P.B.b ^ 5) : ℝ) * Rules.L false (Nat.cast P.B.n
          : ℝ)) (@strongchainSW @RealTerm.zero w60 w169 (@strongchainWS @RealTerm.zero ((Nat.cast P.B.b : ℝ) ^
          107) w60 (w172.1 ((@strongRulesnat_rules P.B.b).1)) w177) (@RealTerm.eqLe w60 w169 w180))
          (@RealTerm.eqLe w169 ((Nat.cast (P.B.b ^ 5) : ℝ) * Rules.L false (Nat.cast P.B.n : ℝ)) w186);
      let w195 := step (step w152);
      let w197 := step (step w195);
      let w204 := @strongRulesexp_false 1000;
      let w212 := plusW (step w197);
      endW (sumW (sumW (sumW (testLE (minusW w152) (plusW (start w91)) (@strongliftLe false w67 ((Nat.cast P.B.b
          : ℝ) ^ 101) P.valid.n_high (@strongRealTermnotLe w67 @RealTerm.zero (@strongrevLe (@RealTerm.le w67
          @RealTerm.zero) ((Nat.cast (P.B.b ^ 5) : ℝ) * Rules.L false (Nat.cast P.B.n : ℝ)) @RealTerm.zero
          (w164.1 ((@strongRulesnat_rules (P.B.b ^ 5)).1)) w188)))) (sumW (mulW 999 (strongTest (Pack.zeroM
          (Pack.Env.mk 4464 (Pack.up 4464 (Pack.up 4464 (Pack.up 4464 (Pack.up 4464 (Pack.up 4464 (Pack.up 4464
          (Pack.up 4464 (Pack.up 4464 (Pack.up 4464 (Pack.up 4464 (Pack.up 4464 1))))))))))) w91)) (plusW w197)
          @strongRulesone_rule)) (testRev (minusW w148) (plusW w150) w204.2))) (sumW (testEq (minusW (start
          w91)) (sP 101 w212) ((((@strongRulesnpowLit false ((Nat.cast P.B.b : ℝ)) 101 rfl).2).2).1)) (sumW
          (testRev (sM 107 (minusW (step w197))) (plusW (step w195)) w172.2.2.1) (testRev (sM 1000 (minusW
          w197)) (plusW w148) (@Rules.Scale.linear 1000 1 false 1000 0 (@Rules.Scale.nat 1000)))))) (sumW (sumW
          (testEq (minusW (step w148)) (plusW w195) (@Rules.compareEq false w60 ((Nat.cast (P.B.b ^ 5) : ℝ) *
          Rules.L false (Nat.cast P.B.n : ℝ)) (@eqComp w60 w169 ((Nat.cast (P.B.b ^ 5) : ℝ) * Rules.L false
          (Nat.cast P.B.n : ℝ)) (@eqFlip w169 w60 (@eqFlip w60 w169 w180)) w186))) (sumW (testEq (minusW (step
          w152)) (plusW (step w150)) (@Rules.compareEq false ((Nat.cast (P.B.b ^ 5) : ℝ)) ((Nat.cast P.B.b : ℝ)
          ^ 5) (@Rules.nat_pow P.B.b 5))) (testEq (minusW (step w150)) (sP 5 w212) ((((@strongRulesnpowLit false
          ((Nat.cast P.B.b : ℝ)) 5 rfl).2).2).1)))) (sumW (testLE (minusW w150) w212 (@strongliftLe false (rexp
          1000) ((Nat.cast P.B.b : ℝ)) P.large w204.1)) (sumW (strongTest (minusW (step w195)) (plusW (step
          w148)) (@strongliftLt false ((Nat.cast P.B.b : ℝ) ^ 107) w60 w177 (w172.2.1 (@strongchainSW
          @RealTerm.zero (rexp 1000) ((Nat.cast P.B.b : ℝ)) w204.1 P.large)))) (testEq (minusW w195) (aP (plusW
          (step w152)) (plusW w152)) (w164.2.2.2.2.2.1 w188)))))) rfl))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 16000 in
set_option synthInstance.maxSize 1024 in
lemma rep_nat : 2 ≤ P.repCost := by
  exact (Classical.byContradiction (fun hyp0 =>
      let w28 := @Rules.L false ((Nat.cast P.B.b : ℝ) ^ 105);
      let w35 := stack w28 (stack ((Nat.cast P.B.b : ℝ) ^ 105) (stack 1 (@Pack.Slots.nil 1803903444451328)));
      let w74 := step (start w35);
      let w78 := plusW (step w74);
      let w85 := @Rules.L false ((Nat.cast P.repCost : ℝ));
      let w105 := start (stack w85 (stack ((Nat.cast P.B.b : ℝ) ^ 105) (stack 1 (@Pack.Slots.nil 4718596))));
      let w109 := step (step w105);
      let w142 := start (stack w85 (stack ((Nat.cast P.repCost : ℝ)) (stack 1 (@Pack.Slots.nil 4456456))));
      let w146 := step (step w142);
      let w178 := start (stack ((Nat.cast P.repCost : ℝ)) (stack 2 (stack 1 (@Pack.Slots.nil 16))));
      let w181 := step (step w178);
      let w235 := @Rules.L false ((Nat.cast P.B.b : ℝ));
      let w257 := start (stack w235 (stack w28 (stack 1 (@Pack.Slots.nil 420424))));
      let w259 := step (step w257);
      let w263 := @RealTerm.scale 1000 1;
      let w278 := @Rules.L false (rexp 1000);
      let w282 := @strongRulesexp_false 1000;
      let w296 := @strongRulesnpowLit false ((Nat.cast P.B.b : ℝ)) 105 rfl;
      endW (sumW (sumW (strongTest (sM 65536 (minusW w74)) (sP 1048577 w78) (strongEndLT (sP 65536 (plusW (step
          w105))) (sM 1048577 (minusW w109)) 0 (sumW (strongTest (sM 65536 (minusW w105)) (sP 1048577 (plusW
          w109)) (strongEndLT (sP 65536 (plusW w142)) (sM 1048577 (minusW w146)) 0 (sumW (testLE (minusW (step
          w142)) (plusW w146) (endLE (plusW w178) (minusW w181) 0 (sumW (testLE (minusW (step w178)) (sP 2
          (plusW w181)) (@RealTerm.eqLe 2 (@RealTerm.scale 2 1) (@Rules.Scale.linear 2 1 false 2 0
          (@Rules.Scale.nat 2)))) (testLE (aM (minusW w178) (minusW w181)) (plusW (step w178))
          ((@strongAsymnatNLe 2 P.repCost hyp0).2))) rfl)) (strongTest (sM 65536 (minusW w142)) (aP (plusW (step
          w142)) (sP 1048576 (plusW w146))) (((@strongRuleslog_rules false ((Nat.cast P.repCost : ℝ))).2).1
          ((@strongRulesnat_rules P.repCost).1)))) rfl)) (mulW 65535 (testLE (minusW (step w105)) (plusW w105)
          (rep_lower P)))) rfl)) (mulW 4294967295 (testLE (sM 105000 (minusW (step w74))) (plusW (start w35))
          (endLE (sP 105000 (plusW w259)) (minusW (step w257)) 0 (sumW (mulW 104 (testLE (sM 1000 (minusW w259))
          (plusW w257) (@chainWW w263 w278 w235 (@chainWW w263 1000 w278 (@RealTerm.eqGe 1000 w263
          (@Rules.Scale.linear 1000 1 false 1000 0 (@Rules.Scale.nat 1000))) (@RealTerm.eqGe w278 1000 w282.2))
          (@strongliftLe false (rexp 1000) ((Nat.cast P.B.b : ℝ)) P.large w282.1)))) (testRev (sM 105 (minusW
          w257)) (plusW (step w257)) w296.2.2.1)) rfl)))) (sumW (mulW 450902845554686 (strongTest (Pack.zeroM
          (Pack.Env.mk 1803903444451328 (Pack.up 1803903444451328 (Pack.up 1803903444451328 (Pack.up
          1803903444451328 1))) w35)) w78 @strongRulesone_rule)) (mulW 65535 (strongTest (sM 65536 (minusW
          (start w35))) (aP (plusW w74) (sP 1048576 w78)) (((@strongRuleslog_rules false ((Nat.cast P.B.b : ℝ) ^
          105)).2).1 (w296.1 ((@strongRulesnat_rules P.B.b).1))))))) rfl))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 16000 in
set_option synthInstance.maxSize 1024 in
lemma drive_bill (m : ℕ) :
    P.cost * m * log ((P.B.n : ℝ) * P.repCost * P.A) ≤ P.allowance m / 16 := by
  rw [allowance, price, div_eq_mul_inv, div_eq_mul_inv];
      exact (Classical.byContradiction (fun hyp0 =>
      let w80 := @Rules.L false ((Nat.cast P.B.n : ℝ) * (Nat.cast P.repCost : ℝ) * (Nat.cast P.A : ℝ));
      let w81 := @Rules.L false w80;
      let w82 := @Rules.L false ((Nat.cast P.cost : ℝ) * (Nat.cast m : ℝ));
      let w83 := @Rules.L false ((Nat.cast P.cost : ℝ) * (Nat.cast m : ℝ) * log ((Nat.cast P.B.n : ℝ) *
          (Nat.cast P.repCost : ℝ) * (Nat.cast P.A : ℝ)));
      let w85 := @Rules.Scale.K false 2 1;
      let w86 := @Rules.Scale.K false 16 1;
      let w99 := @Rules.L false (rexp 1000);
      let w100 := @Rules.Scale.K false 1 16;
      let w101 := @Rules.L false ((Nat.cast P.B.b : ℝ));
      let w105 := @Rules.L false ((Nat.cast P.B.b : ℝ) ^ 1200 * (Nat.cast m : ℝ) * ((Nat.cast P.B.b : ℝ) ^
          600)⁻¹ * 16⁻¹);
      let w110 := @Rules.L false ((Nat.cast P.B.b : ℝ) ^ 101);
      let w111 := @Rules.L false ((Nat.cast P.B.n : ℝ));
      let w113 := @Rules.L false ((Nat.cast P.B.b : ℝ) ^ 600);
      let w114 := @Rules.L false ((Nat.cast P.B.b : ℝ) ^ 1200);
      let w115 := @Rules.L false ((Nat.cast m : ℝ));
      let w116 := @Rules.L false ((Nat.cast P.cost : ℝ));
      let w118 := @Rules.L false (((Nat.cast P.B.b : ℝ) ^ 600)⁻¹);
      let w128 := @Rules.L false 2;
      let w129 := @Rules.L false ((Nat.cast P.B.b : ℝ) ^ 1200 * (Nat.cast m : ℝ));
      let w131 := @Rules.L false ((Nat.cast P.B.b : ℝ) ^ 1200 * (Nat.cast m : ℝ) * ((Nat.cast P.B.b : ℝ) ^
          600)⁻¹);
      let w156 := stack w81 (stack w82 (stack w83 (stack w85 (stack w86 (stack 1000 (stack w99 (stack w100
          (stack w101 (stack w105 (stack w110 (stack (@Rules.L false w111) (stack w113 (stack w114 (stack w115
          (stack w116 (stack w118 (stack w128 (stack w129 (stack w131 (stack 1 (@Pack.Slots.nil
          100044200)))))))))))))))))))));
      let w290 := step (start w156);
      let w292 := step (step w290);
      let w294 := step (step w292);
      let w297 := step (step w294);
      let w299 := plusW (step w297);
      let w301 := @strongRulesexp_false 1000;
      let w303 := @strongliftLe false (rexp 1000) ((Nat.cast P.B.b : ℝ)) P.large w301.1;
      let w308 := step (step w297);
      let w310 := step (step w308);
      let w312 := step (step w310);
      let w314 := step (step w312);
      let w316 := step (step w314);
      let w318 := step (step w316);
      let w320 := plusW (step w318);
      let w321 := @strongRulesone_rule;
      let w330 := @strongRuleslog_two_false;
      let w342 := (((@strongRulesnpowLit false ((Nat.cast P.B.b : ℝ)) 101 rfl).2).2).1;
      let w358 := @Rules.Scale.linear 1000 1 false 1000 0 (@Rules.Scale.nat 1000);
      let w365 := @strongRulesinv_rules false ((Nat.cast P.B.b : ℝ) ^ 600);
      let w375 := (@strongRulesnpowLit false ((Nat.cast P.B.b : ℝ)) 1200 rfl).2;
      let w384 := (@strongRulesnpowLit false ((Nat.cast P.B.b : ℝ)) 600 rfl).2;
      let w393 := @Rules.Scale.Kinv false 16;
      let w404 := @Rules.Scale.Kpower false 16 4 2 rfl;
      let w409 := @Rules.Scale.K2 false;
      let w423 := (((((@strongRulesmul_rules false ((Nat.cast P.cost : ℝ) * (Nat.cast m : ℝ)) (log ((Nat.cast
          P.B.n : ℝ) * (Nat.cast P.repCost : ℝ) * (Nat.cast P.A : ℝ)))).2).2).2).2).2;
      let w434 := stack ((Nat.cast P.B.b : ℝ) ^ 1200 * (Nat.cast m : ℝ) * ((Nat.cast P.B.b : ℝ) ^ 600)⁻¹) (stack
          ((Nat.cast P.B.b : ℝ) ^ 1200 * (Nat.cast m : ℝ) * ((Nat.cast P.B.b : ℝ) ^ 600)⁻¹ * 16⁻¹)
          (@Pack.Slots.nil 68));
      let w443 := Pack.Env.mk 68 (Pack.up 68 (Pack.up 68 1)) w434;
      let w444 := Pack.zeroP w443;
      let w446 := step (start w434);
      let w448 := Pack.zeroM w443;
      let w449 := plusW (start w434);
      let w450 := @strongRulesmul_rules false ((Nat.cast P.B.b : ℝ) ^ 1200 * (Nat.cast m : ℝ)) (((Nat.cast P.B.b
          : ℝ) ^ 600)⁻¹);
      let w455 := @strongRulesmul_rules false ((Nat.cast P.B.b : ℝ) ^ 1200) ((Nat.cast m : ℝ));
      let w464 := (@strongRulesnat_rules m).1;
      let w482 := @Rules.Scale.right ((Nat.cast P.B.b : ℝ) ^ 1200 * (Nat.cast m : ℝ) * ((Nat.cast P.B.b : ℝ) ^
          600)⁻¹) (16⁻¹) false 1 16 (@Rules.Scale.inv 16 false 16 1 (@Rules.Scale.nat 16));
      let w484 := testRev (minusW (start w434)) (sP 16 (plusW w446)) (@Rules.Scale.linear ((Nat.cast P.B.b : ℝ)
          ^ 1200 * (Nat.cast m : ℝ) * ((Nat.cast P.B.b : ℝ) ^ 600)⁻¹ * 16⁻¹) ((Nat.cast P.B.b : ℝ) ^ 1200 *
          (Nat.cast m : ℝ) * ((Nat.cast P.B.b : ℝ) ^ 600)⁻¹) false 1 15 w482);
      let w488 := @strongAsymrealNLe ((Nat.cast P.cost : ℝ) * (Nat.cast m : ℝ) * log ((Nat.cast P.B.n : ℝ) *
          (Nat.cast P.repCost : ℝ) * (Nat.cast P.A : ℝ))) ((Nat.cast P.B.b : ℝ) ^ 1200 * (Nat.cast m : ℝ) *
          ((Nat.cast P.B.b : ℝ) ^ 600)⁻¹ * 16⁻¹) hyp0;
      let w489 := @strongchainWS @RealTerm.zero ((Nat.cast P.B.b : ℝ) ^ 1200 * (Nat.cast m : ℝ) * ((Nat.cast
          P.B.b : ℝ) ^ 600)⁻¹ * 16⁻¹) ((Nat.cast P.cost : ℝ) * (Nat.cast m : ℝ) * log ((Nat.cast P.B.n : ℝ) *
          (Nat.cast P.repCost : ℝ) * (Nat.cast P.A : ℝ))) (endLE w444 (minusW w446) 15 (sumW (testLE w448 w449
          (w450.2.2.2.2.1 (w455.2.2.2.2.1 ((@strongRulespowEvenRules ((Nat.cast P.B.b : ℝ)) 1200 (@Rules.powEven
          600)).1) w464) (w365.2.2.2.1 ((@strongRulespowEvenRules ((Nat.cast P.B.b : ℝ)) 600 (@Rules.powEven
          300)).1)))) w484) rfl) w488;
      let w490 := w423.2.2.2.2.2.1 w489;
      let w502 := ((((@strongRulesmul_rules false ((Nat.cast P.cost : ℝ)) ((Nat.cast m : ℝ))).2).2).2).2;
      let w509 := @RealTerm.le ((Nat.cast P.cost : ℝ) * (Nat.cast m : ℝ)) @RealTerm.zero;
      let w515 := (@strongRulesnat_rules P.cost).1;
      let w519 := @strongRealTermnotLe w80 @RealTerm.zero (@strongrevLe (@RealTerm.le w80 @RealTerm.zero)
          ((Nat.cast P.cost : ℝ) * (Nat.cast m : ℝ) * log ((Nat.cast P.B.n : ℝ) * (Nat.cast P.repCost : ℝ) *
          (Nat.cast P.A : ℝ))) @RealTerm.zero (w423.1 (w502.1 w515 w464)) w489);
      let w520 := @strongRealTermweaken @RealTerm.zero w80 w519;
      let w523 := @strongRealTermnotLe ((Nat.cast P.cost : ℝ) * (Nat.cast m : ℝ)) @RealTerm.zero (@strongrevLe
          w509 ((Nat.cast P.cost : ℝ) * (Nat.cast m : ℝ) * log ((Nat.cast P.B.n : ℝ) * (Nat.cast P.repCost : ℝ)
          * (Nat.cast P.A : ℝ))) @RealTerm.zero (@skipGuard w509 (@RealTerm.le @RealTerm.zero w80) (@RealTerm.le
          ((Nat.cast P.cost : ℝ) * (Nat.cast m : ℝ) * log ((Nat.cast P.B.n : ℝ) * (Nat.cast P.repCost : ℝ) *
          (Nat.cast P.A : ℝ))) @RealTerm.zero) w423.2.1 w520) w489);
      let w524 := w502.2.2.2.2.2.2.1 w523;
      let w530 := @RealTerm.le ((Nat.cast P.cost : ℝ)) @RealTerm.zero;
      let w536 := @strongliftLe false ((Nat.cast P.cost : ℝ)) ((Nat.cast P.B.b : ℝ)) (@Asym.natLe P.cost P.B.b
          P.cost_le) (@strongRealTermnotLe ((Nat.cast P.cost : ℝ)) @RealTerm.zero (@strongrevLe w530 ((Nat.cast
          P.cost : ℝ) * (Nat.cast m : ℝ)) @RealTerm.zero (@skipGuard w530 (@RealTerm.le @RealTerm.zero
          ((Nat.cast m : ℝ))) w509 w502.2.2.1 w464) w523));
      let w553 := @strongchainSW @RealTerm.zero (rexp 1000) ((Nat.cast P.B.b : ℝ)) w301.1 P.large;
      let w559 := w455.1 (w375.1 w553) (@strongRealTermnotLe ((Nat.cast m : ℝ)) @RealTerm.zero (@strongrevLe
          (@RealTerm.le ((Nat.cast m : ℝ)) @RealTerm.zero) ((Nat.cast P.cost : ℝ) * (Nat.cast m : ℝ))
          @RealTerm.zero (w502.2.1 w515) w523));
      let w560 := w455.2.2.2.2.2.2.2.2.2.2.1 w559;
      let w576 := w450.1 w559 (w365.2.1 (w384.1 w553));
      let w577 := w450.2.2.2.2.2.2.2.2.2.2.1 w576;
      let w586 := (@strongRulesScalelift false ((Nat.cast P.B.b : ℝ) ^ 1200 * (Nat.cast m : ℝ) * ((Nat.cast
          P.B.b : ℝ) ^ 600)⁻¹ * 16⁻¹) ((Nat.cast P.B.b : ℝ) ^ 1200 * (Nat.cast m : ℝ) * ((Nat.cast P.B.b : ℝ) ^
          600)⁻¹) false 1 16 w482 rfl).1 w576;
      let w596 := @strongliftLt false ((Nat.cast P.B.b : ℝ) ^ 1200 * (Nat.cast m : ℝ) * ((Nat.cast P.B.b : ℝ) ^
          600)⁻¹ * 16⁻¹) ((Nat.cast P.cost : ℝ) * (Nat.cast m : ℝ) * log ((Nat.cast P.B.n : ℝ) * (Nat.cast
          P.repCost : ℝ) * (Nat.cast P.A : ℝ))) w488 (strongEndLT w444 (minusW w446) 15 (sumW (strongTest w448
          w449 w576) w484) rfl);
      let w603 := @Rules.L false 1;
      let w614 := @strongchainWS @RealTerm.zero ((Nat.cast 0 : ℝ)) ((Nat.cast P.B.n : ℝ)) (@RealTerm.eqGe
          ((Nat.cast 0 : ℝ)) @RealTerm.zero (@Rules.Scale.zeroLinear ((Nat.cast 0 : ℝ)) 1 false 1
          (@Rules.Scale.nat 0))) ((@strongAsymnatLt 0 P.B.n (pop P)).1);
      let w623 := stack w101 (stack w110 (@Pack.Slots.nil 408));
      let w634 := Pack.Env.mk 408 (Pack.up 408 (Pack.up 408 1)) w623;
      let w637 := step (start w623);
      let w646 := stack 1000 (stack 1 (@Pack.Slots.nil 4004));
      let w657 := Pack.Env.mk 4004 (Pack.up 4004 (Pack.up 4004 1)) w646;
      let w662 := step (start w646);
      let w734 := @Rules.L false ((Nat.cast P.repCost : ℝ));
      let w761 := stack w85 (stack w86 (stack w100 (stack w105 (stack (@Rules.L false ((Nat.cast (P.B.b ^ 5000)
          : ℝ))) (stack w113 (stack w114 (stack (@Rules.L false ((Nat.cast P.A : ℝ))) (stack (@Rules.L false
          ((Nat.cast P.B.n : ℝ) * (Nat.cast P.repCost : ℝ))) (stack w115 (stack w116 (stack w118 (stack w129
          (stack w131 (stack (@Rules.L false ((Nat.cast P.B.b : ℝ) ^ 5000)) (stack w81 (stack w82 (stack w83
          (stack w80 (stack 1000 (stack w99 (stack w101 (stack w734 (stack w111 (stack w128 (stack 1
          (@Pack.Slots.nil 7880915119600))))))))))))))))))))))))));
      let w925 := step (start w761);
      let w927 := step (step w925);
      let w929 := step (step w927);
      let w931 := step (step w929);
      let w933 := step (step w931);
      let w935 := step (step w933);
      let w937 := step (step w935);
      let w939 := step (step w937);
      let w941 := step (step w939);
      let w943 := plusW (step w941);
      let w945 := step (step w941);
      let w947 := step (step w945);
      let w949 := step (step w947);
      let w958 := step (step w949);
      let w972 := @Asym.natEq P.A (P.B.b ^ 5000) P.Aeq;
      let w978 := @Rules.nat_pow P.B.b 5000;
      let w993 := (@strongRulesnpowLit false ((Nat.cast P.B.b : ℝ)) 5000 rfl).2;
      let w1047 := @strongRulesmul_rules false ((Nat.cast P.B.n : ℝ)) ((Nat.cast P.repCost : ℝ));
      let w1063 := stack 2 (stack 1 (@Pack.Slots.nil 12));
      let w1074 := Pack.Env.mk 12 (Pack.up 12 (Pack.up 12 1)) w1063;
      let w1079 := step (start w1063);
      let w1091 := strongEndLT (Pack.zeroP w1074) (minusW (start w1063)) 0 (sumW (mulW 1 (strongTest (Pack.zeroM
          w1074) (plusW w1079) w321)) (testRev (sM 2 (minusW w1079)) (plusW (start w1063)) (@Rules.Scale.linear
          2 1 false 2 0 (@Rules.Scale.nat 2)))) rfl;
      let w1095 := @Asym.natLe 2 P.repCost (rep_nat P);
      let w1097 := w1047.1 w614 (@strongchainSW @RealTerm.zero 2 ((Nat.cast P.repCost : ℝ)) w1091 w1095);
      let w1112 := @strongRulesmul_rules false ((Nat.cast P.B.n : ℝ) * (Nat.cast P.repCost : ℝ)) ((Nat.cast P.A
          : ℝ));
      let w1178 := @RealTerm.scale 4 w734;
      let w1182 := @Rules.L false w734;
      let w1233 := stack w81 (stack w82 (stack w83 (stack w85 (stack w86 (stack 1000 (stack w99 (stack w100
          (stack (@Rules.L false ((Nat.cast P.B.b : ℝ) ^ 107)) (stack w101 (stack w105 (stack w1182 (stack w113
          (stack w114 (stack w115 (stack w116 (stack w118 (stack w128 (stack w129 (stack w131 (stack 1
          (@Pack.Slots.nil 98841800)))))))))))))))))))));
      let w1355 := step (start w1233);
      let w1357 := step (step w1355);
      let w1359 := step (step w1357);
      let w1361 := step (step w1359);
      let w1363 := step (step w1361);
      let w1365 := step (step w1363);
      let w1368 := step (step w1365);
      let w1370 := step (step w1368);
      let w1372 := step (step w1370);
      let w1385 := stack w128 (stack 1 (@Pack.Slots.nil 676));
      let w1398 := Pack.Env.mk 676 (Pack.up 676 (Pack.up 676 1)) w1385;
      let w1403 := step (start w1385);
      let w1424 := step (step w1372);
      let w1426 := plusW (step w1424);
      endW (sumW (sumW (sumW (sumW (mulW 24899 (testLE (minusW (step w294)) w299 w303)) (mulW 24899789
          (strongTest (Pack.zeroM (Pack.Env.mk 100044200 (Pack.up 100044200 (Pack.up 100044200 (Pack.up
          100044200 (Pack.up 100044200 (Pack.up 100044200 (Pack.up 100044200 (Pack.up 100044200 (Pack.up
          100044200 (Pack.up 100044200 (Pack.up 100044200 (Pack.up 100044200 (Pack.up 100044200 (Pack.up
          100044200 (Pack.up 100044200 (Pack.up 100044200 (Pack.up 100044200 (Pack.up 100044200 (Pack.up
          100044200 (Pack.up 100044200 (Pack.up 100044200 (Pack.up 100044200 1))))))))))))))))))))) w156)) w320
          w321))) (sumW (mulW 2 (strongTest (sM 100 (minusW w316)) (sP 70 w320) w330.2)) (sumW (mulW 49 (testEq
          (minusW (step w308)) (sP 101 w299) w342)) (mulW 24899 (testRev (minusW w294) (plusW (step w294))
          w301.2))))) (sumW (sumW (mulW 24899 (testRev (sM 1000 (minusW (step w318))) (plusW w294) w358)) (mulW
          49 (testRev (nM (plusW (step w310))) (plusW (step w314)) w365.1))) (sumW (mulW 49 (testRev (sM 1200
          (minusW (step w297))) (plusW w312) w375.2.1)) (sumW (mulW 49 (testEq (minusW (step w310)) (sP 600
          w299) w384.2.1)) (mulW 49 (testRev (nM (plusW (step w292))) (plusW w297) w393)))))) (sumW (sumW (sumW
          (mulW 49 (testEq (minusW (step w292)) (sP 4 (plusW w292)) w404)) (mulW 199 (testEq (minusW w292)
          (plusW w316) w409))) (sumW (mulW 49 (testEq (minusW (step w290)) (aP (plusW w290) (plusW (start
          w156))) w490)) (sumW (mulW 49 (testEq (minusW w290) (aP (plusW w314) (plusW (step w312))) w524)) (mulW
          49 (testLE (minusW w314) w299 w536))))) (sumW (sumW (mulW 49 (testRev (aM (minusW w312) (minusW (step
          w312))) (plusW (step w316)) w560)) (sumW (mulW 49 (testRev (aM (minusW (step w316)) (minusW (step
          w314))) (plusW w318) w577)) (mulW 49 (testRev (aM (minusW w318) (minusW w297)) (plusW w308) w586))))
          (sumW (mulW 49 (strongTest (minusW w308) (plusW (step w290)) w596)) (sumW (mulW 49 (testLE (minusW
          w310) (plusW (step w308)) (@Rules.weak_le false w111 ((Nat.cast P.B.b : ℝ) ^ 101) P.valid.n_high
          (@chainWW @RealTerm.zero w603 w111 (@RealTerm.eqGe w603 @RealTerm.zero (@Rules.log_one_rule false))
          (@strongliftLe false 1 ((Nat.cast P.B.n : ℝ)) ((@strongRulesnat_rules P.B.n).2 w614) w321))
          (@strongRealTermweaken @RealTerm.zero w110 (strongEndLT (Pack.zeroP w634) (minusW w637) 0 (sumW (mulW
          100 (strongTest (Pack.zeroM w634) (plusW (start w623)) (@strongchainSW @RealTerm.zero w99 w101
          (@strongchainSW @RealTerm.zero 1000 w99 (strongEndLT (Pack.zeroP w657) (minusW (start w646)) 0 (sumW
          (mulW 999 (strongTest (Pack.zeroM w657) (plusW w662) w321)) (testRev (sM 1000 (minusW w662)) (plusW
          (start w646)) w358)) rfl) (@RealTerm.eqGe w99 1000 w301.2)) w303))) (testRev (sM 101 (minusW (start
          w623))) (plusW w637) w342)) rfl))))) (mulW 49 (testLE (minusW (start w156)) (aP (plusW w310) (sP 2
          (plusW w316))) (@strongRulescompareLe false false false 0 2 w80 w111 w519 (endLE w943 (sM 4 (minusW
          w949)) 24 (sumW (sumW (sumW (sumW (mulW 3276799 (testLE (minusW (step w933)) (plusW w947) w536)) (sumW
          (mulW 1962241596159 (strongTest (Pack.zeroM (Pack.Env.mk 7880915119600 (Pack.up 7880915119600 (Pack.up
          7880915119600 (Pack.up 7880915119600 (Pack.up 7880915119600 (Pack.up 7880915119600 (Pack.up
          7880915119600 (Pack.up 7880915119600 (Pack.up 7880915119600 (Pack.up 7880915119600 (Pack.up
          7880915119600 (Pack.up 7880915119600 (Pack.up 7880915119600 (Pack.up 7880915119600 (Pack.up
          7880915119600 (Pack.up 7880915119600 (Pack.up 7880915119600 (Pack.up 7880915119600 (Pack.up
          7880915119600 (Pack.up 7880915119600 (Pack.up 7880915119600 (Pack.up 7880915119600 (Pack.up
          7880915119600 (Pack.up 7880915119600 (Pack.up 7880915119600 (Pack.up 7880915119600 (Pack.up
          7880915119600 1)))))))))))))))))))))))))) w761)) (plusW w958) w321)) (mulW 131071 (strongTest (sM 100
          (minusW (step w949))) (sP 70 (plusW w958)) w330.2)))) (sumW (mulW 99 (testEq (minusW w931) (plusW
          (step w927)) (@Rules.compareEq false ((Nat.cast P.A : ℝ)) ((Nat.cast (P.B.b ^ 5000) : ℝ)) w972)))
          (sumW (mulW 99 (testEq (minusW (step w927)) (plusW (step w937)) (@Rules.compareEq false ((Nat.cast
          (P.B.b ^ 5000) : ℝ)) ((Nat.cast P.B.b : ℝ) ^ 5000) w978))) (mulW 1962303199 (testRev (minusW w945)
          (plusW (step w945)) w301.2))))) (sumW (sumW (mulW 99 (testEq (minusW (step w937)) (sP 5000 (plusW
          w947)) w993.2.1)) (sumW (mulW 1962303199 (testRev (sM 1000 (minusW w958)) (plusW w945) w358)) (mulW
          3276799 (testRev (nM (plusW w929)) (plusW w935) w365.1)))) (sumW (mulW 3276799 (testRev (sM 1200
          (minusW w947)) (plusW (step w929)) w375.2.1)) (sumW (mulW 3276799 (testEq (minusW w929) (sP 600 (plusW
          w947)) w384.2.1)) (mulW 3276799 (testRev (nM (plusW w925)) (plusW (step w925)) w393)))))) (sumW (sumW
          (sumW (mulW 3276799 (testEq (minusW w925) (sP 4 (plusW (start w761))) w404)) (sumW (mulW 13107199
          (testEq (minusW (start w761)) (plusW (step w949)) w409)) (mulW 1962303199 (testLE (minusW (step w945))
          (plusW w947) w303)))) (sumW (mulW 99 (testEq (minusW (step w931)) (aP (plusW w949) (plusW (step
          w947))) (w1047.2.2.2.2.2.2.2.2.2.2.1 w1097))) (sumW (mulW 3276799 (testEq (minusW w941) (aP (plusW
          (step w939)) (plusW w939)) w490)) (mulW 99 (testEq (minusW (step w941)) (aP (plusW (step w931)) (plusW
          w931)) (w1112.2.2.2.2.2.2.2.2.2.2.1 (w1112.1 w1097 (@strongchainSW @RealTerm.zero ((Nat.cast (P.B.b ^
          5000) : ℝ)) ((Nat.cast P.A : ℝ)) (@strongchainSW @RealTerm.zero ((Nat.cast P.B.b : ℝ) ^ 5000)
          ((Nat.cast (P.B.b ^ 5000) : ℝ)) (w993.1 w553) (@RealTerm.eqGe ((Nat.cast (P.B.b ^ 5000) : ℝ))
          ((Nat.cast P.B.b : ℝ) ^ 5000) w978)) (@RealTerm.eqGe ((Nat.cast P.A : ℝ)) ((Nat.cast (P.B.b ^ 5000) :
          ℝ)) w972))))))))) (sumW (sumW (mulW 3276799 (testEq (minusW (step w939)) (aP (plusW (step w933))
          (plusW w933)) w524)) (sumW (mulW 49 (strongTest (sM 65536 (minusW w939)) (aP w943 (sP 1048576 (plusW
          w958))) (((@strongRuleslog_rules false w80).2).1 w520))) (mulW 3276799 (testRev (aM (minusW (step
          w929)) (minusW w933)) (plusW (step w935)) w560)))) (sumW (sumW (mulW 3276799 (testRev (aM (minusW
          (step w935)) (minusW w935)) (plusW w937) w577)) (mulW 3276799 (testRev (aM (minusW w937) (minusW (step
          w925))) (plusW w927) w586))) (sumW (mulW 3276799 (strongTest (minusW w927) (plusW w941) w596)) (mulW
          24 (strongTest (sM 4 (minusW (step w947))) w943 (@strongRealTermnotLe w80 w1178 (@strongrevLe
          (@RealTerm.le w80 w1178) w81 (@RealTerm.add w1182 (@RealTerm.scale 2 w128)) (@strongRulescompareLe
          false false false 0 2 w80 w734 w519) (strongEndLT (aP (plusW w1365) (sP 2 (plusW w1372))) (minusW
          (start w1233)) 49 (sumW (sumW (sumW (sumW (mulW 49 (testLE (minusW w1365) (plusW (step w1361))
          (@strongliftLe false w734 ((Nat.cast P.B.b : ℝ) ^ 107) (rep_upper P) (@strongchainSW @RealTerm.zero
          w128 w734 (strongEndLT (Pack.zeroP w1398) (minusW (start w1385)) 99 (sumW (mulW 68 (testLE (Pack.zeroM
          w1398) (plusW w1403) (@strongRealTermweaken @RealTerm.zero 1 w321))) (strongTest (sM 69 (minusW
          w1403)) (sP 100 (plusW (start w1385))) w330.1)) rfl) (@strongliftLe false 2 ((Nat.cast P.repCost : ℝ))
          w1095 w1091))))) (mulW 24599789 (strongTest (Pack.zeroM (Pack.Env.mk 98841800 (Pack.up 98841800
          (Pack.up 98841800 (Pack.up 98841800 (Pack.up 98841800 (Pack.up 98841800 (Pack.up 98841800 (Pack.up
          98841800 (Pack.up 98841800 (Pack.up 98841800 (Pack.up 98841800 (Pack.up 98841800 (Pack.up 98841800
          (Pack.up 98841800 (Pack.up 98841800 (Pack.up 98841800 (Pack.up 98841800 (Pack.up 98841800 (Pack.up
          98841800 (Pack.up 98841800 (Pack.up 98841800 (Pack.up 98841800 1))))))))))))))))))))) w1233)) w1426
          w321))) (sumW (mulW 2 (strongTest (sM 100 (minusW w1372)) (sP 70 w1426) w330.2)) (sumW (mulW 49
          (testEq (minusW (step w1361)) (sP 107 (plusW w1363)) ((((@strongRulesnpowLit false ((Nat.cast P.B.b :
          ℝ)) 107 rfl).2).2).1))) (mulW 24599 (testRev (minusW w1359) (plusW (step w1359)) w301.2))))) (sumW
          (sumW (mulW 24599 (testRev (sM 1000 (minusW (step w1424))) (plusW w1359) w358)) (mulW 49 (testRev (nM
          (plusW (step w1365))) (plusW (step w1370)) w365.1))) (sumW (mulW 49 (testRev (sM 1200 (minusW w1363))
          (plusW w1368) w375.2.1)) (sumW (mulW 49 (testEq (minusW (step w1365)) (sP 600 (plusW w1363))
          w384.2.1)) (mulW 49 (testRev (nM (plusW (step w1357))) (plusW w1361) w393)))))) (sumW (sumW (sumW
          (mulW 49 (testEq (minusW (step w1357)) (sP 4 (plusW w1357)) w404)) (mulW 199 (testEq (minusW w1357)
          (plusW w1372) w409))) (sumW (mulW 24599 (testLE (minusW (step w1359)) (plusW w1363) w303)) (sumW (mulW
          49 (testEq (minusW (step w1355)) (aP (plusW w1355) (plusW (start w1233))) w490)) (mulW 49 (testEq
          (minusW w1355) (aP (plusW w1370) (plusW (step w1368))) w524))))) (sumW (sumW (mulW 49 (testLE (minusW
          w1370) (plusW w1363) w536)) (mulW 49 (testRev (aM (minusW w1368) (minusW (step w1368))) (plusW (step
          w1372)) w560))) (sumW (mulW 49 (testRev (aM (minusW (step w1372)) (minusW (step w1370))) (plusW w1424)
          w577)) (sumW (mulW 49 (testRev (aM (minusW w1424) (minusW w1361)) (plusW (step w1363)) w586)) (mulW 49
          (strongTest (minusW (step w1363)) (plusW (step w1355)) w596))))))) rfl)))))))))) rfl))))))))) rfl))

end Config
end OAI.NumberTheory.Transcendence.Exponential.Lift
end
end
