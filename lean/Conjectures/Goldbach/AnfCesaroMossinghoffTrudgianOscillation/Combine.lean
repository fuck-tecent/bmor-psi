import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.Block00
import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.Block01
import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.Block02
import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.Block03
import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.Block04
import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.Block05
import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.Block06
import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.Block07
import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.Block08
import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.Block09
import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.Block10
import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.Block11
import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.Block12
import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.Block13
import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.Block14
import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.Block15
import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.Block16
import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.Block17
import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.Block18
import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.Block19
import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.Block20
import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.Block21
import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.Block22
import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.Block23

namespace CesOsc.Certificate

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem allRows (hRH : RiemannHypothesis) :
    Tally phaseNum 14821332 1063979198 43102147509 :=
  @Tally.merge phaseNum 14821332 578865934 580664658 1063979198 42554367948 547779561
    (@Tally.merge phaseNum 14821332 364141797 366284646 578865934 41527796792 1026571156
    (@Tally.merge phaseNum 14821332 235912116 238468667 364141797 39681230421 1846566371
    (@Tally.merge phaseNum 14821332 119873441 121872506 235912116 35365223424 4316006997
    (block00 hRH)
    (@Tally.merge phaseNum 121872506 183243053 185012252 235912116 2923258090 1392748907
    (block01 hRH)
    (block02 hRH) (by decide +kernel)) (by decide +kernel))
    (@Tally.merge phaseNum 238468667 283084535 284682149 364141797 839356748 1007209623
    (block03 hRH)
    (@Tally.merge phaseNum 284682149 325173342 326280298 364141797 566968857 440240766
    (block04 hRH)
    (block05 hRH) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
    (@Tally.merge phaseNum 366284646 476039599 478495035 578865934 704516714 322054442
    (@Tally.merge phaseNum 366284646 400015460 402069681 476039599 324356403 380160311
    (block06 hRH)
    (@Tally.merge phaseNum 402069681 435178765 435636366 476039599 212833279 167327032
    (block07 hRH)
    (block08 hRH) (by decide +kernel)) (by decide +kernel))
    (@Tally.merge phaseNum 478495035 512104143 513447570 578865934 130348118 191706324
    (block09 hRH)
    (@Tally.merge phaseNum 513447570 545370996 546858800 578865934 103211146 88495178
    (block10 hRH)
    (block11 hRH) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
    (@Tally.merge phaseNum 580664658 807082036 808526375 1063979198 354391517 193388044
    (@Tally.merge phaseNum 580664658 697662455 698891786 807082036 201723054 152668463
    (@Tally.merge phaseNum 580664658 621356106 622827629 697662455 76696159 125026895
    (block12 hRH)
    (@Tally.merge phaseNum 622827629 661447804 664322029 697662455 63730043 61296852
    (block13 hRH)
    (block14 hRH) (by decide +kernel)) (by decide +kernel))
    (@Tally.merge phaseNum 698891786 739378007 740488279 807082036 62276961 90391502
    (block15 hRH)
    (@Tally.merge phaseNum 740488279 770482786 771506001 807082036 46360063 44031439
    (block16 hRH)
    (block17 hRH) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
    (@Tally.merge phaseNum 808526375 903003347 905120022 1063979198 110310947 83077097
    (@Tally.merge phaseNum 808526375 834253984 837505588 903003347 37192749 73118198
    (block18 hRH)
    (@Tally.merge phaseNum 837505588 867073589 875195965 903003347 37584964 35533234
    (block19 hRH)
    (block20 hRH) (by decide +kernel)) (by decide +kernel))
    (@Tally.merge phaseNum 905120022 940187061 949831534 1063979198 30417946 52659151
    (block21 hRH)
    (@Tally.merge phaseNum 949831534 1003146949 1004022059 1063979198 28200204 24458947
    (block22 hRH)
    (block23 hRH) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)

/-- The lower bound uses only the 466 certified distinct ordinates.
The term for every unlisted ordinate has been accounted for in the mass bound. -/
theorem contradiction (hRH : RiemannHypothesis) (ha : Positive (A (-1))) : False :=
  Tally.false_of_score hRH ha (allRows hRH) (by decide)

end CesOsc.Certificate
