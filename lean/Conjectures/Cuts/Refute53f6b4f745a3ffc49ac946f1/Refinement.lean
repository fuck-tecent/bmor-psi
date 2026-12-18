import Conjectures.Cuts.Refute53f6b4f745a3ffc49ac946f1.Cover
import Conjectures.Cuts.Refute53f6b4f745a3ffc49ac946f1.Checks1K0
import Conjectures.Cuts.Refute53f6b4f745a3ffc49ac946f1.Checks1K1
import Conjectures.Cuts.Refute53f6b4f745a3ffc49ac946f1.Checks1K2
import Conjectures.Cuts.Refute53f6b4f745a3ffc49ac946f1.Checks2K0
import Conjectures.Cuts.Refute53f6b4f745a3ffc49ac946f1.Checks5K0
import Conjectures.Cuts.Refute53f6b4f745a3ffc49ac946f1.Checks7K0

namespace MaxTerm513
open Tiling

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 5000 in
def coverI1T0 : Tiling orient :=
  combine ⟨⟨⟨-901943132160000,901943132160000⟩,901943132160000,901943132160000⟩,⟨⟨-901943132160000,-901943132160000⟩,901943132160000,901943132160000⟩⟩
    (.branch 0 (.branch 1 (.branch 2 (.branch 3 (.leaf boxI1L0) (.branch 0 (.leaf boxI1L1) (.branch 2 (.leaf boxI1L2) (.branch 0 (.leaf boxI1L3) (.branch 2 (.leaf boxI1L4) (.branch 1 (.leaf boxI1L5) (.leaf boxI1L6))))))) (.branch 3 (.leaf boxI1L7) (.branch 3 (.leaf boxI1L8) (.branch 1 (.branch 2 (.branch 3 (.leaf boxI1L9) (.branch 0 (.leaf boxI1L10) (.leaf boxI1L11))) (.branch 3 (.leaf boxI1L12) (.branch 2 (.branch 0 (.leaf boxI1L13) (.leaf boxI1L14)) (.leaf boxI1L15)))) (.leaf boxI1L16))))) (.branch 2 (.branch 3 (.leaf boxI1L17) (.leaf boxI1L18)) (.branch 3 (.leaf boxI1L19) (.leaf boxI1L20)))) (.branch 1 (.branch 2 (.branch 3 (.leaf boxI1L21) (.branch 1 (.branch 3 (.leaf boxI1L22) (.branch 2 (.leaf boxI1L23) (.branch 1 (.leaf boxI1L24) (.leaf boxI1L25)))) (.leaf boxI1L26))) (.branch 3 (.leaf boxI1L27) (.branch 1 (.branch 3 (.leaf boxI1L28) (.branch 1 (.branch 3 (.leaf boxI1L29) (.branch 0 (.leaf boxI1L30) (.leaf boxI1L31))) (.leaf boxI1L32))) (.leaf boxI1L33)))) (.branch 2 (.branch 3 (.leaf boxI1L34) (.leaf boxI1L35)) (.branch 3 (.leaf boxI1L36) (.leaf boxI1L37))))) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 5000 in
def coverI1T1 : Tiling orient :=
  combine ⟨⟨⟨-1014686023680000,789200240640000⟩,112742891520000,112742891520000⟩,⟨⟨-563714457600000,676457349120000⟩,112742891520000,225485783040000⟩⟩
    (.branch 2 (.branch 1 (.branch 3 (.branch 0 (.leaf boxI1L103) .skip) (.branch 3 (.branch 0 (.leaf boxI1L104) .skip) (.branch 3 (.branch 1 (.leaf boxI1L105) (.branch 2 (.branch 3 (.branch 1 (.leaf boxI1L106) (.branch 0 (.leaf boxI1L107) .skip)) (.leaf boxI1L108)) (.leaf boxI1L109))) (.leaf boxI1L110)))) (.branch 3 (.leaf boxI1L111) (.branch 1 (.branch 2 (.branch 3 (.branch 0 (.leaf boxI1L112) .skip) (.branch 3 (.branch 0 (.leaf boxI1L113) .skip) (.leaf boxI1L114))) (.branch 3 (.branch 0 (.leaf boxI1L115) .skip) (.branch 3 (.branch 0 (.leaf boxI1L116) .skip) (.leaf boxI1L117)))) (.branch 2 (.branch 3 (.leaf boxI1L118) (.branch 0 (.branch 0 (.leaf boxI1L119) .skip) .skip)) (.branch 0 (.leaf boxI1L120) .skip))))) (.branch 1 (.branch 3 (.leaf boxI1L121) (.branch 3 (.leaf boxI1L122) (.leaf boxI1L123))) (.branch 3 (.leaf boxI1L124) (.branch 2 (.branch 1 (.branch 3 (.leaf boxI1L125) (.leaf boxI1L126)) (.leaf boxI1L127)) (.leaf boxI1L128))))) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 5000 in
def coverI1T2 : Tiling orient :=
  combine ⟨⟨⟨-1127428915200000,676457349120000⟩,225485783040000,225485783040000⟩,⟨⟨-450971566080000,676457349120000⟩,450971566080000,225485783040000⟩⟩
    (.branch 2 (.branch 0 (.branch 0 (.branch 2 (.leaf boxI1L78) (.leaf boxI1L79)) (.branch 1 (.branch 3 (.leaf boxI1L80) (.leaf boxI1L81)) (.branch 2 (.leaf boxI1L82) (.branch 3 (.leaf boxI1L83) (.branch 3 (.leaf boxI1L84) (.leaf boxI1L85)))))) (.branch 2 (.branch 3 (.branch 0 (.leaf boxI1L86) (.branch 1 (.leaf boxI1L87) .skip)) (.branch 3 (.branch 1 (.branch 1 (.leaf boxI1L88) (.branch 0 (.leaf boxI1L89) (.leaf boxI1L90))) (.branch 0 (.branch 2 (.leaf boxI1L91) (.leaf boxI1L92)) .skip)) (.branch 1 (.leaf boxI1L93) (.branch 0 (.branch 2 (.leaf boxI1L94) (.branch 0 (.leaf boxI1L95) (.branch 2 (.leaf boxI1L96) (.branch 1 (.leaf boxI1L97) .skip)))) .skip)))) (.branch 1 (.branch 3 (.leaf boxI1L98) (.branch 3 (.branch 1 (.leaf boxI1L99) (.branch 0 (.leaf boxI1L100) (.leaf boxI1L101))) (.leaf boxI1L102))) coverI1T1))) (.branch 2 (.branch 3 (.branch 2 (.branch 1 (.leaf boxI1L129) (.leaf boxI1L130)) (.leaf boxI1L131)) (.branch 2 (.branch 3 (.branch 0 (.leaf boxI1L132) (.leaf boxI1L133)) (.leaf boxI1L134)) (.leaf boxI1L135))) (.leaf boxI1L136))) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 5000 in
def coverI1T3 : Tiling orient :=
  combine ⟨⟨⟨-1352914698240000,450971566080000⟩,450971566080000,450971566080000⟩,⟨⟨-450971566080000,901943132160000⟩,450971566080000,901943132160000⟩⟩
    (.branch 3 (.branch 0 (.branch 0 (.branch 2 (.leaf boxI1L59) (.branch 3 (.leaf boxI1L60) (.leaf boxI1L61))) (.branch 1 (.leaf boxI1L62) (.branch 3 (.leaf boxI1L63) (.branch 2 (.leaf boxI1L64) (.leaf boxI1L65))))) (.branch 1 (.branch 3 (.branch 2 (.leaf boxI1L66) (.leaf boxI1L67)) (.branch 1 (.leaf boxI1L68) (.branch 3 (.branch 2 (.branch 0 (.leaf boxI1L69) (.leaf boxI1L70)) (.leaf boxI1L71)) (.leaf boxI1L72)))) (.branch 3 (.branch 2 (.branch 0 (.leaf boxI1L73) (.branch 3 (.leaf boxI1L74) (.branch 2 (.leaf boxI1L75) (.leaf boxI1L76)))) (.leaf boxI1L77)) coverI1T2))) (.branch 3 (.branch 3 (.branch 2 (.branch 3 (.branch 1 (.leaf boxI1L137) (.branch 0 (.leaf boxI1L138) (.branch 0 (.branch 1 (.leaf boxI1L139) (.leaf boxI1L140)) (.branch 3 (.branch 1 (.leaf boxI1L141) (.branch 1 (.leaf boxI1L142) (.branch 0 (.branch 1 (.leaf boxI1L143) (.branch 2 (.leaf boxI1L144) (.leaf boxI1L145))) .skip))) (.branch 1 (.leaf boxI1L146) (.branch 1 (.leaf boxI1L147) (.leaf boxI1L148))))))) (.branch 1 (.leaf boxI1L149) (.branch 1 (.leaf boxI1L150) (.branch 1 (.leaf boxI1L151) (.branch 0 (.leaf boxI1L152) (.leaf boxI1L153)))))) (.branch 1 (.leaf boxI1L154) (.branch 2 (.branch 1 (.leaf boxI1L155) (.branch 3 (.leaf boxI1L156) (.leaf boxI1L157))) (.leaf boxI1L158)))) (.leaf boxI1L159)) (.leaf boxI1L160))) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 5000 in
def coverI1T4 : Tiling orient :=
  combine ⟨⟨⟨-1352914698240000,1352914698240000⟩,450971566080000,450971566080000⟩,⟨⟨-1352914698240000,901943132160000⟩,450971566080000,901943132160000⟩⟩
    (.branch 3 (.branch 1 (.branch 1 (.branch 2 (.leaf boxI1L161) (.branch 3 (.leaf boxI1L162) (.branch 1 (.branch 0 (.leaf boxI1L163) (.branch 2 (.leaf boxI1L164) (.branch 0 (.leaf boxI1L165) (.branch 0 (.leaf boxI1L166) .skip)))) (.branch 3 (.leaf boxI1L167) (.branch 0 (.leaf boxI1L168) (.leaf boxI1L169)))))) (.leaf boxI1L170)) (.leaf boxI1L171)) (.branch 3 (.branch 1 (.branch 3 (.branch 1 (.branch 0 (.leaf boxI1L172) (.branch 2 (.leaf boxI1L173) (.branch 1 (.branch 3 (.branch 2 (.leaf boxI1L174) (.branch 0 (.leaf boxI1L175) (.branch 2 (.leaf boxI1L176) (.branch 0 (.leaf boxI1L177) .skip)))) (.branch 0 (.leaf boxI1L178) (.branch 3 (.branch 2 (.leaf boxI1L179) (.leaf boxI1L180)) (.leaf boxI1L181)))) (.branch 1 (.branch 2 (.leaf boxI1L182) (.branch 0 (.leaf boxI1L183) (.branch 2 (.leaf boxI1L184) (.leaf boxI1L185)))) (.leaf boxI1L186))))) (.branch 1 (.branch 2 (.leaf boxI1L187) (.leaf boxI1L188)) (.leaf boxI1L189))) (.branch 3 (.branch 0 (.leaf boxI1L190) (.branch 2 (.leaf boxI1L191) (.leaf boxI1L192))) (.leaf boxI1L193))) (.leaf boxI1L194)) (.leaf boxI1L195))) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 5000 in
def coverI1T5 : Tiling orient :=
  combine ⟨⟨⟨-1352914698240000,1014686023680000⟩,450971566080000,112742891520000⟩,⟨⟨-450971566080000,450971566080000⟩,450971566080000,450971566080000⟩⟩
    (.branch 2 (.branch 1 (.branch 0 (.leaf boxI1L196) (.branch 3 (.leaf boxI1L197) (.branch 0 (.branch 0 (.leaf boxI1L198) (.branch 3 (.leaf boxI1L199) (.branch 2 (.leaf boxI1L200) (.leaf boxI1L201)))) (.branch 1 (.branch 3 (.leaf boxI1L202) (.branch 2 (.branch 0 (.branch 0 (.leaf boxI1L203) .skip) .skip) (.branch 2 (.branch 2 (.branch 3 (.leaf boxI1L204) (.branch 0 (.leaf boxI1L205) .skip)) (.branch 0 (.leaf boxI1L206) .skip)) (.leaf boxI1L207)))) (.branch 3 (.leaf boxI1L208) (.branch 3 (.leaf boxI1L209) (.branch 3 (.leaf boxI1L210) (.branch 2 (.branch 1 (.branch 3 (.leaf boxI1L211) (.branch 2 (.leaf boxI1L212) (.leaf boxI1L213))) (.leaf boxI1L214)) (.leaf boxI1L215))))))))) (.branch 3 (.leaf boxI1L216) (.branch 3 (.leaf boxI1L217) (.branch 0 (.leaf boxI1L218) (.leaf boxI1L219))))) (.branch 2 (.branch 3 (.leaf boxI1L220) (.branch 0 (.leaf boxI1L221) (.leaf boxI1L222))) (.leaf boxI1L223))) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 5000 in
def coverI1T6 : Tiling orient :=
  combine ⟨⟨⟨-1352914698240000,1352914698240000⟩,450971566080000,450971566080000⟩,⟨⟨-450971566080000,1127428915200000⟩,450971566080000,225485783040000⟩⟩
    (.branch 3 (.branch 1 (.branch 2 (.branch 1 (.branch 0 (.leaf boxI1L226) (.branch 3 (.branch 2 (.branch 1 (.branch 0 (.leaf boxI1L227) (.branch 3 (.branch 0 (.branch 0 (.leaf boxI1L228) .skip) .skip) (.branch 0 (.leaf boxI1L229) .skip))) (.branch 1 (.branch 0 (.leaf boxI1L230) (.leaf boxI1L231)) (.leaf boxI1L232))) (.branch 2 (.branch 3 (.branch 0 (.leaf boxI1L233) (.branch 2 (.branch 3 (.branch 1 (.leaf boxI1L234) (.leaf boxI1L235)) (.leaf boxI1L236)) (.leaf boxI1L237))) (.leaf boxI1L238)) (.leaf boxI1L239))) (.branch 2 (.branch 3 (.branch 2 (.branch 0 (.leaf boxI1L240) (.leaf boxI1L241)) (.leaf boxI1L242)) (.leaf boxI1L243)) (.leaf boxI1L244)))) (.branch 1 (.leaf boxI1L245) (.leaf boxI1L246))) (.branch 2 (.branch 3 (.branch 0 (.leaf boxI1L247) (.leaf boxI1L248)) (.leaf boxI1L249)) (.leaf boxI1L250))) (.leaf boxI1L251)) (.branch 3 (.branch 2 (.branch 1 (.branch 0 (.leaf boxI1L252) (.leaf boxI1L253)) (.leaf boxI1L254)) (.leaf boxI1L255)) (.leaf boxI1L256))) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 5000 in
def coverI1T7 : Tiling orient :=
  combine ⟨⟨⟨-676457349120000,676457349120000⟩,225485783040000,225485783040000⟩,⟨⟨-1014686023680000,789200240640000⟩,112742891520000,112742891520000⟩⟩
    (.branch 3 (.branch 1 (.branch 2 (.leaf boxI1L294) (.branch 0 (.branch 0 (.leaf boxI1L295) (.leaf boxI1L296)) (.leaf boxI1L297))) (.branch 1 (.branch 0 .skip (.branch 0 (.branch 2 (.leaf boxI1L298) (.branch 2 (.leaf boxI1L299) (.branch 0 .skip (.leaf boxI1L300)))) (.leaf boxI1L301))) (.branch 1 (.branch 2 (.branch 3 (.leaf boxI1L302) (.branch 0 .skip (.leaf boxI1L303))) (.branch 3 (.leaf boxI1L304) (.branch 0 .skip (.branch 0 .skip (.leaf boxI1L305))))) (.branch 2 (.leaf boxI1L306) (.leaf boxI1L307))))) (.branch 1 (.leaf boxI1L308) (.branch 0 .skip (.branch 0 (.branch 3 (.branch 0 .skip (.branch 1 (.branch 2 (.leaf boxI1L309) (.leaf boxI1L310)) .skip)) (.branch 0 .skip (.branch 2 (.leaf boxI1L311) (.leaf boxI1L312)))) (.branch 0 (.branch 3 (.branch 1 (.leaf boxI1L313) (.leaf boxI1L314)) (.leaf boxI1L315)) (.leaf boxI1L316)))))) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 5000 in
def coverI1T8 : Tiling orient :=
  combine ⟨⟨⟨-450971566080000,676457349120000⟩,450971566080000,225485783040000⟩,⟨⟨-1127428915200000,450971566080000⟩,225485783040000,450971566080000⟩⟩
    (.branch 0 (.branch 3 (.branch 3 (.leaf boxI1L274) (.branch 1 (.branch 2 (.leaf boxI1L275) (.leaf boxI1L276)) (.leaf boxI1L277))) (.branch 2 (.branch 2 (.branch 0 (.leaf boxI1L278) (.leaf boxI1L279)) (.branch 0 (.leaf boxI1L280) (.branch 1 (.leaf boxI1L281) (.branch 3 (.leaf boxI1L282) (.branch 1 (.leaf boxI1L283) (.leaf boxI1L284)))))) (.branch 3 (.branch 1 (.branch 2 (.leaf boxI1L285) (.branch 0 (.leaf boxI1L286) (.leaf boxI1L287))) (.branch 1 (.branch 3 (.leaf boxI1L288) (.branch 2 (.leaf boxI1L289) (.branch 1 (.branch 3 (.leaf boxI1L290) (.branch 0 .skip (.leaf boxI1L291))) (.leaf boxI1L292)))) (.leaf boxI1L293))) coverI1T7))) (.branch 0 (.branch 3 (.branch 1 (.leaf boxI1L317) (.leaf boxI1L318)) (.branch 1 (.branch 0 (.branch 3 (.leaf boxI1L319) (.leaf boxI1L320)) (.leaf boxI1L321)) (.branch 0 (.branch 1 (.branch 3 (.leaf boxI1L322) (.leaf boxI1L323)) (.leaf boxI1L324)) (.leaf boxI1L325)))) (.branch 1 (.leaf boxI1L326) (.leaf boxI1L327)))) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 5000 in
def coverI1T9 : Tiling orient :=
  combine ⟨⟨⟨-450971566080000,450971566080000⟩,450971566080000,450971566080000⟩,⟨⟨-1352914698240000,901943132160000⟩,450971566080000,901943132160000⟩⟩
    (.branch 3 (.branch 2 (.branch 2 (.branch 1 (.leaf boxI1L258) (.branch 0 (.leaf boxI1L259) (.leaf boxI1L260))) (.branch 0 (.branch 0 (.leaf boxI1L261) (.branch 1 (.leaf boxI1L262) (.branch 3 (.leaf boxI1L263) (.leaf boxI1L264)))) (.branch 3 (.leaf boxI1L265) (.leaf boxI1L266)))) (.branch 1 (.branch 3 (.branch 0 (.leaf boxI1L267) (.leaf boxI1L268)) (.branch 0 (.branch 2 (.leaf boxI1L269) (.branch 1 (.leaf boxI1L270) (.branch 0 (.leaf boxI1L271) (.leaf boxI1L272)))) (.leaf boxI1L273))) coverI1T8)) (.branch 3 (.branch 3 (.branch 0 (.branch 3 (.branch 2 (.leaf boxI1L328) (.branch 1 (.leaf boxI1L329) (.branch 1 (.leaf boxI1L330) (.branch 0 .skip (.branch 0 (.branch 2 (.leaf boxI1L331) (.branch 3 (.branch 0 .skip (.branch 1 (.leaf boxI1L332) .skip)) (.leaf boxI1L333))) (.branch 2 (.leaf boxI1L334) (.leaf boxI1L335))))))) (.branch 1 (.leaf boxI1L336) (.branch 1 (.leaf boxI1L337) (.branch 2 (.leaf boxI1L338) (.leaf boxI1L339))))) (.branch 0 (.branch 1 (.leaf boxI1L340) (.branch 2 (.leaf boxI1L341) (.leaf boxI1L342))) (.leaf boxI1L343))) (.leaf boxI1L344)) (.leaf boxI1L345))) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 5000 in
def coverI1T10 : Tiling orient :=
  combine ⟨⟨⟨-676457349120000,563714457600000⟩,225485783040000,112742891520000⟩,⟨⟨-676457349120000,676457349120000⟩,225485783040000,225485783040000⟩⟩
    (.branch 3 (.branch 2 (.branch 0 (.branch 1 (.leaf boxI1L359) (.branch 3 (.leaf boxI1L360) (.branch 2 (.branch 0 (.leaf boxI1L361) (.leaf boxI1L362)) (.branch 0 (.leaf boxI1L363) (.leaf boxI1L364))))) (.branch 0 (.leaf boxI1L365) (.leaf boxI1L366))) (.branch 2 (.branch 0 (.leaf boxI1L367) (.leaf boxI1L368)) (.leaf boxI1L369))) (.branch 3 (.branch 2 (.branch 1 (.leaf boxI1L370) (.branch 0 (.branch 0 (.branch 3 (.branch 1 (.leaf boxI1L371) .skip) (.leaf boxI1L372)) (.branch 3 (.branch 1 (.leaf boxI1L373) (.branch 2 (.branch 1 (.leaf boxI1L374) .skip) (.branch 2 (.leaf boxI1L375) (.leaf boxI1L376)))) (.leaf boxI1L377))) (.branch 0 (.branch 0 (.branch 2 (.leaf boxI1L378) (.leaf boxI1L379)) (.branch 2 (.leaf boxI1L380) (.leaf boxI1L381))) (.leaf boxI1L382)))) (.branch 1 (.leaf boxI1L383) (.branch 0 (.branch 3 (.branch 2 (.branch 1 (.leaf boxI1L384) (.branch 3 (.branch 2 (.leaf boxI1L385) (.leaf boxI1L386)) (.leaf boxI1L387))) (.leaf boxI1L388)) (.leaf boxI1L389)) (.leaf boxI1L390)))) (.leaf boxI1L391))) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 5000 in
def coverI1T11 : Tiling orient :=
  combine ⟨⟨⟨-450971566080000,450971566080000⟩,450971566080000,450971566080000⟩,⟨⟨-676457349120000,450971566080000⟩,225485783040000,450971566080000⟩⟩
    (.branch 1 (.branch 3 (.branch 0 (.leaf boxI1L346) (.leaf boxI1L347)) (.branch 1 (.leaf boxI1L348) (.branch 3 (.branch 0 (.branch 1 (.leaf boxI1L349) (.branch 3 (.leaf boxI1L350) (.leaf boxI1L351))) (.leaf boxI1L352)) (.leaf boxI1L353)))) (.branch 0 (.branch 3 (.branch 3 (.leaf boxI1L354) (.branch 1 (.branch 3 (.leaf boxI1L355) (.branch 1 (.leaf boxI1L356) (.leaf boxI1L357))) (.leaf boxI1L358))) (.branch 1 coverI1T10 (.branch 1 (.branch 0 .skip (.branch 2 (.branch 0 (.branch 2 (.branch 0 .skip (.branch 2 (.branch 1 (.branch 3 (.leaf boxI1L392) (.branch 0 (.branch 2 (.branch 1 (.branch 3 (.leaf boxI1L393) (.leaf boxI1L394)) (.leaf boxI1L395)) (.leaf boxI1L396)) (.leaf boxI1L397))) (.leaf boxI1L398)) (.leaf boxI1L399))) (.leaf boxI1L400)) (.leaf boxI1L401)) (.leaf boxI1L402))) (.branch 3 (.leaf boxI1L403) (.branch 0 .skip (.branch 2 (.branch 0 .skip (.leaf boxI1L404)) (.leaf boxI1L405))))))) (.leaf boxI1L406))) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 5000 in
def coverI1T12 : Tiling orient :=
  combine ⟨⟨⟨-450971566080000,1352914698240000⟩,450971566080000,450971566080000⟩,⟨⟨-1352914698240000,901943132160000⟩,450971566080000,901943132160000⟩⟩
    (.branch 3 (.branch 1 (.branch 1 (.branch 3 (.leaf boxI1L423) (.branch 0 (.branch 1 (.branch 2 (.leaf boxI1L424) (.branch 2 (.branch 3 (.leaf boxI1L425) (.leaf boxI1L426)) (.branch 1 (.branch 0 .skip (.branch 3 (.leaf boxI1L427) (.leaf boxI1L428))) (.branch 3 (.leaf boxI1L429) (.branch 3 (.leaf boxI1L430) (.leaf boxI1L431)))))) (.branch 3 (.leaf boxI1L432) (.branch 3 (.leaf boxI1L433) (.branch 2 (.leaf boxI1L434) (.leaf boxI1L435))))) (.branch 0 (.branch 3 (.leaf boxI1L436) (.branch 1 (.leaf boxI1L437) (.leaf boxI1L438))) (.leaf boxI1L439)))) (.leaf boxI1L440)) (.leaf boxI1L441)) (.branch 1 (.branch 1 (.branch 3 (.branch 0 (.branch 3 (.branch 2 (.leaf boxI1L442) (.branch 1 (.branch 0 .skip (.branch 0 (.branch 1 .skip (.leaf boxI1L443)) (.leaf boxI1L444))) (.branch 0 .skip (.leaf boxI1L445)))) (.branch 3 (.leaf boxI1L446) (.leaf boxI1L447))) (.branch 0 (.branch 1 (.branch 2 (.leaf boxI1L448) (.leaf boxI1L449)) (.leaf boxI1L450)) (.leaf boxI1L451))) (.leaf boxI1L452)) (.branch 1 (.branch 0 (.branch 3 (.branch 2 (.leaf boxI1L453) (.leaf boxI1L454)) (.leaf boxI1L455)) (.leaf boxI1L456)) (.leaf boxI1L457))) (.leaf boxI1L458))) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 5000 in
def coverI1T13 : Tiling orient :=
  combine ⟨⟨⟨-450971566080000,901943132160000⟩,450971566080000,901943132160000⟩,⟨⟨-901943132160000,901943132160000⟩,901943132160000,901943132160000⟩⟩
    (.branch 1 (.branch 2 coverI1T9 (.branch 3 (.branch 2 coverI1T11 (.leaf boxI1L407)) (.branch 3 (.branch 2 (.branch 0 (.branch 3 (.branch 3 (.branch 1 (.leaf boxI1L408) (.branch 2 (.branch 3 (.branch 0 (.branch 1 (.leaf boxI1L409) .skip) (.leaf boxI1L410)) (.branch 1 (.leaf boxI1L411) (.branch 1 (.leaf boxI1L412) (.branch 1 (.leaf boxI1L413) (.branch 2 (.branch 3 (.branch 0 .skip (.leaf boxI1L414)) (.leaf boxI1L415)) (.leaf boxI1L416)))))) (.leaf boxI1L417))) (.leaf boxI1L418)) (.leaf boxI1L419)) (.leaf boxI1L420)) (.leaf boxI1L421)) (.leaf boxI1L422)))) (.branch 2 coverI1T12 (.branch 3 (.branch 1 (.branch 0 (.branch 2 (.branch 1 (.branch 1 (.branch 3 (.leaf boxI1L459) (.branch 0 .skip (.leaf boxI1L460))) (.leaf boxI1L461)) (.leaf boxI1L462)) (.leaf boxI1L463)) (.leaf boxI1L464)) (.leaf boxI1L465)) (.branch 3 (.branch 3 (.branch 0 (.branch 1 (.branch 2 (.branch 1 (.branch 1 (.branch 3 (.branch 0 .skip (.leaf boxI1L466)) (.branch 2 (.branch 0 .skip (.leaf boxI1L467)) (.leaf boxI1L468))) (.branch 0 .skip (.leaf boxI1L469))) (.leaf boxI1L470)) (.leaf boxI1L471)) (.leaf boxI1L472)) (.leaf boxI1L473)) (.branch 0 (.branch 3 (.branch 1 (.branch 2 (.leaf boxI1L474) (.leaf boxI1L475)) (.leaf boxI1L476)) (.leaf boxI1L477)) (.leaf boxI1L478))) (.leaf boxI1L479))))) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 5000 in
def coverI1T14 : Tiling orient :=
  combine ⟨⟨⟨-901943132160000,901943132160000⟩,901943132160000,901943132160000⟩,⟨⟨901943132160000,0⟩,901943132160000,1803886264320000⟩⟩
    (.branch 3 (.branch 0 (.branch 1 (.branch 2 (.branch 3 (.leaf boxI1L480) (.branch 2 (.branch 2 (.branch 3 (.leaf boxI1L481) (.leaf boxI1L482)) (.leaf boxI1L483)) (.leaf boxI1L484))) (.branch 3 (.leaf boxI1L485) (.leaf boxI1L486))) (.branch 2 (.branch 3 (.leaf boxI1L487) (.leaf boxI1L488)) (.branch 3 (.leaf boxI1L489) (.leaf boxI1L490)))) (.branch 1 (.branch 2 (.branch 3 (.leaf boxI1L491) (.leaf boxI1L492)) (.branch 3 (.leaf boxI1L493) (.leaf boxI1L494))) (.branch 2 (.branch 3 (.leaf boxI1L495) (.leaf boxI1L496)) (.branch 3 (.leaf boxI1L497) (.leaf boxI1L498))))) (.branch 0 (.branch 1 (.branch 2 (.branch 3 (.branch 2 (.branch 2 (.branch 3 (.leaf boxI1L499) (.leaf boxI1L500)) (.leaf boxI1L501)) (.leaf boxI1L502)) (.leaf boxI1L503)) (.branch 3 (.leaf boxI1L504) (.leaf boxI1L505))) (.branch 2 (.branch 3 (.leaf boxI1L506) (.leaf boxI1L507)) (.branch 3 (.leaf boxI1L508) (.leaf boxI1L509)))) (.branch 1 (.branch 2 (.branch 3 (.leaf boxI1L510) (.leaf boxI1L511)) (.branch 3 (.leaf boxI1L512) (.leaf boxI1L513))) (.branch 2 (.branch 3 (.leaf boxI1L514) (.leaf boxI1L515)) (.branch 3 (.leaf boxI1L516) (.leaf boxI1L517)))))) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 5000 in
def coverI1T15 : Tiling orient :=
  combine ⟨⟨⟨-901943132160000,901943132160000⟩,901943132160000,901943132160000⟩,⟨⟨0,0⟩,1803886264320000,1803886264320000⟩⟩
    (.branch 2 (.branch 3 coverI1T0 (.branch 0 (.branch 1 (.branch 2 (.branch 3 (.branch 2 (.leaf boxI1L38) (.branch 0 (.leaf boxI1L39) (.branch 0 (.leaf boxI1L40) (.branch 2 (.leaf boxI1L41) (.branch 1 (.leaf boxI1L42) (.branch 3 (.leaf boxI1L43) (.branch 0 (.leaf boxI1L44) (.branch 2 (.leaf boxI1L45) (.leaf boxI1L46))))))))) (.branch 3 (.branch 3 (.branch 0 (.leaf boxI1L47) (.branch 2 (.leaf boxI1L48) (.branch 3 (.branch 1 (.leaf boxI1L49) (.branch 0 (.leaf boxI1L50) (.branch 2 (.leaf boxI1L51) (.branch 2 (.leaf boxI1L52) (.branch 0 (.leaf boxI1L53) (.leaf boxI1L54)))))) (.branch 1 (.leaf boxI1L55) (.leaf boxI1L56))))) (.leaf boxI1L57)) (.leaf boxI1L58))) coverI1T3) (.branch 2 coverI1T4 (.branch 3 (.branch 1 (.branch 1 coverI1T5 (.leaf boxI1L224)) (.leaf boxI1L225)) (.branch 3 coverI1T6 (.leaf boxI1L257))))) coverI1T13)) coverI1T14) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 5000 in
def coverI1T16 : Tiling orient :=
  combine ⟨⟨⟨901943132160000,901943132160000⟩,901943132160000,901943132160000⟩,⟨⟨-901943132160000,0⟩,901943132160000,1803886264320000⟩⟩
    (.branch 3 (.branch 0 (.branch 1 (.branch 2 (.branch 3 (.leaf boxI1L518) (.branch 0 (.branch 0 (.branch 1 (.leaf boxI1L519) (.leaf boxI1L520)) (.leaf boxI1L521)) (.leaf boxI1L522))) (.branch 3 (.leaf boxI1L523) (.leaf boxI1L524))) (.branch 2 (.branch 3 (.leaf boxI1L525) (.leaf boxI1L526)) (.branch 3 (.leaf boxI1L527) (.leaf boxI1L528)))) (.branch 1 (.branch 2 (.branch 3 (.leaf boxI1L529) (.leaf boxI1L530)) (.branch 3 (.leaf boxI1L531) (.leaf boxI1L532))) (.branch 2 (.branch 3 (.leaf boxI1L533) (.leaf boxI1L534)) (.branch 3 (.leaf boxI1L535) (.leaf boxI1L536))))) (.branch 0 (.branch 1 (.branch 2 (.branch 3 (.branch 0 (.branch 0 (.branch 1 (.leaf boxI1L537) (.leaf boxI1L538)) (.leaf boxI1L539)) (.leaf boxI1L540)) (.leaf boxI1L541)) (.branch 3 (.leaf boxI1L542) (.leaf boxI1L543))) (.branch 2 (.branch 3 (.leaf boxI1L544) (.leaf boxI1L545)) (.branch 3 (.leaf boxI1L546) (.leaf boxI1L547)))) (.branch 1 (.branch 2 (.branch 3 (.leaf boxI1L548) (.leaf boxI1L549)) (.branch 3 (.leaf boxI1L550) (.leaf boxI1L551))) (.branch 2 (.branch 3 (.leaf boxI1L552) (.leaf boxI1L553)) (.branch 3 (.leaf boxI1L554) (.leaf boxI1L555)))))) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 5000 in
def coverI1T17 : Tiling orient :=
  combine ⟨⟨⟨901943132160000,901943132160000⟩,901943132160000,901943132160000⟩,⟨⟨901943132160000,0⟩,901943132160000,1803886264320000⟩⟩
    (.branch 3 (.branch 0 (.branch 1 (.branch 2 (.branch 3 (.leaf boxI1L556) (.leaf boxI1L557)) (.branch 3 (.leaf boxI1L558) (.leaf boxI1L559))) (.branch 2 (.branch 3 (.leaf boxI1L560) (.leaf boxI1L561)) (.branch 3 (.leaf boxI1L562) (.leaf boxI1L563)))) (.branch 1 (.branch 2 (.branch 3 (.leaf boxI1L564) (.leaf boxI1L565)) (.branch 3 (.leaf boxI1L566) (.leaf boxI1L567))) (.branch 2 (.branch 3 (.leaf boxI1L568) (.leaf boxI1L569)) (.branch 3 (.leaf boxI1L570) (.leaf boxI1L571))))) (.branch 0 (.branch 1 (.branch 2 (.branch 3 (.leaf boxI1L572) (.leaf boxI1L573)) (.branch 3 (.leaf boxI1L574) (.leaf boxI1L575))) (.branch 2 (.branch 3 (.leaf boxI1L576) (.leaf boxI1L577)) (.branch 3 (.leaf boxI1L578) (.leaf boxI1L579)))) (.branch 1 (.branch 2 (.branch 3 (.leaf boxI1L580) (.leaf boxI1L581)) (.branch 3 (.leaf boxI1L582) (.leaf boxI1L583))) (.branch 2 (.branch 3 (.leaf boxI1L584) (.leaf boxI1L585)) (.branch 3 (.leaf boxI1L586) (.leaf boxI1L587)))))) (by decide +kernel)

def tiles1 : Tiling orient :=
  (.branch 0 coverI1T15 (.branch 2 coverI1T16 coverI1T17))

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 5000 in
theorem tiling1 : orient.Verified := tiles1.verify (by decide +kernel)

end MaxTerm513

namespace MaxTerm513
open Tiling

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 5000 in
def coverI2T0 : Tiling (shrink 67000 20000) :=
  combine ⟨⟨⟨-767267990142976,844055562944512⟩,17985175552000,35970351104000⟩,⟨⟨-839208692350976,844055562944512⟩,17985175552000,35970351104000⟩⟩
    (.branch 0 (.branch 1 (.branch 0 .skip (.branch 3 (.branch 1 (.branch 1 (.branch 2 (.leaf boxI2L40) (.branch 3 (.branch 1 (.leaf boxI2L41) (.branch 0 .skip (.leaf boxI2L42))) (.leaf boxI2L43))) .skip) .skip) (.branch 3 (.branch 1 (.leaf boxI2L44) .skip) (.leaf boxI2L45)))) .skip) (.branch 1 (.branch 0 (.branch 3 (.branch 3 (.branch 1 (.branch 2 (.leaf boxI2L46) (.branch 3 (.leaf boxI2L47) (.leaf boxI2L48))) .skip) (.branch 1 (.branch 2 (.branch 1 (.leaf boxI2L49) (.branch 0 (.branch 2 (.leaf boxI2L50) (.branch 1 (.leaf boxI2L51) .skip)) (.leaf boxI2L52))) (.branch 2 (.branch 0 (.branch 1 (.leaf boxI2L53) (.leaf boxI2L54)) (.leaf boxI2L55)) (.leaf boxI2L56))) .skip)) (.branch 3 (.branch 1 (.leaf boxI2L57) .skip) (.leaf boxI2L58))) (.branch 3 (.leaf boxI2L59) (.leaf boxI2L60))) .skip)) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 5000 in
def coverI2T1 : Tiling (shrink 67000 20000) :=
  combine ⟨⟨⟨-749282814590976,808085211840512⟩,71940702208000,71940702208000⟩,⟨⟨-857193867902976,808085211840512⟩,35970351104000,71940702208000⟩⟩
    (.branch 1 (.branch 1 (.leaf boxI2L17) (.branch 2 (.branch 3 (.leaf boxI2L18) (.leaf boxI2L19)) (.branch 3 (.branch 3 (.leaf boxI2L20) (.branch 3 (.leaf boxI2L21) (.branch 0 (.leaf boxI2L22) (.leaf boxI2L23)))) (.branch 1 (.leaf boxI2L24) (.branch 0 (.branch 2 (.leaf boxI2L25) (.branch 3 (.branch 0 (.leaf boxI2L26) (.leaf boxI2L27)) (.leaf boxI2L28))) (.leaf boxI2L29)))))) (.branch 0 (.branch 3 (.leaf boxI2L30) (.branch 2 (.branch 2 (.branch 1 (.branch 1 (.leaf boxI2L31) (.branch 0 .skip (.leaf boxI2L32))) .skip) (.branch 0 .skip (.branch 0 (.branch 1 (.branch 1 (.leaf boxI2L33) .skip) .skip) (.branch 1 (.branch 0 (.branch 3 (.branch 3 (.leaf boxI2L34) (.branch 2 (.leaf boxI2L35) (.branch 1 (.leaf boxI2L36) .skip))) (.branch 1 (.leaf boxI2L37) .skip)) (.branch 3 (.leaf boxI2L38) (.leaf boxI2L39))) .skip)))) (.branch 0 .skip coverI2T0))) (.branch 0 (.branch 0 (.branch 3 (.leaf boxI2L61) (.branch 2 (.branch 1 (.leaf boxI2L62) (.leaf boxI2L63)) (.branch 2 (.leaf boxI2L64) (.leaf boxI2L65)))) (.leaf boxI2L66)) (.leaf boxI2L67)))) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 5000 in
def coverI2T2 : Tiling (shrink 67000 20000) :=
  combine ⟨⟨⟨-821223516798976,736144509632512⟩,287762808832000,143881404416000⟩,⟨⟨-965104921214976,880025914048512⟩,143881404416000,287762808832000⟩⟩
    (.branch 3 (.branch 0 (.branch 0 (.leaf boxI2L0) (.branch 2 (.leaf boxI2L1) (.branch 2 (.leaf boxI2L2) (.branch 0 (.leaf boxI2L3) (.branch 3 (.leaf boxI2L4) (.branch 1 (.leaf boxI2L5) (.branch 0 (.leaf boxI2L6) (.branch 1 (.leaf boxI2L7) .skip)))))))) (.branch 2 (.leaf boxI2L8) (.branch 0 (.branch 3 (.leaf boxI2L9) (.branch 1 (.leaf boxI2L10) (.branch 2 (.branch 2 (.leaf boxI2L11) (.branch 3 (.leaf boxI2L12) (.branch 2 (.leaf boxI2L13) (.branch 1 (.leaf boxI2L14) (.branch 0 (.leaf boxI2L15) (.leaf boxI2L16)))))) coverI2T1))) (.leaf boxI2L68)))) (.branch 3 (.branch 0 (.branch 3 (.branch 1 (.leaf boxI2L69) (.branch 2 (.leaf boxI2L70) (.branch 0 (.leaf boxI2L71) (.branch 3 (.branch 1 (.leaf boxI2L72) (.branch 0 (.leaf boxI2L73) (.branch 2 (.leaf boxI2L74) (.branch 3 (.branch 0 (.leaf boxI2L75) .skip) (.leaf boxI2L76))))) (.leaf boxI2L77))))) (.leaf boxI2L78)) (.branch 3 (.branch 0 (.branch 1 (.leaf boxI2L79) (.branch 2 (.leaf boxI2L80) (.branch 3 (.branch 0 (.branch 1 (.leaf boxI2L81) (.branch 0 .skip (.branch 2 (.leaf boxI2L82) (.branch 0 (.branch 3 (.branch 2 (.branch 1 (.leaf boxI2L83) .skip) (.leaf boxI2L84)) (.leaf boxI2L85)) (.branch 3 (.branch 0 (.branch 1 (.leaf boxI2L86) .skip) (.leaf boxI2L87)) (.leaf boxI2L88)))))) (.leaf boxI2L89)) (.leaf boxI2L90)))) (.leaf boxI2L91)) (.leaf boxI2L92))) (.leaf boxI2L93))) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 5000 in
def coverI2T3 : Tiling (shrink 67000 20000) :=
  combine ⟨⟨⟨-965104921214976,736144509632512⟩,143881404416000,143881404416000⟩,⟨⟨-677342112382976,736144509632512⟩,143881404416000,143881404416000⟩⟩
    (.branch 0 (.leaf boxI2L94) (.branch 2 (.branch 1 (.leaf boxI2L95) (.branch 3 (.leaf boxI2L96) (.branch 0 (.branch 0 (.leaf boxI2L97) (.branch 1 (.leaf boxI2L98) (.branch 0 (.leaf boxI2L99) (.branch 2 (.branch 1 (.leaf boxI2L100) (.leaf boxI2L101)) (.leaf boxI2L102))))) (.branch 1 (.branch 1 (.leaf boxI2L103) (.branch 0 (.leaf boxI2L104) (.branch 1 (.leaf boxI2L105) (.branch 3 (.branch 2 (.leaf boxI2L106) .skip) (.leaf boxI2L107))))) (.branch 0 (.branch 3 (.leaf boxI2L108) (.branch 2 (.branch 0 (.branch 1 (.leaf boxI2L109) .skip) (.branch 3 (.branch 3 (.branch 1 (.leaf boxI2L110) .skip) (.branch 1 (.branch 1 (.leaf boxI2L111) .skip) .skip)) (.branch 1 (.leaf boxI2L112) .skip))) (.branch 2 (.branch 2 (.branch 1 (.leaf boxI2L113) .skip) (.leaf boxI2L114)) .skip))) .skip))))) (.leaf boxI2L115))) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 5000 in
def coverI2T4 : Tiling (shrink 67000 20000) :=
  combine ⟨⟨⟨-785253165694976,808085211840512⟩,35970351104000,71940702208000⟩,⟨⟨-749282814590976,844055562944512⟩,71940702208000,35970351104000⟩⟩
    (.branch 1 (.branch 1 (.leaf boxI2L149) (.branch 2 (.branch 1 (.leaf boxI2L150) (.branch 0 (.branch 1 (.leaf boxI2L151) (.branch 2 (.branch 3 (.branch 0 .skip (.branch 3 (.leaf boxI2L152) (.leaf boxI2L153))) (.leaf boxI2L154)) (.branch 3 (.leaf boxI2L155) (.leaf boxI2L156)))) (.branch 3 (.branch 2 (.branch 1 (.leaf boxI2L157) (.branch 0 (.branch 3 (.leaf boxI2L158) (.leaf boxI2L159)) (.leaf boxI2L160))) (.leaf boxI2L161)) (.leaf boxI2L162)))) (.leaf boxI2L163))) (.branch 2 (.branch 1 (.branch 0 .skip (.branch 2 (.branch 0 (.branch 2 (.branch 0 .skip (.branch 3 (.branch 2 (.branch 1 (.branch 0 (.branch 3 (.branch 1 (.branch 2 (.branch 3 (.leaf boxI2L164) (.leaf boxI2L165)) (.leaf boxI2L166)) .skip) (.leaf boxI2L167)) (.leaf boxI2L168)) .skip) (.leaf boxI2L169)) (.leaf boxI2L170))) (.branch 1 (.branch 0 .skip (.leaf boxI2L171)) .skip)) (.leaf boxI2L172)) (.leaf boxI2L173))) .skip) (.leaf boxI2L174))) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 5000 in
def coverI2T5 : Tiling (shrink 67000 20000) :=
  combine ⟨⟨⟨-677342112382976,736144509632512⟩,143881404416000,143881404416000⟩,⟨⟨-677342112382976,880025914048512⟩,143881404416000,287762808832000⟩⟩
    (.branch 3 (.branch 3 (.branch 3 (.leaf boxI2L126) (.leaf boxI2L127)) (.branch 0 (.branch 1 (.leaf boxI2L128) (.branch 2 (.branch 3 (.branch 3 (.leaf boxI2L129) (.branch 0 (.branch 1 (.branch 1 (.leaf boxI2L130) (.branch 2 (.branch 1 (.leaf boxI2L131) (.branch 3 (.leaf boxI2L132) (.branch 2 (.branch 0 (.branch 1 (.leaf boxI2L133) (.branch 0 .skip (.leaf boxI2L134))) (.branch 0 (.leaf boxI2L135) (.leaf boxI2L136))) (.branch 2 (.branch 0 (.leaf boxI2L137) (.leaf boxI2L138)) (.leaf boxI2L139))))) (.leaf boxI2L140))) (.branch 2 (.branch 3 (.leaf boxI2L141) (.branch 1 (.branch 0 .skip (.branch 1 (.branch 1 (.branch 3 (.leaf boxI2L142) (.branch 0 (.leaf boxI2L143) (.leaf boxI2L144))) (.leaf boxI2L145)) (.leaf boxI2L146))) .skip)) (.leaf boxI2L147))) (.leaf boxI2L148))) (.branch 0 coverI2T4 (.leaf boxI2L175))) (.leaf boxI2L176))) (.leaf boxI2L177))) (.branch 2 (.branch 0 (.branch 3 (.branch 2 (.branch 3 (.branch 0 (.branch 3 (.branch 2 (.branch 0 (.branch 3 (.branch 2 (.branch 0 (.branch 1 (.leaf boxI2L178) (.branch 0 (.branch 3 (.branch 2 (.branch 1 (.leaf boxI2L179) .skip) (.leaf boxI2L180)) (.leaf boxI2L181)) (.leaf boxI2L182))) (.leaf boxI2L183)) (.leaf boxI2L184)) (.leaf boxI2L185)) (.leaf boxI2L186)) (.leaf boxI2L187)) (.leaf boxI2L188)) (.leaf boxI2L189)) (.leaf boxI2L190)) (.leaf boxI2L191)) (.leaf boxI2L192)) (.leaf boxI2L193)) (.leaf boxI2L194))) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 5000 in
def coverI2T6 : Tiling (shrink 67000 20000) :=
  combine ⟨⟨⟨-893164219006976,951966616256512⟩,71940702208000,71940702208000⟩,⟨⟨-749282814590976,915996265152512⟩,71940702208000,35970351104000⟩⟩
    (.branch 2 (.branch 3 (.branch 2 (.branch 1 (.branch 0 (.leaf boxI2L225) (.branch 3 (.branch 1 .skip (.leaf boxI2L226)) (.branch 2 (.branch 0 (.branch 0 (.branch 1 .skip (.leaf boxI2L227)) (.branch 1 .skip (.leaf boxI2L228))) .skip) (.branch 3 (.branch 1 .skip (.leaf boxI2L229)) (.leaf boxI2L230))))) (.leaf boxI2L231)) (.branch 3 (.branch 2 (.branch 0 (.branch 0 (.leaf boxI2L232) (.branch 0 (.leaf boxI2L233) (.branch 1 (.leaf boxI2L234) (.leaf boxI2L235)))) (.branch 1 (.branch 1 .skip (.leaf boxI2L236)) (.leaf boxI2L237))) (.branch 1 (.branch 0 (.leaf boxI2L238) (.leaf boxI2L239)) (.leaf boxI2L240))) (.branch 2 (.branch 1 (.leaf boxI2L241) (.leaf boxI2L242)) (.leaf boxI2L243)))) (.branch 2 (.branch 3 (.branch 2 (.branch 0 (.leaf boxI2L244) (.leaf boxI2L245)) (.leaf boxI2L246)) (.leaf boxI2L247)) (.leaf boxI2L248))) (.leaf boxI2L249)) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 5000 in
def coverI2T7 : Tiling (shrink 67000 20000) :=
  combine ⟨⟨⟨-965104921214976,951966616256512⟩,143881404416000,71940702208000⟩,⟨⟨-821223516798976,880025914048512⟩,287762808832000,287762808832000⟩⟩
    (.branch 3 (.branch 2 (.branch 1 (.branch 0 (.leaf boxI2L195) (.branch 1 (.branch 2 (.leaf boxI2L196) (.branch 3 (.leaf boxI2L197) (.branch 0 (.leaf boxI2L198) .skip))) (.leaf boxI2L199))) (.leaf boxI2L200)) (.branch 1 (.branch 2 (.branch 3 (.leaf boxI2L201) (.branch 0 (.leaf boxI2L202) (.branch 1 (.branch 2 (.branch 0 (.branch 0 (.leaf boxI2L203) (.leaf boxI2L204)) .skip) (.leaf boxI2L205)) (.leaf boxI2L206)))) (.leaf boxI2L207)) (.leaf boxI2L208))) (.branch 2 (.branch 3 (.branch 3 (.branch 1 (.branch 2 (.leaf boxI2L209) (.branch 0 (.leaf boxI2L210) (.branch 1 (.branch 3 (.branch 0 (.leaf boxI2L211) .skip) (.branch 0 (.leaf boxI2L212) .skip)) (.branch 1 (.branch 0 (.leaf boxI2L213) (.branch 2 (.leaf boxI2L214) (.branch 1 .skip (.leaf boxI2L215)))) (.leaf boxI2L216))))) (.branch 1 (.branch 0 (.leaf boxI2L217) (.leaf boxI2L218)) (.leaf boxI2L219))) (.branch 3 (.branch 0 (.leaf boxI2L220) (.leaf boxI2L221)) (.leaf boxI2L222))) (.leaf boxI2L223)) (.branch 3 (.branch 2 (.branch 3 (.branch 0 (.leaf boxI2L224) coverI2T6) (.leaf boxI2L250)) (.leaf boxI2L251)) (.leaf boxI2L252)))) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 5000 in
def coverI2T8 : Tiling (shrink 67000 20000) :=
  combine ⟨⟨⟨-821223516798976,951966616256512⟩,287762808832000,71940702208000⟩,⟨⟨-821223516798976,880025914048512⟩,287762808832000,287762808832000⟩⟩
    (.branch 0 coverI2T7 (.branch 0 (.branch 3 (.branch 3 (.leaf boxI2L253) (.branch 1 (.branch 3 (.leaf boxI2L254) (.branch 2 (.branch 1 (.branch 0 .skip (.leaf boxI2L255)) (.leaf boxI2L256)) (.branch 2 (.branch 0 (.branch 2 (.branch 0 .skip (.leaf boxI2L257)) (.leaf boxI2L258)) (.leaf boxI2L259)) (.leaf boxI2L260)))) (.leaf boxI2L261))) (.branch 2 (.branch 1 (.branch 0 (.branch 2 .skip (.branch 1 .skip (.branch 0 .skip (.leaf boxI2L262)))) (.branch 1 (.branch 0 (.branch 3 (.branch 2 .skip (.leaf boxI2L263)) .skip) (.leaf boxI2L264)) (.leaf boxI2L265))) (.leaf boxI2L266)) (.branch 2 (.branch 3 (.branch 0 (.branch 2 (.branch 1 (.branch 3 (.branch 0 .skip (.leaf boxI2L267)) (.leaf boxI2L268)) (.leaf boxI2L269)) (.leaf boxI2L270)) (.leaf boxI2L271)) (.leaf boxI2L272)) (.leaf boxI2L273)))) (.leaf boxI2L274))) (by decide +kernel)

def tiles2 : Tiling (shrink 67000 20000) :=
  (.branch 1 (.branch 2 coverI2T2 (.branch 0 (.branch 3 coverI2T3 (.branch 3 (.branch 1 (.leaf boxI2L116) (.branch 2 (.branch 3 (.branch 1 (.leaf boxI2L117) (.branch 3 (.branch 2 (.branch 0 (.leaf boxI2L118) (.branch 1 (.leaf boxI2L119) (.branch 0 (.leaf boxI2L120) .skip))) (.leaf boxI2L121)) (.leaf boxI2L122))) (.leaf boxI2L123)) (.leaf boxI2L124))) (.leaf boxI2L125))) coverI2T5)) (.branch 1 coverI2T8 (.leaf boxI2L275)))

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 5000 in
theorem tiling2 : (shrink 67000 20000).Verified := tiles2.verify (by decide +kernel)

end MaxTerm513

namespace MaxTerm513
open Tiling

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 5000 in
def coverI3T0 : Tiling (shrink 20000 12000) :=
  combine ⟨⟨⟨-778273843838976,837076241088512⟩,42949672960000,42949672960000⟩,⟨⟨-821223516798976,880025914048512⟩,85899345920000,85899345920000⟩⟩
    (.branch 3 (.branch 2 (.branch 2 (.leaf boxI3L24) (.branch 3 (.leaf boxI3L25) (.branch 1 (.leaf boxI3L26) (.branch 0 (.branch 2 (.branch 2 (.leaf boxI3L27) (.branch 1 (.leaf boxI3L28) .skip)) (.branch 1 (.branch 1 (.leaf boxI3L29) (.branch 0 .skip (.branch 0 .skip (.leaf boxI3L30)))) .skip)) (.leaf boxI3L31))))) (.branch 2 (.branch 0 (.branch 1 (.leaf boxI3L32) (.branch 3 (.leaf boxI3L33) (.branch 0 .skip (.branch 2 (.branch 0 (.branch 2 (.branch 0 .skip (.leaf boxI3L34)) (.leaf boxI3L35)) (.leaf boxI3L36)) (.leaf boxI3L37))))) (.leaf boxI3L38)) (.leaf boxI3L39))) (.branch 3 (.branch 2 (.branch 3 (.branch 0 (.branch 1 (.leaf boxI3L40) (.branch 0 .skip (.branch 0 (.branch 3 (.branch 2 (.leaf boxI3L41) (.branch 0 .skip (.leaf boxI3L42))) (.leaf boxI3L43)) (.leaf boxI3L44)))) (.leaf boxI3L45)) (.leaf boxI3L46)) (.branch 2 (.branch 0 (.branch 0 (.branch 3 (.branch 2 (.branch 0 (.branch 3 (.branch 2 (.branch 0 (.branch 3 (.branch 2 (.branch 1 (.leaf boxI3L47) .skip) (.leaf boxI3L48)) (.leaf boxI3L49)) (.leaf boxI3L50)) (.leaf boxI3L51)) (.leaf boxI3L52)) (.leaf boxI3L53)) (.leaf boxI3L54)) (.leaf boxI3L55)) (.leaf boxI3L56)) (.leaf boxI3L57)) (.leaf boxI3L58))) (.leaf boxI3L59))) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 5000 in
def coverI3T1 : Tiling (shrink 20000 12000) :=
  combine ⟨⟨⟨-821223516798976,901500750528512⟩,85899345920000,21474836480000⟩,⟨⟨-821223516798976,880025914048512⟩,85899345920000,85899345920000⟩⟩
    (.branch 0 (.branch 1 (.branch 3 (.branch 2 (.branch 0 (.leaf boxI3L60) .skip) (.branch 2 (.branch 0 (.leaf boxI3L61) .skip) (.leaf boxI3L62))) (.branch 3 (.branch 2 (.branch 0 (.leaf boxI3L63) .skip) (.branch 2 (.branch 3 (.branch 0 (.leaf boxI3L64) .skip) (.leaf boxI3L65)) (.leaf boxI3L66))) (.leaf boxI3L67))) (.branch 3 (.leaf boxI3L68) (.branch 2 (.branch 1 (.branch 0 (.leaf boxI3L69) (.branch 1 .skip (.leaf boxI3L70))) (.leaf boxI3L71)) (.branch 2 (.branch 2 (.branch 1 (.branch 0 (.leaf boxI3L72) (.leaf boxI3L73)) (.leaf boxI3L74)) (.leaf boxI3L75)) (.leaf boxI3L76))))) (.branch 0 (.branch 3 (.branch 3 (.leaf boxI3L77) (.branch 1 .skip (.leaf boxI3L78))) (.branch 2 (.branch 1 .skip (.leaf boxI3L79)) (.branch 2 (.branch 3 (.branch 0 .skip (.leaf boxI3L80)) (.leaf boxI3L81)) (.leaf boxI3L82)))) (.leaf boxI3L83))) (by decide +kernel)

def tiles3 : Tiling (shrink 20000 12000) :=
  (.branch 1 (.branch 0 (.branch 2 (.branch 3 (.branch 0 (.leaf boxI3L0) (.branch 2 (.leaf boxI3L1) (.branch 0 (.leaf boxI3L2) (.branch 1 (.leaf boxI3L3) .skip)))) (.branch 3 (.branch 3 (.branch 1 (.leaf boxI3L4) (.branch 0 (.leaf boxI3L5) (.branch 0 (.leaf boxI3L6) .skip))) (.leaf boxI3L7)) (.leaf boxI3L8))) (.branch 3 (.branch 0 (.leaf boxI3L9) (.branch 1 (.leaf boxI3L10) (.branch 0 (.branch 0 (.leaf boxI3L11) (.branch 3 (.leaf boxI3L12) (.branch 2 (.branch 0 (.leaf boxI3L13) .skip) (.leaf boxI3L14)))) .skip))) (.branch 3 (.branch 1 (.leaf boxI3L15) (.branch 1 (.leaf boxI3L16) (.branch 3 (.branch 2 (.branch 1 (.leaf boxI3L17) (.branch 3 (.branch 2 (.branch 0 (.leaf boxI3L18) .skip) (.leaf boxI3L19)) (.leaf boxI3L20))) (.leaf boxI3L21)) (.leaf boxI3L22)))) (.leaf boxI3L23)))) coverI3T0) (.branch 1 coverI3T1 (.leaf boxI3L84)))

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 5000 in
theorem tiling3 : (shrink 20000 12000).Verified := tiles3.verify (by decide +kernel)

end MaxTerm513

namespace MaxTerm513
open Tiling

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 5000 in
def coverI4T0 : Tiling (shrink 12000 9000) :=
  combine ⟨⟨⟨-821223516798976,854256110272512⟩,51539607552000,25769803776000⟩,⟨⟨-821223516798976,880025914048512⟩,51539607552000,51539607552000⟩⟩
    (.branch 0 (.branch 0 (.branch 0 (.leaf boxI4L0) (.branch 1 (.leaf boxI4L1) (.branch 2 (.leaf boxI4L2) (.leaf boxI4L3)))) (.branch 2 (.branch 3 (.branch 2 (.leaf boxI4L4) (.branch 0 (.leaf boxI4L5) (.branch 1 (.leaf boxI4L6) .skip))) (.branch 3 (.branch 3 (.branch 1 (.leaf boxI4L7) .skip) (.leaf boxI4L8)) (.leaf boxI4L9))) (.branch 3 (.branch 1 (.leaf boxI4L10) .skip) (.branch 1 (.leaf boxI4L11) .skip)))) (.branch 3 (.branch 2 (.branch 2 (.leaf boxI4L12) (.branch 1 (.leaf boxI4L13) (.branch 0 .skip (.leaf boxI4L14)))) (.branch 0 (.branch 1 (.branch 1 (.leaf boxI4L15) (.leaf boxI4L16)) .skip) (.leaf boxI4L17))) (.branch 3 (.branch 0 (.branch 2 (.branch 3 (.branch 1 (.leaf boxI4L18) .skip) (.leaf boxI4L19)) (.branch 2 (.branch 0 (.branch 3 (.branch 2 (.branch 0 (.branch 3 (.branch 2 (.leaf boxI4L20) (.leaf boxI4L21)) (.leaf boxI4L22)) (.leaf boxI4L23)) (.leaf boxI4L24)) (.leaf boxI4L25)) (.leaf boxI4L26)) (.leaf boxI4L27))) (.leaf boxI4L28)) (.leaf boxI4L29)))) (by decide +kernel)

def tiles4 : Tiling (shrink 12000 9000) :=
  (.branch 1 coverI4T0 (.branch 1 (.branch 0 (.branch 1 (.branch 2 (.branch 3 (.branch 0 (.leaf boxI4L30) .skip) (.branch 3 (.branch 0 (.leaf boxI4L31) .skip) (.leaf boxI4L32))) (.branch 3 (.branch 2 (.branch 0 (.leaf boxI4L33) .skip) (.leaf boxI4L34)) (.branch 3 (.branch 3 (.branch 2 (.branch 0 (.leaf boxI4L35) .skip) (.leaf boxI4L36)) (.leaf boxI4L37)) (.leaf boxI4L38)))) (.branch 3 (.leaf boxI4L39) (.branch 2 (.branch 1 (.branch 0 (.leaf boxI4L40) .skip) (.leaf boxI4L41)) (.branch 2 (.branch 1 (.branch 2 (.branch 0 (.leaf boxI4L42) .skip) (.leaf boxI4L43)) (.leaf boxI4L44)) (.leaf boxI4L45))))) (.branch 0 .skip (.leaf boxI4L46))) (.leaf boxI4L47)))

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 5000 in
theorem tiling4 : (shrink 12000 9000).Verified := tiles4.verify (by decide +kernel)

end MaxTerm513

namespace MaxTerm513
open Tiling

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 5000 in
def coverI5T0 : Tiling (shrink 9000 6000) :=
  combine ⟨⟨⟨-840550869630976,860698561216512⟩,19327352832000,19327352832000⟩,⟨⟨-821223516798976,880025914048512⟩,38654705664000,38654705664000⟩⟩
    (.branch 2 (.branch 3 (.branch 0 (.leaf boxI5L0) (.branch 2 (.leaf boxI5L1) (.branch 0 (.leaf boxI5L2) (.branch 1 (.leaf boxI5L3) .skip)))) (.branch 3 (.branch 3 (.branch 2 (.leaf boxI5L4) (.branch 0 (.leaf boxI5L5) (.branch 1 (.leaf boxI5L6) (.branch 1 (.leaf boxI5L7) .skip)))) (.leaf boxI5L8)) (.leaf boxI5L9))) (.branch 3 (.branch 0 (.leaf boxI5L10) (.branch 0 (.branch 3 (.leaf boxI5L11) (.branch 1 (.leaf boxI5L12) (.branch 2 (.branch 0 (.leaf boxI5L13) .skip) (.leaf boxI5L14)))) (.branch 3 (.leaf boxI5L15) (.branch 2 (.branch 1 (.leaf boxI5L16) .skip) (.leaf boxI5L17))))) (.branch 3 (.branch 1 (.leaf boxI5L18) (.branch 1 (.leaf boxI5L19) (.branch 3 (.branch 2 (.branch 1 (.leaf boxI5L20) (.branch 3 (.branch 2 (.branch 1 (.leaf boxI5L21) (.branch 3 (.branch 2 (.branch 0 (.leaf boxI5L22) .skip) (.leaf boxI5L23)) (.leaf boxI5L24))) (.leaf boxI5L25)) (.leaf boxI5L26))) (.leaf boxI5L27)) (.leaf boxI5L28)))) (.leaf boxI5L29)))) (by decide +kernel)

def tiles5 : Tiling (shrink 9000 6000) :=
  (.branch 1 (.branch 0 coverI5T0 (.branch 2 (.branch 3 (.branch 2 (.leaf boxI5L30) (.branch 2 (.branch 1 (.leaf boxI5L31) (.branch 0 (.branch 3 (.leaf boxI5L32) (.branch 2 (.leaf boxI5L33) (.leaf boxI5L34))) (.leaf boxI5L35))) (.branch 3 (.leaf boxI5L36) (.branch 0 (.branch 1 (.leaf boxI5L37) (.branch 1 (.branch 1 (.leaf boxI5L38) .skip) .skip)) (.leaf boxI5L39))))) (.branch 3 (.branch 0 (.branch 3 (.branch 1 (.leaf boxI5L40) (.branch 0 .skip (.branch 3 (.branch 2 (.leaf boxI5L41) (.leaf boxI5L42)) (.leaf boxI5L43)))) (.leaf boxI5L44)) (.leaf boxI5L45)) (.leaf boxI5L46))) (.branch 3 (.branch 0 (.branch 1 (.leaf boxI5L47) (.branch 2 (.branch 3 (.leaf boxI5L48) (.branch 1 (.branch 1 (.leaf boxI5L49) .skip) .skip)) (.leaf boxI5L50))) (.leaf boxI5L51)) (.leaf boxI5L52)))) (.branch 1 (.branch 0 (.branch 1 (.branch 3 (.branch 2 (.branch 0 (.leaf boxI5L53) .skip) (.branch 2 (.branch 0 (.leaf boxI5L54) .skip) (.leaf boxI5L55))) (.branch 3 (.branch 2 (.branch 3 (.branch 0 (.leaf boxI5L56) .skip) (.leaf boxI5L57)) (.branch 2 (.branch 3 (.branch 0 (.leaf boxI5L58) .skip) (.leaf boxI5L59)) (.leaf boxI5L60))) (.leaf boxI5L61))) (.branch 2 (.branch 3 (.leaf boxI5L62) (.leaf boxI5L63)) (.branch 2 (.branch 3 (.leaf boxI5L64) (.leaf boxI5L65)) (.leaf boxI5L66)))) (.branch 0 (.branch 1 .skip (.branch 0 .skip (.leaf boxI5L67))) (.leaf boxI5L68))) (.leaf boxI5L69)))

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 5000 in
theorem tiling5 : (shrink 9000 6000).Verified := tiles5.verify (by decide +kernel)

end MaxTerm513

namespace MaxTerm513
open Tiling

def tiles6 : Tiling (shrink 6000 4000) :=
  (.branch 0 (.branch 1 (.branch 3 (.branch 2 (.branch 0 (.leaf boxI6L0) (.branch 2 (.leaf boxI6L1) (.leaf boxI6L2))) (.branch 0 (.leaf boxI6L3) (.branch 1 (.leaf boxI6L4) (.branch 0 (.leaf boxI6L5) .skip)))) (.branch 3 (.branch 2 (.branch 1 (.leaf boxI6L6) (.leaf boxI6L7)) (.leaf boxI6L8)) (.leaf boxI6L9))) (.branch 3 (.branch 1 (.branch 2 (.branch 1 (.branch 0 (.leaf boxI6L10) .skip) (.leaf boxI6L11)) (.branch 0 (.leaf boxI6L12) (.leaf boxI6L13))) (.leaf boxI6L14)) (.branch 2 (.branch 2 (.leaf boxI6L15) (.branch 0 (.leaf boxI6L16) (.leaf boxI6L17))) (.branch 2 (.branch 0 (.leaf boxI6L18) (.leaf boxI6L19)) (.leaf boxI6L20))))) (.branch 1 (.branch 2 (.branch 3 (.branch 2 (.leaf boxI6L21) (.branch 0 (.branch 1 (.leaf boxI6L22) (.leaf boxI6L23)) (.leaf boxI6L24))) (.branch 3 (.branch 2 (.leaf boxI6L25) (.leaf boxI6L26)) (.leaf boxI6L27))) (.branch 3 (.branch 2 (.branch 0 (.branch 1 (.leaf boxI6L28) (.leaf boxI6L29)) (.leaf boxI6L30)) (.leaf boxI6L31)) (.leaf boxI6L32))) (.branch 1 (.branch 0 (.branch 2 (.branch 3 (.leaf boxI6L33) (.leaf boxI6L34)) (.leaf boxI6L35)) (.leaf boxI6L36)) (.leaf boxI6L37))))

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 5000 in
theorem tiling6 : (shrink 6000 4000).Verified := tiles6.verify (by decide +kernel)

end MaxTerm513

namespace MaxTerm513
open Tiling

def tiles7 : Tiling (shrink 4000 0) :=
  (.leaf boxI7L0)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 5000 in
theorem tiling7 : (shrink 4000 0).Verified := tiles7.verify (by decide +kernel)

end MaxTerm513
