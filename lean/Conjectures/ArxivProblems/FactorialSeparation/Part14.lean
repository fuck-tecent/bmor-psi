import Conjectures.ArxivProblems.FactorialSeparation.Part13

namespace FactorialSeparation
open Nat

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7013Check3584 : maskChunkCheck 7013 mask7013 3584 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7013Check4096 : maskChunkCheck 7013 mask7013 4096 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7013Check4608 : maskChunkCheck 7013 mask7013 4608 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7013Check5120 : maskChunkCheck 7013 mask7013 5120 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7013Check5632 : maskChunkCheck 7013 mask7013 5632 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7013Check6144 : maskChunkCheck 7013 mask7013 6144 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7013Check6656 : maskChunkCheck 7013 mask7013 6656 357 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7013Correct : maskCertificate 7013 mask7013 := by
  intro t
  have htop := t.isLt
  change mask7013.testBit (t.val*t.val % 7013) = true
  by_cases hb3584 : t.val < 3584
  ·
    by_cases hb1536 : t.val < 1536
    ·
      by_cases hb512 : t.val < 512
      ·
        exact maskChunk_correct mask7013Check0 (by omega) (by omega)
      ·
        by_cases hb1024 : t.val < 1024
        ·
          exact maskChunk_correct mask7013Check512 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7013Check1024 (by omega) (by omega)
    ·
      by_cases hb2560 : t.val < 2560
      ·
        by_cases hb2048 : t.val < 2048
        ·
          exact maskChunk_correct mask7013Check1536 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7013Check2048 (by omega) (by omega)
      ·
        by_cases hb3072 : t.val < 3072
        ·
          exact maskChunk_correct mask7013Check2560 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7013Check3072 (by omega) (by omega)
  ·
    by_cases hb5120 : t.val < 5120
    ·
      by_cases hb4096 : t.val < 4096
      ·
        exact maskChunk_correct mask7013Check3584 (by omega) (by omega)
      ·
        by_cases hb4608 : t.val < 4608
        ·
          exact maskChunk_correct mask7013Check4096 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7013Check4608 (by omega) (by omega)
    ·
      by_cases hb6144 : t.val < 6144
      ·
        by_cases hb5632 : t.val < 5632
        ·
          exact maskChunk_correct mask7013Check5120 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7013Check5632 (by omega) (by omega)
      ·
        by_cases hb6656 : t.val < 6656
        ·
          exact maskChunk_correct mask7013Check6144 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7013Check6656 (by omega) (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def mask7019 : ℕ := 2304659785802425634832684472133717717835516465918763347050816145408292292901712691451337199452831161556383680813801189636472771131073598140470861186636794639310050843161706111445511841470445416651546894661868485699407890799521147181007774816355411782275658253019528762468249254676448409372474875035791863178988886326223491187111834792673673908983106002133914993595894484360382138234921921593420222735727896351636748657319772756259699646266759792841362071536543145124735759199813734138853480869617887923661305193605667948985601723650586095064722324536078531720188651431826416666205561825961428343083974588367943088381267033817367374785103968446586763373466999081124316511469839662691559675932079345474787207687953032810575137991295674028476437858406009612107623140764981991195697459135783822937988624293522792711403511992966641896628717892262736637391813676791413405070626261306471923181235458182409599119277953214564362533932497571858791912163524125627977799044432631104808678674469725571168974358552245279950022849038777248932682805938283960794911235443119104499404479237314529649926958453563527518172254810190166768191329098199888721593925641666769051065043615075512640309273177571203348012659025692888951612722255809023902667976724243119029533091806296002135471089034962134423536311715207357944022186453158221361351322359019938617982848839970418815203417362401906157600284114605049221514968720595972074084309296274615362292080295604260588074599614898139145665813542432144254796166833687877237649679892537658621783309993719952558198591319759764239983258048371252873914573856530103600922546617956161835018997158120309927316957950763533734649868743882341292619685526375909034271799246374642320744519965655473373249637614122956133704329770938816934358899721592670754253044196209263336829332271230330469085733439863331706328260974545271607361791767798017926469232883724955526319510689177811778816436203076447740626471073028841542220835945023925816416250801374193838751025864563737159831655625610515537110875562389798296063745203757672026031073844583548875725035568144052621660084883920430137356473554870269587993275

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7019Check0 : maskChunkCheck 7019 mask7019 0 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7019Check512 : maskChunkCheck 7019 mask7019 512 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7019Check1024 : maskChunkCheck 7019 mask7019 1024 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7019Check1536 : maskChunkCheck 7019 mask7019 1536 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7019Check2048 : maskChunkCheck 7019 mask7019 2048 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7019Check2560 : maskChunkCheck 7019 mask7019 2560 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7019Check3072 : maskChunkCheck 7019 mask7019 3072 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7019Check3584 : maskChunkCheck 7019 mask7019 3584 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7019Check4096 : maskChunkCheck 7019 mask7019 4096 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7019Check4608 : maskChunkCheck 7019 mask7019 4608 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7019Check5120 : maskChunkCheck 7019 mask7019 5120 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7019Check5632 : maskChunkCheck 7019 mask7019 5632 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7019Check6144 : maskChunkCheck 7019 mask7019 6144 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7019Check6656 : maskChunkCheck 7019 mask7019 6656 363 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7019Correct : maskCertificate 7019 mask7019 := by
  intro t
  have htop := t.isLt
  change mask7019.testBit (t.val*t.val % 7019) = true
  by_cases hb3584 : t.val < 3584
  ·
    by_cases hb1536 : t.val < 1536
    ·
      by_cases hb512 : t.val < 512
      ·
        exact maskChunk_correct mask7019Check0 (by omega) (by omega)
      ·
        by_cases hb1024 : t.val < 1024
        ·
          exact maskChunk_correct mask7019Check512 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7019Check1024 (by omega) (by omega)
    ·
      by_cases hb2560 : t.val < 2560
      ·
        by_cases hb2048 : t.val < 2048
        ·
          exact maskChunk_correct mask7019Check1536 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7019Check2048 (by omega) (by omega)
      ·
        by_cases hb3072 : t.val < 3072
        ·
          exact maskChunk_correct mask7019Check2560 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7019Check3072 (by omega) (by omega)
  ·
    by_cases hb5120 : t.val < 5120
    ·
      by_cases hb4096 : t.val < 4096
      ·
        exact maskChunk_correct mask7019Check3584 (by omega) (by omega)
      ·
        by_cases hb4608 : t.val < 4608
        ·
          exact maskChunk_correct mask7019Check4096 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7019Check4608 (by omega) (by omega)
    ·
      by_cases hb6144 : t.val < 6144
      ·
        by_cases hb5632 : t.val < 5632
        ·
          exact maskChunk_correct mask7019Check5120 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7019Check5632 (by omega) (by omega)
      ·
        by_cases hb6656 : t.val < 6656
        ·
          exact maskChunk_correct mask7019Check6144 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7019Check6656 (by omega) (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def mask7027 : ℕ := 894773149787154513081716717995212428882820120148534213909761010006958498527005101230623175320936791905493790464470489546530982835432135091529112172458394621526586024203735224278359873195132820703527398653877914643341933058259570649916580825072841262992748388012759149187987696960178229024461962376029920347035747905989532435538743756239176334827851818430620530948555336900991958712248338504165183230148988553808502037642428580343836668159381968471689061246120724419693034629748790669246417177229353970740603706605550170968229965380670276601054243900163343726638400078358918535602779313836721118157257286335935553375418219339681140393267876453289267679156397215026900240613226706099806120741166522859046156634958761170984515644538102367847557692431578289880655050422443797934340858771285099373031754089913259933794240141214732187241383324419943154937884472901413795958088245081687591573819685518417047805732216793886678806185922977444227787843329471308939702349248590853192562052984427785840050805616591745880957403221189596034079464525668844946815559546553497209339381463793328984742693324693236468610790310045589603256829598244455257567910834268077799241374891278022070000072646041466059624665235794823700650394830585467457894795509025819071710393585034718616383836184209902094409932453735739629913232882572154629233562835875825204251511555159778014575915028840175498242828836865787777577561849807576138500285887533238675960287422216358848213663429056731957699310489695250875748791898501583522142637511187039090846126977187244763028268583960903331770552606769890259218261781809631090597414785435215140205554252385019412863545425795904355875564685106012627264066666378820623594419241635671234346582261102171309662754457685593035687731461301031869754122392219899298850646625423028565289099019561908744830227244815174929516338635290487222874311081309927157463650497356846753239573538246646291533901901089359820899718486013463872880775976647544198883553005167629451409684958766779853275779138531346201164289465232840702343488203586637956637999852783264780056050371897908880501795033742162300879872578326853214357522131

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7027Check0 : maskChunkCheck 7027 mask7027 0 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7027Check512 : maskChunkCheck 7027 mask7027 512 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7027Check1024 : maskChunkCheck 7027 mask7027 1024 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7027Check1536 : maskChunkCheck 7027 mask7027 1536 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7027Check2048 : maskChunkCheck 7027 mask7027 2048 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7027Check2560 : maskChunkCheck 7027 mask7027 2560 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7027Check3072 : maskChunkCheck 7027 mask7027 3072 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7027Check3584 : maskChunkCheck 7027 mask7027 3584 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7027Check4096 : maskChunkCheck 7027 mask7027 4096 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7027Check4608 : maskChunkCheck 7027 mask7027 4608 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7027Check5120 : maskChunkCheck 7027 mask7027 5120 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7027Check5632 : maskChunkCheck 7027 mask7027 5632 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7027Check6144 : maskChunkCheck 7027 mask7027 6144 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7027Check6656 : maskChunkCheck 7027 mask7027 6656 371 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7027Correct : maskCertificate 7027 mask7027 := by
  intro t
  have htop := t.isLt
  change mask7027.testBit (t.val*t.val % 7027) = true
  by_cases hb3584 : t.val < 3584
  ·
    by_cases hb1536 : t.val < 1536
    ·
      by_cases hb512 : t.val < 512
      ·
        exact maskChunk_correct mask7027Check0 (by omega) (by omega)
      ·
        by_cases hb1024 : t.val < 1024
        ·
          exact maskChunk_correct mask7027Check512 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7027Check1024 (by omega) (by omega)
    ·
      by_cases hb2560 : t.val < 2560
      ·
        by_cases hb2048 : t.val < 2048
        ·
          exact maskChunk_correct mask7027Check1536 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7027Check2048 (by omega) (by omega)
      ·
        by_cases hb3072 : t.val < 3072
        ·
          exact maskChunk_correct mask7027Check2560 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7027Check3072 (by omega) (by omega)
  ·
    by_cases hb5120 : t.val < 5120
    ·
      by_cases hb4096 : t.val < 4096
      ·
        exact maskChunk_correct mask7027Check3584 (by omega) (by omega)
      ·
        by_cases hb4608 : t.val < 4608
        ·
          exact maskChunk_correct mask7027Check4096 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7027Check4608 (by omega) (by omega)
    ·
      by_cases hb6144 : t.val < 6144
      ·
        by_cases hb5632 : t.val < 5632
        ·
          exact maskChunk_correct mask7027Check5120 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7027Check5632 (by omega) (by omega)
      ·
        by_cases hb6656 : t.val < 6656
        ·
          exact maskChunk_correct mask7027Check6144 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7027Check6656 (by omega) (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def mask7039 : ℕ := 1327475555934222091171938090532102812906894793871107488523590765024454319589805879225551843863921775900142853788974210280614663532247527182769823682591801114436662418478571745710922875717250589067207075084988950179739787619555268161738274893164574867655421549878555008333296153766702926143831216811113971532641580071860022764941462472235683075699319384252644640946661829225277653258642954477198428622838080114057708568114526416117304404264375183503486495231064344995698874063699424460407363134378437099971077554716568780019667092956030240617752704219982261606960105474383792246596961319917920641644711552546096016406016066152734432624484242182537016234268351000712941110042423539284344431643309470191016314037257058473382934153403176630181017224499533185355025498757022366439903792330424925105485634613044805882890953954556568444299949624948860711558420661413207593527355900833581165627668963514438901871864251524263432700762203325545902616166817422777119757306861563898841716762461644761401214270532292097739830485337238836028515376535073942644527537828309570551283407404089035636050383485762993812089188712384953971134209039227244142454011993273248049196764708236129499966364806740858068138963897011929323684478156629963235658886950950084088394945618932584316826968709427468061387052004011016273304212599227556523098824876877673184758163317516961238537781102464663263720861257261791336385009499954526605300191286153721498858048027940112221508344324067335425262971644724746804203922606389854589369591941050913894271753679690134808343497120156987093887695425037492837016851126962617739485558378568689147339258054484731142342243917482154237742732152851445596548928986725721454062553919074702923345592690484111909219165954689875171941100488884449595549153883155593778536715791428087044660232270059732873323168804665269290359176401984394533204124692669145568122561939535830416206332677396224314070012089922221773118760936505858672489216381497433056698869827841306432586422362894866304485605155778512560296553630070176053692444862028293182534092689602331044250513472649556522218632811266658842098144585587873952678165286711

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7039Check0 : maskChunkCheck 7039 mask7039 0 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7039Check512 : maskChunkCheck 7039 mask7039 512 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7039Check1024 : maskChunkCheck 7039 mask7039 1024 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7039Check1536 : maskChunkCheck 7039 mask7039 1536 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7039Check2048 : maskChunkCheck 7039 mask7039 2048 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7039Check2560 : maskChunkCheck 7039 mask7039 2560 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7039Check3072 : maskChunkCheck 7039 mask7039 3072 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7039Check3584 : maskChunkCheck 7039 mask7039 3584 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7039Check4096 : maskChunkCheck 7039 mask7039 4096 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7039Check4608 : maskChunkCheck 7039 mask7039 4608 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7039Check5120 : maskChunkCheck 7039 mask7039 5120 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7039Check5632 : maskChunkCheck 7039 mask7039 5632 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7039Check6144 : maskChunkCheck 7039 mask7039 6144 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7039Check6656 : maskChunkCheck 7039 mask7039 6656 383 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7039Correct : maskCertificate 7039 mask7039 := by
  intro t
  have htop := t.isLt
  change mask7039.testBit (t.val*t.val % 7039) = true
  by_cases hb3584 : t.val < 3584
  ·
    by_cases hb1536 : t.val < 1536
    ·
      by_cases hb512 : t.val < 512
      ·
        exact maskChunk_correct mask7039Check0 (by omega) (by omega)
      ·
        by_cases hb1024 : t.val < 1024
        ·
          exact maskChunk_correct mask7039Check512 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7039Check1024 (by omega) (by omega)
    ·
      by_cases hb2560 : t.val < 2560
      ·
        by_cases hb2048 : t.val < 2048
        ·
          exact maskChunk_correct mask7039Check1536 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7039Check2048 (by omega) (by omega)
      ·
        by_cases hb3072 : t.val < 3072
        ·
          exact maskChunk_correct mask7039Check2560 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7039Check3072 (by omega) (by omega)
  ·
    by_cases hb5120 : t.val < 5120
    ·
      by_cases hb4096 : t.val < 4096
      ·
        exact maskChunk_correct mask7039Check3584 (by omega) (by omega)
      ·
        by_cases hb4608 : t.val < 4608
        ·
          exact maskChunk_correct mask7039Check4096 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7039Check4608 (by omega) (by omega)
    ·
      by_cases hb6144 : t.val < 6144
      ·
        by_cases hb5632 : t.val < 5632
        ·
          exact maskChunk_correct mask7039Check5120 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7039Check5632 (by omega) (by omega)
      ·
        by_cases hb6656 : t.val < 6656
        ·
          exact maskChunk_correct mask7039Check6144 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7039Check6656 (by omega) (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def mask7043 : ℕ := 44095502502259493452004274296672902504881384694604839184547995708956415238712181276581106117264018417041147245700073335343534406128404929849098570275695957862472138350883484751811370708587692230906399991216565492132763573373740512806659500665914327495221021590941808351828314446013348965361077507247579594038279573307180162506945467128642046182492456233964790836316278237228822088912928322692203587762376958821880474758232943731473552412097985921131162662466813532373650613520253228655782118117295261631569230265861164580176124238155930351391816094808200752820661624536351443884353541802060359059457428033797448606929007508717070806614650281776266106328267651402257848347074611413606080121582981033633995791162162020273718552548777018471812010759137188992522872085986138486564814007194786961703654839524284681224889039765371546470442610193282730539573732328984933057877611214901567595575169636699933543853972082622893097497511900506514300686388594228297556096377485179694596136212607492713494992520796017570706330309363508341217906394916001478822714146109420352343369551974495143269269567650243883580322394874749258503460652137238114582794878204353223220864812314548922357194964129200304910583974527097329577798756266158077074815259179867414762264135882228344694479676057676490204294229233483583925138126282484964433789316455591114989552462431712319867257718110906241889900090275496232126784910935267019310827093739776588622794998922528655031581077550621362591698313675765849579640437100779158700235452560778022239188889298784766230658222130178067217053537202942337846085110834935547600680766387934539093589943554118201377908019776132903504310995522597095794402145282939710693097216468034201881919360361313341137969981127685232839445189048751677235495113953608606702501002400970524903485436955950450457261512686736719698922701031200788028463409200417135363613266946577909344299916734037500324061989793861032179389816079625363584484106537081556949163770827383521444525635770586064309842117528084842799017250634904748282465062807673708568666754800943072809119976469607180256228101381604147155335436012307862912841040885275

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7043Check0 : maskChunkCheck 7043 mask7043 0 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7043Check512 : maskChunkCheck 7043 mask7043 512 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7043Check1024 : maskChunkCheck 7043 mask7043 1024 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7043Check1536 : maskChunkCheck 7043 mask7043 1536 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7043Check2048 : maskChunkCheck 7043 mask7043 2048 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7043Check2560 : maskChunkCheck 7043 mask7043 2560 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7043Check3072 : maskChunkCheck 7043 mask7043 3072 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7043Check3584 : maskChunkCheck 7043 mask7043 3584 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7043Check4096 : maskChunkCheck 7043 mask7043 4096 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7043Check4608 : maskChunkCheck 7043 mask7043 4608 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7043Check5120 : maskChunkCheck 7043 mask7043 5120 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7043Check5632 : maskChunkCheck 7043 mask7043 5632 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7043Check6144 : maskChunkCheck 7043 mask7043 6144 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7043Check6656 : maskChunkCheck 7043 mask7043 6656 387 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7043Correct : maskCertificate 7043 mask7043 := by
  intro t
  have htop := t.isLt
  change mask7043.testBit (t.val*t.val % 7043) = true
  by_cases hb3584 : t.val < 3584
  ·
    by_cases hb1536 : t.val < 1536
    ·
      by_cases hb512 : t.val < 512
      ·
        exact maskChunk_correct mask7043Check0 (by omega) (by omega)
      ·
        by_cases hb1024 : t.val < 1024
        ·
          exact maskChunk_correct mask7043Check512 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7043Check1024 (by omega) (by omega)
    ·
      by_cases hb2560 : t.val < 2560
      ·
        by_cases hb2048 : t.val < 2048
        ·
          exact maskChunk_correct mask7043Check1536 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7043Check2048 (by omega) (by omega)
      ·
        by_cases hb3072 : t.val < 3072
        ·
          exact maskChunk_correct mask7043Check2560 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7043Check3072 (by omega) (by omega)
  ·
    by_cases hb5120 : t.val < 5120
    ·
      by_cases hb4096 : t.val < 4096
      ·
        exact maskChunk_correct mask7043Check3584 (by omega) (by omega)
      ·
        by_cases hb4608 : t.val < 4608
        ·
          exact maskChunk_correct mask7043Check4096 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7043Check4608 (by omega) (by omega)
    ·
      by_cases hb6144 : t.val < 6144
      ·
        by_cases hb5632 : t.val < 5632
        ·
          exact maskChunk_correct mask7043Check5120 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7043Check5632 (by omega) (by omega)
      ·
        by_cases hb6656 : t.val < 6656
        ·
          exact maskChunk_correct mask7043Check6144 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7043Check6656 (by omega) (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def mask7057 : ℕ := 2260288918529398462701133003487235274297110768090047679708200404563220530601871478759362146239107661997972166542525991940221011749989918895316699186503762063414615437783004565142700987385146274296698536245962529343137032088221884499286406528701395500827589307375910994103592698722878320927843603686341604225795287730020471397860943553302229579412481084334919944623074964483698036462290747849818723996581006531562253046532292339851803783788368223348235454150060668749435398396163485877123373491271635076341068673959299109493272120218465846619387861246585982885269490755083120300877192103796932542524551245652634800826200785775647313425628556410455473167103303996798600773761991681711396588991580444396917795828990648118892786498623320393320546597724744574880273559542891426582908944390096118014383399889239265948172507039254199611851487002801208847421105161115626207704472749261332342511563316807430905094483325482332194294843951169239468682067789031976678293782540371036703571670490991491116264631335701988809981679584278709186905924655530862944297593990154512599212549935193740089544946465623870396599637589346422684775364629530917125498343581930085912456954567368180737402564639970926720680788878291884801398272965267767622183833874739544972149738855761460089897635008953657572154718346651756359364932566937116098283201319376287144134529424380593098075704398356995548941727217169178502680788234786546636175080120867563842426617049181094718431214665150663943651147019185430646350363332295312070821775809786285049102649380143231358958415850576705991189648932318871906593599367163613694398211857995951290930514181790962228873443580322257872711825583528149714606939456395395121905916348276346880207288502403772033459044428341206028581942837544062885129197372689410857433815500076776833395740437916292139041127233363653156188959593082211815019880219213173363033477616234457163066155678789547534054945887377712728779762533846598977564721319646520833911171353453716984927157535635457936279012734537817842661047406802635556366017633316962498347200878702076831833658263139812194085214282084507887331860598792118592600644857880859615

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7057Check0 : maskChunkCheck 7057 mask7057 0 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7057Check512 : maskChunkCheck 7057 mask7057 512 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7057Check1024 : maskChunkCheck 7057 mask7057 1024 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7057Check1536 : maskChunkCheck 7057 mask7057 1536 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7057Check2048 : maskChunkCheck 7057 mask7057 2048 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7057Check2560 : maskChunkCheck 7057 mask7057 2560 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7057Check3072 : maskChunkCheck 7057 mask7057 3072 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7057Check3584 : maskChunkCheck 7057 mask7057 3584 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7057Check4096 : maskChunkCheck 7057 mask7057 4096 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7057Check4608 : maskChunkCheck 7057 mask7057 4608 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7057Check5120 : maskChunkCheck 7057 mask7057 5120 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7057Check5632 : maskChunkCheck 7057 mask7057 5632 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7057Check6144 : maskChunkCheck 7057 mask7057 6144 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7057Check6656 : maskChunkCheck 7057 mask7057 6656 401 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7057Correct : maskCertificate 7057 mask7057 := by
  intro t
  have htop := t.isLt
  change mask7057.testBit (t.val*t.val % 7057) = true
  by_cases hb3584 : t.val < 3584
  ·
    by_cases hb1536 : t.val < 1536
    ·
      by_cases hb512 : t.val < 512
      ·
        exact maskChunk_correct mask7057Check0 (by omega) (by omega)
      ·
        by_cases hb1024 : t.val < 1024
        ·
          exact maskChunk_correct mask7057Check512 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7057Check1024 (by omega) (by omega)
    ·
      by_cases hb2560 : t.val < 2560
      ·
        by_cases hb2048 : t.val < 2048
        ·
          exact maskChunk_correct mask7057Check1536 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7057Check2048 (by omega) (by omega)
      ·
        by_cases hb3072 : t.val < 3072
        ·
          exact maskChunk_correct mask7057Check2560 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7057Check3072 (by omega) (by omega)
  ·
    by_cases hb5120 : t.val < 5120
    ·
      by_cases hb4096 : t.val < 4096
      ·
        exact maskChunk_correct mask7057Check3584 (by omega) (by omega)
      ·
        by_cases hb4608 : t.val < 4608
        ·
          exact maskChunk_correct mask7057Check4096 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7057Check4608 (by omega) (by omega)
    ·
      by_cases hb6144 : t.val < 6144
      ·
        by_cases hb5632 : t.val < 5632
        ·
          exact maskChunk_correct mask7057Check5120 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7057Check5632 (by omega) (by omega)
      ·
        by_cases hb6656 : t.val < 6656
        ·
          exact maskChunk_correct mask7057Check6144 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7057Check6656 (by omega) (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def mask7069 : ℕ := 6903711988862605483580148468725659768892772134197566862826852320450157664554043318318159313906236660962130819846301511039036721710506905700940308096184656734130430916676081279482811408939172134248551774081547387783601143426306468576752124168062085328654165623164791778373174173570766923164421414397539889976733809910086224629251455541156707567234504512110186405030869695923965604059635486068449611144266175090953032660257465409063690901873958915035141930369877180117087389481332450686665641294829850542669719908505620265464945719742422632607639905620492578372107014094776865022696250478873382991867796314209964970015331607597605717787990192396115072585475214748515421753820408732652575657574994604825008418594742086815669241905495357835718159395969903226980508338450239602270845902575131893410467737466313339666740401878245129738444360273231136405227752133134059787390032675181857415641990365989403350969468787216237877427383430701851610930647922266085587506353574251771487336300839430215493500986405617126215791777371267228248893211558216152959643026653385538546152204403986962920531332454958472532027760266939933067507792839430710505135348127808458333586018652110459175252806468615346893749373846220205532069910881184079039692106328721674861714815742647225825266213855028007915043626644155898856809335321082048132228391739622663838999364328566964876042537534452790205777746071830393460243653391618561599996137309721919479568077672751962066670941800613741340360371883705097314624090198715192036541334619358197924311740722175299618882901513483143293126716422039967081597271291289058607863105230855837442663280332721630254080105526686722839872612242267543917149538340881095372026014989303997784603576127066800286833381643798215393270076702138094015871119798581929350700711620469448374565494663518556262908121495739357445706804793279862447846885356672319228343683536229993109190233704379064431012041165236630646675424806882584988529525738942215737115432479447838912344812283179174357685127597605753927123184536794764933226747731771508351174896802850325322672428694858431133590639854209758094344600971555571544741822180256187544123

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7069Check0 : maskChunkCheck 7069 mask7069 0 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7069Check512 : maskChunkCheck 7069 mask7069 512 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7069Check1024 : maskChunkCheck 7069 mask7069 1024 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7069Check1536 : maskChunkCheck 7069 mask7069 1536 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7069Check2048 : maskChunkCheck 7069 mask7069 2048 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7069Check2560 : maskChunkCheck 7069 mask7069 2560 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7069Check3072 : maskChunkCheck 7069 mask7069 3072 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7069Check3584 : maskChunkCheck 7069 mask7069 3584 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7069Check4096 : maskChunkCheck 7069 mask7069 4096 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7069Check4608 : maskChunkCheck 7069 mask7069 4608 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7069Check5120 : maskChunkCheck 7069 mask7069 5120 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7069Check5632 : maskChunkCheck 7069 mask7069 5632 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7069Check6144 : maskChunkCheck 7069 mask7069 6144 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7069Check6656 : maskChunkCheck 7069 mask7069 6656 413 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7069Correct : maskCertificate 7069 mask7069 := by
  intro t
  have htop := t.isLt
  change mask7069.testBit (t.val*t.val % 7069) = true
  by_cases hb3584 : t.val < 3584
  ·
    by_cases hb1536 : t.val < 1536
    ·
      by_cases hb512 : t.val < 512
      ·
        exact maskChunk_correct mask7069Check0 (by omega) (by omega)
      ·
        by_cases hb1024 : t.val < 1024
        ·
          exact maskChunk_correct mask7069Check512 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7069Check1024 (by omega) (by omega)
    ·
      by_cases hb2560 : t.val < 2560
      ·
        by_cases hb2048 : t.val < 2048
        ·
          exact maskChunk_correct mask7069Check1536 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7069Check2048 (by omega) (by omega)
      ·
        by_cases hb3072 : t.val < 3072
        ·
          exact maskChunk_correct mask7069Check2560 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7069Check3072 (by omega) (by omega)
  ·
    by_cases hb5120 : t.val < 5120
    ·
      by_cases hb4096 : t.val < 4096
      ·
        exact maskChunk_correct mask7069Check3584 (by omega) (by omega)
      ·
        by_cases hb4608 : t.val < 4608
        ·
          exact maskChunk_correct mask7069Check4096 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7069Check4608 (by omega) (by omega)
    ·
      by_cases hb6144 : t.val < 6144
      ·
        by_cases hb5632 : t.val < 5632
        ·
          exact maskChunk_correct mask7069Check5120 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7069Check5632 (by omega) (by omega)
      ·
        by_cases hb6656 : t.val < 6656
        ·
          exact maskChunk_correct mask7069Check6144 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7069Check6656 (by omega) (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def mask7079 : ℕ := 78476894537396057349359688638689326509603104518094869768812214163361171300342010134869526796390813343759016614979291591427316367394296093903224395528409983121461042056222709068440599113786961530161103326298362780450718396304007139610284658005796809935605296515545518519197897068658501516236338457343083439545402075588224463053867788092583761608012811302087887140334049842221506344365393053153428672500920994451770587934653352645539596039846461901504060925277133376099536903418110527386137303991233639481413425064950208760319213942565182968184866750685013085227247265999353058548587997236111885658449492991217843904589410113144158819980680623937376091867692796683656600612088316965922827480644594257737360781294504543095080699329095668537186188101652910422066337234221027878698531610907524987629995166734789909152655902964170849806836685088415186546956034350123148700414380970072234856443911619126314951281874571591557704655541810360994370769830959452780717089803254886620250559993923026741082352664994504815628976481518607505570179920591715722941580950580634141864798446004600466699397750397157473944529178270857076810044432960965371955048908398307009356122950090031098474972961757142834211025198437919738793815917853779722301397416392413908215715031352796811405365110686166664728389220798671196284757142200217498138760475734349014723594561447395705268163468395997443616357668174764166059889673231543540454031756543268773991293556231313982125257845004764133269901621345131737473799705281437275732346878876769268962820962647255963111355950323239271447366905973686565146605075562937830211221588661092348092577118394097909988846300954387180603219562084230705753870987929210690599033544456025721734970139503055930564555134499161808902342947106010449795155576614975926195174405770543316797609718820311231288151691502034481807615415117383023547147683414209710366930623983021309692222759478511796718854041450096803065853327809241468113363209898847752057693264704167628803068588458080293143251827968016903213982429130095190489060827767462687356131215585330454471420593064382553111495694308713351773856995282216497984397103637112787672959

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7079Check0 : maskChunkCheck 7079 mask7079 0 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7079Check512 : maskChunkCheck 7079 mask7079 512 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7079Check1024 : maskChunkCheck 7079 mask7079 1024 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7079Check1536 : maskChunkCheck 7079 mask7079 1536 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7079Check2048 : maskChunkCheck 7079 mask7079 2048 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7079Check2560 : maskChunkCheck 7079 mask7079 2560 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7079Check3072 : maskChunkCheck 7079 mask7079 3072 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7079Check3584 : maskChunkCheck 7079 mask7079 3584 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7079Check4096 : maskChunkCheck 7079 mask7079 4096 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7079Check4608 : maskChunkCheck 7079 mask7079 4608 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7079Check5120 : maskChunkCheck 7079 mask7079 5120 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7079Check5632 : maskChunkCheck 7079 mask7079 5632 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7079Check6144 : maskChunkCheck 7079 mask7079 6144 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7079Check6656 : maskChunkCheck 7079 mask7079 6656 423 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7079Correct : maskCertificate 7079 mask7079 := by
  intro t
  have htop := t.isLt
  change mask7079.testBit (t.val*t.val % 7079) = true
  by_cases hb3584 : t.val < 3584
  ·
    by_cases hb1536 : t.val < 1536
    ·
      by_cases hb512 : t.val < 512
      ·
        exact maskChunk_correct mask7079Check0 (by omega) (by omega)
      ·
        by_cases hb1024 : t.val < 1024
        ·
          exact maskChunk_correct mask7079Check512 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7079Check1024 (by omega) (by omega)
    ·
      by_cases hb2560 : t.val < 2560
      ·
        by_cases hb2048 : t.val < 2048
        ·
          exact maskChunk_correct mask7079Check1536 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7079Check2048 (by omega) (by omega)
      ·
        by_cases hb3072 : t.val < 3072
        ·
          exact maskChunk_correct mask7079Check2560 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7079Check3072 (by omega) (by omega)
  ·
    by_cases hb5120 : t.val < 5120
    ·
      by_cases hb4096 : t.val < 4096
      ·
        exact maskChunk_correct mask7079Check3584 (by omega) (by omega)
      ·
        by_cases hb4608 : t.val < 4608
        ·
          exact maskChunk_correct mask7079Check4096 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7079Check4608 (by omega) (by omega)
    ·
      by_cases hb6144 : t.val < 6144
      ·
        by_cases hb5632 : t.val < 5632
        ·
          exact maskChunk_correct mask7079Check5120 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7079Check5632 (by omega) (by omega)
      ·
        by_cases hb6656 : t.val < 6656
        ·
          exact maskChunk_correct mask7079Check6144 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7079Check6656 (by omega) (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def mask7103 : ℕ := 5326790025587408930509677198060672604198501152859106363455608028262069565973619322245868112867873333607286772160091350770738668382699945725771499439839608394034303688124716320204440922460817612751726278622029395490586802578750877658943012029676140427278888314986961264385814011312426803367397470991386383437364491070348892199718863939466191771337900032115660781569521417792075281800869941379574945727976159897412740537185311845402022505197657726195225180195522976868311973810895726531976309327717340168710115094035448971482141171889266113921296302213027310663619591270033538431443649511818308352758756047356094884442730665284725073276963660072391121256238771189867456093885634511928177698035448091001232303146608993022573980475788420632750310033771390324477156575011564083739436828321775436936650583122203888011890633525769384434751059825094954566940273891659528022950383197153343184350559405447723748387453115889674074228959790058598490897883416057599069690513195753881549117836547116741292823770262390052333911423224327963988607759075838093849612648905474799370367126949535292622110702903948576388113353333702055896756425673222324688349938406001689562517543943513725065700389469724721755502277488460608134276129457635839474298705721466782626336631399633021667122241018139260233646459124007132387091653417922453539056792528147502184136560544539521732808981235294242671218042590946959638152765638935521474449477896235453123200914766553636182644041945163294737461218777540570961548194473016854894436961399053825422115168650786185552462024215181466283676431671282615590028109124296742369959710082215708107822176529283981131973162486182189840379298185238002589787182977650511256308885242639653035034263558928856683469296368034746324444165601045961613542584972137510752846156060321237724384924591146715238991150512217531686516530676293682801026884853933598900128918907203286165155599478018888173821857472439914854218007691487352204699073642980008755650173534731097212841843014218882131606581161217812566193669455610051143132708175473572984393648472030096302917815420240769980942923020294544305964602285003608470195220643399415039347694853087

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7103Check0 : maskChunkCheck 7103 mask7103 0 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7103Check512 : maskChunkCheck 7103 mask7103 512 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7103Check1024 : maskChunkCheck 7103 mask7103 1024 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7103Check1536 : maskChunkCheck 7103 mask7103 1536 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7103Check2048 : maskChunkCheck 7103 mask7103 2048 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7103Check2560 : maskChunkCheck 7103 mask7103 2560 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7103Check3072 : maskChunkCheck 7103 mask7103 3072 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7103Check3584 : maskChunkCheck 7103 mask7103 3584 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7103Check4096 : maskChunkCheck 7103 mask7103 4096 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7103Check4608 : maskChunkCheck 7103 mask7103 4608 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7103Check5120 : maskChunkCheck 7103 mask7103 5120 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7103Check5632 : maskChunkCheck 7103 mask7103 5632 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7103Check6144 : maskChunkCheck 7103 mask7103 6144 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7103Check6656 : maskChunkCheck 7103 mask7103 6656 447 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7103Correct : maskCertificate 7103 mask7103 := by
  intro t
  have htop := t.isLt
  change mask7103.testBit (t.val*t.val % 7103) = true
  by_cases hb3584 : t.val < 3584
  ·
    by_cases hb1536 : t.val < 1536
    ·
      by_cases hb512 : t.val < 512
      ·
        exact maskChunk_correct mask7103Check0 (by omega) (by omega)
      ·
        by_cases hb1024 : t.val < 1024
        ·
          exact maskChunk_correct mask7103Check512 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7103Check1024 (by omega) (by omega)
    ·
      by_cases hb2560 : t.val < 2560
      ·
        by_cases hb2048 : t.val < 2048
        ·
          exact maskChunk_correct mask7103Check1536 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7103Check2048 (by omega) (by omega)
      ·
        by_cases hb3072 : t.val < 3072
        ·
          exact maskChunk_correct mask7103Check2560 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7103Check3072 (by omega) (by omega)
  ·
    by_cases hb5120 : t.val < 5120
    ·
      by_cases hb4096 : t.val < 4096
      ·
        exact maskChunk_correct mask7103Check3584 (by omega) (by omega)
      ·
        by_cases hb4608 : t.val < 4608
        ·
          exact maskChunk_correct mask7103Check4096 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7103Check4608 (by omega) (by omega)
    ·
      by_cases hb6144 : t.val < 6144
      ·
        by_cases hb5632 : t.val < 5632
        ·
          exact maskChunk_correct mask7103Check5120 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7103Check5632 (by omega) (by omega)
      ·
        by_cases hb6656 : t.val < 6656
        ·
          exact maskChunk_correct mask7103Check6144 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7103Check6656 (by omega) (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def mask7109 : ℕ := 6522023656599704419435738831082720725964618501464775838797666363684215388060724086538322732541328275709850467015201484563173936993948493857236158280363436620069076406098595718119597578489859454584881342707872329878580004715679818527520916369566579052459337286402516431878640312870482221129067588007963832722631644632714236249189161627227479430131541916008921737778373583305822018741682701257364353156690777258814171715328228170056155400303502326948268459707899109219098511678543549722695050496638700717632428064418778267317992517225965140634050679518568719664465803602903320309534144985056334118761901623672374617903837648206659367779420587852824721847121541526597113030379564032756712216140114599808738530365732230837699763656703291997100788530695338784049255397345062826920621341054665265368421098546945593234122382099099052242383597059690171849356580147589497334719892435690165528344573450911670766076401853858018921486101817478481012226436169121608555884538863948136222933343718372480392530370930835787155914386824600805376282633396574299463691081154568963056628912162646687532751026405496303218115963100605267637739025874128794171799227325884684238495726668864232514136073269520650622713059468992629255757989265476815166453577866747839126484552214335404904223292051127377008489980289340120549469591995557854768653900606666610765183586388353129590602612942815870394145783462879273599200675577524389721156870513246048119707307130775173259248779465914480121189337299391339813589687502591534140966661577465187244561351754179453969832387750750592867971816493076175259372110297717044205383458544337658966166963809081399700653938497402029669402521056770133153906331492061796131337453174476394105697686569749306503867676326517757246763483105154877417961071065901305652943888690842184896183826510141691305639174539572634291799005984148655904945662469843509081190689130356507246797535664091540241105819808942638052765795825826493606499245941175283196150332999566816311890620352674416485622130536301727212236076099654453365039542650052507109941863723792235639361133714127290830511136795773803387991293741433213967230675267112992094722552182672115

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7109Check0 : maskChunkCheck 7109 mask7109 0 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7109Check512 : maskChunkCheck 7109 mask7109 512 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7109Check1024 : maskChunkCheck 7109 mask7109 1024 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7109Check1536 : maskChunkCheck 7109 mask7109 1536 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7109Check2048 : maskChunkCheck 7109 mask7109 2048 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7109Check2560 : maskChunkCheck 7109 mask7109 2560 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7109Check3072 : maskChunkCheck 7109 mask7109 3072 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7109Check3584 : maskChunkCheck 7109 mask7109 3584 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7109Check4096 : maskChunkCheck 7109 mask7109 4096 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7109Check4608 : maskChunkCheck 7109 mask7109 4608 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7109Check5120 : maskChunkCheck 7109 mask7109 5120 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7109Check5632 : maskChunkCheck 7109 mask7109 5632 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7109Check6144 : maskChunkCheck 7109 mask7109 6144 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7109Check6656 : maskChunkCheck 7109 mask7109 6656 453 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7109Correct : maskCertificate 7109 mask7109 := by
  intro t
  have htop := t.isLt
  change mask7109.testBit (t.val*t.val % 7109) = true
  by_cases hb3584 : t.val < 3584
  ·
    by_cases hb1536 : t.val < 1536
    ·
      by_cases hb512 : t.val < 512
      ·
        exact maskChunk_correct mask7109Check0 (by omega) (by omega)
      ·
        by_cases hb1024 : t.val < 1024
        ·
          exact maskChunk_correct mask7109Check512 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7109Check1024 (by omega) (by omega)
    ·
      by_cases hb2560 : t.val < 2560
      ·
        by_cases hb2048 : t.val < 2048
        ·
          exact maskChunk_correct mask7109Check1536 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7109Check2048 (by omega) (by omega)
      ·
        by_cases hb3072 : t.val < 3072
        ·
          exact maskChunk_correct mask7109Check2560 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7109Check3072 (by omega) (by omega)
  ·
    by_cases hb5120 : t.val < 5120
    ·
      by_cases hb4096 : t.val < 4096
      ·
        exact maskChunk_correct mask7109Check3584 (by omega) (by omega)
      ·
        by_cases hb4608 : t.val < 4608
        ·
          exact maskChunk_correct mask7109Check4096 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7109Check4608 (by omega) (by omega)
    ·
      by_cases hb6144 : t.val < 6144
      ·
        by_cases hb5632 : t.val < 5632
        ·
          exact maskChunk_correct mask7109Check5120 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7109Check5632 (by omega) (by omega)
      ·
        by_cases hb6656 : t.val < 6656
        ·
          exact maskChunk_correct mask7109Check6144 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7109Check6656 (by omega) (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def mask7121 : ℕ := 37037504293899312333991952990981384704078975120464768941037124206861380811006686058491083556653529553751493063992260714664057578174204353871147749933426482481449855070709817966665531221283995101895860956568001845007981370162434705890667970979622401356101618642135656922301226473910025138067500064996318171864113968784314369718088447133744986018533168026727559804149683517785611753917111681548093374552231740601328347095805781294693986599779178791555685324502180403217840366868845162770416038506290135387210134989619626400496826938049219110983855775017760005282308151588239213608509556436561601564346092595937451382420769856386176000991159998185440381679883624374238771505631118818965802638555099677618608421973891219511488734772039856314408115620368507133235797839295327380820840406689021708848447270524741754594779893709513631468499813525665421918975794153066419158376415588823821281881907959742599019376047753752756147917036452764595703273286610509753931580394973570951418496427677532441307578015309909148103678987238417919841387258836068200810381868826395990426803296475433905375360849091907718277205701562599483877945878327766721389650055513986827707502910221853377321912776806951519885846183259619864421260775945857423990270398339340557754043116959488023578704205896860545878826967617574781403391539371688675997767675608638910045688390022740340745985248060223896129378470976151328666218926235408550105676769332541337093409797779465330606039383032427293909517688949124250210587025236500902728787831813791715894110156031456690381442523367041386674121383485347245198221009043047162854560080191940551257897600079541044282221592610090292089010901344141961994687867132204771663997407852762146863605983012982279946278802119875693197768278187338404724897415653806248025868085303420350016853637240319232325855817524986716671555272757430885455262844033731144391303476563527474517145438795758385841038138944292826186181794710291137968737314564880760003118159432242700698070433772847789700706896987938763837689590220305664473299427840191154556952551969917802925609916474866032852817061063650613691405159554792195369160560989281817620016084937375969207

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7121Check0 : maskChunkCheck 7121 mask7121 0 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7121Check512 : maskChunkCheck 7121 mask7121 512 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7121Check1024 : maskChunkCheck 7121 mask7121 1024 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7121Check1536 : maskChunkCheck 7121 mask7121 1536 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7121Check2048 : maskChunkCheck 7121 mask7121 2048 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7121Check2560 : maskChunkCheck 7121 mask7121 2560 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7121Check3072 : maskChunkCheck 7121 mask7121 3072 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7121Check3584 : maskChunkCheck 7121 mask7121 3584 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7121Check4096 : maskChunkCheck 7121 mask7121 4096 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7121Check4608 : maskChunkCheck 7121 mask7121 4608 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7121Check5120 : maskChunkCheck 7121 mask7121 5120 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7121Check5632 : maskChunkCheck 7121 mask7121 5632 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7121Check6144 : maskChunkCheck 7121 mask7121 6144 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7121Check6656 : maskChunkCheck 7121 mask7121 6656 465 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7121Correct : maskCertificate 7121 mask7121 := by
  intro t
  have htop := t.isLt
  change mask7121.testBit (t.val*t.val % 7121) = true
  by_cases hb3584 : t.val < 3584
  ·
    by_cases hb1536 : t.val < 1536
    ·
      by_cases hb512 : t.val < 512
      ·
        exact maskChunk_correct mask7121Check0 (by omega) (by omega)
      ·
        by_cases hb1024 : t.val < 1024
        ·
          exact maskChunk_correct mask7121Check512 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7121Check1024 (by omega) (by omega)
    ·
      by_cases hb2560 : t.val < 2560
      ·
        by_cases hb2048 : t.val < 2048
        ·
          exact maskChunk_correct mask7121Check1536 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7121Check2048 (by omega) (by omega)
      ·
        by_cases hb3072 : t.val < 3072
        ·
          exact maskChunk_correct mask7121Check2560 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7121Check3072 (by omega) (by omega)
  ·
    by_cases hb5120 : t.val < 5120
    ·
      by_cases hb4096 : t.val < 4096
      ·
        exact maskChunk_correct mask7121Check3584 (by omega) (by omega)
      ·
        by_cases hb4608 : t.val < 4608
        ·
          exact maskChunk_correct mask7121Check4096 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7121Check4608 (by omega) (by omega)
    ·
      by_cases hb6144 : t.val < 6144
      ·
        by_cases hb5632 : t.val < 5632
        ·
          exact maskChunk_correct mask7121Check5120 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7121Check5632 (by omega) (by omega)
      ·
        by_cases hb6656 : t.val < 6656
        ·
          exact maskChunk_correct mask7121Check6144 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7121Check6656 (by omega) (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def mask7127 : ℕ := 110731313442394622144681551605671273373610100747761629023333426608051233337387742061336352404694757266967331895073927513845993216655564955685536485935793636179885336605626682008567416393597664490844069087143580022917537705633968685054090208888484833578092951827398894032045453470619155730399923070283679004655962857133043906088904252699058717869044140155784103058009388152834472207618973353264040280574187645083009276496045506180110542385455449249077895118843121727211611361130360551674211346997286819904769288821703851439663257118091465801231797729269567808903345185325323652389079309186734918829320550107990894051357721988907558888381506387965368253786089736869598471010534084984778507796796144901860756464905417615623059985102342637642480294151782979017380786986897768852789532406980992843781524348585286257932911739013225779296403818085208706841438891754891785276323873607289972967415406333979022728429933631769184718721241751974789350540918758207682206937453619905116023693905014684350613940555974025366545531290317248481071069373891809945981466546634828835197129663170734363572446764091777118571735210884898764111167748214575513876588050534243146750951426600458433466002721348915227286808734029263075009182773216833933660228960555863364833657234146119773863187349924103614408139612551121685685662307120347130738274721626594610314051233373445991810206141142958099296946967127464786003022359873109172517090383680191105570162678435914966840738730234612798363336014661111307647570466811677296005640948232305916163325431623792034904730754375958031576179297816545637388026945262747321350335092053791408352939491004614553775674192556903738466964977056127358648803757638590012362944794305486219729172742415836959378545906016345301498404994095114778886875579374406596166397415287369390060957664294851018105176838138107981647421892420209907235067368447240086223124911710969394654857100267825244943486378525809715008810092451158448819122780872541550483186914984557951385755827017006303404721123341156844269239662128583934756069341292921693383688231149514268624237699426062050872168318075567619228891244705645892013732674142063293545526410468547050335

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7127Check0 : maskChunkCheck 7127 mask7127 0 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7127Check512 : maskChunkCheck 7127 mask7127 512 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7127Check1024 : maskChunkCheck 7127 mask7127 1024 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7127Check1536 : maskChunkCheck 7127 mask7127 1536 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7127Check2048 : maskChunkCheck 7127 mask7127 2048 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7127Check2560 : maskChunkCheck 7127 mask7127 2560 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7127Check3072 : maskChunkCheck 7127 mask7127 3072 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7127Check3584 : maskChunkCheck 7127 mask7127 3584 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7127Check4096 : maskChunkCheck 7127 mask7127 4096 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7127Check4608 : maskChunkCheck 7127 mask7127 4608 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7127Check5120 : maskChunkCheck 7127 mask7127 5120 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7127Check5632 : maskChunkCheck 7127 mask7127 5632 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7127Check6144 : maskChunkCheck 7127 mask7127 6144 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7127Check6656 : maskChunkCheck 7127 mask7127 6656 471 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7127Correct : maskCertificate 7127 mask7127 := by
  intro t
  have htop := t.isLt
  change mask7127.testBit (t.val*t.val % 7127) = true
  by_cases hb3584 : t.val < 3584
  ·
    by_cases hb1536 : t.val < 1536
    ·
      by_cases hb512 : t.val < 512
      ·
        exact maskChunk_correct mask7127Check0 (by omega) (by omega)
      ·
        by_cases hb1024 : t.val < 1024
        ·
          exact maskChunk_correct mask7127Check512 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7127Check1024 (by omega) (by omega)
    ·
      by_cases hb2560 : t.val < 2560
      ·
        by_cases hb2048 : t.val < 2048
        ·
          exact maskChunk_correct mask7127Check1536 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7127Check2048 (by omega) (by omega)
      ·
        by_cases hb3072 : t.val < 3072
        ·
          exact maskChunk_correct mask7127Check2560 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7127Check3072 (by omega) (by omega)
  ·
    by_cases hb5120 : t.val < 5120
    ·
      by_cases hb4096 : t.val < 4096
      ·
        exact maskChunk_correct mask7127Check3584 (by omega) (by omega)
      ·
        by_cases hb4608 : t.val < 4608
        ·
          exact maskChunk_correct mask7127Check4096 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7127Check4608 (by omega) (by omega)
    ·
      by_cases hb6144 : t.val < 6144
      ·
        by_cases hb5632 : t.val < 5632
        ·
          exact maskChunk_correct mask7127Check5120 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7127Check5632 (by omega) (by omega)
      ·
        by_cases hb6656 : t.val < 6656
        ·
          exact maskChunk_correct mask7127Check6144 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7127Check6656 (by omega) (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def mask7129 : ℕ := 10948360146935292615760160866689261025143400812651293573755084965064522890948183309209036051905538514408061663975396881747256637789077591127698595953167367179470351687441410814203564700326783034437814753511520916026254300545876208698819795493825878091149848249872204225678333116263034361155776698790542152801773385337209808171047632823425524649718358322837354109784503764982191898106766245277844427634774685998950986307478644514954771562437957241274128429969461128864544908116166069535145766937261968983707582762859682739576440845708130882937059445590871010493271122954363576781934998797113434896194932257725801253710332280397171608615330734539611281834520344943043132394295722714667814477828900862028410649324421639803973862830312697195425821431859478995436750025632077695435067950845477058711010017497016405065540111460825625774150355261655228557204040796178222784533708440203871462201589433732695649048362092147501315852137551040879105982923153661177197966123225129439597286873067516417476567441920224797021093389693590065707032900382839057590617427189360026800146828419553816537053272849729772021694862251709714461932809804692103688474370231196089244649387317998333063990265401088362028550118838805911142156934761669724211300611933748339239221444511736251789514064355172770438591625451437983269325011133666287709533792699916898290194512111059621788026218740389518984616458949050921074133614689673016172514886982144314944691089030490593291125447133488349889083163957213472936655543388261620943307389782339869360099404860721854844731080504329445547749859350477789856311930817852401000154747939753902210565189711180574301492449203738626270660785137704783809695699971369633973794816002367529375633893284219580422907828181663313574420930339557319655657177623277699885942066571367689749486937171956490193078131422609893584693492816516547996721667461105596976838530583163020112309301032670597352059379196876603645147113102018542133234911985088279480287227278566834648920113476636282347542087690415157250153286057028483523518476596062815285641455440073317831741227165839583632187741396576444275323472108699026324760512369945369834754327628289006215039

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7129Check0 : maskChunkCheck 7129 mask7129 0 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7129Check512 : maskChunkCheck 7129 mask7129 512 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7129Check1024 : maskChunkCheck 7129 mask7129 1024 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7129Check1536 : maskChunkCheck 7129 mask7129 1536 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7129Check2048 : maskChunkCheck 7129 mask7129 2048 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7129Check2560 : maskChunkCheck 7129 mask7129 2560 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7129Check3072 : maskChunkCheck 7129 mask7129 3072 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7129Check3584 : maskChunkCheck 7129 mask7129 3584 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7129Check4096 : maskChunkCheck 7129 mask7129 4096 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7129Check4608 : maskChunkCheck 7129 mask7129 4608 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7129Check5120 : maskChunkCheck 7129 mask7129 5120 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7129Check5632 : maskChunkCheck 7129 mask7129 5632 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7129Check6144 : maskChunkCheck 7129 mask7129 6144 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7129Check6656 : maskChunkCheck 7129 mask7129 6656 473 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7129Correct : maskCertificate 7129 mask7129 := by
  intro t
  have htop := t.isLt
  change mask7129.testBit (t.val*t.val % 7129) = true
  by_cases hb3584 : t.val < 3584
  ·
    by_cases hb1536 : t.val < 1536
    ·
      by_cases hb512 : t.val < 512
      ·
        exact maskChunk_correct mask7129Check0 (by omega) (by omega)
      ·
        by_cases hb1024 : t.val < 1024
        ·
          exact maskChunk_correct mask7129Check512 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7129Check1024 (by omega) (by omega)
    ·
      by_cases hb2560 : t.val < 2560
      ·
        by_cases hb2048 : t.val < 2048
        ·
          exact maskChunk_correct mask7129Check1536 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7129Check2048 (by omega) (by omega)
      ·
        by_cases hb3072 : t.val < 3072
        ·
          exact maskChunk_correct mask7129Check2560 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7129Check3072 (by omega) (by omega)
  ·
    by_cases hb5120 : t.val < 5120
    ·
      by_cases hb4096 : t.val < 4096
      ·
        exact maskChunk_correct mask7129Check3584 (by omega) (by omega)
      ·
        by_cases hb4608 : t.val < 4608
        ·
          exact maskChunk_correct mask7129Check4096 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7129Check4608 (by omega) (by omega)
    ·
      by_cases hb6144 : t.val < 6144
      ·
        by_cases hb5632 : t.val < 5632
        ·
          exact maskChunk_correct mask7129Check5120 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7129Check5632 (by omega) (by omega)
      ·
        by_cases hb6656 : t.val < 6656
        ·
          exact maskChunk_correct mask7129Check6144 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7129Check6656 (by omega) (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def mask7151 : ℕ := 387553855686908523873090238593970554767783761640724209904974960774519347072846271362330467571207202276781844832368973249935334207336174004720742865202772628418313728945403841918563115521985401266704638403339521385179290467903014643017334381548026789543247635481858971491871107785793358588191933551599760901760899169916762633954949604107751619581785952282820518794754917195898107693252937300556873764546812974347287944808938277368246716485033144973793971979762487992950505275181604449311323329791780758007170931997949191854144854484039305463022341019498787799825809246867960906439917315585325729663659794850194863712104722276764160287694132152771452581747272454620007141301382265602084689313279817339972787207796653856662501407100407233246850541062420497983305817872970784216460585310189732522216357132139282089169853001911108322034635150462806796423876497374728124897562560548981773767324931664130248506785104936831009033719281023167651286033562798621883820053500368810814624599333184460230366793378819209990799198741572127454586511551499959695553489029877093729810124175353002425019409048575829889136694694399422008319844560776428624194046761266752215105621483907966425148428327477776512055207271347889067863621933198923205627387533170399445461568898565156430997195378655061463600243307602947577967617795804231491702934949061698136182783519107683315872799646839833617724515042437382243700928349396981917247407959680906283160339377795928493032842562181385327796817413967153650142237938863165802972347421431945329255599722527562694505538572138561747648724112617722817507395751695088065663898051245314475592978389725604514262259158369038596868579499582706220229299792063202478498811206752263998162233489300522884060845753481500154913360698461874692479473579466026529629830830379544216161117765111119113528251111410749413681839460025670733814569513544035587247235722272290515111369566000901387384653209234221599699214836455722364578712530407859743002264841806587437121110933557425041642103843290397015787261415999150362405323830836280263781834506601330709045140733220532129927383966305749147217330833459265264875521642519990633684614844632687048203286399

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7151Check0 : maskChunkCheck 7151 mask7151 0 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7151Check512 : maskChunkCheck 7151 mask7151 512 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7151Check1024 : maskChunkCheck 7151 mask7151 1024 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7151Check1536 : maskChunkCheck 7151 mask7151 1536 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7151Check2048 : maskChunkCheck 7151 mask7151 2048 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7151Check2560 : maskChunkCheck 7151 mask7151 2560 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7151Check3072 : maskChunkCheck 7151 mask7151 3072 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7151Check3584 : maskChunkCheck 7151 mask7151 3584 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7151Check4096 : maskChunkCheck 7151 mask7151 4096 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7151Check4608 : maskChunkCheck 7151 mask7151 4608 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7151Check5120 : maskChunkCheck 7151 mask7151 5120 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7151Check5632 : maskChunkCheck 7151 mask7151 5632 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7151Check6144 : maskChunkCheck 7151 mask7151 6144 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7151Check6656 : maskChunkCheck 7151 mask7151 6656 495 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7151Correct : maskCertificate 7151 mask7151 := by
  intro t
  have htop := t.isLt
  change mask7151.testBit (t.val*t.val % 7151) = true
  by_cases hb3584 : t.val < 3584
  ·
    by_cases hb1536 : t.val < 1536
    ·
      by_cases hb512 : t.val < 512
      ·
        exact maskChunk_correct mask7151Check0 (by omega) (by omega)
      ·
        by_cases hb1024 : t.val < 1024
        ·
          exact maskChunk_correct mask7151Check512 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7151Check1024 (by omega) (by omega)
    ·
      by_cases hb2560 : t.val < 2560
      ·
        by_cases hb2048 : t.val < 2048
        ·
          exact maskChunk_correct mask7151Check1536 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7151Check2048 (by omega) (by omega)
      ·
        by_cases hb3072 : t.val < 3072
        ·
          exact maskChunk_correct mask7151Check2560 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7151Check3072 (by omega) (by omega)
  ·
    by_cases hb5120 : t.val < 5120
    ·
      by_cases hb4096 : t.val < 4096
      ·
        exact maskChunk_correct mask7151Check3584 (by omega) (by omega)
      ·
        by_cases hb4608 : t.val < 4608
        ·
          exact maskChunk_correct mask7151Check4096 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7151Check4608 (by omega) (by omega)
    ·
      by_cases hb6144 : t.val < 6144
      ·
        by_cases hb5632 : t.val < 5632
        ·
          exact maskChunk_correct mask7151Check5120 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7151Check5632 (by omega) (by omega)
      ·
        by_cases hb6656 : t.val < 6656
        ·
          exact maskChunk_correct mask7151Check6144 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7151Check6656 (by omega) (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def mask7159 : ℕ := 1675537282212750955198425149834704263338683011670705650465888822681145960751767326047487572720408360418876457964001614091864660109829365095807080744420053781355070001913125953676106351396912372945710468847572774503536609780487850220660996160737024128787120826221168273115490117745322633550986089852962725531280761444887041714476134732673311211374529247823393269823502562474354186001477960216607409802753275807138292080530167382124244129244592729176313512919833880832183366260607155432184680643330038893013599086713004759168027066275364701714596772765718436465100179938898576846899408709782193400607351882919736722891967670887994293878465864942081100548616050381947351759669979803476227217398971892083557450681901273392425636587342185173104931765433454696048225007728183105469652274375351704810048008756010216176670937668663216804487215641930657472604684838820955769943175762649663013527367605450666191923201553525139466134316199333921538327236730881147140679612106402038016638910797690554961117816528147816894330366743368739184925964886803448080659473171319426101534399287771066395346409667425958281277284191853273627049663865631875068411030541673676844656734070955649144851559127334992849203389935085302373649372813561625816150281046545664613762342125422134104259121984529540470190791940558509909527920104433608889124908650058098346426417105666690083570830616108933119370765647663223128748929287896074943269072402443558041391421742709921291238641513756743609154813839841736635630125075251498027198034191342955194185630497037732564979142206268594746860773471817715317531615685283968230796415902378629976700277543506603397075970977217679305761858287976916399458310286774169390958144624707318986278418139981387034347655148747656022923518805713157842243744213503929051661307989492372933433457579237128086067631302664380250114026670028045051783644164009008556712856979055591032885074179838489380926231940400568332690822095068292870084044500207371887355374516128336460805735823639465940339140670999645076042123408916926035775381185559988821864474800081490747436473924089140820936596050425860771591467842507549115856404377059506458915268759874086790907752834999

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7159Check0 : maskChunkCheck 7159 mask7159 0 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7159Check512 : maskChunkCheck 7159 mask7159 512 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7159Check1024 : maskChunkCheck 7159 mask7159 1024 512 = true := by
  decide +kernel
end FactorialSeparation
