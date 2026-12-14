import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

noncomputable section

section
variable {K : Type*} [Field K] [CharZero K]

structure W2QuinticRows (n w x y k b : K) : Prop where
  r3 : 2*b*n - k*n - n*x - 2*n*y + 2*w = 0
  r4 : 6*b^2*n - 12*b*n*y - 6*k*n*x - 12*k*n + 6*n*y^2 - 6*n*y + 12*w*x + 12*w - 1 = 0
  r5 : -12*b*k*n + 12*b*w + 6*k*n*y - 6*k*n - x - 3 = 0
  r6 : -3*b*n + 2*n*y - 3*n + 6*w^2 = 0
  r7 : -6*b*n + 2*k*n + 3*n*x + 6*n*y - n - 3*w = 0
  r8 : -24*b^2*n + 48*b*n*x + 48*b*n*y - 24*b*n + 48*k*n - 24*n*x^2 - 48*n*x*y + 16*n*x - 24*n*y^2 + 48*n*y - 48*w + 3 = 0

structure W2QuinticCoordinates (n w x y k b : K) : Prop where
  gb : 3*b*n - 2*n*y + 3*n - 6*w^2 = 0
  gk : 2*k*n + 3*n*x + 2*n*y + 5*n - 12*w^2 - 3*w = 0
  gy : 3*n*x + 2*n*y + 3*n - 12*w^2 + 3*w = 0
  gx : 4*n*x + 12*n - 12*w - 1 = 0
  gn : 32*n + 1152*w^3 + 192*w^2 + 72*w + 5 = 0
  gp : 165888*w^5 + 27648*w^4 + 11520*w^3 + 1680*w^2 + 264*w + 17 = 0

theorem w2QuinticRecover (n w x y k b : K)
    (hh : W2QuinticRows n w x y k b) : W2QuinticCoordinates n w x y k b := by
  have gb : 3*b*n - 2*n*y + 3*n - 6*w^2 = 0 := by
    linear_combination (-1) * hh.r6
  have gk : 2*k*n + 3*n*x + 2*n*y + 5*n - 12*w^2 - 3*w = 0 := by
    linear_combination hh.r7 + (2) * gb
  have gy : 3*n*x + 2*n*y + 3*n - 12*w^2 + 3*w = 0 := by
    linear_combination (6) * hh.r3 + (-4) * gb + (3) * gk
  have gx : 4*n*x + 12*n - 12*w - 1 = 0 := by
    linear_combination hh.r8 + (4) * hh.r4 + (8 - 16*x) * gb + (12*x) * gk + (-4*x - 4) * gy
  have g1 : -1152*n*w^2 - 8*n + 192*w^2 + 48*w + 3 = 0 := by
    linear_combination (32*n) * hh.r4 + (-64*b*n + 256*n*y/3 + 64*n - 128*w^2) * gb + (96*n*x + 192*n) * gk + (-80*n*x - 32*n*y/3 - 144*n + 64*w^2 + 16*w) * gy + (-12*n*x - 60*n - 12*w - 3) * gx
  have g2 : 144*n*w^2 - 3*n - 144*w^3 - 48*w^2 - 15*w - 1 = 0 := by
    linear_combination (4*n) * hh.r5 + (16*k*n - 16*w) * gb + (4*n*y - 12*n + 48*w^2) * gk + (-4*n*y + 8*n - 48*w^2 - 4*w) * gy + (3*n + 3*w + 1) * gx
  have gn : 32*n + 1152*w^3 + 192*w^2 + 72*w + 5 = 0 := by
    linear_combination (-1) * g1 + (-8) * g2
  have gp : 165888*w^5 + 27648*w^4 + 11520*w^3 + 1680*w^2 + 264*w + 17 = 0 := by
    linear_combination (-32) * g2 + (144*w^2 - 3) * gn
  exact ⟨gb, gk, gy, gx, gn, gp⟩

end

section
variable {K : Type*} [Field K] [CharZero K]
private def w2qX (w : K) : K := ((-3456*w^3 + 288*w^2 - 24*w - 53)/13)
private def w2qY (w : K) : K := ((103680*w^4 + 17280*w^3 + 6048*w^2 + 600*w + 196)/13)
private def w2qK (w : K) : K := ((-165888*w^4 - 17280*w^3 - 9792*w^2 - 888*w - 217)/13)
private def w2qB (w : K) : K := ((76032*w^4 + 12672*w^3 + 4560*w^2 + 440*w + 129)/13)
private def w2qI (w : K) : K := ((663552*w^4 + 55296*w^3 + 40320*w^2 + 3456*w + 760)/13)
private def w2qU (w : K) : K := ((-11872049402430720*w^4 - 3129530374945152*w^3 - 259458482396304*w^2 - 143106455425026*w - 11793118678068)/6311981)
private def w2qJ2 (w : K) : K := ((331776*w^4 + 2032128*w^3 - 34560*w^2 + 30624*w + 12868)/169)
private def w2qJ3 (w : K) : K := ((-38486016*w^4 - 408720384*w^3 - 7183872*w^2 - 8527680*w - 1753240)/2197)
private def w2qJ4 (w : K) : K := ((-5398659072*w^4 + 68498417664*w^3 + 2449465344*w^2 + 1759172736*w + 253700368)/28561)
private def w2qJ5 (w : K) : K := ((2908804939776*w^4 - 10278799699968*w^3 - 452834039808*w^2 - 309363539712*w - 37207461472)/371293)
private def w2qJ6 (w : K) : K := ((-647908480253952*w^4 + 1438857741312000*w^3 + 66351358291968*w^2 + 49401499636224*w + 5400512511808)/4826809)
private def w2qJ7 (w : K) : K := ((97011022837579776*w^4 - 193980609629503488*w^3 - 8734121311887360*w^2 - 7440373689203712*w - 770692023037312)/62748517)
private def w2qL2 (w : K) : K := ((2208079872*w^4 + 162234432*w^3 + 141783648*w^2 + 10671060*w + 5568299)/7133292)
private def w2qL3 (w : K) : K := ((1211339704320*w^4 + 91772619360*w^3 + 77769578640*w^2 + 5954949854*w + 1932581947)/5499768132)
private def w2qL4 (w : K) : K := ((65173333958627328*w^4 + 5220944809974432*w^3 + 4137523355692272*w^2 + 319893882004914*w + 83857469974327)/610606257087168)
private def w2qL5 (w : K) : K := ((4555817145243044352*w^4 + 373085819433158832*w^3 + 287192867546548488*w^2 + 22182281344944903*w + 5514438889558270)/176541534080327448)
private def w2qL6 (w : K) : K := ((15859017230674142048256*w^4 + 1286713958173647410880*w^3 + 993531842704924652064*w^2 + 75624873042836350044*w + 18816956646560050381)/3266724546622379097792)
private def w2qL7 (w : K) : K := ((314965842263825010048000*w^4 + 25298005961054274371424*w^3 + 19685571410732541314064*w^2 + 1486829918273208264558*w + 372301657713439805441)/1259322312722927142198816)
private def w2qZ2 (w : K) : K := ((2356515581100681394733647675392*w^4 + 179500157986839334832795806080*w^3 + 82022174325341425219127003712*w^2 + 11584902621570707996147556216*w + 372116544609912806234687559)/159364416577444)
private def w2qZ3 (w : K) : K := ((-10296543815439647410187650788032584093122432*w^4 + 2210251388650737520770479964064436794275264*w^3 - 281631555151474837924798903276205177718360*w^2 + 80166976840646705854510842511967132844045*w + 11071233572800644331148454657025841179218)/502952584756455778282)
private def w2qZ4 (w : K) : K := ((-2880595381259643506260115660444051126632865352445689544704*w^4 - 655964413782507626729068670367958550338784085743418334080*w^3 - 129670337724114804252675667038913147315951239089700717888*w^2 - 36867703719269634368993237578771592283175207891547826456*w - 2484500971532118993241661893705304359026734999768949147)/25397017271069107998849573136)
private def w2qZ5 (w : K) : K := ((41652523055109516194547736989863659501371430152741409315072021822814592*w^4 + 598465725492269737897052720734295834094215580195791556035244584682816*w^3 + 1599081352100495640789924587121093724162635201274249105598197582004856*w^2 + 158942893385102624095460921307967714429677456216416203186619468807511*w - 184099023735535769598084579151926451259480146750533375705176961066)/80152745235830029687843263746271208)
def w2qPublished0 (s : K) : K := (9374377445732*s^5 + 62410476400737833472*s^4 + 265472843532245531128968765*s^3 + 591414847960503971284831143987840*s^2 + 586529490054134032292876680565455306752*s - 1888043347611739526396142670327809715470336)/1
def w2qPublished2 (s : K) : K := (4327380485912588992084518140942414379061969501949447901490164040580876*s^4 + 31273373639757406995649642061979597240811074927859560256900926550714291133952*s^3 + 134417775677169909881856939265094631091501731744573018345054671813981652965319408207*s^2 + 319141564481327606832110799223174126838345995656320995695596875877706074537033427287298432*s + 663689120577975789315186341808164910612491606373728530990356263385557664649922865654386023385088)/828012579448521303670723744043481782499191792245504015149178396805078761587993480861273301893120
def w2qPublished3 (s : K) : K := (86095244334974111485097639667066994243518257315199270522090541033612886764*s^4 + 621588180855935369109462980679396369426983587732140209063419169165831540364626688*s^3 + 2665401230909927434958949966728972675936004757421605825471748261540058875261124983679783*s^2 + 6306024173181116196769728960798125131891986273369024633126919729757560349408846429262506854848*s + 8373798133443073097651800619856403384154295784374325536859289809847444653620796073081811232363425792)/22982317155173157304684608239670880355047567385566209444480595581721766106636347054785501767345438720
def w2qPublished4 (s : K) : K := (104853825501946966225827891005260123257176142149142041953961016740936778691268*s^4 + 727274558834443712583606638151476879402820361822681451474847303290386352191440037056*s^3 + 3098883228795305983423812049685162476629275532804078021126790761759517973519297535464970741*s^2 + 7107071623392729259561425458831842348231743644780292283583499205696341396913182815095224653711856*s + 7591558136531288774820486086469776947561876365143447000187260763510437757257496054968068378725674068224)/53158099579915512845735498858358746261225023362814642445083617580522445004649870737718865587869999759360
def w2qPublished5 (s : K) : K := (163754842690230866859580225780020162773457875579305845751044894495832922438757724*s^4 + 1110447438213860984073169215874803963200026411127585944650720842754686003637101712499968*s^3 + 4718120281073668287407048591696961062949024377444984605626949439000438876705651388869367117363*s^2 + 10632627172608505688058009976903823670437653723003752312394128337685126397304154928243982394255112768*s + 10666326125076564395617190069241567579572156371028275002532090676164564923393546926811734608395441016061952)/327879158208918883232496556958356746939235944101840714601275753236662440788680402710249962945982158515732480
def w2qPublished6 (s : K) : K := (874920116151317692739190853146972744887383085963641675571732753821803043448129092132*s^4 + 5846157859870947808745852956635803130646741756030485902785086888354836634877124930649851904*s^3 + 24846386200690532134025529421075724355327839178824517238677204777189451038915592133452104452438829*s^2 + 55454122024719394903692430089253118108845467336929586955352564726311408725131035177850649197214294019584*s + 54915633914641338918755464815249319051723429551516796253712931693187519009528784032642752392868927659884937216)/9100613915246752523001174434936149868045432864490690874473009806836802706530613257625697971528680791762670714880

theorem w2QuinticPublished (n w x y k b r u : K) (hn : n ≠ 0)
    (hh : W2QuinticCoordinates n w x y k b) (hu : u = (2*x)*r)
    (hr : w*n⁻¹^2*r^7 = 1) :
    w2qPublished0 (u^7) = 0 ∧ (x^2+2*y)*r^2 = u^2*w2qPublished2 (u^7) ∧ (2*k+2*x*y)*r^3 = u^3*w2qPublished3 (u^7) ∧ (2*x*k+y^2+n⁻¹)*r^4 = u^4*w2qPublished4 (u^7) ∧ (2*y*k+(1+x)*n⁻¹)*r^5 = u^5*w2qPublished5 (u^7) ∧ (k^2+b*n⁻¹)*r^6 = u^6*w2qPublished6 (u^7) := by
  have hX : x = w2qX w := by
    apply mul_left_cancel₀ hn
    unfold w2qX
    linear_combination (1/4) * hh.gx + (((1728*w^3 - 144*w^2 + 12*w + 7)/208)) * hh.gn + (((1 - 12*w)/208)) * hh.gp
  have hY : y = w2qY w := by
    apply mul_left_cancel₀ hn
    unfold w2qY
    linear_combination (1/2) * hh.gy + (-3/8) * hh.gx + (((-103680*w^4 - 17280*w^3 - 6048*w^2 - 600*w - 157)/416)) * hh.gn + (((720*w^2 + 120*w + 37)/416)) * hh.gp
  have hK : k = w2qK w := by
    apply mul_left_cancel₀ hn
    unfold w2qK
    linear_combination (1/2) * hh.gk + (-1/2) * hh.gy + (0) * hh.gx + (((41472*w^4 + 4320*w^3 + 2448*w^2 + 222*w + 51)/104)) * hh.gn + (((-288*w^2 - 30*w - 15)/104)) * hh.gp
  have hB : b = w2qB w := by
    apply mul_left_cancel₀ hn
    unfold w2qB
    linear_combination (1/3) * hh.gb + (1/3) * hh.gy + (-1/4) * hh.gx + (((-19008*w^4 - 3168*w^3 - 1140*w^2 - 110*w - 29)/104)) * hh.gn + (((132*w^2 + 22*w + 7)/104)) * hh.gp
  have hI : n⁻¹ = w2qI w := by
    apply mul_left_cancel₀ hn
    rw [mul_inv_cancel₀ hn]
    unfold w2qI
    linear_combination (((-82944*w^4 - 6912*w^3 - 5040*w^2 - 432*w - 95)/52)) * hh.gn + (((576*w^2 + 48*w + 31)/52)) * hh.gp
  have hMulJ2 : (2*w2qX w) * (2*w2qX w) = w2qJ2 w := by
    unfold w2qX w2qJ2
    linear_combination (((288*w - 96)/169)) * hh.gp
  have hJ2 : (2*w2qX w)^2 = w2qJ2 w := by
    rw [show (2*w2qX w)^2 = (2*w2qX w) * (2*w2qX w) by ring]
    exact hMulJ2
  have hMulJ3 : (w2qJ2 w) * (2*w2qX w) = w2qJ3 w := by
    unfold w2qJ2 w2qX w2qJ3
    linear_combination (((-13824*w^2 - 81216*w + 22896)/2197)) * hh.gp
  have hJ3 : (2*w2qX w)^3 = w2qJ3 w := by
    rw [show (2*w2qX w)^3 = (2*w2qX w)^2 * (2*w2qX w) by ring, hJ2]
    exact hMulJ3
  have hMulJ4 : (w2qJ3 w) * (2*w2qX w) = w2qJ4 w := by
    unfold w2qJ3 w2qX w2qJ4
    linear_combination (((1603584*w^2 + 16629120*w - 3991584)/28561)) * hh.gp
  have hJ4 : (2*w2qX w)^4 = w2qJ4 w := by
    rw [show (2*w2qX w)^4 = (2*w2qX w)^3 * (2*w2qX w) by ring, hJ3]
    exact hMulJ4
  have hMulJ5 : (w2qJ4 w) * (2*w2qX w) = w2qJ5 w := by
    unfold w2qJ4 w2qX w2qJ5
    linear_combination (((224944128*w^2 - 2910336768*w + 606777792)/371293)) * hh.gp
  have hJ5 : (2*w2qX w)^5 = w2qJ5 w := by
    rw [show (2*w2qX w)^5 = (2*w2qX w)^4 * (2*w2qX w) by ring, hJ4]
    exact hMulJ5
  have hMulJ6 : (w2qJ5 w) * (2*w2qX w) = w2qJ6 w := by
    unfold w2qJ5 w2qX w2qJ6
    linear_combination (((-121200205824*w^2 + 458583372288*w - 85677740928)/4826809)) * hh.gp
  have hJ6 : (2*w2qX w)^6 = w2qJ6 w := by
    rw [show (2*w2qX w)^6 = (2*w2qX w)^5 * (2*w2qX w) by ring, hJ5]
    exact hMulJ6
  have hMulJ7 : (w2qJ6 w) * (2*w2qX w) = w2qJ7 w := by
    unfold w2qJ6 w2qX w2qJ7
    linear_combination (((26996186677248*w^2 - 66701452557312*w + 11661040987392)/62748517)) * hh.gp
  have hJ7 : (2*w2qX w)^7 = w2qJ7 w := by
    rw [show (2*w2qX w)^7 = (2*w2qX w)^6 * (2*w2qX w) by ring, hJ6]
    exact hMulJ7
  have hMulZ2 : (w2qU w) * (w2qU w) = w2qZ2 w := by
    unfold w2qU w2qZ2
    linear_combination (((3398571494351746138142467200*w^3 + 1225331603649534348672603840*w^2 - 55526855195722942211430528*w + 10834944000592501238950761)/159364416577444)) * hh.gp
  have hZ2 : (w2qU w)^2 = w2qZ2 w := by
    rw [show (w2qU w)^2 = (w2qU w) * (w2qU w) by ring]
    exact hMulZ2
  have hMulZ3 : (w2qZ2 w) * (w2qU w) = w2qZ3 w := by
    unfold w2qZ2 w2qU w2qZ3
    linear_combination (((-42161984888034435048393815894241838533120*w^3 - 7298664762840711364854599235677706179772*w^2 + 908832673648145357128731487397563354878*w - 390160025268508463624824589535481884036)/251476292378227889141)) * hh.gp
  have hZ3 : (w2qU w)^3 = w2qZ3 w := by
    rw [show (w2qU w)^3 = (w2qU w)^2 * (w2qU w) by ring, hZ2]
    exact hMulZ3
  have hMulZ4 : (w2qZ3 w) * (w2qU w) = w2qZ4 w := by
    unfold w2qZ3 w2qU w2qZ4
    linear_combination (((5895113659876157009808801754357788082884369008438240640*w^3 - 693980510176149226468841625903948154840190496636405696*w^2 - 337217713916732158774717421287759087494685902572851584*w + 84705058825819331218896769455076432198760836017471915)/25397017271069107998849573136)) * hh.gp
  have hZ4 : (w2qU w)^4 = w2qZ4 w := by
    rw [show (w2qU w)^4 = (w2qU w)^3 * (w2qU w) by ring, hZ3]
    exact hMulZ4
  have hMulZ5 : (w2qZ4 w) * (w2qU w) = w2qZ5 w := by
    unfold w2qZ4 w2qU w2qZ5
    linear_combination (((25769322279737113849287428139800640529804444174919731657267390398720*w^3 + 8366179961118215791433147505177760126842702385452871879069629878982*w^2 + 86159207948209564608309108165170368745739161361936696201825540237*w + 218148623974445561627773175707802657172087701595929445597886103898)/20038186308957507421960815936567802)) * hh.gp
  have hZ5 : (w2qU w)^5 = w2qZ5 w := by
    rw [show (w2qU w)^5 = (w2qU w)^4 * (w2qU w) by ring, hZ4]
    exact hMulZ5
  have hTop : w2qJ7 w = w2qU w * (w * (w2qI w)^2) := by
    unfold w2qJ7 w2qU w2qI
    linear_combination (((31510888500326836469760*w^8 + 8306424557422421999616*w^7 + 2548674503621755011072*w^6 + 888379549626287849472*w^5 + 110284895462651357184*w^4 + 28696998941149446144*w^3 + 2281062606050756736*w^2 + 405216569989262592*w - 770692023037312)/1066724789)) * hh.gp
  have hu7 : u^7 = w2qU w := by
    rw [hu, mul_pow, hX, hJ7, hTop, ← hI]
    calc
      _ = w2qU w * (w * n⁻¹^2 * r^7) := by ring
      _ = w2qU w := by rw [hr, mul_one]
  have hPub0 : w2qPublished0 (w2qU w) = 0 := by
    unfold w2qPublished0
    rw [hZ5, hZ4, hZ3, hZ2]
    unfold w2qZ5 w2qZ4 w2qZ3 w2qZ2 w2qU
    linear_combination (0) * hh.gp
  have hPub2 : w2qPublished2 (w2qU w) = (w2qL2 w) := by
    unfold w2qPublished2
    rw [hZ4, hZ3, hZ2]
    unfold w2qZ4 w2qZ3 w2qZ2 w2qU w2qL2
    linear_combination (0) * hh.gp
  have hPub3 : w2qPublished3 (w2qU w) = (w2qL3 w) := by
    unfold w2qPublished3
    rw [hZ4, hZ3, hZ2]
    unfold w2qZ4 w2qZ3 w2qZ2 w2qU w2qL3
    linear_combination (0) * hh.gp
  have hPub4 : w2qPublished4 (w2qU w) = (w2qL4 w) := by
    unfold w2qPublished4
    rw [hZ4, hZ3, hZ2]
    unfold w2qZ4 w2qZ3 w2qZ2 w2qU w2qL4
    linear_combination (0) * hh.gp
  have hPub5 : w2qPublished5 (w2qU w) = (w2qL5 w) := by
    unfold w2qPublished5
    rw [hZ4, hZ3, hZ2]
    unfold w2qZ4 w2qZ3 w2qZ2 w2qU w2qL5
    linear_combination (0) * hh.gp
  have hPub6 : w2qPublished6 (w2qU w) = (w2qL6 w) := by
    unfold w2qPublished6
    rw [hZ4, hZ3, hZ2]
    unfold w2qZ4 w2qZ3 w2qZ2 w2qU w2qL6
    linear_combination (0) * hh.gp
  have hForm2 : (w2qX w)^2+2*w2qY w = w2qL2 w * w2qJ2 w := by
    unfold w2qX w2qY w2qL2 w2qJ2
    linear_combination (((-1104039936*w^3 - 6659355168*w^2 + 862230612*w - 224473504)/301381587)) * hh.gp
  have hForm3 : 2*w2qK w+2*w2qX w*w2qY w = w2qL3 w * w2qJ3 w := by
    unfold w2qX w2qY w2qK w2qL3 w2qJ3
    linear_combination (((70257702850560*w^3 + 662531235581280*w^2 - 47582428510460*w + 22051067707544)/3020747646501)) * hh.gp
  have hForm4 : 2*w2qX w*w2qK w+(w2qY w)^2+w2qI w = w2qL4 w * w2qJ4 w := by
    unfold w2qX w2qY w2qK w2qI w2qL4 w2qJ4
    linear_combination (((550492013935160122752*w^3 - 1579199766433331981184*w^2 + 99798031417216022670*w - 51166379268115285535)/1089970331791662828)) * hh.gp
  have hForm5 : 2*w2qY w*w2qK w+(1+w2qX w)*w2qI w = w2qL5 w * w2qJ5 w := by
    unfold w2qX w2qY w2qK w2qI w2qL5 w2qJ5
    linear_combination (((-20039017044604601437060608*w^3 + 34415181281671800205690656*w^2 - 1883969458649810513465532*w + 1179369142483080178723696)/8193579476660877393783)) * hh.gp
  have hForm6 : (w2qK w)^2+w2qB w*w2qI w = w2qL6 w * w2qJ6 w := by
    unfold w2qK w2qB w2qI w2qL6 w2qJ6
    linear_combination (((1653022840787900348539010540544*w^3 - 2185066736422412618626640932608*w^2 + 127383344314779431191802006892*w - 80956379244221771188236924950)/246372741283715922353661027)) * hh.gp
  refine ⟨by rwa [hu7], ?_, ?_, ?_, ?_, ?_⟩
  · rw [hu7, hPub2, hu, mul_pow]
    simp only [hX, hY, hJ2, hForm2]
    ring
  · rw [hu7, hPub3, hu, mul_pow]
    simp only [hX, hY, hK, hJ3, hForm3]
    ring
  · rw [hu7, hPub4, hu, mul_pow]
    simp only [hX, hY, hK, hI, hJ4, hForm4]
    ring
  · rw [hu7, hPub5, hu, mul_pow]
    simp only [hX, hY, hK, hI, hJ5, hForm5]
    ring
  · rw [hu7, hPub6, hu, mul_pow]
    simp only [hX, hK, hI, hB, hJ6, hForm6]
    ring

end

section
variable {K : Type*} [Field K] [CharZero K]

structure W2QTopRows (f g : ℕ → K) : Prop where
  raw1 : -2*f 0*g 1 + 3*f 1*g 0 = 0
  raw2 : -4*f 0*g 2 + f 1*g 1 + 6*f 2*g 0 = 0
  raw3 : -6*f 0*g 3 - f 1*g 2 + 4*f 2*g 1 + 9*f 3*g 0 = 0
  raw4 : -8*f 0*g 4 - 3*f 1*g 3 + 2*f 2*g 2 + 7*f 3*g 1 + 12*f 4*g 0 = 0
  raw5 : -10*f 0*g 5 - 5*f 1*g 4 + 5*f 3*g 2 + 10*f 4*g 1 + 15*f 5*g 0 = 0
  raw6 : -12*f 0*g 6 - 7*f 1*g 5 - 2*f 2*g 4 + 3*f 3*g 3 + 8*f 4*g 2 + 13*f 5*g 1 + 18*f 6*g 0 = 0
  raw7 : -14*f 0*g 7 - 9*f 1*g 6 - 4*f 2*g 5 + f 3*g 4 + 6*f 4*g 3 + 11*f 5*g 2 + 16*f 6*g 1 + 21*f 7*g 0 = 0
  raw8 : -16*f 0*g 8 - 11*f 1*g 7 - 6*f 2*g 6 - f 3*g 5 + 4*f 4*g 4 + 9*f 5*g 3 + 14*f 6*g 2 + 19*f 7*g 1 = 0
  raw9 : -18*f 0*g 9 - 13*f 1*g 8 - 8*f 2*g 7 - 3*f 3*g 6 + 2*f 4*g 5 + 7*f 5*g 4 + 12*f 6*g 3 + 17*f 7*g 2 = 0
  raw10 : -20*f 0*g 10 - 15*f 1*g 9 - 10*f 2*g 8 - 5*f 3*g 7 + 5*f 5*g 5 + 10*f 6*g 4 + 15*f 7*g 3 = 0
  raw11 : -17*f 1*g 10 - 12*f 2*g 9 - 7*f 3*g 8 - 2*f 4*g 7 + 3*f 5*g 6 + 8*f 6*g 5 + 13*f 7*g 4 = 0
  raw12 : -14*f 2*g 10 - 9*f 3*g 9 - 4*f 4*g 8 + f 5*g 7 + 6*f 6*g 6 + 11*f 7*g 5 = 0
  raw13 : -11*f 3*g 10 - 6*f 4*g 9 - f 5*g 8 + 4*f 6*g 7 + 9*f 7*g 6 = 0
  raw14 : -8*f 4*g 10 - 3*f 5*g 9 + 2*f 6*g 8 + 7*f 7*g 7 = 0
  raw15 : -5*f 5*g 10 + 5*f 7*g 8 = 0
  raw16 : -2*f 6*g 10 + 3*f 7*g 9 = 0

structure W2QSquareRows (x y k e v t c : K) : Prop where
  r3 : 2*c*e - e^2*k - e^2*x^3 + 2*e^2*x*y - 2*e*t*x + 2*e*v*x^2 - 2*e*v*y + 2*t*v - v^2*x = 0
  r4 : ((12*c*v - e^3 + 6*e^2*k*x - 6*e^2*x^2*y + 6*e^2*y^2 - 12*e*k*v - 12*e*t*y + 12*e*v*x*y + 6*t^2 - 6*v^2*y)/6) = 0
  r5 : ((12*c*t + 2*e^3*x - 6*e^2*k*x^2 + 6*e^2*k*y - 3*e^2*v - 12*e*k*t + 12*e*k*v*x - 6*k*v^2)/6) = 0
  r6 : ((6*c^2 - 3*e^3*x^2 + 2*e^3*y - 3*e^2*t + 6*e^2*v*x - 3*e*v^2)/6) = 0
  r7 : ((-3*c*e^2 + 2*e^3*k + 4*e^3*x^3 - 6*e^3*x*y + 6*e^2*t*x - 9*e^2*v*x^2 + 6*e^2*v*y - 6*e*t*v + 6*e*v^2*x - v^3)/6) = 0
  r8 : ((48*c*e^2*x - 48*c*e*v + 3*e^4 - 48*e^3*k*x - 40*e^3*x^4 + 96*e^3*x^2*y - 24*e^3*y^2 + 48*e^2*k*v - 72*e^2*t*x^2 + 48*e^2*t*y + 96*e^2*v*x^3 - 144*e^2*v*x*y - 24*e*t^2 + 96*e*t*v*x - 72*e*v^2*x^2 + 48*e*v^2*y - 24*t*v^2 + 16*v^3*x)/48) = 0

theorem w2qRawToSquare (f g : ℕ → K) (top : W2QTopRows f g)
    (x y k e v t c : K) (h0 : f 0 = 1) (hg : g 0 ≠ 0)
    (h1 : f 1 = 2*x)
    (h2 : f 2 = x^2 + 2*y)
    (h3 : f 3 = 2*k + 2*x*y)
    (h4 : f 4 = e + 2*k*x + y^2)
    (h5 : f 5 = 2*k*y + v)
    (h6 : f 6 = k^2 + t)
    (h7 : f 7 = c)
    : W2QSquareRows x y k e v t c := by
  have s1 := top.raw1
  rw [h0, h1] at s1
  have g1 : g 1 = g 0 * (3*x) := by
    linear_combination (-1/2)*s1
  have s2 := top.raw2
  rw [h0, h1, h2, g1] at s2
  have g2 : g 2 = g 0 * (3*x^2 + 3*y) := by
    linear_combination (-1/4)*s2
  have s3 := top.raw3
  rw [h0, h1, h2, h3, g1, g2] at s3
  have g3 : g 3 = g 0 * (3*k + x^3 + 6*x*y) := by
    linear_combination (-1/6)*s3
  have s4 := top.raw4
  rw [h0, h1, h2, h3, h4, g1, g2, g3] at s4
  have g4 : g 4 = g 0 * (((3*e + 12*k*x + 6*x^2*y + 6*y^2)/2)) := by
    linear_combination (-1/8)*s4
  have s5 := top.raw5
  rw [h0, h1, h3, h4, h5, g1, g2, g4] at s5
  have g5 : g 5 = g 0 * (((3*e*x + 6*k*x^2 + 12*k*y + 3*v + 6*x*y^2)/2)) := by
    linear_combination (-1/10)*s5
  have s6 := top.raw6
  rw [h0, h1, h2, h3, h4, h5, h6, g1, g2, g3, g4, g5] at s6
  have g6 : g 6 = g 0 * (((3*e*y + 6*k^2 + 12*k*x*y + 3*t + 3*v*x + 2*y^3)/2)) := by
    linear_combination (-1/12)*s6
  have s7 := top.raw7
  rw [h0, h1, h2, h3, h4, h5, h6, h7, g1, g2, g3, g4, g5, g6] at s7
  have g7 : g 7 = g 0 * (((3*c + 3*e*k + 6*k^2*x + 6*k*y^2 + 3*t*x + 3*v*y)/2)) := by
    linear_combination (-1/14)*s7
  have s8 := top.raw8
  rw [h0, h1, h2, h3, h4, h5, h6, h7, g1, g2, g3, g4, g5, g6, g7] at s8
  have g8 : g 8 = g 0 * (((12*c*x + 3*e^2 + 24*k^2*y + 12*k*v + 12*t*y)/8)) := by
    linear_combination (-1/16)*s8
  have s9 := top.raw9
  rw [h0, h1, h2, h3, h4, h5, h6, h7, g2, g3, g4, g5, g6, g7, g8] at s9
  have g9 : g 9 = g 0 * (((12*c*y - 3*e^2*x + 6*e*v + 8*k^3 + 12*k*t)/8)) := by
    linear_combination (-1/18)*s9
  have s10 := top.raw10
  rw [h0, h1, h2, h3, h5, h6, h7, g3, g4, g5, g7, g8, g9] at s10
  have g10 : g 10 = g 0 * (((12*c*k + 3*e^2*x^2 - 3*e^2*y + 6*e*t - 6*e*v*x + 3*v^2)/8)) := by
    linear_combination (-1/20)*s10
  have s11 := top.raw11
  rw [h1, h2, h3, h4, h5, h6, h7, g4, g5, g6, g7, g8, g9, g10] at s11
  have r3 : 2*c*e - e^2*k - e^2*x^3 + 2*e^2*x*y - 2*e*t*x + 2*e*v*x^2 - 2*e*v*y + 2*t*v - v^2*x = 0 := by
    apply (mul_eq_zero.mp (b := _) ?_).resolve_left hg
    linear_combination (4/33)*s11
  have s12 := top.raw12
  rw [h2, h3, h4, h5, h6, h7, g5, g6, g7, g8, g9, g10] at s12
  have r4 : ((12*c*v - e^3 + 6*e^2*k*x - 6*e^2*x^2*y + 6*e^2*y^2 - 12*e*k*v - 12*e*t*y + 12*e*v*x*y + 6*t^2 - 6*v^2*y)/6) = 0 := by
    apply (mul_eq_zero.mp (b := _) ?_).resolve_left hg
    linear_combination (4/36)*s12 + (((-7*x)/12))*(g 0)*r3
  have s13 := top.raw13
  rw [h3, h4, h5, h6, h7, g6, g7, g8, g9, g10] at s13
  have r5 : ((12*c*t + 2*e^3*x - 6*e^2*k*x^2 + 6*e^2*k*y - 3*e^2*v - 12*e*k*t + 12*e*k*v*x - 6*k*v^2)/6) = 0 := by
    apply (mul_eq_zero.mp (b := _) ?_).resolve_left hg
    linear_combination (4/39)*s13 + (((-3*y)/13))*(g 0)*r3 + (((-8*x)/13))*(g 0)*r4
  have s14 := top.raw14
  rw [h4, h5, h6, h7, g7, g8, g9, g10] at s14
  have r6 : ((6*c^2 - 3*e^3*x^2 + 2*e^3*y - 3*e^2*t + 6*e^2*v*x - 3*e*v^2)/6) = 0 := by
    apply (mul_eq_zero.mp (b := _) ?_).resolve_left hg
    linear_combination (4/42)*s14 + (((k)/14))*(g 0)*r3 + (((-2*y)/7))*(g 0)*r4 + (((-9*x)/14))*(g 0)*r5
  have s15 := top.raw15
  rw [h5, h7, g8, g10] at s15
  have r7 : ((-3*c*e^2 + 2*e^3*k + 4*e^3*x^3 - 6*e^3*x*y + 6*e^2*t*x - 9*e^2*v*x^2 + 6*e^2*v*y - 6*e*t*v + 6*e*v^2*x - v^3)/6) = 0 := by
    apply (mul_eq_zero.mp (b := _) ?_).resolve_left hg
    linear_combination (4/45)*s15 + (((-e)/3))*(g 0)*r3 + (((-y)/3))*(g 0)*r5 + (((-2*x)/3))*(g 0)*r6
  have s16 := top.raw16
  rw [h6, h7, g9, g10] at s16
  have r8 : ((48*c*e^2*x - 48*c*e*v + 3*e^4 - 48*e^3*k*x - 40*e^3*x^4 + 96*e^3*x^2*y - 24*e^3*y^2 + 48*e^2*k*v - 72*e^2*t*x^2 + 48*e^2*t*y + 96*e^2*v*x^3 - 144*e^2*v*x*y - 24*e*t^2 + 96*e*t*v*x - 72*e*v^2*x^2 + 48*e*v^2*y - 24*t*v^2 + 16*v^3*x)/48) = 0 := by
    apply (mul_eq_zero.mp (b := _) ?_).resolve_left hg
    linear_combination (4/48)*s16 + (((12*e*x - 7*v)/32))*(g 0)*r3 + (((-3*e)/8))*(g 0)*r4 + (((-k)/16))*(g 0)*r5 + (((-3*y)/8))*(g 0)*r6 + (((-11*x)/16))*(g 0)*r7
  exact ⟨r3,r4,r5,r6,r7,r8⟩

end

section
variable {K : Type*} [Field K] [CharZero K]


theorem w2QuinticChartUnits
    (e v₁ v₂ c x y k : K) (hc : c ≠ 0)
    (r3 :
      2*e*c + 2*v₁*v₂ -
        x*(2*e*v₂ + v₁^2 - x*(2*e*v₁ - x*e^2) - y*e^2) -
        y*(2*e*v₁ - x*e^2) - k*e^2 = 0)
    (r6 : 6*c^2 = 3*e^2*v₂ + 3*e*v₁^2 - 6*x*e^2*v₁ + (3*x^2-2*y)*e^3)
    (r7 :
      3*e^2*c + 6*e*v₁*v₂ + v₁^3 -
        2*x*(3*e^2*v₂ + 3*e*v₁^2) + (3*x^2-2*y)*(3*e^2*v₁)
        + (-4*x^3+6*x*y-2*k)*e^3 = 0) :
    e ≠ 0 ∧ v₁ - e*x ≠ 0 := by
  have he : e ≠ 0 := by
    intro hz
    rw [hz] at r6
    have h : c^2 = 0 := by linear_combination (1/6)*r6
    exact (pow_ne_zero _ hc) h
  refine ⟨he, ?_⟩
  intro hz
  have hv : v₁ = e*x := sub_eq_zero.mp hz
  rw [hv] at r3 r7
  have h : e^2*c = 0 := by linear_combination (2*e)*r3 - r7
  exact (mul_ne_zero (pow_ne_zero _ he) hc) h

end


section
variable {K : Type*} [Field K] [CharZero K]

theorem w2qSquareScale (x y k e t r : K) (he : e ≠ 0) (hr : r ≠ 0)
    (sq : W2QSquareRows x y k e (e*(r+x)) t 1) :
    W2QuinticRows (r^4/e) (r/e^2) (x/r) (y/r^2) (k/r^3) (t/(e*r^2)) := by
  constructor
  · calc
      _ = ((r^4/e)/(e^2*r^3))*(2*(1:K)*e - e^2*k - e^2*x^3 + 2*e^2*x*y - 2*e*t*x + 2*e*(e*(r+x))*x^2 - 2*e*(e*(r+x))*y + 2*t*(e*(r+x)) - (e*(r+x))^2*x) := by field_simp [he,hr]; ring
      _ = 0 := by rw [sq.r3,mul_zero]
  · calc
      _ = ((6*(r^4/e))/(e^2*r^4))*(((12*(1:K)*(e*(r+x)) - e^3 + 6*e^2*k*x - 6*e^2*x^2*y + 6*e^2*y^2 - 12*e*k*(e*(r+x)) - 12*e*t*y + 12*e*(e*(r+x))*x*y + 6*t^2 - 6*(e*(r+x))^2*y)/6)) := by field_simp [he,hr]; ring
      _ = 0 := by rw [sq.r4,mul_zero]
  · calc
      _ = ((6*(r^4/e))/(e^2*r^5))*(((12*(1:K)*t + 2*e^3*x - 6*e^2*k*x^2 + 6*e^2*k*y - 3*e^2*(e*(r+x)) - 12*e*k*t + 12*e*k*(e*(r+x))*x - 6*k*(e*(r+x))^2)/6)) := by field_simp [he,hr]; ring
      _ = 0 := by rw [sq.r5,mul_zero]
  · calc
      _ = ((6*(r^4/e)^2)/(e^2*r^6))*(((6*(1:K)^2 - 3*e^3*x^2 + 2*e^3*y - 3*e^2*t + 6*e^2*(e*(r+x))*x - 3*e*(e*(r+x))^2)/6)) := by field_simp [he,hr]; ring
      _ = 0 := by rw [sq.r6,mul_zero]
  · calc
      _ = ((6*(r^4/e)^2)/(e^2*r^7))*(((-3*(1:K)*e^2 + 2*e^3*k + 4*e^3*x^3 - 6*e^3*x*y + 6*e^2*t*x - 9*e^2*(e*(r+x))*x^2 + 6*e^2*(e*(r+x))*y - 6*e*t*(e*(r+x)) + 6*e*(e*(r+x))^2*x - (e*(r+x))^3)/6)) := by field_simp [he,hr]; ring
      _ = 0 := by rw [sq.r7,mul_zero]
  · calc
      _ = ((48*(r^4/e)^2)/(e^2*r^8))*(((48*(1:K)*e^2*x - 48*(1:K)*e*(e*(r+x)) + 3*e^4 - 48*e^3*k*x - 40*e^3*x^4 + 96*e^3*x^2*y - 24*e^3*y^2 + 48*e^2*k*(e*(r+x)) - 72*e^2*t*x^2 + 48*e^2*t*y + 96*e^2*(e*(r+x))*x^3 - 144*e^2*(e*(r+x))*x*y - 24*e*t^2 + 96*e*t*(e*(r+x))*x - 72*e*(e*(r+x))^2*x^2 + 48*e*(e*(r+x))^2*y - 24*t*(e*(r+x))^2 + 16*(e*(r+x))^3*x)/48)) := by field_simp [he,hr]; ring
      _ = 0 := by rw [sq.r8,mul_zero]

theorem w2qTopPublished (f g : ℕ → K) (top : W2QTopRows f g)
    (h0 : f 0=1) (h7 : f 7=1) (hg : g 0≠0) :
    w2qPublished0 ((f 1)^7) = 0 ∧ f 2 = (f 1)^2 * w2qPublished2 ((f 1)^7) ∧ f 3 = (f 1)^3 * w2qPublished3 ((f 1)^7) ∧ f 4 = (f 1)^4 * w2qPublished4 ((f 1)^7) ∧ f 5 = (f 1)^5 * w2qPublished5 ((f 1)^7) ∧ f 6 = (f 1)^6 * w2qPublished6 ((f 1)^7) := by
  let x := f 1/2
  let y := (f 2-x^2)/2
  let k := (f 3-2*x*y)/2
  let e := f 4-2*k*x-y^2
  let v := f 5-2*k*y
  let t := f 6-k^2
  have hf1 : f 1 = 2*x := by dsimp only [x]; ring
  have hf2 : f 2 = x^2 + 2*y := by dsimp only [y]; ring
  have hf3 : f 3 = 2*k + 2*x*y := by dsimp only [k]; ring
  have hf4 : f 4 = e + 2*k*x + y^2 := by dsimp only [e]; ring
  have hf5 : f 5 = 2*k*y + v := by dsimp only [v]; ring
  have hf6 : f 6 = k^2 + t := by dsimp only [t]; ring
  have sq := w2qRawToSquare f g top x y k e v t 1 h0 hg hf1 hf2 hf3 hf4 hf5 hf6 h7
  obtain ⟨he,hδ⟩ := w2QuinticChartUnits e v t (1:K) x y k one_ne_zero
    (by linear_combination sq.r3) (by linear_combination 6*sq.r6) (by linear_combination (-6)*sq.r7)
  let r := v/e-x
  have hr : r ≠ 0 := by
    intro hr
    apply hδ
    have z : v=e*x := by
      change v/e-x=0 at hr
      have zz := (div_eq_iff he).mp (sub_eq_zero.mp hr)
      simpa [mul_comm] using zz
    rw [z,sub_self]
  have hv : v=e*(r+x) := by dsimp only [r]; field_simp [he]; ring
  have sqn : W2QSquareRows x y k e (e*(r+x)) t 1 := hv ▸ sq
  have natRows := w2qSquareScale x y k e t r he hr sqn
  have hcoord := w2QuinticRecover _ _ _ _ _ _ natRows
  have hn : r^4/e ≠ 0 := div_ne_zero (pow_ne_zero _ hr) he
  have hu : f 1 = (2*(x/r))*r := by rw [hf1]; field_simp [hr]
  have htop : (r/e^2)*(r^4/e)⁻¹^2*r^7 = 1 := by field_simp [hr,he]
  obtain ⟨hH,B2,B3,B4,B5,B6⟩ := w2QuinticPublished _ _ _ _ _ _ r (f 1) hn hcoord hu htop
  refine ⟨hH, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← B2, hf2]
    field_simp [he,hr]
  · rw [← B3, hf3]
    field_simp [he,hr]
  · rw [← B4, hf4]
    field_simp [he,hr]; ring
  · rw [← B5, hf5]
    rw [hv]
    field_simp [he,hr]
  · rw [← B6, hf6]
    field_simp [he,hr]

end
