import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring.RingNF
import Conjectures.PlanarJacobian.WindowBranch2Certificate.Top
import Conjectures.PlanarJacobian.WindowBranch2Certificate.ModelShared

namespace W2Check
section
variable {K : Type*} [Field K] [CharZero K]
theorem w2ValueP2d1 (u r s h : K) : candP u r s h 2 1 = 1 := by
  have raw : (modelP[9*2+1]?).getD [] = [((0,0,0),0)] := by decide
  have coeff : getCoord 0 = pack 1 [(0,1)] := by rfl
  simp only [candP,raw,decode,List.map_cons,List.map_nil,coeff]
  norm_num [parVal,parMon,eval,pack] <;> ring
theorem w2ValueP2d2 (u r s h : K) : candP u r s h 2 2 = u^6 * w2qPublished6 (u^7) := by
  have raw : (modelP[9*2+2]?).getD [] = [((0,0,0),1)] := by decide
  have coeff : getCoord 1 = pack 9100613915246752523001174434936149868045432864490690874473009806836802706530613257625697971528680791762670714880 [(6,54915633914641338918755464815249319051723429551516796253712931693187519009528784032642752392868927659884937216),(13,55454122024719394903692430089253118108845467336929586955352564726311408725131035177850649197214294019584),(20,24846386200690532134025529421075724355327839178824517238677204777189451038915592133452104452438829),(27,5846157859870947808745852956635803130646741756030485902785086888354836634877124930649851904),(34,874920116151317692739190853146972744887383085963641675571732753821803043448129092132)] := by rfl
  simp only [candP,raw,decode,List.map_cons,List.map_nil,coeff]
  norm_num [parVal,parMon,eval,pack,w2qPublished6] <;> ring
theorem w2ValueP2d3 (u r s h : K) : candP u r s h 2 3 = u^5 * w2qPublished5 (u^7) := by
  have raw : (modelP[9*2+3]?).getD [] = [((0,0,0),2)] := by decide
  have coeff : getCoord 2 = pack 327879158208918883232496556958356746939235944101840714601275753236662440788680402710249962945982158515732480 [(5,10666326125076564395617190069241567579572156371028275002532090676164564923393546926811734608395441016061952),(12,10632627172608505688058009976903823670437653723003752312394128337685126397304154928243982394255112768),(19,4718120281073668287407048591696961062949024377444984605626949439000438876705651388869367117363),(26,1110447438213860984073169215874803963200026411127585944650720842754686003637101712499968),(33,163754842690230866859580225780020162773457875579305845751044894495832922438757724)] := by rfl
  simp only [candP,raw,decode,List.map_cons,List.map_nil,coeff]
  norm_num [parVal,parMon,eval,pack,w2qPublished5] <;> ring
theorem w2ValueP2d4 (u r s h : K) : candP u r s h 2 4 = u^4 * w2qPublished4 (u^7) := by
  have raw : (modelP[9*2+4]?).getD [] = [((0,0,0),3)] := by decide
  have coeff : getCoord 3 = pack 53158099579915512845735498858358746261225023362814642445083617580522445004649870737718865587869999759360 [(4,7591558136531288774820486086469776947561876365143447000187260763510437757257496054968068378725674068224),(11,7107071623392729259561425458831842348231743644780292283583499205696341396913182815095224653711856),(18,3098883228795305983423812049685162476629275532804078021126790761759517973519297535464970741),(25,727274558834443712583606638151476879402820361822681451474847303290386352191440037056),(32,104853825501946966225827891005260123257176142149142041953961016740936778691268)] := by rfl
  simp only [candP,raw,decode,List.map_cons,List.map_nil,coeff]
  norm_num [parVal,parMon,eval,pack,w2qPublished4] <;> ring
theorem w2ValueP2d5 (u r s h : K) : candP u r s h 2 5 = u^3 * w2qPublished3 (u^7) := by
  have raw : (modelP[9*2+5]?).getD [] = [((0,0,0),4)] := by decide
  have coeff : getCoord 4 = pack 22982317155173157304684608239670880355047567385566209444480595581721766106636347054785501767345438720 [(3,8373798133443073097651800619856403384154295784374325536859289809847444653620796073081811232363425792),(10,6306024173181116196769728960798125131891986273369024633126919729757560349408846429262506854848),(17,2665401230909927434958949966728972675936004757421605825471748261540058875261124983679783),(24,621588180855935369109462980679396369426983587732140209063419169165831540364626688),(31,86095244334974111485097639667066994243518257315199270522090541033612886764)] := by rfl
  simp only [candP,raw,decode,List.map_cons,List.map_nil,coeff]
  norm_num [parVal,parMon,eval,pack,w2qPublished3] <;> ring
theorem w2ValueP2d6 (u r s h : K) : candP u r s h 2 6 = u^2 * w2qPublished2 (u^7) := by
  have raw : (modelP[9*2+6]?).getD [] = [((0,0,0),5)] := by decide
  have coeff : getCoord 5 = pack 828012579448521303670723744043481782499191792245504015149178396805078761587993480861273301893120 [(2,663689120577975789315186341808164910612491606373728530990356263385557664649922865654386023385088),(9,319141564481327606832110799223174126838345995656320995695596875877706074537033427287298432),(16,134417775677169909881856939265094631091501731744573018345054671813981652965319408207),(23,31273373639757406995649642061979597240811074927859560256900926550714291133952),(30,4327380485912588992084518140942414379061969501949447901490164040580876)] := by rfl
  simp only [candP,raw,decode,List.map_cons,List.map_nil,coeff]
  norm_num [parVal,parMon,eval,pack,w2qPublished2] <;> ring
theorem w2ValueP2d7 (u r s h : K) : candP u r s h 2 7 = u := by
  have raw : (modelP[9*2+7]?).getD [] = [((0,0,0),6)] := by decide
  have coeff : getCoord 6 = pack 1 [(1,1)] := by rfl
  simp only [candP,raw,decode,List.map_cons,List.map_nil,coeff]
  norm_num [parVal,parMon,eval,pack] <;> ring
theorem w2ValueP2d8 (u r s h : K) : candP u r s h 2 8 = 1 := by
  have raw : (modelP[9*2+8]?).getD [] = [((0,0,0),0)] := by decide
  have coeff : getCoord 0 = pack 1 [(0,1)] := by rfl
  simp only [candP,raw,decode,List.map_cons,List.map_nil,coeff]
  norm_num [parVal,parMon,eval,pack] <;> ring
theorem w2ValueP0d8 (u r s h : K) : candP u r s h 0 8 = 1 := by
  have raw : (modelP[9*0+8]?).getD [] = [((0,0,0),0)] := by decide
  have coeff : getCoord 0 = pack 1 [(0,1)] := by rfl
  simp only [candP,raw,decode,List.map_cons,List.map_nil,coeff]
  norm_num [parVal,parMon,eval,pack] <;> ring
theorem w2ValueQ2d11 (u r s h : K) : candQ u r s h 2 11 = r := by
  have raw : (modelQ[13*2+11]?).getD [] = [((1,0,0),0)] := by decide
  have coeff : getCoord 0 = pack 1 [(0,1)] := by rfl
  simp only [candQ,raw,decode,List.map_cons,List.map_nil,coeff]
  norm_num [parVal,parMon,eval,pack] <;> ring
theorem w2ValueQ2d12 (u r s h : K) : candQ u r s h 2 12 = s := by
  have raw : (modelQ[13*2+12]?).getD [] = [((0,1,0),0)] := by decide
  have coeff : getCoord 0 = pack 1 [(0,1)] := by rfl
  simp only [candQ,raw,decode,List.map_cons,List.map_nil,coeff]
  norm_num [parVal,parMon,eval,pack] <;> ring
theorem w2ValueQ1d11 (u r s h : K) : candQ u r s h 1 11 = h := by
  have raw : (modelQ[13*1+11]?).getD [] = [((0,0,1),0)] := by decide
  have coeff : getCoord 0 = pack 1 [(0,1)] := by rfl
  simp only [candQ,raw,decode,List.map_cons,List.map_nil,coeff]
  norm_num [parVal,parMon,eval,pack] <;> ring
end
end W2Check

open W2BranchRows W2Check in
theorem w2AlignModelTop {K : Type*} [Field K] [CharZero K]
    (p q : ℕ → ℕ → K) (r s h : K) (hr : rows p q)
    (p1 : p 2 1=1) (p8 : p 2 8=1) (d12 : q 3 12 ≠ 0) :
    let u := p 2 7
    w2qPublished0 (u^7) = 0 ∧ ∀ i ∈ Finset.Icc 1 8,
        p 2 i = candP u r s h 2 i := by
  change w2qPublished0 ((p 2 7)^7) = 0 ∧ _
  obtain ⟨hu,h6,h5,h4,h3,h2⟩ := w2NormalizedTopToPublished p q hr p1 p8 d12
  refine ⟨hu, ?_⟩
  intro i hi
  obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hi
  interval_cases i
  · exact p1.trans (w2ValueP2d1 _ _ _ _).symm
  · exact h2.trans (w2ValueP2d2 _ _ _ _).symm
  · exact h3.trans (w2ValueP2d3 _ _ _ _).symm
  · exact h4.trans (w2ValueP2d4 _ _ _ _).symm
  · exact h5.trans (w2ValueP2d5 _ _ _ _).symm
  · exact h6.trans (w2ValueP2d6 _ _ _ _).symm
  · exact (w2ValueP2d7 _ _ _ _).symm
  · exact p8.trans (w2ValueP2d8 _ _ _ _).symm

