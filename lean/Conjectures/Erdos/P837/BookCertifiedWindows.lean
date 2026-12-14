import Mathlib
import Conjectures.Erdos.P837.BookCertifiedWindowsP1

section
namespace ProofMesh.Node_p837_book_certified_windows_v1
private abbrev proofMeshFrozenType : Prop :=
  (
    ∀ p : ℝ, (4 / 9 : ℝ) ≤ p → p ≤ 162 / 361 →
      ∃ (D m n : ℕ) (z : ℝ), 10 ≤ D ∧
        (let L := Finset.Icc 3 (D + 2)
         let B := insert 1 (insert 2 L)
         let V := insert 0 B
         let T := Finset.product ({0} : Finset ℕ)
             ((B.product B).filter (fun e => e.1 < e.2)) ∪
           Finset.product ({1} : Finset ℕ) (Finset.product ({2} : Finset ℕ) L)
         let b := fun j : ℕ => if j = 0 then (4 / 9 : ℚ) else (4 / 9 : ℚ) * (1 - 1 / (j : ℚ))
         let q := fun i : ℕ => if i = 0 then (0 : ℝ) else if i = 1 then ((b m : ℚ) : ℝ)
           else if i = 2 then ((b n : ℚ) : ℝ) else ((D : ℝ) * (4 / 9)) / (D : ℝ)
         let F := fun w : ℕ → ℝ =>
           6 * T.sum (fun e => w e.1 * (w e.2.1 * w e.2.2)) + V.sum (fun i => q i * (w i)^3)
         let W := fun w : ℕ → ℝ => (∀ i ∈ V, 0 ≤ w i) ∧ V.sum w = 1
         let width := ((3 * ((D : ℚ) - 7) / (250 * (D : ℚ)^3) : ℚ) : ℝ)
         z - width ≤ p ∧ p ≤ z ∧ (∀ w, W w → F w ≤ z) ∧ ∃ w, W w ∧ F w = z)
  )
section ProofMeshHelpers

namespace P837BookAudit
local instance (n : ℕ) : OfNat P837BookReflection.Frac n := P837BookReflection.Frac.numInst n
local instance : NatCast P837BookReflection.Frac := P837BookReflection.Frac.castInst
local instance : Add P837BookReflection.Frac := P837BookReflection.Frac.sumInst
local instance : Neg P837BookReflection.Frac := P837BookReflection.Frac.negInst
local instance : Sub P837BookReflection.Frac := P837BookReflection.Frac.diffInst
local instance : Mul P837BookReflection.Frac := P837BookReflection.Frac.mulInst
local instance : Div P837BookReflection.Frac := P837BookReflection.Frac.divInst
local instance : Pow P837BookReflection.Frac ℕ := P837BookReflection.Frac.powInst
open P837BookReflection (IRow goodB goodB_sound overlapB overlapB_sound val_hi val_lo)
def irow0 : IRow := ⟨10,3,10,278584884/1000000000,175285512/1000000000,178051416/1000000000,368078188/1000000000⟩
def irow1 : IRow := ⟨10,4,6,278515649/1000000000,176285945/1000000000,177276533/1000000000,367921873/1000000000⟩
def irow2 : IRow := ⟨10,3,13,278456139/1000000000,175351119/1000000000,178405137/1000000000,367787605/1000000000⟩
def irow3 : IRow := ⟨10,3,15,278398572/1000000000,175380335/1000000000,178563300/1000000000,367657793/1000000000⟩
def irow4 : IRow := ⟨10,3,19,278319446/1000000000,175420370/1000000000,178780696/1000000000,367479488/1000000000⟩
def irow5 : IRow := ⟨10,3,25,278247883/1000000000,175456458/1000000000,178977312/1000000000,367318347/1000000000⟩
def irow6 : IRow := ⟨10,3,38,278169980/1000000000,175495613/1000000000,179191349/1000000000,367143058/1000000000⟩
def irow7 : IRow := ⟨10,3,81,278090041/1000000000,175535651/1000000000,179410979/1000000000,366963329/1000000000⟩
def irow8 : IRow := ⟨10,0,3,278019051/1000000000,179606024/1000000000,175571088/1000000000,366803837/1000000000⟩
def irow9 : IRow := ⟨10,4,15,277962038/1000000000,176568718/1000000000,178793417/1000000000,366675827/1000000000⟩
def irow10 : IRow := ⟨10,4,19,277882730/1000000000,176608661/1000000000,179010728/1000000000,366497881/1000000000⟩
def irow11 : IRow := ⟨10,4,25,277811005/1000000000,176644663/1000000000,179207266/1000000000,366337066/1000000000⟩
def irow12 : IRow := ⟨10,4,38,277732926/1000000000,176683724/1000000000,179421217/1000000000,366162133/1000000000⟩
def irow13 : IRow := ⟨10,4,80,277653695/1000000000,176723221/1000000000,179638326/1000000000,365984758/1000000000⟩
def irow14 : IRow := ⟨10,5,21,277586278/1000000000,177352225/1000000000,179227559/1000000000,365833938/1000000000⟩
def irow15 : IRow := ⟨10,6,15,277512986/1000000000,177791397/1000000000,179025530/1000000000,365670087/1000000000⟩
def irow16 : IRow := ⟨10,5,49,277430859/1000000000,177429766/1000000000,179652750/1000000000,365486625/1000000000⟩
def irow17 : IRow := ⟨11,2,8,280567195/1000000000,170946132/1000000000,175097038/1000000000,373389635/1000000000⟩
def irow18 : IRow := ⟨10,6,40,277275817/1000000000,177909846/1000000000,179673660/1000000000,365140677/1000000000⟩
def irow19 : IRow := ⟨10,6,89,277196672/1000000000,177949092/1000000000,179889957/1000000000,364964279/1000000000⟩
def irow20 : IRow := ⟨10,7,48,277121037/1000000000,178277527/1000000000,179805605/1000000000,364795831/1000000000⟩
def irow21 : IRow := ⟨10,9,26,277045924/1000000000,178706522/1000000000,179618888/1000000000,364628666/1000000000⟩
def irow22 : IRow := ⟨10,8,91,276965457/1000000000,178574387/1000000000,180010434/1000000000,364449722/1000000000⟩
def irow23 : IRow := ⟨11,2,27,280082384/1000000000,171214617/1000000000,176432790/1000000000,372270209/1000000000⟩
def irow24 : IRow := ⟨10,12,41,276809500/1000000000,179170210/1000000000,179916995/1000000000,364103295/1000000000⟩
def irow25 : IRow := ⟨10,13,59,276730483/1000000000,179289732/1000000000,180051815/1000000000,363927970/1000000000⟩
def irow26 : IRow := ⟨10,15,75,276651556/1000000000,179457883/1000000000,180137580/1000000000,363752981/1000000000⟩
def irow27 : IRow := ⟨10,28,33,276572789/1000000000,179889784/1000000000,179958950/1000000000,363578477/1000000000⟩
def irow28 : IRow := ⟨10,31,50,276493667/1000000000,179972935/1000000000,180130078/1000000000,363403320/1000000000⟩
def irow29 : IRow := ⟨10,41,71,276414274/1000000000,180112763/1000000000,180245268/1000000000,363227695/1000000000⟩
def irow30 : IRow := ⟨10,71,94,276334873/1000000000,180284250/1000000000,180328690/1000000000,363052187/1000000000⟩
def irow31 : IRow := ⟨10,0,90,276255969/1000000000,180504913/1000000000,180361210/1000000000,362877908/1000000000⟩
def irow32 : IRow := ⟨11,3,16,279392260/1000000000,173393206/1000000000,176528252/1000000000,370686282/1000000000⟩
def irow33 : IRow := ⟨11,3,20,279322370/1000000000,173431415/1000000000,176719722/1000000000,370526493/1000000000⟩
def irow34 : IRow := ⟨11,3,28,279242104/1000000000,173475156/1000000000,176939616/1000000000,370343124/1000000000⟩
def irow35 : IRow := ⟨11,3,47,279160557/1000000000,173519444/1000000000,177163019/1000000000,370156980/1000000000⟩
def irow36 : IRow := ⟨11,3,100,279096563/1000000000,173554093/1000000000,177338336/1000000000,370011008/1000000000⟩
def irow37 : IRow := ⟨11,5,8,279039428/1000000000,175099884/1000000000,175979924/1000000000,369880764/1000000000⟩
def irow38 : IRow := ⟨11,5,9,278963146/1000000000,175141932/1000000000,176187935/1000000000,369706987/1000000000⟩
def irow39 : IRow := ⟨11,4,20,278888922/1000000000,174606636/1000000000,176966414/1000000000,369538028/1000000000⟩
def irow40 : IRow := ⟨11,4,28,278808443/1000000000,174650321/1000000000,177186264/1000000000,369354972/1000000000⟩
def irow41 : IRow := ⟨11,4,47,278726681/1000000000,174694551/1000000000,177409621/1000000000,369169147/1000000000⟩
def irow42 : IRow := ⟨11,7,9,278654201/1000000000,175981650/1000000000,176359604/1000000000,369004545/1000000000⟩
def irow43 : IRow := ⟨11,5,24,278576008/1000000000,175353244/1000000000,177243644/1000000000,368827104/1000000000⟩
def irow44 : IRow := ⟨11,7,12,278500220/1000000000,176065880/1000000000,176778650/1000000000,368655250/1000000000⟩
def irow45 : IRow := ⟨11,6,22,278417512/1000000000,175829362/1000000000,177285270/1000000000,368467856/1000000000⟩
def irow46 : IRow := ⟨11,6,32,278337149/1000000000,175872759/1000000000,177504172/1000000000,368285920/1000000000⟩
def irow47 : IRow := ⟨11,9,14,278259222/1000000000,176575817/1000000000,177055323/1000000000,368109638/1000000000⟩
def irow48 : IRow := ⟨11,8,23,278178574/1000000000,176453023/1000000000,177441059/1000000000,367927344/1000000000⟩
def irow49 : IRow := ⟨11,7,86,278095560/1000000000,176284606/1000000000,177879980/1000000000,367739854/1000000000⟩
def irow50 : IRow := ⟨11,8,67,278016286/1000000000,176540276/1000000000,177882485/1000000000,367560953/1000000000⟩
def irow51 : IRow := ⟨11,12,24,277937179/1000000000,177085325/1000000000,177594925/1000000000,367382571/1000000000⟩
def irow52 : IRow := ⟨11,0,9,277854004/1000000000,178156972/1000000000,176793860/1000000000,367195164/1000000000⟩
def irow53 : IRow := ⟨11,12,77,277773850/1000000000,177172904/1000000000,178038537/1000000000,367014709/1000000000⟩
def irow54 : IRow := ⟨11,15,66,277692740/1000000000,177419585/1000000000,178055430/1000000000,366832245/1000000000⟩
def irow55 : IRow := ⟨11,27,33,277611693/1000000000,177827434/1000000000,177910805/1000000000,366650068/1000000000⟩
def irow56 : IRow := ⟨11,33,44,277530144/1000000000,177954434/1000000000,178048512/1000000000,366466910/1000000000⟩
def irow57 : IRow := ⟨11,36,91,277448530/1000000000,178029298/1000000000,178238424/1000000000,366283748/1000000000⟩
def irow58 : IRow := ⟨11,71,96,277366909/1000000000,178243272/1000000000,178289099/1000000000,366100720/1000000000⟩
def irow59 : IRow := ⟨11,0,97,277285310/1000000000,178463004/1000000000,178333802/1000000000,365917884/1000000000⟩
def irow60 : IRow := ⟨12,3,82,279988387/1000000000,171820593/1000000000,175475315/1000000000,372715705/1000000000⟩
def irow61 : IRow := ⟨12,0,3,279919511/1000000000,175663563/1000000000,171860254/1000000000,372556672/1000000000⟩
def irow62 : IRow := ⟨12,4,15,279861978/1000000000,172808536/1000000000,174905573/1000000000,372423913/1000000000⟩
def irow63 : IRow := ⟨12,4,19,279784006/1000000000,172853833/1000000000,175118042/1000000000,372244119/1000000000⟩
def irow64 : IRow := ⟨12,4,26,279704884/1000000000,172899650/1000000000,175333647/1000000000,372061819/1000000000⟩
def irow65 : IRow := ⟨12,4,41,279625910/1000000000,172945234/1000000000,175548848/1000000000,371880008/1000000000⟩
def irow66 : IRow := ⟨12,4,99,279545298/1000000000,172991612/1000000000,175768514/1000000000,371694576/1000000000⟩
def irow67 : IRow := ⟨12,7,10,279475017/1000000000,174247216/1000000000,174744735/1000000000,371533032/1000000000⟩
def irow68 : IRow := ⟨12,6,16,279396277/1000000000,174019365/1000000000,175232175/1000000000,371352183/1000000000⟩
def irow69 : IRow := ⟨12,5,63,279313396/1000000000,173687159/1000000000,175837469/1000000000,371161976/1000000000⟩
def irow70 : IRow := ⟨12,10,10,279240815/1000000000,174881822/1000000000,174881822/1000000000,370995541/1000000000⟩
def irow71 : IRow := ⟨12,6,50,279157889/1000000000,174156780/1000000000,175879797/1000000000,370805534/1000000000⟩
def irow72 : IRow := ⟨12,10,14,279082706/1000000000,174973626/1000000000,175310262/1000000000,370633406/1000000000⟩
def irow73 : IRow := ⟨12,7,67,279000166/1000000000,174521659/1000000000,176033592/1000000000,370444583/1000000000⟩
def irow74 : IRow := ⟨12,8,55,278921164/1000000000,174774317/1000000000,176040520/1000000000,370263999/1000000000⟩
def irow75 : IRow := ⟨12,10,35,278842505/1000000000,175111955/1000000000,175961195/1000000000,370084345/1000000000⟩
def irow76 : IRow := ⟨12,10,69,278762786/1000000000,175157561/1000000000,176177239/1000000000,369902414/1000000000⟩
def irow77 : IRow := ⟨12,14,35,278683994/1000000000,175540331/1000000000,176052936/1000000000,369722739/1000000000⟩
def irow78 : IRow := ⟨12,16,43,278604039/1000000000,175692296/1000000000,176163105/1000000000,369540560/1000000000⟩
def irow79 : IRow := ⟨12,28,28,278523961/1000000000,176058896/1000000000,176058896/1000000000,369358247/1000000000⟩
def irow80 : IRow := ⟨12,25,58,278443509/1000000000,176053288/1000000000,176327978/1000000000,369175225/1000000000⟩
def irow81 : IRow := ⟨12,42,52,278363220/1000000000,176294313/1000000000,176349745/1000000000,368992722/1000000000⟩
def irow82 : IRow := ⟨12,61,80,278282787/1000000000,176429947/1000000000,176477225/1000000000,368810041/1000000000⟩
def irow83 : IRow := ⟨12,0,67,278203050/1000000000,176674826/1000000000,176493044/1000000000,368629080/1000000000⟩
def irow84 : IRow := ⟨13,4,17,280585663/1000000000,171302946/1000000000,173440756/1000000000,374670635/1000000000⟩
def irow85 : IRow := ⟨13,4,22,280511699/1000000000,171348173/1000000000,173641891/1000000000,374498237/1000000000⟩
def irow86 : IRow := ⟨13,4,31,280438340/1000000000,171392900/1000000000,173841380/1000000000,374327380/1000000000⟩
def irow87 : IRow := ⟨13,5,15,280366427/1000000000,171984977/1000000000,173488581/1000000000,374160015/1000000000⟩
def irow88 : IRow := ⟨13,7,9,280304702/1000000000,172659983/1000000000,173018850/1000000000,374016465/1000000000⟩
def irow89 : IRow := ⟨13,5,24,280227942/1000000000,172069535/1000000000,173864452/1000000000,373838071/1000000000⟩
def irow90 : IRow := ⟨13,5,36,280150468/1000000000,172116638/1000000000,174074730/1000000000,373658164/1000000000⟩
def irow91 : IRow := ⟨13,5,71,280073704/1000000000,172163166/1000000000,174283082/1000000000,373480048/1000000000⟩
def irow92 : IRow := ⟨13,6,30,280003805/1000000000,172576860/1000000000,174101352/1000000000,373317983/1000000000⟩
def irow93 : IRow := ⟨13,6,51,279926915/1000000000,172623461/1000000000,174309779/1000000000,373139845/1000000000⟩
def irow94 : IRow := ⟨13,10,14,279854241/1000000000,173422798/1000000000,173751359/1000000000,372971602/1000000000⟩
def irow95 : IRow := ⟨13,7,65,279774916/1000000000,172983381/1000000000,174453598/1000000000,372788105/1000000000⟩
def irow96 : IRow := ⟨13,13,15,279700948/1000000000,173781642/1000000000,173900276/1000000000,372617134/1000000000⟩
def irow97 : IRow := ⟨13,9,52,279623916/1000000000,173435515/1000000000,174501350/1000000000,372439219/1000000000⟩
def irow98 : IRow := ⟨13,10,61,279547057/1000000000,173609204/1000000000,174581897/1000000000,372261842/1000000000⟩
def irow99 : IRow := ⟨13,11,86,279470174/1000000000,173760104/1000000000,174685170/1000000000,372084552/1000000000⟩
def irow100 : IRow := ⟨13,20,26,279394279/1000000000,174280513/1000000000,174415537/1000000000,371909671/1000000000⟩
def irow101 : IRow := ⟨13,16,81,279316960/1000000000,174181381/1000000000,174770005/1000000000,371731654/1000000000⟩
def irow102 : IRow := ⟨13,23,57,279240154/1000000000,174449816/1000000000,174755078/1000000000,371554952/1000000000⟩
def irow103 : IRow := ⟨13,33,59,279162837/1000000000,174651152/1000000000,174808795/1000000000,371377216/1000000000⟩
def irow104 : IRow := ⟨13,43,97,279085560/1000000000,174780725/1000000000,174934007/1000000000,371199708/1000000000⟩
def irow105 : IRow := ⟨13,0,50,279008653/1000000000,175102820/1000000000,174865338/1000000000,371023189/1000000000⟩
def irow106 : IRow := ⟨14,4,32,281108836/1000000000,170045822/1000000000,172453659/1000000000,376391683/1000000000⟩
def irow107 : IRow := ⟨14,4,55,281036259/1000000000,170091956/1000000000,172650682/1000000000,376221103/1000000000⟩
def irow108 : IRow := ⟨15,2,45,282899927/1000000000,165543705/1000000000,170467119/1000000000,381089249/1000000000⟩
def irow109 : IRow := ⟨14,5,24,280905037/1000000000,170712665/1000000000,172469282/1000000000,375913016/1000000000⟩
def irow110 : IRow := ⟨14,5,35,280832428/1000000000,170758843/1000000000,172666001/1000000000,375742728/1000000000⟩
def irow111 : IRow := ⟨14,5,65,280758967/1000000000,170805432/1000000000,172865032/1000000000,375570569/1000000000⟩
def irow112 : IRow := ⟨14,6,29,280688463/1000000000,171213665/1000000000,172692405/1000000000,375405467/1000000000⟩
def irow113 : IRow := ⟨14,6,47,280614946/1000000000,171260293/1000000000,172891321/1000000000,375233440/1000000000⟩
def irow114 : IRow := ⟨14,9,16,280544506/1000000000,171919959/1000000000,172466802/1000000000,375068733/1000000000⟩
def irow115 : IRow := ⟨14,12,13,280472333/1000000000,172277628/1000000000,172349938/1000000000,374900101/1000000000⟩
def irow116 : IRow := ⟨14,8,44,280399103/1000000000,171857450/1000000000,173014315/1000000000,374729132/1000000000⟩
def irow117 : IRow := ⟨14,14,16,280327543/1000000000,172504499/1000000000,172605775/1000000000,374562183/1000000000⟩
def irow118 : IRow := ⟨14,9,99,280253000/1000000000,172104811/1000000000,173253777/1000000000,374388412/1000000000⟩
def irow119 : IRow := ⟨14,12,41,280181231/1000000000,172462611/1000000000,173134929/1000000000,374221229/1000000000⟩
def irow120 : IRow := ⟨14,12,89,280107483/1000000000,172509142/1000000000,173333809/1000000000,374049566/1000000000⟩
def irow121 : IRow := ⟨14,18,39,280034947/1000000000,172870538/1000000000,173213659/1000000000,373880856/1000000000⟩
def irow122 : IRow := ⟨14,18,80,279961221/1000000000,172917019/1000000000,173412255/1000000000,373709505/1000000000⟩
def irow123 : IRow := ⟨14,36,37,279887924/1000000000,173282069/1000000000,173290728/1000000000,373539279/1000000000⟩
def irow124 : IRow := ⟨14,47,49,279814352/1000000000,173403529/1000000000,173413574/1000000000,373368545/1000000000⟩
def irow125 : IRow := ⟨14,69,71,279740659/1000000000,173528474/1000000000,173533209/1000000000,373197658/1000000000⟩
def irow126 : IRow := ⟨14,0,64,279667540/1000000000,173742986/1000000000,173561244/1000000000,373028230/1000000000⟩
def irow127 : IRow := ⟨15,5,21,281538529/1000000000,169481685/1000000000,171137874/1000000000,377841912/1000000000⟩
def irow128 : IRow := ⟨15,5,28,281473016/1000000000,169525045/1000000000,171315100/1000000000,377686839/1000000000⟩
def irow129 : IRow := ⟨15,6,18,281406237/1000000000,169925519/1000000000,171139362/1000000000,377528882/1000000000⟩
def irow130 : IRow := ⟨15,5,94,281334107/1000000000,169616625/1000000000,171690877/1000000000,377358391/1000000000⟩
def irow131 : IRow := ⟨15,8,14,281270625/1000000000,170466300/1000000000,171054623/1000000000,377208452/1000000000⟩
def rawRows : List IRow := [irow0,irow1,irow2,irow3,irow4,irow5,irow6,irow7,irow8,irow9,irow10,irow11,irow12,irow13,irow14,irow15,irow16,irow17,irow18,irow19,irow20,irow21,irow22,irow23,irow24,irow25,irow26,irow27,irow28,irow29,irow30,irow31,irow32,irow33,irow34,irow35,irow36,irow37,irow38,irow39,irow40,irow41,irow42,irow43,irow44,irow45,irow46,irow47,irow48,irow49,irow50,irow51,irow52,irow53,irow54,irow55,irow56,irow57,irow58,irow59,irow60,irow61,irow62,irow63,irow64,irow65,irow66,irow67,irow68,irow69,irow70,irow71,irow72,irow73,irow74,irow75,irow76,irow77,irow78,irow79,irow80,irow81,irow82,irow83,irow84,irow85,irow86,irow87,irow88,irow89,irow90,irow91,irow92,irow93,irow94,irow95,irow96,irow97,irow98,irow99,irow100,irow101,irow102,irow103,irow104,irow105,irow106,irow107,irow108,irow109,irow110,irow111,irow112,irow113,irow114,irow115,irow116,irow117,irow118,irow119,irow120,irow121,irow122,irow123,irow124,irow125,irow126,irow127,irow128,irow129,irow130,irow131]
def rows : List Row := rawRows.map IRow.erase

theorem good0 : goodB irow0 = true := by rfl
theorem good1 : goodB irow1 = true := by rfl
theorem good2 : goodB irow2 = true := by rfl
theorem good3 : goodB irow3 = true := by rfl
theorem good4 : goodB irow4 = true := by rfl
theorem good5 : goodB irow5 = true := by rfl
theorem good6 : goodB irow6 = true := by rfl
theorem good7 : goodB irow7 = true := by rfl
theorem good8 : goodB irow8 = true := by rfl
theorem good9 : goodB irow9 = true := by rfl
theorem good10 : goodB irow10 = true := by rfl
theorem good11 : goodB irow11 = true := by rfl
theorem good12 : goodB irow12 = true := by rfl
theorem good13 : goodB irow13 = true := by rfl
theorem good14 : goodB irow14 = true := by rfl
theorem good15 : goodB irow15 = true := by rfl
theorem good16 : goodB irow16 = true := by rfl
theorem good17 : goodB irow17 = true := by rfl
theorem good18 : goodB irow18 = true := by rfl
theorem good19 : goodB irow19 = true := by rfl
theorem good20 : goodB irow20 = true := by rfl
theorem good21 : goodB irow21 = true := by rfl
theorem good22 : goodB irow22 = true := by rfl
theorem good23 : goodB irow23 = true := by rfl
theorem good24 : goodB irow24 = true := by rfl
theorem good25 : goodB irow25 = true := by rfl
theorem good26 : goodB irow26 = true := by rfl
theorem good27 : goodB irow27 = true := by rfl
theorem good28 : goodB irow28 = true := by rfl
theorem good29 : goodB irow29 = true := by rfl
theorem good30 : goodB irow30 = true := by rfl
theorem good31 : goodB irow31 = true := by rfl
theorem good32 : goodB irow32 = true := by rfl
theorem good33 : goodB irow33 = true := by rfl
theorem good34 : goodB irow34 = true := by rfl
theorem good35 : goodB irow35 = true := by rfl
theorem good36 : goodB irow36 = true := by rfl
theorem good37 : goodB irow37 = true := by rfl
theorem good38 : goodB irow38 = true := by rfl
theorem good39 : goodB irow39 = true := by rfl
theorem good40 : goodB irow40 = true := by rfl
theorem good41 : goodB irow41 = true := by rfl
theorem good42 : goodB irow42 = true := by rfl
theorem good43 : goodB irow43 = true := by rfl
theorem good44 : goodB irow44 = true := by rfl
theorem good45 : goodB irow45 = true := by rfl
theorem good46 : goodB irow46 = true := by rfl
theorem good47 : goodB irow47 = true := by rfl
theorem good48 : goodB irow48 = true := by rfl
theorem good49 : goodB irow49 = true := by rfl
theorem good50 : goodB irow50 = true := by rfl
theorem good51 : goodB irow51 = true := by rfl
theorem good52 : goodB irow52 = true := by rfl
theorem good53 : goodB irow53 = true := by rfl
theorem good54 : goodB irow54 = true := by rfl
theorem good55 : goodB irow55 = true := by rfl
theorem good56 : goodB irow56 = true := by rfl
theorem good57 : goodB irow57 = true := by rfl
theorem good58 : goodB irow58 = true := by rfl
theorem good59 : goodB irow59 = true := by rfl
theorem good60 : goodB irow60 = true := by rfl
theorem good61 : goodB irow61 = true := by rfl
theorem good62 : goodB irow62 = true := by rfl
theorem good63 : goodB irow63 = true := by rfl
theorem good64 : goodB irow64 = true := by rfl
theorem good65 : goodB irow65 = true := by rfl
theorem good66 : goodB irow66 = true := by rfl
theorem good67 : goodB irow67 = true := by rfl
theorem good68 : goodB irow68 = true := by rfl
theorem good69 : goodB irow69 = true := by rfl
theorem good70 : goodB irow70 = true := by rfl
theorem good71 : goodB irow71 = true := by rfl
theorem good72 : goodB irow72 = true := by rfl
theorem good73 : goodB irow73 = true := by rfl
theorem good74 : goodB irow74 = true := by rfl
theorem good75 : goodB irow75 = true := by rfl
theorem good76 : goodB irow76 = true := by rfl
theorem good77 : goodB irow77 = true := by rfl
theorem good78 : goodB irow78 = true := by rfl
theorem good79 : goodB irow79 = true := by rfl
theorem good80 : goodB irow80 = true := by rfl
theorem good81 : goodB irow81 = true := by rfl
theorem good82 : goodB irow82 = true := by rfl
theorem good83 : goodB irow83 = true := by rfl
theorem good84 : goodB irow84 = true := by rfl
theorem good85 : goodB irow85 = true := by rfl
theorem good86 : goodB irow86 = true := by rfl
theorem good87 : goodB irow87 = true := by rfl
theorem good88 : goodB irow88 = true := by rfl
theorem good89 : goodB irow89 = true := by rfl
theorem good90 : goodB irow90 = true := by rfl
theorem good91 : goodB irow91 = true := by rfl
theorem good92 : goodB irow92 = true := by rfl
theorem good93 : goodB irow93 = true := by rfl
theorem good94 : goodB irow94 = true := by rfl
theorem good95 : goodB irow95 = true := by rfl
theorem good96 : goodB irow96 = true := by rfl
theorem good97 : goodB irow97 = true := by rfl
theorem good98 : goodB irow98 = true := by rfl
theorem good99 : goodB irow99 = true := by rfl
theorem good100 : goodB irow100 = true := by rfl
theorem good101 : goodB irow101 = true := by rfl
theorem good102 : goodB irow102 = true := by rfl
theorem good103 : goodB irow103 = true := by rfl
theorem good104 : goodB irow104 = true := by rfl
theorem good105 : goodB irow105 = true := by rfl
theorem good106 : goodB irow106 = true := by rfl
theorem good107 : goodB irow107 = true := by rfl
theorem good108 : goodB irow108 = true := by rfl
theorem good109 : goodB irow109 = true := by rfl
theorem good110 : goodB irow110 = true := by rfl
theorem good111 : goodB irow111 = true := by rfl
theorem good112 : goodB irow112 = true := by rfl
theorem good113 : goodB irow113 = true := by rfl
theorem good114 : goodB irow114 = true := by rfl
theorem good115 : goodB irow115 = true := by rfl
theorem good116 : goodB irow116 = true := by rfl
theorem good117 : goodB irow117 = true := by rfl
theorem good118 : goodB irow118 = true := by rfl
theorem good119 : goodB irow119 = true := by rfl
theorem good120 : goodB irow120 = true := by rfl
theorem good121 : goodB irow121 = true := by rfl
theorem good122 : goodB irow122 = true := by rfl
theorem good123 : goodB irow123 = true := by rfl
theorem good124 : goodB irow124 = true := by rfl
theorem good125 : goodB irow125 = true := by rfl
theorem good126 : goodB irow126 = true := by rfl
theorem good127 : goodB irow127 = true := by rfl
theorem good128 : goodB irow128 = true := by rfl
theorem good129 : goodB irow129 = true := by rfl
theorem good130 : goodB irow130 = true := by rfl
theorem good131 : goodB irow131 = true := by rfl

theorem raw_rows_checked : rawRows.all goodB = true := by
  simp only [rawRows,List.all_cons,List.all_nil,Bool.and_true,good0,good1,good2,good3,good4,good5,good6,good7,good8,good9,good10,good11,good12,good13,good14,good15,good16,good17,good18,good19,good20,good21,good22,good23,good24,good25,good26,good27,good28,good29,good30,good31,good32,good33,good34,good35,good36,good37,good38,good39,good40,good41,good42,good43,good44,good45,good46,good47,good48,good49,good50,good51,good52,good53,good54,good55,good56,good57,good58,good59,good60,good61,good62,good63,good64,good65,good66,good67,good68,good69,good70,good71,good72,good73,good74,good75,good76,good77,good78,good79,good80,good81,good82,good83,good84,good85,good86,good87,good88,good89,good90,good91,good92,good93,good94,good95,good96,good97,good98,good99,good100,good101,good102,good103,good104,good105,good106,good107,good108,good109,good110,good111,good112,good113,good114,good115,good116,good117,good118,good119,good120,good121,good122,good123,good124,good125,good126,good127,good128,good129,good130,good131]

theorem every_row_good {r : Row} (hr : r ∈ rows) : r.Good := by
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
  exact goodB_sound q (List.all_eq_true.mp raw_rows_checked q hq)

def Row.overlap (r s : Row) : Bool := decide (s.lo + (2:ℚ)/10^7 < r.hi ∧ r.hi < s.hi)

def adjCheck : List Row → Bool
  | a :: b :: t => a.overlap b && adjCheck (b :: t)
  | _ => true

def rawAdj : List IRow → Bool
  | a :: b :: t => overlapB a b && rawAdj (b :: t)
  | _ => true

theorem rawAdj_sound (ls : List IRow) (h : rawAdj ls = true) :
    adjCheck (ls.map IRow.erase) = true := by
  induction ls with
  | nil => rfl
  | cons a ls ih =>
    cases ls with
    | nil => rfl
    | cons b t =>
      have hpair : overlapB a b = true ∧ rawAdj (b::t) = true := by
        simpa only [rawAdj,Bool.and_eq_true] using h
      change a.erase.overlap b.erase && adjCheck ((b::t).map IRow.erase) = true
      have hab : a.erase.overlap b.erase = true := decide_eq_true (overlapB_sound a b hpair.1)
      rw [hab,ih hpair.2]
      rfl

theorem overlap0 : overlapB irow0 irow1 = true := by rfl
theorem overlap1 : overlapB irow1 irow2 = true := by rfl
theorem overlap2 : overlapB irow2 irow3 = true := by rfl
theorem overlap3 : overlapB irow3 irow4 = true := by rfl
theorem overlap4 : overlapB irow4 irow5 = true := by rfl
theorem overlap5 : overlapB irow5 irow6 = true := by rfl
theorem overlap6 : overlapB irow6 irow7 = true := by rfl
theorem overlap7 : overlapB irow7 irow8 = true := by rfl
theorem overlap8 : overlapB irow8 irow9 = true := by rfl
theorem overlap9 : overlapB irow9 irow10 = true := by rfl
theorem overlap10 : overlapB irow10 irow11 = true := by rfl
theorem overlap11 : overlapB irow11 irow12 = true := by rfl
theorem overlap12 : overlapB irow12 irow13 = true := by rfl
theorem overlap13 : overlapB irow13 irow14 = true := by rfl
theorem overlap14 : overlapB irow14 irow15 = true := by rfl
theorem overlap15 : overlapB irow15 irow16 = true := by rfl
theorem overlap16 : overlapB irow16 irow17 = true := by rfl
theorem overlap17 : overlapB irow17 irow18 = true := by rfl
theorem overlap18 : overlapB irow18 irow19 = true := by rfl
theorem overlap19 : overlapB irow19 irow20 = true := by rfl
theorem overlap20 : overlapB irow20 irow21 = true := by rfl
theorem overlap21 : overlapB irow21 irow22 = true := by rfl
theorem overlap22 : overlapB irow22 irow23 = true := by rfl
theorem overlap23 : overlapB irow23 irow24 = true := by rfl
theorem overlap24 : overlapB irow24 irow25 = true := by rfl
theorem overlap25 : overlapB irow25 irow26 = true := by rfl
theorem overlap26 : overlapB irow26 irow27 = true := by rfl
theorem overlap27 : overlapB irow27 irow28 = true := by rfl
theorem overlap28 : overlapB irow28 irow29 = true := by rfl
theorem overlap29 : overlapB irow29 irow30 = true := by rfl
theorem overlap30 : overlapB irow30 irow31 = true := by rfl
theorem overlap31 : overlapB irow31 irow32 = true := by rfl
theorem overlap32 : overlapB irow32 irow33 = true := by rfl
theorem overlap33 : overlapB irow33 irow34 = true := by rfl
theorem overlap34 : overlapB irow34 irow35 = true := by rfl
theorem overlap35 : overlapB irow35 irow36 = true := by rfl
theorem overlap36 : overlapB irow36 irow37 = true := by rfl
theorem overlap37 : overlapB irow37 irow38 = true := by rfl
theorem overlap38 : overlapB irow38 irow39 = true := by rfl
theorem overlap39 : overlapB irow39 irow40 = true := by rfl
theorem overlap40 : overlapB irow40 irow41 = true := by rfl
theorem overlap41 : overlapB irow41 irow42 = true := by rfl
theorem overlap42 : overlapB irow42 irow43 = true := by rfl
theorem overlap43 : overlapB irow43 irow44 = true := by rfl
theorem overlap44 : overlapB irow44 irow45 = true := by rfl
theorem overlap45 : overlapB irow45 irow46 = true := by rfl
theorem overlap46 : overlapB irow46 irow47 = true := by rfl
theorem overlap47 : overlapB irow47 irow48 = true := by rfl
theorem overlap48 : overlapB irow48 irow49 = true := by rfl
theorem overlap49 : overlapB irow49 irow50 = true := by rfl
theorem overlap50 : overlapB irow50 irow51 = true := by rfl
theorem overlap51 : overlapB irow51 irow52 = true := by rfl
theorem overlap52 : overlapB irow52 irow53 = true := by rfl
theorem overlap53 : overlapB irow53 irow54 = true := by rfl
theorem overlap54 : overlapB irow54 irow55 = true := by rfl
theorem overlap55 : overlapB irow55 irow56 = true := by rfl
theorem overlap56 : overlapB irow56 irow57 = true := by rfl
theorem overlap57 : overlapB irow57 irow58 = true := by rfl
theorem overlap58 : overlapB irow58 irow59 = true := by rfl
theorem overlap59 : overlapB irow59 irow60 = true := by rfl
theorem overlap60 : overlapB irow60 irow61 = true := by rfl
theorem overlap61 : overlapB irow61 irow62 = true := by rfl
theorem overlap62 : overlapB irow62 irow63 = true := by rfl
theorem overlap63 : overlapB irow63 irow64 = true := by rfl
theorem overlap64 : overlapB irow64 irow65 = true := by rfl
theorem overlap65 : overlapB irow65 irow66 = true := by rfl
theorem overlap66 : overlapB irow66 irow67 = true := by rfl
theorem overlap67 : overlapB irow67 irow68 = true := by rfl
theorem overlap68 : overlapB irow68 irow69 = true := by rfl
theorem overlap69 : overlapB irow69 irow70 = true := by rfl
theorem overlap70 : overlapB irow70 irow71 = true := by rfl
theorem overlap71 : overlapB irow71 irow72 = true := by rfl
theorem overlap72 : overlapB irow72 irow73 = true := by rfl
theorem overlap73 : overlapB irow73 irow74 = true := by rfl
theorem overlap74 : overlapB irow74 irow75 = true := by rfl
theorem overlap75 : overlapB irow75 irow76 = true := by rfl
theorem overlap76 : overlapB irow76 irow77 = true := by rfl
theorem overlap77 : overlapB irow77 irow78 = true := by rfl
theorem overlap78 : overlapB irow78 irow79 = true := by rfl
theorem overlap79 : overlapB irow79 irow80 = true := by rfl
theorem overlap80 : overlapB irow80 irow81 = true := by rfl
theorem overlap81 : overlapB irow81 irow82 = true := by rfl
theorem overlap82 : overlapB irow82 irow83 = true := by rfl
theorem overlap83 : overlapB irow83 irow84 = true := by rfl
theorem overlap84 : overlapB irow84 irow85 = true := by rfl
theorem overlap85 : overlapB irow85 irow86 = true := by rfl
theorem overlap86 : overlapB irow86 irow87 = true := by rfl
theorem overlap87 : overlapB irow87 irow88 = true := by rfl
theorem overlap88 : overlapB irow88 irow89 = true := by rfl
theorem overlap89 : overlapB irow89 irow90 = true := by rfl
theorem overlap90 : overlapB irow90 irow91 = true := by rfl
theorem overlap91 : overlapB irow91 irow92 = true := by rfl
theorem overlap92 : overlapB irow92 irow93 = true := by rfl
theorem overlap93 : overlapB irow93 irow94 = true := by rfl
theorem overlap94 : overlapB irow94 irow95 = true := by rfl
theorem overlap95 : overlapB irow95 irow96 = true := by rfl
theorem overlap96 : overlapB irow96 irow97 = true := by rfl
theorem overlap97 : overlapB irow97 irow98 = true := by rfl
theorem overlap98 : overlapB irow98 irow99 = true := by rfl
theorem overlap99 : overlapB irow99 irow100 = true := by rfl
theorem overlap100 : overlapB irow100 irow101 = true := by rfl
theorem overlap101 : overlapB irow101 irow102 = true := by rfl
theorem overlap102 : overlapB irow102 irow103 = true := by rfl
theorem overlap103 : overlapB irow103 irow104 = true := by rfl
theorem overlap104 : overlapB irow104 irow105 = true := by rfl
theorem overlap105 : overlapB irow105 irow106 = true := by rfl
theorem overlap106 : overlapB irow106 irow107 = true := by rfl
theorem overlap107 : overlapB irow107 irow108 = true := by rfl
theorem overlap108 : overlapB irow108 irow109 = true := by rfl
theorem overlap109 : overlapB irow109 irow110 = true := by rfl
theorem overlap110 : overlapB irow110 irow111 = true := by rfl
theorem overlap111 : overlapB irow111 irow112 = true := by rfl
theorem overlap112 : overlapB irow112 irow113 = true := by rfl
theorem overlap113 : overlapB irow113 irow114 = true := by rfl
theorem overlap114 : overlapB irow114 irow115 = true := by rfl
theorem overlap115 : overlapB irow115 irow116 = true := by rfl
theorem overlap116 : overlapB irow116 irow117 = true := by rfl
theorem overlap117 : overlapB irow117 irow118 = true := by rfl
theorem overlap118 : overlapB irow118 irow119 = true := by rfl
theorem overlap119 : overlapB irow119 irow120 = true := by rfl
theorem overlap120 : overlapB irow120 irow121 = true := by rfl
theorem overlap121 : overlapB irow121 irow122 = true := by rfl
theorem overlap122 : overlapB irow122 irow123 = true := by rfl
theorem overlap123 : overlapB irow123 irow124 = true := by rfl
theorem overlap124 : overlapB irow124 irow125 = true := by rfl
theorem overlap125 : overlapB irow125 irow126 = true := by rfl
theorem overlap126 : overlapB irow126 irow127 = true := by rfl
theorem overlap127 : overlapB irow127 irow128 = true := by rfl
theorem overlap128 : overlapB irow128 irow129 = true := by rfl
theorem overlap129 : overlapB irow129 irow130 = true := by rfl
theorem overlap130 : overlapB irow130 irow131 = true := by rfl

theorem raw_adj_checked : rawAdj rawRows = true := by
  simp only [rawRows,rawAdj,Bool.and_true,overlap0,overlap1,overlap2,overlap3,overlap4,overlap5,overlap6,overlap7,overlap8,overlap9,overlap10,overlap11,overlap12,overlap13,overlap14,overlap15,overlap16,overlap17,overlap18,overlap19,overlap20,overlap21,overlap22,overlap23,overlap24,overlap25,overlap26,overlap27,overlap28,overlap29,overlap30,overlap31,overlap32,overlap33,overlap34,overlap35,overlap36,overlap37,overlap38,overlap39,overlap40,overlap41,overlap42,overlap43,overlap44,overlap45,overlap46,overlap47,overlap48,overlap49,overlap50,overlap51,overlap52,overlap53,overlap54,overlap55,overlap56,overlap57,overlap58,overlap59,overlap60,overlap61,overlap62,overlap63,overlap64,overlap65,overlap66,overlap67,overlap68,overlap69,overlap70,overlap71,overlap72,overlap73,overlap74,overlap75,overlap76,overlap77,overlap78,overlap79,overlap80,overlap81,overlap82,overlap83,overlap84,overlap85,overlap86,overlap87,overlap88,overlap89,overlap90,overlap91,overlap92,overlap93,overlap94,overlap95,overlap96,overlap97,overlap98,overlap99,overlap100,overlap101,overlap102,overlap103,overlap104,overlap105,overlap106,overlap107,overlap108,overlap109,overlap110,overlap111,overlap112,overlap113,overlap114,overlap115,overlap116,overlap117,overlap118,overlap119,overlap120,overlap121,overlap122,overlap123,overlap124,overlap125,overlap126,overlap127,overlap128,overlap129,overlap130]

theorem adjacent_checked : adjCheck rows = true :=
  rawAdj_sound rawRows raw_adj_checked

def certFirst : Bool :=
  P837BookReflection.Frac.ltB irow0.lo P837BookReflection.base &&
    P837BookReflection.Frac.ltB (P837BookReflection.base+2/10^6) irow0.hi

theorem first_covers : ((rows[0]?).map (fun r => decide (r.lo < base ∧ base+2/10^6 < r.hi))) = some true := by
  have h : certFirst = true := rfl
  have H : irow0.erase.lo < base ∧ base+2/10^6 < irow0.erase.hi := by
    simpa [certFirst, P837BookReflection.Frac.ltB_true,val_lo,val_hi,
      base,P837BookReflection.base,P837BookReflection.Frac.val_add,P837BookReflection.Frac.val_div,P837BookReflection.Frac.val_pow,P837BookReflection.vl2,P837BookReflection.vl4,P837BookReflection.vl9,P837BookReflection.vl10] using h
  change some (decide (irow0.erase.lo < base ∧ base+2/10^6 < irow0.erase.hi)) = some true
  rw [decide_eq_true H]

private theorem vl162 : P837BookReflection.Frac.val (162:P837BookReflection.Frac) = (162:ℚ) := by
  simpa only [Nat.cast_ofNat] using (P837BookReflection.Frac.val_ofNat 162)
private theorem vl361 : P837BookReflection.Frac.val (361:P837BookReflection.Frac) = (361:ℚ) := by
  simpa only [Nat.cast_ofNat] using (P837BookReflection.Frac.val_ofNat 361)

def certLast : Bool := P837BookReflection.Frac.ltB ((162:P837BookReflection.Frac)/361+1/10^5) irow131.hi

theorem last_exceeds : ((rows.getLast?).map (fun r => decide ((162:ℚ)/361+1/10^5 < r.hi))) = some true := by
  have h : certLast = true := rfl
  have H : (162:ℚ)/361+1/10^5 < irow131.erase.hi := by
    simpa [certLast,P837BookReflection.Frac.ltB_true,val_hi,vl162,vl361,P837BookReflection.Frac.val_add,P837BookReflection.Frac.val_div,P837BookReflection.Frac.val_pow,P837BookReflection.vl1,P837BookReflection.vl10] using h
  change some (decide ((162:ℚ)/361+1/10^5 < irow131.erase.hi)) = some true
  rw [decide_eq_true H]

private theorem cover_aux (a : Row) (t : List Row) (x : ℝ)
    (h : adjCheck (a::t) = true) (hlo : (a.lo:ℝ) ≤ x)
    (hhi : x ≤ (((a::t).getLast (by simp)).hi:ℝ)) :
    ∃ r ∈ a::t, (r.lo:ℝ) ≤ x ∧ x ≤ (r.hi:ℝ) := by
  induction t generalizing a with
  | nil => exact ⟨a, by simp, hlo, hhi⟩
  | cons b t ih =>
    by_cases ha : x ≤ (a.hi:ℝ)
    · exact ⟨a, by simp, hlo, ha⟩
    · have hd : a.overlap b = true ∧ adjCheck (b::t) = true := by
        simpa only [adjCheck, Bool.and_eq_true] using h
      have hb : b.lo + (2:ℚ)/10^7 < a.hi ∧ a.hi < b.hi := by
        exact of_decide_eq_true hd.1
      have hq : b.lo < a.hi := by linarith [hb.1]
      have hr : ((b.lo:ℚ):ℝ) < (a.hi:ℝ) := Rat.cast_lt.mpr hq
      have hb' : (b.lo:ℝ) ≤ x := (hr.trans (lt_of_not_ge ha)).le
      have hh : x ≤ (((b::t).getLast (by simp)).hi:ℝ) := by
        simpa only [List.getLast_cons_cons] using hhi
      obtain ⟨r, hrm, hl, hu⟩ := ih b hd.2 hb' hh
      exact ⟨r, List.mem_cons_of_mem _ hrm, hl, hu⟩

private theorem cover_by_checks (ls : List Row) (x : ℝ)
    (hl : (ls[0]?).map (fun r => decide (r.lo < base ∧ base+2/10^6 < r.hi)) = some true)
    (hh : ls.getLast?.map (fun r => decide ((162:ℚ)/361+1/10^5 < r.hi)) = some true)
    (hadj : adjCheck ls = true)
    (hx : (base:ℝ) ≤ x) (hy : x ≤ (162:ℝ)/361) :
    ∃ r ∈ ls, (r.lo:ℝ) ≤ x ∧ x ≤ (r.hi:ℝ) := by
  cases ls with
  | nil => simp at hl
  | cons a t =>
    have ht : (a::t : List Row) ≠ [] := by simp
    have hfirstD : decide (a.lo < base ∧ base+2/10^6 < a.hi) = true := by
      simpa only [List.getElem?_cons_zero, Option.map, Option.some.injEq] using hl
    have hfirst : a.lo < base := (of_decide_eq_true hfirstD).1
    have hlastD : decide ((162:ℚ)/361+1/10^5 < ((a::t).getLast ht).hi) = true := by
      simpa only [List.getLast?_eq_some_getLast ht, Option.map, Option.some.injEq] using hh
    have hlast : (162:ℚ)/361 < ((a::t).getLast ht).hi := by
      linarith [of_decide_eq_true hlastD]
    have hfirstR : (a.lo:ℝ) < (base:ℝ) := Rat.cast_lt.mpr hfirst
    have hlastR : (162:ℝ)/361 < (((a::t).getLast ht).hi:ℝ) := by
      have q : (((162:ℚ)/361:ℚ):ℝ) < (((a::t).getLast ht).hi:ℝ) := Rat.cast_lt.mpr hlast
      simpa only [Rat.cast_div, Rat.cast_ofNat] using q
    exact cover_aux a t x hadj (hfirstR.le.trans hx) (hy.trans hlastR.le)

theorem certificate_covers (x : ℝ) (hx : (base:ℝ) ≤ x) (hy : x ≤ (162:ℝ)/361) :
    ∃ r ∈ rows, r.Good ∧ (r.lo:ℝ) ≤ x ∧ x ≤ (r.hi:ℝ) := by
  obtain ⟨r, hr, hlo, hhi⟩ := cover_by_checks rows x first_covers last_exceeds adjacent_checked hx hy
  exact ⟨r,hr,every_row_good hr,hlo,hhi⟩

end P837BookAudit

namespace P837BookRow
open P837BookAudit P837BookTemplate P837Substitution

theorem all_rows_D : rows.all (fun r => decide (10≤r.D)) = true := by decide

noncomputable def actual_row_value (r : Row) : ℝ :=
  optimum (verts r.D) (verts_nonempty r.D) (book r.D) (P837BookTemplate.valid r.D) (coeff r.D (q1 r) (q2 r))

theorem coverage_actual_windows (p : ℝ) (hL : (4/9:ℝ)≤p) (hR : p≤162/361) :
    ∃ r ∈ rows, 10≤r.D ∧ actual_row_value r-(width r:ℝ)≤p ∧ p≤actual_row_value r := by
  have hL' : (base:ℝ)≤p := by
    have he : (base:ℝ) = (4/9:ℝ) := by norm_num [base]
    rwa [he]
  obtain ⟨r,hr,hr',hlo,hhi⟩ := certificate_covers p hL' hR
  refine ⟨r,hr,of_decide_eq_true (List.all_eq_true.mp all_rows_D r hr),?_⟩
  exact row_actual_window r hr' hlo hhi

end P837BookRow

section PMCombined4

namespace PM837BookSplit

abbrev Coverage : Prop :=
∀ p : ℝ, (4 / 9 : ℝ) ≤ p → p ≤ 162 / 361 →
  ∃ (D m n : ℕ) (z : ℝ), 10 ≤ D ∧
    (let L := Finset.Icc 3 (D + 2)
     let B := insert 1 (insert 2 L)
     let V := insert 0 B
     let T := Finset.product ({0} : Finset ℕ)
         ((B.product B).filter (fun e => e.1 < e.2)) ∪
       Finset.product ({1} : Finset ℕ) (Finset.product ({2} : Finset ℕ) L)
     let b := fun j : ℕ => if j = 0 then (4 / 9 : ℚ) else (4 / 9 : ℚ) * (1 - 1 / (j : ℚ))
     let q := fun i : ℕ => if i = 0 then (0 : ℝ) else if i = 1 then ((b m : ℚ) : ℝ)
       else if i = 2 then ((b n : ℚ) : ℝ) else ((D : ℝ) * (4 / 9)) / (D : ℝ)
     let F := fun w : ℕ → ℝ =>
       6 * T.sum (fun e => w e.1 * (w e.2.1 * w e.2.2)) + V.sum (fun i => q i * (w i)^3)
     let W := fun w : ℕ → ℝ => (∀ i ∈ V, 0 ≤ w i) ∧ V.sum w = 1
     let width := ((3 * ((D : ℚ) - 7) / (250 * (D : ℚ)^3) : ℚ) : ℝ)
     z - width ≤ p ∧ p ≤ z ∧ (∀ w, W w → F w ≤ z) ∧ ∃ w, W w ∧ F w = z)

abbrev Halving : Prop :=

let S : Set ℝ :=
  let weights := fun (R : Finset ℕ) (w : ℕ → ℝ) =>
      (∀ i ∈ R, 0 ≤ w i) ∧ R.sum w = 1
    let cubic := fun (T : Finset (ℕ × ℕ × ℕ)) (w : ℕ → ℝ) =>
      6 * T.sum (fun p => w p.1 * (w p.2.1 * w p.2.2))
    { x | 0 ≤ x ∧ ∀ η > (0 : ℝ),
        ∃ (R : Finset ℕ) (T : Finset (ℕ × ℕ × ℕ)) (w : ℕ → ℝ),
          (∀ p ∈ T, p.1 < p.2.1 ∧ p.2.1 < p.2.2 ∧
            p.1 ∈ R ∧ p.2.1 ∈ R ∧ p.2.2 ∈ R) ∧ weights R w ∧
          x - η < cubic T w ∧ ∀ u, weights R u → cubic T u ≤ x }
;
∀ p : ℝ, 4/9 + 2/10^6 < p → p ≤ 162/361 →
    ∃ u ∈ Set.Icc (4/9:ℝ) (4/9+(p-4/9)/2), u ∈ S → p ∈ S

open P837Substitution P837BookTemplate
open P837BookAudit (Row width)
open P837BookRow (q1 q2 actual_row_value)

theorem coverage : Coverage := by
  intro p hpL hpU
  obtain ⟨r, _, hD, hL, hU⟩ := P837BookRow.coverage_actual_windows p hpL hpU
  refine ⟨r.D, r.m, r.n, actual_row_value r, hD, hL, hU, ?_⟩
  exact isOptimum_optimum (verts r.D) (verts_nonempty r.D) (book r.D) (valid r.D)
    (coeff r.D (q1 r) (q2 r))

end PM837BookSplit
end PMCombined4

theorem goal : (
  ∀ p : ℝ, (4 / 9 : ℝ) ≤ p → p ≤ 162 / 361 →
    ∃ (D m n : ℕ) (z : ℝ), 10 ≤ D ∧
      (let L := Finset.Icc 3 (D + 2)
       let B := insert 1 (insert 2 L)
       let V := insert 0 B
       let T := Finset.product ({0} : Finset ℕ)
           ((B.product B).filter (fun e => e.1 < e.2)) ∪
         Finset.product ({1} : Finset ℕ) (Finset.product ({2} : Finset ℕ) L)
       let b := fun j : ℕ => if j = 0 then (4 / 9 : ℚ) else (4 / 9 : ℚ) * (1 - 1 / (j : ℚ))
       let q := fun i : ℕ => if i = 0 then (0 : ℝ) else if i = 1 then ((b m : ℚ) : ℝ)
         else if i = 2 then ((b n : ℚ) : ℝ) else ((D : ℝ) * (4 / 9)) / (D : ℝ)
       let F := fun w : ℕ → ℝ =>
         6 * T.sum (fun e => w e.1 * (w e.2.1 * w e.2.2)) + V.sum (fun i => q i * (w i)^3)
       let W := fun w : ℕ → ℝ => (∀ i ∈ V, 0 ≤ w i) ∧ V.sum w = 1
       let width := ((3 * ((D : ℚ) - 7) / (250 * (D : ℚ)^3) : ℚ) : ℝ)
       z - width ≤ p ∧ p ≤ z ∧ (∀ w, W w → F w ≤ z) ∧ ∃ w, W w ∧ F w = z)
) :=
  by
    exact PM837BookSplit.coverage

end ProofMeshHelpers
example : proofMeshFrozenType := @goal
end ProofMesh.Node_p837_book_certified_windows_v1
end
