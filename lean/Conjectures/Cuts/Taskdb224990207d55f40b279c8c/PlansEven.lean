import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.FactorAlgebra
import Conjectures.Cuts.Taskdb224990207d55f40b279c8c.GroupRings

namespace Even4AP.PlansEven
open Finset Polynomial PrimePowerAP PrimePowerAP.ClassProduct PrimePowerAP.IntegerMixer PrimePowerAP.ComponentCyclo

def CW11 : ℕ := 0x9000021000081000201000801002001008001020001080001200001
def CW22 : ℕ := 0xa0000140000480002100008200010400040800201000802001004004008020010080020100040400082000108000210000440000a00001

def decode2 (w d r e : ℕ) : ℤ :=
  let b := (Nat.shiftRight w (2 * (d * r + Nat.mod e d))) &&& 3
  if b = 1 then 1 else if b = 2 then -1 else 0

def coord11 (r e : ℕ) : ℤ := decode2 CW11 11 r e
def coord22 (r e : ℕ) : ℤ := decode2 CW22 22 r e

private def coordinateWord2 : ℕ → ℕ
  | 1 => 0x1
  | 2 => 0x9
  | 3 => 0x921
  | 4 => 0x8421
  | 5 => 0x9021081201
  | 6 => 0xa144a1
  | 8 => 0x8040201008040201
  | 10 => 0xa0140482108210440a01
  | 12 => 0x880440220110408804102201
  | 16 => 0x8000400020001000080004000200010000800040002000100008000400020001
  | _ => 0

def baseCoord (d r e : ℕ) : ℤ := digit (coordinateWord2 d) (r * d + Nat.mod e d)

def baseCoordEven : ℕ → ℕ → ℕ → ℤ
  | 11, r, e => coord11 r e
  | 22, r, e => coord22 r e
  | 8, r, e => baseCoord 8 r (Nat.mod e 8)
  | 12, r, e => baseCoord 12 r (Nat.mod e 12)
  | 16, r, e => baseCoord 16 r (Nat.mod e 16)
  | d, r, e => PrimePowerAP.ComponentCyclo.coord d r e

private def pow19Go (f : ℕ → ℕ) (e : ℕ) : ℕ → ℤ → ℤ
  | 0, acc => acc
  | n + 1, acc => pow19Go f e n (acc + ((f n : ℤ) * ((n ^ e : ℕ) : ℤ)))

private theorem pow19Go_eq (f : ℕ → ℕ) (e n : ℕ) (acc : ℤ) :
    pow19Go f e n acc = acc + ∑ t ∈ range n, ((f t : ℤ) * ((t ^ e : ℕ) : ℤ)) := by
  induction n generalizing acc with
  | zero => simp [pow19Go]
  | succ n ih =>
    rw [pow19Go, ih, Finset.sum_range_succ]
    ring

def wsum19Val (f : ℕ → ℕ) (e : ℕ) : ℤ := pow19Go f e 19 0

theorem wsum19Val_eq (f : ℕ → ℕ) (e : ℕ) :
    wsum19Val f e = (weighted 19 f (fun t => t ^ e) : ℤ) := by
  unfold wsum19Val weighted
  rw [pow19Go_eq, zero_add, Nat.cast_sum]
  apply sum_congr rfl; intro t _
  rw [Nat.cast_mul]

private def up11 : ℕ → ℕ → ℕ
  | 0, 0 => 6400564571637795
  | 0, 1 => 29908320956514
  | 0, 3 => 1158019755420528
  | 0, 5 => 10546818239837880
  | 0, 7 => 34452309887238672
  | 0, 9 => 46856416525115340
  | 0, 11 => 27591032711438352
  | 0, 13 => 6743617790213304
  | 0, 15 => 587629719396720
  | 0, 17 => 11940656041314
  | 1, 1 => 115269978931393338
  | 1, 3 => 1742497589826040944
  | 1, 5 => 10980663631846330968
  | 1, 7 => 29138169343842728208
  | 1, 9 => 34629334848697860700
  | 1, 11 => 18547514483667131664
  | 1, 13 => 4225726761450431832
  | 1, 15 => 348817517731119216
  | 1, 17 => 6789711417542586
  | 2, 0 => 34010587470646965
  | 2, 2 => 1466733997687182417
  | 2, 4 => 15890252591229456420
  | 2, 6 => 65913396872452375428
  | 2, 8 => 117978467626172688678
  | 2, 10 => 95079347243851640670
  | 2, 12 => 33777913802110834356
  | 2, 14 => 4788926194797613620
  | 2, 16 => 210057719170457421
  | 2, 18 => 1222827366033561
  | 3, 1 => 324704861115477318
  | 3, 3 => 7417038024099853776
  | 3, 5 => 51062818126845105000
  | 3, 7 => 140721637317781641264
  | 3, 9 => 170779627541288602980
  | 3, 11 => 92693338870568804784
  | 3, 13 => 21313302708753733608
  | 3, 15 => 1771193198013195600
  | 3, 17 => 34653521831331078
  | 4, 0 => 17949050706872235
  | 4, 2 => 1385129865718145187
  | 4, 4 => 17680600084280345820
  | 4, 6 => 78086940886185053004
  | 4, 8 => 144398292826054706010
  | 4, 10 => 118711510072384793850
  | 4, 12 => 42742992151496935116
  | 4, 14 => 6118708587992614620
  | 4, 16 => 270344508056316243
  | 4, 18 => 1582736050364475
  | 5, 1 => 102035110423013226
  | 5, 3 => 2958523477291328688
  | 5, 5 => 22420392577952078808
  | 5, 7 => 64818951628516332624
  | 5, 9 => 80923977270045889980
  | 5, 11 => 44749217992531570128
  | 5, 13 => 10425863695699318104
  | 5, 15 => 874956026163637296
  | 5, 17 => 17248804148182698
  | 6, 0 => 2351463467163340
  | 6, 2 => 237198544849289286
  | 6, 4 => 3445425017758143360
  | 6, 6 => 16257960550073382504
  | 6, 8 => 31247965494004895064
  | 6, 10 => 26340270205758614820
  | 6, 12 => 9651082690657812768
  | 6, 14 => 1399438211458925160
  | 6, 16 => 62443772520503868
  | 6, 18 => 368434724339398
  | 7, 1 => 8463864496019616
  | 7, 3 => 285044435886279072
  | 7, 5 => 2350310691558785760
  | 7, 7 => 7147069441518603168
  | 7, 9 => 9220473845619081760
  | 7, 11 => 5216373962633684448
  | 7, 13 => 1235815882784523936
  | 7, 15 => 105042211724010720
  | 7, 17 => 2091671490902976
  | 8, 0 => 100756167346185
  | 8, 2 => 11812574397506103
  | 8, 4 => 188656614160487460
  | 8, 6 => 945428006919041100
  | 8, 8 => 1891078551020770254
  | 8, 10 => 1639129288267721250
  | 8, 12 => 612958375285005204
  | 8, 14 => 90271218454089660
  | 8, 16 => 4077299251870065
  | 8, 18 => 24293920403103
  | 9, 1 => 264793561360614
  | 9, 3 => 9885759398781552
  | 9, 5 => 87544004783763528
  | 9, 7 => 279866758726011600
  | 9, 9 => 374314780066115460
  | 9, 11 => 217531568110860432
  | 9, 13 => 52611064710179976
  | 9, 15 => 4545372874092336
  | 9, 17 => 91710729614790
  | _, _ => 0

private def down11 : ℕ → ℕ → ℕ
  | 0, 2 => 234468798821829
  | 0, 4 => 4037001102840420
  | 0, 6 => 21395375335305972
  | 0, 8 => 44632672049859894
  | 0, 10 => 39949487969661270
  | 0, 12 => 15318919104020532
  | 0, 14 => 2301656315664420
  | 0, 16 => 105665667805269
  | 0, 18 => 638127588813
  | 1, 0 => 22378639384970801
  | 1, 2 => 489994892928524061
  | 1, 4 => 4901478148681463700
  | 1, 6 => 19828308055871861364
  | 1, 8 => 35059699821771921582
  | 1, 10 => 28051534889339290758
  | 1, 12 => 9918268888019691108
  | 1, 14 => 1401446602424758500
  | 1, 16 => 61317668488329513
  | 1, 18 => 356260499768069
  | 2, 1 => 287515621677124566
  | 2, 3 => 5504999363014623696
  | 2, 5 => 36141356905476860520
  | 2, 7 => 97542640610608196016
  | 2, 9 => 116999822699984049540
  | 2, 11 => 63029709449437983408
  | 2, 13 => 14417445265977432168
  | 2, 15 => 1193555851640940240
  | 2, 17 => 23283694491719382
  | 3, 0 => 30322915558782075
  | 3, 2 => 1868677411459723443
  | 3, 4 => 22049573268340404540
  | 3, 6 => 94264586864108286444
  | 3, 8 => 171326735036349510618
  | 3, 10 => 139355543417641486650
  | 3, 12 => 49814871586018972524
  | 3, 14 => 7093978189557242940
  | 3, 16 => 312203300907713283
  | 3, 18 => 1822180355622891
  | 4, 1 => 221077710621643518
  | 4, 3 => 5774329004200019280
  | 4, 5 => 41738237657920104840
  | 4, 7 => 117719094465098348976
  | 4, 9 => 144788757686441093940
  | 4, 11 => 79272693137480557104
  | 4, 13 => 18338905443662947080
  | 4, 15 => 1530899430144135120
  | 4, 17 => 30056233357296702
  | 5, 0 => 7553189165435931
  | 5, 2 => 680771915015475213
  | 5, 4 => 9314910770790013740
  | 5, 6 => 42541268114700492228
  | 5, 8 => 80171666172707429034
  | 5, 10 => 66710254563862707798
  | 5, 12 => 24220584350010623484
  | 5, 14 => 3488400697389694740
  | 5, 16 => 154846931298751251
  | 5, 18 => 909877830728133
  | 6, 1 => 33892386233877018
  | 6, 3 => 1067134940812709808
  | 6, 5 => 8448519620060757720
  | 6, 7 => 25044653457586580688
  | 6, 9 => 31765596911635893020
  | 6, 11 => 17756361149861425104
  | 6, 13 => 4169399541729458904
  | 6, 15 => 351975459136075440
  | 6, 17 => 6970918216291866
  | 7, 0 => 559583254933520
  | 7, 2 => 61522151612172696
  | 7, 4 => 941550299043259680
  | 7, 6 => 4587163251059782848
  | 7, 8 => 9000554284815926976
  | 7, 10 => 7695456307007142960
  | 7, 12 => 2848776011917556448
  | 7, 14 => 416304513320014080
  | 7, 16 => 18688799290023216
  | 7, 18 => 110806391079032
  | 8, 1 => 1578725771827230
  | 8, 3 => 56033813624403888
  | 8, 5 => 478292909102484840
  | 8, 7 => 1488563127753580944
  | 8, 9 => 1951639584502513620
  | 8, 11 => 1117118380231348560
  | 8, 13 => 267002031862546344
  | 8, 15 => 22850885234052720
  | 8, 17 => 457519761482238
  | 9, 0 => 16372326795396
  | 9, 2 => 2036028402051930
  | 9, 4 => 33951315582550080
  | 9, 6 => 175563622617895512
  | 9, 8 => 359358899514059016
  | 9, 10 => 316925396216325468
  | 9, 12 => 120108845381484960
  | 9, 14 => 17876131574609880
  | 9, 16 => 814315314811284
  | 9, 18 => 4886030196762
  | _, _ => 0

private theorem basis11r0 : ∀ e : Fin 19,
    wsum19Val (up11 0) e.val - wsum19Val (down11 0) e.val =
      (6402373705728000 : ℤ) * baseCoordEven 11 0 e.val := by decide +kernel
private theorem basis11r1 : ∀ e : Fin 19,
    wsum19Val (up11 1) e.val - wsum19Val (down11 1) e.val =
      (6402373705728000 : ℤ) * baseCoordEven 11 1 e.val := by decide +kernel
private theorem basis11r2 : ∀ e : Fin 19,
    wsum19Val (up11 2) e.val - wsum19Val (down11 2) e.val =
      (6402373705728000 : ℤ) * baseCoordEven 11 2 e.val := by decide +kernel
private theorem basis11r3 : ∀ e : Fin 19,
    wsum19Val (up11 3) e.val - wsum19Val (down11 3) e.val =
      (6402373705728000 : ℤ) * baseCoordEven 11 3 e.val := by decide +kernel
private theorem basis11r4 : ∀ e : Fin 19,
    wsum19Val (up11 4) e.val - wsum19Val (down11 4) e.val =
      (6402373705728000 : ℤ) * baseCoordEven 11 4 e.val := by decide +kernel
private theorem basis11r5 : ∀ e : Fin 19,
    wsum19Val (up11 5) e.val - wsum19Val (down11 5) e.val =
      (6402373705728000 : ℤ) * baseCoordEven 11 5 e.val := by decide +kernel
private theorem basis11r6 : ∀ e : Fin 19,
    wsum19Val (up11 6) e.val - wsum19Val (down11 6) e.val =
      (6402373705728000 : ℤ) * baseCoordEven 11 6 e.val := by decide +kernel
private theorem basis11r7 : ∀ e : Fin 19,
    wsum19Val (up11 7) e.val - wsum19Val (down11 7) e.val =
      (6402373705728000 : ℤ) * baseCoordEven 11 7 e.val := by decide +kernel
private theorem basis11r8 : ∀ e : Fin 19,
    wsum19Val (up11 8) e.val - wsum19Val (down11 8) e.val =
      (6402373705728000 : ℤ) * baseCoordEven 11 8 e.val := by decide +kernel
private theorem basis11r9 : ∀ e : Fin 19,
    wsum19Val (up11 9) e.val - wsum19Val (down11 9) e.val =
      (6402373705728000 : ℤ) * baseCoordEven 11 9 e.val := by decide +kernel

def plan11 : IntegerMixer.Mixer (Nat.totient 11) where
  samples := 19
  den := 6402373705728000
  positive := by decide
  H := baseCoordEven 11
  up := up11
  down := down11
  basis r hr e he := by
    change r < 10 at hr
    change e < 19 at he
    interval_cases r
    · rw [← wsum19Val_eq, ← wsum19Val_eq]; exact basis11r0 ⟨e, he⟩
    · rw [← wsum19Val_eq, ← wsum19Val_eq]; exact basis11r1 ⟨e, he⟩
    · rw [← wsum19Val_eq, ← wsum19Val_eq]; exact basis11r2 ⟨e, he⟩
    · rw [← wsum19Val_eq, ← wsum19Val_eq]; exact basis11r3 ⟨e, he⟩
    · rw [← wsum19Val_eq, ← wsum19Val_eq]; exact basis11r4 ⟨e, he⟩
    · rw [← wsum19Val_eq, ← wsum19Val_eq]; exact basis11r5 ⟨e, he⟩
    · rw [← wsum19Val_eq, ← wsum19Val_eq]; exact basis11r6 ⟨e, he⟩
    · rw [← wsum19Val_eq, ← wsum19Val_eq]; exact basis11r7 ⟨e, he⟩
    · rw [← wsum19Val_eq, ← wsum19Val_eq]; exact basis11r8 ⟨e, he⟩
    · rw [← wsum19Val_eq, ← wsum19Val_eq]; exact basis11r9 ⟨e, he⟩

private def up22 : ℕ → ℕ → ℕ
  | 0, 0 => 6400859693045259
  | 0, 1 => 24946013228994
  | 0, 3 => 960195627479088
  | 0, 5 => 8702046972106488
  | 0, 7 => 28310442699279312
  | 0, 9 => 38374096143814860
  | 0, 11 => 22533656963502672
  | 0, 13 => 5494827292698744
  | 0, 15 => 477884838830256
  | 0, 17 => 9694697926914
  | 1, 1 => 115215474474814662
  | 1, 3 => 1740393706089991056
  | 1, 5 => 10961551532424670632
  | 1, 7 => 29075870887896663792
  | 1, 9 => 34544756167412219300
  | 1, 11 => 18497783845621572336
  | 1, 13 => 4213586763269184168
  | 1, 15 => 347760741452087184
  | 1, 17 => 6768256429881414
  | 2, 0 => 34010588570225529
  | 2, 2 => 1466734153039403805
  | 2, 4 => 15890255469301795380
  | 2, 6 => 65913413097039000948
  | 2, 8 => 117978503274896895774
  | 2, 10 => 95079380576478560262
  | 2, 12 => 33777927064270230660
  | 2, 14 => 4788928250934001380
  | 2, 16 => 210057816134406321
  | 2, 18 => 1222827965335173
  | 3, 1 => 324650007561571002
  | 3, 3 => 7414919842096237104
  | 3, 5 => 51043569592841915544
  | 3, 7 => 140658875729490929616
  | 3, 9 => 170694398714703512220
  | 3, 11 => 92643215228641271376
  | 3, 13 => 21301064531900663832
  | 3, 15 => 1770127707784387248
  | 3, 17 => 34631886989292282
  | 4, 0 => 17949050708197827
  | 4, 2 => 1385129865912865227
  | 4, 4 => 17680600088020914300
  | 4, 6 => 78086940907991812524
  | 4, 8 => 144398292875474991210
  | 4, 10 => 118711510119926635626
  | 4, 12 => 42742992170911166316
  | 4, 14 => 6118708591074915900
  | 4, 16 => 270344508204854763
  | 4, 18 => 1582736051300835
  | 5, 1 => 101980256089309974
  | 5, 3 => 2956405261929746256
  | 5, 5 => 22401143712958378536
  | 5, 7 => 64756188876720195504
  | 5, 9 => 80838746758554341700
  | 5, 11 => 44699093303608057392
  | 5, 13 => 10413625250813675688
  | 5, 15 => 873890511623731152
  | 5, 17 => 17227168794608598
  | 6, 0 => 2351463467163682
  | 6, 2 => 237198544849341000
  | 6, 4 => 3445425017759165400
  | 6, 6 => 16257960550079508624
  | 6, 8 => 31247965494019160172
  | 6, 10 => 26340270205772704896
  | 6, 12 => 9651082690663716120
  | 6, 14 => 1399438211459886000
  | 6, 16 => 62443772520551298
  | 6, 18 => 368434724339704
  | 7, 1 => 8409010161834144
  | 7, 3 => 282926220503381088
  | 7, 5 => 2331061826346858528
  | 7, 7 => 7084306688932148832
  | 7, 9 => 9135243332950248800
  | 7, 11 => 5166249272958807072
  | 7, 13 => 1223577437701629024
  | 7, 15 => 103976697165785376
  | 7, 17 => 2070036136934784
  | 8, 0 => 100756167346185
  | 8, 2 => 11812574397506103
  | 8, 4 => 188656614160487460
  | 8, 6 => 945428006919041100
  | 8, 8 => 1891078551020770254
  | 8, 10 => 1639129288267721250
  | 8, 12 => 612958375285005204
  | 8, 14 => 90271218454089660
  | 8, 16 => 4077299251870065
  | 8, 18 => 24293920403103
  | 9, 1 => 209939227175106
  | 9, 3 => 7767544015881936
  | 9, 5 => 68295139571819160
  | 9, 7 => 217104006139493616
  | 9, 9 => 289084267397185260
  | 9, 11 => 167406878435919408
  | 9, 13 => 40372619627267928
  | 9, 15 => 3479858315865360
  | 9, 17 => 70075375646562
  | _, _ => 0

private def down22 : ℕ → ℕ → ℕ
  | 0, 2 => 194964940204749
  | 0, 4 => 3338725462995780
  | 0, 6 => 17615346130834452
  | 0, 8 => 36611398851166854
  | 0, 10 => 32670012352855878
  | 0, 12 => 12495913787208852
  | 0, 14 => 1873539662288580
  | 0, 16 => 85858326428589
  | 0, 18 => 517722200853
  | 1, 0 => 22375336732072399
  | 1, 2 => 489568284047859939
  | 1, 4 => 4894153621082376300
  | 1, 6 => 19789580435173002636
  | 1, 8 => 34979067332039534418
  | 1, 10 => 27979478833709874042
  | 1, 12 => 9890675357502740892
  | 1, 14 => 1397305331793481500
  | 1, 16 => 61127728633718487
  | 1, 18 => 355114356423931
  | 2, 1 => 287515640689259526
  | 2, 3 => 5505000160132883088
  | 2, 5 => 36141364670622222312
  | 2, 7 => 97542667453525772400
  | 2, 9 => 116999860986739276260
  | 2, 11 => 63029732917204720368
  | 2, 13 => 14417451200178618984
  | 2, 15 => 1193556383955769104
  | 2, 17 => 23283705581333190
  | 3, 0 => 30319592456656773
  | 3, 2 => 1868247984162346317
  | 3, 4 => 22042197663434085060
  | 3, 6 => 94225576840640452116
  | 3, 8 => 171245492523777808422
  | 3, 10 => 139282925395592157894
  | 3, 12 => 49787057348995831956
  | 3, 14 => 7089803087048862660
  | 3, 16 => 312011781367952637
  | 3, 18 => 1821024533626389
  | 4, 1 => 221077710645021918
  | 4, 3 => 5774329005217750800
  | 4, 5 => 41738237668186556616
  | 4, 7 => 117719094501751322736
  | 4, 9 => 144788757740294939700
  | 4, 11 => 79272693171400485744
  | 4, 13 => 18338905452456114120
  | 4, 15 => 1530899430951005712
  | 4, 17 => 30056233374457182
  | 5, 0 => 7549866018690117
  | 5, 2 => 680342481280496403
  | 5, 4 => 9307535044303113300
  | 5, 6 => 42502257393701273532
  | 5, 8 => 80090422102879523478
  | 5, 10 => 66637635064586531946
  | 5, 12 => 24192769517552232324
  | 5, 14 => 3484225501481313900
  | 5, 16 => 154655407307909709
  | 5, 18 => 908721980960091
  | 6, 1 => 33892386233883138
  | 6, 3 => 1067134940812983984
  | 6, 5 => 8448519620063602296
  | 6, 7 => 25044653457597018960
  | 6, 9 => 31765596911651645900
  | 6, 11 => 17756361149871608784
  | 6, 13 => 4169399541732166392
  | 6, 15 => 351975459136330032
  | 6, 17 => 6970918216297410
  | 7, 0 => 556260108160576
  | 7, 2 => 61092717873146424
  | 7, 4 => 934174572477429600
  | 7, 6 => 4548152529593679552
  | 7, 8 => 8919310213914987744
  | 7, 10 => 7622836806684713328
  | 7, 12 => 2820961179026364192
  | 7, 14 => 412129317342067200
  | 7, 16 => 18497275295789664
  | 7, 18 => 109650541289368
  | 8, 1 => 1578725771827230
  | 8, 3 => 56033813624403888
  | 8, 5 => 478292909102484840
  | 8, 7 => 1488563127753580944
  | 8, 9 => 1951639584502513620
  | 8, 11 => 1117118380231348560
  | 8, 13 => 267002031862546344
  | 8, 15 => 22850885234052720
  | 8, 17 => 457519761482238
  | 9, 0 => 13049180022450
  | 9, 2 => 1606594663025352
  | 9, 4 => 26575589016713880
  | 9, 6 => 136552901151755088
  | 9, 8 => 278114828613032268
  | 9, 10 => 244305895893808320
  | 9, 12 => 92294012490255576
  | 9, 14 => 13700935596656880
  | 9, 16 => 622791320577426
  | 9, 18 => 3730180407096
  | _, _ => 0

private theorem basis22r0 : ∀ e : Fin 19,
    wsum19Val (up22 0) e.val - wsum19Val (down22 0) e.val =
      (6402373705728000 : ℤ) * baseCoordEven 22 0 e.val := by decide +kernel
private theorem basis22r1 : ∀ e : Fin 19,
    wsum19Val (up22 1) e.val - wsum19Val (down22 1) e.val =
      (6402373705728000 : ℤ) * baseCoordEven 22 1 e.val := by decide +kernel
private theorem basis22r2 : ∀ e : Fin 19,
    wsum19Val (up22 2) e.val - wsum19Val (down22 2) e.val =
      (6402373705728000 : ℤ) * baseCoordEven 22 2 e.val := by decide +kernel
private theorem basis22r3 : ∀ e : Fin 19,
    wsum19Val (up22 3) e.val - wsum19Val (down22 3) e.val =
      (6402373705728000 : ℤ) * baseCoordEven 22 3 e.val := by decide +kernel
private theorem basis22r4 : ∀ e : Fin 19,
    wsum19Val (up22 4) e.val - wsum19Val (down22 4) e.val =
      (6402373705728000 : ℤ) * baseCoordEven 22 4 e.val := by decide +kernel
private theorem basis22r5 : ∀ e : Fin 19,
    wsum19Val (up22 5) e.val - wsum19Val (down22 5) e.val =
      (6402373705728000 : ℤ) * baseCoordEven 22 5 e.val := by decide +kernel
private theorem basis22r6 : ∀ e : Fin 19,
    wsum19Val (up22 6) e.val - wsum19Val (down22 6) e.val =
      (6402373705728000 : ℤ) * baseCoordEven 22 6 e.val := by decide +kernel
private theorem basis22r7 : ∀ e : Fin 19,
    wsum19Val (up22 7) e.val - wsum19Val (down22 7) e.val =
      (6402373705728000 : ℤ) * baseCoordEven 22 7 e.val := by decide +kernel
private theorem basis22r8 : ∀ e : Fin 19,
    wsum19Val (up22 8) e.val - wsum19Val (down22 8) e.val =
      (6402373705728000 : ℤ) * baseCoordEven 22 8 e.val := by decide +kernel
private theorem basis22r9 : ∀ e : Fin 19,
    wsum19Val (up22 9) e.val - wsum19Val (down22 9) e.val =
      (6402373705728000 : ℤ) * baseCoordEven 22 9 e.val := by decide +kernel

def plan22 : IntegerMixer.Mixer (Nat.totient 22) where
  samples := 19
  den := 6402373705728000
  positive := by decide
  H := baseCoordEven 22
  up := up22
  down := down22
  basis r hr e he := by
    change r < 10 at hr
    change e < 19 at he
    interval_cases r
    · rw [← wsum19Val_eq, ← wsum19Val_eq]; exact basis22r0 ⟨e, he⟩
    · rw [← wsum19Val_eq, ← wsum19Val_eq]; exact basis22r1 ⟨e, he⟩
    · rw [← wsum19Val_eq, ← wsum19Val_eq]; exact basis22r2 ⟨e, he⟩
    · rw [← wsum19Val_eq, ← wsum19Val_eq]; exact basis22r3 ⟨e, he⟩
    · rw [← wsum19Val_eq, ← wsum19Val_eq]; exact basis22r4 ⟨e, he⟩
    · rw [← wsum19Val_eq, ← wsum19Val_eq]; exact basis22r5 ⟨e, he⟩
    · rw [← wsum19Val_eq, ← wsum19Val_eq]; exact basis22r6 ⟨e, he⟩
    · rw [← wsum19Val_eq, ← wsum19Val_eq]; exact basis22r7 ⟨e, he⟩
    · rw [← wsum19Val_eq, ← wsum19Val_eq]; exact basis22r8 ⟨e, he⟩
    · rw [← wsum19Val_eq, ← wsum19Val_eq]; exact basis22r9 ⟨e, he⟩

private def readWeight (width data i : ℕ) := Nat.land (Nat.shiftRight data (width * i)) ((1 <<< width) - 1)

private def positive8 : ℕ → ℕ
  | 0 => 0x8e800025d00000e88221
  | 1 => 0xc00000456000041a0000
  | 2 => 0x111000172500029130000657
  | 3 => 0x186000074400003660000
  | _ => 0
private def negative8 : ℕ → ℕ
  | 0 => 0x55000064500008070000000
  | 1 => 0x69000098d00013fb00006cf
  | 2 => 0x1e480009e7000061c8000
  | 3 => 0xe100011fd0001b0300002df
  | _ => 0
private def up8 (r t : ℕ) := readWeight 14 (positive8 r) t
private def down8 (r t : ℕ) := readWeight 14 (negative8 r) t
set_option maxHeartbeats 0 in
private theorem basis8r0 : ∀ e : Fin 7,
    (weighted 7 (up8 0) (fun t => t ^ e.val) : ℤ) - (weighted 7 (down8 0) (fun t => t ^ e.val) : ℤ) =
      (720 : ℤ) * baseCoord 8 0 e.val := by decide +kernel
set_option maxHeartbeats 0 in
private theorem basis8r1 : ∀ e : Fin 7,
    (weighted 7 (up8 1) (fun t => t ^ e.val) : ℤ) - (weighted 7 (down8 1) (fun t => t ^ e.val) : ℤ) =
      (720 : ℤ) * baseCoord 8 1 e.val := by decide +kernel
set_option maxHeartbeats 0 in
private theorem basis8r2 : ∀ e : Fin 7,
    (weighted 7 (up8 2) (fun t => t ^ e.val) : ℤ) - (weighted 7 (down8 2) (fun t => t ^ e.val) : ℤ) =
      (720 : ℤ) * baseCoord 8 2 e.val := by decide +kernel
set_option maxHeartbeats 0 in
private theorem basis8r3 : ∀ e : Fin 7,
    (weighted 7 (up8 3) (fun t => t ^ e.val) : ℤ) - (weighted 7 (down8 3) (fun t => t ^ e.val) : ℤ) =
      (720 : ℤ) * baseCoord 8 3 e.val := by decide +kernel
def plan8 : IntegerMixer.Mixer (Nat.totient 8) where
  samples := 7
  den := 720
  positive := by decide
  H := baseCoord 8
  up := up8
  down := down8
  basis r hr e he := by
    change r < 4 at hr
    change e < 7 at he
    interval_cases r
    · exact basis8r0 ⟨e, he⟩
    · exact basis8r1 ⟨e, he⟩
    · exact basis8r2 ⟨e, he⟩
    · exact basis8r3 ⟨e, he⟩

private def positive12 : ℕ → ℕ
  | 0 => 0x90000026200000ea0220
  | 1 => 0xc00000456000041a0000
  | 2 => 0x1670001d7900031290000707
  | 3 => 0x19e000079e00003840000
  | _ => 0
private def negative12 : ℕ → ℕ
  | 0 => 0x56000065400008160000000
  | 1 => 0x69000098d00013fb00006cf
  | 2 => 0x2748000c4900007068000
  | 3 => 0xf000012fc0001c2000002f4
  | _ => 0
private def up12 (r t : ℕ) := readWeight 14 (positive12 r) t
private def down12 (r t : ℕ) := readWeight 14 (negative12 r) t
set_option maxHeartbeats 0 in
private theorem basis12r0 : ∀ e : Fin 7,
    (weighted 7 (up12 0) (fun t => t ^ e.val) : ℤ) - (weighted 7 (down12 0) (fun t => t ^ e.val) : ℤ) =
      (720 : ℤ) * baseCoord 12 0 e.val := by decide +kernel
set_option maxHeartbeats 0 in
private theorem basis12r1 : ∀ e : Fin 7,
    (weighted 7 (up12 1) (fun t => t ^ e.val) : ℤ) - (weighted 7 (down12 1) (fun t => t ^ e.val) : ℤ) =
      (720 : ℤ) * baseCoord 12 1 e.val := by decide +kernel
set_option maxHeartbeats 0 in
private theorem basis12r2 : ∀ e : Fin 7,
    (weighted 7 (up12 2) (fun t => t ^ e.val) : ℤ) - (weighted 7 (down12 2) (fun t => t ^ e.val) : ℤ) =
      (720 : ℤ) * baseCoord 12 2 e.val := by decide +kernel
set_option maxHeartbeats 0 in
private theorem basis12r3 : ∀ e : Fin 7,
    (weighted 7 (up12 3) (fun t => t ^ e.val) : ℤ) - (weighted 7 (down12 3) (fun t => t ^ e.val) : ℤ) =
      (720 : ℤ) * baseCoord 12 3 e.val := by decide +kernel
def plan12 : IntegerMixer.Mixer (Nat.totient 12) where
  samples := 7
  den := 720
  positive := by decide
  H := baseCoord 12
  up := up12
  down := down12
  basis r hr e he := by
    change r < 4 at hr
    change e < 7 at he
    interval_cases r
    · exact basis12r0 ⟨e, he⟩
    · exact basis12r1 ⟨e, he⟩
    · exact basis12r2 ⟨e, he⟩
    · exact basis12r3 ⟨e, he⟩

private def positive16 : ℕ → ℕ
  | 0 => 0x7676976a000000000000000d657f3b5c0000000000000052fa5c65ce00000000000000a259a73968000000000000006dc522a726000000000000001789ba64fc0000000000000001167849e200143645a421
  | 1 => 0x15cd67d018000000000000029e0d2353d800000000000011994454a8e000000000000026ccd90a39b00000000000001fb2d6c009d8000000000000099c3c3febf8000000000000011c0e4743b0000000000000
  | 2 => 0x49c3f9fd700000000000001e7a2a7c9230000000000001902f77e6d2b0000000000005d0cd69ae0770000000000007a6a23957c550000000000003b8df7d0fad900000000000009ed26540be9000000000000005b4e33e64d
  | 3 => 0x5cfdc554e00000000000000b0c66b1c0b0000000000000492efc3d5df00000000000009d9a6f0ac0600000000000007b6ec39d334000000000000021eacbdcfff0000000000000027e761558f0000000000000
  | 4 => 0x4bacb377500000000000001eec760d94500000000000018fe150ce6a90000000000005ae40d87032900000000000073363508d75f00000000000034309ffdf8af000000000000073ca47b2ec30000000000000025302636a3
  | 5 => 0x2299c585f8000000000000040c241187d80000000000001a39f1a554c000000000000036a0ae6b75300000000000002873a4886bf800000000000009f46a87e278000000000000009162a199d0000000000000
  | 6 => 0xc6d92201000000000000004ffb59a34900000000000003f4581ed3150000000000000df2f06c356d00000000000010e0421622a30000000000000711fff8935b00000000000000d9696aca8700000000000000035adcd1af
  | 7 => 0x2b98ea2f0000000000000004fe498e96000000000000001f7189af69000000000000003ee3b08a54000000000000002bd0c2d4710000000000000009ca3e147600000000000000007a71c0970000000000000
  | _ => 0
private def negative16 : ℕ → ℕ
  | 0 => 0x80c7e3900000000000000032b756b89000000000000002709145b3d0000000000000084bb696c1d00000000000000989fd897ab000000000000003b7823dc3b00000000000000066f5d1f1f000000000000000000000000
  | 1 => 0x1722a702b000000000000009989d9e59b00000000000007eb1ff050070000000000001db3abcab767000000000000279d8b20d12100000000000013d0eb9ca851000000000000039add0f3b6d0000000000000041fda52ded
  | 2 => 0x4563d148d6000000000000084ac8282dec0000000000003762b3b6b8ba00000000000078d75e7c35a800000000000060dfbfcd05ea0000000000001c12ce3475ac000000000000027fd0c13f46000000000000
  | 3 => 0x631484e2d000000000000028bc37b9705000000000000213361be82310000000000007a40308675190000000000009e1b5e8982270000000000004a5db447a20f0000000000000b43d30f68bb000000000000004868655693
  | 4 => 0x46d30f2f52000000000000085ae994d97c00000000000036c90c074bf60000000000007428bb5c44e80000000000005890542d2ade000000000000170336be085c00000000000001773f75631a000000000000
  | 5 => 0x251867ff100000000000000f0c72f0c390000000000000c0ab80979450000000000002b2af8577cdd0000000000003580ef345873000000000000174e295b6aab00000000000002fdbc8d1e97000000000000000d31665bff
  | 6 => 0xb8bd5316200000000000001565f681db4000000000000088cb56d1f7e0000000000001176831e8d580000000000000c8b55fd673e00000000000002ef46564eb4000000000000002750f76e22000000000000
  | 7 => 0x2f24d5b10000000000000012c6c3132900000000000000ea9821b505000000000000032cfd7c6f4d00000000000003bf19b442330000000000000183125dd47b000000000000002bf189df5700000000000000009fd3bccf
  | _ => 0
private def up16 (r t : ℕ) := readWeight 48 (positive16 r) t
private def down16 (r t : ℕ) := readWeight 48 (negative16 r) t
set_option maxHeartbeats 0 in
private theorem basis16r0 : ∀ e : Fin 15,
    (weighted 15 (up16 0) (fun t => t ^ e.val) : ℤ) - (weighted 15 (down16 0) (fun t => t ^ e.val) : ℤ) =
      (87178291200 : ℤ) * baseCoord 16 0 e.val := by decide +kernel
set_option maxHeartbeats 0 in
private theorem basis16r1 : ∀ e : Fin 15,
    (weighted 15 (up16 1) (fun t => t ^ e.val) : ℤ) - (weighted 15 (down16 1) (fun t => t ^ e.val) : ℤ) =
      (87178291200 : ℤ) * baseCoord 16 1 e.val := by decide +kernel
set_option maxHeartbeats 0 in
private theorem basis16r2 : ∀ e : Fin 15,
    (weighted 15 (up16 2) (fun t => t ^ e.val) : ℤ) - (weighted 15 (down16 2) (fun t => t ^ e.val) : ℤ) =
      (87178291200 : ℤ) * baseCoord 16 2 e.val := by decide +kernel
set_option maxHeartbeats 0 in
private theorem basis16r3 : ∀ e : Fin 15,
    (weighted 15 (up16 3) (fun t => t ^ e.val) : ℤ) - (weighted 15 (down16 3) (fun t => t ^ e.val) : ℤ) =
      (87178291200 : ℤ) * baseCoord 16 3 e.val := by decide +kernel
set_option maxHeartbeats 0 in
private theorem basis16r4 : ∀ e : Fin 15,
    (weighted 15 (up16 4) (fun t => t ^ e.val) : ℤ) - (weighted 15 (down16 4) (fun t => t ^ e.val) : ℤ) =
      (87178291200 : ℤ) * baseCoord 16 4 e.val := by decide +kernel
set_option maxHeartbeats 0 in
private theorem basis16r5 : ∀ e : Fin 15,
    (weighted 15 (up16 5) (fun t => t ^ e.val) : ℤ) - (weighted 15 (down16 5) (fun t => t ^ e.val) : ℤ) =
      (87178291200 : ℤ) * baseCoord 16 5 e.val := by decide +kernel
set_option maxHeartbeats 0 in
private theorem basis16r6 : ∀ e : Fin 15,
    (weighted 15 (up16 6) (fun t => t ^ e.val) : ℤ) - (weighted 15 (down16 6) (fun t => t ^ e.val) : ℤ) =
      (87178291200 : ℤ) * baseCoord 16 6 e.val := by decide +kernel
set_option maxHeartbeats 0 in
private theorem basis16r7 : ∀ e : Fin 15,
    (weighted 15 (up16 7) (fun t => t ^ e.val) : ℤ) - (weighted 15 (down16 7) (fun t => t ^ e.val) : ℤ) =
      (87178291200 : ℤ) * baseCoord 16 7 e.val := by decide +kernel
def plan16 : IntegerMixer.Mixer (Nat.totient 16) where
  samples := 15
  den := 87178291200
  positive := by decide
  H := baseCoord 16
  up := up16
  down := down16
  basis r hr e he := by
    change r < 8 at hr
    change e < 15 at he
    interval_cases r
    · exact basis16r0 ⟨e, he⟩
    · exact basis16r1 ⟨e, he⟩
    · exact basis16r2 ⟨e, he⟩
    · exact basis16r3 ⟨e, he⟩
    · exact basis16r4 ⟨e, he⟩
    · exact basis16r5 ⟨e, he⟩
    · exact basis16r6 ⟨e, he⟩
    · exact basis16r7 ⟨e, he⟩

abbrev SupportedEven (d : ℕ) : Prop := d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11 ∨ d = 12 ∨ d = 16 ∨ d = 18 ∨ d = 20 ∨ d = 22

noncomputable def choosePlanEven (d : ℕ) (hd : SupportedEven d) :
    {M : IntegerMixer.Mixer d.totient // ∀ r i j, i < d.totient → j < d.totient → M.H r (i + j) = baseCoordEven d r (i + j)} := by
  by_cases h1 : d = 1; · subst d; exact ⟨PrimePowerAP.IntegerPlans.plan1, fun _ _ _ _ _ => rfl⟩
  by_cases h2 : d = 2; · subst d; exact ⟨PrimePowerAP.IntegerPlans.plan2, fun _ _ _ _ _ => rfl⟩
  by_cases h3 : d = 3; · subst d; exact ⟨PrimePowerAP.IntegerPlans.plan3, fun _ _ _ _ _ => rfl⟩
  by_cases h4 : d = 4; · subst d; exact ⟨PrimePowerAP.IntegerPlans.plan4, fun _ _ _ _ _ => rfl⟩
  by_cases h5 : d = 5; · subst d; exact ⟨PrimePowerAP.IntegerPlans.plan5, fun _ _ _ _ _ => rfl⟩
  by_cases h6 : d = 6; · subst d; exact ⟨PrimePowerAP.IntegerPlans.plan6, fun _ _ _ _ _ => rfl⟩
  by_cases h8 : d = 8
  · subst d
    exact ⟨plan8, fun r i j hi hj => by
      change i < Nat.totient 8 at hi; change j < Nat.totient 8 at hj
      have hlt : i + j < 8 := by
        have ht : Nat.totient 8 + Nat.totient 8 ≤ 8 := by decide
        omega
      exact congrArg (baseCoord 8 r) (Nat.mod_eq_of_lt hlt).symm⟩
  by_cases h9 : d = 9; · subst d; exact ⟨PrimePowerAP.IntegerPlans.plan9, fun _ _ _ _ _ => rfl⟩
  by_cases h10 : d = 10; · subst d; exact ⟨PrimePowerAP.IntegerPlans.plan10, fun _ _ _ _ _ => rfl⟩
  by_cases h11 : d = 11; · subst d; exact ⟨plan11, fun _ _ _ _ _ => rfl⟩
  by_cases h12 : d = 12
  · subst d
    exact ⟨plan12, fun r i j hi hj => by
      change i < Nat.totient 12 at hi; change j < Nat.totient 12 at hj
      have hlt : i + j < 12 := by
        have ht : Nat.totient 12 + Nat.totient 12 ≤ 12 := by decide
        omega
      exact congrArg (baseCoord 12 r) (Nat.mod_eq_of_lt hlt).symm⟩
  by_cases h16 : d = 16
  · subst d
    exact ⟨plan16, fun r i j hi hj => by
      change i < Nat.totient 16 at hi; change j < Nat.totient 16 at hj
      have hlt : i + j < 16 := by
        have ht : Nat.totient 16 + Nat.totient 16 ≤ 16 := by decide
        omega
      exact congrArg (baseCoord 16 r) (Nat.mod_eq_of_lt hlt).symm⟩
  by_cases h18 : d = 18; · subst d; exact ⟨PrimePowerAP.IntegerPlans.plan18, fun _ _ _ _ _ => rfl⟩
  by_cases h20 : d = 20; · subst d; exact ⟨PrimePowerAP.IntegerPlans.plan20, fun _ _ _ _ _ => rfl⟩
  by_cases h22 : d = 22; · subst d; exact ⟨plan22, fun _ _ _ _ _ => rfl⟩
  exfalso
  rcases hd with v0 | v1 | v2 | v3 | v4 | v5 | v6 | v7 | v8 | v9 | v10 | v11 | v12 | v13 | v14 <;> contradiction

def ramFast : ℕ → ℕ → ℤ
  | 1, 0 => 1
  | 2, 0 => 1
  | 2, 1 => -1
  | 3, 0 => 2
  | 3, 1 => -1
  | 3, 2 => -1
  | 4, 0 => 2
  | 4, 1 => 0
  | 4, 2 => -2
  | 4, 3 => 0
  | 5, 0 => 4
  | 5, 1 => -1
  | 5, 2 => -1
  | 5, 3 => -1
  | 5, 4 => -1
  | 6, 0 => 2
  | 6, 1 => 1
  | 6, 2 => -1
  | 6, 3 => -2
  | 6, 4 => -1
  | 6, 5 => 1
  | 8, 0 => 4
  | 8, 1 => 0
  | 8, 2 => 0
  | 8, 3 => 0
  | 8, 4 => -4
  | 8, 5 => 0
  | 8, 6 => 0
  | 8, 7 => 0
  | 9, 0 => 6
  | 9, 1 => 0
  | 9, 2 => 0
  | 9, 3 => -3
  | 9, 4 => 0
  | 9, 5 => 0
  | 9, 6 => -3
  | 9, 7 => 0
  | 9, 8 => 0
  | 10, 0 => 4
  | 10, 1 => 1
  | 10, 2 => -1
  | 10, 3 => 1
  | 10, 4 => -1
  | 10, 5 => -4
  | 10, 6 => -1
  | 10, 7 => 1
  | 10, 8 => -1
  | 10, 9 => 1
  | 11, 0 => 10
  | 11, 1 => -1
  | 11, 2 => -1
  | 11, 3 => -1
  | 11, 4 => -1
  | 11, 5 => -1
  | 11, 6 => -1
  | 11, 7 => -1
  | 11, 8 => -1
  | 11, 9 => -1
  | 11, 10 => -1
  | 12, 0 => 4
  | 12, 1 => 0
  | 12, 2 => 2
  | 12, 3 => 0
  | 12, 4 => -2
  | 12, 5 => 0
  | 12, 6 => -4
  | 12, 7 => 0
  | 12, 8 => -2
  | 12, 9 => 0
  | 12, 10 => 2
  | 12, 11 => 0
  | 16, 0 => 8
  | 16, 1 => 0
  | 16, 2 => 0
  | 16, 3 => 0
  | 16, 4 => 0
  | 16, 5 => 0
  | 16, 6 => 0
  | 16, 7 => 0
  | 16, 8 => -8
  | 16, 9 => 0
  | 16, 10 => 0
  | 16, 11 => 0
  | 16, 12 => 0
  | 16, 13 => 0
  | 16, 14 => 0
  | 16, 15 => 0
  | 18, 0 => 6
  | 18, 1 => 0
  | 18, 2 => 0
  | 18, 3 => 3
  | 18, 4 => 0
  | 18, 5 => 0
  | 18, 6 => -3
  | 18, 7 => 0
  | 18, 8 => 0
  | 18, 9 => -6
  | 18, 10 => 0
  | 18, 11 => 0
  | 18, 12 => -3
  | 18, 13 => 0
  | 18, 14 => 0
  | 18, 15 => 3
  | 18, 16 => 0
  | 18, 17 => 0
  | 20, 0 => 8
  | 20, 1 => 0
  | 20, 2 => 2
  | 20, 3 => 0
  | 20, 4 => -2
  | 20, 5 => 0
  | 20, 6 => 2
  | 20, 7 => 0
  | 20, 8 => -2
  | 20, 9 => 0
  | 20, 10 => -8
  | 20, 11 => 0
  | 20, 12 => -2
  | 20, 13 => 0
  | 20, 14 => 2
  | 20, 15 => 0
  | 20, 16 => -2
  | 20, 17 => 0
  | 20, 18 => 2
  | 20, 19 => 0
  | 22, 0 => 10
  | 22, 1 => 1
  | 22, 2 => -1
  | 22, 3 => 1
  | 22, 4 => -1
  | 22, 5 => 1
  | 22, 6 => -1
  | 22, 7 => 1
  | 22, 8 => -1
  | 22, 9 => 1
  | 22, 10 => -1
  | 22, 11 => -10
  | 22, 12 => -1
  | 22, 13 => 1
  | 22, 14 => -1
  | 22, 15 => 1
  | 22, 16 => -1
  | 22, 17 => 1
  | 22, 18 => -1
  | 22, 19 => 1
  | 22, 20 => -1
  | 22, 21 => 1
  | _, _ => 0

private theorem ramFast_eq_1 : ∀ t : Fin 1,
    ramFast 1 t.val = RamanujanWeights.coefficient 1 t.val := by decide +kernel
private theorem ramFast_eq_2 : ∀ t : Fin 2,
    ramFast 2 t.val = RamanujanWeights.coefficient 2 t.val := by decide +kernel
private theorem ramFast_eq_3 : ∀ t : Fin 3,
    ramFast 3 t.val = RamanujanWeights.coefficient 3 t.val := by decide +kernel
private theorem ramFast_eq_4 : ∀ t : Fin 4,
    ramFast 4 t.val = RamanujanWeights.coefficient 4 t.val := by decide +kernel
private theorem ramFast_eq_5 : ∀ t : Fin 5,
    ramFast 5 t.val = RamanujanWeights.coefficient 5 t.val := by decide +kernel
private theorem ramFast_eq_6 : ∀ t : Fin 6,
    ramFast 6 t.val = RamanujanWeights.coefficient 6 t.val := by decide +kernel
private theorem ramFast_eq_8 : ∀ t : Fin 8,
    ramFast 8 t.val = RamanujanWeights.coefficient 8 t.val := by decide +kernel
private theorem ramFast_eq_9 : ∀ t : Fin 9,
    ramFast 9 t.val = RamanujanWeights.coefficient 9 t.val := by decide +kernel
private theorem ramFast_eq_10 : ∀ t : Fin 10,
    ramFast 10 t.val = RamanujanWeights.coefficient 10 t.val := by decide +kernel
private theorem ramFast_eq_11 : ∀ t : Fin 11,
    ramFast 11 t.val = RamanujanWeights.coefficient 11 t.val := by decide +kernel
private theorem ramFast_eq_12 : ∀ t : Fin 12,
    ramFast 12 t.val = RamanujanWeights.coefficient 12 t.val := by decide +kernel
private theorem ramFast_eq_16 : ∀ t : Fin 16,
    ramFast 16 t.val = RamanujanWeights.coefficient 16 t.val := by decide +kernel
private theorem ramFast_eq_18 : ∀ t : Fin 18,
    ramFast 18 t.val = RamanujanWeights.coefficient 18 t.val := by decide +kernel
private theorem ramFast_eq_20 : ∀ t : Fin 20,
    ramFast 20 t.val = RamanujanWeights.coefficient 20 t.val := by decide +kernel
private theorem ramFast_eq_22 : ∀ t : Fin 22,
    ramFast 22 t.val = RamanujanWeights.coefficient 22 t.val := by decide +kernel

theorem ramFast_eq {d t : ℕ} (hd : SupportedEven d) (ht : t < d) :
    ramFast d t = RamanujanWeights.coefficient d t := by
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ramFast_eq_1 ⟨t, ht⟩
  · exact ramFast_eq_2 ⟨t, ht⟩
  · exact ramFast_eq_3 ⟨t, ht⟩
  · exact ramFast_eq_4 ⟨t, ht⟩
  · exact ramFast_eq_5 ⟨t, ht⟩
  · exact ramFast_eq_6 ⟨t, ht⟩
  · exact ramFast_eq_8 ⟨t, ht⟩
  · exact ramFast_eq_9 ⟨t, ht⟩
  · exact ramFast_eq_10 ⟨t, ht⟩
  · exact ramFast_eq_11 ⟨t, ht⟩
  · exact ramFast_eq_12 ⟨t, ht⟩
  · exact ramFast_eq_16 ⟨t, ht⟩
  · exact ramFast_eq_18 ⟨t, ht⟩
  · exact ramFast_eq_20 ⟨t, ht⟩
  · exact ramFast_eq_22 ⟨t, ht⟩

abbrev Poly5 (d : ℕ) : Prop := d = 8 ∨ d = 11 ∨ d = 12 ∨ d = 16 ∨ d = 22

def lowerCoeff5 : ℕ → ℕ → ℤ
  | 8, 0 => 1
  | 11, r => if r < 10 then 1 else 0
  | 12, 0 => 1
  | 12, 2 => -1
  | 16, 0 => 1
  | 22, r => if r < 10 then (if Nat.mod r 2 = 0 then 1 else -1) else 0
  | _, _ => 0

noncomputable def poly5 (d : ℕ) : ℤ[X] :=
  X ^ (Nat.totient d) + vector (Nat.totient d) (lowerCoeff5 d)

private theorem poly5_pos {d : ℕ} (hp : Poly5 d) : 0 < Nat.totient d := by
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem poly5_vec_deg {d : ℕ} :
    (vector (Nat.totient d) (lowerCoeff5 d)).degree < (X ^ (Nat.totient d) : ℤ[X]).degree := by
  rw [degree_X_pow, Polynomial.degree_lt_iff_coeff_zero]
  intro m hm
  rw [vector_coeff]
  exact ite_eq_right (by omega)

private theorem poly5_monic {d : ℕ} : (poly5 d).Monic := by
  unfold poly5
  apply monic_X_pow_add
  rw [← degree_X_pow (R := ℤ) (Nat.totient d)]
  exact poly5_vec_deg

private theorem poly5_deg {d : ℕ} : (poly5 d).natDegree = Nat.totient d := by
  unfold poly5
  rw [natDegree_add_eq_left_of_degree_lt poly5_vec_deg, natDegree_X_pow]

private theorem start5_8 : ∀ r : Fin (Nat.totient 8),
    baseCoordEven 8 r.val 0 = if r.val = 0 then 1 else 0 := by decide
private theorem start5_11 : ∀ r : Fin (Nat.totient 11),
    baseCoordEven 11 r.val 0 = if r.val = 0 then 1 else 0 := by decide
private theorem start5_12 : ∀ r : Fin (Nat.totient 12),
    baseCoordEven 12 r.val 0 = if r.val = 0 then 1 else 0 := by decide
private theorem start5_16 : ∀ r : Fin (Nat.totient 16),
    baseCoordEven 16 r.val 0 = if r.val = 0 then 1 else 0 := by decide
private theorem start5_22 : ∀ r : Fin (Nat.totient 22),
    baseCoordEven 22 r.val 0 = if r.val = 0 then 1 else 0 := by decide

private theorem next5_8 : ∀ r : Fin (Nat.totient 8), ∀ e : Fin 8,
    baseCoordEven 8 r.val (Nat.mod (e.val + 1) 8) =
      (if r.val = 0 then 0 else baseCoordEven 8 (r.val - 1) e.val) -
        baseCoordEven 8 (Nat.totient 8 - 1) e.val * lowerCoeff5 8 r.val := by decide +kernel
private theorem next5_11 : ∀ r : Fin (Nat.totient 11), ∀ e : Fin 11,
    baseCoordEven 11 r.val (Nat.mod (e.val + 1) 11) =
      (if r.val = 0 then 0 else baseCoordEven 11 (r.val - 1) e.val) -
        baseCoordEven 11 (Nat.totient 11 - 1) e.val * lowerCoeff5 11 r.val := by decide +kernel
private theorem next5_12 : ∀ r : Fin (Nat.totient 12), ∀ e : Fin 12,
    baseCoordEven 12 r.val (Nat.mod (e.val + 1) 12) =
      (if r.val = 0 then 0 else baseCoordEven 12 (r.val - 1) e.val) -
        baseCoordEven 12 (Nat.totient 12 - 1) e.val * lowerCoeff5 12 r.val := by decide +kernel
private theorem next5_16 : ∀ r : Fin (Nat.totient 16), ∀ e : Fin 16,
    baseCoordEven 16 r.val (Nat.mod (e.val + 1) 16) =
      (if r.val = 0 then 0 else baseCoordEven 16 (r.val - 1) e.val) -
        baseCoordEven 16 (Nat.totient 16 - 1) e.val * lowerCoeff5 16 r.val := by decide +kernel
private theorem next5_22 : ∀ r : Fin (Nat.totient 22), ∀ e : Fin 22,
    baseCoordEven 22 r.val (Nat.mod (e.val + 1) 22) =
      (if r.val = 0 then 0 else baseCoordEven 22 (r.val - 1) e.val) -
        baseCoordEven 22 (Nat.totient 22 - 1) e.val * lowerCoeff5 22 r.val := by decide +kernel

private theorem mod5 {d : ℕ} (hp : Poly5 d) (r e : ℕ) :
    baseCoordEven d r (Nat.mod e d) = baseCoordEven d r e := by
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact congrArg (baseCoord 8 r) (Nat.mod_mod e 8)
  · simp only [baseCoordEven, coord11, decode2]; rw [show Nat.mod (Nat.mod e 11) 11 = Nat.mod e 11 from Nat.mod_mod e 11]
  · exact congrArg (baseCoord 12 r) (Nat.mod_mod e 12)
  · exact congrArg (baseCoord 16 r) (Nat.mod_mod e 16)
  · simp only [baseCoordEven, coord22, decode2]; rw [show Nat.mod (Nat.mod e 22) 22 = Nat.mod e 22 from Nat.mod_mod e 22]

private theorem start5 {d : ℕ} (hp : Poly5 d) {r : ℕ} (hr : r < Nat.totient d) :
    baseCoordEven d r 0 = if r = 0 then 1 else 0 := by
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact start5_8 ⟨r, hr⟩
  · exact start5_11 ⟨r, hr⟩
  · exact start5_12 ⟨r, hr⟩
  · exact start5_16 ⟨r, hr⟩
  · exact start5_22 ⟨r, hr⟩

private theorem next5 {d : ℕ} (hp : Poly5 d) {r : ℕ} (hr : r < Nat.totient d) (e : ℕ) :
    baseCoordEven d r (e + 1) =
      (if r = 0 then 0 else baseCoordEven d (r - 1) e) -
        baseCoordEven d (Nat.totient d - 1) e * lowerCoeff5 d r := by
  have hmod : ∀ m : ℕ, 1 < m → Nat.mod (e + 1) m = Nat.mod (Nat.mod e m + 1) m := fun m hm =>
    (Nat.add_mod e 1 m).trans (congrArg (fun t => Nat.mod (Nat.mod e m + t) m) (Nat.mod_eq_of_lt hm))
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · rw [← mod5 (d := 8) (by decide) r (e + 1), hmod 8 (by decide),
      ← mod5 (d := 8) (by decide) (r - 1) e, ← mod5 (d := 8) (by decide) (Nat.totient 8 - 1) e]
    exact next5_8 ⟨r, hr⟩ ⟨Nat.mod e 8, Nat.mod_lt e (by decide)⟩
  · rw [← mod5 (d := 11) (by decide) r (e + 1), hmod 11 (by decide),
      ← mod5 (d := 11) (by decide) (r - 1) e, ← mod5 (d := 11) (by decide) (Nat.totient 11 - 1) e]
    exact next5_11 ⟨r, hr⟩ ⟨Nat.mod e 11, Nat.mod_lt e (by decide)⟩
  · rw [← mod5 (d := 12) (by decide) r (e + 1), hmod 12 (by decide),
      ← mod5 (d := 12) (by decide) (r - 1) e, ← mod5 (d := 12) (by decide) (Nat.totient 12 - 1) e]
    exact next5_12 ⟨r, hr⟩ ⟨Nat.mod e 12, Nat.mod_lt e (by decide)⟩
  · rw [← mod5 (d := 16) (by decide) r (e + 1), hmod 16 (by decide),
      ← mod5 (d := 16) (by decide) (r - 1) e, ← mod5 (d := 16) (by decide) (Nat.totient 16 - 1) e]
    exact next5_16 ⟨r, hr⟩ ⟨Nat.mod e 16, Nat.mod_lt e (by decide)⟩
  · rw [← mod5 (d := 22) (by decide) r (e + 1), hmod 22 (by decide),
      ← mod5 (d := 22) (by decide) (r - 1) e, ← mod5 (d := 22) (by decide) (Nat.totient 22 - 1) e]
    exact next5_22 ⟨r, hr⟩ ⟨Nat.mod e 22, Nat.mod_lt e (by decide)⟩

private theorem initial5 {d : ℕ} (hp : Poly5 d) :
    vector (Nat.totient d) (fun r => baseCoordEven d r 0) = 1 := by
  ext r
  have pos := poly5_pos hp
  rw [vector_coeff]
  by_cases hz : r = 0
  · subst r; simp [pos, start5 hp pos]
  · by_cases small : r < Nat.totient d <;> simp [small, hz, coeff_one]
    rw [start5 hp small, ite_eq_right hz]

private theorem multiply_X5 {d : ℕ} (hp : Poly5 d) (e : ℕ) :
    vector (Nat.totient d) (fun r => baseCoordEven d r e) * X =
      vector (Nat.totient d) (fun r => baseCoordEven d r (e + 1)) +
        C (baseCoordEven d (Nat.totient d - 1) e) * poly5 d := by
  ext r
  have pos := poly5_pos hp
  cases r with
  | zero =>
    simp only [coeff_mul_X_zero, poly5, coeff_add, coeff_C_mul, vector_coeff, coeff_X_pow,
      ite_eq_left pos, ite_eq_right (Nat.ne_of_lt pos), zero_add]
    rw [next5 hp pos]
    simp only [ite_true]
    ring
  | succ j =>
    simp only [coeff_mul_X, poly5, coeff_add, coeff_C_mul, vector_coeff, coeff_X_pow]
    by_cases small : j + 1 < Nat.totient d
    · rw [ite_eq_left (by omega : j < Nat.totient d), ite_eq_left small, ite_eq_left small,
        ite_eq_right (Nat.ne_of_lt small), zero_add, next5 hp small]
      simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
      ring
    · by_cases same : j + 1 = Nat.totient d
      · simp [same, show j < Nat.totient d by omega, show Nat.totient d - 1 = j by omega]
      · simp [small, same, show ¬j < Nat.totient d by omega]

private theorem divides_diff5 {d : ℕ} (hp : Poly5 d) (e : ℕ) :
    poly5 d ∣ (X ^ e - vector (Nat.totient d) (fun r => baseCoordEven d r e) : ℤ[X]) := by
  induction e with
  | zero => rw [pow_zero, initial5 hp, sub_self]; exact dvd_zero _
  | succ e ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨k * X + C (baseCoordEven d (Nat.totient d - 1) e), ?_⟩
    calc
      _ = (X ^ e - vector (Nat.totient d) (fun r => baseCoordEven d r e)) * X +
          (vector (Nat.totient d) (fun r => baseCoordEven d r e) * X -
            vector (Nat.totient d) (fun r => baseCoordEven d r (e + 1))) := by
        rw [pow_succ]; ring
      _ = _ := by rw [hk, multiply_X5 hp e]; ring

private theorem remainder5 {d : ℕ} (hp : Poly5 d) (e : ℕ) :
    (X ^ e : ℤ[X]).modByMonic (poly5 d) = vector (Nat.totient d) (fun r => baseCoordEven d r e) := by
  have dv := divides_diff5 hp e
  have hn : (vector (Nat.totient d) (fun r => baseCoordEven d r e)).degree < (poly5 d).degree := by
    rw [degree_eq_natDegree (poly5_monic (d := d)).ne_zero, poly5_deg, degree_lt_iff_coeff_zero]
    intro r hr
    rw [vector_coeff, ite_eq_right (by omega)]
  exact (modByMonic_eq_of_dvd_sub poly5_monic dv).trans ((modByMonic_eq_self_iff poly5_monic).mpr hn)

private theorem vector_product5 (P : ℤ[X]) (h : ℕ) (f g : ℕ → ℤ) :
    (vector h f * vector h g).modByMonic P =
      ∑ i ∈ range h, ∑ j ∈ range h, C (f i * g j) * ((X ^ (i + j) : ℤ[X]).modByMonic P) := by
  have expand : vector h f * vector h g = ∑ i ∈ range h, ∑ j ∈ range h, (f i * g j) • (X ^ (i + j) : ℤ[X]) := by
    unfold vector
    rw [sum_mul_sum]
    apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro j _
    rw [smul_eq_C_mul, map_mul, pow_add]
    ring
  change modByMonicHom P (vector h f * vector h g) = _
  rw [expand]
  simp only [map_sum, map_smul]
  simp only [smul_eq_C_mul, modByMonicHom_apply]

private theorem mul5 {d r : ℕ} (hp : Poly5 d) (hr : r < d.totient) (a b : ℕ) :
    baseCoordEven d r (Nat.mod (a + b) d) =
      ∑ i ∈ range d.totient, ∑ j ∈ range d.totient,
        baseCoordEven d r (i + j) * baseCoordEven d i a * baseCoordEven d j b := by
  let P := poly5 d
  have rem (n : ℕ) : (X ^ n : ℤ[X]).modByMonic P = vector d.totient (fun j => baseCoordEven d j n) := remainder5 hp n
  have eqn : vector d.totient (fun j => baseCoordEven d j (a + b)) =
      ∑ i ∈ range d.totient, ∑ j ∈ range d.totient,
        C (baseCoordEven d i a * baseCoordEven d j b) * vector d.totient (fun z => baseCoordEven d z (i + j)) := by
    rw [← rem (a + b), pow_add, mul_modByMonic, rem a, rem b, vector_product5]
    simp only [rem]
  have co := congrArg (fun p : ℤ[X] => p.coeff r) eqn
  rw [mod5 hp r (a + b)]
  simpa only [finsetSum_coeff, coeff_C_mul, vector_coeff, ite_eq_left hr,
    mul_assoc, mul_left_comm, mul_comm] using co

theorem baseCoordEven_mul {d r a b : ℕ} (hd : SupportedEven d) (hr : r < d.totient)
    (ha : a < d) (hb : b < d) :
    baseCoordEven d r (Nat.mod (a + b) d) =
      ∑ i ∈ range d.totient, ∑ j ∈ range d.totient,
        baseCoordEven d r (i + j) * baseCoordEven d i a * baseCoordEven d j b := by
  rcases hd with h1 | h2 | h3 | h4 | h5 | h6 | h8 | h9 | h10 | h11 | h12 | h16 | h18 | h20 | h22
  · subst d; exact PrimePowerAP.ComponentCyclo.coordinate_mul (by decide) (dvd_refl 1) hr a b
  · subst d; exact PrimePowerAP.ComponentCyclo.coordinate_mul (by decide) (dvd_refl 2) hr a b
  · subst d; exact PrimePowerAP.ComponentCyclo.coordinate_mul (by decide) (dvd_refl 3) hr a b
  · subst d; exact PrimePowerAP.ComponentCyclo.coordinate_mul (by decide) (dvd_refl 4) hr a b
  · subst d; exact PrimePowerAP.ComponentCyclo.coordinate_mul (by decide) (dvd_refl 5) hr a b
  · subst d; exact PrimePowerAP.ComponentCyclo.coordinate_mul (by decide) (dvd_refl 6) hr a b
  · subst d; exact mul5 (by decide) hr a b
  · subst d; exact PrimePowerAP.ComponentCyclo.coordinate_mul (by decide) (dvd_refl 9) hr a b
  · subst d; exact PrimePowerAP.ComponentCyclo.coordinate_mul (by decide) (dvd_refl 10) hr a b
  · subst d; exact mul5 (by decide) hr a b
  · subst d; exact mul5 (by decide) hr a b
  · subst d; exact mul5 (by decide) hr a b
  · subst d; exact PrimePowerAP.ComponentCyclo.coordinate_mul (by decide) (dvd_refl 18) hr a b
  · subst d; exact PrimePowerAP.ComponentCyclo.coordinate_mul (by decide) (dvd_refl 20) hr a b
  · subst d; exact mul5 (by decide) hr a b

private theorem ebasis_fast_1 : ∀ u v : Fin 1,
    ramFast 1 (Nat.mod (u.val + 1 - v.val) 1) =
      ∑ j ∈ range (Nat.totient 1),
        ramFast 1 (Nat.mod (u.val + 1 - j) 1) * baseCoordEven 1 j v.val := by decide +kernel
private theorem ebasis_fast_2 : ∀ u v : Fin 2,
    ramFast 2 (Nat.mod (u.val + 2 - v.val) 2) =
      ∑ j ∈ range (Nat.totient 2),
        ramFast 2 (Nat.mod (u.val + 2 - j) 2) * baseCoordEven 2 j v.val := by decide +kernel
private theorem ebasis_fast_3 : ∀ u v : Fin 3,
    ramFast 3 (Nat.mod (u.val + 3 - v.val) 3) =
      ∑ j ∈ range (Nat.totient 3),
        ramFast 3 (Nat.mod (u.val + 3 - j) 3) * baseCoordEven 3 j v.val := by decide +kernel
private theorem ebasis_fast_4 : ∀ u v : Fin 4,
    ramFast 4 (Nat.mod (u.val + 4 - v.val) 4) =
      ∑ j ∈ range (Nat.totient 4),
        ramFast 4 (Nat.mod (u.val + 4 - j) 4) * baseCoordEven 4 j v.val := by decide +kernel
private theorem ebasis_fast_5 : ∀ u v : Fin 5,
    ramFast 5 (Nat.mod (u.val + 5 - v.val) 5) =
      ∑ j ∈ range (Nat.totient 5),
        ramFast 5 (Nat.mod (u.val + 5 - j) 5) * baseCoordEven 5 j v.val := by decide +kernel
private theorem ebasis_fast_6 : ∀ u v : Fin 6,
    ramFast 6 (Nat.mod (u.val + 6 - v.val) 6) =
      ∑ j ∈ range (Nat.totient 6),
        ramFast 6 (Nat.mod (u.val + 6 - j) 6) * baseCoordEven 6 j v.val := by decide +kernel
private theorem ebasis_fast_8 : ∀ u v : Fin 8,
    ramFast 8 (Nat.mod (u.val + 8 - v.val) 8) =
      ∑ j ∈ range (Nat.totient 8),
        ramFast 8 (Nat.mod (u.val + 8 - j) 8) * baseCoordEven 8 j v.val := by decide +kernel
private theorem ebasis_fast_9 : ∀ u v : Fin 9,
    ramFast 9 (Nat.mod (u.val + 9 - v.val) 9) =
      ∑ j ∈ range (Nat.totient 9),
        ramFast 9 (Nat.mod (u.val + 9 - j) 9) * baseCoordEven 9 j v.val := by decide +kernel
private theorem ebasis_fast_10 : ∀ u v : Fin 10,
    ramFast 10 (Nat.mod (u.val + 10 - v.val) 10) =
      ∑ j ∈ range (Nat.totient 10),
        ramFast 10 (Nat.mod (u.val + 10 - j) 10) * baseCoordEven 10 j v.val := by decide +kernel
private theorem ebasis_fast_11 : ∀ u v : Fin 11,
    ramFast 11 (Nat.mod (u.val + 11 - v.val) 11) =
      ∑ j ∈ range (Nat.totient 11),
        ramFast 11 (Nat.mod (u.val + 11 - j) 11) * baseCoordEven 11 j v.val := by decide +kernel
private theorem ebasis_fast_12 : ∀ u v : Fin 12,
    ramFast 12 (Nat.mod (u.val + 12 - v.val) 12) =
      ∑ j ∈ range (Nat.totient 12),
        ramFast 12 (Nat.mod (u.val + 12 - j) 12) * baseCoordEven 12 j v.val := by decide +kernel
private theorem ebasis_fast_16 : ∀ u v : Fin 16,
    ramFast 16 (Nat.mod (u.val + 16 - v.val) 16) =
      ∑ j ∈ range (Nat.totient 16),
        ramFast 16 (Nat.mod (u.val + 16 - j) 16) * baseCoordEven 16 j v.val := by decide +kernel
private theorem ebasis_fast_18 : ∀ u v : Fin 18,
    ramFast 18 (Nat.mod (u.val + 18 - v.val) 18) =
      ∑ j ∈ range (Nat.totient 18),
        ramFast 18 (Nat.mod (u.val + 18 - j) 18) * baseCoordEven 18 j v.val := by decide +kernel
private theorem ebasis_fast_20 : ∀ u v : Fin 20,
    ramFast 20 (Nat.mod (u.val + 20 - v.val) 20) =
      ∑ j ∈ range (Nat.totient 20),
        ramFast 20 (Nat.mod (u.val + 20 - j) 20) * baseCoordEven 20 j v.val := by decide +kernel
private theorem ebasis_fast_22 : ∀ u v : Fin 22,
    ramFast 22 (Nat.mod (u.val + 22 - v.val) 22) =
      ∑ j ∈ range (Nat.totient 22),
        ramFast 22 (Nat.mod (u.val + 22 - j) 22) * baseCoordEven 22 j v.val := by decide +kernel

theorem entry_basis {d u v : ℕ} (hd : SupportedEven d) (hu : u < d) (hv : v < d) :
    RamanujanWeights.coefficient d (Nat.mod (u + d - v) d) =
      ∑ j ∈ range d.totient,
        RamanujanWeights.coefficient d (Nat.mod (u + d - j) d) * baseCoordEven d j v := by
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hm (x : ℕ) : ramFast 1 (Nat.mod x 1) = RamanujanWeights.coefficient 1 (Nat.mod x 1) :=
      ramFast_eq (by decide : SupportedEven 1) (Nat.mod_lt x (by decide))
    rw [← hm, ebasis_fast_1 ⟨u, hu⟩ ⟨v, hv⟩]
    apply sum_congr rfl; intro j _
    rw [hm]
  · have hm (x : ℕ) : ramFast 2 (Nat.mod x 2) = RamanujanWeights.coefficient 2 (Nat.mod x 2) :=
      ramFast_eq (by decide : SupportedEven 2) (Nat.mod_lt x (by decide))
    rw [← hm, ebasis_fast_2 ⟨u, hu⟩ ⟨v, hv⟩]
    apply sum_congr rfl; intro j _
    rw [hm]
  · have hm (x : ℕ) : ramFast 3 (Nat.mod x 3) = RamanujanWeights.coefficient 3 (Nat.mod x 3) :=
      ramFast_eq (by decide : SupportedEven 3) (Nat.mod_lt x (by decide))
    rw [← hm, ebasis_fast_3 ⟨u, hu⟩ ⟨v, hv⟩]
    apply sum_congr rfl; intro j _
    rw [hm]
  · have hm (x : ℕ) : ramFast 4 (Nat.mod x 4) = RamanujanWeights.coefficient 4 (Nat.mod x 4) :=
      ramFast_eq (by decide : SupportedEven 4) (Nat.mod_lt x (by decide))
    rw [← hm, ebasis_fast_4 ⟨u, hu⟩ ⟨v, hv⟩]
    apply sum_congr rfl; intro j _
    rw [hm]
  · have hm (x : ℕ) : ramFast 5 (Nat.mod x 5) = RamanujanWeights.coefficient 5 (Nat.mod x 5) :=
      ramFast_eq (by decide : SupportedEven 5) (Nat.mod_lt x (by decide))
    rw [← hm, ebasis_fast_5 ⟨u, hu⟩ ⟨v, hv⟩]
    apply sum_congr rfl; intro j _
    rw [hm]
  · have hm (x : ℕ) : ramFast 6 (Nat.mod x 6) = RamanujanWeights.coefficient 6 (Nat.mod x 6) :=
      ramFast_eq (by decide : SupportedEven 6) (Nat.mod_lt x (by decide))
    rw [← hm, ebasis_fast_6 ⟨u, hu⟩ ⟨v, hv⟩]
    apply sum_congr rfl; intro j _
    rw [hm]
  · have hm (x : ℕ) : ramFast 8 (Nat.mod x 8) = RamanujanWeights.coefficient 8 (Nat.mod x 8) :=
      ramFast_eq (by decide : SupportedEven 8) (Nat.mod_lt x (by decide))
    rw [← hm, ebasis_fast_8 ⟨u, hu⟩ ⟨v, hv⟩]
    apply sum_congr rfl; intro j _
    rw [hm]
  · have hm (x : ℕ) : ramFast 9 (Nat.mod x 9) = RamanujanWeights.coefficient 9 (Nat.mod x 9) :=
      ramFast_eq (by decide : SupportedEven 9) (Nat.mod_lt x (by decide))
    rw [← hm, ebasis_fast_9 ⟨u, hu⟩ ⟨v, hv⟩]
    apply sum_congr rfl; intro j _
    rw [hm]
  · have hm (x : ℕ) : ramFast 10 (Nat.mod x 10) = RamanujanWeights.coefficient 10 (Nat.mod x 10) :=
      ramFast_eq (by decide : SupportedEven 10) (Nat.mod_lt x (by decide))
    rw [← hm, ebasis_fast_10 ⟨u, hu⟩ ⟨v, hv⟩]
    apply sum_congr rfl; intro j _
    rw [hm]
  · have hm (x : ℕ) : ramFast 11 (Nat.mod x 11) = RamanujanWeights.coefficient 11 (Nat.mod x 11) :=
      ramFast_eq (by decide : SupportedEven 11) (Nat.mod_lt x (by decide))
    rw [← hm, ebasis_fast_11 ⟨u, hu⟩ ⟨v, hv⟩]
    apply sum_congr rfl; intro j _
    rw [hm]
  · have hm (x : ℕ) : ramFast 12 (Nat.mod x 12) = RamanujanWeights.coefficient 12 (Nat.mod x 12) :=
      ramFast_eq (by decide : SupportedEven 12) (Nat.mod_lt x (by decide))
    rw [← hm, ebasis_fast_12 ⟨u, hu⟩ ⟨v, hv⟩]
    apply sum_congr rfl; intro j _
    rw [hm]
  · have hm (x : ℕ) : ramFast 16 (Nat.mod x 16) = RamanujanWeights.coefficient 16 (Nat.mod x 16) :=
      ramFast_eq (by decide : SupportedEven 16) (Nat.mod_lt x (by decide))
    rw [← hm, ebasis_fast_16 ⟨u, hu⟩ ⟨v, hv⟩]
    apply sum_congr rfl; intro j _
    rw [hm]
  · have hm (x : ℕ) : ramFast 18 (Nat.mod x 18) = RamanujanWeights.coefficient 18 (Nat.mod x 18) :=
      ramFast_eq (by decide : SupportedEven 18) (Nat.mod_lt x (by decide))
    rw [← hm, ebasis_fast_18 ⟨u, hu⟩ ⟨v, hv⟩]
    apply sum_congr rfl; intro j _
    rw [hm]
  · have hm (x : ℕ) : ramFast 20 (Nat.mod x 20) = RamanujanWeights.coefficient 20 (Nat.mod x 20) :=
      ramFast_eq (by decide : SupportedEven 20) (Nat.mod_lt x (by decide))
    rw [← hm, ebasis_fast_20 ⟨u, hu⟩ ⟨v, hv⟩]
    apply sum_congr rfl; intro j _
    rw [hm]
  · have hm (x : ℕ) : ramFast 22 (Nat.mod x 22) = RamanujanWeights.coefficient 22 (Nat.mod x 22) :=
      ramFast_eq (by decide : SupportedEven 22) (Nat.mod_lt x (by decide))
    rw [← hm, ebasis_fast_22 ⟨u, hu⟩ ⟨v, hv⟩]
    apply sum_congr rfl; intro j _
    rw [hm]

def signChar : ℕ → ℕ → ℤ
  | 1, 1 => -1
  | 1, 3 => -1
  | 2, 2 => -1
  | 2, 3 => -1
  | 3, 1 => -1
  | 3, 2 => -1
  | _, _ => 1

theorem signChar_mul {p a b : ℕ} (hp : p < 4) (ha : a < 4) (hb : b < 4) :
    signChar p (a ^^^ b) = signChar p a * signChar p b := by
  have h : ∀ p a b : Fin 4, signChar p.val (a.val ^^^ b.val) = signChar p.val a.val * signChar p.val b.val := by
    decide
  exact h ⟨p, hp⟩ ⟨a, ha⟩ ⟨b, hb⟩

theorem signChar_ortho {r c b : ℕ} (hr : r = 1 ∨ r = 2) (hc : c < 2 ^ r) (hb : b < 2 ^ r) :
    (∑ p ∈ range (2 ^ r), signChar p (c ^^^ b)) = if c = b then (2 ^ r : ℤ) else 0 := by
  rcases hr with rfl | rfl
  · change (∑ p ∈ range 2, signChar p (c ^^^ b)) = if c = b then (2 : ℤ) else 0
    have h : ∀ c b : Fin 2, (∑ p ∈ range 2, signChar p (c.val ^^^ b.val)) = if c = b then (2 : ℤ) else 0 := by
      decide
    simpa only [Fin.ext_iff] using h ⟨c, hc⟩ ⟨b, hb⟩
  · change (∑ p ∈ range 4, signChar p (c ^^^ b)) = if c = b then (4 : ℤ) else 0
    have h : ∀ c b : Fin 4, (∑ p ∈ range 4, signChar p (c.val ^^^ b.val)) = if c = b then (4 : ℤ) else 0 := by
      decide
    simpa only [Fin.ext_iff] using h ⟨c, hc⟩ ⟨b, hb⟩

def groupId : ℕ → ℕ
  | 20 => 0
  | 24 => 9
  | 28 => 1
  | 36 => 1
  | 40 => 10
  | 44 => 2
  | 48 => 10
  | 52 => 3
  | 56 => 11
  | 60 => 10
  | 68 => 4
  | 72 => 11
  | 76 => 6
  | 80 => 5
  | 84 => 11
  | 88 => 13
  | 92 => 8
  | 96 => 12
  | 100 => 7
  | 104 => 14
  | _ => 0

def modeCountG : ℕ → ℕ
  | 0 => 3
  | 1 => 4
  | 2 => 4
  | 3 => 6
  | 4 => 5
  | 5 => 10
  | 6 => 6
  | 7 => 6
  | 8 => 4
  | 9 => 2
  | 10 => 3
  | 11 => 4
  | 12 => 4
  | 13 => 4
  | 14 => 6
  | _ => 1

def modeDivG : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, 1 => 2
  | 0, 2 => 4
  | 1, 0 => 1
  | 1, 1 => 2
  | 1, 2 => 3
  | 1, 3 => 6
  | 2, 0 => 1
  | 2, 1 => 2
  | 2, 2 => 5
  | 2, 3 => 10
  | 3, 0 => 1
  | 3, 1 => 2
  | 3, 2 => 3
  | 3, 3 => 4
  | 3, 4 => 6
  | 3, 5 => 12
  | 4, 0 => 1
  | 4, 1 => 2
  | 4, 2 => 4
  | 4, 3 => 8
  | 4, 4 => 16
  | 5, 0 => 1
  | 5, 1 => 2
  | 5, 2 => 2
  | 5, 3 => 2
  | 5, 4 => 4
  | 5, 5 => 4
  | 5, 6 => 4
  | 5, 7 => 4
  | 5, 8 => 4
  | 5, 9 => 4
  | 6, 0 => 1
  | 6, 1 => 2
  | 6, 2 => 3
  | 6, 3 => 6
  | 6, 4 => 9
  | 6, 5 => 18
  | 7, 0 => 1
  | 7, 1 => 2
  | 7, 2 => 4
  | 7, 3 => 5
  | 7, 4 => 10
  | 7, 5 => 20
  | 8, 0 => 1
  | 8, 1 => 2
  | 8, 2 => 11
  | 8, 3 => 22
  | 9, 0 => 1
  | 9, 1 => 2
  | 10, 0 => 1
  | 10, 1 => 2
  | 10, 2 => 4
  | 11, 0 => 1
  | 11, 1 => 2
  | 11, 2 => 3
  | 11, 3 => 6
  | 12, 0 => 1
  | 12, 1 => 2
  | 12, 2 => 4
  | 12, 3 => 8
  | 13, 0 => 1
  | 13, 1 => 2
  | 13, 2 => 5
  | 13, 3 => 10
  | 14, 0 => 1
  | 14, 1 => 2
  | 14, 2 => 3
  | 14, 3 => 4
  | 14, 4 => 6
  | 14, 5 => 12
  | _, _ => 1

def modeProjG : ℕ → ℕ → ℕ → ℕ
  | 0, 0, e => Nat.mod e 1
  | 0, 1, e => Nat.mod e 2
  | 0, 2, e => Nat.mod e 4
  | 1, 0, e => Nat.mod e 1
  | 1, 1, e => Nat.mod e 2
  | 1, 2, e => Nat.mod e 3
  | 1, 3, e => Nat.mod e 6
  | 2, 0, e => Nat.mod e 1
  | 2, 1, e => Nat.mod e 2
  | 2, 2, e => Nat.mod e 5
  | 2, 3, e => Nat.mod e 10
  | 3, 0, e => Nat.mod e 1
  | 3, 1, e => Nat.mod e 2
  | 3, 2, e => Nat.mod e 3
  | 3, 3, e => Nat.mod e 4
  | 3, 4, e => Nat.mod e 6
  | 3, 5, e => Nat.mod e 12
  | 4, 0, e => Nat.mod e 1
  | 4, 1, e => Nat.mod e 2
  | 4, 2, e => Nat.mod e 4
  | 4, 3, e => Nat.mod e 8
  | 4, 4, e => Nat.mod e 16
  | 5, 0, e => Nat.mod (0 * (e / 4) + 0 * (Nat.mod e 4)) 1
  | 5, 1, e => Nat.mod (1 * (e / 4) + 0 * (Nat.mod e 4)) 2
  | 5, 2, e => Nat.mod (0 * (e / 4) + 1 * (Nat.mod e 4)) 2
  | 5, 3, e => Nat.mod (1 * (e / 4) + 1 * (Nat.mod e 4)) 2
  | 5, 4, e => Nat.mod (1 * (e / 4) + 0 * (Nat.mod e 4)) 4
  | 5, 5, e => Nat.mod (0 * (e / 4) + 1 * (Nat.mod e 4)) 4
  | 5, 6, e => Nat.mod (1 * (e / 4) + 1 * (Nat.mod e 4)) 4
  | 5, 7, e => Nat.mod (1 * (e / 4) + 2 * (Nat.mod e 4)) 4
  | 5, 8, e => Nat.mod (2 * (e / 4) + 1 * (Nat.mod e 4)) 4
  | 5, 9, e => Nat.mod (1 * (e / 4) + 3 * (Nat.mod e 4)) 4
  | 6, 0, e => Nat.mod e 1
  | 6, 1, e => Nat.mod e 2
  | 6, 2, e => Nat.mod e 3
  | 6, 3, e => Nat.mod e 6
  | 6, 4, e => Nat.mod e 9
  | 6, 5, e => Nat.mod e 18
  | 7, 0, e => Nat.mod e 1
  | 7, 1, e => Nat.mod e 2
  | 7, 2, e => Nat.mod e 4
  | 7, 3, e => Nat.mod e 5
  | 7, 4, e => Nat.mod e 10
  | 7, 5, e => Nat.mod e 20
  | 8, 0, e => Nat.mod e 1
  | 8, 1, e => Nat.mod e 2
  | 8, 2, e => Nat.mod e 11
  | 8, 3, e => Nat.mod e 22
  | 9, 0, e => Nat.mod e 1
  | 9, 1, e => Nat.mod e 2
  | 10, 0, e => Nat.mod e 1
  | 10, 1, e => Nat.mod e 2
  | 10, 2, e => Nat.mod e 4
  | 11, 0, e => Nat.mod e 1
  | 11, 1, e => Nat.mod e 2
  | 11, 2, e => Nat.mod e 3
  | 11, 3, e => Nat.mod e 6
  | 12, 0, e => Nat.mod e 1
  | 12, 1, e => Nat.mod e 2
  | 12, 2, e => Nat.mod e 4
  | 12, 3, e => Nat.mod e 8
  | 13, 0, e => Nat.mod e 1
  | 13, 1, e => Nat.mod e 2
  | 13, 2, e => Nat.mod e 5
  | 13, 3, e => Nat.mod e 10
  | 14, 0, e => Nat.mod e 1
  | 14, 1, e => Nat.mod e 2
  | 14, 2, e => Nat.mod e 3
  | 14, 3, e => Nat.mod e 4
  | 14, 4, e => Nat.mod e 6
  | 14, 5, e => Nat.mod e 12
  | _, _, _ => 0

abbrev modeCount (q : ℕ) : ℕ := modeCountG (groupId q)
abbrev modeDiv (q mIdx : ℕ) : ℕ := modeDivG (groupId q) mIdx
abbrev modeProj (q mIdx e : ℕ) : ℕ := modeProjG (groupId q) mIdx e

theorem signBits_spec {q : ℕ} (hm : Even4AP.Good20 q) :
    Even4AP.GroupEven.signBits q = 1 ∨ Even4AP.GroupEven.signBits q = 2 := by
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem modeDiv_supported {q mIdx : ℕ} (hm : Even4AP.Good20 q) (h : mIdx < modeCount q) :
    SupportedEven (modeDiv q mIdx) := by
  have h0 : ∀ m : Fin (modeCount q), SupportedEven (modeDiv q m.val) := by
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  exact h0 ⟨mIdx, h⟩

theorem modeDiv_pos {q mIdx : ℕ} (hm : Even4AP.Good20 q) (h : mIdx < modeCount q) :
    0 < modeDiv q mIdx := by
  have h0 : ∀ m : Fin (modeCount q), 0 < modeDiv q m.val := by
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  exact h0 ⟨mIdx, h⟩

theorem modeProj_lt {q mIdx e : ℕ} (hm : Even4AP.Good20 q) (h : mIdx < modeCount q)
    (he : e < Even4AP.GroupEven.cycm q) :
    modeProj q mIdx e < modeDiv q mIdx := by
  have h0 : ∀ m : Fin (modeCount q), ∀ e0 : Fin (Even4AP.GroupEven.cycm q),
      modeProj q m.val e0.val < modeDiv q m.val := by
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  exact h0 ⟨mIdx, h⟩ ⟨e, he⟩

private theorem proj80_mul : ∀ m : Fin 10, ∀ e1 e2 : Fin 16,
    modeProj 80 m.val (Even4AP.GroupEven.opE 80 e1.val e2.val) =
      Nat.mod (modeProj 80 m.val e1.val + modeProj 80 m.val e2.val) (modeDiv 80 m.val) := by
  decide +kernel

theorem modeProj_opE {q mIdx a b : ℕ} (hm : Even4AP.Good20 q) (h : mIdx < modeCount q)
    (ha : a < Even4AP.GroupEven.cycm q) (hb : b < Even4AP.GroupEven.cycm q) :
    modeProj q mIdx (Even4AP.GroupEven.opE q a b) =
      Nat.mod (modeProj q mIdx a + modeProj q mIdx b) (modeDiv q mIdx) := by
  by_cases h80 : q = 80
  · subst h80
    exact proj80_mul ⟨mIdx, h⟩ ⟨a, ha⟩ ⟨b, hb⟩
  · have hd : modeDiv q mIdx ∣ Even4AP.GroupEven.cycm q := by
      have h0 : ∀ m : Fin (modeCount q), modeDiv q m.val ∣ Even4AP.GroupEven.cycm q := by
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      exact h0 ⟨mIdx, h⟩
    have hm_eq : ∀ m : Fin (modeCount q), ∀ x : ℕ, modeProj q m.val x = Nat.mod x (modeDiv q m.val) := by
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        first
        | contradiction
        | (intro m x; fin_cases m <;> rfl)
    rw [hm_eq ⟨mIdx, h⟩ _, hm_eq ⟨mIdx, h⟩ a, hm_eq ⟨mIdx, h⟩ b]
    have hop : Even4AP.GroupEven.opE q a b = Nat.mod (a + b) (Even4AP.GroupEven.cycm q) := by
      simp [Even4AP.GroupEven.opE, h80]
    rw [hop]
    exact (Nat.mod_mod_of_dvd (a + b) hd).trans (Nat.add_mod a b (modeDiv q mIdx))

private theorem cyc_diag_fast_0 : ∀ c b : Fin 4,
    (∑ mIdx ∈ range 3, ramFast (modeDivG 0 mIdx)
      (Nat.mod (modeProjG 0 mIdx c.val + modeDivG 0 mIdx - modeProjG 0 mIdx b.val) (modeDivG 0 mIdx))) =
    if c = b then (4 : ℤ) else 0 := by decide +kernel
private theorem cyc_diag_fast_1 : ∀ c b : Fin 6,
    (∑ mIdx ∈ range 4, ramFast (modeDivG 1 mIdx)
      (Nat.mod (modeProjG 1 mIdx c.val + modeDivG 1 mIdx - modeProjG 1 mIdx b.val) (modeDivG 1 mIdx))) =
    if c = b then (6 : ℤ) else 0 := by decide +kernel
private theorem cyc_diag_fast_2 : ∀ c b : Fin 10,
    (∑ mIdx ∈ range 4, ramFast (modeDivG 2 mIdx)
      (Nat.mod (modeProjG 2 mIdx c.val + modeDivG 2 mIdx - modeProjG 2 mIdx b.val) (modeDivG 2 mIdx))) =
    if c = b then (10 : ℤ) else 0 := by decide +kernel
private theorem cyc_diag_fast_3 : ∀ c b : Fin 12,
    (∑ mIdx ∈ range 6, ramFast (modeDivG 3 mIdx)
      (Nat.mod (modeProjG 3 mIdx c.val + modeDivG 3 mIdx - modeProjG 3 mIdx b.val) (modeDivG 3 mIdx))) =
    if c = b then (12 : ℤ) else 0 := by decide +kernel
private theorem cyc_diag_fast_4 : ∀ c b : Fin 16,
    (∑ mIdx ∈ range 5, ramFast (modeDivG 4 mIdx)
      (Nat.mod (modeProjG 4 mIdx c.val + modeDivG 4 mIdx - modeProjG 4 mIdx b.val) (modeDivG 4 mIdx))) =
    if c = b then (16 : ℤ) else 0 := by decide +kernel
private theorem cyc_diag_fast_5 : ∀ c b : Fin 16,
    (∑ mIdx ∈ range 10, ramFast (modeDivG 5 mIdx)
      (Nat.mod (modeProjG 5 mIdx c.val + modeDivG 5 mIdx - modeProjG 5 mIdx b.val) (modeDivG 5 mIdx))) =
    if c = b then (16 : ℤ) else 0 := by decide +kernel
private theorem cyc_diag_fast_6 : ∀ c b : Fin 18,
    (∑ mIdx ∈ range 6, ramFast (modeDivG 6 mIdx)
      (Nat.mod (modeProjG 6 mIdx c.val + modeDivG 6 mIdx - modeProjG 6 mIdx b.val) (modeDivG 6 mIdx))) =
    if c = b then (18 : ℤ) else 0 := by decide +kernel
private theorem cyc_diag_fast_7 : ∀ c b : Fin 20,
    (∑ mIdx ∈ range 6, ramFast (modeDivG 7 mIdx)
      (Nat.mod (modeProjG 7 mIdx c.val + modeDivG 7 mIdx - modeProjG 7 mIdx b.val) (modeDivG 7 mIdx))) =
    if c = b then (20 : ℤ) else 0 := by decide +kernel
private theorem cyc_diag_fast_8 : ∀ c b : Fin 22,
    (∑ mIdx ∈ range 4, ramFast (modeDivG 8 mIdx)
      (Nat.mod (modeProjG 8 mIdx c.val + modeDivG 8 mIdx - modeProjG 8 mIdx b.val) (modeDivG 8 mIdx))) =
    if c = b then (22 : ℤ) else 0 := by decide +kernel
private theorem cyc_diag_fast_9 : ∀ c b : Fin 2,
    (∑ mIdx ∈ range 2, ramFast (modeDivG 9 mIdx)
      (Nat.mod (modeProjG 9 mIdx c.val + modeDivG 9 mIdx - modeProjG 9 mIdx b.val) (modeDivG 9 mIdx))) =
    if c = b then (2 : ℤ) else 0 := by decide +kernel
private theorem cyc_diag_fast_10 : ∀ c b : Fin 4,
    (∑ mIdx ∈ range 3, ramFast (modeDivG 10 mIdx)
      (Nat.mod (modeProjG 10 mIdx c.val + modeDivG 10 mIdx - modeProjG 10 mIdx b.val) (modeDivG 10 mIdx))) =
    if c = b then (4 : ℤ) else 0 := by decide +kernel
private theorem cyc_diag_fast_11 : ∀ c b : Fin 6,
    (∑ mIdx ∈ range 4, ramFast (modeDivG 11 mIdx)
      (Nat.mod (modeProjG 11 mIdx c.val + modeDivG 11 mIdx - modeProjG 11 mIdx b.val) (modeDivG 11 mIdx))) =
    if c = b then (6 : ℤ) else 0 := by decide +kernel
private theorem cyc_diag_fast_12 : ∀ c b : Fin 8,
    (∑ mIdx ∈ range 4, ramFast (modeDivG 12 mIdx)
      (Nat.mod (modeProjG 12 mIdx c.val + modeDivG 12 mIdx - modeProjG 12 mIdx b.val) (modeDivG 12 mIdx))) =
    if c = b then (8 : ℤ) else 0 := by decide +kernel
private theorem cyc_diag_fast_13 : ∀ c b : Fin 10,
    (∑ mIdx ∈ range 4, ramFast (modeDivG 13 mIdx)
      (Nat.mod (modeProjG 13 mIdx c.val + modeDivG 13 mIdx - modeProjG 13 mIdx b.val) (modeDivG 13 mIdx))) =
    if c = b then (10 : ℤ) else 0 := by decide +kernel
private theorem cyc_diag_fast_14 : ∀ c b : Fin 12,
    (∑ mIdx ∈ range 6, ramFast (modeDivG 14 mIdx)
      (Nat.mod (modeProjG 14 mIdx c.val + modeDivG 14 mIdx - modeProjG 14 mIdx b.val) (modeDivG 14 mIdx))) =
    if c = b then (12 : ℤ) else 0 := by decide +kernel

theorem cyc_diagonal {q c b : ℕ} (hm : Even4AP.Good20 q)
    (hc : c < Even4AP.GroupEven.cycm q) (hb : b < Even4AP.GroupEven.cycm q) :
    (∑ mIdx ∈ range (modeCount q), RamanujanWeights.coefficient (modeDiv q mIdx)
      (Nat.mod (modeProj q mIdx c + modeDiv q mIdx - modeProj q mIdx b) (modeDiv q mIdx))) =
    if c = b then (Even4AP.GroupEven.cycm q : ℤ) else 0 := by
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hrew : (∑ mIdx ∈ range (modeCount 20), RamanujanWeights.coefficient (modeDiv 20 mIdx)
        (Nat.mod (modeProj 20 mIdx c + modeDiv 20 mIdx - modeProj 20 mIdx b) (modeDiv 20 mIdx))) =
      (∑ mIdx ∈ range (modeCount 20), ramFast (modeDiv 20 mIdx)
        (Nat.mod (modeProj 20 mIdx c + modeDiv 20 mIdx - modeProj 20 mIdx b) (modeDiv 20 mIdx))) := by
      apply sum_congr rfl; intro mIdx hmIdx
      have hsup := modeDiv_supported (by simp [Even4AP.Good20] : Even4AP.Good20 20) (mem_range.mp hmIdx)
      have hpos := modeDiv_pos (by simp [Even4AP.Good20] : Even4AP.Good20 20) (mem_range.mp hmIdx)
      exact (ramFast_eq hsup (Nat.mod_lt _ hpos)).symm
    rw [hrew]
    simpa only [Fin.ext_iff, modeCount, modeCountG, modeDiv, modeProj, groupId, Even4AP.GroupEven.cycm,
      Nat.cast_ofNat] using cyc_diag_fast_0 ⟨c, hc⟩ ⟨b, hb⟩
  · have hrew : (∑ mIdx ∈ range (modeCount 24), RamanujanWeights.coefficient (modeDiv 24 mIdx)
        (Nat.mod (modeProj 24 mIdx c + modeDiv 24 mIdx - modeProj 24 mIdx b) (modeDiv 24 mIdx))) =
      (∑ mIdx ∈ range (modeCount 24), ramFast (modeDiv 24 mIdx)
        (Nat.mod (modeProj 24 mIdx c + modeDiv 24 mIdx - modeProj 24 mIdx b) (modeDiv 24 mIdx))) := by
      apply sum_congr rfl; intro mIdx hmIdx
      have hsup := modeDiv_supported (by simp [Even4AP.Good20] : Even4AP.Good20 24) (mem_range.mp hmIdx)
      have hpos := modeDiv_pos (by simp [Even4AP.Good20] : Even4AP.Good20 24) (mem_range.mp hmIdx)
      exact (ramFast_eq hsup (Nat.mod_lt _ hpos)).symm
    rw [hrew]
    simpa only [Fin.ext_iff, modeCount, modeCountG, modeDiv, modeProj, groupId, Even4AP.GroupEven.cycm,
      Nat.cast_ofNat] using cyc_diag_fast_9 ⟨c, hc⟩ ⟨b, hb⟩
  · have hrew : (∑ mIdx ∈ range (modeCount 28), RamanujanWeights.coefficient (modeDiv 28 mIdx)
        (Nat.mod (modeProj 28 mIdx c + modeDiv 28 mIdx - modeProj 28 mIdx b) (modeDiv 28 mIdx))) =
      (∑ mIdx ∈ range (modeCount 28), ramFast (modeDiv 28 mIdx)
        (Nat.mod (modeProj 28 mIdx c + modeDiv 28 mIdx - modeProj 28 mIdx b) (modeDiv 28 mIdx))) := by
      apply sum_congr rfl; intro mIdx hmIdx
      have hsup := modeDiv_supported (by simp [Even4AP.Good20] : Even4AP.Good20 28) (mem_range.mp hmIdx)
      have hpos := modeDiv_pos (by simp [Even4AP.Good20] : Even4AP.Good20 28) (mem_range.mp hmIdx)
      exact (ramFast_eq hsup (Nat.mod_lt _ hpos)).symm
    rw [hrew]
    simpa only [Fin.ext_iff, modeCount, modeCountG, modeDiv, modeProj, groupId, Even4AP.GroupEven.cycm,
      Nat.cast_ofNat] using cyc_diag_fast_1 ⟨c, hc⟩ ⟨b, hb⟩
  · have hrew : (∑ mIdx ∈ range (modeCount 36), RamanujanWeights.coefficient (modeDiv 36 mIdx)
        (Nat.mod (modeProj 36 mIdx c + modeDiv 36 mIdx - modeProj 36 mIdx b) (modeDiv 36 mIdx))) =
      (∑ mIdx ∈ range (modeCount 36), ramFast (modeDiv 36 mIdx)
        (Nat.mod (modeProj 36 mIdx c + modeDiv 36 mIdx - modeProj 36 mIdx b) (modeDiv 36 mIdx))) := by
      apply sum_congr rfl; intro mIdx hmIdx
      have hsup := modeDiv_supported (by simp [Even4AP.Good20] : Even4AP.Good20 36) (mem_range.mp hmIdx)
      have hpos := modeDiv_pos (by simp [Even4AP.Good20] : Even4AP.Good20 36) (mem_range.mp hmIdx)
      exact (ramFast_eq hsup (Nat.mod_lt _ hpos)).symm
    rw [hrew]
    simpa only [Fin.ext_iff, modeCount, modeCountG, modeDiv, modeProj, groupId, Even4AP.GroupEven.cycm,
      Nat.cast_ofNat] using cyc_diag_fast_1 ⟨c, hc⟩ ⟨b, hb⟩
  · have hrew : (∑ mIdx ∈ range (modeCount 40), RamanujanWeights.coefficient (modeDiv 40 mIdx)
        (Nat.mod (modeProj 40 mIdx c + modeDiv 40 mIdx - modeProj 40 mIdx b) (modeDiv 40 mIdx))) =
      (∑ mIdx ∈ range (modeCount 40), ramFast (modeDiv 40 mIdx)
        (Nat.mod (modeProj 40 mIdx c + modeDiv 40 mIdx - modeProj 40 mIdx b) (modeDiv 40 mIdx))) := by
      apply sum_congr rfl; intro mIdx hmIdx
      have hsup := modeDiv_supported (by simp [Even4AP.Good20] : Even4AP.Good20 40) (mem_range.mp hmIdx)
      have hpos := modeDiv_pos (by simp [Even4AP.Good20] : Even4AP.Good20 40) (mem_range.mp hmIdx)
      exact (ramFast_eq hsup (Nat.mod_lt _ hpos)).symm
    rw [hrew]
    simpa only [Fin.ext_iff, modeCount, modeCountG, modeDiv, modeProj, groupId, Even4AP.GroupEven.cycm,
      Nat.cast_ofNat] using cyc_diag_fast_10 ⟨c, hc⟩ ⟨b, hb⟩
  · have hrew : (∑ mIdx ∈ range (modeCount 44), RamanujanWeights.coefficient (modeDiv 44 mIdx)
        (Nat.mod (modeProj 44 mIdx c + modeDiv 44 mIdx - modeProj 44 mIdx b) (modeDiv 44 mIdx))) =
      (∑ mIdx ∈ range (modeCount 44), ramFast (modeDiv 44 mIdx)
        (Nat.mod (modeProj 44 mIdx c + modeDiv 44 mIdx - modeProj 44 mIdx b) (modeDiv 44 mIdx))) := by
      apply sum_congr rfl; intro mIdx hmIdx
      have hsup := modeDiv_supported (by simp [Even4AP.Good20] : Even4AP.Good20 44) (mem_range.mp hmIdx)
      have hpos := modeDiv_pos (by simp [Even4AP.Good20] : Even4AP.Good20 44) (mem_range.mp hmIdx)
      exact (ramFast_eq hsup (Nat.mod_lt _ hpos)).symm
    rw [hrew]
    simpa only [Fin.ext_iff, modeCount, modeCountG, modeDiv, modeProj, groupId, Even4AP.GroupEven.cycm,
      Nat.cast_ofNat] using cyc_diag_fast_2 ⟨c, hc⟩ ⟨b, hb⟩
  · have hrew : (∑ mIdx ∈ range (modeCount 48), RamanujanWeights.coefficient (modeDiv 48 mIdx)
        (Nat.mod (modeProj 48 mIdx c + modeDiv 48 mIdx - modeProj 48 mIdx b) (modeDiv 48 mIdx))) =
      (∑ mIdx ∈ range (modeCount 48), ramFast (modeDiv 48 mIdx)
        (Nat.mod (modeProj 48 mIdx c + modeDiv 48 mIdx - modeProj 48 mIdx b) (modeDiv 48 mIdx))) := by
      apply sum_congr rfl; intro mIdx hmIdx
      have hsup := modeDiv_supported (by simp [Even4AP.Good20] : Even4AP.Good20 48) (mem_range.mp hmIdx)
      have hpos := modeDiv_pos (by simp [Even4AP.Good20] : Even4AP.Good20 48) (mem_range.mp hmIdx)
      exact (ramFast_eq hsup (Nat.mod_lt _ hpos)).symm
    rw [hrew]
    simpa only [Fin.ext_iff, modeCount, modeCountG, modeDiv, modeProj, groupId, Even4AP.GroupEven.cycm,
      Nat.cast_ofNat] using cyc_diag_fast_10 ⟨c, hc⟩ ⟨b, hb⟩
  · have hrew : (∑ mIdx ∈ range (modeCount 52), RamanujanWeights.coefficient (modeDiv 52 mIdx)
        (Nat.mod (modeProj 52 mIdx c + modeDiv 52 mIdx - modeProj 52 mIdx b) (modeDiv 52 mIdx))) =
      (∑ mIdx ∈ range (modeCount 52), ramFast (modeDiv 52 mIdx)
        (Nat.mod (modeProj 52 mIdx c + modeDiv 52 mIdx - modeProj 52 mIdx b) (modeDiv 52 mIdx))) := by
      apply sum_congr rfl; intro mIdx hmIdx
      have hsup := modeDiv_supported (by simp [Even4AP.Good20] : Even4AP.Good20 52) (mem_range.mp hmIdx)
      have hpos := modeDiv_pos (by simp [Even4AP.Good20] : Even4AP.Good20 52) (mem_range.mp hmIdx)
      exact (ramFast_eq hsup (Nat.mod_lt _ hpos)).symm
    rw [hrew]
    simpa only [Fin.ext_iff, modeCount, modeCountG, modeDiv, modeProj, groupId, Even4AP.GroupEven.cycm,
      Nat.cast_ofNat] using cyc_diag_fast_3 ⟨c, hc⟩ ⟨b, hb⟩
  · have hrew : (∑ mIdx ∈ range (modeCount 56), RamanujanWeights.coefficient (modeDiv 56 mIdx)
        (Nat.mod (modeProj 56 mIdx c + modeDiv 56 mIdx - modeProj 56 mIdx b) (modeDiv 56 mIdx))) =
      (∑ mIdx ∈ range (modeCount 56), ramFast (modeDiv 56 mIdx)
        (Nat.mod (modeProj 56 mIdx c + modeDiv 56 mIdx - modeProj 56 mIdx b) (modeDiv 56 mIdx))) := by
      apply sum_congr rfl; intro mIdx hmIdx
      have hsup := modeDiv_supported (by simp [Even4AP.Good20] : Even4AP.Good20 56) (mem_range.mp hmIdx)
      have hpos := modeDiv_pos (by simp [Even4AP.Good20] : Even4AP.Good20 56) (mem_range.mp hmIdx)
      exact (ramFast_eq hsup (Nat.mod_lt _ hpos)).symm
    rw [hrew]
    simpa only [Fin.ext_iff, modeCount, modeCountG, modeDiv, modeProj, groupId, Even4AP.GroupEven.cycm,
      Nat.cast_ofNat] using cyc_diag_fast_11 ⟨c, hc⟩ ⟨b, hb⟩
  · have hrew : (∑ mIdx ∈ range (modeCount 60), RamanujanWeights.coefficient (modeDiv 60 mIdx)
        (Nat.mod (modeProj 60 mIdx c + modeDiv 60 mIdx - modeProj 60 mIdx b) (modeDiv 60 mIdx))) =
      (∑ mIdx ∈ range (modeCount 60), ramFast (modeDiv 60 mIdx)
        (Nat.mod (modeProj 60 mIdx c + modeDiv 60 mIdx - modeProj 60 mIdx b) (modeDiv 60 mIdx))) := by
      apply sum_congr rfl; intro mIdx hmIdx
      have hsup := modeDiv_supported (by simp [Even4AP.Good20] : Even4AP.Good20 60) (mem_range.mp hmIdx)
      have hpos := modeDiv_pos (by simp [Even4AP.Good20] : Even4AP.Good20 60) (mem_range.mp hmIdx)
      exact (ramFast_eq hsup (Nat.mod_lt _ hpos)).symm
    rw [hrew]
    simpa only [Fin.ext_iff, modeCount, modeCountG, modeDiv, modeProj, groupId, Even4AP.GroupEven.cycm,
      Nat.cast_ofNat] using cyc_diag_fast_10 ⟨c, hc⟩ ⟨b, hb⟩
  · have hrew : (∑ mIdx ∈ range (modeCount 68), RamanujanWeights.coefficient (modeDiv 68 mIdx)
        (Nat.mod (modeProj 68 mIdx c + modeDiv 68 mIdx - modeProj 68 mIdx b) (modeDiv 68 mIdx))) =
      (∑ mIdx ∈ range (modeCount 68), ramFast (modeDiv 68 mIdx)
        (Nat.mod (modeProj 68 mIdx c + modeDiv 68 mIdx - modeProj 68 mIdx b) (modeDiv 68 mIdx))) := by
      apply sum_congr rfl; intro mIdx hmIdx
      have hsup := modeDiv_supported (by simp [Even4AP.Good20] : Even4AP.Good20 68) (mem_range.mp hmIdx)
      have hpos := modeDiv_pos (by simp [Even4AP.Good20] : Even4AP.Good20 68) (mem_range.mp hmIdx)
      exact (ramFast_eq hsup (Nat.mod_lt _ hpos)).symm
    rw [hrew]
    simpa only [Fin.ext_iff, modeCount, modeCountG, modeDiv, modeProj, groupId, Even4AP.GroupEven.cycm,
      Nat.cast_ofNat] using cyc_diag_fast_4 ⟨c, hc⟩ ⟨b, hb⟩
  · have hrew : (∑ mIdx ∈ range (modeCount 72), RamanujanWeights.coefficient (modeDiv 72 mIdx)
        (Nat.mod (modeProj 72 mIdx c + modeDiv 72 mIdx - modeProj 72 mIdx b) (modeDiv 72 mIdx))) =
      (∑ mIdx ∈ range (modeCount 72), ramFast (modeDiv 72 mIdx)
        (Nat.mod (modeProj 72 mIdx c + modeDiv 72 mIdx - modeProj 72 mIdx b) (modeDiv 72 mIdx))) := by
      apply sum_congr rfl; intro mIdx hmIdx
      have hsup := modeDiv_supported (by simp [Even4AP.Good20] : Even4AP.Good20 72) (mem_range.mp hmIdx)
      have hpos := modeDiv_pos (by simp [Even4AP.Good20] : Even4AP.Good20 72) (mem_range.mp hmIdx)
      exact (ramFast_eq hsup (Nat.mod_lt _ hpos)).symm
    rw [hrew]
    simpa only [Fin.ext_iff, modeCount, modeCountG, modeDiv, modeProj, groupId, Even4AP.GroupEven.cycm,
      Nat.cast_ofNat] using cyc_diag_fast_11 ⟨c, hc⟩ ⟨b, hb⟩
  · have hrew : (∑ mIdx ∈ range (modeCount 76), RamanujanWeights.coefficient (modeDiv 76 mIdx)
        (Nat.mod (modeProj 76 mIdx c + modeDiv 76 mIdx - modeProj 76 mIdx b) (modeDiv 76 mIdx))) =
      (∑ mIdx ∈ range (modeCount 76), ramFast (modeDiv 76 mIdx)
        (Nat.mod (modeProj 76 mIdx c + modeDiv 76 mIdx - modeProj 76 mIdx b) (modeDiv 76 mIdx))) := by
      apply sum_congr rfl; intro mIdx hmIdx
      have hsup := modeDiv_supported (by simp [Even4AP.Good20] : Even4AP.Good20 76) (mem_range.mp hmIdx)
      have hpos := modeDiv_pos (by simp [Even4AP.Good20] : Even4AP.Good20 76) (mem_range.mp hmIdx)
      exact (ramFast_eq hsup (Nat.mod_lt _ hpos)).symm
    rw [hrew]
    simpa only [Fin.ext_iff, modeCount, modeCountG, modeDiv, modeProj, groupId, Even4AP.GroupEven.cycm,
      Nat.cast_ofNat] using cyc_diag_fast_6 ⟨c, hc⟩ ⟨b, hb⟩
  · have hrew : (∑ mIdx ∈ range (modeCount 80), RamanujanWeights.coefficient (modeDiv 80 mIdx)
        (Nat.mod (modeProj 80 mIdx c + modeDiv 80 mIdx - modeProj 80 mIdx b) (modeDiv 80 mIdx))) =
      (∑ mIdx ∈ range (modeCount 80), ramFast (modeDiv 80 mIdx)
        (Nat.mod (modeProj 80 mIdx c + modeDiv 80 mIdx - modeProj 80 mIdx b) (modeDiv 80 mIdx))) := by
      apply sum_congr rfl; intro mIdx hmIdx
      have hsup := modeDiv_supported (by simp [Even4AP.Good20] : Even4AP.Good20 80) (mem_range.mp hmIdx)
      have hpos := modeDiv_pos (by simp [Even4AP.Good20] : Even4AP.Good20 80) (mem_range.mp hmIdx)
      exact (ramFast_eq hsup (Nat.mod_lt _ hpos)).symm
    rw [hrew]
    simpa only [Fin.ext_iff, modeCount, modeCountG, modeDiv, modeProj, groupId, Even4AP.GroupEven.cycm,
      Nat.cast_ofNat] using cyc_diag_fast_5 ⟨c, hc⟩ ⟨b, hb⟩
  · have hrew : (∑ mIdx ∈ range (modeCount 84), RamanujanWeights.coefficient (modeDiv 84 mIdx)
        (Nat.mod (modeProj 84 mIdx c + modeDiv 84 mIdx - modeProj 84 mIdx b) (modeDiv 84 mIdx))) =
      (∑ mIdx ∈ range (modeCount 84), ramFast (modeDiv 84 mIdx)
        (Nat.mod (modeProj 84 mIdx c + modeDiv 84 mIdx - modeProj 84 mIdx b) (modeDiv 84 mIdx))) := by
      apply sum_congr rfl; intro mIdx hmIdx
      have hsup := modeDiv_supported (by simp [Even4AP.Good20] : Even4AP.Good20 84) (mem_range.mp hmIdx)
      have hpos := modeDiv_pos (by simp [Even4AP.Good20] : Even4AP.Good20 84) (mem_range.mp hmIdx)
      exact (ramFast_eq hsup (Nat.mod_lt _ hpos)).symm
    rw [hrew]
    simpa only [Fin.ext_iff, modeCount, modeCountG, modeDiv, modeProj, groupId, Even4AP.GroupEven.cycm,
      Nat.cast_ofNat] using cyc_diag_fast_11 ⟨c, hc⟩ ⟨b, hb⟩
  · have hrew : (∑ mIdx ∈ range (modeCount 88), RamanujanWeights.coefficient (modeDiv 88 mIdx)
        (Nat.mod (modeProj 88 mIdx c + modeDiv 88 mIdx - modeProj 88 mIdx b) (modeDiv 88 mIdx))) =
      (∑ mIdx ∈ range (modeCount 88), ramFast (modeDiv 88 mIdx)
        (Nat.mod (modeProj 88 mIdx c + modeDiv 88 mIdx - modeProj 88 mIdx b) (modeDiv 88 mIdx))) := by
      apply sum_congr rfl; intro mIdx hmIdx
      have hsup := modeDiv_supported (by simp [Even4AP.Good20] : Even4AP.Good20 88) (mem_range.mp hmIdx)
      have hpos := modeDiv_pos (by simp [Even4AP.Good20] : Even4AP.Good20 88) (mem_range.mp hmIdx)
      exact (ramFast_eq hsup (Nat.mod_lt _ hpos)).symm
    rw [hrew]
    simpa only [Fin.ext_iff, modeCount, modeCountG, modeDiv, modeProj, groupId, Even4AP.GroupEven.cycm,
      Nat.cast_ofNat] using cyc_diag_fast_13 ⟨c, hc⟩ ⟨b, hb⟩
  · have hrew : (∑ mIdx ∈ range (modeCount 92), RamanujanWeights.coefficient (modeDiv 92 mIdx)
        (Nat.mod (modeProj 92 mIdx c + modeDiv 92 mIdx - modeProj 92 mIdx b) (modeDiv 92 mIdx))) =
      (∑ mIdx ∈ range (modeCount 92), ramFast (modeDiv 92 mIdx)
        (Nat.mod (modeProj 92 mIdx c + modeDiv 92 mIdx - modeProj 92 mIdx b) (modeDiv 92 mIdx))) := by
      apply sum_congr rfl; intro mIdx hmIdx
      have hsup := modeDiv_supported (by simp [Even4AP.Good20] : Even4AP.Good20 92) (mem_range.mp hmIdx)
      have hpos := modeDiv_pos (by simp [Even4AP.Good20] : Even4AP.Good20 92) (mem_range.mp hmIdx)
      exact (ramFast_eq hsup (Nat.mod_lt _ hpos)).symm
    rw [hrew]
    simpa only [Fin.ext_iff, modeCount, modeCountG, modeDiv, modeProj, groupId, Even4AP.GroupEven.cycm,
      Nat.cast_ofNat] using cyc_diag_fast_8 ⟨c, hc⟩ ⟨b, hb⟩
  · have hrew : (∑ mIdx ∈ range (modeCount 96), RamanujanWeights.coefficient (modeDiv 96 mIdx)
        (Nat.mod (modeProj 96 mIdx c + modeDiv 96 mIdx - modeProj 96 mIdx b) (modeDiv 96 mIdx))) =
      (∑ mIdx ∈ range (modeCount 96), ramFast (modeDiv 96 mIdx)
        (Nat.mod (modeProj 96 mIdx c + modeDiv 96 mIdx - modeProj 96 mIdx b) (modeDiv 96 mIdx))) := by
      apply sum_congr rfl; intro mIdx hmIdx
      have hsup := modeDiv_supported (by simp [Even4AP.Good20] : Even4AP.Good20 96) (mem_range.mp hmIdx)
      have hpos := modeDiv_pos (by simp [Even4AP.Good20] : Even4AP.Good20 96) (mem_range.mp hmIdx)
      exact (ramFast_eq hsup (Nat.mod_lt _ hpos)).symm
    rw [hrew]
    simpa only [Fin.ext_iff, modeCount, modeCountG, modeDiv, modeProj, groupId, Even4AP.GroupEven.cycm,
      Nat.cast_ofNat] using cyc_diag_fast_12 ⟨c, hc⟩ ⟨b, hb⟩
  · have hrew : (∑ mIdx ∈ range (modeCount 100), RamanujanWeights.coefficient (modeDiv 100 mIdx)
        (Nat.mod (modeProj 100 mIdx c + modeDiv 100 mIdx - modeProj 100 mIdx b) (modeDiv 100 mIdx))) =
      (∑ mIdx ∈ range (modeCount 100), ramFast (modeDiv 100 mIdx)
        (Nat.mod (modeProj 100 mIdx c + modeDiv 100 mIdx - modeProj 100 mIdx b) (modeDiv 100 mIdx))) := by
      apply sum_congr rfl; intro mIdx hmIdx
      have hsup := modeDiv_supported (by simp [Even4AP.Good20] : Even4AP.Good20 100) (mem_range.mp hmIdx)
      have hpos := modeDiv_pos (by simp [Even4AP.Good20] : Even4AP.Good20 100) (mem_range.mp hmIdx)
      exact (ramFast_eq hsup (Nat.mod_lt _ hpos)).symm
    rw [hrew]
    simpa only [Fin.ext_iff, modeCount, modeCountG, modeDiv, modeProj, groupId, Even4AP.GroupEven.cycm,
      Nat.cast_ofNat] using cyc_diag_fast_7 ⟨c, hc⟩ ⟨b, hb⟩
  · have hrew : (∑ mIdx ∈ range (modeCount 104), RamanujanWeights.coefficient (modeDiv 104 mIdx)
        (Nat.mod (modeProj 104 mIdx c + modeDiv 104 mIdx - modeProj 104 mIdx b) (modeDiv 104 mIdx))) =
      (∑ mIdx ∈ range (modeCount 104), ramFast (modeDiv 104 mIdx)
        (Nat.mod (modeProj 104 mIdx c + modeDiv 104 mIdx - modeProj 104 mIdx b) (modeDiv 104 mIdx))) := by
      apply sum_congr rfl; intro mIdx hmIdx
      have hsup := modeDiv_supported (by simp [Even4AP.Good20] : Even4AP.Good20 104) (mem_range.mp hmIdx)
      have hpos := modeDiv_pos (by simp [Even4AP.Good20] : Even4AP.Good20 104) (mem_range.mp hmIdx)
      exact (ramFast_eq hsup (Nat.mod_lt _ hpos)).symm
    rw [hrew]
    simpa only [Fin.ext_iff, modeCount, modeCountG, modeDiv, modeProj, groupId, Even4AP.GroupEven.cycm,
      Nat.cast_ofNat] using cyc_diag_fast_14 ⟨c, hc⟩ ⟨b, hb⟩

def sumNz (w f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, a => a
  | k + 1, a =>
    if w k = 0 then sumNz w f k a
    else PrimePowerAP.IntegerMachine.force (Nat.add a (if w k = 1 then f k else Nat.mul (w k) (f k))) (sumNz w f k)

theorem sumNz_eq (w f : ℕ → ℕ) (k a : ℕ) : sumNz w f k a = weighted k w f + a := by
  induction k generalizing a with
  | zero => simp [sumNz, weighted]
  | succ k ih =>
    unfold sumNz
    split_ifs with h0 h1
    · rw [ih]; simp only [weighted, sum_range_succ, h0, Nat.zero_mul, Nat.add_zero]
    · rw [PrimePowerAP.IntegerMachine.force_eq, ih]; simp only [weighted, sum_range_succ, h1, Nat.one_mul]
      change (∑ t ∈ range k, w t * f t) + (a + f k) = _; omega
    · rw [PrimePowerAP.IntegerMachine.force_eq, ih]; simp only [weighted, sum_range_succ]
      change (∑ t ∈ range k, w t * f t) + (a + w k * f k) = _; omega

def packFinAux (s : ℕ) {h : ℕ} (f : Fin h → ℕ) : (k : ℕ) → k ≤ h → ℕ
  | 0, _ => 0
  | k + 1, hk => packFinAux s f k (by omega) + (f ⟨k, hk⟩ <<< (s * k))

def packFin (s : ℕ) {h : ℕ} (f : Fin h → ℕ) : ℕ := packFinAux s f h (le_refl h)
def unpackFin (s r w : ℕ) : ℕ := (w >>> (s * r)) &&& ((1 <<< s) - 1)

theorem packFinAux_eq (s : ℕ) {h : ℕ} (f : Fin h → ℕ) (k : ℕ) (hk : k ≤ h) :
    packFinAux s f k hk = PrimePowerAP.WordOps.packed s k (fun i => if hi : i < h then f ⟨i, hi⟩ else 0) := by
  induction k with
  | zero => simp [packFinAux, PrimePowerAP.WordOps.packed, PrimePowerAP.Packing.word]
  | succ k ih =>
    rw [packFinAux, ih (by omega)]
    simp only [PrimePowerAP.WordOps.packed, PrimePowerAP.Packing.word, Finset.sum_range_succ, dite_eq_left (by omega : k < h), Nat.shiftLeft_eq, pow_mul]

theorem unpackFin_packFin {s h : ℕ} (f : Fin h → ℕ)
    (hfit : ∀ r : Fin h, f r < 2 ^ s) (r : Fin h) :
    unpackFin s r.val (packFin s f) = f r := by
  rw [packFin, packFinAux_eq]
  have hf : ∀ i < h, (if hi : i < h then f ⟨i, hi⟩ else 0) < 2 ^ s := by
    intro i hi; simp only [dite_eq_left hi]; exact hfit ⟨i, hi⟩
  have h1 := PrimePowerAP.Packing.lane_word s h _ hf r.isLt
  simp only [dite_eq_left r.isLt] at h1
  unfold unpackFin
  rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod]
  exact h1

end Even4AP.PlansEven
