import Conjectures.MolsTen.S3FourHomeSwitch.Data27

namespace Switch.Cert27
open Net Compact
def T : Compact.Summary := ⟨862,280,off,veto,Nat.lor (Nat.shiftLeft hi 192) 0x000000100000000000000020000000042000000000000800⟩
def xs0 : List Nat := [0x766950819718059,0x66751188079951,0x766751198095083,0x500768711996850,0x670651798095181,0x570661798095184,0x670910759886510,0x780160951756893,0x766958819017051,0x689680157951079,0x769061850817591,0x689601758017595,0x687601958017597,0x879065711859069,0x679085711859069,0x866051799807154,0x689605711087590,0x867061591897053,0x877661599015080,0x570961857016984,0x850961577016981,0x861965517008978,0x687105871956906,0x866901751058974,0x580960758116974,0x651601897058976,0x51661897058976,0x679085711856096,0x657081971856093,0x780661859017591,0x850661789017595,0x869061751958076,0x870661791058953,0x659780511876090,0x677150850996187,0x870661197058953,0x860761197058956,0x670681197058953,0x600951788716951,0x506908177186952]
def xs1 : List Nat := [0x651081780997565,0x500661781985974,0x600918718756952,0x577165189086090,0x871906517068955,0x701965819856072,0x876001759856195,0x601901588776951,0x500961781786952,0x679051850876194,0x756980511896071,0x856108791756903,0x500661751897892,0x857168599006175,0x650750817896190,0x650150877896194,0x856001799856175,0x671980519876057,0x876108759016595,0x856901789056175,0x850961789056175,0x709661580715891,0x677910519886050,0x876901587015961,0x71661587985905,0x750168598096171,0x76956187185901,0x76916587185901,0x751061599886075,0x51086789761595,0x659106587017893,0x670951789015867,0x570961187085965,0x587610859167094,0x856750917806195,0x687106591097853,0x86986577115909,0x856901187096575,0x650981187096570,0x856108197096570]
def xs2 : List Nat := [0x689651877015092,0x56958719086177,0x56158799086175,0x671058799106857,0x76015518976981,0x79065511876891,0x600715799851862,0x769160588917053,0x761968519085070,0x766158199085073,0x780661579085191,0x670651789085197,0x856110570976981,0x679051751986086,0x506185791806972,0x756908511096871,0x706186150958973,0x57960811856979,0x657680519819079,0x680985711056974,0x680981751056970,0x680985177051969,0x700965511886972,0x56981581076971,0x67961188095575,0x750168198056979,0x560185799067183,0x670980711856950,0x570660188179954,0x689085711956076,0x870960511876951,0x670980511876950,0x76980511876951,0x806901571876954,0x870160591876950,0x670180591876950,0x76180591876951,0x876001591876958,0x607118958956072,0x681905517086977]
def xs3 : List Nat := [0x51961587086978,0x670950751881969,0x607901158756982,0x601901758756983,0x569168178079053,0x850968719017565,0x850961789017565,0x607158158996070,0x750761891058966,0x507661870915982,0x680951178076950,0x670951188076950,0x671901588076950,0x681701598076950,0x76118598076951,0x867968159051078,0x670980519816750,0x670180599816750,0x786006198751953,0x859068710956174,0x806115977859062,0x856901177058966,0x786951158097061,0x859051791806674,0x586916759081074,0x679018597186058,0x860160177958956,0x600186177958953,0x877068511996051,0x876058711996050,0x677058811996057,0x680956719015879,0x560968719015874,0x760961589015871,0x560961789015874,0x689051158976070,0x806751750896192,0x700658159761892,0x801965710897565,0x801961750897565]
def xs4 : List Nat := [0x857961579006185,0x677180580915960,0x609118758756092,0x609115788756092,0x679058710986150,0x600651788917952,0x587660879115097,0x670651891895704,0x577068911986050,0x76918517086950,0x577160188996050,0x687085911756092,0x609185781756092,0x766981159058070,0x760951179865809,0x67951179865807,0x866701957058193,0x769150188965079,0x87651198065973,0x679651891078056,0x807968519716052,0x806951789716052,0x681980719756057,0x750180591867969,0x650951879076184,0x607608911759850,0x67068911759855,0x67985911068575,0x870961587016951,0x671901958056780,0x807961581796051,0x866051759817096,0x651081587906970]
def stages : List (List Nat) := [xs0,xs1,xs2,xs3,xs4]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem agree : Compact.survivors T 0 (T.cap+1) =
    stages.flatten.map (fun x => x >>> 4) := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem end0 : Late.approve ds xs0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem end1 : Late.approve ds xs1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem end2 : Late.approve ds xs2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem end3 : Late.approve ds xs3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem end4 : Late.approve ds xs4 = true := by decide +kernel
theorem finish : ∀ ys ∈ stages, Late.approve ds ys = true :=
  Late.approve_cons end0 (
  Late.approve_cons end1 (
  Late.approve_cons end2 (
  Late.approve_cons end3 (
  Late.approve_cons end4 (
  Late.approve_nil ds)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h6b0 : blockOK T 0 r6.val 0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h6b1 : blockOK T 0 r6.val 1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h6b2 : blockOK T 0 r6.val 2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h6b3 : blockOK T 0 r6.val 3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h6b4 : blockOK T 0 r6.val 4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h6b5 : blockOK T 0 r6.val 5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h6b6 : blockOK T 0 r6.val 6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h6b7 : blockOK T 0 r6.val 7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h6b8 : blockOK T 0 r6.val 8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h6b9 : blockOK T 0 r6.val 9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h6b10 : blockOK T 0 r6.val 10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h6b11 : blockOK T 0 r6.val 11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h6b12 : blockOK T 0 r6.val 12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h6b13 : blockOK T 0 r6.val 13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h6b14 : blockOK T 0 r6.val 14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h6b15 : blockOK T 0 r6.val 15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h6b16 : blockOK T 0 r6.val 16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h6b17 : blockOK T 0 r6.val 17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h6b18 : blockOK T 0 r6.val 18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h6b19 : blockOK T 0 r6.val 19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h6b20 : blockOK T 0 r6.val 20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h6b21 : blockOK T 0 r6.val 21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h6b22 : blockOK T 0 r6.val 22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h6b23 : blockOK T 0 r6.val 23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h6b24 : blockOK T 0 r6.val 24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h6b25 : blockOK T 0 r6.val 25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h6b26 : blockOK T 0 r6.val 26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h6b27 : blockOK T 0 r6.val 27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h6b28 : blockOK T 0 r6.val 28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h6b29 : blockOK T 0 r6.val 29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h6b30 : blockOK T 0 r6.val 30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h6b31 : blockOK T 0 r6.val 31 = true := by decide +kernel
theorem group6 : groupOK T 0 (Matrix.build pool (quartet 6)) :=
  change_rows r6.property (byBlocks h6b0 h6b1 h6b2 h6b3 h6b4 h6b5 h6b6 h6b7 h6b8 h6b9 h6b10 h6b11 h6b12 h6b13 h6b14 h6b15 h6b16 h6b17 h6b18 h6b19 h6b20 h6b21 h6b22 h6b23 h6b24 h6b25 h6b26 h6b27 h6b28 h6b29 h6b30 h6b31)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h7b0 : blockOK T 1 r7.val 0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h7b1 : blockOK T 1 r7.val 1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h7b2 : blockOK T 1 r7.val 2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h7b3 : blockOK T 1 r7.val 3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h7b4 : blockOK T 1 r7.val 4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h7b5 : blockOK T 1 r7.val 5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h7b6 : blockOK T 1 r7.val 6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h7b7 : blockOK T 1 r7.val 7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h7b8 : blockOK T 1 r7.val 8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h7b9 : blockOK T 1 r7.val 9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h7b10 : blockOK T 1 r7.val 10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h7b11 : blockOK T 1 r7.val 11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h7b12 : blockOK T 1 r7.val 12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h7b13 : blockOK T 1 r7.val 13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h7b14 : blockOK T 1 r7.val 14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h7b15 : blockOK T 1 r7.val 15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h7b16 : blockOK T 1 r7.val 16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h7b17 : blockOK T 1 r7.val 17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h7b18 : blockOK T 1 r7.val 18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h7b19 : blockOK T 1 r7.val 19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h7b20 : blockOK T 1 r7.val 20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h7b21 : blockOK T 1 r7.val 21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h7b22 : blockOK T 1 r7.val 22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h7b23 : blockOK T 1 r7.val 23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h7b24 : blockOK T 1 r7.val 24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h7b25 : blockOK T 1 r7.val 25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h7b26 : blockOK T 1 r7.val 26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h7b27 : blockOK T 1 r7.val 27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h7b28 : blockOK T 1 r7.val 28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h7b29 : blockOK T 1 r7.val 29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h7b30 : blockOK T 1 r7.val 30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h7b31 : blockOK T 1 r7.val 31 = true := by decide +kernel
theorem group7 : groupOK T 1 (Matrix.build pool (quartet 7)) :=
  change_rows r7.property (byBlocks h7b0 h7b1 h7b2 h7b3 h7b4 h7b5 h7b6 h7b7 h7b8 h7b9 h7b10 h7b11 h7b12 h7b13 h7b14 h7b15 h7b16 h7b17 h7b18 h7b19 h7b20 h7b21 h7b22 h7b23 h7b24 h7b25 h7b26 h7b27 h7b28 h7b29 h7b30 h7b31)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h8b0 : blockOK T 2 r8.val 0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h8b1 : blockOK T 2 r8.val 1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h8b2 : blockOK T 2 r8.val 2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h8b3 : blockOK T 2 r8.val 3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h8b4 : blockOK T 2 r8.val 4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h8b5 : blockOK T 2 r8.val 5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h8b6 : blockOK T 2 r8.val 6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h8b7 : blockOK T 2 r8.val 7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h8b8 : blockOK T 2 r8.val 8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h8b9 : blockOK T 2 r8.val 9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h8b10 : blockOK T 2 r8.val 10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h8b11 : blockOK T 2 r8.val 11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h8b12 : blockOK T 2 r8.val 12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h8b13 : blockOK T 2 r8.val 13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h8b14 : blockOK T 2 r8.val 14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h8b15 : blockOK T 2 r8.val 15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h8b16 : blockOK T 2 r8.val 16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h8b17 : blockOK T 2 r8.val 17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h8b18 : blockOK T 2 r8.val 18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h8b19 : blockOK T 2 r8.val 19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h8b20 : blockOK T 2 r8.val 20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h8b21 : blockOK T 2 r8.val 21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h8b22 : blockOK T 2 r8.val 22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h8b23 : blockOK T 2 r8.val 23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h8b24 : blockOK T 2 r8.val 24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h8b25 : blockOK T 2 r8.val 25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h8b26 : blockOK T 2 r8.val 26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h8b27 : blockOK T 2 r8.val 27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h8b28 : blockOK T 2 r8.val 28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h8b29 : blockOK T 2 r8.val 29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h8b30 : blockOK T 2 r8.val 30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h8b31 : blockOK T 2 r8.val 31 = true := by decide +kernel
theorem group8 : groupOK T 2 (Matrix.build pool (quartet 8)) :=
  change_rows r8.property (byBlocks h8b0 h8b1 h8b2 h8b3 h8b4 h8b5 h8b6 h8b7 h8b8 h8b9 h8b10 h8b11 h8b12 h8b13 h8b14 h8b15 h8b16 h8b17 h8b18 h8b19 h8b20 h8b21 h8b22 h8b23 h8b24 h8b25 h8b26 h8b27 h8b28 h8b29 h8b30 h8b31)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h9b0 : blockOK T 3 r9.val 0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h9b1 : blockOK T 3 r9.val 1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h9b2 : blockOK T 3 r9.val 2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h9b3 : blockOK T 3 r9.val 3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h9b4 : blockOK T 3 r9.val 4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h9b5 : blockOK T 3 r9.val 5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h9b6 : blockOK T 3 r9.val 6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h9b7 : blockOK T 3 r9.val 7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h9b8 : blockOK T 3 r9.val 8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h9b9 : blockOK T 3 r9.val 9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h9b10 : blockOK T 3 r9.val 10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h9b11 : blockOK T 3 r9.val 11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h9b12 : blockOK T 3 r9.val 12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h9b13 : blockOK T 3 r9.val 13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h9b14 : blockOK T 3 r9.val 14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h9b15 : blockOK T 3 r9.val 15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h9b16 : blockOK T 3 r9.val 16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h9b17 : blockOK T 3 r9.val 17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h9b18 : blockOK T 3 r9.val 18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h9b19 : blockOK T 3 r9.val 19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h9b20 : blockOK T 3 r9.val 20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h9b21 : blockOK T 3 r9.val 21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h9b22 : blockOK T 3 r9.val 22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h9b23 : blockOK T 3 r9.val 23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h9b24 : blockOK T 3 r9.val 24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h9b25 : blockOK T 3 r9.val 25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h9b26 : blockOK T 3 r9.val 26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h9b27 : blockOK T 3 r9.val 27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h9b28 : blockOK T 3 r9.val 28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h9b29 : blockOK T 3 r9.val 29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h9b30 : blockOK T 3 r9.val 30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h9b31 : blockOK T 3 r9.val 31 = true := by decide +kernel
theorem group9 : groupOK T 3 (Matrix.build pool (quartet 9)) :=
  change_rows r9.property (byBlocks h9b0 h9b1 h9b2 h9b3 h9b4 h9b5 h9b6 h9b7 h9b8 h9b9 h9b10 h9b11 h9b12 h9b13 h9b14 h9b15 h9b16 h9b17 h9b18 h9b19 h9b20 h9b21 h9b22 h9b23 h9b24 h9b25 h9b26 h9b27 h9b28 h9b29 h9b30 h9b31)
theorem proven : Result q := by
  intro s g hl
  obtain ⟨c,mc,hc⟩ := reaches g hl pool_eq bounded group6 group7 group8 group9
  rw [agree] at mc
  exact Late.rejectAll g hl pool_eq valid_ds finish mc hc
end Switch.Cert27
