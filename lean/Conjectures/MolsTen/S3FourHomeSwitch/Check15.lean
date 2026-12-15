import Conjectures.MolsTen.S3FourHomeSwitch.Data15

namespace Switch.Cert15
open Net Compact
def T : Compact.Summary := ⟨766,252,off,veto,Nat.lor (Nat.shiftLeft hi 192) 0x000200400000000000000800080000000100100000080000⟩
def xs0 : List Nat := [0x685780910976153,0x87560918956179,0x607508918956171,0x670691588015790,0x87061159756891,0x57160981759864,0x685006817915974,0x876106581079956,0x877061150956982,0x677081150956980,0x805768751996011,0x856009719756184,0x51069788751962,0x507106879819658,0x685189759016073,0x580661877019958,0x785169851096075,0x685001751996875,0x500168751996878,0x760169588095177,0x506109188795763,0x66189781057956,0x677001851956980,0x680189759056172,0x86019857156973,0x86510798156979,0x786581199056073,0x76180157956989,0x675690811978053,0x806708511996751,0x855760917816091,0x677091581906857,0x871560517998067,0x780561598096177,0x856001579876193,0x876106581995703,0x870560911876590,0x850760911876590,0x670590817856192,0x56790817856193]
def xs1 : List Nat := [0x586009178176954,0x576009188176953,0x76018598176953,0x876109159850764,0x677001851896590,0x77061851896597,0x85661798015975,0x685780710916950,0x756180199856079,0x657180199856079,0x657081199856074,0x876019957801560,0x675109988076150,0x75168798096155,0x580769819076158,0x85661897015975,0x856709511076986,0x81560597196877,0x870168597096157,0x687690518719050,0x876001581976954,0x766089150851974,0x650189781056972,0x786501891056975,0x687501891056978,0x750168891056972,0x85186799067155,0x865160750918979,0x680190591776850,0x876506719059184,0x687009519716850,0x685009719716855,0x566110988779053,0x876109589016757,0x855069187106975,0x566791798018056,0x657009811756984,0x706109851756981,0x66781157098596,0x756108198056971]
def xs2 : List Nat := [0x56789517016987,0x766580180159974,0x755660911807893,0x867069159751084,0x675016918975086,0x576016918975083,0x680180591776950,0x685001891776955,0x65069811875975,0x670519718098563,0x677109581096850,0x566190750817890,0x66189579078153,0x657109589017867,0x866501799058179,0x607598511709861,0x651796788051091,0x567061891897058,0x685109178076953,0x586109178076955,0x586701198076953,0x580761198076958,0x681701598076950,0x675109781086955,0x675108197086958,0x870168197056952,0x657109588017960,0x701561988756091,0x566019718795083,0x76518918079560,0x655081190876975,0x671089789156050,0x865160750917989,0x506106798718951,0x655110788796093,0x766009518795185,0x687006159751891,0x877061951859064,0x677081951859064,0x857669189051071]
def xs3 : List Nat := [0x706701851996581,0x675009711896850,0x570680157961988,0x871069710856957,0x570668918079158,0x675019810876953,0x677609518018957,0x566709718018956,0x875601197068955,0x806509517817961,0x800561597817961,0x675681987015096,0x655008918716793,0x567160958718096,0x675098711986050,0x685009177185968,0x650798718056191,0x607516879159081,0x806709157856916,0x566009158771984,0x875061950976185,0x805761950976181,0x586001178995763]
def stages : List (List Nat) := [xs0,xs1,xs2,xs3]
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
theorem finish : ∀ ys ∈ stages, Late.approve ds ys = true :=
  Late.approve_cons end0 (
  Late.approve_cons end1 (
  Late.approve_cons end2 (
  Late.approve_cons end3 (
  Late.approve_nil ds))))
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
end Switch.Cert15
