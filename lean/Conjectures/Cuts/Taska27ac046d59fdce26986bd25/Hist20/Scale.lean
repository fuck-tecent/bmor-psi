import Mathlib
import Conjectures.Cuts.Taska27ac046d59fdce26986bd25.ModCommon3
import Conjectures.Cuts.Taska27ac046d59fdce26986bd25.Hist20.Banks
import Conjectures.Cuts.Taska27ac046d59fdce26986bd25.Hist20.Banks2
import Conjectures.Cuts.Taska27ac046d59fdce26986bd25.Hist16.Tree

namespace A27AHist20
open Finset A27AWords A27ALanes A27ACompact A27ACompare A27AStride4 A27AFourier A27ABinTransfer A27ACountPoly
open A27AHistSwap A27AHistTile A27AEdgeTable A27AShortBridge A27ACenter A27AIntegerNode A27AScale20Edges A27AModCommon

noncomputable section

noncomputable def bankTree : BankTree := N (N (bM0) (bM1)) (N (bM2) (bM3))

private theorem bS0_ok : BankOK bankPack 4 0 bS0 := O (O (O (O (J k0.2) (J k1.2)) (O (J k2.2) (J k3.2))) (O (O (J k4.2) (J k5.2)) (O (J k6.2) (J k7.2)))) (O (O (O (J k8.2) (J k9.2)) (O (J k10.2) (J k11.2))) (O (O (J k12.2) (J k13.2)) (O (J k14.2) (J k15.2))))
private theorem bS1_ok : BankOK bankPack 4 16 bS1 := O (O (O (O (J k16.2) (J k17.2)) (O (J k18.2) (J k19.2))) (O (O (J k20.2) (J k21.2)) (O (J k22.2) (J k23.2)))) (O (O (O (J k24.2) (J k25.2)) (O (J k26.2) (J k27.2))) (O (O (J k28.2) (J k29.2)) (O (J k30.2) (J k31.2))))
private theorem bS2_ok : BankOK bankPack 4 32 bS2 := O (O (O (O (J k32.2) (J k33.2)) (O (J k34.2) (J k35.2))) (O (O (J k36.2) (J k37.2)) (O (J k38.2) (J k39.2)))) (O (O (O (J k40.2) (J k41.2)) (O (J k42.2) (J k43.2))) (O (O (J k44.2) (J k45.2)) (O (J k46.2) (J k47.2))))
private theorem bS3_ok : BankOK bankPack 4 48 bS3 := O (O (O (O (J k48.2) (J k49.2)) (O (J k50.2) (J k51.2))) (O (O (J k52.2) (J k53.2)) (O (J k54.2) (J k55.2)))) (O (O (O (J k56.2) (J k57.2)) (O (J k58.2) (J k59.2))) (O (O (J k60.2) (J k61.2)) (O (J k62.2) (J k63.2))))
private theorem bS4_ok : BankOK bankPack 4 64 bS4 := O (O (O (O (J k64.2) (J k65.2)) (O (J k66.2) (J k67.2))) (O (O (J k68.2) (J k69.2)) (O (J k70.2) (J k71.2)))) (O (O (O (J k72.2) (J k73.2)) (O (J k74.2) (J k75.2))) (O (O (J k76.2) (J k77.2)) (O (J k78.2) (J k79.2))))
private theorem bS5_ok : BankOK bankPack 4 80 bS5 := O (O (O (O (J k80.2) (J k81.2)) (O (J k82.2) (J k83.2))) (O (O (J k84.2) (J k85.2)) (O (J k86.2) (J k87.2)))) (O (O (O (J k88.2) (J k89.2)) (O (J k90.2) (J k91.2))) (O (O (J k92.2) (J k93.2)) (O (J k94.2) (J k95.2))))
private theorem bS6_ok : BankOK bankPack 4 96 bS6 := O (O (O (O (J k96.2) (J k97.2)) (O (J k98.2) (J k99.2))) (O (O (J k100.2) (J k101.2)) (O (J k102.2) (J k103.2)))) (O (O (O (J k104.2) (J k105.2)) (O (J k106.2) (J k107.2))) (O (O (J k108.2) (J k109.2)) (O (J k110.2) (J k111.2))))
private theorem bS7_ok : BankOK bankPack 4 112 bS7 := O (O (O (O (J k112.2) (J k113.2)) (O (J k114.2) (J k115.2))) (O (O (J k116.2) (J k117.2)) (O (J k118.2) (J k119.2)))) (O (O (O (J k120.2) (J k121.2)) (O (J k122.2) (J k123.2))) (O (O (J k124.2) (J k125.2)) (O (J k126.2) (J k127.2))))
private theorem bS8_ok : BankOK bankPack 4 128 bS8 := O (O (O (O (J k128.2) (J k129.2)) (O (J k130.2) (J k131.2))) (O (O (J k132.2) (J k133.2)) (O (J k134.2) (J k135.2)))) (O (O (O (J k136.2) (J k137.2)) (O (J k138.2) (J k139.2))) (O (O (J k140.2) (J k141.2)) (O (J k142.2) (J k143.2))))
private theorem bS9_ok : BankOK bankPack 4 144 bS9 := O (O (O (O (J k144.2) (J k145.2)) (O (J k146.2) (J k147.2))) (O (O (J k148.2) (J k149.2)) (O (J k150.2) (J k151.2)))) (O (O (O (J k152.2) (J k153.2)) (O (J k154.2) (J k155.2))) (O (O (J k156.2) (J k157.2)) (O (J k158.2) (J k159.2))))
private theorem bS10_ok : BankOK bankPack 4 160 bS10 := O (O (O (O (J k160.2) (J k161.2)) (O (J k162.2) (J k163.2))) (O (O (J k164.2) (J k165.2)) (O (J k166.2) (J k167.2)))) (O (O (O (J k168.2) (J k169.2)) (O (J k170.2) (J k171.2))) (O (O (J k172.2) (J k173.2)) (O (J k174.2) (J k175.2))))
private theorem bS11_ok : BankOK bankPack 4 176 bS11 := O (O (O (O (J k176.2) (J k177.2)) (O (J k178.2) (J k179.2))) (O (O (J k180.2) (J k181.2)) (O (J k182.2) (J k183.2)))) (O (O (O (J k184.2) (J k185.2)) (O (J k186.2) (J k187.2))) (O (O (J k188.2) (J k189.2)) (O (J k190.2) (J k191.2))))
private theorem bS12_ok : BankOK bankPack 4 192 bS12 := O (O (O (O (J k192.2) (J k193.2)) (O (J k194.2) (J k195.2))) (O (O (J k196.2) (J k197.2)) (O (J k198.2) (J k199.2)))) (O (O (O (J k200.2) (J k201.2)) (O (J k202.2) (J k203.2))) (O (O (J k204.2) (J k205.2)) (O (J k206.2) (J k207.2))))
private theorem bS13_ok : BankOK bankPack 4 208 bS13 := O (O (O (O (J k208.2) (J k209.2)) (O (J k210.2) (J k211.2))) (O (O (J k212.2) (J k213.2)) (O (J k214.2) (J k215.2)))) (O (O (O (J k216.2) (J k217.2)) (O (J k218.2) (J k219.2))) (O (O (J k220.2) (J k221.2)) (O (J k222.2) (J k223.2))))
private theorem bS14_ok : BankOK bankPack 4 224 bS14 := O (O (O (O (J k224.2) (J k225.2)) (O (J k226.2) (J k227.2))) (O (O (J k228.2) (J k229.2)) (O (J k230.2) (J k231.2)))) (O (O (O (J k232.2) (J k233.2)) (O (J k234.2) (J k235.2))) (O (O (J k236.2) (J k237.2)) (O (J k238.2) (J k239.2))))
private theorem bS15_ok : BankOK bankPack 4 240 bS15 := O (O (O (O (J k240.2) (J k241.2)) (O (J k242.2) (J k243.2))) (O (O (J k244.2) (J k245.2)) (O (J k246.2) (J k247.2)))) (O (O (O (J k248.2) (J k249.2)) (O (J k250.2) (J k251.2))) (O (O (J k252.2) (J k253.2)) (O (J k254.2) (J k255.2))))
private theorem bS16_ok : BankOK bankPack 4 256 bS16 := O (O (O (O (J k256.2) (J k257.2)) (O (J k258.2) (J k259.2))) (O (O (J k260.2) (J k261.2)) (O (J k262.2) (J k263.2)))) (O (O (O (J k264.2) (J k265.2)) (O (J k266.2) (J k267.2))) (O (O (J k268.2) (J k269.2)) (O (J k270.2) (J k271.2))))
private theorem bS17_ok : BankOK bankPack 4 272 bS17 := O (O (O (O (J k272.2) (J k273.2)) (O (J k274.2) (J k275.2))) (O (O (J k276.2) (J k277.2)) (O (J k278.2) (J k279.2)))) (O (O (O (J k280.2) (J k281.2)) (O (J k282.2) (J k283.2))) (O (O (J k284.2) (J k285.2)) (O (J k286.2) (J k287.2))))
private theorem bS18_ok : BankOK bankPack 4 288 bS18 := O (O (O (O (J k288.2) (J k289.2)) (O (J k290.2) (J k291.2))) (O (O (J k292.2) (J k293.2)) (O (J k294.2) (J k295.2)))) (O (O (O (J k296.2) (J k297.2)) (O (J k298.2) (J k299.2))) (O (O (J k300.2) (J k301.2)) (O (J k302.2) (J k303.2))))
private theorem bS19_ok : BankOK bankPack 4 304 bS19 := O (O (O (O (J k304.2) (J k305.2)) (O (J k306.2) (J k307.2))) (O (O (J k308.2) (J k309.2)) (O (J k310.2) (J k311.2)))) (O (O (O (J k312.2) (J k313.2)) (O (J k314.2) (J k315.2))) (O (O (J k316.2) (J k317.2)) (O (J k318.2) (J k319.2))))
private theorem bS20_ok : BankOK bankPack 4 320 bS20 := O (O (O (O (J k320.2) (J k321.2)) (O (J k322.2) (J k323.2))) (O (O (J k324.2) (J k325.2)) (O (J k326.2) (J k327.2)))) (O (O (O (J k328.2) (J k329.2)) (O (J k330.2) (J k331.2))) (O (O (J k332.2) (J k333.2)) (O (J k334.2) (J k335.2))))
private theorem bS21_ok : BankOK bankPack 4 336 bS21 := O (O (O (O (J k336.2) (J k337.2)) (O (J k338.2) (J k339.2))) (O (O (J k340.2) (J k341.2)) (O (J k342.2) (J k343.2)))) (O (O (O (J k344.2) (J k345.2)) (O (J k346.2) (J k347.2))) (O (O (J k348.2) (J k349.2)) (O (J k350.2) (J k351.2))))
private theorem bS22_ok : BankOK bankPack 4 352 bS22 := O (O (O (O (J k352.2) (J k353.2)) (O (J k354.2) (J k355.2))) (O (O (J k356.2) (J k357.2)) (O (J k358.2) (J k359.2)))) (O (O (O (J k360.2) (J k361.2)) (O (J k362.2) (J k363.2))) (O (O (J k364.2) (J k365.2)) (O (J k366.2) (J k367.2))))
private theorem bS23_ok : BankOK bankPack 4 368 bS23 := O (O (O (O (J k368.2) (J k369.2)) (O (J k370.2) (J k371.2))) (O (O (J k372.2) (J k373.2)) (O (J k374.2) (J k375.2)))) (O (O (O (J k376.2) (J k377.2)) (O (J k378.2) (J k379.2))) (O (O (J k380.2) (J k381.2)) (O (J k382.2) (J k383.2))))
private theorem bS24_ok : BankOK bankPack 4 384 bS24 := O (O (O (O (J k384.2) (J k385.2)) (O (J k386.2) (J k387.2))) (O (O (J k388.2) (J k389.2)) (O (J k390.2) (J k391.2)))) (O (O (O (J k392.2) (J k393.2)) (O (J k394.2) (J k395.2))) (O (O (J k396.2) (J k397.2)) (O (J k398.2) (J k399.2))))
private theorem bS25_ok : BankOK bankPack 4 400 bS25 := O (O (O (O (J k400.2) (J k401.2)) (O (J k402.2) (J k403.2))) (O (O (J k404.2) (J k405.2)) (O (J k406.2) (J k407.2)))) (O (O (O (J k408.2) (J k409.2)) (O (J k410.2) (J k411.2))) (O (O (J k412.2) (J k413.2)) (O (J k414.2) (J k415.2))))
private theorem bS26_ok : BankOK bankPack 4 416 bS26 := O (O (O (O (J k416.2) (J k417.2)) (O (J k418.2) (J k419.2))) (O (O (J k420.2) (J k421.2)) (O (J k422.2) (J k423.2)))) (O (O (O (J k424.2) (J k425.2)) (O (J k426.2) (J k427.2))) (O (O (J k428.2) (J k429.2)) (O (J k430.2) (J k431.2))))
private theorem bS27_ok : BankOK bankPack 4 432 bS27 := O (O (O (O (J k432.2) (J k433.2)) (O (J k434.2) (J k435.2))) (O (O (J k436.2) (J k437.2)) (O (J k438.2) (J k439.2)))) (O (O (O (J k440.2) (J k441.2)) (O (J k442.2) (J k443.2))) (O (O (J k444.2) (J k445.2)) (O (J k446.2) (J k447.2))))
private theorem bS28_ok : BankOK bankPack 4 448 bS28 := O (O (O (O (J k448.2) (J k449.2)) (O (J k450.2) (J k451.2))) (O (O (J k452.2) (J k453.2)) (O (J k454.2) (J k455.2)))) (O (O (O (J k456.2) (J k457.2)) (O (J k458.2) (J k459.2))) (O (O (J k460.2) (J k461.2)) (O (J k462.2) (J k463.2))))
private theorem bS29_ok : BankOK bankPack 4 464 bS29 := O (O (O (O (J k464.2) (J k465.2)) (O (J k466.2) (J k467.2))) (O (O (J k468.2) (J k469.2)) (O (J k470.2) (J k471.2)))) (O (O (O (J k472.2) (J k473.2)) (O (J k474.2) (J k475.2))) (O (O (J k476.2) (J k477.2)) (O (J k478.2) (J k479.2))))
private theorem bS30_ok : BankOK bankPack 4 480 bS30 := O (O (O (O (J k480.2) (J k481.2)) (O (J k482.2) (J k483.2))) (O (O (J k484.2) (J k485.2)) (O (J k486.2) (J k487.2)))) (O (O (O (J k488.2) (J k489.2)) (O (J k490.2) (J k491.2))) (O (O (J k492.2) (J k493.2)) (O (J k494.2) (J k495.2))))
private theorem bS31_ok : BankOK bankPack 4 496 bS31 := O (O (O (O (J k496.2) (J k497.2)) (O (J k498.2) (J k499.2))) (O (O (J k500.2) (J k501.2)) (O (J k502.2) (J k503.2)))) (O (O (O (J k504.2) (J k505.2)) (O (J k506.2) (J k507.2))) (O (O (J k508.2) (J k509.2)) (O (J k510.2) (J k511.2))))
private theorem bS32_ok : BankOK bankPack 4 512 bS32 := O (O (O (O (J k512.2) (J k513.2)) (O (J k514.2) (J k515.2))) (O (O (J k516.2) (J k517.2)) (O (J k518.2) (J k519.2)))) (O (O (O (J k520.2) (J k521.2)) (O (J k522.2) (J k523.2))) (O (O (J k524.2) (J k525.2)) (O (J k526.2) (J k527.2))))
private theorem bS33_ok : BankOK bankPack 4 528 bS33 := O (O (O (O (J k528.2) (J k529.2)) (O (J k530.2) (J k531.2))) (O (O (J k532.2) (J k533.2)) (O (J k534.2) (J k535.2)))) (O (O (O (J k536.2) (J k537.2)) (O (J k538.2) (J k539.2))) (O (O (J k540.2) (J k541.2)) (O (J k542.2) (J k543.2))))
private theorem bS34_ok : BankOK bankPack 4 544 bS34 := O (O (O (O (J k544.2) (J k545.2)) (O (J k546.2) (J k547.2))) (O (O (J k548.2) (J k549.2)) (O (J k550.2) (J k551.2)))) (O (O (O (J k552.2) (J k553.2)) (O (J k554.2) (J k555.2))) (O (O (J k556.2) (J k557.2)) (O (J k558.2) (J k559.2))))
private theorem bS35_ok : BankOK bankPack 4 560 bS35 := O (O (O (O (J k560.2) (J k561.2)) (O (J k562.2) (J k563.2))) (O (O (J k564.2) (J k565.2)) (O (J k566.2) (J k567.2)))) (O (O (O (J k568.2) (J k569.2)) (O (J k570.2) (J k571.2))) (O (O (J k572.2) (J k573.2)) (O (J k574.2) (J k575.2))))
private theorem bS36_ok : BankOK bankPack 4 576 bS36 := O (O (O (O (J k576.2) (J k577.2)) (O (J k578.2) (J k579.2))) (O (O (J k580.2) (J k581.2)) (O (J k582.2) (J k583.2)))) (O (O (O (J k584.2) (J k585.2)) (O (J k586.2) (J k587.2))) (O (O (J k588.2) (J k589.2)) (O (J k590.2) (J k591.2))))
private theorem bS37_ok : BankOK bankPack 4 592 bS37 := O (O (O (O (J k592.2) (J k593.2)) (O (J k594.2) (J k595.2))) (O (O (J k596.2) (J k597.2)) (O (J k598.2) (J k599.2)))) (O (O (O (J k600.2) (J k601.2)) (O (J k602.2) (J k603.2))) (O (O (J k604.2) (J k605.2)) (O (J k606.2) (J k607.2))))
private theorem bS38_ok : BankOK bankPack 4 608 bS38 := O (O (O (O (J k608.2) (J k609.2)) (O (J k610.2) (J k611.2))) (O (O (J k612.2) (J k613.2)) (O (J k614.2) (J k615.2)))) (O (O (O (J k616.2) (J k617.2)) (O (J k618.2) (J k619.2))) (O (O (J k620.2) (J k621.2)) (O (J k622.2) (J k623.2))))
private theorem bS39_ok : BankOK bankPack 4 624 bS39 := O (O (O (O (J k624.2) (J k625.2)) (O (J k626.2) (J k627.2))) (O (O (J k628.2) (J k629.2)) (O (J k630.2) (J k631.2)))) (O (O (O (J k632.2) (J k633.2)) (O (J k634.2) (J k635.2))) (O (O (J k636.2) (J k637.2)) (O (J k638.2) (J k639.2))))
private theorem bS40_ok : BankOK bankPack 4 640 bS40 := O (O (O (O (J k640.2) (J k641.2)) (O (J k642.2) (J k643.2))) (O (O (J k644.2) (J k645.2)) (O (J k646.2) (J k647.2)))) (O (O (O (J k648.2) (J k649.2)) (O (J k650.2) (J k651.2))) (O (O (J k652.2) (J k653.2)) (O (J k654.2) (J k655.2))))
private theorem bS41_ok : BankOK bankPack 4 656 bS41 := O (O (O (O (J k656.2) (J k657.2)) (O (J k658.2) (J k659.2))) (O (O (J k660.2) (J k661.2)) (O (J k662.2) (J k663.2)))) (O (O (O (J k664.2) (J k665.2)) (O (J k666.2) (J k667.2))) (O (O (J k668.2) (J k669.2)) (O (J k670.2) (J k671.2))))
private theorem bS42_ok : BankOK bankPack 4 672 bS42 := O (O (O (O (J k672.2) (J k673.2)) (O (J k674.2) (J k675.2))) (O (O (J k676.2) (J k677.2)) (O (J k678.2) (J k679.2)))) (O (O (O (J k680.2) (J k681.2)) (O (J k682.2) (J k683.2))) (O (O (J k684.2) (J k685.2)) (O (J k686.2) (J k687.2))))
private theorem bS43_ok : BankOK bankPack 4 688 bS43 := O (O (O (O (J k688.2) (J k689.2)) (O (J k690.2) (J k691.2))) (O (O (J k692.2) (J k693.2)) (O (J k694.2) (J k695.2)))) (O (O (O (J k696.2) (J k697.2)) (O (J k698.2) (J k699.2))) (O (O (J k700.2) (J k701.2)) (O (J k702.2) (J k703.2))))
private theorem bS44_ok : BankOK bankPack 4 704 bS44 := O (O (O (O (J k704.2) (J k705.2)) (O (J k706.2) (J k707.2))) (O (O (J k708.2) (J k709.2)) (O (J k710.2) (J k711.2)))) (O (O (O (J k712.2) (J k713.2)) (O (J k714.2) (J k715.2))) (O (O (J k716.2) (J k717.2)) (O (J k718.2) (J k719.2))))
private theorem bS45_ok : BankOK bankPack 4 720 bS45 := O (O (O (O (J k720.2) (J k721.2)) (O (J k722.2) (J k723.2))) (O (O (J k724.2) (J k725.2)) (O (J k726.2) (J k727.2)))) (O (O (O (J k728.2) (J k729.2)) (O (J k730.2) (J k731.2))) (O (O (J k732.2) (J k733.2)) (O (J k734.2) (J k735.2))))
private theorem bS46_ok : BankOK bankPack 4 736 bS46 := O (O (O (O (J k736.2) (J k737.2)) (O (J k738.2) (J k739.2))) (O (O (J k740.2) (J k741.2)) (O (J k742.2) (J k743.2)))) (O (O (O (J k744.2) (J k745.2)) (O (J k746.2) (J k747.2))) (O (O (J k748.2) (J k749.2)) (O (J k750.2) (J k751.2))))
private theorem bS47_ok : BankOK bankPack 4 752 bS47 := O (O (O (O (J k752.2) (J k753.2)) (O (J k754.2) (J k755.2))) (O (O (J k756.2) (J k757.2)) (O (J k758.2) (J k759.2)))) (O (O (O (J k760.2) (J k761.2)) (O (J k762.2) (J k763.2))) (O (O (J k764.2) (J k765.2)) (O (J k766.2) (J k767.2))))
private theorem bS48_ok : BankOK bankPack 4 768 bS48 := O (O (O (O (J k768.2) (J k769.2)) (O (J k770.2) (J k771.2))) (O (O (J k772.2) (J k773.2)) (O (J k774.2) (J k775.2)))) (O (O (O (J k776.2) (J k777.2)) (O (J k778.2) (J k779.2))) (O (O (J k780.2) (J k781.2)) (O (J k782.2) (J k783.2))))
private theorem bS49_ok : BankOK bankPack 4 784 bS49 := O (O (O (O (J k784.2) (J k785.2)) (O (J k786.2) (J k787.2))) (O (O (J k788.2) (J k789.2)) (O (J k790.2) (J k791.2)))) (O (O (O (J k792.2) (J k793.2)) (O (J k794.2) (J k795.2))) (O (O (J k796.2) (J k797.2)) (O (J k798.2) (J k799.2))))
private theorem bS50_ok : BankOK bankPack 4 800 bS50 := O (O (O (O (J k800.2) (J k801.2)) (O (J k802.2) (J k803.2))) (O (O (J k804.2) (J k805.2)) (O (J k806.2) (J k807.2)))) (O (O (O (J k808.2) (J k809.2)) (O (J k810.2) (J k811.2))) (O (O (J k812.2) (J k813.2)) (O (J k814.2) (J k815.2))))
private theorem bS51_ok : BankOK bankPack 4 816 bS51 := O (O (O (O (J k816.2) (J k817.2)) (O (J k818.2) (J k819.2))) (O (O (J k820.2) (J k821.2)) (O (J k822.2) (J k823.2)))) (O (O (O (J k824.2) (J k825.2)) (O (J k826.2) (J k827.2))) (O (O (J k828.2) (J k829.2)) (O (J k830.2) (J k831.2))))
private theorem bS52_ok : BankOK bankPack 4 832 bS52 := O (O (O (O (J k832.2) (J k833.2)) (O (J k834.2) (J k835.2))) (O (O (J k836.2) (J k837.2)) (O (J k838.2) (J k839.2)))) (O (O (O (J k840.2) (J k841.2)) (O (J k842.2) (J k843.2))) (O (O (J k844.2) (J k845.2)) (O (J k846.2) (J k847.2))))
private theorem bS53_ok : BankOK bankPack 4 848 bS53 := O (O (O (O (J k848.2) (J k849.2)) (O (J k850.2) (J k851.2))) (O (O (J k852.2) (J k853.2)) (O (J k854.2) (J k855.2)))) (O (O (O (J k856.2) (J k857.2)) (O (J k858.2) (J k859.2))) (O (O (J k860.2) (J k861.2)) (O (J k862.2) (J k863.2))))
private theorem bS54_ok : BankOK bankPack 4 864 bS54 := O (O (O (O (J k864.2) (J k865.2)) (O (J k866.2) (J k867.2))) (O (O (J k868.2) (J k869.2)) (O (J k870.2) (J k871.2)))) (O (O (O (J k872.2) (J k873.2)) (O (J k874.2) (J k875.2))) (O (O (J k876.2) (J k877.2)) (O (J k878.2) (J k879.2))))
private theorem bS55_ok : BankOK bankPack 4 880 bS55 := O (O (O (O (J k880.2) (J k881.2)) (O (J k882.2) (J k883.2))) (O (O (J k884.2) (J k885.2)) (O (J k886.2) (J k887.2)))) (O (O (O (J k888.2) (J k889.2)) (O (J k890.2) (J k891.2))) (O (O (J k892.2) (J k893.2)) (O (J k894.2) (J k895.2))))
private theorem bS56_ok : BankOK bankPack 4 896 bS56 := O (O (O (O (J k896.2) (J k897.2)) (O (J k898.2) (J k899.2))) (O (O (J k900.2) (J k901.2)) (O (J k902.2) (J k903.2)))) (O (O (O (J k904.2) (J k905.2)) (O (J k906.2) (J k907.2))) (O (O (J k908.2) (J k909.2)) (O (J k910.2) (J k911.2))))
private theorem bS57_ok : BankOK bankPack 4 912 bS57 := O (O (O (O (J k912.2) (J k913.2)) (O (J k914.2) (J k915.2))) (O (O (J k916.2) (J k917.2)) (O (J k918.2) (J k919.2)))) (O (O (O (J k920.2) (J k921.2)) (O (J k922.2) (J k923.2))) (O (O (J k924.2) (J k925.2)) (O (J k926.2) (J k927.2))))
private theorem bS58_ok : BankOK bankPack 4 928 bS58 := O (O (O (O (J k928.2) (J k929.2)) (O (J k930.2) (J k931.2))) (O (O (J k932.2) (J k933.2)) (O (J k934.2) (J k935.2)))) (O (O (O (J k936.2) (J k937.2)) (O (J k938.2) (J k939.2))) (O (O (J k940.2) (J k941.2)) (O (J k942.2) (J k943.2))))
private theorem bS59_ok : BankOK bankPack 4 944 bS59 := O (O (O (O (J k944.2) (J k945.2)) (O (J k946.2) (J k947.2))) (O (O (J k948.2) (J k949.2)) (O (J k950.2) (J k951.2)))) (O (O (O (J k952.2) (J k953.2)) (O (J k954.2) (J k955.2))) (O (O (J k956.2) (J k957.2)) (O (J k958.2) (J k959.2))))
private theorem bS60_ok : BankOK bankPack 4 960 bS60 := O (O (O (O (J k960.2) (J k961.2)) (O (J k962.2) (J k963.2))) (O (O (J k964.2) (J k965.2)) (O (J k966.2) (J k967.2)))) (O (O (O (J k968.2) (J k969.2)) (O (J k970.2) (J k971.2))) (O (O (J k972.2) (J k973.2)) (O (J k974.2) (J k975.2))))
private theorem bS61_ok : BankOK bankPack 4 976 bS61 := O (O (O (O (J k976.2) (J k977.2)) (O (J k978.2) (J k979.2))) (O (O (J k980.2) (J k981.2)) (O (J k982.2) (J k983.2)))) (O (O (O (J k984.2) (J k985.2)) (O (J k986.2) (J k987.2))) (O (O (J k988.2) (J k989.2)) (O (J k990.2) (J k991.2))))
private theorem bS62_ok : BankOK bankPack 4 992 bS62 := O (O (O (O (J k992.2) (J k993.2)) (O (J k994.2) (J k995.2))) (O (O (J k996.2) (J k997.2)) (O (J k998.2) (J k999.2)))) (O (O (O (J k1000.2) (J k1001.2)) (O (J k1002.2) (J k1003.2))) (O (O (J k1004.2) (J k1005.2)) (O (J k1006.2) (J k1007.2))))
private theorem bS63_ok : BankOK bankPack 4 1008 bS63 := O (O (O (O (J k1008.2) (J k1009.2)) (O (J k1010.2) (J k1011.2))) (O (O (J k1012.2) (J k1013.2)) (O (J k1014.2) (J k1015.2)))) (O (O (O (J k1016.2) (J k1017.2)) (O (J k1018.2) (J k1019.2))) (O (O (J k1020.2) (J k1021.2)) (O (J k1022.2) (Kz))))
private theorem bM0_ok : BankOK bankPack 8 0 bM0 := O (O (O (O (bS0_ok) (bS1_ok)) (O (bS2_ok) (bS3_ok))) (O (O (bS4_ok) (bS5_ok)) (O (bS6_ok) (bS7_ok)))) (O (O (O (bS8_ok) (bS9_ok)) (O (bS10_ok) (bS11_ok))) (O (O (bS12_ok) (bS13_ok)) (O (bS14_ok) (bS15_ok))))
private theorem bM1_ok : BankOK bankPack 8 256 bM1 := O (O (O (O (bS16_ok) (bS17_ok)) (O (bS18_ok) (bS19_ok))) (O (O (bS20_ok) (bS21_ok)) (O (bS22_ok) (bS23_ok)))) (O (O (O (bS24_ok) (bS25_ok)) (O (bS26_ok) (bS27_ok))) (O (O (bS28_ok) (bS29_ok)) (O (bS30_ok) (bS31_ok))))
private theorem bM2_ok : BankOK bankPack 8 512 bM2 := O (O (O (O (bS32_ok) (bS33_ok)) (O (bS34_ok) (bS35_ok))) (O (O (bS36_ok) (bS37_ok)) (O (bS38_ok) (bS39_ok)))) (O (O (O (bS40_ok) (bS41_ok)) (O (bS42_ok) (bS43_ok))) (O (O (bS44_ok) (bS45_ok)) (O (bS46_ok) (bS47_ok))))
private theorem bM3_ok : BankOK bankPack 8 768 bM3 := O (O (O (O (bS48_ok) (bS49_ok)) (O (bS50_ok) (bS51_ok))) (O (O (bS52_ok) (bS53_ok)) (O (bS54_ok) (bS55_ok)))) (O (O (O (bS56_ok) (bS57_ok)) (O (bS58_ok) (bS59_ok))) (O (O (bS60_ok) (bS61_ok)) (O (bS62_ok) (bS63_ok))))
theorem bankTree_ok_struct : BankOK bankPack dBank 0 bankTree := O (O (bM0_ok) (bM1_ok)) (O (bM2_ok) (bM3_ok))

noncomputable def expRow (u : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight (assembleExpTree u dBank 0 bankTree) (Nat.mul 24 o0))
    (Nat.sub (Nat.shiftLeft 1 (Nat.mul 24 n1)) 1)

theorem expRow_eq_packed (u r : ℕ) (hu : u < unitSlots.length)
    (hslot : unitSlots.getD u 0 = r) (hr : r < 24) :
    expRow u = packed 24 n1 (fun i => count 24 B0 logBin 1 r (origin + i)) := by
  unfold expRow
  rw [expRow_eq_slotAt_gen bankTree_ok_struct bankPack_extractRow slotAt_lt u hu, hslot]
  apply same_pack; intro i hi
  unfold slotAt
  rw [ite_eq_left hr]
  have hsum : 256 * tLo + (o0 + i) = origin + i := by dsimp only [tLo, o0, origin]; omega
  rw [hsum]
  have hlo2 : 1 < edge (origin + i) := by
    have hsp := histTile_spec (t := (origin + i) / 256) (by dsimp only [tLo, origin]; omega) (by dsimp only [tEnd, origin, n1] at hi ⊢; omega)
    have h := (hsp.2.2.2.1 ((origin + i) % 256) (Nat.mod_lt _ (by decide))).1
    rw [Nat.div_add_mod] at h; omega
  exact cell_row_of_edges logBin 24 B0 r (origin + i) (edge (origin + i)) (edge (origin + i + 1)) hr hlo2
    (fun m hm => hist_cutoff (by dsimp only [tLo, origin]; omega) (by dsimp only [tEnd, origin, n1] at hi ⊢; omega) hm)
    (fun m hm => hist_cutoff (by dsimp only [tLo, origin]; omega) (by dsimp only [tEnd, origin, n1] at hi ⊢; omega) hm)

/-! ### Analytic scalar guard (`sp k < capVal` deduced directly from `A27AHist16.scalar_cap`) -/

abbrev capVal : ℕ := 7 * A27AHist16.capVal

private theorem logBin_div_mult (n : ℕ) : logBin n / 16 = A27AScale16Edges.logBin n := by
  unfold logBin A27AScale16Edges.logBin
  have h2 : (1048576 : ℝ) * Real.log (n : ℝ) = 16 * (65536 * Real.log (n : ℝ)) := by ring
  rw [h2]
  by_cases hx : 0 ≤ (65536 : ℝ) * Real.log (n : ℝ)
  · set a := ⌊(65536 : ℝ) * Real.log (n : ℝ)⌋₊
    have hlo : (16 * a : ℕ) ≤ ⌊16 * ((65536 : ℝ) * Real.log (n : ℝ))⌋₊ := by
      rw [Nat.le_floor_iff (by linarith)]
      have ha := Nat.floor_le hx
      push_cast; linarith
    have hhi : ⌊16 * ((65536 : ℝ) * Real.log (n : ℝ))⌋₊ < 16 * a + 16 := by
      rw [Nat.floor_lt (by linarith)]
      have ha := Nat.lt_floor_add_one ((65536 : ℝ) * Real.log (n : ℝ))
      push_cast; linarith
    omega
  · have hx' := not_le.mp hx
    rw [Nat.floor_of_nonpos (le_of_lt hx'), Nat.floor_of_nonpos (by linarith)]

theorem scalar_cap : ∀ k, 1 ≤ k → k ≤ 7 → ∀ i < len k,
    (sp B0 (fun m => logBin m - origin) k).coeff i < capVal := by
  intro k hk1 hk7 i hi
  let fCur : ℕ → ℕ := fun m => logBin m - origin
  let f16 : ℕ → ℕ := fun m => A27AScale16Edges.logBin m - A27AHist16.origin
  have hf_div : ∀ a : A27AAtomTuples.Atom B0, fCur (A27AAtomTuples.value a) / 16 = f16 (A27AAtomTuples.value a) := fun a => by
    dsimp only [fCur, f16, origin, A27AHist16.origin]
    have hd := logBin_div_mult (A27AAtomTuples.value a)
    have hge := atom_ge_origin a
    dsimp only [origin] at hge
    omega
  have hidx_bounds : ∀ t : Fin k → A27AAtomTuples.Atom B0,
      16 * A27AAtomTuples.index f16 t ≤ A27AAtomTuples.index fCur t ∧
      A27AAtomTuples.index fCur t ≤ 16 * A27AAtomTuples.index f16 t + 15 * k := fun t => by
    unfold A27AAtomTuples.index
    have hlo : ∑ r : Fin k, 16 * f16 (A27AAtomTuples.value (t r)) ≤ ∑ r : Fin k, fCur (A27AAtomTuples.value (t r)) :=
      Finset.sum_le_sum fun r _ => by have := hf_div (t r); omega
    have hhi : ∑ r : Fin k, fCur (A27AAtomTuples.value (t r)) ≤ ∑ r : Fin k, (16 * f16 (A27AAtomTuples.value (t r)) + 15) :=
      Finset.sum_le_sum fun r _ => by have := hf_div (t r); omega
    rw [← Finset.mul_sum] at hlo
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.mul_comm k 15] at hhi
    exact ⟨hlo, hhi⟩
  let S : Finset ℕ := Finset.Icc (i / 16 - 6) (i / 16)
  have hS_ne : S.Nonempty := ⟨i / 16, Finset.mem_Icc.mpr ⟨Nat.sub_le _ _, le_rfl⟩⟩
  have hS_card : S.card ≤ 7 := by
    dsimp only [S]; rw [Nat.card_Icc]; omega
  have hlen16 : i / 16 < A27AHist16.len k := by
    interval_cases k <;> (simp only [len, A27AHist16.len] at hi ⊢; omega)
  have hle_sum : (sp B0 fCur k).coeff i ≤ ∑ u ∈ S, (sp B0 f16 k).coeff u := by
    simp only [sp_coeff, A27ABinTransfer.count_tuples, Nat.mod_one, and_true]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum; intro t _
    by_cases hhit : A27AAtomTuples.index fCur t = i
    · have hb := hidx_bounds t
      have hmem : A27AAtomTuples.index f16 t ∈ S := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      rw [ite_eq_left hhit, Finset.sum_eq_single (A27AAtomTuples.index f16 t)]
      · simp
      · intro u _ hne; exact ite_eq_right (Ne.symm hne)
      · intro hnot; exact absurd hmem hnot
    · rw [ite_eq_right hhit]; exact Nat.zero_le _
  have hlt_each : ∀ u ∈ S, (sp B0 f16 k).coeff u < A27AHist16.capVal := fun u hu => by
    have hu_le : u ≤ i / 16 := (Finset.mem_Icc.mp hu).2
    exact A27AHist16.scalar_cap k hk1 hk7 u (lt_of_le_of_lt hu_le hlen16)
  have hsum_lt : ∑ u ∈ S, (sp B0 f16 k).coeff u < ∑ _u ∈ S, A27AHist16.capVal :=
    Finset.sum_lt_sum_of_nonempty hS_ne hlt_each
  rw [Finset.sum_const, smul_eq_mul] at hsum_lt
  have hcap_le : S.card * A27AHist16.capVal ≤ capVal :=
    Nat.mul_le_mul_right _ hS_card
  exact lt_of_le_of_lt hle_sum (lt_of_lt_of_le hsum_lt hcap_le)

end
end A27AHist20

namespace A27AHist20
open Finset A27AWords A27ALanes A27ACompact A27ACompare A27AStride4 A27AFourier A27ABinTransfer A27ACountPoly
open A27AHistSwap A27AHistTile A27AEdgeTable A27AShortBridge A27ACenter A27AIntegerNode A27AScale20Edges A27AModCommon

noncomputable section


def lenBits (k : ℕ) : ℕ := 24 * len k

theorem dec7_lenBits : Dec7 lenBits := by
  unfold Dec7 lenBits len; decide

abbrev bV (k : ℕ) : ℕ := ones 24 (len k) * 2 ^ 23
abbrev mW_ext : ℕ := A27AW96.mask96 ((len 2 + 3) / 4) 24
abbrev mR_ext : ℕ := Nat.sub (Nat.shiftLeft 1 (Nat.mul 24 (4 * (nodes + 1) + 8))) 1
def blkL (x i : ℕ) : ℕ := getLane (96 * nodes) (2 * i) x
def blkH (x i : ℕ) : ℕ := getLane (96 * nodes) (2 * i + 1) x

def extractLeafWin (mLow winMask b1 b2 b3 b4 b5 b6 b7 z1 z2 z3 z4 z5 z6 z7 : ℕ) : LeafWin :=
  extractLeafWinG (4 * start) origin (len 1) (len 2) (len 3) (len 4) (len 5) (len 6) (len 7)
    mLow winMask b1 b2 b3 b4 b5 b6 b7 z1 z2 z3 z4 z5 z6 z7

def finishLeafWin (m96 ones96 ramp96 : ℕ) (fMasks : List ℕ) (lw : LeafWin) : ℕ × ℕ :=
  finishLeafWinG nodes (4 * start) origin (len 2) (len 3) (len 4) (len 5) (len 6) (len 7)
    biasLoPack.1 biasHiPack.1 m96 ones96 ramp96 fMasks lw

def coordStep (b1 b2 b3 b4 b5 b6 b7 z1 z2 z3 z4 z5 z6 z7 : ℕ) : ℕ × ℕ :=
  coordStepG start nodes deg origin (len 1) (len 2) (len 3) (len 4) (len 5) (len 6) (len 7)
    biasLoPack.1 biasHiPack.1 b1 b2 b3 b4 b5 b6 b7 z1 z2 z3 z4 z5 z6 z7

theorem finishLeafWin_extract_cast {M96 mLow winMask m96 ones96 ramp96 : ℕ}
    {fMasks : List ℕ}
    (hM96 : M96 = 2 ^ (96 * nodes))
    (hmLow : mLow = A27AW96.mask96 ((len 2 + 3) / 4) 24)
    (hwinMask : winMask = Nat.sub (Nat.shiftLeft 1 (Nat.mul 24 (4 * (nodes + 1) + 8))) 1)
    (hm96 : m96 = A27AW96.mask96 (nodes + 1) 24)
    (hones96 : ones96 = ones 96 nodes)
    (hfMasks : fMasks = fastMasksAux 96 deg 1)
    (hramp96 : ramp96 = fastApply ones96 fMasks 0)
    (b1 b2 b3 b4 b5 b6 b7 z1 z2 z3 z4 z5 z6 z7 : ℕ) :
    let p := finishLeafWin m96 ones96 ramp96 fMasks (extractLeafWin mLow winMask b1 b2 b3 b4 b5 b6 b7 z1 z2 z3 z4 z5 z6 z7)
    let q := coordStep b1 b2 b3 b4 b5 b6 b7 z1 z2 z3 z4 z5 z6 z7
    ((p.1 : ℕ) : ZMod M96) = ((q.1 : ℕ) : ZMod M96) ∧
    ((p.2 : ℕ) : ZMod M96) = ((q.2 : ℕ) : ZMod M96) := by
  unfold finishLeafWin extractLeafWin coordStep coordStepG
  exact finishLeafWinG_extract_cast (r := 0) (st := start) (nd := nodes) (d := deg) (orig := origin)
    (l1 := len 1) (l2 := len 2) (l3 := len 3) (l4 := len 4) (l5 := len 5) (l6 := len 6) (l7 := len 7)
    (L := (len 2 + 3) / 4) (biasLo := biasLoPack.1) (biasHi := biasHiPack.1)
    (Nat.zero_le _) hM96 hmLow hwinMask hm96 hones96 hfMasks hramp96
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    b1 b2 b3 b4 b5 b6 b7 z1 z2 z3 z4 z5 z6 z7


theorem sum_count_le_sp {q sz k t : ℕ} (res : ℕ → ℕ)
    (hres_inj : ∀ a < sz, ∀ b < sz, res a = res b → a = b)
    (hres_lt : ∀ c < sz, res c < q) :
    ∑ c ∈ range sz, count q B0 logBin k (res c) (k * origin + t) ≤ (sp B0 (fun m => logBin m - origin) k).coeff t := by
  have h1 : ∑ c ∈ range sz, count q B0 logBin k (res c) (k * origin + t) =
      ∑ c ∈ range sz, count q B0 (fun m => logBin m - origin) k (res c) t :=
    Finset.sum_congr rfl fun c _ => (count_shift logBin atom_ge_origin).symm
  rw [h1, sp_coeff, count_tuples]; simp_rw [count_tuples]; rw [Finset.sum_comm]
  apply Finset.sum_le_sum; intro tup _
  by_cases hi : A27AAtomTuples.index (fun m => logBin m - origin) tup = t
  · simp only [hi, Nat.mod_one, true_and, ite_true]
    by_cases hex : ∃ c ∈ range sz, A27AAtomTuples.product tup % q = res c % q
    · obtain ⟨c0, hc0, heq⟩ := hex
      rw [Finset.sum_eq_single c0]
      · simp [heq]
      · intro c hc hne
        have hneq : A27AAtomTuples.product tup % q ≠ res c % q := by
          intro h2; have := heq.symm.trans h2
          rw [Nat.mod_eq_of_lt (hres_lt c0 (mem_range.mp hc0)), Nat.mod_eq_of_lt (hres_lt c (mem_range.mp hc))] at this
          exact hne (hres_inj c0 (mem_range.mp hc0) c (mem_range.mp hc) this).symm
        simp [hneq]
      · intro h; exact absurd hc0 h
    · push Not at hex; rw [Finset.sum_eq_zero fun c hc => by simp [hex c hc]]; exact Nat.zero_le 1
  · simp [hi]

theorem signed_sum_lt {q sz k t : ℕ} (hk1 : 1 ≤ k) (hk7 : k ≤ 7) (ht : t < len k)
    (res : ℕ → ℕ) (sgn : ℕ → ℤ)
    (hsgn : ∀ c < sz, |sgn c| ≤ 1)
    (hres_inj : ∀ a < sz, ∀ b < sz, res a = res b → a = b)
    (hres_lt : ∀ c < sz, res c < q) :
    |∑ c ∈ range sz, sgn c * (count q B0 logBin k (res c) (k * origin + t) : ℤ)| < (2 ^ 23 : ℤ) := by
  have h1 : |∑ c ∈ range sz, sgn c * (count q B0 logBin k (res c) (k * origin + t) : ℤ)| ≤
      ∑ c ∈ range sz, (count q B0 logBin k (res c) (k * origin + t) : ℤ) := by
    calc |∑ c ∈ range sz, sgn c * (count q B0 logBin k (res c) (k * origin + t) : ℤ)|
        ≤ ∑ c ∈ range sz, |sgn c * (count q B0 logBin k (res c) (k * origin + t) : ℤ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ c ∈ range sz, (count q B0 logBin k (res c) (k * origin + t) : ℤ) := by
          apply Finset.sum_le_sum; intro c hc
          have habs : |(count q B0 logBin k (res c) (k * origin + t) : ℤ)| = (count q B0 logBin k (res c) (k * origin + t) : ℤ) :=
            abs_of_nonneg (Nat.cast_nonneg _)
          rw [abs_mul, habs]
          have hsc := hsgn c (mem_range.mp hc)
          nlinarith [Nat.cast_nonneg (α := ℤ) (count q B0 logBin k (res c) (k * origin + t))]
  have h2 : ∑ c ∈ range sz, count q B0 logBin k (res c) (k * origin + t) < 2 ^ 23 :=
    (sum_count_le_sp res hres_inj hres_lt).trans_lt ((scalar_cap k hk1 hk7 t ht).trans (by decide))
  have h2z : (∑ c ∈ range sz, (count q B0 logBin k (res c) (k * origin + t) : ℤ)) < (2 ^ 23 : ℤ) := by exact_mod_cast h2
  linarith

theorem eval_sum_cast {q : ℕ} (G : GroupSpec q) (sgn : ℕ → ℤ) (k : ℕ) {M : ℕ} (hM : M = 2 ^ lenBits k) :
    ∑ c ∈ range G.size, (sgn c : ZMod M) *
      (((tp G B0 (fun m => logBin m - origin) k c).eval (2 ^ 24) : ℕ) : ZMod M) =
    ∑ t ∈ range (len k),
      ((∑ c ∈ range G.size, sgn c * (count q B0 logBin k (G.res c) (k * origin + t) : ℤ)) : ZMod M) *
        ((2 ^ 24 : ℕ) : ZMod M) ^ t := by
  have hM' : M = 2 ^ (24 * len k) := hM; subst hM'
  have h1 : ∀ c ∈ range G.size,
      (((tp G B0 (fun m => logBin m - origin) k c).eval (2 ^ 24) : ℕ) : ZMod (2 ^ (24 * len k))) =
      ∑ t ∈ range (len k), ((count q B0 logBin k (G.res c) (k * origin + t) : ℕ) : ZMod (2 ^ (24 * len k))) *
        ((2 ^ 24 : ℕ) : ZMod (2 ^ (24 * len k))) ^ t := fun c hc => by
    rw [eval_mod_pow_eq_sum]; apply Finset.sum_congr rfl; intro t _
    rw [tp_coeff G B0 _ k c t (mem_range.mp hc), count_shift logBin atom_ge_origin]
  rw [Finset.sum_congr rfl fun c hc => by rw [h1 c hc]]
  simp only [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro t _; apply Finset.sum_congr rfl; intro c _
  simp only [Int.cast_natCast]; ring

theorem hcov_k (k : ℕ) (hk1 : 1 ≤ k) (hk7 : k ≤ 7) (i : ℕ) (hi : i < nodes) :
    4 * (start + i) + 1 - k * origin ≤ len k ∨ k * (topBin - origin) < len k := by
  interval_cases k
  · exact Or.inr (by decide)
  all_goals exact Or.inl (by simp only [start, nodes, origin, len] at hi ⊢; omega)

theorem stride_step_M {q sz k m n nd M1 M96 z : ℕ}
    (hk : 1 ≤ k) (hb : blocks ≤ 7000000) (hrange : start + nd ≤ blocks)
    (hnodes : nd + 1 ≤ 7000000) (hdeg : nd ≤ 2 ^ deg)
    (hs : k ≤ 4 * start) (hn : n ≤ 25000000)
    (hM1 : M1 = 2 ^ m) (hm : m = 24 * n) (hM96 : M96 = 2 ^ (96 * nd))
    (res : ℕ → ℕ) (sgn : ℕ → ℤ)
    (hcov : ∀ i < nd, 4 * (start + i) + 1 - k * origin ≤ n ∨ k * (topBin - origin) < n)
    (hbd : ∀ t < n, |∑ c ∈ range sz, sgn c * (count q B0 logBin k (res c) (k * origin + t) : ℤ)| < (2 ^ 23 : ℤ))
    (hz : ((z : ℕ) : ZMod M1) =
      ∑ t ∈ range n, ((∑ c ∈ range sz, sgn c * (count q B0 logBin k (res c) (k * origin + t) : ℤ)) : ZMod M1) *
        ((2 ^ 24 : ℕ) : ZMod M1) ^ t) :
    ((A27AStride4Fast.stride4Let start nd deg (k * origin) k 0 n (md (24 * n) (Nat.add z (ones 24 n * 2 ^ 23))) : ℕ) : ZMod M96) -
        ((stride4 start nd blocks deg (k * origin) k 0 (ones 24 n * 2 ^ 23) : ℕ) : ZMod M96) =
      ∑ c ∈ range sz, (sgn c : ZMod M96) *
        (∑ i ∈ range nd, ((rowLoGen q B0 logBin k (res c) (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i) ∧
    ((A27AStride4Fast.stride4Let start nd deg (k * origin) 0 k n (md (24 * n) (Nat.add z (ones 24 n * 2 ^ 23))) : ℕ) : ZMod M96) -
        ((stride4 start nd blocks deg (k * origin) 0 k (ones 24 n * 2 ^ 23) : ℕ) : ZMod M96) =
      ∑ c ∈ range sz, (sgn c : ZMod M96) *
        (∑ i ∈ range nd, ((rowHiGen q B0 logBin k (res c) (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i) := by
  subst hm; subst hM1; subst hM96
  exact A27AStride4Fast.stride4Let_unbias_sub_cast (blocks := blocks) hk hb hrange hnodes hdeg hs hn
    logBin res sgn atom_ge_origin atom_le_topBin hcov hbd hz

theorem combine_M {q sz nd M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nd))
    (res : ℕ → ℕ) (sgn : ℕ → ℤ)
    {biasLo biasHi L1 U1 L2 U2 L3 U3 L4 U4 L5 U5 L6 U6 L7 U7
      bL1 bU1 bL2 bU2 bL3 bU3 bL4 bU4 bL5 bU5 bL6 bU6 bL7 bU7 : ℕ}
    (hbiasLo : ((biasLo : ℕ) : ZMod M96) =
      420 * bL1 - 210 * bU2 + 140 * bL3 - 105 * bU4 + 84 * bL5 - 70 * bU6 + 60 * bL7)
    (hbiasHi : ((biasHi : ℕ) : ZMod M96) =
      420 * bU1 - 210 * bL2 + 140 * bU3 - 105 * bL4 + 84 * bU5 - 70 * bL6 + 60 * bU7)
    (h1 : ((L1 : ℕ) : ZMod M96) - bL1 = ∑ c ∈ range sz, (sgn c : ZMod M96) * ∑ i ∈ range nd, ((rowLoGen q B0 logBin 1 (res c) (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i ∧
      ((U1 : ℕ) : ZMod M96) - bU1 = ∑ c ∈ range sz, (sgn c : ZMod M96) * ∑ i ∈ range nd, ((rowHiGen q B0 logBin 1 (res c) (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i)
    (h2 : ((L2 : ℕ) : ZMod M96) - bL2 = ∑ c ∈ range sz, (sgn c : ZMod M96) * ∑ i ∈ range nd, ((rowLoGen q B0 logBin 2 (res c) (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i ∧
      ((U2 : ℕ) : ZMod M96) - bU2 = ∑ c ∈ range sz, (sgn c : ZMod M96) * ∑ i ∈ range nd, ((rowHiGen q B0 logBin 2 (res c) (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i)
    (h3 : ((L3 : ℕ) : ZMod M96) - bL3 = ∑ c ∈ range sz, (sgn c : ZMod M96) * ∑ i ∈ range nd, ((rowLoGen q B0 logBin 3 (res c) (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i ∧
      ((U3 : ℕ) : ZMod M96) - bU3 = ∑ c ∈ range sz, (sgn c : ZMod M96) * ∑ i ∈ range nd, ((rowHiGen q B0 logBin 3 (res c) (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i)
    (h4 : ((L4 : ℕ) : ZMod M96) - bL4 = ∑ c ∈ range sz, (sgn c : ZMod M96) * ∑ i ∈ range nd, ((rowLoGen q B0 logBin 4 (res c) (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i ∧
      ((U4 : ℕ) : ZMod M96) - bU4 = ∑ c ∈ range sz, (sgn c : ZMod M96) * ∑ i ∈ range nd, ((rowHiGen q B0 logBin 4 (res c) (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i)
    (h5 : ((L5 : ℕ) : ZMod M96) - bL5 = ∑ c ∈ range sz, (sgn c : ZMod M96) * ∑ i ∈ range nd, ((rowLoGen q B0 logBin 5 (res c) (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i ∧
      ((U5 : ℕ) : ZMod M96) - bU5 = ∑ c ∈ range sz, (sgn c : ZMod M96) * ∑ i ∈ range nd, ((rowHiGen q B0 logBin 5 (res c) (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i)
    (h6 : ((L6 : ℕ) : ZMod M96) - bL6 = ∑ c ∈ range sz, (sgn c : ZMod M96) * ∑ i ∈ range nd, ((rowLoGen q B0 logBin 6 (res c) (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i ∧
      ((U6 : ℕ) : ZMod M96) - bU6 = ∑ c ∈ range sz, (sgn c : ZMod M96) * ∑ i ∈ range nd, ((rowHiGen q B0 logBin 6 (res c) (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i)
    (h7 : ((L7 : ℕ) : ZMod M96) - bL7 = ∑ c ∈ range sz, (sgn c : ZMod M96) * ∑ i ∈ range nd, ((rowLoGen q B0 logBin 7 (res c) (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i ∧
      ((U7 : ℕ) : ZMod M96) - bU7 = ∑ c ∈ range sz, (sgn c : ZMod M96) * ∑ i ∈ range nd, ((rowHiGen q B0 logBin 7 (res c) (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i) :
    let p := combineNode nd biasLo biasHi L1 U1 L2 U2 L3 U3 L4 U4 L5 U5 L6 U6 L7 U7
    ((p.1 : ℕ) : ZMod M96) = ∑ c ∈ range sz, (sgn c : ZMod M96) * ∑ i ∈ range nd, ((shortLoGen q B0 logBin (res c) (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i ∧
    ((p.2 : ℕ) : ZMod M96) = ∑ c ∈ range sz, (sgn c : ZMod M96) * ∑ i ∈ range nd, ((shortHiGen q B0 logBin (res c) (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i := by
  subst hM96; exact coord_combine_cast logBin res sgn hbiasLo hbiasHi h1 h2 h3 h4 h5 h6 h7

set_option maxHeartbeats 4000000 in
theorem coordStep_cast {q sz M1 M2 M3 M4 M5 M6 M7 M96 : ℕ} (res : ℕ → ℕ) (sgn : ℕ → ℤ)
    (hsgn : ∀ c < sz, |sgn c| ≤ 1)
    (hres_inj : ∀ a < sz, ∀ b < sz, res a = res b → a = b)
    (hres_lt : ∀ c < sz, res c < q)
    (hM1 : M1 = 2 ^ lenBits 1) (hM2 : M2 = 2 ^ lenBits 2) (hM3 : M3 = 2 ^ lenBits 3)
    (hM4 : M4 = 2 ^ lenBits 4) (hM5 : M5 = 2 ^ lenBits 5) (hM6 : M6 = 2 ^ lenBits 6)
    (hM7 : M7 = 2 ^ lenBits 7) (hM96 : M96 = 2 ^ (96 * nodes))
    {b1 b2 b3 b4 b5 b6 b7 : ℕ}
    (hb1 : b1 = ones 24 (len 1) * 2 ^ 23) (hb2 : b2 = ones 24 (len 2) * 2 ^ 23)
    (hb3 : b3 = ones 24 (len 3) * 2 ^ 23) (hb4 : b4 = ones 24 (len 4) * 2 ^ 23)
    (hb5 : b5 = ones 24 (len 5) * 2 ^ 23) (hb6 : b6 = ones 24 (len 6) * 2 ^ 23)
    (hb7 : b7 = ones 24 (len 7) * 2 ^ 23)
    {z1 z2 z3 z4 z5 z6 z7 : ℕ}
    (hz1 : ((z1 : ℕ) : ZMod M1) = ∑ t ∈ range (len 1), ((∑ c ∈ range sz, sgn c * (count q B0 logBin 1 (res c) (1 * origin + t) : ℤ)) : ZMod M1) * ((2 ^ 24 : ℕ) : ZMod M1) ^ t)
    (hz2 : ((z2 : ℕ) : ZMod M2) = ∑ t ∈ range (len 2), ((∑ c ∈ range sz, sgn c * (count q B0 logBin 2 (res c) (2 * origin + t) : ℤ)) : ZMod M2) * ((2 ^ 24 : ℕ) : ZMod M2) ^ t)
    (hz3 : ((z3 : ℕ) : ZMod M3) = ∑ t ∈ range (len 3), ((∑ c ∈ range sz, sgn c * (count q B0 logBin 3 (res c) (3 * origin + t) : ℤ)) : ZMod M3) * ((2 ^ 24 : ℕ) : ZMod M3) ^ t)
    (hz4 : ((z4 : ℕ) : ZMod M4) = ∑ t ∈ range (len 4), ((∑ c ∈ range sz, sgn c * (count q B0 logBin 4 (res c) (4 * origin + t) : ℤ)) : ZMod M4) * ((2 ^ 24 : ℕ) : ZMod M4) ^ t)
    (hz5 : ((z5 : ℕ) : ZMod M5) = ∑ t ∈ range (len 5), ((∑ c ∈ range sz, sgn c * (count q B0 logBin 5 (res c) (5 * origin + t) : ℤ)) : ZMod M5) * ((2 ^ 24 : ℕ) : ZMod M5) ^ t)
    (hz6 : ((z6 : ℕ) : ZMod M6) = ∑ t ∈ range (len 6), ((∑ c ∈ range sz, sgn c * (count q B0 logBin 6 (res c) (6 * origin + t) : ℤ)) : ZMod M6) * ((2 ^ 24 : ℕ) : ZMod M6) ^ t)
    (hz7 : ((z7 : ℕ) : ZMod M7) = ∑ t ∈ range (len 7), ((∑ c ∈ range sz, sgn c * (count q B0 logBin 7 (res c) (7 * origin + t) : ℤ)) : ZMod M7) * ((2 ^ 24 : ℕ) : ZMod M7) ^ t) :
    let p := coordStep b1 b2 b3 b4 b5 b6 b7 z1 z2 z3 z4 z5 z6 z7
    ((p.1 : ℕ) : ZMod M96) =
      ∑ c ∈ range sz, (sgn c : ZMod M96) * ∑ i ∈ range nodes, ((shortLoGen q B0 logBin (res c) (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i ∧
    ((p.2 : ℕ) : ZMod M96) =
      ∑ c ∈ range sz, (sgn c : ZMod M96) * ∑ i ∈ range nodes, ((shortHiGen q B0 logBin (res c) (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i := by
  subst hb1; subst hb2; subst hb3; subst hb4; subst hb5; subst hb6; subst hb7
  unfold coordStep coordStepG coordStepPhaseG stride4PhaseLet; simp only [bindN_eq, Nat.sub_zero, Nat.add_zero]
  have s1 := stride_step_M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hM1 rfl hM96 res sgn (hcov_k 1 (by decide) (by decide)) (fun t ht => signed_sum_lt (by decide) (by decide) ht res sgn hsgn hres_inj hres_lt) hz1
  have s2 := stride_step_M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hM2 rfl hM96 res sgn (hcov_k 2 (by decide) (by decide)) (fun t ht => signed_sum_lt (by decide) (by decide) ht res sgn hsgn hres_inj hres_lt) hz2
  have s3 := stride_step_M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hM3 rfl hM96 res sgn (hcov_k 3 (by decide) (by decide)) (fun t ht => signed_sum_lt (by decide) (by decide) ht res sgn hsgn hres_inj hres_lt) hz3
  have s4 := stride_step_M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hM4 rfl hM96 res sgn (hcov_k 4 (by decide) (by decide)) (fun t ht => signed_sum_lt (by decide) (by decide) ht res sgn hsgn hres_inj hres_lt) hz4
  have s5 := stride_step_M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hM5 rfl hM96 res sgn (hcov_k 5 (by decide) (by decide)) (fun t ht => signed_sum_lt (by decide) (by decide) ht res sgn hsgn hres_inj hres_lt) hz5
  have s6 := stride_step_M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hM6 rfl hM96 res sgn (hcov_k 6 (by decide) (by decide)) (fun t ht => signed_sum_lt (by decide) (by decide) ht res sgn hsgn hres_inj hres_lt) hz6
  have s7 := stride_step_M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hM7 rfl hM96 res sgn (hcov_k 7 (by decide) (by decide)) (fun t ht => signed_sum_lt (by decide) (by decide) ht res sgn hsgn hres_inj hres_lt) hz7
  exact combine_M hM96 res sgn (biasLo_cast hM96.dvd) (biasHi_cast hM96.dvd) s1 s2 s3 s4 s5 s6 s7

def stepL (m96 ones96 ramp96 : ℕ) (fMasks : List ℕ) (mLow winMask b1 b2 b3 b4 b5 b6 b7 z1 z2 z3 z4 z5 z6 z7 : ℕ) : ℕ × ℕ :=
  bindLW (extractLeafWin mLow winMask b1 b2 b3 b4 b5 b6 b7 z1 z2 z3 z4 z5 z6 z7)
    (finishLeafWin m96 ones96 ramp96 fMasks)

private theorem withCtx {P : Prop}
    (h : ∀ M1 M2 M3 M4 M5 M6 M7 mLow winMask bb1 bb2 bb3 bb4 bb5 bb6 bb7,
      M1 = 2 ^ lenBits 1 → M2 = 2 ^ lenBits 2 → M3 = 2 ^ lenBits 3 → M4 = 2 ^ lenBits 4 →
      M5 = 2 ^ lenBits 5 → M6 = 2 ^ lenBits 6 → M7 = 2 ^ lenBits 7 →
      mLow = mW_ext → winMask = mR_ext →
      bb1 = bV 1 → bb2 = bV 2 → bb3 = bV 3 → bb4 = bV 4 → bb5 = bV 5 → bb6 = bV 6 → bb7 = bV 7 → P) : P :=
  h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

abbrev sumK {q : ℕ} (G : GroupSpec q) (k M : ℕ) (sgnF : ℕ → ℤ) : ZMod M :=
  ∑ c ∈ range G.size, (sgnF c : ZMod M) *
    (((tp G B0 (fun m => logBin m - origin) k c).eval (2 ^ 24) : ℕ) : ZMod M)

abbrev tPair {q : ℕ} (G : GroupSpec q) (M96 : ℕ) (sgnF : ℕ → ℤ) (lo hi : ℕ) : Prop :=
  ((lo : ℕ) : ZMod M96) = ∑ c ∈ range G.size, (sgnF c : ZMod M96) * ∑ i ∈ range nodes, ((shortLoGen q B0 logBin (G.res c) (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i ∧
  ((hi : ℕ) : ZMod M96) = ∑ c ∈ range G.size, (sgnF c : ZMod M96) * ∑ i ∈ range nodes, ((shortHiGen q B0 logBin (G.res c) (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i


theorem shortBox_abs_q (q phi : ℕ) (hphi : q.totient = phi)
    (hfit : (phi : ℤ) * (1089 * (((4 * (start + nodes) + 1) * (4 * (start + nodes) + 7) * capVal : ℕ) : ℤ)) < (2 ^ 86 : ℤ))
    (k : ℕ) (hk : k < nodes) (a : ℕ) :
    |(q.totient : ℤ) * shortLoGen q B0 logBin a (4 * (start + k))| < (2 ^ 86 : ℤ) ∧
    |(q.totient : ℤ) * shortHiGen q B0 logBin a (4 * (start + k))| < (2 ^ 86 : ℤ) := by
  rw [hphi]
  have hfit_k : (phi : ℤ) * (1089 * (((4 * (start + k) + 1) * (4 * (start + k) + 7) * capVal : ℕ) : ℤ)) < (2 ^ 86 : ℤ) := by
    have hm : (4 * (start + k) + 1) * (4 * (start + k) + 7) * capVal ≤ (4 * (start + nodes) + 1) * (4 * (start + nodes) + 7) * capVal :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega))
    have hmz : (((4 * (start + k) + 1) * (4 * (start + k) + 7) * capVal : ℕ) : ℤ) ≤ (((4 * (start + nodes) + 1) * (4 * (start + nodes) + 7) * capVal : ℕ) : ℤ) := by exact_mod_cast hm
    nlinarith [Nat.cast_nonneg (α := ℤ) phi]
  apply shortBox_abs_of_scalar logBin hfit_k atom_ge_origin
  intro m hm1 hm7 t ht
  by_cases h1 : m = 1
  · subst h1
    by_cases hlt : t < len 1
    · exact scalar_cap 1 (by decide) (by decide) t hlt
    · rw [sp_coeff, count_shift logBin atom_ge_origin, Nat.one_mul,
          count_zero_of_gt logBin atom_le_topBin (by simp only [len, origin, topBin] at hlt ⊢; omega)]
      decide
  · have hlt : t < len m := by
      interval_cases m
      · exact absurd rfl h1
      all_goals (simp only [len, start, nodes, origin] at hk ht ⊢; omega)
    exact scalar_cap m hm1 hm7 t hlt


abbrev t0Q2 : ℕ := 4723510535733597934549

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem table0_d2_ok : allRange 8 254 0 (fun i =>
    Nat.ble (Nat.mul 2 (table0 (Nat.add i 1)).1) (Nat.add (table0 i).1 (table0 (Nat.add i 2)).1) &&
    Nat.ble (Nat.add (table0 i).1 (table0 (Nat.add i 2)).1) (Nat.add (Nat.mul 2 (table0 (Nat.add i 1)).1) t0Q2)) = true := by decide +kernel

theorem table0_conv (i : ℕ) (hi : i < 254) :
    2 * (table0 (i + 1)).1 ≤ (table0 i).1 + (table0 (i + 2)).1 := by
  have h := (allRange_eq 8 254 0 _ (by decide)).mp table0_d2_ok i hi
  rw [Nat.zero_add, Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at h; exact h.1

theorem table0_quad (i : ℕ) (hi : i < 254) :
    (table0 i).1 + (table0 (i + 2)).1 ≤ 2 * (table0 (i + 1)).1 + t0Q2 := by
  have h := (allRange_eq 8 254 0 _ (by decide)).mp table0_d2_ok i hi
  rw [Nat.zero_add, Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at h; exact h.2

abbrev linL : ℕ := 1024
abbrev nLin : ℕ := 603609
abbrev nBlks : ℕ := 590
abbrev dBlks : ℕ := 10
abbrev rampD : ℕ := 10
abbrev linAtS (linW lastV k : ℕ) : ℕ := linAt linL nLin linW lastV k
abbrev blkFitS (linW b : ℕ) : Bool := blkFit linL nLin linW b
abbrev buildLinTabS (linW lastV : ℕ) : ℕ := buildLinTab linL nLin nBlks dBlks rampD linW lastV

abbrev chkBlkS (qMulV cMulV E E0 phi regW loLineW hiLineW b : ℕ) : Bool :=
  let fwq := Nat.mul FW qMulV
  let D := Nat.mul fwq 1
  let c1 := Nat.mul (420 * 8 * R0) fwq
  let c4c1p := Nat.mul (4 * c1) phi
  let c3 := Nat.mul (420 * 8 * phiWheel) cMulV
  let c420fp := Nat.mul (Nat.mul 420 fwq) phi
  let c420sfp := Nat.mul (Nat.mul (420 * 8) fwq) phi
  chkBlkG 8 1 4 2 1 t0Q2 31 start linL nLin (fun q => (anchor q).1) (fun i => (table0 i).1)
    c1 c4c1p c3 c420fp c420sfp (Nat.mul 2 E) (Nat.sub E E0) (Nat.mul D B86) D regW loLineW hiLineW b

def chkChunkS (d cnt st qMulV cMulV E E0 phi regW loLineW hiLineW : ℕ) : Bool :=
  chkChunkG 8 1 4 2 1 t0Q2 31 start linL nLin (fun q => (anchor q).1) (fun i => (table0 i).1)
    d cnt st qMulV cMulV E E0 phi regW loLineW hiLineW

theorem chkChunkS_elim {d cnt st qMulV cMulV E E0 phi regW loLineW hiLineW : ℕ}
    (hcnt : cnt ≤ 2 ^ d) (h : chkChunkS d cnt st qMulV cMulV E E0 phi regW loLineW hiLineW = true) :
    ∀ b, st ≤ b → b < st + cnt → chkBlkS qMulV cMulV E E0 phi regW loLineW hiLineW b = true :=
  chkChunkG_elim hcnt h

def chkLastS (qMulV cMulV E E0 phi regW lastLoV lastHiV : ℕ) : Bool :=
  bindN (nodeX nLin) fun l =>
  bindN (nodeX (Nat.add nLin 1)) fun u =>
  let dL := Nat.div l B0
  let dU := Nat.div u B0
  if Nat.blt dL 39 || Nat.blt 405 dL || Nat.blt dU 39 || Nat.blt 405 dU then false else
  let w := if Nat.ble (10 ^ 10) l then l else 10 ^ 10
  let v := if Nat.ble u (10 ^ 11) then u else 10 ^ 11
  bindN (sqrtInit w) fun sq =>
  if !(Nat.ble (Nat.mul sq sq) w && Nat.blt w (Nat.mul (sq + 1) (sq + 1))) then false else
  let jL := Nat.mul 4 (Nat.add start nLin)
  let jU := Nat.add jL 4
  let jS := Nat.mul 1 (Nat.div jL 8)
  let jUS := Nat.mul 1 (Nat.div jU 8)
  let rL := unpackRegFrom regW dL
  let rU := unpackRegFrom regW dU
  let cLo := Nat.add (Nat.mul l (Nat.mul (Nat.sub jS R0) rL.il)) rL.oHiNeg
  let cHi := Nat.add (Nat.mul u (Nat.mul (Nat.sub (Nat.add jUS 1) R0) rU.iu)) rU.oLoNeg
  Nat.blt lastLoV A27ACompare.half && Nat.blt lastHiV A27ACompare.half &&
  okLoOne 8 1 qMulV cMulV E E0 phi v sq cLo rL.nz rL.sumLogNz jL lastLoV &&
  okHiOne 8 1 qMulV cMulV E E0 phi w sq cHi rU.nz rU.sumLogNz jU lastHiV

theorem okLoS_sound {q qMulV cMulV E E0 phi regW k linL : ℕ}
    {nzF slF : ℕ → ℕ} {ceLoF : ℕ → ℤ}
    (hphi : q.totient = phi) (hqM : A27AIntegerNode.qMul q = qMulV) (hcM : A27AIntegerNode.cMul q = cMulV) (hqMp : 0 < qMulV)
    (hk : k < nodes - 1) (_hd1 : 39 ≤ nodeX k / B0) (_hd2 : nodeX k / B0 ≤ 405)
    (hce : ∀ j, R0 ≤ j → A27AScale17Edges.logBin (nodeX k) = j →
      ceLoF k = ((Nat.add (Nat.mul (nodeX k) (Nat.mul (Nat.sub j R0) (unpackRegFrom regW (nodeX k / B0)).il)) (unpackRegFrom regW (nodeX k / B0)).oHiNeg : ℕ) : ℤ))
    (hnz : nzF k = (unpackRegFrom regW (nodeX k / B0)).nz)
    (hsl : slF k = (unpackRegFrom regW (nodeX k / B0)).sumLogNz)
    (hok : okLoOne 8 1 qMulV cMulV E E0 phi (min (nodeX (k + 1)) (10 ^ 11)) (Nat.sqrt (max (nodeX k) (10 ^ 10)))
      (Nat.add (Nat.mul (nodeX k) (Nat.mul (Nat.sub (1 * ((4 * (start + k)) / 8)) R0) (unpackRegFrom regW (nodeX k / B0)).il)) (unpackRegFrom regW (nodeX k / B0)).oHiNeg)
      (unpackRegFrom regW (nodeX k / B0)).nz (unpackRegFrom regW (nodeX k / B0)).sumLogNz (4 * (start + k)) linL = true) :
    targetLo 8 1 q E E0 (4 * (start + k)) (nzF k) (slF k) (nodeX (k + 1)) (nodeX k) (ceLoF k) ≤ (linL : ℤ) - (2 ^ 86 : ℤ) := by
  have hk' : k < nodes := by omega
  have hjS_eq : 1 * ((4 * (start + k)) / 8) = (start + k) / 2 := by omega
  have hjS : R0 ≤ (start + k) / 2 := by dsimp only [R0, start]; omega
  have hlog : A27AScale17Edges.logBin (nodeX k) = (start + k) / 2 := by rw [logBin17_nodeX hk']; omega
  rw [hjS_eq] at hok
  rw [hce _ hjS hlog, hnz, hsl]
  exact okLoOne_arith (by decide) hphi hqM hcM hqMp hok

theorem okHiS_sound {q qMulV cMulV E E0 phi regW k linH : ℕ}
    {nzF slF : ℕ → ℕ} {ceHiF : ℕ → ℤ}
    (hphi : q.totient = phi) (hqM : A27AIntegerNode.qMul q = qMulV) (hcM : A27AIntegerNode.cMul q = cMulV) (hqMp : 0 < qMulV)
    (hk : k < nodes - 1) (_hd1 : 39 ≤ nodeX (k + 1) / B0) (_hd2 : nodeX (k + 1) / B0 ≤ 405)
    (hce : ∀ j, R0 ≤ j → A27AScale17Edges.logBin (nodeX (k + 1)) = j →
      ceHiF (k + 1) = ((Nat.add (Nat.mul (nodeX (k + 1)) (Nat.mul (Nat.sub (Nat.add j 1) R0) (unpackRegFrom regW (nodeX (k + 1) / B0)).iu)) (unpackRegFrom regW (nodeX (k + 1) / B0)).oLoNeg : ℕ) : ℤ))
    (hnz : nzF (k + 1) = (unpackRegFrom regW (nodeX (k + 1) / B0)).nz)
    (hsl : slF (k + 1) = (unpackRegFrom regW (nodeX (k + 1) / B0)).sumLogNz)
    (hok : okHiOne 8 1 qMulV cMulV E E0 phi (max (nodeX k) (10 ^ 10)) (Nat.sqrt (max (nodeX k) (10 ^ 10)))
      (Nat.add (Nat.mul (nodeX (k + 1)) (Nat.mul (Nat.sub (Nat.add (1 * ((4 * (start + (k + 1))) / 8)) 1) R0) (unpackRegFrom regW (nodeX (k + 1) / B0)).iu)) (unpackRegFrom regW (nodeX (k + 1) / B0)).oLoNeg)
      (unpackRegFrom regW (nodeX (k + 1) / B0)).nz (unpackRegFrom regW (nodeX (k + 1) / B0)).sumLogNz (4 * (start + (k + 1))) linH = true) :
    (linH : ℤ) - (2 ^ 86 : ℤ) ≤ targetHi 8 1 q E E0 (4 * (start + (k + 1))) (nzF (k + 1)) (slF (k + 1)) (nodeX k) (ceHiF (k + 1)) := by
  have hk' : k + 1 < nodes := by omega
  have hjS_eq : 1 * ((4 * (start + (k + 1))) / 8) = (start + (k + 1)) / 2 := by omega
  have hjS : R0 ≤ (start + (k + 1)) / 2 := by dsimp only [R0, start]; omega
  have hlog : A27AScale17Edges.logBin (nodeX (k + 1)) = (start + (k + 1)) / 2 := by rw [logBin17_nodeX hk']; omega
  rw [hjS_eq] at hok
  rw [hce _ hjS hlog, hnz, hsl]
  exact okHiOne_arith (by decide) hphi hqM hcM hqMp hok

theorem chkBlkS_sound {q qMulV cMulV E E0 phi regW loLineW hiLineW b : ℕ}
    {nzF slF : ℕ → ℕ} {ceLoF ceHiF : ℕ → ℤ}
    (hphi : q.totient = phi) (hqM : A27AIntegerNode.qMul q = qMulV) (hcM : A27AIntegerNode.cMul q = cMulV) (hqMp : 0 < qMulV)
    (hreg : ∀ i, 39 ≤ nodeX i / B0 → nodeX i / B0 ≤ 405 →
      (∀ j, R0 ≤ j → A27AScale17Edges.logBin (nodeX i) = j →
        ceLoF i = ((Nat.add (Nat.mul (nodeX i) (Nat.mul (Nat.sub j R0) (unpackRegFrom regW (nodeX i / B0)).il)) (unpackRegFrom regW (nodeX i / B0)).oHiNeg : ℕ) : ℤ)) ∧
      (∀ j, R0 ≤ j → A27AScale17Edges.logBin (nodeX i) = j →
        ceHiF i = ((Nat.add (Nat.mul (nodeX i) (Nat.mul (Nat.sub (Nat.add j 1) R0) (unpackRegFrom regW (nodeX i / B0)).iu)) (unpackRegFrom regW (nodeX i / B0)).oLoNeg : ℕ) : ℤ)) ∧
      nzF i = (unpackRegFrom regW (nodeX i / B0)).nz ∧
      slF i = (unpackRegFrom regW (nodeX i / B0)).sumLogNz)
    (_hb : b < nBlks) (hok : chkBlkS qMulV cMulV E E0 phi regW loLineW hiLineW b = true) :
    blkFitS loLineW b = true ∧ blkFitS hiLineW b = true ∧
    ∀ r < min linL (nLin - b * linL),
      targetLo 8 1 q E E0 (4 * (start + (b * linL + r))) (nzF (b * linL + r)) (slF (b * linL + r)) (nodeX (b * linL + r + 1)) (nodeX (b * linL + r)) (ceLoF (b * linL + r))
        ≤ (linBlk loLineW b r : ℤ) - (2 ^ 86 : ℤ) ∧
      (linBlk hiLineW b r : ℤ) - (2 ^ 86 : ℤ)
        ≤ targetHi 8 1 q E E0 (4 * (start + (b * linL + r + 1))) (nzF (b * linL + r + 1)) (slF (b * linL + r + 1)) (nodeX (b * linL + r)) (ceHiF (b * linL + r + 1)) := by
  have hg := chkBlkG_sound (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) table0_conv table0_quad hok
  refine ⟨hg.1, hg.2.1, fun r hr => ?_⟩
  obtain ⟨hdL1, hdL2, hdU1, hdU2, hLo, hHi⟩ := hg.2.2 r hr
  set k := b * linL + r
  have hk_lt : k < nodes - 1 := by
    have hlt_sub : r < nLin - b * linL := lt_of_lt_of_le hr (Nat.min_le_right _ _)
    have h1 : k < nLin := Nat.add_lt_of_lt_sub' hlt_sub
    exact h1.trans (by decide : nLin < nodes - 1)
  have hl_eq : A27AEdgeTable.ceilProd (anchor (4 * (start + k) / 256)).1 (table0 (4 * (start + k) % 256)).1 = nodeX k := by rfl
  have hjU_eq : 4 * (start + k) + 4 = 4 * (start + (k + 1)) := by ring
  have hu_eq : A27AEdgeTable.ceilProd (anchor ((4 * (start + k) + 4) / 256)).1 (table0 ((4 * (start + k) + 4) % 256)).1 = nodeX (k + 1) := by
    rw [hjU_eq]; rfl
  rw [hl_eq] at hdL1 hdL2 hLo hHi
  rw [hu_eq] at hdU1 hdU2 hLo hHi
  have hrk := hreg k hdL1 hdL2
  have hrk1 := hreg (k + 1) hdU1 hdU2
  refine ⟨okLoS_sound hphi hqM hcM hqMp hk_lt hdL1 hdL2 hrk.1 hrk.2.2.1 hrk.2.2.2 ?_,
          okHiS_sound hphi hqM hcM hqMp hk_lt hdU1 hdU2 hrk1.2.1 hrk1.2.2.1 hrk1.2.2.2 ?_⟩
  · exact hLo
  · rw [hjU_eq] at hHi; exact hHi

theorem chkLastS_sound {q qMulV cMulV E E0 phi regW lastLoV lastHiV : ℕ}
    {nzF slF : ℕ → ℕ} {ceLoF ceHiF : ℕ → ℤ}
    (hphi : q.totient = phi) (hqM : A27AIntegerNode.qMul q = qMulV) (hcM : A27AIntegerNode.cMul q = cMulV) (hqMp : 0 < qMulV)
    (hreg : ∀ i, 39 ≤ nodeX i / B0 → nodeX i / B0 ≤ 405 →
      (∀ j, R0 ≤ j → A27AScale17Edges.logBin (nodeX i) = j →
        ceLoF i = ((Nat.add (Nat.mul (nodeX i) (Nat.mul (Nat.sub j R0) (unpackRegFrom regW (nodeX i / B0)).il)) (unpackRegFrom regW (nodeX i / B0)).oHiNeg : ℕ) : ℤ)) ∧
      (∀ j, R0 ≤ j → A27AScale17Edges.logBin (nodeX i) = j →
        ceHiF i = ((Nat.add (Nat.mul (nodeX i) (Nat.mul (Nat.sub (Nat.add j 1) R0) (unpackRegFrom regW (nodeX i / B0)).iu)) (unpackRegFrom regW (nodeX i / B0)).oLoNeg : ℕ) : ℤ)) ∧
      nzF i = (unpackRegFrom regW (nodeX i / B0)).nz ∧
      slF i = (unpackRegFrom regW (nodeX i / B0)).sumLogNz)
    (hok : chkLastS qMulV cMulV E E0 phi regW lastLoV lastHiV = true) :
    lastLoV < A27ACompare.half ∧ lastHiV < A27ACompare.half ∧
    targetLo 8 1 q E E0 (4 * (start + nLin)) (nzF nLin) (slF nLin) (nodeX (nLin + 1)) (nodeX nLin) (ceLoF nLin)
      ≤ (lastLoV : ℤ) - (2 ^ 86 : ℤ) ∧
    (lastHiV : ℤ) - (2 ^ 86 : ℤ)
      ≤ targetHi 8 1 q E E0 (4 * (start + (nLin + 1))) (nzF (nLin + 1)) (slF (nLin + 1)) (nodeX nLin) (ceHiF (nLin + 1)) := by
  unfold chkLastS at hok; simp only [bindN_eq] at hok
  set l := nodeX nLin; set u := nodeX (Nat.add nLin 1)
  set dL := Nat.div l B0; set dU := Nat.div u B0
  have hd_ok : (Nat.blt dL 39 || Nat.blt 405 dL || Nat.blt dU 39 || Nat.blt 405 dU) = false := by
    cases hc : (Nat.blt dL 39 || Nat.blt 405 dL || Nat.blt dU 39 || Nat.blt 405 dU); rfl; simp [hc] at hok
  rw [hd_ok] at hok; simp only [Bool.false_eq_true, ↓reduceIte] at hok
  have hdL1 : 39 ≤ dL := by by_contra hc; have : Nat.blt dL 39 = true := Nat.blt_eq.mpr (by omega); simp [this] at hd_ok
  have hdL2 : dL ≤ 405 := by by_contra hc; have : Nat.blt 405 dL = true := Nat.blt_eq.mpr (by omega); simp [this] at hd_ok
  have hdU1 : 39 ≤ dU := by by_contra hc; have : Nat.blt dU 39 = true := Nat.blt_eq.mpr (by omega); simp [this] at hd_ok
  have hdU2 : dU ≤ 405 := by by_contra hc; have : Nat.blt 405 dU = true := Nat.blt_eq.mpr (by omega); simp [this] at hd_ok
  set w := if Nat.ble (10 ^ 10) l then l else 10 ^ 10
  set v := if Nat.ble u (10 ^ 11) then u else 10 ^ 11
  have hw_eq : w = max (nodeX nLin) (10 ^ 10) := by
    dsimp only [w, l]; by_cases h : 10 ^ 10 ≤ nodeX nLin
    · rw [ite_eq_left (Nat.ble_eq.mpr h), max_eq_left h]
    · have hbf : Nat.ble (10 ^ 10) (nodeX nLin) = false := by cases hc : Nat.ble (10 ^ 10) (nodeX nLin); rfl; exact absurd (Nat.ble_eq.mp hc) h
      rw [ite_eq_right (by rw [hbf]; decide), max_eq_right (Nat.le_of_not_ge h)]
  have hv_eq : v = min (nodeX (nLin + 1)) (10 ^ 11) := by
    dsimp only [v, u]; by_cases h : nodeX (nLin + 1) ≤ 10 ^ 11
    · rw [ite_eq_left (Nat.ble_eq.mpr h), min_eq_left h]
    · have hbf : Nat.ble (nodeX (nLin + 1)) (10 ^ 11) = false := by cases hc : Nat.ble (nodeX (nLin + 1)) (10 ^ 11); rfl; exact absurd (Nat.ble_eq.mp hc) h
      rw [ite_eq_right (by rw [hbf]; decide), min_eq_right (Nat.le_of_not_ge h)]
  set sq := sqrtInit w
  have hsq_chk : Nat.ble (Nat.mul sq sq) w = true ∧ Nat.blt w (Nat.mul (sq + 1) (sq + 1)) = true := by
    cases hc : (Nat.ble (Nat.mul sq sq) w && Nat.blt w (Nat.mul (sq + 1) (sq + 1)))
    · rw [hc] at hok; simp at hok
    · exact Bool.and_eq_true_iff.mp hc
  rw [Bool.and_eq_true_iff.mpr hsq_chk] at hok
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hok
  have hsq_eq : sq = Nat.sqrt (max (nodeX nLin) (10 ^ 10)) := by
    rw [← hw_eq]; exact Nat.eq_sqrt.mpr ⟨Nat.ble_eq.mp hsq_chk.1, Nat.blt_eq.mp hsq_chk.2⟩
  have hjU_eq : Nat.add (Nat.mul 4 (Nat.add start nLin)) 4 = 4 * (start + (nLin + 1)) := by change 4 * (start + nLin) + 4 = _; ring
  have hk_lt : nLin < nodes - 1 := by decide
  obtain ⟨⟨⟨hl, hh⟩, hL⟩, hH⟩ := hok
  have hrL := hreg nLin hdL1 hdL2
  have hrU := hreg (nLin + 1) hdU1 hdU2
  exact ⟨Nat.blt_eq.mp hl, Nat.blt_eq.mp hh,
    okLoS_sound hphi hqM hcM hqMp hk_lt hdL1 hdL2 hrL.1 hrL.2.2.1 hrL.2.2.2 (by rw [← hsq_eq, ← hv_eq]; exact hL),
    okHiS_sound hphi hqM hcM hqMp hk_lt hdU1 hdU2 hrU.2.1 hrU.2.2.1 hrU.2.2.2 (by rw [← hsq_eq, ← hw_eq, ← hjU_eq]; exact hH)⟩

abbrev LinSpec (q E E0 loLineW hiLineW lastLoV lastHiV : ℕ) (nzF slF : ℕ → ℕ) (ceLoF ceHiF : ℕ → ℤ) : Prop :=
  (buildLinTab linL nLin nBlks dBlks rampD loLineW lastLoV = packed 96 (nodes - 1) (linAtS loLineW lastLoV)) ∧
  (buildLinTab linL nLin nBlks dBlks rampD hiLineW lastHiV = packed 96 (nodes - 1) (linAtS hiLineW lastHiV)) ∧
  (∀ k < nodes - 1, linAtS loLineW lastLoV k < A27ACompare.half) ∧
  (∀ k < nodes - 1, linAtS hiLineW lastHiV k < A27ACompare.half) ∧
  (∀ k < nodes - 1, targetLo 8 1 q E E0 (4 * (start + k)) (nzF k) (slF k) (nodeX (k + 1)) (nodeX k) (ceLoF k) ≤ (linAtS loLineW lastLoV k : ℤ) - (2 ^ 86 : ℤ)) ∧
  (∀ k < nodes - 1, (linAtS hiLineW lastHiV k : ℤ) - (2 ^ 86 : ℤ) ≤ targetHi 8 1 q E E0 (4 * (start + (k + 1))) (nzF (k + 1)) (slF (k + 1)) (nodeX k) (ceHiF (k + 1)))

theorem linSpecS {q qMulV cMulV E E0 phi regW loLineW hiLineW lastLoV lastHiV : ℕ}
    {nzF slF : ℕ → ℕ} {ceLoF ceHiF : ℕ → ℤ}
    (hphi : q.totient = phi) (hqM : A27AIntegerNode.qMul q = qMulV) (hcM : A27AIntegerNode.cMul q = cMulV) (hqMp : 0 < qMulV)
    (hreg : ∀ i, 39 ≤ nodeX i / B0 → nodeX i / B0 ≤ 405 →
      (∀ j, R0 ≤ j → A27AScale17Edges.logBin (nodeX i) = j →
        ceLoF i = ((Nat.add (Nat.mul (nodeX i) (Nat.mul (Nat.sub j R0) (unpackRegFrom regW (nodeX i / B0)).il)) (unpackRegFrom regW (nodeX i / B0)).oHiNeg : ℕ) : ℤ)) ∧
      (∀ j, R0 ≤ j → A27AScale17Edges.logBin (nodeX i) = j →
        ceHiF i = ((Nat.add (Nat.mul (nodeX i) (Nat.mul (Nat.sub (Nat.add j 1) R0) (unpackRegFrom regW (nodeX i / B0)).iu)) (unpackRegFrom regW (nodeX i / B0)).oLoNeg : ℕ) : ℤ)) ∧
      nzF i = (unpackRegFrom regW (nodeX i / B0)).nz ∧
      slF i = (unpackRegFrom regW (nodeX i / B0)).sumLogNz)
    (hblks : ∀ b < nBlks, chkBlkS qMulV cMulV E E0 phi regW loLineW hiLineW b = true)
    (hlast_ok : chkLastS qMulV cMulV E E0 phi regW lastLoV lastHiV = true) :
    LinSpec q E E0 loLineW hiLineW lastLoV lastHiV nzF slF ceLoF ceHiF := by
  have hbs : ∀ b < nBlks, _ := fun b hb => chkBlkS_sound hphi hqM hcM hqMp hreg hb (hblks b hb)
  have hfitL : ∀ b < nBlks, blkFitS loLineW b = true := fun b hb => (hbs b hb).1
  have hfitH : ∀ b < nBlks, blkFitS hiLineW b = true := fun b hb => (hbs b hb).2.1
  have hlast := chkLastS_sound hphi hqM hcM hqMp hreg hlast_ok
  refine ⟨buildLinTab_eq (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hfitL,
    buildLinTab_eq (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hfitH,
    fun k hk => linAt_lt_half (by decide) (by decide) hfitL hlast.1 hk,
    fun k hk => linAt_lt_half (by decide) (by decide) hfitH hlast.2.1 hk,
    fun k hk => ?_, fun k hk => ?_⟩
  · unfold linAtS linAt
    by_cases hkl : k < nLin
    · rw [ite_eq_left hkl]
      have hb : k / linL < nBlks := by dsimp only [nBlks, linL, nLin] at hkl ⊢; omega
      have hdm : (k / linL) * linL + k % linL = k := by
        have := Nat.div_add_mod k linL; rw [Nat.mul_comm] at this; exact this
      have hr : k % linL < min linL (nLin - (k / linL) * linL) := by
        have h1 : k % linL < linL := Nat.mod_lt k (by decide); omega
      have h := ((hbs (k / linL) hb).2.2 (k % linL) hr).1
      rwa [hdm] at h
    · rw [ite_eq_right hkl]
      have heq : k = nLin := by dsimp only [nLin, nodes] at hkl hk ⊢; omega
      subst heq; exact hlast.2.2.1
  · unfold linAtS linAt
    by_cases hkl : k < nLin
    · rw [ite_eq_left hkl]
      have hb : k / linL < nBlks := by dsimp only [nBlks, linL, nLin] at hkl ⊢; omega
      have hdm : (k / linL) * linL + k % linL = k := by
        have := Nat.div_add_mod k linL; rw [Nat.mul_comm] at this; exact this
      have hr : k % linL < min linL (nLin - (k / linL) * linL) := by
        have h1 : k % linL < linL := Nat.mod_lt k (by decide); omega
      have h := ((hbs (k / linL) hb).2.2 (k % linL) hr).2
      rwa [hdm] at h
    · rw [ite_eq_right hkl]
      have heq : k = nLin := by dsimp only [nLin, nodes] at hkl hk ⊢; omega
      subst heq; exact hlast.2.2.2

theorem shortBox1_abs_q (q phi : ℕ) (hphi : q.totient = phi)
    (hfit : (phi : ℤ) * (1089 * (((start1 + nodes1 + 1) * (start1 + nodes1 + 7) * capVal : ℕ) : ℤ)) < (2 ^ 86 : ℤ))
    (k : ℕ) (hk : k < nodes1) (a : ℕ) :
    |(q.totient : ℤ) * shortLoGen q B0 logBin a (start1 + k)| < (2 ^ 86 : ℤ) ∧
    |(q.totient : ℤ) * shortHiGen q B0 logBin a (start1 + k)| < (2 ^ 86 : ℤ) := by
  rw [hphi]
  have hfit_k : (phi : ℤ) * (1089 * (((start1 + k + 1) * (start1 + k + 7) * capVal : ℕ) : ℤ)) < (2 ^ 86 : ℤ) := by
    have hm : (start1 + k + 1) * (start1 + k + 7) * capVal ≤ (start1 + nodes1 + 1) * (start1 + nodes1 + 7) * capVal :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega))
    have hmz : (((start1 + k + 1) * (start1 + k + 7) * capVal : ℕ) : ℤ) ≤ (((start1 + nodes1 + 1) * (start1 + nodes1 + 7) * capVal : ℕ) : ℤ) := by exact_mod_cast hm
    nlinarith [Nat.cast_nonneg (α := ℤ) phi]
  apply shortBox_abs_of_scalar logBin hfit_k atom_ge_origin
  intro m hm1 hm7 t ht
  by_cases h1 : m = 1
  · subst h1
    by_cases hlt : t < len 1
    · exact scalar_cap 1 (by decide) (by decide) t hlt
    · rw [sp_coeff, count_shift logBin atom_ge_origin, Nat.one_mul,
          count_zero_of_gt logBin atom_le_topBin (by simp only [len, origin, topBin] at hlt ⊢; omega)]
      decide
  · have hlt : t < len m := by
      interval_cases m
      · exact absurd rfl h1
      all_goals (simp only [len, start1, nodes1, origin] at hk ht ⊢; omega)
    exact scalar_cap m hm1 hm7 t hlt

abbrev S1_linL : ℕ := 512
abbrev S1_nLin : ℕ := 2414436
abbrev S1_nBlks : ℕ := 4716
abbrev S1_dBlks : ℕ := 13
abbrev S1_rampD : ℕ := 9
abbrev S1_linAtS (linW lastV k : ℕ) : ℕ := linAt S1_linL S1_nLin linW lastV k
abbrev S1_blkFitS (linW b : ℕ) : Bool := blkFit S1_linL S1_nLin linW b

abbrev S1_chkBlkS (qMulV cMulV E E0 phi regW loLineW hiLineW b : ℕ) : Bool :=
  let fwq := Nat.mul FW qMulV
  let D := Nat.mul fwq 1
  let c1 := Nat.mul (420 * 8 * R0) fwq
  let c4c1p := Nat.mul (4 * c1) phi
  let c3 := Nat.mul (420 * 8 * phiWheel) cMulV
  let c420fp := Nat.mul (Nat.mul 420 fwq) phi
  let c420sfp := Nat.mul (Nat.mul (420 * 8) fwq) phi
  chkBlkG 8 1 1 8 1 t0Q2 31 start1 S1_linL S1_nLin (fun q => (anchor q).1) (fun i => (table0 i).1)
    c1 c4c1p c3 c420fp c420sfp (Nat.mul 2 E) (Nat.sub E E0) (Nat.mul D B86) D regW loLineW hiLineW b

def S1_chkChunkS (d cnt st qMulV cMulV E E0 phi regW loLineW hiLineW : ℕ) : Bool :=
  chkChunkG 8 1 1 8 1 t0Q2 31 start1 S1_linL S1_nLin (fun q => (anchor q).1) (fun i => (table0 i).1)
    d cnt st qMulV cMulV E E0 phi regW loLineW hiLineW

theorem S1_chkChunkS_elim {d cnt st qMulV cMulV E E0 phi regW loLineW hiLineW : ℕ}
    (hcnt : cnt ≤ 2 ^ d) (h : S1_chkChunkS d cnt st qMulV cMulV E E0 phi regW loLineW hiLineW = true) :
    ∀ b, st ≤ b → b < st + cnt → S1_chkBlkS qMulV cMulV E E0 phi regW loLineW hiLineW b = true :=
  chkChunkG_elim hcnt h

def S1_chkLastS (qMulV cMulV E E0 phi regW lastLoV lastHiV : ℕ) : Bool :=
  bindN (nodeX1 S1_nLin) fun l =>
  bindN (nodeX1 (Nat.add S1_nLin 1)) fun u =>
  let dL := Nat.div l B0
  let dU := Nat.div u B0
  if Nat.blt dL 39 || Nat.blt 405 dL || Nat.blt dU 39 || Nat.blt 405 dU then false else
  let w := if Nat.ble (10 ^ 10) l then l else 10 ^ 10
  let v := if Nat.ble u (10 ^ 11) then u else 10 ^ 11
  bindN (sqrtInit w) fun sq =>
  if !(Nat.ble (Nat.mul sq sq) w && Nat.blt w (Nat.mul (sq + 1) (sq + 1))) then false else
  let jL := Nat.add start1 S1_nLin
  let jU := Nat.add jL 1
  let jS := Nat.mul 1 (Nat.div jL 8)
  let jUS := Nat.mul 1 (Nat.div jU 8)
  let rL := unpackRegFrom regW dL
  let rU := unpackRegFrom regW dU
  let cLo := Nat.add (Nat.mul l (Nat.mul (Nat.sub jS R0) rL.il)) rL.oHiNeg
  let cHi := Nat.add (Nat.mul u (Nat.mul (Nat.sub (Nat.add jUS 1) R0) rU.iu)) rU.oLoNeg
  Nat.blt lastLoV A27ACompare.half && Nat.blt lastHiV A27ACompare.half &&
  okLoOne 8 1 qMulV cMulV E E0 phi v sq cLo rL.nz rL.sumLogNz jL lastLoV &&
  okHiOne 8 1 qMulV cMulV E E0 phi w sq cHi rU.nz rU.sumLogNz jU lastHiV

theorem S1_okLoS_sound {q qMulV cMulV E E0 phi regW k linL : ℕ}
    {nzF slF : ℕ → ℕ} {ceLoF : ℕ → ℤ}
    (hphi : q.totient = phi) (hqM : A27AIntegerNode.qMul q = qMulV) (hcM : A27AIntegerNode.cMul q = cMulV) (hqMp : 0 < qMulV)
    (hk : k < nodes1 - 1) (_hd1 : 39 ≤ nodeX1 k / B0) (_hd2 : nodeX1 k / B0 ≤ 405)
    (hce : ∀ j, R0 ≤ j → A27AScale17Edges.logBin (nodeX1 k) = j →
      ceLoF k = ((Nat.add (Nat.mul (nodeX1 k) (Nat.mul (Nat.sub j R0) (unpackRegFrom regW (nodeX1 k / B0)).il)) (unpackRegFrom regW (nodeX1 k / B0)).oHiNeg : ℕ) : ℤ))
    (hnz : nzF k = (unpackRegFrom regW (nodeX1 k / B0)).nz)
    (hsl : slF k = (unpackRegFrom regW (nodeX1 k / B0)).sumLogNz)
    (hok : okLoOne 8 1 qMulV cMulV E E0 phi (min (nodeX1 (k + 1)) (10 ^ 11)) (Nat.sqrt (max (nodeX1 k) (10 ^ 10)))
      (Nat.add (Nat.mul (nodeX1 k) (Nat.mul (Nat.sub (1 * ((start1 + k) / 8)) R0) (unpackRegFrom regW (nodeX1 k / B0)).il)) (unpackRegFrom regW (nodeX1 k / B0)).oHiNeg)
      (unpackRegFrom regW (nodeX1 k / B0)).nz (unpackRegFrom regW (nodeX1 k / B0)).sumLogNz (start1 + k) linL = true) :
    targetLo 8 1 q E E0 (start1 + k) (nzF k) (slF k) (nodeX1 (k + 1)) (nodeX1 k) (ceLoF k) ≤ (linL : ℤ) - (2 ^ 86 : ℤ) := by
  have hk' : k < nodes1 := by omega
  have hjS_eq : 1 * ((start1 + k) / 8) = (start1 + k) / 8 := by omega
  have hjS : R0 ≤ (start1 + k) / 8 := by dsimp only [R0, start1]; omega
  have hlog : A27AScale17Edges.logBin (nodeX1 k) = (start1 + k) / 8 := by rw [logBin17_nodeX1 hk']
  rw [hjS_eq] at hok
  rw [hce _ hjS hlog, hnz, hsl]
  exact okLoOne_arith (by decide) hphi hqM hcM hqMp hok

theorem S1_okHiS_sound {q qMulV cMulV E E0 phi regW k linH : ℕ}
    {nzF slF : ℕ → ℕ} {ceHiF : ℕ → ℤ}
    (hphi : q.totient = phi) (hqM : A27AIntegerNode.qMul q = qMulV) (hcM : A27AIntegerNode.cMul q = cMulV) (hqMp : 0 < qMulV)
    (hk : k < nodes1 - 1) (_hd1 : 39 ≤ nodeX1 (k + 1) / B0) (_hd2 : nodeX1 (k + 1) / B0 ≤ 405)
    (hce : ∀ j, R0 ≤ j → A27AScale17Edges.logBin (nodeX1 (k + 1)) = j →
      ceHiF (k + 1) = ((Nat.add (Nat.mul (nodeX1 (k + 1)) (Nat.mul (Nat.sub (Nat.add j 1) R0) (unpackRegFrom regW (nodeX1 (k + 1) / B0)).iu)) (unpackRegFrom regW (nodeX1 (k + 1) / B0)).oLoNeg : ℕ) : ℤ))
    (hnz : nzF (k + 1) = (unpackRegFrom regW (nodeX1 (k + 1) / B0)).nz)
    (hsl : slF (k + 1) = (unpackRegFrom regW (nodeX1 (k + 1) / B0)).sumLogNz)
    (hok : okHiOne 8 1 qMulV cMulV E E0 phi (max (nodeX1 k) (10 ^ 10)) (Nat.sqrt (max (nodeX1 k) (10 ^ 10)))
      (Nat.add (Nat.mul (nodeX1 (k + 1)) (Nat.mul (Nat.sub (Nat.add (1 * ((start1 + (k + 1)) / 8)) 1) R0) (unpackRegFrom regW (nodeX1 (k + 1) / B0)).iu)) (unpackRegFrom regW (nodeX1 (k + 1) / B0)).oLoNeg)
      (unpackRegFrom regW (nodeX1 (k + 1) / B0)).nz (unpackRegFrom regW (nodeX1 (k + 1) / B0)).sumLogNz (start1 + (k + 1)) linH = true) :
    (linH : ℤ) - (2 ^ 86 : ℤ) ≤ targetHi 8 1 q E E0 (start1 + (k + 1)) (nzF (k + 1)) (slF (k + 1)) (nodeX1 k) (ceHiF (k + 1)) := by
  have hk' : k + 1 < nodes1 := by omega
  have hjS_eq : 1 * ((start1 + (k + 1)) / 8) = (start1 + (k + 1)) / 8 := by omega
  have hjS : R0 ≤ (start1 + (k + 1)) / 8 := by dsimp only [R0, start1]; omega
  have hlog : A27AScale17Edges.logBin (nodeX1 (k + 1)) = (start1 + (k + 1)) / 8 := by rw [logBin17_nodeX1 hk']
  rw [hjS_eq] at hok
  rw [hce _ hjS hlog, hnz, hsl]
  exact okHiOne_arith (by decide) hphi hqM hcM hqMp hok

theorem S1_chkBlkS_sound {q qMulV cMulV E E0 phi regW loLineW hiLineW b : ℕ}
    {nzF slF : ℕ → ℕ} {ceLoF ceHiF : ℕ → ℤ}
    (hphi : q.totient = phi) (hqM : A27AIntegerNode.qMul q = qMulV) (hcM : A27AIntegerNode.cMul q = cMulV) (hqMp : 0 < qMulV)
    (hreg : ∀ i, 39 ≤ nodeX1 i / B0 → nodeX1 i / B0 ≤ 405 →
      (∀ j, R0 ≤ j → A27AScale17Edges.logBin (nodeX1 i) = j →
        ceLoF i = ((Nat.add (Nat.mul (nodeX1 i) (Nat.mul (Nat.sub j R0) (unpackRegFrom regW (nodeX1 i / B0)).il)) (unpackRegFrom regW (nodeX1 i / B0)).oHiNeg : ℕ) : ℤ)) ∧
      (∀ j, R0 ≤ j → A27AScale17Edges.logBin (nodeX1 i) = j →
        ceHiF i = ((Nat.add (Nat.mul (nodeX1 i) (Nat.mul (Nat.sub (Nat.add j 1) R0) (unpackRegFrom regW (nodeX1 i / B0)).iu)) (unpackRegFrom regW (nodeX1 i / B0)).oLoNeg : ℕ) : ℤ)) ∧
      nzF i = (unpackRegFrom regW (nodeX1 i / B0)).nz ∧
      slF i = (unpackRegFrom regW (nodeX1 i / B0)).sumLogNz)
    (_hb : b < S1_nBlks) (hok : S1_chkBlkS qMulV cMulV E E0 phi regW loLineW hiLineW b = true) :
    S1_blkFitS loLineW b = true ∧ S1_blkFitS hiLineW b = true ∧
    ∀ r < min S1_linL (S1_nLin - b * S1_linL),
      targetLo 8 1 q E E0 (start1 + (b * S1_linL + r)) (nzF (b * S1_linL + r)) (slF (b * S1_linL + r)) (nodeX1 (b * S1_linL + r + 1)) (nodeX1 (b * S1_linL + r)) (ceLoF (b * S1_linL + r))
        ≤ (linBlk loLineW b r : ℤ) - (2 ^ 86 : ℤ) ∧
      (linBlk hiLineW b r : ℤ) - (2 ^ 86 : ℤ)
        ≤ targetHi 8 1 q E E0 (start1 + (b * S1_linL + r + 1)) (nzF (b * S1_linL + r + 1)) (slF (b * S1_linL + r + 1)) (nodeX1 (b * S1_linL + r)) (ceHiF (b * S1_linL + r + 1)) := by
  have hg := chkBlkG_sound (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) table0_conv table0_quad hok
  refine ⟨hg.1, hg.2.1, fun r hr => ?_⟩
  obtain ⟨hdL1, hdL2, hdU1, hdU2, hLo, hHi⟩ := hg.2.2 r hr
  set k := b * S1_linL + r
  have hk_lt : k < nodes1 - 1 := by
    have hlt_sub : r < S1_nLin - b * S1_linL := lt_of_lt_of_le hr (Nat.min_le_right _ _)
    have h1 : k < S1_nLin := Nat.add_lt_of_lt_sub' hlt_sub
    exact h1.trans (by decide : S1_nLin < nodes1 - 1)
  have hl_eq : A27AEdgeTable.ceilProd (anchor (1 * (start1 + k) / 256)).1 (table0 (1 * (start1 + k) % 256)).1 = nodeX1 k := by
    unfold nodeX1 edge; simp
  have hjU_eq : 1 * (start1 + k) + 1 = 1 * (start1 + (k + 1)) := by ring
  have hu_eq : A27AEdgeTable.ceilProd (anchor ((1 * (start1 + k) + 1) / 256)).1 (table0 ((1 * (start1 + k) + 1) % 256)).1 = nodeX1 (k + 1) := by
    rw [hjU_eq]; unfold nodeX1 edge; simp
  rw [hl_eq] at hdL1 hdL2 hLo hHi
  rw [hu_eq] at hdU1 hdU2 hLo hHi
  have hrk := hreg k hdL1 hdL2
  have hrk1 := hreg (k + 1) hdU1 hdU2
  refine ⟨S1_okLoS_sound hphi hqM hcM hqMp hk_lt hdL1 hdL2 hrk.1 hrk.2.2.1 hrk.2.2.2 ?_,
          S1_okHiS_sound hphi hqM hcM hqMp hk_lt hdU1 hdU2 hrk1.2.1 hrk1.2.2.1 hrk1.2.2.2 ?_⟩
  · simpa only [one_mul] using hLo
  · rw [hjU_eq] at hHi; simpa only [one_mul] using hHi

def S1_rampP (n : ℕ) : ℕ := packTree 96 7 n 0 id

def S1_blkWordPhase (r0 onesP rampP linW : ℕ) (b : ℕ) : ℕ :=
  bindN (linW >>> (Nat.mul 160 b)) fun e =>
  bindN (e &&& M96) fun a =>
  bindN ((e >>> 96) &&& M63) fun d =>
  let neg := (e >>> 159) &&& 1
  let mp := min 128 (Nat.sub 603609 (Nat.mul b 128))
  let d4 := Nat.mul 4 d
  if mp == 128 then
    if neg == 0 then Nat.add (Nat.mul (Nat.add a (Nat.mul d r0)) onesP) (Nat.mul d4 rampP)
    else Nat.sub (Nat.mul (Nat.sub a (Nat.mul d r0)) onesP) (Nat.mul d4 rampP)
  else
    bindN (ones 96 mp) fun om =>
    bindN (S1_rampP mp) fun rm =>
    if neg == 0 then Nat.add (Nat.mul (Nat.add a (Nat.mul d r0)) om) (Nat.mul d4 rm)
    else Nat.sub (Nat.mul (Nat.sub a (Nat.mul d r0)) om) (Nat.mul d4 rm)

private theorem S1_mul_rampP_eq_packed {m : ℕ} (hm : m ≤ 128) (d : ℕ) :
    d * S1_rampP m = packed 96 m (fun r => d * r) := by
  unfold S1_rampP
  rw [packTree_eq 96 7 m 0 id (by omega)]
  unfold packed A27AWords.word; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; simp [mul_assoc]

private theorem S1_lin_pack_add_P {m : ℕ} (hm : m ≤ 128) (a d : ℕ) :
    Nat.add (Nat.mul a (ones 96 m)) (Nat.mul d (S1_rampP m)) = packed 96 m (fun r => Nat.add a (Nat.mul d r)) := by
  change a * ones 96 m + d * S1_rampP m = packed 96 m (fun r => a + d * r)
  rw [mul_ones_eq_packed, S1_mul_rampP_eq_packed hm, pack_add]

private theorem S1_lin_pack_sub_P {m : ℕ} (hm : m ≤ 128) {a d : ℕ} (hle : ∀ r < m, d * r ≤ a) :
    Nat.sub (Nat.mul a (ones 96 m)) (Nat.mul d (S1_rampP m)) = packed 96 m (fun r => Nat.sub a (Nat.mul d r)) := by
  change a * ones 96 m - d * S1_rampP m = packed 96 m (fun r => a - d * r)
  apply Eq.symm; apply Nat.eq_sub_of_add_eq
  rw [S1_mul_rampP_eq_packed hm, pack_add, mul_ones_eq_packed]
  apply same_pack; intro r hr; exact Nat.sub_add_cancel (hle r hr)

private theorem S1_blkFit_phase_spec {linW b r0 : ℕ} (hr0 : r0 < 4) (hf : S1_blkFitS linW b = true) :
    S1_blkWordPhase r0 (ones 96 128) (S1_rampP 128) linW b =
      packed 96 (min 128 (603609 - b * 128)) (fun j => linBlk linW b (4 * j + r0)) := by
  unfold S1_blkFitS blkFit at hf; simp only [bindN_eq] at hf
  set e := linW >>> (Nat.mul 160 b)
  set a := e &&& M96; set d := (e >>> 96) &&& M63; set neg := (e >>> 159) &&& 1
  set mp := min 128 (Nat.sub 603609 (Nat.mul b 128))
  have hmp_le : mp ≤ 128 := Nat.min_le_left _ _
  have hm_eq : min S1_linL (Nat.sub S1_nLin (Nat.mul b S1_linL)) = 4 * mp := by
    change min 512 (2414436 - b * 512) = 4 * min 128 (603609 - b * 128); omega
  have hblk_rw : S1_blkWordPhase r0 (ones 96 128) (S1_rampP 128) linW b =
      if neg == 0 then Nat.add (Nat.mul (Nat.add a (Nat.mul d r0)) (ones 96 mp)) (Nat.mul (Nat.mul 4 d) (S1_rampP mp))
      else Nat.sub (Nat.mul (Nat.sub a (Nat.mul d r0)) (ones 96 mp)) (Nat.mul (Nat.mul 4 d) (S1_rampP mp)) := by
    unfold S1_blkWordPhase; simp only [bindN_eq]
    change (if (mp == 128) = true then
        if (neg == 0) = true then Nat.add (Nat.mul (Nat.add a (Nat.mul d r0)) (ones 96 128)) (Nat.mul (Nat.mul 4 d) (S1_rampP 128))
        else Nat.sub (Nat.mul (Nat.sub a (Nat.mul d r0)) (ones 96 128)) (Nat.mul (Nat.mul 4 d) (S1_rampP 128))
      else
        if (neg == 0) = true then Nat.add (Nat.mul (Nat.add a (Nat.mul d r0)) (ones 96 mp)) (Nat.mul (Nat.mul 4 d) (S1_rampP mp))
        else Nat.sub (Nat.mul (Nat.sub a (Nat.mul d r0)) (ones 96 mp)) (Nat.mul (Nat.mul 4 d) (S1_rampP mp))) = _
    by_cases hml : mp = 128
    · rw [hml, ite_eq_left (by simp)]
    · rw [ite_eq_right (by simp [hml])]
  rw [hblk_rw]
  by_cases hn0 : (neg == 0) = true
  · simp only [hn0, ↓reduceIte]
    rw [S1_lin_pack_add_P hmp_le]; apply same_pack; intro j _
    unfold linBlk; rw [ite_eq_left hn0]
    change (a + d * r0) + (4 * d) * j = a + d * (4 * j + r0); ring
  · simp only [hn0, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hf ⊢
    obtain ⟨hdle, _⟩ := hf
    rw [hm_eq] at hdle
    change d * (4 * mp - 1) ≤ a at hdle
    have hle_j : ∀ j < mp, (4 * d) * j ≤ a - d * r0 := fun j hj => by
      have h1 : d * (4 * j + r0) ≤ d * (4 * mp - 1) := Nat.mul_le_mul_left d (by omega)
      have h2 : d * r0 + (4 * d) * j = d * (4 * j + r0) := by ring
      omega
    rw [S1_lin_pack_sub_P hmp_le (a := Nat.sub a (Nat.mul d r0)) (d := Nat.mul 4 d) hle_j]; apply same_pack; intro j _
    unfold linBlk; rw [ite_eq_right hn0]
    change (a - d * r0) - (4 * d) * j = a - d * (4 * j + r0)
    rw [Nat.sub_sub, show d * r0 + (4 * d) * j = d * (4 * j + r0) by ring]

private theorem S1_packed_blocks_phase_eq (r0 linW : ℕ) :
    ∀ B ≤ S1_nBlks,
      packed (96 * 128) B (fun b => packed 96 (min 128 (603609 - b * 128)) (fun j => linBlk linW b (4 * j + r0))) =
      packed 96 (min (B * 128) 603609) (fun m => linBlk linW (m / 128) (4 * (m % 128) + r0))
  | 0, _ => by unfold packed A27AWords.word; simp only [Finset.range_zero, Finset.sum_empty, Nat.zero_mul, Nat.zero_min]
  | B + 1, hB => by
    have hBL : B * 128 < 603609 := by dsimp only [S1_nBlks] at hB; omega
    have hminB : min (B * 128) 603609 = B * 128 := Nat.min_eq_left hBL.le
    have hminS : min ((B + 1) * 128) 603609 = B * 128 + min 128 (603609 - B * 128) := by
      have : (B + 1) * 128 = B * 128 + 128 := by ring
      rw [this]; omega
    have ih := S1_packed_blocks_phase_eq r0 linW B (by omega)
    rw [hminB] at ih
    rw [hminS, packed_split 96 (B * 128) (min 128 (603609 - B * 128)), ← ih]
    unfold packed A27AWords.word; rw [Finset.sum_range_succ]
    apply congrArg (fun z => (∑ x ∈ range B, (∑ i ∈ range (min 128 (603609 - x * 128)), linBlk linW x (4 * i + r0) * (2 ^ 96) ^ i) * (2 ^ (96 * 128)) ^ x) + z)
    rw [pow_mul, ← pow_mul, Nat.mul_comm 128 B]
    apply congrArg (fun z => z * (2 ^ 96) ^ (B * 128))
    apply Finset.sum_congr rfl; intro j hj; dsimp only
    have hjL : j < 128 := lt_of_lt_of_le (mem_range.mp hj) (Nat.min_le_left _ _)
    have hdiv : (B * 128 + j) / 128 = B := by omega
    have hmod : (B * 128 + j) % 128 = j := by omega
    rw [hdiv, hmod]

theorem S1_chkLastS_sound {q qMulV cMulV E E0 phi regW lastLoV lastHiV : ℕ}
    {nzF slF : ℕ → ℕ} {ceLoF ceHiF : ℕ → ℤ}
    (hphi : q.totient = phi) (hqM : A27AIntegerNode.qMul q = qMulV) (hcM : A27AIntegerNode.cMul q = cMulV) (hqMp : 0 < qMulV)
    (hreg : ∀ i, 39 ≤ nodeX1 i / B0 → nodeX1 i / B0 ≤ 405 →
      (∀ j, R0 ≤ j → A27AScale17Edges.logBin (nodeX1 i) = j →
        ceLoF i = ((Nat.add (Nat.mul (nodeX1 i) (Nat.mul (Nat.sub j R0) (unpackRegFrom regW (nodeX1 i / B0)).il)) (unpackRegFrom regW (nodeX1 i / B0)).oHiNeg : ℕ) : ℤ)) ∧
      (∀ j, R0 ≤ j → A27AScale17Edges.logBin (nodeX1 i) = j →
        ceHiF i = ((Nat.add (Nat.mul (nodeX1 i) (Nat.mul (Nat.sub (Nat.add j 1) R0) (unpackRegFrom regW (nodeX1 i / B0)).iu)) (unpackRegFrom regW (nodeX1 i / B0)).oLoNeg : ℕ) : ℤ)) ∧
      nzF i = (unpackRegFrom regW (nodeX1 i / B0)).nz ∧
      slF i = (unpackRegFrom regW (nodeX1 i / B0)).sumLogNz)
    (hok : S1_chkLastS qMulV cMulV E E0 phi regW lastLoV lastHiV = true) :
    lastLoV < A27ACompare.half ∧ lastHiV < A27ACompare.half ∧
    targetLo 8 1 q E E0 (start1 + S1_nLin) (nzF S1_nLin) (slF S1_nLin) (nodeX1 (S1_nLin + 1)) (nodeX1 S1_nLin) (ceLoF S1_nLin)
      ≤ (lastLoV : ℤ) - (2 ^ 86 : ℤ) ∧
    (lastHiV : ℤ) - (2 ^ 86 : ℤ)
      ≤ targetHi 8 1 q E E0 (start1 + (S1_nLin + 1)) (nzF (S1_nLin + 1)) (slF (S1_nLin + 1)) (nodeX1 S1_nLin) (ceHiF (S1_nLin + 1)) := by
  unfold S1_chkLastS at hok; simp only [bindN_eq] at hok
  set l := nodeX1 S1_nLin; set u := nodeX1 (Nat.add S1_nLin 1)
  set dL := Nat.div l B0; set dU := Nat.div u B0
  have hd_ok : (Nat.blt dL 39 || Nat.blt 405 dL || Nat.blt dU 39 || Nat.blt 405 dU) = false := by
    cases hc : (Nat.blt dL 39 || Nat.blt 405 dL || Nat.blt dU 39 || Nat.blt 405 dU); rfl; simp [hc] at hok
  rw [hd_ok] at hok; simp only [Bool.false_eq_true, ↓reduceIte] at hok
  have hdL1 : 39 ≤ dL := by by_contra hc; have : Nat.blt dL 39 = true := Nat.blt_eq.mpr (by omega); simp [this] at hd_ok
  have hdL2 : dL ≤ 405 := by by_contra hc; have : Nat.blt 405 dL = true := Nat.blt_eq.mpr (by omega); simp [this] at hd_ok
  have hdU1 : 39 ≤ dU := by by_contra hc; have : Nat.blt dU 39 = true := Nat.blt_eq.mpr (by omega); simp [this] at hd_ok
  have hdU2 : dU ≤ 405 := by by_contra hc; have : Nat.blt 405 dU = true := Nat.blt_eq.mpr (by omega); simp [this] at hd_ok
  set w := if Nat.ble (10 ^ 10) l then l else 10 ^ 10
  set v := if Nat.ble u (10 ^ 11) then u else 10 ^ 11
  have hw_eq : w = max (nodeX1 S1_nLin) (10 ^ 10) := by
    dsimp only [w, l]; by_cases h : 10 ^ 10 ≤ nodeX1 S1_nLin
    · rw [ite_eq_left (Nat.ble_eq.mpr h), max_eq_left h]
    · have hbf : Nat.ble (10 ^ 10) (nodeX1 S1_nLin) = false := by cases hc : Nat.ble (10 ^ 10) (nodeX1 S1_nLin); rfl; exact absurd (Nat.ble_eq.mp hc) h
      rw [ite_eq_right (by rw [hbf]; decide), max_eq_right (Nat.le_of_not_ge h)]
  have hv_eq : v = min (nodeX1 (S1_nLin + 1)) (10 ^ 11) := by
    dsimp only [v, u]; by_cases h : nodeX1 (S1_nLin + 1) ≤ 10 ^ 11
    · rw [ite_eq_left (Nat.ble_eq.mpr h), min_eq_left h]
    · have hbf : Nat.ble (nodeX1 (S1_nLin + 1)) (10 ^ 11) = false := by cases hc : Nat.ble (nodeX1 (S1_nLin + 1)) (10 ^ 11); rfl; exact absurd (Nat.ble_eq.mp hc) h
      rw [ite_eq_right (by rw [hbf]; decide), min_eq_right (Nat.le_of_not_ge h)]
  set sq := sqrtInit w
  have hsq_chk : Nat.ble (Nat.mul sq sq) w = true ∧ Nat.blt w (Nat.mul (sq + 1) (sq + 1)) = true := by
    cases hc : (Nat.ble (Nat.mul sq sq) w && Nat.blt w (Nat.mul (sq + 1) (sq + 1)))
    · rw [hc] at hok; simp at hok
    · exact Bool.and_eq_true_iff.mp hc
  rw [Bool.and_eq_true_iff.mpr hsq_chk] at hok
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hok
  have hsq_eq : sq = Nat.sqrt (max (nodeX1 S1_nLin) (10 ^ 10)) := by
    rw [← hw_eq]; exact Nat.eq_sqrt.mpr ⟨Nat.ble_eq.mp hsq_chk.1, Nat.blt_eq.mp hsq_chk.2⟩
  have hjU_eq : Nat.add (Nat.add start1 S1_nLin) 1 = start1 + (S1_nLin + 1) := by change start1 + S1_nLin + 1 = _; ring
  have hk_lt : S1_nLin < nodes1 - 1 := by decide
  obtain ⟨⟨⟨hl, hh⟩, hL⟩, hH⟩ := hok
  have hrL := hreg S1_nLin hdL1 hdL2
  have hrU := hreg (S1_nLin + 1) hdU1 hdU2
  exact ⟨Nat.blt_eq.mp hl, Nat.blt_eq.mp hh,
    S1_okLoS_sound hphi hqM hcM hqMp hk_lt hdL1 hdL2 hrL.1 hrL.2.2.1 hrL.2.2.2 (by rw [← hsq_eq, ← hv_eq]; exact hL),
    S1_okHiS_sound hphi hqM hcM hqMp hk_lt hdU1 hdU2 hrU.2.1 hrU.2.2.1 hrU.2.2.2 (by rw [← hsq_eq, ← hw_eq, ← hjU_eq]; exact hH)⟩

abbrev S1_LinSpec (q E E0 loLineW hiLineW lastLoV lastHiV : ℕ) (nzF slF : ℕ → ℕ) (ceLoF ceHiF : ℕ → ℤ) : Prop :=
  (∀ b < S1_nBlks, S1_blkFitS loLineW b = true) ∧
  (∀ b < S1_nBlks, S1_blkFitS hiLineW b = true) ∧
  (∀ k < nodes1 - 1, S1_linAtS loLineW lastLoV k < A27ACompare.half) ∧
  (∀ k < nodes1 - 1, S1_linAtS hiLineW lastHiV k < A27ACompare.half) ∧
  (∀ k < nodes1 - 1, targetLo 8 1 q E E0 (start1 + k) (nzF k) (slF k) (nodeX1 (k + 1)) (nodeX1 k) (ceLoF k) ≤ (S1_linAtS loLineW lastLoV k : ℤ) - (2 ^ 86 : ℤ)) ∧
  (∀ k < nodes1 - 1, (S1_linAtS hiLineW lastHiV k : ℤ) - (2 ^ 86 : ℤ) ≤ targetHi 8 1 q E E0 (start1 + (k + 1)) (nzF (k + 1)) (slF (k + 1)) (nodeX1 k) (ceHiF (k + 1)))

theorem S1_linSpecS {q qMulV cMulV E E0 phi regW loLineW hiLineW lastLoV lastHiV : ℕ}
    {nzF slF : ℕ → ℕ} {ceLoF ceHiF : ℕ → ℤ}
    (hphi : q.totient = phi) (hqM : A27AIntegerNode.qMul q = qMulV) (hcM : A27AIntegerNode.cMul q = cMulV) (hqMp : 0 < qMulV)
    (hreg : ∀ i, 39 ≤ nodeX1 i / B0 → nodeX1 i / B0 ≤ 405 →
      (∀ j, R0 ≤ j → A27AScale17Edges.logBin (nodeX1 i) = j →
        ceLoF i = ((Nat.add (Nat.mul (nodeX1 i) (Nat.mul (Nat.sub j R0) (unpackRegFrom regW (nodeX1 i / B0)).il)) (unpackRegFrom regW (nodeX1 i / B0)).oHiNeg : ℕ) : ℤ)) ∧
      (∀ j, R0 ≤ j → A27AScale17Edges.logBin (nodeX1 i) = j →
        ceHiF i = ((Nat.add (Nat.mul (nodeX1 i) (Nat.mul (Nat.sub (Nat.add j 1) R0) (unpackRegFrom regW (nodeX1 i / B0)).iu)) (unpackRegFrom regW (nodeX1 i / B0)).oLoNeg : ℕ) : ℤ)) ∧
      nzF i = (unpackRegFrom regW (nodeX1 i / B0)).nz ∧
      slF i = (unpackRegFrom regW (nodeX1 i / B0)).sumLogNz)
    (hblks : ∀ b < S1_nBlks, S1_chkBlkS qMulV cMulV E E0 phi regW loLineW hiLineW b = true)
    (hlast_ok : S1_chkLastS qMulV cMulV E E0 phi regW lastLoV lastHiV = true) :
    S1_LinSpec q E E0 loLineW hiLineW lastLoV lastHiV nzF slF ceLoF ceHiF := by
  have hbs : ∀ b < S1_nBlks, _ := fun b hb => S1_chkBlkS_sound hphi hqM hcM hqMp hreg hb (hblks b hb)
  have hfitL : ∀ b < S1_nBlks, S1_blkFitS loLineW b = true := fun b hb => (hbs b hb).1
  have hfitH : ∀ b < S1_nBlks, S1_blkFitS hiLineW b = true := fun b hb => (hbs b hb).2.1
  have hlast := S1_chkLastS_sound hphi hqM hcM hqMp hreg hlast_ok
  refine ⟨hfitL, hfitH,
    fun k hk => linAt_lt_half (by decide) (by decide) hfitL hlast.1 hk,
    fun k hk => linAt_lt_half (by decide) (by decide) hfitH hlast.2.1 hk,
    fun k hk => ?_, fun k hk => ?_⟩
  · unfold S1_linAtS linAt
    by_cases hkl : k < S1_nLin
    · rw [ite_eq_left hkl]
      have hb : k / S1_linL < S1_nBlks := by dsimp only [S1_nBlks, S1_linL, S1_nLin] at hkl ⊢; omega
      have hdm : (k / S1_linL) * S1_linL + k % S1_linL = k := by
        have := Nat.div_add_mod k S1_linL; rw [Nat.mul_comm] at this; exact this
      have hr : k % S1_linL < min S1_linL (S1_nLin - (k / S1_linL) * S1_linL) := by
        have h1 : k % S1_linL < S1_linL := Nat.mod_lt k (by decide); omega
      have h := ((hbs (k / S1_linL) hb).2.2 (k % S1_linL) hr).1
      rwa [hdm] at h
    · rw [ite_eq_right hkl]
      have heq : k = S1_nLin := by dsimp only [S1_nLin, nodes1] at hkl hk ⊢; omega
      subst heq; exact hlast.2.2.1
  · unfold S1_linAtS linAt
    by_cases hkl : k < S1_nLin
    · rw [ite_eq_left hkl]
      have hb : k / S1_linL < S1_nBlks := by dsimp only [S1_nBlks, S1_linL, S1_nLin] at hkl ⊢; omega
      have hdm : (k / S1_linL) * S1_linL + k % S1_linL = k := by
        have := Nat.div_add_mod k S1_linL; rw [Nat.mul_comm] at this; exact this
      have hr : k % S1_linL < min S1_linL (S1_nLin - (k / S1_linL) * S1_linL) := by
        have h1 : k % S1_linL < S1_linL := Nat.mod_lt k (by decide); omega
      have h := ((hbs (k / S1_linL) hb).2.2 (k % S1_linL) hr).2
      rwa [hdm] at h
    · rw [ite_eq_right hkl]
      have heq : k = S1_nLin := by dsimp only [S1_nLin, nodes1] at hkl hk ⊢; omega
      subst heq; exact hlast.2.2.2

def S1_buildLinTabPhase (r0 linW lastV : ℕ) : ℕ :=
  bindN (ones 96 128) fun onesP =>
  bindN (S1_rampP 128) fun rampP =>
  bindN (packTree (96 * 128) S1_dBlks S1_nBlks 0 (S1_blkWordPhase r0 onesP rampP linW)) fun body =>
  if r0 == 0 then Nat.add body (lastV <<< (96 * 603609)) else body

theorem S1_buildLinTabPhase_eq {r0 linW lastV : ℕ} (hr0 : r0 < 4)
    (hfit : ∀ b < S1_nBlks, S1_blkFitS linW b = true) :
    S1_buildLinTabPhase r0 linW lastV =
      packed 96 (if r0 = 0 then 603610 else 603609) (fun m => S1_linAtS linW lastV (4 * m + r0)) := by
  unfold S1_buildLinTabPhase; simp only [bindN_eq]
  rw [packTree_eq (96 * 128) S1_dBlks S1_nBlks 0 _ (by decide)]
  have h1 : packed (96 * 128) S1_nBlks (fun b => S1_blkWordPhase r0 (ones 96 128) (S1_rampP 128) linW (0 + b)) =
      packed (96 * 128) S1_nBlks (fun b => packed 96 (min 128 (603609 - b * 128)) (fun j => linBlk linW b (4 * j + r0))) := by
    apply same_pack; intro b hb; rw [Nat.zero_add]; exact S1_blkFit_phase_spec hr0 (hfit b hb)
  rw [h1, S1_packed_blocks_phase_eq r0 linW S1_nBlks le_rfl]
  have hmin : min (S1_nBlks * 128) 603609 = 603609 := by decide
  rw [hmin]
  have hfirst : packed 96 603609 (fun m => linBlk linW (m / 128) (4 * (m % 128) + r0)) =
      packed 96 603609 (fun m => S1_linAtS linW lastV (4 * m + r0)) := by
    apply same_pack; intro m hm; unfold S1_linAtS linAt
    have hlt : 4 * m + r0 < S1_nLin := by dsimp only [S1_nLin]; omega
    rw [ite_eq_left hlt]
    have hdiv : (4 * m + r0) / S1_linL = m / 128 := by dsimp only [S1_linL]; omega
    have hmod : (4 * m + r0) % S1_linL = 4 * (m % 128) + r0 := by dsimp only [S1_linL]; omega
    rw [hdiv, hmod]
  rw [hfirst]
  by_cases h0 : r0 = 0
  · subst h0; simp only [beq_self_eq_true, ↓reduceIte]
    rw [show (603610 : ℕ) = 603609 + 1 by decide, packed_split 96 603609 1]
    have hlast : packed 96 1 (fun i => S1_linAtS linW lastV (4 * (603609 + i) + 0)) = lastV := by
      unfold packed A27AWords.word S1_linAtS linAt; simp [S1_nLin]
    rw [hlast]; change packed 96 603609 _ + lastV <<< (96 * 603609) = _; rw [shl_mul_eq]
  · simp only [beq_eq_false_iff_ne.mpr h0, Bool.false_eq_true, ↓reduceIte, h0]

noncomputable def comb4 (a b c d : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight (Nat.add (Nat.add a (Nat.shiftLeft b (Nat.mul (24 * bankBins) (Nat.shiftLeft 1 8)))) (Nat.shiftLeft (Nat.add c (Nat.shiftLeft d (Nat.mul (24 * bankBins) (Nat.shiftLeft 1 8)))) (Nat.mul (24 * bankBins) (Nat.shiftLeft 1 9)))) (Nat.mul 24 o0))
    (Nat.sub (Nat.shiftLeft 1 (Nat.mul 24 n1)) 1)

private abbrev E_20 (u : ℕ) := { x : ℕ // x = expRow u }

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def er20_0 : E_20 0 := by refine ⟨?v, haveI _x : ?v = comb4 qr0a.1 qr0b.1 qr0c.1 qr0d.1 := (by conv => rhs; whnf); ?_⟩; decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def er20_1 : E_20 1 := by refine ⟨?v, haveI _x : ?v = comb4 qr1a.1 qr1b.1 qr1c.1 qr1d.1 := (by conv => rhs; whnf); ?_⟩; decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def er20_2 : E_20 2 := by refine ⟨?v, haveI _x : ?v = comb4 qr2a.1 qr2b.1 qr2c.1 qr2d.1 := (by conv => rhs; whnf); ?_⟩; decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def er20_3 : E_20 3 := by refine ⟨?v, haveI _x : ?v = comb4 qr3a.1 qr3b.1 qr3c.1 qr3d.1 := (by conv => rhs; whnf); ?_⟩; decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def er20_4 : E_20 4 := by refine ⟨?v, haveI _x : ?v = comb4 qr4a.1 qr4b.1 qr4c.1 qr4d.1 := (by conv => rhs; whnf); ?_⟩; decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def er20_5 : E_20 5 := by refine ⟨?v, haveI _x : ?v = comb4 qr5a.1 qr5b.1 qr5c.1 qr5d.1 := (by conv => rhs; whnf); ?_⟩; decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def er20_6 : E_20 6 := by refine ⟨?v, haveI _x : ?v = comb4 qr6a.1 qr6b.1 qr6c.1 qr6d.1 := (by conv => rhs; whnf); ?_⟩; decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def er20_7 : E_20 7 := by refine ⟨?v, haveI _x : ?v = comb4 qr7a.1 qr7b.1 qr7c.1 qr7d.1 := (by conv => rhs; whnf); ?_⟩; decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def m96D : { x : ℕ // x = A27AW96.mask96 (nodes + 1) 24 } := by refine ⟨?v, haveI _x : ?v = A27AW96.mask96 (nodes + 1) 24 := (by conv => rhs; whnf); ?_⟩; decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def ones96D : { x : ℕ // x = ones 96 nodes } := by refine ⟨?v, haveI _x : ?v = ones 96 nodes := (by conv => rhs; whnf); ?_⟩; decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def ramp96D : { x : ℕ // x = fastLetChunks 17 5 0 ones96D.1 } := by refine ⟨?v, haveI _x : ?v = fastLetChunks 17 5 0 ones96D.1 := (by conv => rhs; whnf); ?_⟩; decide +kernel

theorem ramp96D_eq : ramp96D.1 = fastApply ones96D.1 (fastMasksAux 96 deg 1) 0 := by
  rw [ramp96D.2, ones96D.2]
  exact rampChunks_eq (by decide) (by decide)


/-! ### Shared Mod* evaluation & soundness helpers -/

def ex1 (m b v : ℕ) : ℕ × ℕ := extractK1G (4 * start) origin (len 1) m b v
def exK (m w b k v : ℕ) : LevelWin := extractKG (4 * start) origin m w b k (len k) v

def finLo (lw : LeafWin) : ℕ := finishLeafWinLoG nodes (4 * start) origin (len 2) (len 4) (len 6) biasLoPack.1 m96D.1 ones96D.1 ramp96D.1 (fastLetChunks 17 5 0) lw
def finHi (lw : LeafWin) : ℕ := finishLeafWinHiG nodes (4 * start) origin (len 3) (len 5) (len 7) biasHiPack.1 m96D.1 ones96D.1 ramp96D.1 (fastLetChunks 17 5 0) lw

def finChunk (g : ℕ → LeafWin) (a m : ℕ) : List (ℕ × ℕ) := mkList a m fun i => let lw := g i; (finLo lw, finHi lw)

theorem fLo {l : List (ℕ × ℕ)} {g : ℕ → LeafWin} {a m : ℕ} (j : ℕ) (hl : l = finChunk g a m) (hj : j < m := by decide) :
    g1 l j = finLo (g (a + j)) := by dsimp only [g1]; rw [hl, finChunk, mkList_getD _ a m _ j hj]

theorem fHi {l : List (ℕ × ℕ)} {g : ℕ → LeafWin} {a m : ℕ} (j : ℕ) (hl : l = finChunk g a m) (hj : j < m := by decide) :
    g2 l j = finHi (g (a + j)) := by dsimp only [g2]; rw [hl, finChunk, mkList_getD _ a m _ j hj]

def runLW {α : Type} (o : ℕ → Ops α) (d : ℕ) (get : α → ℕ → ℕ) (x : α) : List LeafWin :=
  bindZ mW_ext fun mL => bindZ mR_ext fun wM => bindZ (Nat.shiftLeft (ones 24 (len 2)) 23) fun b2 =>
  step1 o lenBits x fun v1 => bindZ (Nat.shiftRight b2 (Nat.mul 24 (len 2 - len 1))) fun b1 =>
  bindList bindPZ (mkList 0 d fun i => ex1 mL b1 (get v1 i)) fun c1 =>
  step2 o lenBits x fun v2 t2_3 =>
  bindList bindL1 (mkList 0 d fun i => exK mL wM b2 2 (get v2 i)) fun l2 =>
  step3 o lenBits x t2_3 fun v3 t3_5 => bindZ (Nat.shiftRight b2 (Nat.mul 24 (len 2 - len 3))) fun b3 =>
  bindList bindL1 (mkList 0 d fun i => exK mL wM b3 3 (get v3 i)) fun l3 =>
  step4 o lenBits t2_3 fun v4 t4_7 => bindZ (Nat.shiftRight b2 (Nat.mul 24 (len 2 - len 4))) fun b4 =>
  bindList bindL1 (mkList 0 d fun i => exK mL wM b4 4 (get v4 i)) fun l4 =>
  step5 o lenBits t2_3 t3_5 fun v5 => bindZ (Nat.shiftRight b2 (Nat.mul 24 (len 2 - len 5))) fun b5 =>
  bindList bindL1 (mkList 0 d fun i => exK mL wM b5 5 (get v5 i)) fun l5 =>
  step67 o lenBits t3_5 t4_7 fun v6 v7 => bindZ (Nat.shiftRight b2 (Nat.mul 24 (len 2 - len 6))) fun b6 =>
  bindList bindL1 (mkList 0 d fun i => exK mL wM b6 6 (get v6 i)) fun l6 =>
  bindZ (Nat.shiftRight b2 (Nat.mul 24 (len 2 - len 7))) fun b7 =>
  bindList bindL1 (mkList 0 d fun i => exK mL wM b7 7 (get v7 i)) fun l7 =>
  mkList 0 d fun i => mergeLevels (c1.getD i (0, 0)) (l2.getD i zeroL1) (l3.getD i zeroL1) (l4.getD i zeroL1) (l5.getD i zeroL1) (l6.getD i zeroL1) (l7.getD i zeroL1)

theorem runLW_ex {α : Type} {Y : ℕ → Type} [∀ M, CommRing (Y M)]
    (o : ℕ → Ops α) (c : ∀ M, α → Y M) (hg : ∀ N M, M ∣ 2 ^ N → Good (o N) (c M))
    (d : ℕ) (get : α → ℕ → ℕ) (x : α) {M1 M2 M3 M4 M5 M6 M7 : ℕ}
    (h1 : M1 = 2 ^ lenBits 1) (h2 : M2 = 2 ^ lenBits 2) (h3 : M3 = 2 ^ lenBits 3)
    (h4 : M4 = 2 ^ lenBits 4) (h5 : M5 = 2 ^ lenBits 5) (h6 : M6 = 2 ^ lenBits 6) (h7 : M7 = 2 ^ lenBits 7) :
    ∃ v1 v2 v3 v4 v5 v6 v7 : α,
      c M1 v1 = c M1 x ^ 1 ∧ c M2 v2 = c M2 x ^ 2 ∧ c M3 v3 = c M3 x ^ 3 ∧ c M4 v4 = c M4 x ^ 4 ∧
      c M5 v5 = c M5 x ^ 5 ∧ c M6 v6 = c M6 x ^ 6 ∧ c M7 v7 = c M7 x ^ 7 ∧
      ∀ i < d, (runLW o d get x).getD i dLW =
        extractLeafWin mW_ext mR_ext (bV 1) (bV 2) (bV 3) (bV 4) (bV 5) (bV 6) (bV 7)
          (get v1 i) (get v2 i) (get v3 i) (get v4 i) (get v5 i) (get v6 i) (get v7 i) := by
  generalize hr0 : runLW o d get x = r0
  have hr : r0 = runLW o d get x := hr0.symm
  unfold runLW at hr; simp only [bindZ_eq] at hr
  obtain ⟨v1, hc1, he1⟩ := step1_ex (Y := Y) o c lenBits hg x h1 _
  rw [he1] at hr; simp only [bindList_eq _ bindPZ_eq, bindList_eq _ bindL1_eq] at hr
  obtain ⟨v2, t2_3, hc2, ht2, he2⟩ := step2_ex (Y := Y) o c lenBits dec7_lenBits hg x h2 _
  rw [he2] at hr
  obtain ⟨v3, t3_5, hc3, ht3, he3⟩ := step3_ex (Y := Y) o c lenBits dec7_lenBits hg x t2_3 ht2 h3 _
  rw [he3] at hr
  obtain ⟨v4, t4_7, hc4, ht4, he4⟩ := step4_ex (Y := Y) o c lenBits dec7_lenBits hg x t2_3 ht2 h4 _
  rw [he4] at hr
  obtain ⟨v5, hc5, he5⟩ := step5_ex (Y := Y) o c lenBits dec7_lenBits hg x t2_3 t3_5 ht2 ht3 h5 _
  rw [he5] at hr
  obtain ⟨v6, v7, hc6, hc7, he67⟩ := step67_ex_poly (Y := Y) o c lenBits dec7_lenBits hg x t3_5 t4_7 ht3 ht4 h6 h7
  rw [he67] at hr
  rw [ones_shiftRight (by decide : len 1 ≤ len 2), ones_shiftRight (by decide : len 3 ≤ len 2),
      ones_shiftRight (by decide : len 4 ≤ len 2), ones_shiftRight (by decide : len 5 ≤ len 2),
      ones_shiftRight (by decide : len 6 ≤ len 2), ones_shiftRight (by decide : len 7 ≤ len 2), shl23_eq] at hr
  refine ⟨v1, v2, v3, v4, v5, v6, v7, hc1, hc2, hc3, hc4, hc5, hc6, hc7, fun i hi => ?_⟩
  rw [hr]; simp only [mkList_getD _ 0 d _ i hi, Nat.zero_add]
  dsimp only [ex1, exK, extractLeafWin]; exact mergeLevels_extract_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

def runS1 {α : Type} (o : ℕ → Ops α) (d : ℕ) (get : α → ℕ → ℕ) (x : α) : List (ℕ × ℕ) :=
  bindZ mW_ext fun mL => bindZ (Nat.shiftLeft (ones 24 (len 1)) 23) fun b1 =>
  step1 o lenBits x fun v1 => mkList 0 d fun i => ex1 mL b1 (get v1 i)

def runS2 {α : Type} (o : ℕ → Ops α) (d : ℕ) (get : α → ℕ → ℕ) (x : α) : α × List LevelWin :=
  bindZ mW_ext fun mL => bindZ mR_ext fun wM => bindZ (Nat.shiftLeft (ones 24 (len 2)) 23) fun b2 =>
  step2 o lenBits x fun v2 t2_3 => (t2_3, mkList 0 d fun i => exK mL wM b2 2 (get v2 i))

def runS3 {α : Type} (o : ℕ → Ops α) (d : ℕ) (get : α → ℕ → ℕ) (x t2_3 : α) : α × List LevelWin :=
  bindZ mW_ext fun mL => bindZ mR_ext fun wM => bindZ (Nat.shiftLeft (ones 24 (len 3)) 23) fun b3 =>
  step3 o lenBits x t2_3 fun v3 t3_5 => (t3_5, mkList 0 d fun i => exK mL wM b3 3 (get v3 i))

def runS2Half {β : Type} (so : ℕ → Ops β) (d : ℕ) (sget : β → ℕ → ℕ) (sqVal : β) : β × List LevelWin :=
  bindZ mW_ext fun mL => bindZ mR_ext fun wM => bindZ (Nat.shiftLeft (ones 24 (len 2)) 23) fun b2 =>
  (so (lenBits 2)).bind sqVal fun v => ((so (lenBits 3)).red v, mkList 0 d fun i => exK mL wM b2 2 (sget v i))

def runS3Half {α β : Type} (o : ℕ → Ops α) (so : ℕ → Ops β) (d : ℕ) (sget : β → ℕ → ℕ) (x : α) (mVal : α → β) : β × List LevelWin :=
  bindZ mW_ext fun mL => bindZ mR_ext fun wM => bindZ (Nat.shiftLeft (ones 24 (len 3)) 23) fun b3 =>
  (o (lenBits 3)).bind ((o (lenBits 3)).red x) fun x1_3 =>
  (so (lenBits 3)).bind (mVal x1_3) fun v => ((so (lenBits 5)).red v, mkList 0 d fun i => exK mL wM b3 3 (sget v i))

def runS47 {α : Type} (o : ℕ → Ops α) (d : ℕ) (get : α → ℕ → ℕ) (t2_3 t3_5 : α) : List LeafWinB :=
  bindZ mW_ext fun mL => bindZ mR_ext fun wM => bindZ (Nat.shiftLeft (ones 24 (len 4)) 23) fun b4 =>
  bindZ (Nat.shiftRight b4 (Nat.mul 24 (len 4 - len 5))) fun b5 =>
  bindZ (Nat.shiftRight b4 (Nat.mul 24 (len 4 - len 6))) fun b6 =>
  bindZ (Nat.shiftRight b4 (Nat.mul 24 (len 4 - len 7))) fun b7 =>
  chain7B3 o lenBits t2_3 t3_5 fun v4 v5 v6 v7 =>
  mkList 0 d fun i => extractLeafWinBG (4 * start) origin (len 4) (len 5) (len 6) (len 7) mL wM b4 b5 b6 b7 (get v4 i) (get v5 i) (get v6 i) (get v7 i)

theorem mkTPair {q M96 M1 M2 M3 M4 M5 M6 M7 lo hi : ℕ} (G : GroupSpec q)
    (hM96 : M96 = 2 ^ (96 * nodes))
    (hM1 : M1 = 2 ^ lenBits 1) (hM2 : M2 = 2 ^ lenBits 2) (hM3 : M3 = 2 ^ lenBits 3)
    (hM4 : M4 = 2 ^ lenBits 4) (hM5 : M5 = 2 ^ lenBits 5) (hM6 : M6 = 2 ^ lenBits 6) (hM7 : M7 = 2 ^ lenBits 7)
    (sgnF : ℕ → ℤ) (hsgn : ∀ c < G.size, |sgnF c| ≤ 1)
    (lw : LeafWin) {z1 z2 z3 z4 z5 z6 z7 : ℕ}
    (hz1 : ((z1 : ℕ) : ZMod M1) = sumK G 1 M1 sgnF) (hz2 : ((z2 : ℕ) : ZMod M2) = sumK G 2 M2 sgnF)
    (hz3 : ((z3 : ℕ) : ZMod M3) = sumK G 3 M3 sgnF) (hz4 : ((z4 : ℕ) : ZMod M4) = sumK G 4 M4 sgnF)
    (hz5 : ((z5 : ℕ) : ZMod M5) = sumK G 5 M5 sgnF) (hz6 : ((z6 : ℕ) : ZMod M6) = sumK G 6 M6 sgnF)
    (hz7 : ((z7 : ℕ) : ZMod M7) = sumK G 7 M7 sgnF)
    (hlw : lw = extractLeafWin mW_ext mR_ext (bV 1) (bV 2) (bV 3) (bV 4) (bV 5) (bV 6) (bV 7) z1 z2 z3 z4 z5 z6 z7)
    (hlo : lo = finLo lw) (hhi : hi = finHi lw) :
    tPair G M96 sgnF lo hi := by
  have hfl : ∀ z < 2 ^ (96 * (5 * 2 ^ 17)), fastLetChunks 17 5 0 z = A27AStride4Fast.fastLet 96 z deg 1 0 :=
    fun z hz => fastLetChunks_eq (by decide) hz
  have hlo' : lo = (finishLeafWin m96D.1 ones96D.1 ramp96D.1 (fastMasksAux 96 deg 1) lw).1 :=
    hlo.trans (finishLeafWinLoG_eq (by decide) ones96D.2 hfl lw)
  have hhi' : hi = (finishLeafWin m96D.1 ones96D.1 ramp96D.1 (fastMasksAux 96 deg 1) lw).2 :=
    hhi.trans (finishLeafWinHiG_eq (by decide) ones96D.2 hfl lw)
  rw [hlw] at hlo' hhi'
  have hfe := finishLeafWin_extract_cast hM96 rfl rfl m96D.2 ones96D.2 rfl (ramp96D_eq) (bV 1) (bV 2) (bV 3) (bV 4) (bV 5) (bV 6) (bV 7) z1 z2 z3 z4 z5 z6 z7
  have hcs := coordStep_cast G.res sgnF hsgn G.res_inj G.res_lt hM1 hM2 hM3 hM4 hM5 hM6 hM7 hM96 rfl rfl rfl rfl rfl rfl rfl
    (hz1.trans (eval_sum_cast G sgnF 1 hM1)) (hz2.trans (eval_sum_cast G sgnF 2 hM2))
    (hz3.trans (eval_sum_cast G sgnF 3 hM3)) (hz4.trans (eval_sum_cast G sgnF 4 hM4))
    (hz5.trans (eval_sum_cast G sgnF 5 hM5)) (hz6.trans (eval_sum_cast G sgnF 6 hM6))
    (hz7.trans (eval_sum_cast G sgnF 7 hM7))
  exact ⟨by rw [hlo']; exact hfe.1.trans hcs.1, by rw [hhi']; exact hfe.2.trans hcs.2⟩

end
end A27AHist20
