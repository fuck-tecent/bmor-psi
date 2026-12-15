import Conjectures.Erdos.P1045.FastCore
import Conjectures.Erdos.P1045.Small01
import Conjectures.Erdos.P1045.Small02
import Conjectures.Erdos.P1045.Small03
import Conjectures.Erdos.P1045.Small04
import Conjectures.Erdos.P1045.Small05
import Conjectures.Erdos.P1045.Small06
import Conjectures.Erdos.P1045.Small07
import Conjectures.Erdos.P1045.Small08
import Conjectures.Erdos.P1045.Small09
import Conjectures.Erdos.P1045.Small10
import Conjectures.Erdos.P1045.Small11
import Conjectures.Erdos.P1045.Small12
import Conjectures.Erdos.P1045.Small13
import Conjectures.Erdos.P1045.Small14
import Conjectures.Erdos.P1045.Small15
import Conjectures.Erdos.P1045.Small16
import Conjectures.Erdos.P1045.Small17
import Conjectures.Erdos.P1045.Small18
import Conjectures.Erdos.P1045.Small19
import Conjectures.Erdos.P1045.Small20
import Conjectures.Erdos.P1045.Small21
import Conjectures.Erdos.P1045.Small22
import Conjectures.Erdos.P1045.Small23
import Conjectures.Erdos.P1045.Small24

namespace Conjectures.Erdos.P1045.SmallAll

set_option maxRecDepth 65536 in
set_option maxHeartbeats 64000000 in
theorem small_all_odd : ∀ n, n % 2 = 1 → 5 ≤ n → n ≤ 323 → ∃ law plans, FastCore.checkSmall n law plans = true := by
  intro n odd lower upper
  suffices aux : ∀ index : Nat, index < 160 → ∃ law plans, FastCore.checkSmall (2*index+5) law plans = true by
    have eq : n = 2*((n-5)/2)+5 := by omega
    rw [eq]
    exact aux ((n-5)/2) (by omega)
  intro index
  match index with
  | 0 => exact fun _ => ⟨Small03.law_5, Small03.plans_5, Small03.small_5⟩
  | 1 => exact fun _ => ⟨Small12.law_7, Small12.plans_7, Small12.small_7⟩
  | 2 => exact fun _ => ⟨Small14.law_9, Small14.plans_9, Small14.small_9⟩
  | 3 => exact fun _ => ⟨Small02.law_11, Small02.plans_11, Small02.small_11⟩
  | 4 => exact fun _ => ⟨Small17.law_13, Small17.plans_13, Small17.small_13⟩
  | 5 => exact fun _ => ⟨Small22.law_15, Small22.plans_15, Small22.small_15⟩
  | 6 => exact fun _ => ⟨Small10.law_17, Small10.plans_17, Small10.small_17⟩
  | 7 => exact fun _ => ⟨Small06.law_19, Small06.plans_19, Small06.small_19⟩
  | 8 => exact fun _ => ⟨Small07.law_21, Small07.plans_21, Small07.small_21⟩
  | 9 => exact fun _ => ⟨Small24.law_23, Small24.plans_23, Small24.small_23⟩
  | 10 => exact fun _ => ⟨Small21.law_25, Small21.plans_25, Small21.small_25⟩
  | 11 => exact fun _ => ⟨Small08.law_27, Small08.plans_27, Small08.small_27⟩
  | 12 => exact fun _ => ⟨Small11.law_29, Small11.plans_29, Small11.small_29⟩
  | 13 => exact fun _ => ⟨Small09.law_31, Small09.plans_31, Small09.small_31⟩
  | 14 => exact fun _ => ⟨Small05.law_33, Small05.plans_33, Small05.small_33⟩
  | 15 => exact fun _ => ⟨Small23.law_35, Small23.plans_35, Small23.small_35⟩
  | 16 => exact fun _ => ⟨Small23.law_37, Small23.plans_37, Small23.small_37⟩
  | 17 => exact fun _ => ⟨Small05.law_39, Small05.plans_39, Small05.small_39⟩
  | 18 => exact fun _ => ⟨Small11.law_41, Small11.plans_41, Small11.small_41⟩
  | 19 => exact fun _ => ⟨Small09.law_43, Small09.plans_43, Small09.small_43⟩
  | 20 => exact fun _ => ⟨Small21.law_45, Small21.plans_45, Small21.small_45⟩
  | 21 => exact fun _ => ⟨Small22.law_47, Small22.plans_47, Small22.small_47⟩
  | 22 => exact fun _ => ⟨Small24.law_49, Small24.plans_49, Small24.small_49⟩
  | 23 => exact fun _ => ⟨Small07.law_51, Small07.plans_51, Small07.small_51⟩
  | 24 => exact fun _ => ⟨Small08.law_53, Small08.plans_53, Small08.small_53⟩
  | 25 => exact fun _ => ⟨Small10.law_55, Small10.plans_55, Small10.small_55⟩
  | 26 => exact fun _ => ⟨Small06.law_57, Small06.plans_57, Small06.small_57⟩
  | 27 => exact fun _ => ⟨Small17.law_59, Small17.plans_59, Small17.small_59⟩
  | 28 => exact fun _ => ⟨Small02.law_61, Small02.plans_61, Small02.small_61⟩
  | 29 => exact fun _ => ⟨Small12.law_63, Small12.plans_63, Small12.small_63⟩
  | 30 => exact fun _ => ⟨Small14.law_65, Small14.plans_65, Small14.small_65⟩
  | 31 => exact fun _ => ⟨Small13.law_67, Small13.plans_67, Small13.small_67⟩
  | 32 => exact fun _ => ⟨Small16.law_69, Small16.plans_69, Small16.small_69⟩
  | 33 => exact fun _ => ⟨Small15.law_71, Small15.plans_71, Small15.small_71⟩
  | 34 => exact fun _ => ⟨Small03.law_73, Small03.plans_73, Small03.small_73⟩
  | 35 => exact fun _ => ⟨Small04.law_75, Small04.plans_75, Small04.small_75⟩
  | 36 => exact fun _ => ⟨Small20.law_77, Small20.plans_77, Small20.small_77⟩
  | 37 => exact fun _ => ⟨Small01.law_79, Small01.plans_79, Small01.small_79⟩
  | 38 => exact fun _ => ⟨Small18.law_81, Small18.plans_81, Small18.small_81⟩
  | 39 => exact fun _ => ⟨Small19.law_83, Small19.plans_83, Small19.small_83⟩
  | 40 => exact fun _ => ⟨Small19.law_85, Small19.plans_85, Small19.small_85⟩
  | 41 => exact fun _ => ⟨Small18.law_87, Small18.plans_87, Small18.small_87⟩
  | 42 => exact fun _ => ⟨Small20.law_89, Small20.plans_89, Small20.small_89⟩
  | 43 => exact fun _ => ⟨Small01.law_91, Small01.plans_91, Small01.small_91⟩
  | 44 => exact fun _ => ⟨Small04.law_93, Small04.plans_93, Small04.small_93⟩
  | 45 => exact fun _ => ⟨Small03.law_95, Small03.plans_95, Small03.small_95⟩
  | 46 => exact fun _ => ⟨Small15.law_97, Small15.plans_97, Small15.small_97⟩
  | 47 => exact fun _ => ⟨Small14.law_99, Small14.plans_99, Small14.small_99⟩
  | 48 => exact fun _ => ⟨Small02.law_101, Small02.plans_101, Small02.small_101⟩
  | 49 => exact fun _ => ⟨Small12.law_103, Small12.plans_103, Small12.small_103⟩
  | 50 => exact fun _ => ⟨Small17.law_105, Small17.plans_105, Small17.small_105⟩
  | 51 => exact fun _ => ⟨Small16.law_107, Small16.plans_107, Small16.small_107⟩
  | 52 => exact fun _ => ⟨Small08.law_109, Small08.plans_109, Small08.small_109⟩
  | 53 => exact fun _ => ⟨Small13.law_111, Small13.plans_111, Small13.small_111⟩
  | 54 => exact fun _ => ⟨Small10.law_113, Small10.plans_113, Small10.small_113⟩
  | 55 => exact fun _ => ⟨Small06.law_115, Small06.plans_115, Small06.small_115⟩
  | 56 => exact fun _ => ⟨Small07.law_117, Small07.plans_117, Small07.small_117⟩
  | 57 => exact fun _ => ⟨Small21.law_119, Small21.plans_119, Small21.small_119⟩
  | 58 => exact fun _ => ⟨Small11.law_121, Small11.plans_121, Small11.small_121⟩
  | 59 => exact fun _ => ⟨Small22.law_123, Small22.plans_123, Small22.small_123⟩
  | 60 => exact fun _ => ⟨Small05.law_125, Small05.plans_125, Small05.small_125⟩
  | 61 => exact fun _ => ⟨Small23.law_127, Small23.plans_127, Small23.small_127⟩
  | 62 => exact fun _ => ⟨Small09.law_129, Small09.plans_129, Small09.small_129⟩
  | 63 => exact fun _ => ⟨Small22.law_131, Small22.plans_131, Small22.small_131⟩
  | 64 => exact fun _ => ⟨Small24.law_133, Small24.plans_133, Small24.small_133⟩
  | 65 => exact fun _ => ⟨Small24.law_135, Small24.plans_135, Small24.small_135⟩
  | 66 => exact fun _ => ⟨Small09.law_137, Small09.plans_137, Small09.small_137⟩
  | 67 => exact fun _ => ⟨Small21.law_139, Small21.plans_139, Small21.small_139⟩
  | 68 => exact fun _ => ⟨Small10.law_141, Small10.plans_141, Small10.small_141⟩
  | 69 => exact fun _ => ⟨Small23.law_143, Small23.plans_143, Small23.small_143⟩
  | 70 => exact fun _ => ⟨Small05.law_145, Small05.plans_145, Small05.small_145⟩
  | 71 => exact fun _ => ⟨Small07.law_147, Small07.plans_147, Small07.small_147⟩
  | 72 => exact fun _ => ⟨Small13.law_149, Small13.plans_149, Small13.small_149⟩
  | 73 => exact fun _ => ⟨Small11.law_151, Small11.plans_151, Small11.small_151⟩
  | 74 => exact fun _ => ⟨Small08.law_153, Small08.plans_153, Small08.small_153⟩
  | 75 => exact fun _ => ⟨Small06.law_155, Small06.plans_155, Small06.small_155⟩
  | 76 => exact fun _ => ⟨Small02.law_157, Small02.plans_157, Small02.small_157⟩
  | 77 => exact fun _ => ⟨Small16.law_159, Small16.plans_159, Small16.small_159⟩
  | 78 => exact fun _ => ⟨Small17.law_161, Small17.plans_161, Small17.small_161⟩
  | 79 => exact fun _ => ⟨Small04.law_163, Small04.plans_163, Small04.small_163⟩
  | 80 => exact fun _ => ⟨Small15.law_165, Small15.plans_165, Small15.small_165⟩
  | 81 => exact fun _ => ⟨Small19.law_167, Small19.plans_167, Small19.small_167⟩
  | 82 => exact fun _ => ⟨Small14.law_169, Small14.plans_169, Small14.small_169⟩
  | 83 => exact fun _ => ⟨Small01.law_171, Small01.plans_171, Small01.small_171⟩
  | 84 => exact fun _ => ⟨Small12.law_173, Small12.plans_173, Small12.small_173⟩
  | 85 => exact fun _ => ⟨Small01.law_175, Small01.plans_175, Small01.small_175⟩
  | 86 => exact fun _ => ⟨Small03.law_177, Small03.plans_177, Small03.small_177⟩
  | 87 => exact fun _ => ⟨Small20.law_179, Small20.plans_179, Small20.small_179⟩
  | 88 => exact fun _ => ⟨Small18.law_181, Small18.plans_181, Small18.small_181⟩
  | 89 => exact fun _ => ⟨Small03.law_183, Small03.plans_183, Small03.small_183⟩
  | 90 => exact fun _ => ⟨Small19.law_185, Small19.plans_185, Small19.small_185⟩
  | 91 => exact fun _ => ⟨Small20.law_187, Small20.plans_187, Small20.small_187⟩
  | 92 => exact fun _ => ⟨Small04.law_189, Small04.plans_189, Small04.small_189⟩
  | 93 => exact fun _ => ⟨Small02.law_191, Small02.plans_191, Small02.small_191⟩
  | 94 => exact fun _ => ⟨Small12.law_193, Small12.plans_193, Small12.small_193⟩
  | 95 => exact fun _ => ⟨Small14.law_195, Small14.plans_195, Small14.small_195⟩
  | 96 => exact fun _ => ⟨Small15.law_197, Small15.plans_197, Small15.small_197⟩
  | 97 => exact fun _ => ⟨Small17.law_199, Small17.plans_199, Small17.small_199⟩
  | 98 => exact fun _ => ⟨Small06.law_201, Small06.plans_201, Small06.small_201⟩
  | 99 => exact fun _ => ⟨Small18.law_203, Small18.plans_203, Small18.small_203⟩
  | 100 => exact fun _ => ⟨Small13.law_205, Small13.plans_205, Small13.small_205⟩
  | 101 => exact fun _ => ⟨Small16.law_207, Small16.plans_207, Small16.small_207⟩
  | 102 => exact fun _ => ⟨Small05.law_209, Small05.plans_209, Small05.small_209⟩
  | 103 => exact fun _ => ⟨Small10.law_211, Small10.plans_211, Small10.small_211⟩
  | 104 => exact fun _ => ⟨Small11.law_213, Small11.plans_213, Small11.small_213⟩
  | 105 => exact fun _ => ⟨Small21.law_215, Small21.plans_215, Small21.small_215⟩
  | 106 => exact fun _ => ⟨Small07.law_217, Small07.plans_217, Small07.small_217⟩
  | 107 => exact fun _ => ⟨Small24.law_219, Small24.plans_219, Small24.small_219⟩
  | 108 => exact fun _ => ⟨Small22.law_221, Small22.plans_221, Small22.small_221⟩
  | 109 => exact fun _ => ⟨Small02.law_223, Small02.plans_223, Small02.small_223⟩
  | 110 => exact fun _ => ⟨Small08.law_225, Small08.plans_225, Small08.small_225⟩
  | 111 => exact fun _ => ⟨Small09.law_227, Small09.plans_227, Small09.small_227⟩
  | 112 => exact fun _ => ⟨Small23.law_229, Small23.plans_229, Small23.small_229⟩
  | 113 => exact fun _ => ⟨Small01.law_231, Small01.plans_231, Small01.small_231⟩
  | 114 => exact fun _ => ⟨Small06.law_233, Small06.plans_233, Small06.small_233⟩
  | 115 => exact fun _ => ⟨Small05.law_235, Small05.plans_235, Small05.small_235⟩
  | 116 => exact fun _ => ⟨Small09.law_237, Small09.plans_237, Small09.small_237⟩
  | 117 => exact fun _ => ⟨Small08.law_239, Small08.plans_239, Small08.small_239⟩
  | 118 => exact fun _ => ⟨Small04.law_241, Small04.plans_241, Small04.small_241⟩
  | 119 => exact fun _ => ⟨Small03.law_243, Small03.plans_243, Small03.small_243⟩
  | 120 => exact fun _ => ⟨Small12.law_245, Small12.plans_245, Small12.small_245⟩
  | 121 => exact fun _ => ⟨Small07.law_247, Small07.plans_247, Small07.small_247⟩
  | 122 => exact fun _ => ⟨Small15.law_249, Small15.plans_249, Small15.small_249⟩
  | 123 => exact fun _ => ⟨Small10.law_251, Small10.plans_251, Small10.small_251⟩
  | 124 => exact fun _ => ⟨Small16.law_253, Small16.plans_253, Small16.small_253⟩
  | 125 => exact fun _ => ⟨Small17.law_255, Small17.plans_255, Small17.small_255⟩
  | 126 => exact fun _ => ⟨Small18.law_257, Small18.plans_257, Small18.small_257⟩
  | 127 => exact fun _ => ⟨Small21.law_259, Small21.plans_259, Small21.small_259⟩
  | 128 => exact fun _ => ⟨Small14.law_261, Small14.plans_261, Small14.small_261⟩
  | 129 => exact fun _ => ⟨Small19.law_263, Small19.plans_263, Small19.small_263⟩
  | 130 => exact fun _ => ⟨Small11.law_265, Small11.plans_265, Small11.small_265⟩
  | 131 => exact fun _ => ⟨Small24.law_267, Small24.plans_267, Small24.small_267⟩
  | 132 => exact fun _ => ⟨Small24.law_269, Small24.plans_269, Small24.small_269⟩
  | 133 => exact fun _ => ⟨Small21.law_271, Small21.plans_271, Small21.small_271⟩
  | 134 => exact fun _ => ⟨Small23.law_273, Small23.plans_273, Small23.small_273⟩
  | 135 => exact fun _ => ⟨Small22.law_275, Small22.plans_275, Small22.small_275⟩
  | 136 => exact fun _ => ⟨Small23.law_277, Small23.plans_277, Small23.small_277⟩
  | 137 => exact fun _ => ⟨Small20.law_279, Small20.plans_279, Small20.small_279⟩
  | 138 => exact fun _ => ⟨Small17.law_281, Small17.plans_281, Small17.small_281⟩
  | 139 => exact fun _ => ⟨Small22.law_283, Small22.plans_283, Small22.small_283⟩
  | 140 => exact fun _ => ⟨Small19.law_285, Small19.plans_285, Small19.small_285⟩
  | 141 => exact fun _ => ⟨Small13.law_287, Small13.plans_287, Small13.small_287⟩
  | 142 => exact fun _ => ⟨Small20.law_289, Small20.plans_289, Small20.small_289⟩
  | 143 => exact fun _ => ⟨Small16.law_291, Small16.plans_291, Small16.small_291⟩
  | 144 => exact fun _ => ⟨Small13.law_293, Small13.plans_293, Small13.small_293⟩
  | 145 => exact fun _ => ⟨Small12.law_295, Small12.plans_295, Small12.small_295⟩
  | 146 => exact fun _ => ⟨Small14.law_297, Small14.plans_297, Small14.small_297⟩
  | 147 => exact fun _ => ⟨Small09.law_299, Small09.plans_299, Small09.small_299⟩
  | 148 => exact fun _ => ⟨Small11.law_301, Small11.plans_301, Small11.small_301⟩
  | 149 => exact fun _ => ⟨Small08.law_303, Small08.plans_303, Small08.small_303⟩
  | 150 => exact fun _ => ⟨Small07.law_305, Small07.plans_305, Small07.small_305⟩
  | 151 => exact fun _ => ⟨Small05.law_307, Small05.plans_307, Small05.small_307⟩
  | 152 => exact fun _ => ⟨Small06.law_309, Small06.plans_309, Small06.small_309⟩
  | 153 => exact fun _ => ⟨Small18.law_311, Small18.plans_311, Small18.small_311⟩
  | 154 => exact fun _ => ⟨Small04.law_313, Small04.plans_313, Small04.small_313⟩
  | 155 => exact fun _ => ⟨Small03.law_315, Small03.plans_315, Small03.small_315⟩
  | 156 => exact fun _ => ⟨Small15.law_317, Small15.plans_317, Small15.small_317⟩
  | 157 => exact fun _ => ⟨Small02.law_319, Small02.plans_319, Small02.small_319⟩
  | 158 => exact fun _ => ⟨Small01.law_321, Small01.plans_321, Small01.small_321⟩
  | 159 => exact fun _ => ⟨Small10.law_323, Small10.plans_323, Small10.small_323⟩
  | rest + 160 => intro bound; omega

end Conjectures.Erdos.P1045.SmallAll
