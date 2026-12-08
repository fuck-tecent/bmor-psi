import Conjectures.Erdos.P1038.Part026

/-
External proof source: Shouqiao Wang; plby/lean-proofs revision 8822f7ddef30fadbd92e1c6ab4ed897af356af5e.
Public snapshot: https://github.com/plby/lean-proofs/tree/8822f7ddef30fadbd92e1c6ab4ed897af356af5e
MIT License

Copyright (c) 2026 Shouqiao Wang

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the “Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

namespace Erdos1038.HighKPlatformConstantMerged85
open Erdos1038 Set
open Erdos1038.HighKPlatformConstantCell

def Covers (a b : ℝ) : Prop :=
  ∀ k ∈ Icc a b,
    ∃ d : Data, Certificate d ∧ k ∈ Icc (d.kLo : ℝ) (d.kHi : ℝ)

theorem covers_leaf {d : Data} (h : Certificate d) :
    Covers (d.kLo : ℝ) (d.kHi : ℝ) := by
  intro k hk
  exact ⟨d, h, hk⟩

theorem covers_join {a b c : ℝ}
    (hab : Covers a b) (hbc : Covers b c) : Covers a c := by
  intro k hk
  rcases le_total k b with hkb | hbk
  · exact hab k ⟨hk.1, hkb⟩
  · exact hbc k ⟨hbk, hk.2⟩

def data_000 : Data where
  kLo := 21 / 10
  kHi := 421 / 200
  xmBox := ⟨-641488245527901 / 1000000000000000, -640884496499893 / 1000000000000000⟩
  xpBox := ⟨1131974551508767 / 1000000000000000, 1133133846533857 / 1000000000000000⟩
  qCap := 57 / 20
  rCap := 17 / 10

def data_001 : Data where
  kLo := 421 / 200
  kHi := 211 / 100
  xmBox := ⟨-642089959113197 / 1000000000000000, -641488245523900 / 1000000000000000⟩
  xpBox := ⟨1130841498585549 / 1000000000000000, 1131974551512768 / 1000000000000000⟩
  qCap := 57 / 20
  rCap := 17 / 10

def data_002 : Data where
  kLo := 211 / 100
  kHi := 423 / 200
  xmBox := ⟨-642689647540225 / 1000000000000000, -642089959109196 / 1000000000000000⟩
  xpBox := ⟨1129733575122358 / 1000000000000000, 1130841498589550 / 1000000000000000⟩
  qCap := 57 / 20
  rCap := 17 / 10

def data_003 : Data where
  kLo := 423 / 200
  kHi := 53 / 25
  xmBox := ⟨-643287321022374 / 1000000000000000, -642689647536224 / 1000000000000000⟩
  xpBox := ⟨1128649740809455 / 1000000000000000, 1129733575126359 / 1000000000000000⟩
  qCap := 57 / 20
  rCap := 17 / 10

def data_004 : Data where
  kLo := 53 / 25
  kHi := 17 / 8
  xmBox := ⟨-643882989704552 / 1000000000000000, -643287321018373 / 1000000000000000⟩
  xpBox := ⟨1127589021305712 / 1000000000000000, 1128649740813456 / 1000000000000000⟩
  qCap := 57 / 20
  rCap := 17 / 10

def data_005 : Data where
  kLo := 17 / 8
  kHi := 213 / 100
  xmBox := ⟨-644476663663758 / 1000000000000000, -643882989700551 / 1000000000000000⟩
  xpBox := ⟨1126550502578062 / 1000000000000000, 1127589021309713 / 1000000000000000⟩
  qCap := 57 / 20
  rCap := 17 / 10

def data_006 : Data where
  kLo := 213 / 100
  kHi := 427 / 200
  xmBox := ⟨-645068352909649 / 1000000000000000, -644476663659757 / 1000000000000000⟩
  xpBox := ⟨1125533325849752 / 1000000000000000, 1126550502582063 / 1000000000000000⟩
  qCap := 57 / 20
  rCap := 17 / 10

def data_007 : Data where
  kLo := 427 / 200
  kHi := 107 / 50
  xmBox := ⟨-645658067385095 / 1000000000000000, -645068352905648 / 1000000000000000⟩
  xpBox := ⟨1124536683079238 / 1000000000000000, 1125533325853753 / 1000000000000000⟩
  qCap := 57 / 20
  rCap := 17 / 10

def data_008 : Data where
  kLo := 107 / 50
  kHi := 429 / 200
  xmBox := ⟨-646245816966738 / 1000000000000000, -645658067381094 / 1000000000000000⟩
  xpBox := ⟨1123559812903148 / 1000000000000000, 1124536683083239 / 1000000000000000⟩
  qCap := 57 / 20
  rCap := 17 / 10

def data_009 : Data where
  kLo := 429 / 200
  kHi := 43 / 20
  xmBox := ⟨-646831611465536 / 1000000000000000, -646245816962737 / 1000000000000000⟩
  xpBox := ⟨1122601996986393 / 1000000000000000, 1123559812907149 / 1000000000000000⟩
  qCap := 57 / 20
  rCap := 17 / 10

def data_010 : Data where
  kLo := 43 / 20
  kHi := 431 / 200
  xmBox := ⟨-647415460627309 / 1000000000000000, -646831611461535 / 1000000000000000⟩
  xpBox := ⟨1121662556730585 / 1000000000000000, 1122601996990394 / 1000000000000000⟩
  qCap := 57 / 20
  rCap := 17 / 10

def data_011 : Data where
  kLo := 431 / 200
  kHi := 54 / 25
  xmBox := ⟨-647997374133274 / 1000000000000000, -647415460623308 / 1000000000000000⟩
  xpBox := ⟨1120740850298690 / 1000000000000000, 1121662556734586 / 1000000000000000⟩
  qCap := 57 / 20
  rCap := 17 / 10

def data_012 : Data where
  kLo := 54 / 25
  kHi := 867 / 400
  xmBox := ⟨-648866636057705 / 1000000000000000, -647997374129273 / 1000000000000000⟩
  xpBox := ⟨1119390220779322 / 1000000000000000, 1120740850302691 / 1000000000000000⟩
  qCap := 57 / 20
  rCap := 17 / 10

def data_013 : Data where
  kLo := 867 / 400
  kHi := 87 / 40
  xmBox := ⟨-649731596570621 / 1000000000000000, -648866636053704 / 1000000000000000⟩
  xpBox := ⟨1118076212102751 / 1000000000000000, 1119390220783323 / 1000000000000000⟩
  qCap := 57 / 20
  rCap := 17 / 10

def data_014 : Data where
  kLo := 87 / 40
  kHi := 873 / 400
  xmBox := ⟨-650592287544649 / 1000000000000000, -649731596566620 / 1000000000000000⟩
  xpBox := ⟨1116797047828306 / 1000000000000000, 1118076212106752 / 1000000000000000⟩
  qCap := 57 / 20
  rCap := 17 / 10

def data_015 : Data where
  kLo := 873 / 400
  kHi := 219 / 100
  xmBox := ⟨-651448740538579 / 1000000000000000, -650592287540648 / 1000000000000000⟩
  xpBox := ⟨1115551080829526 / 1000000000000000, 1116797047832307 / 1000000000000000⟩
  qCap := 57 / 20
  rCap := 17 / 10

def data_016 : Data where
  kLo := 219 / 100
  kHi := 879 / 400
  xmBox := ⟨-652300986801208 / 1000000000000000, -651448740534578 / 1000000000000000⟩
  xpBox := ⟨1114336780671122 / 1000000000000000, 1115551080833527 / 1000000000000000⟩
  qCap := 57 / 20
  rCap := 17 / 10

def data_017 : Data where
  kLo := 879 / 400
  kHi := 441 / 200
  xmBox := ⟨-653149057275121 / 1000000000000000, -652300986797207 / 1000000000000000⟩
  xpBox := ⟨1113152722522962 / 1000000000000000, 1114336780675123 / 1000000000000000⟩
  qCap := 57 / 20
  rCap := 17 / 10

def data_018 : Data where
  kLo := 441 / 200
  kHi := 177 / 80
  xmBox := ⟨-653992982600418 / 1000000000000000, -653149057271120 / 1000000000000000⟩
  xpBox := ⟨1111997577388450 / 1000000000000000, 1113152722526963 / 1000000000000000⟩
  qCap := 57 / 20
  rCap := 17 / 10

def data_019 : Data where
  kLo := 177 / 80
  kHi := 111 / 50
  xmBox := ⟨-654832793118395 / 1000000000000000, -653992982596417 / 1000000000000000⟩
  xpBox := ⟨1110870103461792 / 1000000000000000, 1111997577392451 / 1000000000000000⟩
  qCap := 57 / 20
  rCap := 17 / 10

def data_020 : Data where
  kLo := 111 / 50
  kHi := 891 / 400
  xmBox := ⟨-655668518875162 / 1000000000000000, -654832793114394 / 1000000000000000⟩
  xpBox := ⟨1109769138458829 / 1000000000000000, 1110870103465793 / 1000000000000000⟩
  qCap := 57 / 20
  rCap := 17 / 10

def data_021 : Data where
  kLo := 891 / 400
  kHi := 179 / 80
  xmBox := ⟨-656776517197149 / 1000000000000000, -655668518871161 / 1000000000000000⟩
  xpBox := ⟨1108340547685861 / 1000000000000000, 1109769138462830 / 1000000000000000⟩
  qCap := 57 / 20
  rCap := 17 / 10

def data_022 : Data where
  kLo := 179 / 80
  kHi := 899 / 400
  xmBox := ⟨-657877376319173 / 1000000000000000, -656776517193148 / 1000000000000000⟩
  xpBox := ⟨1106954753434720 / 1000000000000000, 1108340547689862 / 1000000000000000⟩
  qCap := 57 / 20
  rCap := 17 / 10

def data_023 : Data where
  kLo := 899 / 400
  kHi := 903 / 400
  xmBox := ⟨-658971165079328 / 1000000000000000, -657877376315172 / 1000000000000000⟩
  xpBox := ⟨1105609542758095 / 1000000000000000, 1106954753438721 / 1000000000000000⟩
  qCap := 57 / 20
  rCap := 17 / 10

def data_024 : Data where
  kLo := 903 / 400
  kHi := 907 / 400
  xmBox := ⟨-660057951434042 / 1000000000000000, -658971165075327 / 1000000000000000⟩
  xpBox := ⟨1104302871227322 / 1000000000000000, 1105609542762096 / 1000000000000000⟩
  qCap := 57 / 20
  rCap := 17 / 10

def data_025 : Data where
  kLo := 907 / 400
  kHi := 911 / 400
  xmBox := ⟨-661137802472109 / 1000000000000000, -660057951430041 / 1000000000000000⟩
  xpBox := ⟨1103032845862561 / 1000000000000000, 1104302871231323 / 1000000000000000⟩
  qCap := 57 / 20
  rCap := 17 / 10

def data_026 : Data where
  kLo := 911 / 400
  kHi := 183 / 80
  xmBox := ⟨-662210784428457 / 1000000000000000, -661137802468108 / 1000000000000000⟩
  xpBox := ⟨1101797710212428 / 1000000000000000, 1103032845866562 / 1000000000000000⟩
  qCap := 57 / 20
  rCap := 17 / 10

def data_027 : Data where
  kLo := 183 / 80
  kHi := 919 / 400
  xmBox := ⟨-663276962697650 / 1000000000000000, -662210784424456 / 1000000000000000⟩
  xpBox := ⟨1100595831261655 / 1000000000000000, 1101797710216429 / 1000000000000000⟩
  qCap := 57 / 20
  rCap := 17 / 10

def data_028 : Data where
  kLo := 919 / 400
  kHi := 231 / 100
  xmBox := ⟨-664600216135863 / 1000000000000000, -663276962693649 / 1000000000000000⟩
  xpBox := ⟨1099137942309530 / 1000000000000000, 1100595831265656 / 1000000000000000⟩
  qCap := 57 / 20
  rCap := 17 / 10

def data_029 : Data where
  kLo := 231 / 100
  kHi := 929 / 400
  xmBox := ⟨-665913063962931 / 1000000000000000, -664600216131862 / 1000000000000000⟩
  xpBox := ⟨1097726897733781 / 1000000000000000, 1099137942313531 / 1000000000000000⟩
  qCap := 57 / 20
  rCap := 17 / 10

def data_030 : Data where
  kLo := 929 / 400
  kHi := 467 / 200
  xmBox := ⟨-667215628553094 / 1000000000000000, -665913063958930 / 1000000000000000⟩
  xpBox := ⟨1096360168979926 / 1000000000000000, 1097726897737782 / 1000000000000000⟩
  qCap := 57 / 20
  rCap := 17 / 10

def data_031 : Data where
  kLo := 467 / 200
  kHi := 939 / 400
  xmBox := ⟨-668508030369775 / 1000000000000000, -667215628549093 / 1000000000000000⟩
  xpBox := ⟨1095035425333366 / 1000000000000000, 1096360168983927 / 1000000000000000⟩
  qCap := 57 / 20
  rCap := 17 / 10

def data_032 : Data where
  kLo := 939 / 400
  kHi := 59 / 25
  xmBox := ⟨-669790388002643 / 1000000000000000, -668508030365774 / 1000000000000000⟩
  xpBox := ⟨1093750513486129 / 1000000000000000, 1095035425337367 / 1000000000000000⟩
  qCap := 57 / 20
  rCap := 17 / 10

def data_033 : Data where
  kLo := 59 / 25
  kHi := 949 / 400
  xmBox := ⟨-671062818203828 / 1000000000000000, -669790387998642 / 1000000000000000⟩
  xpBox := ⟨1092503439718258 / 1000000000000000, 1093750513490130 / 1000000000000000⟩
  qCap := 57 / 20
  rCap := 17 / 10

def data_034 : Data where
  kLo := 949 / 400
  kHi := 191 / 80
  xmBox := ⟨-672576791960175 / 1000000000000000, -671062818199827 / 1000000000000000⟩
  xpBox := ⟨1091054302350761 / 1000000000000000, 1092503439722259 / 1000000000000000⟩
  qCap := 57 / 20
  rCap := 17 / 10

def data_035 : Data where
  kLo := 191 / 80
  kHi := 961 / 400
  xmBox := ⟨-674076830929710 / 1000000000000000, -672576791956174 / 1000000000000000⟩
  xpBox := ⟨1089654044041515 / 1000000000000000, 1091054302354762 / 1000000000000000⟩
  qCap := 57 / 20
  rCap := 17 / 10

def data_036 : Data where
  kLo := 961 / 400
  kHi := 967 / 400
  xmBox := ⟨-675563126811087 / 1000000000000000, -674076830925709 / 1000000000000000⟩
  xpBox := ⟨1088299954377384 / 1000000000000000, 1089654044045516 / 1000000000000000⟩
  qCap := 57 / 20
  rCap := 17 / 10

def data_037 : Data where
  kLo := 967 / 400
  kHi := 973 / 400
  xmBox := ⟨-677035867803040 / 1000000000000000, -675563126807086 / 1000000000000000⟩
  xpBox := ⟨1086989537840810 / 1000000000000000, 1088299954381385 / 1000000000000000⟩
  qCap := 57 / 20
  rCap := 17 / 10

def data_038 : Data where
  kLo := 973 / 400
  kHi := 49 / 20
  xmBox := ⟨-678737180079793 / 1000000000000000, -677035867799039 / 1000000000000000⟩
  xpBox := ⟨1085512853937346 / 1000000000000000, 1086989537844811 / 1000000000000000⟩
  qCap := 57 / 20
  rCap := 17 / 10

def data_039 : Data where
  kLo := 49 / 20
  kHi := 987 / 400
  xmBox := ⟨-680420581692899 / 1000000000000000, -678737180075792 / 1000000000000000⟩
  xpBox := ⟨1084089124834558 / 1000000000000000, 1085512853941347 / 1000000000000000⟩
  qCap := 57 / 20
  rCap := 17 / 10

def data_040 : Data where
  kLo := 987 / 400
  kHi := 497 / 200
  xmBox := ⟨-682086354290576 / 1000000000000000, -680420581688898 / 1000000000000000⟩
  xpBox := ⟨1082715273334232 / 1000000000000000, 1084089124838559 / 1000000000000000⟩
  qCap := 57 / 20
  rCap := 17 / 10

def data_041 : Data where
  kLo := 497 / 200
  kHi := 1001 / 400
  xmBox := ⟨-683734773646060 / 1000000000000000, -682086354286575 / 1000000000000000⟩
  xpBox := ⟨1081388475352166 / 1000000000000000, 1082715273338233 / 1000000000000000⟩
  qCap := 57 / 20
  rCap := 17 / 10

def data_042 : Data where
  kLo := 1001 / 400
  kHi := 1009 / 400
  xmBox := ⟨-685597778776735 / 1000000000000000, -683734773642059 / 1000000000000000⟩
  xpBox := ⟨1079926427972065 / 1000000000000000, 1081388475356167 / 1000000000000000⟩
  qCap := 57 / 20
  rCap := 17 / 10

def data_043 : Data where
  kLo := 1009 / 400
  kHi := 1017 / 400
  xmBox := ⟨-687438865188401 / 1000000000000000, -685597778772734 / 1000000000000000⟩
  xpBox := ⟨1078518894774756 / 1000000000000000, 1079926427976066 / 1000000000000000⟩
  qCap := 57 / 20
  rCap := 17 / 10

def data_044 : Data where
  kLo := 1017 / 400
  kHi := 41 / 16
  xmBox := ⟨-689258417854586 / 1000000000000000, -687438865184400 / 1000000000000000⟩
  xpBox := ⟨1077162624919326 / 1000000000000000, 1078518894778757 / 1000000000000000⟩
  qCap := 57 / 20
  rCap := 17 / 10

def data_045 : Data where
  kLo := 41 / 16
  kHi := 1033 / 400
  xmBox := ⟨-691056812783837 / 1000000000000000, -689258417850585 / 1000000000000000⟩
  xpBox := ⟨1075854639412108 / 1000000000000000, 1077162624923327 / 1000000000000000⟩
  qCap := 57 / 20
  rCap := 17 / 10

def data_046 : Data where
  kLo := 1033 / 400
  kHi := 521 / 200
  xmBox := ⟨-693055173976115 / 1000000000000000, -691056812779836 / 1000000000000000⟩
  xpBox := ⟨1074437471828563 / 1000000000000000, 1075854639416109 / 1000000000000000⟩
  qCap := 57 / 20
  rCap := 17 / 10

def data_047 : Data where
  kLo := 521 / 200
  kHi := 1051 / 400
  xmBox := ⟨-695027732245546 / 1000000000000000, -693055173972114 / 1000000000000000⟩
  xpBox := ⟨1073074386236247 / 1000000000000000, 1074437471832564 / 1000000000000000⟩
  qCap := 57 / 20
  rCap := 17 / 10

def data_048 : Data where
  kLo := 1051 / 400
  kHi := 53 / 20
  xmBox := ⟨-696974984689350 / 1000000000000000, -695027732241545 / 1000000000000000⟩
  xpBox := ⟨1071762120031933 / 1000000000000000, 1073074386240248 / 1000000000000000⟩
  qCap := 57 / 20
  rCap := 17 / 10

def data_049 : Data where
  kLo := 53 / 20
  kHi := 107 / 40
  xmBox := ⟨-699109507597636 / 1000000000000000, -696974984685349 / 1000000000000000⟩
  xpBox := ⟨1070360022469623 / 1000000000000000, 1071762120035934 / 1000000000000000⟩
  qCap := 57 / 20
  rCap := 17 / 10

def data_050 : Data where
  kLo := 107 / 40
  kHi := 27 / 10
  xmBox := ⟨-701214033195876 / 1000000000000000, -699109507593635 / 1000000000000000⟩
  xpBox := ⟨1069013231974519 / 1000000000000000, 1070360022473624 / 1000000000000000⟩
  qCap := 57 / 20
  rCap := 17 / 10

def data_051 : Data where
  kLo := 27 / 10
  kHi := 109 / 40
  xmBox := ⟨-703289190121123 / 1000000000000000, -701214033191875 / 1000000000000000⟩
  xpBox := ⟨1067718328911514 / 1000000000000000, 1069013231978520 / 1000000000000000⟩
  qCap := 57 / 20
  rCap := 17 / 10

def data_052 : Data where
  kLo := 109 / 40
  kHi := 1101 / 400
  xmBox := ⟨-705538670865805 / 1000000000000000, -703289190117122 / 1000000000000000⟩
  xpBox := ⟨1066350140655994 / 1000000000000000, 1067718328915515 / 1000000000000000⟩
  qCap := 57 / 20
  rCap := 17 / 10

def data_053 : Data where
  kLo := 1101 / 400
  kHi := 139 / 50
  xmBox := ⟨-707754144673679 / 1000000000000000, -705538670861804 / 1000000000000000⟩
  xpBox := ⟨1065037155955849 / 1000000000000000, 1066350140659995 / 1000000000000000⟩
  qCap := 57 / 20
  rCap := 17 / 10

def data_054 : Data where
  kLo := 139 / 50
  kHi := 281 / 100
  xmBox := ⟨-710133140174415 / 1000000000000000, -707754144669678 / 1000000000000000⟩
  xpBox := ⟨1063663705335869 / 1000000000000000, 1065037155959850 / 1000000000000000⟩
  qCap := 57 / 20
  rCap := 17 / 10

def data_055 : Data where
  kLo := 281 / 100
  kHi := 71 / 25
  xmBox := ⟨-712473539866976 / 1000000000000000, -710133140170414 / 1000000000000000⟩
  xpBox := ⟨1062347738829440 / 1000000000000000, 1063663705339870 / 1000000000000000⟩
  qCap := 57 / 20
  rCap := 17 / 10

def data_056 : Data where
  kLo := 71 / 25
  kHi := 287 / 100
  xmBox := ⟨-714776276483264 / 1000000000000000, -712473539862975 / 1000000000000000⟩
  xpBox := ⟨1061085534054433 / 1000000000000000, 1062347738833441 / 1000000000000000⟩
  qCap := 57 / 20
  rCap := 17 / 10

def data_057 : Data where
  kLo := 287 / 100
  kHi := 1161 / 400
  xmBox := ⟨-717229452585287 / 1000000000000000, -714776276479263 / 1000000000000000⟩
  xpBox := ⟨1059774886202367 / 1000000000000000, 1061085534058434 / 1000000000000000⟩
  qCap := 57 / 20
  rCap := 17 / 10

def data_058 : Data where
  kLo := 1161 / 400
  kHi := 587 / 200
  xmBox := ⟨-719640596128276 / 1000000000000000, -717229452581286 / 1000000000000000⟩
  xpBox := ⟨1058519428287054 / 1000000000000000, 1059774886206368 / 1000000000000000⟩
  qCap := 57 / 20
  rCap := 17 / 10

def data_059 : Data where
  kLo := 587 / 200
  kHi := 297 / 100
  xmBox := ⟨-722191434563180 / 1000000000000000, -719640596124275 / 1000000000000000⟩
  xpBox := ⟨1057225026685420 / 1000000000000000, 1058519428291055 / 1000000000000000⟩
  qCap := 57 / 20
  rCap := 17 / 10

def data_060 : Data where
  kLo := 297 / 100
  kHi := 601 / 200
  xmBox := ⟨-724696060636743 / 1000000000000000, -722191434559179 / 1000000000000000⟩
  xpBox := ⟨1055986436826309 / 1000000000000000, 1057225026689421 / 1000000000000000⟩
  qCap := 57 / 20
  rCap := 17 / 10

def data_061 : Data where
  kLo := 601 / 200
  kHi := 1217 / 400
  xmBox := ⟨-727329721595849 / 1000000000000000, -724696060632742 / 1000000000000000⟩
  xpBox := ⟨1054717131895888 / 1000000000000000, 1055986436830310 / 1000000000000000⟩
  qCap := 57 / 20
  rCap := 17 / 10

def data_062 : Data where
  kLo := 1217 / 400
  kHi := 77 / 25
  xmBox := ⟨-729913238214919 / 1000000000000000, -727329721591848 / 1000000000000000⟩
  xpBox := ⟨1053503559526562 / 1000000000000000, 1054717131899889 / 1000000000000000⟩
  qCap := 57 / 20
  rCap := 17 / 10

def data_063 : Data where
  kLo := 77 / 25
  kHi := 78 / 25
  xmBox := ⟨-732615318175302 / 1000000000000000, -729913238210918 / 1000000000000000⟩
  xpBox := ⟨1052266314762053 / 1000000000000000, 1053503559530563 / 1000000000000000⟩
  qCap := 57 / 20
  rCap := 17 / 10

def data_064 : Data where
  kLo := 78 / 25
  kHi := 79 / 25
  xmBox := ⟨-735263617124403 / 1000000000000000, -732615318171301 / 1000000000000000⟩
  xpBox := ⟨1051084133995745 / 1000000000000000, 1052266314766054 / 1000000000000000⟩
  qCap := 14 / 5
  rCap := 17 / 10

def data_065 : Data where
  kLo := 79 / 25
  kHi := 1281 / 400
  xmBox := ⟨-738020285832226 / 1000000000000000, -735263617120402 / 1000000000000000⟩
  xpBox := ⟨1049884242768403 / 1000000000000000, 1051084133999746 / 1000000000000000⟩
  qCap := 57 / 20
  rCap := 17 / 10

def data_066 : Data where
  kLo := 1281 / 400
  kHi := 1299 / 400
  xmBox := ⟨-740876928085106 / 1000000000000000, -738020285828225 / 1000000000000000⟩
  xpBox := ⟨1048672455881281 / 1000000000000000, 1049884242772404 / 1000000000000000⟩
  qCap := 57 / 20
  rCap := 17 / 10

def data_067 : Data where
  kLo := 1299 / 400
  kHi := 1317 / 400
  xmBox := ⟨-743671653434447 / 1000000000000000, -740876928081105 / 1000000000000000⟩
  xpBox := ⟨1047516776015924 / 1000000000000000, 1048672455885282 / 1000000000000000⟩
  qCap := 14 / 5
  rCap := 17 / 10

def data_068 : Data where
  kLo := 1317 / 400
  kHi := 167 / 50
  xmBox := ⟨-746556670609528 / 1000000000000000, -743671653430446 / 1000000000000000⟩
  xpBox := ⟨1046353430231134 / 1000000000000000, 1047516776019925 / 1000000000000000⟩
  qCap := 14 / 5
  rCap := 17 / 10

def data_069 : Data where
  kLo := 167 / 50
  kHi := 339 / 100
  xmBox := ⟨-749523863393238 / 1000000000000000, -746556670605527 / 1000000000000000⟩
  xpBox := ⟨1045187091253187 / 1000000000000000, 1046353430235135 / 1000000000000000⟩
  qCap := 14 / 5
  rCap := 17 / 10

def data_070 : Data where
  kLo := 339 / 100
  kHi := 86 / 25
  xmBox := ⟨-752422055918881 / 1000000000000000, -749523863389237 / 1000000000000000⟩
  xpBox := ⟨1044076170984695 / 1000000000000000, 1045187091257188 / 1000000000000000⟩
  qCap := 14 / 5
  rCap := 17 / 10

def data_071 : Data where
  kLo := 86 / 25
  kHi := 1397 / 400
  xmBox := ⟨-755393500950569 / 1000000000000000, -752422055914880 / 1000000000000000⟩
  xpBox := ⟨1042965022254479 / 1000000000000000, 1044076170988696 / 1000000000000000⟩
  qCap := 14 / 5
  rCap := 17 / 10

def data_072 : Data where
  kLo := 1397 / 400
  kHi := 1419 / 400
  xmBox := ⟨-758430528051254 / 1000000000000000, -755393500946568 / 1000000000000000⟩
  xpBox := ⟨1041857314124669 / 1000000000000000, 1042965022258480 / 1000000000000000⟩
  qCap := 14 / 5
  rCap := 17 / 10

def data_073 : Data where
  kLo := 1419 / 400
  kHi := 1441 / 400
  xmBox := ⟨-761392705497343 / 1000000000000000, -758430528047253 / 1000000000000000⟩
  xpBox := ⟨1040803054098232 / 1000000000000000, 1041857314128670 / 1000000000000000⟩
  qCap := 14 / 5
  rCap := 17 / 10

def data_074 : Data where
  kLo := 1441 / 400
  kHi := 183 / 50
  xmBox := ⟨-764412465124577 / 1000000000000000, -761392705493342 / 1000000000000000⟩
  xpBox := ⟨1039753833315646 / 1000000000000000, 1040803054102233 / 1000000000000000⟩
  qCap := 14 / 5
  rCap := 17 / 10

def data_075 : Data where
  kLo := 183 / 50
  kHi := 93 / 25
  xmBox := ⟨-767482697609911 / 1000000000000000, -764412465120576 / 1000000000000000⟩
  xpBox := ⟨1038712478545910 / 1000000000000000, 1039753833319647 / 1000000000000000⟩
  qCap := 14 / 5
  rCap := 17 / 10

def data_076 : Data where
  kLo := 93 / 25
  kHi := 1513 / 400
  xmBox := ⟨-770596490852085 / 1000000000000000, -767482697605910 / 1000000000000000⟩
  xpBox := ⟨1037681495338348 / 1000000000000000, 1038712478549911 / 1000000000000000⟩
  qCap := 14 / 5
  rCap := 17 / 10

def data_077 : Data where
  kLo := 1513 / 400
  kHi := 1539 / 400
  xmBox := ⟨-773747154088181 / 1000000000000000, -770596490848084 / 1000000000000000⟩
  xpBox := ⟨1036663082910465 / 1000000000000000, 1037681495342349 / 1000000000000000⟩
  qCap := 14 / 5
  rCap := 17 / 10

def data_078 : Data where
  kLo := 1539 / 400
  kHi := 783 / 200
  xmBox := ⟨-776928238411213 / 1000000000000000, -773747154084180 / 1000000000000000⟩
  xpBox := ⟨1035659151204551 / 1000000000000000, 1036663082914466 / 1000000000000000⟩
  qCap := 14 / 5
  rCap := 17 / 10

def data_079 : Data where
  kLo := 783 / 200
  kHi := 797 / 200
  xmBox := ⟨-780133553792073 / 1000000000000000, -776928238407212 / 1000000000000000⟩
  xpBox := ⟨1034671339408027 / 1000000000000000, 1035659151208552 / 1000000000000000⟩
  qCap := 14 / 5
  rCap := 17 / 10

def data_080 : Data where
  kLo := 797 / 200
  kHi := 1619 / 400
  xmBox := ⟨-782918204551645 / 1000000000000000, -780133553788072 / 1000000000000000⟩
  xpBox := ⟨1033831833268993 / 1000000000000000, 1034671339412028 / 1000000000000000⟩
  qCap := 11 / 4
  rCap := 17 / 10

def data_081 : Data where
  kLo := 1619 / 400
  kHi := 41 / 10
  xmBox := ⟨-785203101601947 / 1000000000000000, -782918204547644 / 1000000000000000⟩
  xpBox := ⟨1033155535329129 / 1000000000000000, 1033831833272994 / 1000000000000000⟩
  qCap := 11 / 4
  rCap := 169 / 100

def data_082 : Data where
  kLo := 41 / 10
  kHi := 829 / 200
  xmBox := ⟨-787123450136869 / 1000000000000000, -785203101597946 / 1000000000000000⟩
  xpBox := ⟨1032595648415312 / 1000000000000000, 1033155535333130 / 1000000000000000⟩
  qCap := 27 / 10
  rCap := 169 / 100

def data_083 : Data where
  kLo := 829 / 200
  kHi := 837 / 200
  xmBox := ⟨-788801680706113 / 1000000000000000, -787123450132868 / 1000000000000000⟩
  xpBox := ⟨1032112572978762 / 1000000000000000, 1032595648419313 / 1000000000000000⟩
  qCap := 27 / 10
  rCap := 42 / 25

def data_084 : Data where
  kLo := 837 / 200
  kHi := 21 / 5
  xmBox := ⟨-789424179955935 / 1000000000000000, -788801680702112 / 1000000000000000⟩
  xpBox := ⟨1031934839326393 / 1000000000000000, 1032112572982763 / 1000000000000000⟩
  qCap := 53 / 20
  rCap := 167 / 100

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem certificate_000 : Certificate data_000 := by
  apply certificate_of_shared_check
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem certificate_001 : Certificate data_001 := by
  apply certificate_of_shared_check
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem certificate_002 : Certificate data_002 := by
  apply certificate_of_shared_check
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem certificate_003 : Certificate data_003 := by
  apply certificate_of_shared_check
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem certificate_004 : Certificate data_004 := by
  apply certificate_of_shared_check
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem certificate_005 : Certificate data_005 := by
  apply certificate_of_shared_check
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem certificate_006 : Certificate data_006 := by
  apply certificate_of_shared_check
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem certificate_007 : Certificate data_007 := by
  apply certificate_of_shared_check
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem certificate_008 : Certificate data_008 := by
  apply certificate_of_shared_check
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem certificate_009 : Certificate data_009 := by
  apply certificate_of_shared_check
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem certificate_010 : Certificate data_010 := by
  apply certificate_of_shared_check
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem certificate_011 : Certificate data_011 := by
  apply certificate_of_shared_check
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem certificate_012 : Certificate data_012 := by
  apply certificate_of_shared_check
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem certificate_013 : Certificate data_013 := by
  apply certificate_of_shared_check
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem certificate_014 : Certificate data_014 := by
  apply certificate_of_shared_check
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem certificate_015 : Certificate data_015 := by
  apply certificate_of_shared_check
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem certificate_016 : Certificate data_016 := by
  apply certificate_of_shared_check
  decide +kernel

end Erdos1038.HighKPlatformConstantMerged85

/-
External proof source: Shouqiao Wang; plby/lean-proofs revision 8822f7ddef30fadbd92e1c6ab4ed897af356af5e.
Public snapshot: https://github.com/plby/lean-proofs/tree/8822f7ddef30fadbd92e1c6ab4ed897af356af5e
MIT License

Copyright (c) 2026 Shouqiao Wang

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the “Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

namespace Erdos1038.HighKPlatformConstantMerged85
open Erdos1038 Set
open Erdos1038.HighKPlatformConstantCell

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem certificate_017 : Certificate data_017 := by
  apply certificate_of_shared_check
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem certificate_018 : Certificate data_018 := by
  apply certificate_of_shared_check
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem certificate_019 : Certificate data_019 := by
  apply certificate_of_shared_check
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem certificate_020 : Certificate data_020 := by
  apply certificate_of_shared_check
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem certificate_021 : Certificate data_021 := by
  apply certificate_of_shared_check
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem certificate_022 : Certificate data_022 := by
  apply certificate_of_shared_check
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem certificate_023 : Certificate data_023 := by
  apply certificate_of_shared_check
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem certificate_024 : Certificate data_024 := by
  apply certificate_of_shared_check
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem certificate_025 : Certificate data_025 := by
  apply certificate_of_shared_check
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem certificate_026 : Certificate data_026 := by
  apply certificate_of_shared_check
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem certificate_027 : Certificate data_027 := by
  apply certificate_of_shared_check
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem certificate_028 : Certificate data_028 := by
  apply certificate_of_shared_check
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem certificate_029 : Certificate data_029 := by
  apply certificate_of_shared_check
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem certificate_030 : Certificate data_030 := by
  apply certificate_of_shared_check
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem certificate_031 : Certificate data_031 := by
  apply certificate_of_shared_check
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem certificate_032 : Certificate data_032 := by
  apply certificate_of_shared_check
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem certificate_033 : Certificate data_033 := by
  apply certificate_of_shared_check
  decide +kernel

end Erdos1038.HighKPlatformConstantMerged85

/-
External proof source: Shouqiao Wang; plby/lean-proofs revision 8822f7ddef30fadbd92e1c6ab4ed897af356af5e.
Public snapshot: https://github.com/plby/lean-proofs/tree/8822f7ddef30fadbd92e1c6ab4ed897af356af5e
MIT License

Copyright (c) 2026 Shouqiao Wang

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the “Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

namespace Erdos1038.HighKPlatformConstantMerged85
open Erdos1038 Set
open Erdos1038.HighKPlatformConstantCell

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem certificate_034 : Certificate data_034 := by
  apply certificate_of_shared_check
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem certificate_035 : Certificate data_035 := by
  apply certificate_of_shared_check
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem certificate_036 : Certificate data_036 := by
  apply certificate_of_shared_check
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem certificate_037 : Certificate data_037 := by
  apply certificate_of_shared_check
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem certificate_038 : Certificate data_038 := by
  apply certificate_of_shared_check
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem certificate_039 : Certificate data_039 := by
  apply certificate_of_shared_check
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem certificate_040 : Certificate data_040 := by
  apply certificate_of_shared_check
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem certificate_041 : Certificate data_041 := by
  apply certificate_of_shared_check
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem certificate_042 : Certificate data_042 := by
  apply certificate_of_shared_check
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem certificate_043 : Certificate data_043 := by
  apply certificate_of_shared_check
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem certificate_044 : Certificate data_044 := by
  apply certificate_of_shared_check
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem certificate_045 : Certificate data_045 := by
  apply certificate_of_shared_check
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem certificate_046 : Certificate data_046 := by
  apply certificate_of_shared_check
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem certificate_047 : Certificate data_047 := by
  apply certificate_of_shared_check
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem certificate_048 : Certificate data_048 := by
  apply certificate_of_shared_check
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem certificate_049 : Certificate data_049 := by
  apply certificate_of_shared_check
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem certificate_050 : Certificate data_050 := by
  apply certificate_of_shared_check
  decide +kernel

end Erdos1038.HighKPlatformConstantMerged85

/-
External proof source: Shouqiao Wang; plby/lean-proofs revision 8822f7ddef30fadbd92e1c6ab4ed897af356af5e.
Public snapshot: https://github.com/plby/lean-proofs/tree/8822f7ddef30fadbd92e1c6ab4ed897af356af5e
MIT License

Copyright (c) 2026 Shouqiao Wang

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the “Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

namespace Erdos1038.HighKPlatformConstantMerged85
open Erdos1038 Set
open Erdos1038.HighKPlatformConstantCell

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem certificate_051 : Certificate data_051 := by
  apply certificate_of_shared_check
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem certificate_052 : Certificate data_052 := by
  apply certificate_of_shared_check
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem certificate_053 : Certificate data_053 := by
  apply certificate_of_shared_check
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem certificate_054 : Certificate data_054 := by
  apply certificate_of_shared_check
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem certificate_055 : Certificate data_055 := by
  apply certificate_of_shared_check
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem certificate_056 : Certificate data_056 := by
  apply certificate_of_shared_check
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem certificate_057 : Certificate data_057 := by
  apply certificate_of_shared_check
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem certificate_058 : Certificate data_058 := by
  apply certificate_of_shared_check
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem certificate_059 : Certificate data_059 := by
  apply certificate_of_shared_check
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem certificate_060 : Certificate data_060 := by
  apply certificate_of_shared_check
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem certificate_061 : Certificate data_061 := by
  apply certificate_of_shared_check
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem certificate_062 : Certificate data_062 := by
  apply certificate_of_shared_check
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem certificate_063 : Certificate data_063 := by
  apply certificate_of_shared_check
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem certificate_064 : Certificate data_064 := by
  apply certificate_of_shared_check
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem certificate_065 : Certificate data_065 := by
  apply certificate_of_shared_check
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem certificate_066 : Certificate data_066 := by
  apply certificate_of_shared_check
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem certificate_067 : Certificate data_067 := by
  apply certificate_of_shared_check
  decide +kernel

end Erdos1038.HighKPlatformConstantMerged85
