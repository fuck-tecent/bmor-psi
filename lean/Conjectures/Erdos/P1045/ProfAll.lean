import Conjectures.Erdos.P1045.FastCore
import Conjectures.Erdos.P1045.Prof00
import Conjectures.Erdos.P1045.Prof01
import Conjectures.Erdos.P1045.Prof02
import Conjectures.Erdos.P1045.Prof03
import Conjectures.Erdos.P1045.Prof04
import Conjectures.Erdos.P1045.Prof05
import Conjectures.Erdos.P1045.Prof06
import Conjectures.Erdos.P1045.Prof07

namespace Conjectures.Erdos.P1045.ProfAll

set_option maxRecDepth 65536 in
set_option maxHeartbeats 64000000 in
theorem prof_all_tags : ∀ k < 59, ∃ words, FastCore.checkProfileTag Prof00.profileSpec k words = true := by
  intro k
  match k with
  | 0 => exact fun _ => ⟨Prof01.words_0, Prof01.prof_tag_0⟩
  | 1 => exact fun _ => ⟨Prof01.words_1, Prof01.prof_tag_1⟩
  | 2 => exact fun _ => ⟨Prof01.words_2, Prof01.prof_tag_2⟩
  | 3 => exact fun _ => ⟨Prof01.words_3, Prof01.prof_tag_3⟩
  | 4 => exact fun _ => ⟨Prof01.words_4, Prof01.prof_tag_4⟩
  | 5 => exact fun _ => ⟨Prof01.words_5, Prof01.prof_tag_5⟩
  | 6 => exact fun _ => ⟨Prof01.words_6, Prof01.prof_tag_6⟩
  | 7 => exact fun _ => ⟨Prof01.words_7, Prof01.prof_tag_7⟩
  | 8 => exact fun _ => ⟨Prof02.words_8, Prof02.prof_tag_8⟩
  | 9 => exact fun _ => ⟨Prof02.words_9, Prof02.prof_tag_9⟩
  | 10 => exact fun _ => ⟨Prof02.words_10, Prof02.prof_tag_10⟩
  | 11 => exact fun _ => ⟨Prof02.words_11, Prof02.prof_tag_11⟩
  | 12 => exact fun _ => ⟨Prof02.words_12, Prof02.prof_tag_12⟩
  | 13 => exact fun _ => ⟨Prof02.words_13, Prof02.prof_tag_13⟩
  | 14 => exact fun _ => ⟨Prof02.words_14, Prof02.prof_tag_14⟩
  | 15 => exact fun _ => ⟨Prof02.words_15, Prof02.prof_tag_15⟩
  | 16 => exact fun _ => ⟨Prof03.words_16, Prof03.prof_tag_16⟩
  | 17 => exact fun _ => ⟨Prof03.words_17, Prof03.prof_tag_17⟩
  | 18 => exact fun _ => ⟨Prof03.words_18, Prof03.prof_tag_18⟩
  | 19 => exact fun _ => ⟨Prof03.words_19, Prof03.prof_tag_19⟩
  | 20 => exact fun _ => ⟨Prof03.words_20, Prof03.prof_tag_20⟩
  | 21 => exact fun _ => ⟨Prof03.words_21, Prof03.prof_tag_21⟩
  | 22 => exact fun _ => ⟨Prof03.words_22, Prof03.prof_tag_22⟩
  | 23 => exact fun _ => ⟨Prof03.words_23, Prof03.prof_tag_23⟩
  | 24 => exact fun _ => ⟨Prof03.words_24, Prof03.prof_tag_24⟩
  | 25 => exact fun _ => ⟨Prof04.words_25, Prof04.prof_tag_25⟩
  | 26 => exact fun _ => ⟨Prof04.words_26, Prof04.prof_tag_26⟩
  | 27 => exact fun _ => ⟨Prof04.words_27, Prof04.prof_tag_27⟩
  | 28 => exact fun _ => ⟨Prof04.words_28, Prof04.prof_tag_28⟩
  | 29 => exact fun _ => ⟨Prof04.words_29, Prof04.prof_tag_29⟩
  | 30 => exact fun _ => ⟨Prof04.words_30, Prof04.prof_tag_30⟩
  | 31 => exact fun _ => ⟨Prof04.words_31, Prof04.prof_tag_31⟩
  | 32 => exact fun _ => ⟨Prof04.words_32, Prof04.prof_tag_32⟩
  | 33 => exact fun _ => ⟨Prof05.words_33, Prof05.prof_tag_33⟩
  | 34 => exact fun _ => ⟨Prof05.words_34, Prof05.prof_tag_34⟩
  | 35 => exact fun _ => ⟨Prof05.words_35, Prof05.prof_tag_35⟩
  | 36 => exact fun _ => ⟨Prof05.words_36, Prof05.prof_tag_36⟩
  | 37 => exact fun _ => ⟨Prof05.words_37, Prof05.prof_tag_37⟩
  | 38 => exact fun _ => ⟨Prof05.words_38, Prof05.prof_tag_38⟩
  | 39 => exact fun _ => ⟨Prof05.words_39, Prof05.prof_tag_39⟩
  | 40 => exact fun _ => ⟨Prof05.words_40, Prof05.prof_tag_40⟩
  | 41 => exact fun _ => ⟨Prof05.words_41, Prof05.prof_tag_41⟩
  | 42 => exact fun _ => ⟨Prof06.words_42, Prof06.prof_tag_42⟩
  | 43 => exact fun _ => ⟨Prof06.words_43, Prof06.prof_tag_43⟩
  | 44 => exact fun _ => ⟨Prof06.words_44, Prof06.prof_tag_44⟩
  | 45 => exact fun _ => ⟨Prof06.words_45, Prof06.prof_tag_45⟩
  | 46 => exact fun _ => ⟨Prof06.words_46, Prof06.prof_tag_46⟩
  | 47 => exact fun _ => ⟨Prof06.words_47, Prof06.prof_tag_47⟩
  | 48 => exact fun _ => ⟨Prof06.words_48, Prof06.prof_tag_48⟩
  | 49 => exact fun _ => ⟨Prof06.words_49, Prof06.prof_tag_49⟩
  | 50 => exact fun _ => ⟨Prof07.words_50, Prof07.prof_tag_50⟩
  | 51 => exact fun _ => ⟨Prof07.words_51, Prof07.prof_tag_51⟩
  | 52 => exact fun _ => ⟨Prof07.words_52, Prof07.prof_tag_52⟩
  | 53 => exact fun _ => ⟨Prof07.words_53, Prof07.prof_tag_53⟩
  | 54 => exact fun _ => ⟨Prof07.words_54, Prof07.prof_tag_54⟩
  | 55 => exact fun _ => ⟨Prof07.words_55, Prof07.prof_tag_55⟩
  | 56 => exact fun _ => ⟨Prof07.words_56, Prof07.prof_tag_56⟩
  | 57 => exact fun _ => ⟨Prof07.words_57, Prof07.prof_tag_57⟩
  | 58 => exact fun _ => ⟨Prof07.words_58, Prof07.prof_tag_58⟩
  | rest + 59 => intro bound; omega

end Conjectures.Erdos.P1045.ProfAll
