import Mathlib
import Conjectures.Erdos.P1045.FastCore
import Conjectures.Erdos.P1045.FastProfileSound
import Conjectures.Erdos.P1045.Prof00
import Conjectures.Erdos.P1045.ProfAll

namespace Conjectures.Erdos.P1045.ProfCertSolved

theorem prof_cert_header : FastProfileSound.RealProfileHeader Prof00.profileSpec :=
  FastProfileSound.checkProfileHeader_sound Prof00.prof_header

theorem prof_cert_tag (idx : ℕ) (hidx : idx < 59) : FastProfileSound.RealProfileTag Prof00.profileSpec idx := by
  obtain ⟨words, verified⟩ := ProfAll.prof_all_tags idx hidx
  exact FastProfileSound.checkProfileTag_sound Prof00.prof_header verified

end Conjectures.Erdos.P1045.ProfCertSolved
