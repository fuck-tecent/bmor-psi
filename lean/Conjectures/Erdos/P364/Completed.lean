import Conjectures.Erdos.P364.Proof1536
import Conjectures.Erdos.P364.Proof1611
import Conjectures.Erdos.P364.Proof1694
import Conjectures.Erdos.P364.Proof1779
import Conjectures.Erdos.P364.Proof1867
import Conjectures.Erdos.P364.Proof1958
import Conjectures.Erdos.P364.Proof2048
import Conjectures.Erdos.P364.Proof2198
import Conjectures.Erdos.P364.Proof2363
import Conjectures.Erdos.P364.Proof2534
import Conjectures.Erdos.P364.Proof2735
import Conjectures.Erdos.P364.Proof3072
import Conjectures.Erdos.P364.Proof3418
import Conjectures.Erdos.P364.Proof4096
import Conjectures.Erdos.P364.Proof5078

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, verify the finite EMW search and its bounds by kernel reduction.
-/

/- Swath1536.lean -/
section
namespace BealWork.Sieve

theorem swath1536 : Screened 1536 2048 :=
  (Screened.join (Screened.join (Screened.join slice1536 (Screened.join slice1571 slice1611)) (Screened.join slice1651 (Screened.join slice1694 slice1736))) (Screened.join (Screened.join slice1779 (Screened.join slice1819 slice1867)) (Screened.join slice1907 (Screened.join slice1958 slice2002))))

end BealWork.Sieve
end

/- Swath2048.lean -/
section
namespace BealWork.Sieve

theorem swath2048 : Screened 2048 3072 :=
  (Screened.join (Screened.join (Screened.join (Screened.join slice2048 slice2098) (Screened.join slice2148 slice2198)) (Screened.join (Screened.join slice2255 slice2307) (Screened.join slice2363 slice2417))) (Screened.join (Screened.join (Screened.join slice2477 slice2534) (Screened.join slice2594 slice2663)) (Screened.join (Screened.join slice2735 slice2805) (Screened.join slice2893 slice2978))))

end BealWork.Sieve
end

/- Swath3072.lean -/
section
namespace BealWork.Sieve

theorem swath3072 : Screened 3072 4096 :=
  (Screened.join (Screened.join slice3072 (Screened.join slice3173 slice3295)) (Screened.join (Screened.join slice3418 slice3543) (Screened.join slice3713 slice3902)))

end BealWork.Sieve
end

/- Swath4096.lean -/
section
namespace BealWork.Sieve

theorem swath4096 : Screened 4096 8192 :=
  (Screened.join (Screened.join (Screened.join slice4096 slice4282) (Screened.join slice4502 slice4759)) (Screened.join (Screened.join slice5078 slice5470) (Screened.join slice5941 (Screened.join slice6499 slice7249))))

end BealWork.Sieve
end
