import Conjectures.Erdos.P364.Arithmetic

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, verify the finite EMW search and its bounds by kernel reduction.
-/

/- Band11520.lean -/
section
namespace BealWork.Sieve

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept11520 : Swept 11520 11571 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept11571 : Swept 11571 11627 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept11627 : Swept 11627 11691 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept11691 : Swept 11691 11747 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept11747 : Swept 11747 11808 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept11808 : Swept 11808 11871 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept11871 : Swept 11871 11928 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept11928 : Swept 11928 11988 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept11988 : Swept 11988 12047 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept12047 : Swept 12047 12110 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept12110 : Swept 12110 12171 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept12171 : Swept 12171 12234 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept12234 : Swept 12234 12303 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept12303 : Swept 12303 12371 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept12371 : Swept 12371 12435 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept12435 : Swept 12435 12510 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept12510 : Swept 12510 12579 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept12579 : Swept 12579 12650 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept12650 : Swept 12650 12720 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept12720 : Swept 12720 12791 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept12791 : Swept 12791 12867 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept12867 : Swept 12867 12939 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept12939 : Swept 12939 13019 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept13019 : Swept 13019 13095 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept13095 : Swept 13095 13175 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept13175 : Swept 13175 13259 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept13259 : Swept 13259 13312 :=
  sweep (by decide +kernel)

theorem band11520 : Swept 11520 13312 :=
  (Swept.join (Swept.join (Swept.join (Swept.join swept11520 (Swept.join swept11571 swept11627)) (Swept.join swept11691 (Swept.join swept11747 swept11808))) (Swept.join (Swept.join swept11871 (Swept.join swept11928 swept11988)) (Swept.join (Swept.join swept12047 swept12110) (Swept.join swept12171 swept12234)))) (Swept.join (Swept.join (Swept.join swept12303 (Swept.join swept12371 swept12435)) (Swept.join (Swept.join swept12510 swept12579) (Swept.join swept12650 swept12720))) (Swept.join (Swept.join swept12791 (Swept.join swept12867 swept12939)) (Swept.join (Swept.join swept13019 swept13095) (Swept.join swept13175 swept13259)))))

end BealWork.Sieve
end

/- Band13312.lean -/
section
namespace BealWork.Sieve

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept13312 : Swept 13312 13395 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept13395 : Swept 13395 13487 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept13487 : Swept 13487 13571 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept13571 : Swept 13571 13659 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept13659 : Swept 13659 13759 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept13759 : Swept 13759 13847 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept13847 : Swept 13847 13943 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept13943 : Swept 13943 14039 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept14039 : Swept 14039 14135 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept14135 : Swept 14135 14235 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept14235 : Swept 14235 14339 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept14339 : Swept 14339 14444 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept14444 : Swept 14444 14550 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept14550 : Swept 14550 14660 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept14660 : Swept 14660 14772 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept14772 : Swept 14772 14883 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept14883 : Swept 14883 14999 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept14999 : Swept 14999 15116 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept15116 : Swept 15116 15234 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept15234 : Swept 15234 15362 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept15362 : Swept 15362 15486 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept15486 : Swept 15486 15614 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept15614 : Swept 15614 15747 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept15747 : Swept 15747 15890 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept15890 : Swept 15890 16031 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept16031 : Swept 16031 16175 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept16175 : Swept 16175 16322 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept16322 : Swept 16322 16384 :=
  sweep (by decide +kernel)

theorem band13312 : Swept 13312 16384 :=
  (Swept.join (Swept.join (Swept.join (Swept.join swept13312 (Swept.join swept13395 swept13487)) (Swept.join (Swept.join swept13571 swept13659) (Swept.join swept13759 swept13847))) (Swept.join (Swept.join swept13943 (Swept.join swept14039 swept14135)) (Swept.join (Swept.join swept14235 swept14339) (Swept.join swept14444 swept14550)))) (Swept.join (Swept.join (Swept.join swept14660 (Swept.join swept14772 swept14883)) (Swept.join (Swept.join swept14999 swept15116) (Swept.join swept15234 swept15362))) (Swept.join (Swept.join swept15486 (Swept.join swept15614 swept15747)) (Swept.join (Swept.join swept15890 swept16031) (Swept.join swept16175 swept16322)))))

end BealWork.Sieve
end

/- Band16384.lean -/
section
namespace BealWork.Sieve

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept16384 : Swept 16384 16536 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept16536 : Swept 16536 16695 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept16695 : Swept 16695 16864 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept16864 : Swept 16864 17027 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept17027 : Swept 17027 17202 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept17202 : Swept 17202 17375 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept17375 : Swept 17375 17558 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept17558 : Swept 17558 17747 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept17747 : Swept 17747 17943 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept17943 : Swept 17943 18148 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept18148 : Swept 18148 18359 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept18359 : Swept 18359 18571 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept18571 : Swept 18571 18798 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept18798 : Swept 18798 19023 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept19023 : Swept 19023 19271 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept19271 : Swept 19271 19519 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept19519 : Swept 19519 19771 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept19771 : Swept 19771 20034 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept20034 : Swept 20034 20319 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept20319 : Swept 20319 20480 :=
  sweep (by decide +kernel)

theorem band16384 : Swept 16384 20480 :=
  (Swept.join (Swept.join (Swept.join (Swept.join swept16384 swept16536) (Swept.join swept16695 (Swept.join swept16864 swept17027))) (Swept.join (Swept.join swept17202 swept17375) (Swept.join swept17558 (Swept.join swept17747 swept17943)))) (Swept.join (Swept.join (Swept.join swept18148 swept18359) (Swept.join swept18571 (Swept.join swept18798 swept19023))) (Swept.join (Swept.join swept19271 swept19519) (Swept.join swept19771 (Swept.join swept20034 swept20319)))))

end BealWork.Sieve
end
