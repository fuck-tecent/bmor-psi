import Conjectures.Erdos.P364.Arithmetic

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, verify the finite EMW search and its bounds by kernel reduction.
-/

/- Band20480.lean -/
section
namespace BealWork.Sieve

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept20480 : Swept 20480 20783 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept20783 : Swept 20783 21090 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept21090 : Swept 21090 21411 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept21411 : Swept 21411 21747 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept21747 : Swept 21747 22107 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept22107 : Swept 22107 22482 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept22482 : Swept 22482 22868 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept22868 : Swept 22868 23267 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept23267 : Swept 23267 23702 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept23702 : Swept 23702 24147 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept24147 : Swept 24147 24627 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept24627 : Swept 24627 25131 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept25131 : Swept 25131 25667 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept25667 : Swept 25667 26232 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept26232 : Swept 26232 26834 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept26834 : Swept 26834 27464 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept27464 : Swept 27464 28146 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept28146 : Swept 28146 28672 :=
  sweep (by decide +kernel)

theorem band20480 : Swept 20480 28672 :=
  (Swept.join (Swept.join (Swept.join (Swept.join swept20480 swept20783) (Swept.join swept21090 swept21411)) (Swept.join (Swept.join swept21747 swept22107) (Swept.join swept22482 (Swept.join swept22868 swept23267)))) (Swept.join (Swept.join (Swept.join swept23702 swept24147) (Swept.join swept24627 swept25131)) (Swept.join (Swept.join swept25667 swept26232) (Swept.join swept26834 (Swept.join swept27464 swept28146)))))

end BealWork.Sieve
end

/- Band28672.lean -/
section
namespace BealWork.Sieve

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept28672 : Swept 28672 29442 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept29442 : Swept 29442 30267 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept30267 : Swept 30267 31162 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept31162 : Swept 31162 32118 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept32118 : Swept 32118 33159 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept33159 : Swept 33159 34287 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept34287 : Swept 34287 35519 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept35519 : Swept 35519 36863 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept36863 : Swept 36863 38336 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept38336 : Swept 38336 39963 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept39963 : Swept 39963 40960 :=
  sweep (by decide +kernel)

theorem band28672 : Swept 28672 40960 :=
  (Swept.join (Swept.join (Swept.join swept28672 swept29442) (Swept.join swept30267 (Swept.join swept31162 swept32118))) (Swept.join (Swept.join swept33159 (Swept.join swept34287 swept35519)) (Swept.join swept36863 (Swept.join swept38336 swept39963))))

end BealWork.Sieve
end

/- Band40960.lean -/
section
namespace BealWork.Sieve

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept40960 : Swept 40960 42828 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept42828 : Swept 42828 44910 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept44910 : Swept 44910 47207 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept47207 : Swept 47207 49748 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept49748 : Swept 49748 52550 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept52550 : Swept 52550 55635 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept55635 : Swept 55635 59034 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept59034 : Swept 59034 62732 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept62732 : Swept 62732 65536 :=
  sweep (by decide +kernel)

theorem band40960 : Swept 40960 65536 :=
  (Swept.join (Swept.join (Swept.join swept40960 swept42828) (Swept.join swept44910 swept47207)) (Swept.join (Swept.join swept49748 swept52550) (Swept.join swept55635 (Swept.join swept59034 swept62732))))

end BealWork.Sieve
end
