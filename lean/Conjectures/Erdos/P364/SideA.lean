import Conjectures.Erdos.P364.Arithmetic

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, verify the finite EMW search and its bounds by kernel reduction.
-/

/- Band8192.lean -/
section
namespace BealWork.Sieve

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept8192 : Swept 8192 8210 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept8210 : Swept 8210 8231 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept8231 : Swept 8231 8248 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept8248 : Swept 8248 8268 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept8268 : Swept 8268 8291 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept8291 : Swept 8291 8312 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept8312 : Swept 8312 8334 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept8334 : Swept 8334 8355 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept8355 : Swept 8355 8378 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept8378 : Swept 8378 8399 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept8399 : Swept 8399 8423 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept8423 : Swept 8423 8446 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept8446 : Swept 8446 8467 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept8467 : Swept 8467 8492 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept8492 : Swept 8492 8511 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept8511 : Swept 8511 8535 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept8535 : Swept 8535 8558 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept8558 : Swept 8558 8579 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept8579 : Swept 8579 8603 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept8603 : Swept 8603 8627 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept8627 : Swept 8627 8648 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept8648 : Swept 8648 8675 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept8675 : Swept 8675 8699 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept8699 : Swept 8699 8724 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept8724 : Swept 8724 8747 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept8747 : Swept 8747 8775 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept8775 : Swept 8775 8799 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept8799 : Swept 8799 8823 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept8823 : Swept 8823 8850 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept8850 : Swept 8850 8874 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept8874 : Swept 8874 8898 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept8898 : Swept 8898 8927 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept8927 : Swept 8927 8959 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept8959 : Swept 8959 8960 :=
  sweep (by decide +kernel)

theorem band8192 : Swept 8192 8960 :=
  (Swept.join (Swept.join (Swept.join (Swept.join (Swept.join swept8192 swept8210) (Swept.join swept8231 swept8248)) (Swept.join (Swept.join swept8268 swept8291) (Swept.join swept8312 swept8334))) (Swept.join (Swept.join (Swept.join swept8355 swept8378) (Swept.join swept8399 swept8423)) (Swept.join (Swept.join swept8446 swept8467) (Swept.join swept8492 (Swept.join swept8511 swept8535))))) (Swept.join (Swept.join (Swept.join (Swept.join swept8558 swept8579) (Swept.join swept8603 swept8627)) (Swept.join (Swept.join swept8648 swept8675) (Swept.join swept8699 swept8724))) (Swept.join (Swept.join (Swept.join swept8747 swept8775) (Swept.join swept8799 swept8823)) (Swept.join (Swept.join swept8850 swept8874) (Swept.join swept8898 (Swept.join swept8927 swept8959))))))

end BealWork.Sieve
end

/- Band8960.lean -/
section
namespace BealWork.Sieve

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept8960 : Swept 8960 8987 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept8987 : Swept 8987 9012 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept9012 : Swept 9012 9038 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept9038 : Swept 9038 9063 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept9063 : Swept 9063 9090 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept9090 : Swept 9090 9116 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept9116 : Swept 9116 9143 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept9143 : Swept 9143 9171 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept9171 : Swept 9171 9200 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept9200 : Swept 9200 9227 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept9227 : Swept 9227 9256 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept9256 : Swept 9256 9286 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept9286 : Swept 9286 9315 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept9315 : Swept 9315 9347 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept9347 : Swept 9347 9378 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept9378 : Swept 9378 9408 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept9408 : Swept 9408 9435 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept9435 : Swept 9435 9467 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept9467 : Swept 9467 9495 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept9495 : Swept 9495 9528 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept9528 : Swept 9528 9563 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept9563 : Swept 9563 9594 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept9594 : Swept 9594 9627 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept9627 : Swept 9627 9663 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept9663 : Swept 9663 9695 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept9695 : Swept 9695 9723 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept9723 : Swept 9723 9758 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept9758 : Swept 9758 9791 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept9791 : Swept 9791 9830 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept9830 : Swept 9830 9864 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept9864 : Swept 9864 9900 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept9900 : Swept 9900 9936 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept9936 : Swept 9936 9975 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept9975 : Swept 9975 9984 :=
  sweep (by decide +kernel)

theorem band8960 : Swept 8960 9984 :=
  (Swept.join (Swept.join (Swept.join (Swept.join (Swept.join swept8960 swept8987) (Swept.join swept9012 swept9038)) (Swept.join (Swept.join swept9063 swept9090) (Swept.join swept9116 swept9143))) (Swept.join (Swept.join (Swept.join swept9171 swept9200) (Swept.join swept9227 swept9256)) (Swept.join (Swept.join swept9286 swept9315) (Swept.join swept9347 (Swept.join swept9378 swept9408))))) (Swept.join (Swept.join (Swept.join (Swept.join swept9435 swept9467) (Swept.join swept9495 swept9528)) (Swept.join (Swept.join swept9563 swept9594) (Swept.join swept9627 swept9663))) (Swept.join (Swept.join (Swept.join swept9695 swept9723) (Swept.join swept9758 swept9791)) (Swept.join (Swept.join swept9830 swept9864) (Swept.join swept9900 (Swept.join swept9936 swept9975))))))

end BealWork.Sieve
end

/- Band9984.lean -/
section
namespace BealWork.Sieve

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept9984 : Swept 9984 10019 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept10019 : Swept 10019 10058 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept10058 : Swept 10058 10092 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept10092 : Swept 10092 10131 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept10131 : Swept 10131 10170 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept10170 : Swept 10170 10204 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept10204 : Swept 10204 10239 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept10239 : Swept 10239 10283 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept10283 : Swept 10283 10322 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept10322 : Swept 10322 10359 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept10359 : Swept 10359 10398 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept10398 : Swept 10398 10439 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept10439 : Swept 10439 10488 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept10488 : Swept 10488 10527 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept10527 : Swept 10527 10574 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept10574 : Swept 10574 10611 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept10611 : Swept 10611 10655 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept10655 : Swept 10655 10700 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept10700 : Swept 10700 10740 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept10740 : Swept 10740 10787 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept10787 : Swept 10787 10827 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept10827 : Swept 10827 10875 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept10875 : Swept 10875 10919 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept10919 : Swept 10919 10967 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept10967 : Swept 10967 11016 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept11016 : Swept 11016 11063 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept11063 : Swept 11063 11112 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept11112 : Swept 11112 11163 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept11163 : Swept 11163 11211 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept11211 : Swept 11211 11262 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept11262 : Swept 11262 11315 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept11315 : Swept 11315 11367 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept11367 : Swept 11367 11423 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept11423 : Swept 11423 11475 :=
  sweep (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem swept11475 : Swept 11475 11520 :=
  sweep (by decide +kernel)

theorem band9984 : Swept 9984 11520 :=
  (Swept.join (Swept.join (Swept.join (Swept.join (Swept.join swept9984 swept10019) (Swept.join swept10058 swept10092)) (Swept.join (Swept.join swept10131 swept10170) (Swept.join swept10204 swept10239))) (Swept.join (Swept.join (Swept.join swept10283 swept10322) (Swept.join swept10359 swept10398)) (Swept.join (Swept.join swept10439 swept10488) (Swept.join swept10527 (Swept.join swept10574 swept10611))))) (Swept.join (Swept.join (Swept.join (Swept.join swept10655 swept10700) (Swept.join swept10740 swept10787)) (Swept.join (Swept.join swept10827 swept10875) (Swept.join swept10919 (Swept.join swept10967 swept11016)))) (Swept.join (Swept.join (Swept.join swept11063 swept11112) (Swept.join swept11163 swept11211)) (Swept.join (Swept.join swept11262 swept11315) (Swept.join swept11367 (Swept.join swept11423 swept11475))))))

end BealWork.Sieve
end
