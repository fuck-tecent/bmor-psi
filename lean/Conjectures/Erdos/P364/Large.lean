import Conjectures.Erdos.P364.Arithmetic

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, verify the finite EMW search and its bounds by kernel reduction.
-/

/- HighEnd.lean -/
section
namespace BealWork.Sieve

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem cover131072 : Covered 131072 139264 :=
  coverRows (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem cover139264 : Covered 139264 147456 :=
  coverRows (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem cover147456 : Covered 147456 155648 :=
  coverRows (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem cover155648 : Covered 155648 163840 :=
  coverRows (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem cover163840 : Covered 163840 172032 :=
  coverRows (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem cover172032 : Covered 172032 180224 :=
  coverRows (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem cover180224 : Covered 180224 188416 :=
  coverRows (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem cover188416 : Covered 188416 196608 :=
  coverRows (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem cover196608 : Covered 196608 204800 :=
  coverRows (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem cover204800 : Covered 204800 212992 :=
  coverRows (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem cover212992 : Covered 212992 221184 :=
  coverRows (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem cover221184 : Covered 221184 229376 :=
  coverRows (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem cover229376 : Covered 229376 237568 :=
  coverRows (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem cover237568 : Covered 237568 245760 :=
  coverRows (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem cover245760 : Covered 245760 253952 :=
  coverRows (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem cover253952 : Covered 253952 262144 :=
  coverRows (by decide +kernel)

theorem highEnd : Covered 131072 262144 :=
  (Covered.join (Covered.join (Covered.join (Covered.join cover131072 cover139264) (Covered.join cover147456 cover155648)) (Covered.join (Covered.join cover163840 cover172032) (Covered.join cover180224 cover188416))) (Covered.join (Covered.join (Covered.join cover196608 cover204800) (Covered.join cover212992 cover221184)) (Covered.join (Covered.join cover229376 cover237568) (Covered.join cover245760 cover253952))))

end BealWork.Sieve
end

/- HighBand.lean -/
section
namespace BealWork.Sieve

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem cover98304 : Covered 98304 102635 :=
  coverRows (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem cover102635 : Covered 102635 107608 :=
  coverRows (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem cover107608 : Covered 107608 113454 :=
  coverRows (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem cover113454 : Covered 113454 120436 :=
  coverRows (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem cover120436 : Covered 120436 128628 :=
  coverRows (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem cover128628 : Covered 128628 131072 :=
  coverRows (by decide +kernel)

theorem highBand : Covered 98304 131072 :=
  (Covered.join (Covered.join cover98304 (Covered.join cover102635 cover107608)) (Covered.join cover113454 (Covered.join cover120436 cover128628)))

end BealWork.Sieve
end

/- HighStrip.lean -/
section
namespace BealWork.Sieve

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem cover81920 : Covered 81920 84312 :=
  coverRows (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem cover84312 : Covered 84312 86956 :=
  coverRows (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem cover86956 : Covered 86956 89856 :=
  coverRows (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem cover89856 : Covered 89856 93087 :=
  coverRows (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem cover93087 : Covered 93087 96699 :=
  coverRows (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem cover96699 : Covered 96699 98304 :=
  coverRows (by decide +kernel)

theorem highStrip : Covered 81920 98304 :=
  (Covered.join (Covered.join cover81920 (Covered.join cover84312 cover86956)) (Covered.join cover89856 (Covered.join cover93087 cover96699)))

end BealWork.Sieve
end

/- HighLower.lean -/
section
namespace BealWork.Sieve

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem cover65536 : Covered 65536 66742 :=
  coverRows (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem cover66742 : Covered 66742 68006 :=
  coverRows (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem cover68006 : Covered 68006 69354 :=
  coverRows (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem cover69354 : Covered 69354 70778 :=
  coverRows (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem cover70778 : Covered 70778 72291 :=
  coverRows (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem cover72291 : Covered 72291 73920 :=
  coverRows (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem cover73920 : Covered 73920 75667 :=
  coverRows (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem cover75667 : Covered 75667 77540 :=
  coverRows (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem cover77540 : Covered 77540 79564 :=
  coverRows (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem cover79564 : Covered 79564 81756 :=
  coverRows (by decide +kernel)

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 500000 in
theorem cover81756 : Covered 81756 81920 :=
  coverRows (by decide +kernel)

theorem highLower : Covered 65536 81920 :=
  (Covered.join (Covered.join (Covered.join cover65536 cover66742) (Covered.join cover68006 (Covered.join cover69354 cover70778))) (Covered.join (Covered.join cover72291 (Covered.join cover73920 cover75667)) (Covered.join cover77540 (Covered.join cover79564 cover81756))))

end BealWork.Sieve
end
