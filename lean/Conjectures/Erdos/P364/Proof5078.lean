import Conjectures.Erdos.P364.Masks

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, verify the finite EMW search and its bounds by kernel reduction.
-/

/- Slice5078.lean -/
section
namespace BealWork.Sieve

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment5078 : Screened 5078 5090 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment5090 : Screened 5090 5102 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment5102 : Screened 5102 5114 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment5114 : Screened 5114 5127 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment5127 : Screened 5127 5143 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment5143 : Screened 5143 5162 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment5162 : Screened 5162 5174 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment5174 : Screened 5174 5189 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment5189 : Screened 5189 5210 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment5210 : Screened 5210 5222 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment5222 : Screened 5222 5237 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment5237 : Screened 5237 5258 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment5258 : Screened 5258 5270 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment5270 : Screened 5270 5282 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment5282 : Screened 5282 5299 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment5299 : Screened 5299 5317 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment5317 : Screened 5317 5333 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment5333 : Screened 5333 5349 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment5349 : Screened 5349 5365 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment5365 : Screened 5365 5385 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment5385 : Screened 5385 5402 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment5402 : Screened 5402 5419 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment5419 : Screened 5419 5438 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment5438 : Screened 5438 5458 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment5458 : Screened 5458 5470 :=
  screenPass (by decide +kernel)

theorem slice5078 : Screened 5078 5470 :=
  (Screened.join (Screened.join (Screened.join (Screened.join segment5078 (Screened.join segment5090 segment5102)) (Screened.join segment5114 (Screened.join segment5127 segment5143))) (Screened.join (Screened.join segment5162 (Screened.join segment5174 segment5189)) (Screened.join segment5210 (Screened.join segment5222 segment5237)))) (Screened.join (Screened.join (Screened.join segment5258 (Screened.join segment5270 segment5282)) (Screened.join segment5299 (Screened.join segment5317 segment5333))) (Screened.join (Screened.join segment5349 (Screened.join segment5365 segment5385)) (Screened.join (Screened.join segment5402 segment5419) (Screened.join segment5438 segment5458)))))

end BealWork.Sieve
end

/- Slice5470.lean -/
section
namespace BealWork.Sieve

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment5470 : Screened 5470 5486 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment5486 : Screened 5486 5506 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment5506 : Screened 5506 5519 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment5519 : Screened 5519 5538 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment5538 : Screened 5538 5558 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment5558 : Screened 5558 5578 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment5578 : Screened 5578 5593 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment5593 : Screened 5593 5614 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment5614 : Screened 5614 5637 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment5637 : Screened 5637 5655 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment5655 : Screened 5655 5677 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment5677 : Screened 5677 5698 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment5698 : Screened 5698 5710 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment5710 : Screened 5710 5729 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment5729 : Screened 5729 5754 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment5754 : Screened 5754 5771 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment5771 : Screened 5771 5795 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment5795 : Screened 5795 5810 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment5810 : Screened 5810 5830 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment5830 : Screened 5830 5845 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment5845 : Screened 5845 5865 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment5865 : Screened 5865 5882 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment5882 : Screened 5882 5902 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment5902 : Screened 5902 5921 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment5921 : Screened 5921 5941 :=
  screenPass (by decide +kernel)

theorem slice5470 : Screened 5470 5941 :=
  (Screened.join (Screened.join (Screened.join (Screened.join segment5470 (Screened.join segment5486 segment5506)) (Screened.join segment5519 (Screened.join segment5538 segment5558))) (Screened.join (Screened.join segment5578 (Screened.join segment5593 segment5614)) (Screened.join segment5637 (Screened.join segment5655 segment5677)))) (Screened.join (Screened.join (Screened.join segment5698 (Screened.join segment5710 segment5729)) (Screened.join segment5754 (Screened.join segment5771 segment5795))) (Screened.join (Screened.join segment5810 (Screened.join segment5830 segment5845)) (Screened.join (Screened.join segment5865 segment5882) (Screened.join segment5902 segment5921)))))

end BealWork.Sieve
end

/- Slice5941.lean -/
section
namespace BealWork.Sieve

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment5941 : Screened 5941 5962 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment5962 : Screened 5962 5986 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment5986 : Screened 5986 6002 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment6002 : Screened 6002 6022 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment6022 : Screened 6022 6043 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment6043 : Screened 6043 6062 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment6062 : Screened 6062 6082 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment6082 : Screened 6082 6099 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment6099 : Screened 6099 6119 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment6119 : Screened 6119 6142 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment6142 : Screened 6142 6163 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment6163 : Screened 6163 6185 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment6185 : Screened 6185 6205 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment6205 : Screened 6205 6230 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment6230 : Screened 6230 6254 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment6254 : Screened 6254 6278 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment6278 : Screened 6278 6298 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment6298 : Screened 6298 6315 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment6315 : Screened 6315 6343 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment6343 : Screened 6343 6377 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment6377 : Screened 6377 6398 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment6398 : Screened 6398 6427 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment6427 : Screened 6427 6451 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment6451 : Screened 6451 6478 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment6478 : Screened 6478 6499 :=
  screenPass (by decide +kernel)

theorem slice5941 : Screened 5941 6499 :=
  (Screened.join (Screened.join (Screened.join (Screened.join segment5941 (Screened.join segment5962 segment5986)) (Screened.join segment6002 (Screened.join segment6022 segment6043))) (Screened.join (Screened.join segment6062 (Screened.join segment6082 segment6099)) (Screened.join segment6119 (Screened.join segment6142 segment6163)))) (Screened.join (Screened.join (Screened.join segment6185 (Screened.join segment6205 segment6230)) (Screened.join segment6254 (Screened.join segment6278 segment6298))) (Screened.join (Screened.join segment6315 (Screened.join segment6343 segment6377)) (Screened.join (Screened.join segment6398 segment6427) (Screened.join segment6451 segment6478)))))

end BealWork.Sieve
end

/- Slice6499.lean -/
section
namespace BealWork.Sieve

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment6499 : Screened 6499 6526 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment6526 : Screened 6526 6551 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment6551 : Screened 6551 6581 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment6581 : Screened 6581 6603 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment6603 : Screened 6603 6630 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment6630 : Screened 6630 6662 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment6662 : Screened 6662 6689 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment6689 : Screened 6689 6717 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment6717 : Screened 6717 6745 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment6745 : Screened 6745 6774 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment6774 : Screened 6774 6802 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment6802 : Screened 6802 6830 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment6830 : Screened 6830 6862 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment6862 : Screened 6862 6890 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment6890 : Screened 6890 6914 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment6914 : Screened 6914 6947 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment6947 : Screened 6947 6983 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment6983 : Screened 6983 7021 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment7021 : Screened 7021 7055 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment7055 : Screened 7055 7082 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment7082 : Screened 7082 7117 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment7117 : Screened 7117 7145 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment7145 : Screened 7145 7185 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment7185 : Screened 7185 7214 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment7214 : Screened 7214 7249 :=
  screenPass (by decide +kernel)

theorem slice6499 : Screened 6499 7249 :=
  (Screened.join (Screened.join (Screened.join (Screened.join segment6499 (Screened.join segment6526 segment6551)) (Screened.join segment6581 (Screened.join segment6603 segment6630))) (Screened.join (Screened.join segment6662 (Screened.join segment6689 segment6717)) (Screened.join segment6745 (Screened.join segment6774 segment6802)))) (Screened.join (Screened.join (Screened.join segment6830 (Screened.join segment6862 segment6890)) (Screened.join segment6914 (Screened.join segment6947 segment6983))) (Screened.join (Screened.join segment7021 (Screened.join segment7055 segment7082)) (Screened.join (Screened.join segment7117 segment7145) (Screened.join segment7185 segment7214)))))

end BealWork.Sieve
end

/- Slice7249.lean -/
section
namespace BealWork.Sieve

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment7249 : Screened 7249 7282 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment7282 : Screened 7282 7313 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment7313 : Screened 7313 7345 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment7345 : Screened 7345 7378 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment7378 : Screened 7378 7410 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment7410 : Screened 7410 7447 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment7447 : Screened 7447 7487 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment7487 : Screened 7487 7526 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment7526 : Screened 7526 7565 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment7565 : Screened 7565 7606 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment7606 : Screened 7606 7642 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment7642 : Screened 7642 7678 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment7678 : Screened 7678 7714 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment7714 : Screened 7714 7755 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment7755 : Screened 7755 7798 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment7798 : Screened 7798 7835 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment7835 : Screened 7835 7878 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment7878 : Screened 7878 7917 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment7917 : Screened 7917 7966 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment7966 : Screened 7966 8005 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment8005 : Screened 8005 8047 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment8047 : Screened 8047 8094 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment8094 : Screened 8094 8141 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment8141 : Screened 8141 8185 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment8185 : Screened 8185 8192 :=
  screenPass (by decide +kernel)

theorem slice7249 : Screened 7249 8192 :=
  (Screened.join (Screened.join (Screened.join (Screened.join segment7249 (Screened.join segment7282 segment7313)) (Screened.join segment7345 (Screened.join segment7378 segment7410))) (Screened.join (Screened.join segment7447 (Screened.join segment7487 segment7526)) (Screened.join segment7565 (Screened.join segment7606 segment7642)))) (Screened.join (Screened.join (Screened.join segment7678 (Screened.join segment7714 segment7755)) (Screened.join segment7798 (Screened.join segment7835 segment7878))) (Screened.join (Screened.join segment7917 (Screened.join segment7966 segment8005)) (Screened.join (Screened.join segment8047 segment8094) (Screened.join segment8141 segment8185)))))

end BealWork.Sieve
end
