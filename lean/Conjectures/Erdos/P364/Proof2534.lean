import Conjectures.Erdos.P364.Masks

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, verify the finite EMW search and its bounds by kernel reduction.
-/

/- Slice2534.lean -/
section
namespace BealWork.Sieve

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2534 : Screened 2534 2537 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2537 : Screened 2537 2542 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2542 : Screened 2542 2543 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2543 : Screened 2543 2545 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2545 : Screened 2545 2546 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2546 : Screened 2546 2553 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2553 : Screened 2553 2555 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2555 : Screened 2555 2556 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2556 : Screened 2556 2558 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2558 : Screened 2558 2561 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2561 : Screened 2561 2563 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2563 : Screened 2563 2566 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2566 : Screened 2566 2567 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2567 : Screened 2567 2569 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2569 : Screened 2569 2570 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2570 : Screened 2570 2571 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2571 : Screened 2571 2578 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2578 : Screened 2578 2579 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2579 : Screened 2579 2582 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2582 : Screened 2582 2583 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2583 : Screened 2583 2587 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2587 : Screened 2587 2590 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2590 : Screened 2590 2591 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2591 : Screened 2591 2594 :=
  screenPass (by decide +kernel)

theorem slice2534 : Screened 2534 2594 :=
  (Screened.join (Screened.join (Screened.join (Screened.join segment2534 (Screened.join segment2537 segment2542)) (Screened.join segment2543 (Screened.join segment2545 segment2546))) (Screened.join (Screened.join segment2553 (Screened.join segment2555 segment2556)) (Screened.join segment2558 (Screened.join segment2561 segment2563)))) (Screened.join (Screened.join (Screened.join segment2566 (Screened.join segment2567 segment2569)) (Screened.join segment2570 (Screened.join segment2571 segment2578))) (Screened.join (Screened.join segment2579 (Screened.join segment2582 segment2583)) (Screened.join segment2587 (Screened.join segment2590 segment2591)))))

end BealWork.Sieve
end

/- Slice2594.lean -/
section
namespace BealWork.Sieve

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2594 : Screened 2594 2598 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2598 : Screened 2598 2602 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2602 : Screened 2602 2603 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2603 : Screened 2603 2605 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2605 : Screened 2605 2606 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2606 : Screened 2606 2611 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2611 : Screened 2611 2615 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2615 : Screened 2615 2617 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2617 : Screened 2617 2618 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2618 : Screened 2618 2619 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2619 : Screened 2619 2623 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2623 : Screened 2623 2627 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2627 : Screened 2627 2630 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2630 : Screened 2630 2631 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2631 : Screened 2631 2635 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2635 : Screened 2635 2638 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2638 : Screened 2638 2639 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2639 : Screened 2639 2642 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2642 : Screened 2642 2643 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2643 : Screened 2643 2651 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2651 : Screened 2651 2654 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2654 : Screened 2654 2657 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2657 : Screened 2657 2658 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2658 : Screened 2658 2663 :=
  screenPass (by decide +kernel)

theorem slice2594 : Screened 2594 2663 :=
  (Screened.join (Screened.join (Screened.join (Screened.join segment2594 (Screened.join segment2598 segment2602)) (Screened.join segment2603 (Screened.join segment2605 segment2606))) (Screened.join (Screened.join segment2611 (Screened.join segment2615 segment2617)) (Screened.join segment2618 (Screened.join segment2619 segment2623)))) (Screened.join (Screened.join (Screened.join segment2627 (Screened.join segment2630 segment2631)) (Screened.join segment2635 (Screened.join segment2638 segment2639))) (Screened.join (Screened.join segment2642 (Screened.join segment2643 segment2651)) (Screened.join segment2654 (Screened.join segment2657 segment2658)))))

end BealWork.Sieve
end

/- Slice2663.lean -/
section
namespace BealWork.Sieve

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2663 : Screened 2663 2665 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2665 : Screened 2665 2667 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2667 : Screened 2667 2674 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2674 : Screened 2674 2678 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2678 : Screened 2678 2679 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2679 : Screened 2679 2683 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2683 : Screened 2683 2686 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2686 : Screened 2686 2689 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2689 : Screened 2689 2693 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2693 : Screened 2693 2698 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2698 : Screened 2698 2699 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2699 : Screened 2699 2702 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2702 : Screened 2702 2703 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2703 : Screened 2703 2707 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2707 : Screened 2707 2710 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2710 : Screened 2710 2711 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2711 : Screened 2711 2714 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2714 : Screened 2714 2717 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2717 : Screened 2717 2719 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2719 : Screened 2719 2722 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2722 : Screened 2722 2723 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2723 : Screened 2723 2726 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2726 : Screened 2726 2731 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2731 : Screened 2731 2735 :=
  screenPass (by decide +kernel)

theorem slice2663 : Screened 2663 2735 :=
  (Screened.join (Screened.join (Screened.join (Screened.join segment2663 (Screened.join segment2665 segment2667)) (Screened.join segment2674 (Screened.join segment2678 segment2679))) (Screened.join (Screened.join segment2683 (Screened.join segment2686 segment2689)) (Screened.join segment2693 (Screened.join segment2698 segment2699)))) (Screened.join (Screened.join (Screened.join segment2702 (Screened.join segment2703 segment2707)) (Screened.join segment2710 (Screened.join segment2711 segment2714))) (Screened.join (Screened.join segment2717 (Screened.join segment2719 segment2722)) (Screened.join segment2723 (Screened.join segment2726 segment2731)))))

end BealWork.Sieve
end
