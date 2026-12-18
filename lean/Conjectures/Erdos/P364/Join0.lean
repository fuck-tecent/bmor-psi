import Conjectures.Erdos.P364.Run00
import Conjectures.Erdos.P364.Run01
import Conjectures.Erdos.P364.Run02
import Conjectures.Erdos.P364.Run03
import Conjectures.Erdos.P364.Run04
import Conjectures.Erdos.P364.Run05
import Conjectures.Erdos.P364.Run06
import Conjectures.Erdos.P364.Run07
import Conjectures.Erdos.P364.Run08
import Conjectures.Erdos.P364.Run09
import Conjectures.Erdos.P364.Run10
import Conjectures.Erdos.P364.Run11
import Conjectures.Erdos.P364.Run12
import Conjectures.Erdos.P364.Run13
import Conjectures.Erdos.P364.Run14
import Conjectures.Erdos.P364.Run15
import Conjectures.Erdos.P364.Run16
import Conjectures.Erdos.P364.Run17
import Conjectures.Erdos.P364.Run18
import Conjectures.Erdos.P364.Run19
import Conjectures.Erdos.P364.Run20
import Conjectures.Erdos.P364.Run21
import Conjectures.Erdos.P364.Run22
import Conjectures.Erdos.P364.Run23
import Conjectures.Erdos.P364.Run24
import Conjectures.Erdos.P364.Run25
import Conjectures.Erdos.P364.Run26
import Conjectures.Erdos.P364.Run27
import Conjectures.Erdos.P364.Run28
import Conjectures.Erdos.P364.Run29
import Conjectures.Erdos.P364.Run30
import Conjectures.Erdos.P364.Run31
import Conjectures.Erdos.P364.Run32
import Conjectures.Erdos.P364.Run33
import Conjectures.Erdos.P364.Run34
import Conjectures.Erdos.P364.Run35
import Conjectures.Erdos.P364.Run36
import Conjectures.Erdos.P364.Run37
import Conjectures.Erdos.P364.Run38
import Conjectures.Erdos.P364.Run39
import Conjectures.Erdos.P364.Run40
import Conjectures.Erdos.P364.Run41
import Conjectures.Erdos.P364.Run42
import Conjectures.Erdos.P364.Run43
import Conjectures.Erdos.P364.Run44
import Conjectures.Erdos.P364.Run45
import Conjectures.Erdos.P364.Run46
import Conjectures.Erdos.P364.Run47
import Conjectures.Erdos.P364.Run48
import Conjectures.Erdos.P364.Run49
import Conjectures.Erdos.P364.Run50
import Conjectures.Erdos.P364.Run51
import Conjectures.Erdos.P364.Run52
import Conjectures.Erdos.P364.Run53
import Conjectures.Erdos.P364.Run54
import Conjectures.Erdos.P364.Run55
import Conjectures.Erdos.P364.Run56
import Conjectures.Erdos.P364.Run57
import Conjectures.Erdos.P364.Run58
import Conjectures.Erdos.P364.Run59

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, check the EMW lattice enumeration by kernel reduction.
-/

namespace BealWork.Packed

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s898 : Column false 1 0 1 2 :=
  Column.one (Ticket.close (t := ⟨false,1,0,1⟩) (by decide +kernel) s1 s94 s187 s280 s373 s466 s559 s672 s785)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s1352 : Column false 1 0 2 3 :=
  Column.one (Ticket.close (t := ⟨false,1,0,2⟩) (by decide +kernel) s899 s944 s989 s1034 s1079 s1124 s1169 s1230 s1291)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s1590 : Column false 1 0 3 4 :=
  Column.one (Ticket.close (t := ⟨false,1,0,3⟩) (by decide +kernel) s1353 s1382 s1411 s1440 s1457 s1474 s1491 s1524 s1557)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s1793 : Column false 1 0 5 6 :=
  Column.one (Ticket.close (t := ⟨false,1,0,5⟩) (by decide +kernel) s1592 s1621 s1650 s1679 s1688 s1697 s1706 s1735 s1764)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s1839 : Column false 1 0 6 7 :=
  Column.one (Ticket.close (t := ⟨false,1,0,6⟩) (by decide +kernel) s1794 s1799 s1804 s1809 s1810 s1811 s1812 s1821 s1830)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s1969 : Column false 1 0 7 8 :=
  Column.one (Ticket.close (t := ⟨false,1,0,7⟩) (by decide +kernel) s1840 s1857 s1874 s1891 s1900 s1909 s1918 s1935 s1952)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s2076 : Column false 1 0 10 11 :=
  Column.one (Ticket.close (t := ⟨false,1,0,10⟩) (by decide +kernel) s1971 s1984 s1997 s2010 s2015 s2020 s2025 s2042 s2059)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s2134 : Column false 1 0 11 12 :=
  Column.one (Ticket.close (t := ⟨false,1,0,11⟩) (by decide +kernel) s2077 s2086 s2095 s2104 s2105 s2106 s2107 s2116 s2125)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s2193 : Column false 1 0 13 14 :=
  Column.one (Ticket.close (t := ⟨false,1,0,13⟩) (by decide +kernel) s2136 s2145 s2154 s2163 s2164 s2165 s2166 s2175 s2184)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s2251 : Column false 1 0 14 15 :=
  Column.one (Ticket.close (t := ⟨false,1,0,14⟩) (by decide +kernel) s2194 s2203 s2212 s2221 s2222 s2223 s2224 s2233 s2242)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s2261 : Column false 1 0 15 16 :=
  Column.one (Ticket.close (t := ⟨false,1,0,15⟩) (by decide +kernel) s2252 s2253 s2254 s2255 s2256 s2257 s2258 s2259 s2260)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s2320 : Column false 1 0 17 18 :=
  Column.one (Ticket.close (t := ⟨false,1,0,17⟩) (by decide +kernel) s2263 s2272 s2281 s2290 s2291 s2292 s2293 s2302 s2311)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s2379 : Column false 1 0 19 20 :=
  Column.one (Ticket.close (t := ⟨false,1,0,19⟩) (by decide +kernel) s2322 s2331 s2340 s2349 s2350 s2351 s2352 s2361 s2370)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s2390 : Column false 1 0 21 22 :=
  Column.one (Ticket.close (t := ⟨false,1,0,21⟩) (by decide +kernel) s2381 s2382 s2383 s2384 s2385 s2386 s2387 s2388 s2389)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s2442 : Column false 1 0 22 23 :=
  Column.one (Ticket.close (t := ⟨false,1,0,22⟩) (by decide +kernel) s2391 s2398 s2405 s2412 s2413 s2414 s2415 s2424 s2433)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s2476 : Column false 1 0 23 24 :=
  Column.one (Ticket.close (t := ⟨false,1,0,23⟩) (by decide +kernel) s2443 s2448 s2453 s2458 s2459 s2460 s2461 s2466 s2471)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s2511 : Column false 1 0 26 27 :=
  Column.one (Ticket.close (t := ⟨false,1,0,26⟩) (by decide +kernel) s2478 s2483 s2488 s2493 s2494 s2495 s2496 s2501 s2506)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s2546 : Column false 1 0 29 30 :=
  Column.one (Ticket.close (t := ⟨false,1,0,29⟩) (by decide +kernel) s2513 s2518 s2523 s2528 s2529 s2530 s2531 s2536 s2541)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s2556 : Column false 1 0 30 31 :=
  Column.one (Ticket.close (t := ⟨false,1,0,30⟩) (by decide +kernel) s2547 s2548 s2549 s2550 s2551 s2552 s2553 s2554 s2555)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s2578 : Column false 1 0 31 32 :=
  Column.one (Ticket.close (t := ⟨false,1,0,31⟩) (by decide +kernel) s2557 s2558 s2559 s2560 s2561 s2562 s2563 s2568 s2573)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s2589 : Column false 1 0 33 34 :=
  Column.one (Ticket.close (t := ⟨false,1,0,33⟩) (by decide +kernel) s2580 s2581 s2582 s2583 s2584 s2585 s2586 s2587 s2588)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s2623 : Column false 1 0 34 35 :=
  Column.one (Ticket.close (t := ⟨false,1,0,34⟩) (by decide +kernel) s2590 s2595 s2600 s2605 s2606 s2607 s2608 s2613 s2618)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s2633 : Column false 1 0 35 36 :=
  Column.one (Ticket.close (t := ⟨false,1,0,35⟩) (by decide +kernel) s2624 s2625 s2626 s2627 s2628 s2629 s2630 s2631 s2632)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s2644 : Column false 1 0 37 38 :=
  Column.one (Ticket.close (t := ⟨false,1,0,37⟩) (by decide +kernel) s2635 s2636 s2637 s2638 s2639 s2640 s2641 s2642 s2643)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s2654 : Column false 1 0 38 39 :=
  Column.one (Ticket.close (t := ⟨false,1,0,38⟩) (by decide +kernel) s2645 s2646 s2647 s2648 s2649 s2650 s2651 s2652 s2653)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s2664 : Column false 1 0 39 40 :=
  Column.one (Ticket.close (t := ⟨false,1,0,39⟩) (by decide +kernel) s2655 s2656 s2657 s2658 s2659 s2660 s2661 s2662 s2663)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s2675 : Column false 1 0 41 42 :=
  Column.one (Ticket.close (t := ⟨false,1,0,41⟩) (by decide +kernel) s2666 s2667 s2668 s2669 s2670 s2671 s2672 s2673 s2674)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s2685 : Column false 1 0 42 43 :=
  Column.one (Ticket.close (t := ⟨false,1,0,42⟩) (by decide +kernel) s2676 s2677 s2678 s2679 s2680 s2681 s2682 s2683 s2684)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s2695 : Column false 1 0 43 44 :=
  Column.one (Ticket.close (t := ⟨false,1,0,43⟩) (by decide +kernel) s2686 s2687 s2688 s2689 s2690 s2691 s2692 s2693 s2694)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s2706 : Column false 1 0 46 47 :=
  Column.one (Ticket.close (t := ⟨false,1,0,46⟩) (by decide +kernel) s2697 s2698 s2699 s2700 s2701 s2702 s2703 s2704 s2705)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s2716 : Column false 1 0 47 48 :=
  Column.one (Ticket.close (t := ⟨false,1,0,47⟩) (by decide +kernel) s2707 s2708 s2709 s2710 s2711 s2712 s2713 s2714 s2715)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s2727 : Column false 1 0 53 54 :=
  Column.one (Ticket.close (t := ⟨false,1,0,53⟩) (by decide +kernel) s2718 s2719 s2720 s2721 s2722 s2723 s2724 s2725 s2726)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s2738 : Column false 1 0 55 56 :=
  Column.one (Ticket.close (t := ⟨false,1,0,55⟩) (by decide +kernel) s2729 s2730 s2731 s2732 s2733 s2734 s2735 s2736 s2737)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s2749 : Column false 1 0 58 59 :=
  Column.one (Ticket.close (t := ⟨false,1,0,58⟩) (by decide +kernel) s2740 s2741 s2742 s2743 s2744 s2745 s2746 s2747 s2748)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s2759 : Column false 1 0 59 60 :=
  Column.one (Ticket.close (t := ⟨false,1,0,59⟩) (by decide +kernel) s2750 s2751 s2752 s2753 s2754 s2755 s2756 s2757 s2758)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s2770 : Column false 1 0 61 62 :=
  Column.one (Ticket.close (t := ⟨false,1,0,61⟩) (by decide +kernel) s2761 s2762 s2763 s2764 s2765 s2766 s2767 s2768 s2769)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s2780 : Column false 1 0 62 63 :=
  Column.one (Ticket.close (t := ⟨false,1,0,62⟩) (by decide +kernel) s2771 s2772 s2773 s2774 s2775 s2776 s2777 s2778 s2779)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s2791 : Column false 1 0 65 66 :=
  Column.one (Ticket.close (t := ⟨false,1,0,65⟩) (by decide +kernel) s2782 s2783 s2784 s2785 s2786 s2787 s2788 s2789 s2790)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s2802 : Column false 1 0 67 68 :=
  Column.one (Ticket.close (t := ⟨false,1,0,67⟩) (by decide +kernel) s2793 s2794 s2795 s2796 s2797 s2798 s2799 s2800 s2801)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s2813 : Column false 1 0 70 71 :=
  Column.one (Ticket.close (t := ⟨false,1,0,70⟩) (by decide +kernel) s2804 s2805 s2806 s2807 s2808 s2809 s2810 s2811 s2812)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s2823 : Column false 1 0 71 72 :=
  Column.one (Ticket.close (t := ⟨false,1,0,71⟩) (by decide +kernel) s2814 s2815 s2816 s2817 s2818 s2819 s2820 s2821 s2822)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s2834 : Column false 1 0 73 74 :=
  Column.one (Ticket.close (t := ⟨false,1,0,73⟩) (by decide +kernel) s2825 s2826 s2827 s2828 s2829 s2830 s2831 s2832 s2833)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s2844 : Column false 1 0 74 75 :=
  Column.one (Ticket.close (t := ⟨false,1,0,74⟩) (by decide +kernel) s2835 s2836 s2837 s2838 s2839 s2840 s2841 s2842 s2843)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s2855 : Column false 1 0 77 78 :=
  Column.one (Ticket.close (t := ⟨false,1,0,77⟩) (by decide +kernel) s2846 s2847 s2848 s2849 s2850 s2851 s2852 s2853 s2854)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s2866 : Column false 1 0 79 80 :=
  Column.one (Ticket.close (t := ⟨false,1,0,79⟩) (by decide +kernel) s2857 s2858 s2859 s2860 s2861 s2862 s2863 s2864 s2865)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s2877 : Column false 1 0 82 83 :=
  Column.one (Ticket.close (t := ⟨false,1,0,82⟩) (by decide +kernel) s2868 s2869 s2870 s2871 s2872 s2873 s2874 s2875 s2876)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s2887 : Column false 1 0 83 84 :=
  Column.one (Ticket.close (t := ⟨false,1,0,83⟩) (by decide +kernel) s2878 s2879 s2880 s2881 s2882 s2883 s2884 s2885 s2886)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s2898 : Column false 1 0 85 86 :=
  Column.one (Ticket.close (t := ⟨false,1,0,85⟩) (by decide +kernel) s2889 s2890 s2891 s2892 s2893 s2894 s2895 s2896 s2897)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s2908 : Column false 1 0 86 87 :=
  Column.one (Ticket.close (t := ⟨false,1,0,86⟩) (by decide +kernel) s2899 s2900 s2901 s2902 s2903 s2904 s2905 s2906 s2907)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s2919 : Column false 1 0 89 90 :=
  Column.one (Ticket.close (t := ⟨false,1,0,89⟩) (by decide +kernel) s2910 s2911 s2912 s2913 s2914 s2915 s2916 s2917 s2918)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s2930 : Column false 1 0 91 92 :=
  Column.one (Ticket.close (t := ⟨false,1,0,91⟩) (by decide +kernel) s2921 s2922 s2923 s2924 s2925 s2926 s2927 s2928 s2929)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s2941 : Column false 1 0 94 95 :=
  Column.one (Ticket.close (t := ⟨false,1,0,94⟩) (by decide +kernel) s2932 s2933 s2934 s2935 s2936 s2937 s2938 s2939 s2940)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s2951 : Column false 1 0 95 96 :=
  Column.one (Ticket.close (t := ⟨false,1,0,95⟩) (by decide +kernel) s2942 s2943 s2944 s2945 s2946 s2947 s2948 s2949 s2950)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s2962 : Column false 1 0 97 98 :=
  Column.one (Ticket.close (t := ⟨false,1,0,97⟩) (by decide +kernel) s2953 s2954 s2955 s2956 s2957 s2958 s2959 s2960 s2961)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s2973 : Column false 1 0 101 102 :=
  Column.one (Ticket.close (t := ⟨false,1,0,101⟩) (by decide +kernel) s2964 s2965 s2966 s2967 s2968 s2969 s2970 s2971 s2972)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s2984 : Column false 1 0 103 104 :=
  Column.one (Ticket.close (t := ⟨false,1,0,103⟩) (by decide +kernel) s2975 s2976 s2977 s2978 s2979 s2980 s2981 s2982 s2983)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s2995 : Column false 1 0 106 107 :=
  Column.one (Ticket.close (t := ⟨false,1,0,106⟩) (by decide +kernel) s2986 s2987 s2988 s2989 s2990 s2991 s2992 s2993 s2994)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s3005 : Column false 1 0 107 108 :=
  Column.one (Ticket.close (t := ⟨false,1,0,107⟩) (by decide +kernel) s2996 s2997 s2998 s2999 s3000 s3001 s3002 s3003 s3004)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s3016 : Column false 1 0 109 110 :=
  Column.one (Ticket.close (t := ⟨false,1,0,109⟩) (by decide +kernel) s3007 s3008 s3009 s3010 s3011 s3012 s3013 s3014 s3015)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s3026 : Column false 1 0 110 111 :=
  Column.one (Ticket.close (t := ⟨false,1,0,110⟩) (by decide +kernel) s3017 s3018 s3019 s3020 s3021 s3022 s3023 s3024 s3025)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s3037 : Column false 1 0 113 114 :=
  Column.one (Ticket.close (t := ⟨false,1,0,113⟩) (by decide +kernel) s3028 s3029 s3030 s3031 s3032 s3033 s3034 s3035 s3036)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s3048 : Column false 1 0 115 116 :=
  Column.one (Ticket.close (t := ⟨false,1,0,115⟩) (by decide +kernel) s3039 s3040 s3041 s3042 s3043 s3044 s3045 s3046 s3047)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s3059 : Column false 1 0 118 119 :=
  Column.one (Ticket.close (t := ⟨false,1,0,118⟩) (by decide +kernel) s3050 s3051 s3052 s3053 s3054 s3055 s3056 s3057 s3058)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s3069 : Column false 1 0 119 120 :=
  Column.one (Ticket.close (t := ⟨false,1,0,119⟩) (by decide +kernel) s3060 s3061 s3062 s3063 s3064 s3065 s3066 s3067 s3068)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s3080 : Column false 1 0 122 123 :=
  Column.one (Ticket.close (t := ⟨false,1,0,122⟩) (by decide +kernel) s3071 s3072 s3073 s3074 s3075 s3076 s3077 s3078 s3079)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s3091 : Column false 1 0 127 128 :=
  Column.one (Ticket.close (t := ⟨false,1,0,127⟩) (by decide +kernel) s3082 s3083 s3084 s3085 s3086 s3087 s3088 s3089 s3090)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s3102 : Column false 1 0 130 131 :=
  Column.one (Ticket.close (t := ⟨false,1,0,130⟩) (by decide +kernel) s3093 s3094 s3095 s3096 s3097 s3098 s3099 s3100 s3101)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s3112 : Column false 1 0 131 132 :=
  Column.one (Ticket.close (t := ⟨false,1,0,131⟩) (by decide +kernel) s3103 s3104 s3105 s3106 s3107 s3108 s3109 s3110 s3111)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s3123 : Column false 1 0 133 134 :=
  Column.one (Ticket.close (t := ⟨false,1,0,133⟩) (by decide +kernel) s3114 s3115 s3116 s3117 s3118 s3119 s3120 s3121 s3122)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s3133 : Column false 1 0 134 135 :=
  Column.one (Ticket.close (t := ⟨false,1,0,134⟩) (by decide +kernel) s3124 s3125 s3126 s3127 s3128 s3129 s3130 s3131 s3132)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s3147 : Column false 1 0 142 143 :=
  Column.one (Ticket.close (t := ⟨false,1,0,142⟩) (by decide +kernel) s3138 s3139 s3140 s3141 s3142 s3143 s3144 s3145 s3146)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s3159 : Column false 1 0 146 147 :=
  Column.one (Ticket.close (t := ⟨false,1,0,146⟩) (by decide +kernel) s3150 s3151 s3152 s3153 s3154 s3155 s3156 s3157 s3158)

theorem row0_1_0 : Row false 1 0 :=
  (Column.join (Column.join (Column.join (Column.join (Column.join (Column.join (Column.join (Column.join s898 s1352) (Column.join s1590 (Column.join s1591 s1793))) (Column.join (Column.join s1839 (Column.join s1969 s1970)) (Column.join s2076 (Column.join s2134 s2135)))) (Column.join (Column.join (Column.join s2193 (Column.join s2251 s2261)) (Column.join s2262 (Column.join s2320 s2321))) (Column.join (Column.join s2379 (Column.join s2380 s2390)) (Column.join s2442 (Column.join s2476 s2477))))) (Column.join (Column.join (Column.join (Column.join s2511 s2512) (Column.join s2546 (Column.join s2556 s2578))) (Column.join (Column.join s2579 (Column.join s2589 s2623)) (Column.join s2633 (Column.join s2634 s2644)))) (Column.join (Column.join (Column.join s2654 (Column.join s2664 s2665)) (Column.join s2675 (Column.join s2685 s2695))) (Column.join (Column.join s2696 (Column.join s2706 s2716)) (Column.join s2717 (Column.join s2727 s2728)))))) (Column.join (Column.join (Column.join (Column.join (Column.join s2738 s2739) (Column.join s2749 (Column.join s2759 s2760))) (Column.join (Column.join s2770 (Column.join s2780 s2781)) (Column.join s2791 (Column.join s2792 s2802)))) (Column.join (Column.join (Column.join s2803 (Column.join s2813 s2823)) (Column.join s2824 (Column.join s2834 s2844))) (Column.join (Column.join s2845 (Column.join s2855 s2856)) (Column.join s2866 (Column.join s2867 s2877))))) (Column.join (Column.join (Column.join (Column.join s2887 s2888) (Column.join s2898 (Column.join s2908 s2909))) (Column.join (Column.join s2919 (Column.join s2920 s2930)) (Column.join s2931 (Column.join s2941 s2951)))) (Column.join (Column.join (Column.join s2952 (Column.join s2962 s2963)) (Column.join s2973 (Column.join s2974 s2984))) (Column.join (Column.join s2985 (Column.join s2995 s3005)) (Column.join s3006 (Column.join s3016 s3026))))))) (Column.join (Column.join (Column.join (Column.join (Column.join (Column.join s3027 s3037) (Column.join s3038 (Column.join s3048 s3049))) (Column.join (Column.join s3059 (Column.join s3069 s3070)) (Column.join s3080 (Column.join s3081 s3091)))) (Column.join (Column.join (Column.join s3092 (Column.join s3102 s3112)) (Column.join s3113 (Column.join s3123 s3133))) (Column.join (Column.join s3134 (Column.join s3135 s3136)) (Column.join s3137 (Column.join s3147 s3148))))) (Column.join (Column.join (Column.join (Column.join s3149 s3159) (Column.join s3160 (Column.join s3161 s3162))) (Column.join (Column.join s3163 (Column.join s3164 s3165)) (Column.join s3166 (Column.join s3167 s3168)))) (Column.join (Column.join (Column.join s3169 (Column.join s3170 s3171)) (Column.join s3172 (Column.join s3173 s3174))) (Column.join (Column.join s3175 (Column.join s3176 s3177)) (Column.join s3178 (Column.join s3179 s3180)))))) (Column.join (Column.join (Column.join (Column.join (Column.join s3181 s3182) (Column.join s3183 (Column.join s3184 s3185))) (Column.join (Column.join s3186 (Column.join s3187 s3188)) (Column.join s3189 (Column.join s3190 s3191)))) (Column.join (Column.join (Column.join s3192 (Column.join s3193 s3194)) (Column.join s3195 (Column.join s3196 s3197))) (Column.join (Column.join s3198 (Column.join s3199 s3200)) (Column.join s3201 (Column.join s3202 s3203))))) (Column.join (Column.join (Column.join (Column.join s3204 s3205) (Column.join s3206 (Column.join s3207 s3208))) (Column.join (Column.join s3209 (Column.join s3210 s3211)) (Column.join s3212 (Column.join s3213 s3214)))) (Column.join (Column.join (Column.join s3215 (Column.join s3216 s3217)) (Column.join s3218 (Column.join s3219 s3220))) (Column.join (Column.join s3221 (Column.join s3222 s3223)) (Column.join s3224 (Column.join s3225 s3226)))))))) (Column.join (Column.join (Column.join (Column.join (Column.join (Column.join (Column.join s3227 s3228) (Column.join s3229 (Column.join s3230 s3231))) (Column.join (Column.join s3232 (Column.join s3233 s3234)) (Column.join s3235 (Column.join s3236 s3237)))) (Column.join (Column.join (Column.join s3238 (Column.join s3239 s3240)) (Column.join s3241 (Column.join s3242 s3243))) (Column.join (Column.join s3244 (Column.join s3245 s3246)) (Column.join s3247 (Column.join s3248 s3249))))) (Column.join (Column.join (Column.join (Column.join s3250 s3251) (Column.join s3252 (Column.join s3253 s3254))) (Column.join (Column.join s3255 (Column.join s3256 s3257)) (Column.join s3258 (Column.join s3259 s3260)))) (Column.join (Column.join (Column.join s3261 (Column.join s3262 s3263)) (Column.join s3264 (Column.join s3265 s3266))) (Column.join (Column.join s3267 (Column.join s3268 s3269)) (Column.join s3270 (Column.join s3271 s3272)))))) (Column.join (Column.join (Column.join (Column.join (Column.join s3273 s3274) (Column.join s3275 (Column.join s3276 s3277))) (Column.join (Column.join s3278 (Column.join s3279 s3280)) (Column.join s3281 (Column.join s3282 s3283)))) (Column.join (Column.join (Column.join s3284 (Column.join s3285 s3286)) (Column.join s3287 (Column.join s3288 s3289))) (Column.join (Column.join s3290 (Column.join s3291 s3292)) (Column.join s3293 (Column.join s3294 s3295))))) (Column.join (Column.join (Column.join (Column.join s3296 s3297) (Column.join s3298 (Column.join s3299 s3300))) (Column.join (Column.join s3301 (Column.join s3302 s3303)) (Column.join s3304 (Column.join s3305 s3306)))) (Column.join (Column.join (Column.join s3307 (Column.join s3308 s3309)) (Column.join s3310 (Column.join s3311 s3312))) (Column.join (Column.join s3313 (Column.join s3314 s3315)) (Column.join s3316 (Column.join s3317 s3318))))))) (Column.join (Column.join (Column.join (Column.join (Column.join (Column.join s3319 s3320) (Column.join s3321 (Column.join s3322 s3323))) (Column.join (Column.join s3324 (Column.join s3325 s3326)) (Column.join s3327 (Column.join s3328 s3329)))) (Column.join (Column.join (Column.join s3330 (Column.join s3331 s3332)) (Column.join s3333 (Column.join s3334 s3335))) (Column.join (Column.join s3336 (Column.join s3337 s3338)) (Column.join s3339 (Column.join s3340 s3341))))) (Column.join (Column.join (Column.join (Column.join s3342 s3343) (Column.join s3344 (Column.join s3345 s3346))) (Column.join (Column.join s3347 (Column.join s3348 s3349)) (Column.join s3350 (Column.join s3351 s3352)))) (Column.join (Column.join (Column.join s3353 (Column.join s3354 s3355)) (Column.join s3356 (Column.join s3357 s3358))) (Column.join (Column.join s3359 (Column.join s3360 s3361)) (Column.join s3362 (Column.join s3363 s3364)))))) (Column.join (Column.join (Column.join (Column.join (Column.join s3365 s3366) (Column.join s3367 (Column.join s3368 s3369))) (Column.join (Column.join s3370 (Column.join s3371 s3372)) (Column.join s3373 (Column.join s3374 s3375)))) (Column.join (Column.join (Column.join s3376 (Column.join s3377 s3378)) (Column.join s3379 (Column.join s3380 s3381))) (Column.join (Column.join s3382 (Column.join s3383 s3384)) (Column.join s3385 (Column.join s3386 s3387))))) (Column.join (Column.join (Column.join (Column.join s3388 (Column.join s3389 s3390)) (Column.join s3391 (Column.join s3392 s3393))) (Column.join (Column.join s3394 (Column.join s3395 s3396)) (Column.join s3397 (Column.join s3398 s3399)))) (Column.join (Column.join (Column.join s3400 (Column.join s3401 s3402)) (Column.join s3403 (Column.join s3404 s3405))) (Column.join (Column.join s3406 (Column.join s3407 s3408)) (Column.join s3409 (Column.join s3410 s3411)))))))))

theorem vert0_1 : Vertical false 1 2 :=
  Vertical.one (Horizontal.one row0_1_0)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s3458 : Column false 2 0 3 4 :=
  Column.one (Ticket.close (t := ⟨false,2,0,3⟩) (by decide +kernel) s3413 s3418 s3423 s3428 s3429 s3430 s3431 s3440 s3449)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s3565 : Column false 2 0 5 6 :=
  Column.one (Ticket.close (t := ⟨false,2,0,5⟩) (by decide +kernel) s3460 s3473 s3486 s3499 s3504 s3509 s3514 s3531 s3548)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s3624 : Column false 2 0 7 8 :=
  Column.one (Ticket.close (t := ⟨false,2,0,7⟩) (by decide +kernel) s3567 s3576 s3585 s3594 s3595 s3596 s3597 s3606 s3615)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s3677 : Column false 2 0 11 12 :=
  Column.one (Ticket.close (t := ⟨false,2,0,11⟩) (by decide +kernel) s3626 s3633 s3640 s3647 s3648 s3649 s3650 s3659 s3668)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s3712 : Column false 2 0 13 14 :=
  Column.one (Ticket.close (t := ⟨false,2,0,13⟩) (by decide +kernel) s3679 s3684 s3689 s3694 s3695 s3696 s3697 s3702 s3707)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s3723 : Column false 2 0 15 16 :=
  Column.one (Ticket.close (t := ⟨false,2,0,15⟩) (by decide +kernel) s3714 s3715 s3716 s3717 s3718 s3719 s3720 s3721 s3722)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s3758 : Column false 2 0 17 18 :=
  Column.one (Ticket.close (t := ⟨false,2,0,17⟩) (by decide +kernel) s3725 s3730 s3735 s3740 s3741 s3742 s3743 s3748 s3753)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s3769 : Column false 2 0 19 20 :=
  Column.one (Ticket.close (t := ⟨false,2,0,19⟩) (by decide +kernel) s3760 s3761 s3762 s3763 s3764 s3765 s3766 s3767 s3768)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s3780 : Column false 2 0 21 22 :=
  Column.one (Ticket.close (t := ⟨false,2,0,21⟩) (by decide +kernel) s3771 s3772 s3773 s3774 s3775 s3776 s3777 s3778 s3779)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s3791 : Column false 2 0 23 24 :=
  Column.one (Ticket.close (t := ⟨false,2,0,23⟩) (by decide +kernel) s3782 s3783 s3784 s3785 s3786 s3787 s3788 s3789 s3790)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s3802 : Column false 2 0 29 30 :=
  Column.one (Ticket.close (t := ⟨false,2,0,29⟩) (by decide +kernel) s3793 s3794 s3795 s3796 s3797 s3798 s3799 s3800 s3801)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s3813 : Column false 2 0 31 32 :=
  Column.one (Ticket.close (t := ⟨false,2,0,31⟩) (by decide +kernel) s3804 s3805 s3806 s3807 s3808 s3809 s3810 s3811 s3812)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s3824 : Column false 2 0 35 36 :=
  Column.one (Ticket.close (t := ⟨false,2,0,35⟩) (by decide +kernel) s3815 s3816 s3817 s3818 s3819 s3820 s3821 s3822 s3823)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s3835 : Column false 2 0 37 38 :=
  Column.one (Ticket.close (t := ⟨false,2,0,37⟩) (by decide +kernel) s3826 s3827 s3828 s3829 s3830 s3831 s3832 s3833 s3834)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s3846 : Column false 2 0 41 42 :=
  Column.one (Ticket.close (t := ⟨false,2,0,41⟩) (by decide +kernel) s3837 s3838 s3839 s3840 s3841 s3842 s3843 s3844 s3845)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s3857 : Column false 2 0 43 44 :=
  Column.one (Ticket.close (t := ⟨false,2,0,43⟩) (by decide +kernel) s3848 s3849 s3850 s3851 s3852 s3853 s3854 s3855 s3856)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s3868 : Column false 2 0 47 48 :=
  Column.one (Ticket.close (t := ⟨false,2,0,47⟩) (by decide +kernel) s3859 s3860 s3861 s3862 s3863 s3864 s3865 s3866 s3867)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s3879 : Column false 2 0 53 54 :=
  Column.one (Ticket.close (t := ⟨false,2,0,53⟩) (by decide +kernel) s3870 s3871 s3872 s3873 s3874 s3875 s3876 s3877 s3878)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s3890 : Column false 2 0 55 56 :=
  Column.one (Ticket.close (t := ⟨false,2,0,55⟩) (by decide +kernel) s3881 s3882 s3883 s3884 s3885 s3886 s3887 s3888 s3889)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s3901 : Column false 2 0 59 60 :=
  Column.one (Ticket.close (t := ⟨false,2,0,59⟩) (by decide +kernel) s3892 s3893 s3894 s3895 s3896 s3897 s3898 s3899 s3900)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s3912 : Column false 2 0 61 62 :=
  Column.one (Ticket.close (t := ⟨false,2,0,61⟩) (by decide +kernel) s3903 s3904 s3905 s3906 s3907 s3908 s3909 s3910 s3911)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s3923 : Column false 2 0 65 66 :=
  Column.one (Ticket.close (t := ⟨false,2,0,65⟩) (by decide +kernel) s3914 s3915 s3916 s3917 s3918 s3919 s3920 s3921 s3922)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s3934 : Column false 2 0 67 68 :=
  Column.one (Ticket.close (t := ⟨false,2,0,67⟩) (by decide +kernel) s3925 s3926 s3927 s3928 s3929 s3930 s3931 s3932 s3933)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s3945 : Column false 2 0 71 72 :=
  Column.one (Ticket.close (t := ⟨false,2,0,71⟩) (by decide +kernel) s3936 s3937 s3938 s3939 s3940 s3941 s3942 s3943 s3944)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s3956 : Column false 2 0 73 74 :=
  Column.one (Ticket.close (t := ⟨false,2,0,73⟩) (by decide +kernel) s3947 s3948 s3949 s3950 s3951 s3952 s3953 s3954 s3955)

theorem row0_2_0 : Row false 2 0 :=
  (Column.join (Column.join (Column.join (Column.join (Column.join (Column.join (Column.join s3412 s3458) (Column.join s3459 s3565)) (Column.join (Column.join s3566 s3624) (Column.join s3625 s3677))) (Column.join (Column.join (Column.join s3678 s3712) (Column.join s3713 s3723)) (Column.join (Column.join s3724 s3758) (Column.join s3759 (Column.join s3769 s3770))))) (Column.join (Column.join (Column.join (Column.join s3780 s3781) (Column.join s3791 s3792)) (Column.join (Column.join s3802 s3803) (Column.join s3813 (Column.join s3814 s3824)))) (Column.join (Column.join (Column.join s3825 s3835) (Column.join s3836 s3846)) (Column.join (Column.join s3847 s3857) (Column.join s3858 (Column.join s3868 s3869)))))) (Column.join (Column.join (Column.join (Column.join (Column.join s3879 s3880) (Column.join s3890 s3891)) (Column.join (Column.join s3901 s3902) (Column.join s3912 s3913))) (Column.join (Column.join (Column.join s3923 s3924) (Column.join s3934 s3935)) (Column.join (Column.join s3945 s3946) (Column.join s3956 (Column.join s3957 s3958))))) (Column.join (Column.join (Column.join (Column.join s3959 s3960) (Column.join s3961 s3962)) (Column.join (Column.join s3963 s3964) (Column.join s3965 (Column.join s3966 s3967)))) (Column.join (Column.join (Column.join s3968 s3969) (Column.join s3970 s3971)) (Column.join (Column.join s3972 s3973) (Column.join s3974 (Column.join s3975 s3976))))))) (Column.join (Column.join (Column.join (Column.join (Column.join (Column.join s3977 s3978) (Column.join s3979 s3980)) (Column.join (Column.join s3981 s3982) (Column.join s3983 s3984))) (Column.join (Column.join (Column.join s3985 s3986) (Column.join s3987 s3988)) (Column.join (Column.join s3989 s3990) (Column.join s3991 (Column.join s3992 s3993))))) (Column.join (Column.join (Column.join (Column.join s3994 s3995) (Column.join s3996 s3997)) (Column.join (Column.join s3998 s3999) (Column.join s4000 (Column.join s4001 s4002)))) (Column.join (Column.join (Column.join s4003 s4004) (Column.join s4005 s4006)) (Column.join (Column.join s4007 s4008) (Column.join s4009 (Column.join s4010 s4011)))))) (Column.join (Column.join (Column.join (Column.join (Column.join s4012 s4013) (Column.join s4014 s4015)) (Column.join (Column.join s4016 s4017) (Column.join s4018 s4019))) (Column.join (Column.join (Column.join s4020 s4021) (Column.join s4022 s4023)) (Column.join (Column.join s4024 s4025) (Column.join s4026 (Column.join s4027 s4028))))) (Column.join (Column.join (Column.join (Column.join s4029 s4030) (Column.join s4031 s4032)) (Column.join (Column.join s4033 s4034) (Column.join s4035 (Column.join s4036 s4037)))) (Column.join (Column.join (Column.join s4038 s4039) (Column.join s4040 s4041)) (Column.join (Column.join s4042 s4043) (Column.join s4044 (Column.join s4045 s4046))))))))

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s4249 : Column false 2 1 3 4 :=
  Column.one (Ticket.close (t := ⟨false,2,1,3⟩) (by decide +kernel) s4048 s4077 s4106 s4135 s4144 s4153 s4162 s4191 s4220)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s4308 : Column false 2 1 7 8 :=
  Column.one (Ticket.close (t := ⟨false,2,1,7⟩) (by decide +kernel) s4251 s4260 s4269 s4278 s4279 s4280 s4281 s4290 s4299)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s4367 : Column false 2 1 9 10 :=
  Column.one (Ticket.close (t := ⟨false,2,1,9⟩) (by decide +kernel) s4310 s4319 s4328 s4337 s4338 s4339 s4340 s4349 s4358)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s4378 : Column false 2 1 11 12 :=
  Column.one (Ticket.close (t := ⟨false,2,1,11⟩) (by decide +kernel) s4369 s4370 s4371 s4372 s4373 s4374 s4375 s4376 s4377)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s4413 : Column false 2 1 15 16 :=
  Column.one (Ticket.close (t := ⟨false,2,1,15⟩) (by decide +kernel) s4380 s4385 s4390 s4395 s4396 s4397 s4398 s4403 s4408)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s4424 : Column false 2 1 17 18 :=
  Column.one (Ticket.close (t := ⟨false,2,1,17⟩) (by decide +kernel) s4415 s4416 s4417 s4418 s4419 s4420 s4421 s4422 s4423)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s4435 : Column false 2 1 19 20 :=
  Column.one (Ticket.close (t := ⟨false,2,1,19⟩) (by decide +kernel) s4426 s4427 s4428 s4429 s4430 s4431 s4432 s4433 s4434)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s4446 : Column false 2 1 21 22 :=
  Column.one (Ticket.close (t := ⟨false,2,1,21⟩) (by decide +kernel) s4437 s4438 s4439 s4440 s4441 s4442 s4443 s4444 s4445)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s4457 : Column false 2 1 27 28 :=
  Column.one (Ticket.close (t := ⟨false,2,1,27⟩) (by decide +kernel) s4448 s4449 s4450 s4451 s4452 s4453 s4454 s4455 s4456)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s4468 : Column false 2 1 31 32 :=
  Column.one (Ticket.close (t := ⟨false,2,1,31⟩) (by decide +kernel) s4459 s4460 s4461 s4462 s4463 s4464 s4465 s4466 s4467)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s4479 : Column false 2 1 33 34 :=
  Column.one (Ticket.close (t := ⟨false,2,1,33⟩) (by decide +kernel) s4470 s4471 s4472 s4473 s4474 s4475 s4476 s4477 s4478)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s4490 : Column false 2 1 37 38 :=
  Column.one (Ticket.close (t := ⟨false,2,1,37⟩) (by decide +kernel) s4481 s4482 s4483 s4484 s4485 s4486 s4487 s4488 s4489)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s4501 : Column false 2 1 39 40 :=
  Column.one (Ticket.close (t := ⟨false,2,1,39⟩) (by decide +kernel) s4492 s4493 s4494 s4495 s4496 s4497 s4498 s4499 s4500)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s4512 : Column false 2 1 43 44 :=
  Column.one (Ticket.close (t := ⟨false,2,1,43⟩) (by decide +kernel) s4503 s4504 s4505 s4506 s4507 s4508 s4509 s4510 s4511)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s4523 : Column false 2 1 45 46 :=
  Column.one (Ticket.close (t := ⟨false,2,1,45⟩) (by decide +kernel) s4514 s4515 s4516 s4517 s4518 s4519 s4520 s4521 s4522)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s4534 : Column false 2 1 49 50 :=
  Column.one (Ticket.close (t := ⟨false,2,1,49⟩) (by decide +kernel) s4525 s4526 s4527 s4528 s4529 s4530 s4531 s4532 s4533)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s4545 : Column false 2 1 51 52 :=
  Column.one (Ticket.close (t := ⟨false,2,1,51⟩) (by decide +kernel) s4536 s4537 s4538 s4539 s4540 s4541 s4542 s4543 s4544)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s4556 : Column false 2 1 55 56 :=
  Column.one (Ticket.close (t := ⟨false,2,1,55⟩) (by decide +kernel) s4547 s4548 s4549 s4550 s4551 s4552 s4553 s4554 s4555)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s4567 : Column false 2 1 57 58 :=
  Column.one (Ticket.close (t := ⟨false,2,1,57⟩) (by decide +kernel) s4558 s4559 s4560 s4561 s4562 s4563 s4564 s4565 s4566)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s4578 : Column false 2 1 67 68 :=
  Column.one (Ticket.close (t := ⟨false,2,1,67⟩) (by decide +kernel) s4569 s4570 s4571 s4572 s4573 s4574 s4575 s4576 s4577)

theorem row0_2_1 : Row false 2 1 :=
  (Column.join (Column.join (Column.join (Column.join (Column.join (Column.join s4047 (Column.join s4249 s4250)) (Column.join (Column.join s4308 s4309) (Column.join s4367 s4368))) (Column.join (Column.join (Column.join s4378 s4379) (Column.join s4413 s4414)) (Column.join (Column.join s4424 s4425) (Column.join s4435 s4436)))) (Column.join (Column.join (Column.join s4446 (Column.join s4447 s4457)) (Column.join (Column.join s4458 s4468) (Column.join s4469 s4479))) (Column.join (Column.join (Column.join s4480 s4490) (Column.join s4491 s4501)) (Column.join (Column.join s4502 s4512) (Column.join s4513 s4523))))) (Column.join (Column.join (Column.join (Column.join s4524 (Column.join s4534 s4535)) (Column.join (Column.join s4545 s4546) (Column.join s4556 s4557))) (Column.join (Column.join (Column.join s4567 s4568) (Column.join s4578 s4579)) (Column.join (Column.join s4580 s4581) (Column.join s4582 s4583)))) (Column.join (Column.join (Column.join (Column.join s4584 s4585) (Column.join s4586 s4587)) (Column.join (Column.join s4588 s4589) (Column.join s4590 s4591))) (Column.join (Column.join (Column.join s4592 s4593) (Column.join s4594 s4595)) (Column.join (Column.join s4596 s4597) (Column.join s4598 s4599)))))) (Column.join (Column.join (Column.join (Column.join (Column.join s4600 (Column.join s4601 s4602)) (Column.join (Column.join s4603 s4604) (Column.join s4605 s4606))) (Column.join (Column.join (Column.join s4607 s4608) (Column.join s4609 s4610)) (Column.join (Column.join s4611 s4612) (Column.join s4613 s4614)))) (Column.join (Column.join (Column.join (Column.join s4615 s4616) (Column.join s4617 s4618)) (Column.join (Column.join s4619 s4620) (Column.join s4621 s4622))) (Column.join (Column.join (Column.join s4623 s4624) (Column.join s4625 s4626)) (Column.join (Column.join s4627 s4628) (Column.join s4629 s4630))))) (Column.join (Column.join (Column.join (Column.join s4631 (Column.join s4632 s4633)) (Column.join (Column.join s4634 s4635) (Column.join s4636 s4637))) (Column.join (Column.join (Column.join s4638 s4639) (Column.join s4640 s4641)) (Column.join (Column.join s4642 s4643) (Column.join s4644 s4645)))) (Column.join (Column.join (Column.join (Column.join s4646 s4647) (Column.join s4648 s4649)) (Column.join (Column.join s4650 s4651) (Column.join s4652 s4653))) (Column.join (Column.join (Column.join s4654 s4655) (Column.join s4656 s4657)) (Column.join (Column.join s4658 s4659) (Column.join s4660 s4661)))))))

theorem vert0_2 : Vertical false 2 3 :=
  Vertical.one (Horizontal.join (Horizontal.one row0_2_0) (Horizontal.one row0_2_1))

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s4672 : Column false 3 0 5 6 :=
  Column.one (Ticket.close (t := ⟨false,3,0,5⟩) (by decide +kernel) s4663 s4664 s4665 s4666 s4667 s4668 s4669 s4670 s4671)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s4683 : Column false 3 0 7 8 :=
  Column.one (Ticket.close (t := ⟨false,3,0,7⟩) (by decide +kernel) s4674 s4675 s4676 s4677 s4678 s4679 s4680 s4681 s4682)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s4694 : Column false 3 0 10 11 :=
  Column.one (Ticket.close (t := ⟨false,3,0,10⟩) (by decide +kernel) s4685 s4686 s4687 s4688 s4689 s4690 s4691 s4692 s4693)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s4704 : Column false 3 0 11 12 :=
  Column.one (Ticket.close (t := ⟨false,3,0,11⟩) (by decide +kernel) s4695 s4696 s4697 s4698 s4699 s4700 s4701 s4702 s4703)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s4715 : Column false 3 0 13 14 :=
  Column.one (Ticket.close (t := ⟨false,3,0,13⟩) (by decide +kernel) s4706 s4707 s4708 s4709 s4710 s4711 s4712 s4713 s4714)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s4725 : Column false 3 0 14 15 :=
  Column.one (Ticket.close (t := ⟨false,3,0,14⟩) (by decide +kernel) s4716 s4717 s4718 s4719 s4720 s4721 s4722 s4723 s4724)

theorem row0_3_0 : Row false 3 0 :=
  (Column.join (Column.join (Column.join (Column.join (Column.join s4662 (Column.join s4672 s4673)) (Column.join s4683 (Column.join s4684 s4694))) (Column.join (Column.join s4704 (Column.join s4705 s4715)) (Column.join s4725 (Column.join s4726 s4727)))) (Column.join (Column.join (Column.join s4728 (Column.join s4729 s4730)) (Column.join s4731 (Column.join s4732 s4733))) (Column.join (Column.join s4734 (Column.join s4735 s4736)) (Column.join (Column.join s4737 s4738) (Column.join s4739 s4740))))) (Column.join (Column.join (Column.join (Column.join s4741 (Column.join s4742 s4743)) (Column.join s4744 (Column.join s4745 s4746))) (Column.join (Column.join s4747 (Column.join s4748 s4749)) (Column.join (Column.join s4750 s4751) (Column.join s4752 s4753)))) (Column.join (Column.join (Column.join s4754 (Column.join s4755 s4756)) (Column.join s4757 (Column.join s4758 s4759))) (Column.join (Column.join s4760 (Column.join s4761 s4762)) (Column.join (Column.join s4763 s4764) (Column.join s4765 s4766))))))

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s4849 : Column false 3 1 4 5 :=
  Column.one (Ticket.close (t := ⟨false,3,1,4⟩) (by decide +kernel) s4768 s4777 s4786 s4795 s4804 s4813 s4822 s4831 s4840)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s4919 : Column false 3 1 5 6 :=
  Column.one (Ticket.close (t := ⟨false,3,1,5⟩) (by decide +kernel) s4850 s4859 s4868 s4877 s4882 s4887 s4892 s4901 s4910)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s4977 : Column false 3 1 6 7 :=
  Column.one (Ticket.close (t := ⟨false,3,1,6⟩) (by decide +kernel) s4920 s4929 s4938 s4947 s4948 s4949 s4950 s4959 s4968)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s5012 : Column false 3 1 8 9 :=
  Column.one (Ticket.close (t := ⟨false,3,1,8⟩) (by decide +kernel) s4979 s4984 s4989 s4994 s4995 s4996 s4997 s5002 s5007)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s5046 : Column false 3 1 9 10 :=
  Column.one (Ticket.close (t := ⟨false,3,1,9⟩) (by decide +kernel) s5013 s5018 s5023 s5028 s5029 s5030 s5031 s5036 s5041)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s5068 : Column false 3 1 10 11 :=
  Column.one (Ticket.close (t := ⟨false,3,1,10⟩) (by decide +kernel) s5047 s5048 s5049 s5050 s5051 s5052 s5053 s5058 s5063)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s5079 : Column false 3 1 12 13 :=
  Column.one (Ticket.close (t := ⟨false,3,1,12⟩) (by decide +kernel) s5070 s5071 s5072 s5073 s5074 s5075 s5076 s5077 s5078)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s5089 : Column false 3 1 13 14 :=
  Column.one (Ticket.close (t := ⟨false,3,1,13⟩) (by decide +kernel) s5080 s5081 s5082 s5083 s5084 s5085 s5086 s5087 s5088)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s5099 : Column false 3 1 14 15 :=
  Column.one (Ticket.close (t := ⟨false,3,1,14⟩) (by decide +kernel) s5090 s5091 s5092 s5093 s5094 s5095 s5096 s5097 s5098)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s5110 : Column false 3 1 16 17 :=
  Column.one (Ticket.close (t := ⟨false,3,1,16⟩) (by decide +kernel) s5101 s5102 s5103 s5104 s5105 s5106 s5107 s5108 s5109)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s5121 : Column false 3 1 18 19 :=
  Column.one (Ticket.close (t := ⟨false,3,1,18⟩) (by decide +kernel) s5112 s5113 s5114 s5115 s5116 s5117 s5118 s5119 s5120)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s5132 : Column false 3 1 20 21 :=
  Column.one (Ticket.close (t := ⟨false,3,1,20⟩) (by decide +kernel) s5123 s5124 s5125 s5126 s5127 s5128 s5129 s5130 s5131)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s5142 : Column false 3 1 21 22 :=
  Column.one (Ticket.close (t := ⟨false,3,1,21⟩) (by decide +kernel) s5133 s5134 s5135 s5136 s5137 s5138 s5139 s5140 s5141)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s5152 : Column false 3 1 22 23 :=
  Column.one (Ticket.close (t := ⟨false,3,1,22⟩) (by decide +kernel) s5143 s5144 s5145 s5146 s5147 s5148 s5149 s5150 s5151)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s5163 : Column false 3 1 24 25 :=
  Column.one (Ticket.close (t := ⟨false,3,1,24⟩) (by decide +kernel) s5154 s5155 s5156 s5157 s5158 s5159 s5160 s5161 s5162)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s5173 : Column false 3 1 25 26 :=
  Column.one (Ticket.close (t := ⟨false,3,1,25⟩) (by decide +kernel) s5164 s5165 s5166 s5167 s5168 s5169 s5170 s5171 s5172)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s5183 : Column false 3 1 26 27 :=
  Column.one (Ticket.close (t := ⟨false,3,1,26⟩) (by decide +kernel) s5174 s5175 s5176 s5177 s5178 s5179 s5180 s5181 s5182)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s5194 : Column false 3 1 28 29 :=
  Column.one (Ticket.close (t := ⟨false,3,1,28⟩) (by decide +kernel) s5185 s5186 s5187 s5188 s5189 s5190 s5191 s5192 s5193)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s5204 : Column false 3 1 29 30 :=
  Column.one (Ticket.close (t := ⟨false,3,1,29⟩) (by decide +kernel) s5195 s5196 s5197 s5198 s5199 s5200 s5201 s5202 s5203)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s5214 : Column false 3 1 30 31 :=
  Column.one (Ticket.close (t := ⟨false,3,1,30⟩) (by decide +kernel) s5205 s5206 s5207 s5208 s5209 s5210 s5211 s5212 s5213)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s5225 : Column false 3 1 32 33 :=
  Column.one (Ticket.close (t := ⟨false,3,1,32⟩) (by decide +kernel) s5216 s5217 s5218 s5219 s5220 s5221 s5222 s5223 s5224)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s5236 : Column false 3 1 34 35 :=
  Column.one (Ticket.close (t := ⟨false,3,1,34⟩) (by decide +kernel) s5227 s5228 s5229 s5230 s5231 s5232 s5233 s5234 s5235)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s5247 : Column false 3 1 36 37 :=
  Column.one (Ticket.close (t := ⟨false,3,1,36⟩) (by decide +kernel) s5238 s5239 s5240 s5241 s5242 s5243 s5244 s5245 s5246)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s5257 : Column false 3 1 37 38 :=
  Column.one (Ticket.close (t := ⟨false,3,1,37⟩) (by decide +kernel) s5248 s5249 s5250 s5251 s5252 s5253 s5254 s5255 s5256)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s5267 : Column false 3 1 38 39 :=
  Column.one (Ticket.close (t := ⟨false,3,1,38⟩) (by decide +kernel) s5258 s5259 s5260 s5261 s5262 s5263 s5264 s5265 s5266)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s5278 : Column false 3 1 40 41 :=
  Column.one (Ticket.close (t := ⟨false,3,1,40⟩) (by decide +kernel) s5269 s5270 s5271 s5272 s5273 s5274 s5275 s5276 s5277)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s5288 : Column false 3 1 41 42 :=
  Column.one (Ticket.close (t := ⟨false,3,1,41⟩) (by decide +kernel) s5279 s5280 s5281 s5282 s5283 s5284 s5285 s5286 s5287)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s5299 : Column false 3 1 44 45 :=
  Column.one (Ticket.close (t := ⟨false,3,1,44⟩) (by decide +kernel) s5290 s5291 s5292 s5293 s5294 s5295 s5296 s5297 s5298)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s5309 : Column false 3 1 45 46 :=
  Column.one (Ticket.close (t := ⟨false,3,1,45⟩) (by decide +kernel) s5300 s5301 s5302 s5303 s5304 s5305 s5306 s5307 s5308)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s5319 : Column false 3 1 46 47 :=
  Column.one (Ticket.close (t := ⟨false,3,1,46⟩) (by decide +kernel) s5310 s5311 s5312 s5313 s5314 s5315 s5316 s5317 s5318)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s5330 : Column false 3 1 48 49 :=
  Column.one (Ticket.close (t := ⟨false,3,1,48⟩) (by decide +kernel) s5321 s5322 s5323 s5324 s5325 s5326 s5327 s5328 s5329)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s5340 : Column false 3 1 49 50 :=
  Column.one (Ticket.close (t := ⟨false,3,1,49⟩) (by decide +kernel) s5331 s5332 s5333 s5334 s5335 s5336 s5337 s5338 s5339)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s5350 : Column false 3 1 50 51 :=
  Column.one (Ticket.close (t := ⟨false,3,1,50⟩) (by decide +kernel) s5341 s5342 s5343 s5344 s5345 s5346 s5347 s5348 s5349)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s5361 : Column false 3 1 52 53 :=
  Column.one (Ticket.close (t := ⟨false,3,1,52⟩) (by decide +kernel) s5352 s5353 s5354 s5355 s5356 s5357 s5358 s5359 s5360)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s5371 : Column false 3 1 53 54 :=
  Column.one (Ticket.close (t := ⟨false,3,1,53⟩) (by decide +kernel) s5362 s5363 s5364 s5365 s5366 s5367 s5368 s5369 s5370)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s5383 : Column false 3 1 57 58 :=
  Column.one (Ticket.close (t := ⟨false,3,1,57⟩) (by decide +kernel) s5374 s5375 s5376 s5377 s5378 s5379 s5380 s5381 s5382)

theorem row0_3_1 : Row false 3 1 :=
  (Column.join (Column.join (Column.join (Column.join (Column.join (Column.join (Column.join s4767 s4849) (Column.join s4919 (Column.join s4977 s4978))) (Column.join (Column.join s5012 (Column.join s5046 s5068)) (Column.join s5069 (Column.join s5079 s5089)))) (Column.join (Column.join (Column.join s5099 s5100) (Column.join s5110 (Column.join s5111 s5121))) (Column.join (Column.join s5122 (Column.join s5132 s5142)) (Column.join s5152 (Column.join s5153 s5163))))) (Column.join (Column.join (Column.join (Column.join s5173 s5183) (Column.join s5184 (Column.join s5194 s5204))) (Column.join (Column.join s5214 (Column.join s5215 s5225)) (Column.join s5226 (Column.join s5236 s5237)))) (Column.join (Column.join (Column.join s5247 s5257) (Column.join s5267 (Column.join s5268 s5278))) (Column.join (Column.join s5288 (Column.join s5289 s5299)) (Column.join s5309 (Column.join s5319 s5320)))))) (Column.join (Column.join (Column.join (Column.join (Column.join s5330 s5340) (Column.join s5350 (Column.join s5351 s5361))) (Column.join (Column.join s5371 (Column.join s5372 s5373)) (Column.join s5383 (Column.join s5384 s5385)))) (Column.join (Column.join (Column.join s5386 s5387) (Column.join s5388 (Column.join s5389 s5390))) (Column.join (Column.join s5391 (Column.join s5392 s5393)) (Column.join s5394 (Column.join s5395 s5396))))) (Column.join (Column.join (Column.join (Column.join s5397 s5398) (Column.join s5399 (Column.join s5400 s5401))) (Column.join (Column.join s5402 (Column.join s5403 s5404)) (Column.join s5405 (Column.join s5406 s5407)))) (Column.join (Column.join (Column.join s5408 s5409) (Column.join s5410 (Column.join s5411 s5412))) (Column.join (Column.join s5413 (Column.join s5414 s5415)) (Column.join s5416 (Column.join s5417 s5418))))))) (Column.join (Column.join (Column.join (Column.join (Column.join (Column.join s5419 s5420) (Column.join s5421 (Column.join s5422 s5423))) (Column.join (Column.join s5424 (Column.join s5425 s5426)) (Column.join s5427 (Column.join s5428 s5429)))) (Column.join (Column.join (Column.join s5430 s5431) (Column.join s5432 (Column.join s5433 s5434))) (Column.join (Column.join s5435 (Column.join s5436 s5437)) (Column.join s5438 (Column.join s5439 s5440))))) (Column.join (Column.join (Column.join (Column.join s5441 s5442) (Column.join s5443 (Column.join s5444 s5445))) (Column.join (Column.join s5446 (Column.join s5447 s5448)) (Column.join s5449 (Column.join s5450 s5451)))) (Column.join (Column.join (Column.join s5452 s5453) (Column.join s5454 (Column.join s5455 s5456))) (Column.join (Column.join s5457 (Column.join s5458 s5459)) (Column.join s5460 (Column.join s5461 s5462)))))) (Column.join (Column.join (Column.join (Column.join (Column.join s5463 s5464) (Column.join s5465 (Column.join s5466 s5467))) (Column.join (Column.join s5468 (Column.join s5469 s5470)) (Column.join s5471 (Column.join s5472 s5473)))) (Column.join (Column.join (Column.join s5474 s5475) (Column.join s5476 (Column.join s5477 s5478))) (Column.join (Column.join s5479 (Column.join s5480 s5481)) (Column.join s5482 (Column.join s5483 s5484))))) (Column.join (Column.join (Column.join (Column.join s5485 s5486) (Column.join s5487 (Column.join s5488 s5489))) (Column.join (Column.join s5490 (Column.join s5491 s5492)) (Column.join s5493 (Column.join s5494 s5495)))) (Column.join (Column.join (Column.join s5496 s5497) (Column.join s5498 (Column.join s5499 s5500))) (Column.join (Column.join s5501 (Column.join s5502 s5503)) (Column.join s5504 (Column.join s5505 s5506))))))))

theorem vert0_3 : Vertical false 3 4 :=
  Vertical.one (Horizontal.join (Horizontal.one row0_3_0) (Horizontal.one row0_3_1))

theorem row0_4_0 : Row false 4 0 :=
  s5507

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s5566 : Column false 4 1 5 6 :=
  Column.one (Ticket.close (t := ⟨false,4,1,5⟩) (by decide +kernel) s5509 s5514 s5519 s5524 s5529 s5534 s5539 s5548 s5557)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s5577 : Column false 4 1 9 10 :=
  Column.one (Ticket.close (t := ⟨false,4,1,9⟩) (by decide +kernel) s5568 s5569 s5570 s5571 s5572 s5573 s5574 s5575 s5576)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s5588 : Column false 4 1 11 12 :=
  Column.one (Ticket.close (t := ⟨false,4,1,11⟩) (by decide +kernel) s5579 s5580 s5581 s5582 s5583 s5584 s5585 s5586 s5587)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s5599 : Column false 4 1 15 16 :=
  Column.one (Ticket.close (t := ⟨false,4,1,15⟩) (by decide +kernel) s5590 s5591 s5592 s5593 s5594 s5595 s5596 s5597 s5598)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s5610 : Column false 4 1 17 18 :=
  Column.one (Ticket.close (t := ⟨false,4,1,17⟩) (by decide +kernel) s5601 s5602 s5603 s5604 s5605 s5606 s5607 s5608 s5609)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s5621 : Column false 4 1 21 22 :=
  Column.one (Ticket.close (t := ⟨false,4,1,21⟩) (by decide +kernel) s5612 s5613 s5614 s5615 s5616 s5617 s5618 s5619 s5620)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s5632 : Column false 4 1 23 24 :=
  Column.one (Ticket.close (t := ⟨false,4,1,23⟩) (by decide +kernel) s5623 s5624 s5625 s5626 s5627 s5628 s5629 s5630 s5631)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s5643 : Column false 4 1 27 28 :=
  Column.one (Ticket.close (t := ⟨false,4,1,27⟩) (by decide +kernel) s5634 s5635 s5636 s5637 s5638 s5639 s5640 s5641 s5642)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s5654 : Column false 4 1 29 30 :=
  Column.one (Ticket.close (t := ⟨false,4,1,29⟩) (by decide +kernel) s5645 s5646 s5647 s5648 s5649 s5650 s5651 s5652 s5653)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s5665 : Column false 4 1 33 34 :=
  Column.one (Ticket.close (t := ⟨false,4,1,33⟩) (by decide +kernel) s5656 s5657 s5658 s5659 s5660 s5661 s5662 s5663 s5664)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s5676 : Column false 4 1 35 36 :=
  Column.one (Ticket.close (t := ⟨false,4,1,35⟩) (by decide +kernel) s5667 s5668 s5669 s5670 s5671 s5672 s5673 s5674 s5675)

theorem row0_4_1 : Row false 4 1 :=
  (Column.join (Column.join (Column.join (Column.join (Column.join (Column.join s5508 s5566) (Column.join s5567 s5577)) (Column.join (Column.join s5578 s5588) (Column.join s5589 s5599))) (Column.join (Column.join (Column.join s5600 s5610) (Column.join s5611 s5621)) (Column.join (Column.join s5622 s5632) (Column.join s5633 s5643)))) (Column.join (Column.join (Column.join (Column.join s5644 s5654) (Column.join s5655 s5665)) (Column.join (Column.join s5666 s5676) (Column.join s5677 s5678))) (Column.join (Column.join (Column.join s5679 s5680) (Column.join s5681 s5682)) (Column.join (Column.join s5683 s5684) (Column.join s5685 (Column.join s5686 s5687)))))) (Column.join (Column.join (Column.join (Column.join (Column.join s5688 s5689) (Column.join s5690 s5691)) (Column.join (Column.join s5692 s5693) (Column.join s5694 s5695))) (Column.join (Column.join (Column.join s5696 s5697) (Column.join s5698 s5699)) (Column.join (Column.join s5700 s5701) (Column.join s5702 (Column.join s5703 s5704))))) (Column.join (Column.join (Column.join (Column.join s5705 s5706) (Column.join s5707 s5708)) (Column.join (Column.join s5709 s5710) (Column.join s5711 s5712))) (Column.join (Column.join (Column.join s5713 s5714) (Column.join s5715 s5716)) (Column.join (Column.join s5717 s5718) (Column.join s5719 (Column.join s5720 s5721)))))))

theorem row0_4_2 : Row false 4 2 :=
  s5722

theorem vert0_4 : Vertical false 4 5 :=
  Vertical.one (Horizontal.join (Horizontal.one row0_4_0) (Horizontal.join (Horizontal.one row0_4_1) (Horizontal.one row0_4_2)))

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s5733 : Column false 5 0 6 7 :=
  Column.one (Ticket.close (t := ⟨false,5,0,6⟩) (by decide +kernel) s5724 s5725 s5726 s5727 s5728 s5729 s5730 s5731 s5732)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s5743 : Column false 5 0 7 8 :=
  Column.one (Ticket.close (t := ⟨false,5,0,7⟩) (by decide +kernel) s5734 s5735 s5736 s5737 s5738 s5739 s5740 s5741 s5742)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s5754 : Column false 5 0 11 12 :=
  Column.one (Ticket.close (t := ⟨false,5,0,11⟩) (by decide +kernel) s5745 s5746 s5747 s5748 s5749 s5750 s5751 s5752 s5753)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s5765 : Column false 5 0 13 14 :=
  Column.one (Ticket.close (t := ⟨false,5,0,13⟩) (by decide +kernel) s5756 s5757 s5758 s5759 s5760 s5761 s5762 s5763 s5764)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s5775 : Column false 5 0 14 15 :=
  Column.one (Ticket.close (t := ⟨false,5,0,14⟩) (by decide +kernel) s5766 s5767 s5768 s5769 s5770 s5771 s5772 s5773 s5774)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s5786 : Column false 5 0 17 18 :=
  Column.one (Ticket.close (t := ⟨false,5,0,17⟩) (by decide +kernel) s5777 s5778 s5779 s5780 s5781 s5782 s5783 s5784 s5785)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s5797 : Column false 5 0 19 20 :=
  Column.one (Ticket.close (t := ⟨false,5,0,19⟩) (by decide +kernel) s5788 s5789 s5790 s5791 s5792 s5793 s5794 s5795 s5796)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s5808 : Column false 5 0 22 23 :=
  Column.one (Ticket.close (t := ⟨false,5,0,22⟩) (by decide +kernel) s5799 s5800 s5801 s5802 s5803 s5804 s5805 s5806 s5807)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s5818 : Column false 5 0 23 24 :=
  Column.one (Ticket.close (t := ⟨false,5,0,23⟩) (by decide +kernel) s5809 s5810 s5811 s5812 s5813 s5814 s5815 s5816 s5817)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s5829 : Column false 5 0 26 27 :=
  Column.one (Ticket.close (t := ⟨false,5,0,26⟩) (by decide +kernel) s5820 s5821 s5822 s5823 s5824 s5825 s5826 s5827 s5828)

theorem row0_5_0 : Row false 5 0 :=
  (Column.join (Column.join (Column.join (Column.join (Column.join s5723 (Column.join s5733 s5743)) (Column.join (Column.join s5744 s5754) (Column.join s5755 s5765))) (Column.join (Column.join (Column.join s5775 s5776) (Column.join s5786 s5787)) (Column.join (Column.join s5797 s5798) (Column.join s5808 s5818)))) (Column.join (Column.join (Column.join s5819 (Column.join s5829 s5830)) (Column.join (Column.join s5831 s5832) (Column.join s5833 s5834))) (Column.join (Column.join (Column.join s5835 s5836) (Column.join s5837 s5838)) (Column.join (Column.join s5839 s5840) (Column.join s5841 s5842))))) (Column.join (Column.join (Column.join (Column.join s5843 (Column.join s5844 s5845)) (Column.join (Column.join s5846 s5847) (Column.join s5848 s5849))) (Column.join (Column.join (Column.join s5850 s5851) (Column.join s5852 s5853)) (Column.join (Column.join s5854 s5855) (Column.join s5856 s5857)))) (Column.join (Column.join (Column.join s5858 (Column.join s5859 s5860)) (Column.join (Column.join s5861 s5862) (Column.join s5863 s5864))) (Column.join (Column.join (Column.join s5865 s5866) (Column.join s5867 s5868)) (Column.join (Column.join s5869 s5870) (Column.join s5871 s5872))))))

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s5895 : Column false 5 1 6 7 :=
  Column.one (Ticket.close (t := ⟨false,5,1,6⟩) (by decide +kernel) s5874 s5875 s5876 s5877 s5878 s5879 s5880 s5885 s5890)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s5929 : Column false 5 1 7 8 :=
  Column.one (Ticket.close (t := ⟨false,5,1,7⟩) (by decide +kernel) s5896 s5901 s5906 s5911 s5912 s5913 s5914 s5919 s5924)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s5939 : Column false 5 1 8 9 :=
  Column.one (Ticket.close (t := ⟨false,5,1,8⟩) (by decide +kernel) s5930 s5931 s5932 s5933 s5934 s5935 s5936 s5937 s5938)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s5950 : Column false 5 1 12 13 :=
  Column.one (Ticket.close (t := ⟨false,5,1,12⟩) (by decide +kernel) s5941 s5942 s5943 s5944 s5945 s5946 s5947 s5948 s5949)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s5961 : Column false 5 1 15 16 :=
  Column.one (Ticket.close (t := ⟨false,5,1,15⟩) (by decide +kernel) s5952 s5953 s5954 s5955 s5956 s5957 s5958 s5959 s5960)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s5971 : Column false 5 1 16 17 :=
  Column.one (Ticket.close (t := ⟨false,5,1,16⟩) (by decide +kernel) s5962 s5963 s5964 s5965 s5966 s5967 s5968 s5969 s5970)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s5982 : Column false 5 1 18 19 :=
  Column.one (Ticket.close (t := ⟨false,5,1,18⟩) (by decide +kernel) s5973 s5974 s5975 s5976 s5977 s5978 s5979 s5980 s5981)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s5992 : Column false 5 1 19 20 :=
  Column.one (Ticket.close (t := ⟨false,5,1,19⟩) (by decide +kernel) s5983 s5984 s5985 s5986 s5987 s5988 s5989 s5990 s5991)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s6003 : Column false 5 1 22 23 :=
  Column.one (Ticket.close (t := ⟨false,5,1,22⟩) (by decide +kernel) s5994 s5995 s5996 s5997 s5998 s5999 s6000 s6001 s6002)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s6014 : Column false 5 1 24 25 :=
  Column.one (Ticket.close (t := ⟨false,5,1,24⟩) (by decide +kernel) s6005 s6006 s6007 s6008 s6009 s6010 s6011 s6012 s6013)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s6025 : Column false 5 1 27 28 :=
  Column.one (Ticket.close (t := ⟨false,5,1,27⟩) (by decide +kernel) s6016 s6017 s6018 s6019 s6020 s6021 s6022 s6023 s6024)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s6035 : Column false 5 1 28 29 :=
  Column.one (Ticket.close (t := ⟨false,5,1,28⟩) (by decide +kernel) s6026 s6027 s6028 s6029 s6030 s6031 s6032 s6033 s6034)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s6046 : Column false 5 1 30 31 :=
  Column.one (Ticket.close (t := ⟨false,5,1,30⟩) (by decide +kernel) s6037 s6038 s6039 s6040 s6041 s6042 s6043 s6044 s6045)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s6056 : Column false 5 1 31 32 :=
  Column.one (Ticket.close (t := ⟨false,5,1,31⟩) (by decide +kernel) s6047 s6048 s6049 s6050 s6051 s6052 s6053 s6054 s6055)

theorem row0_5_1 : Row false 5 1 :=
  (Column.join (Column.join (Column.join (Column.join (Column.join (Column.join s5873 s5895) (Column.join s5929 (Column.join s5939 s5940))) (Column.join (Column.join s5950 s5951) (Column.join s5961 (Column.join s5971 s5972)))) (Column.join (Column.join (Column.join s5982 s5992) (Column.join s5993 (Column.join s6003 s6004))) (Column.join (Column.join s6014 (Column.join s6015 s6025)) (Column.join s6035 (Column.join s6036 s6046))))) (Column.join (Column.join (Column.join (Column.join s6056 s6057) (Column.join s6058 (Column.join s6059 s6060))) (Column.join (Column.join s6061 s6062) (Column.join s6063 (Column.join s6064 s6065)))) (Column.join (Column.join (Column.join s6066 s6067) (Column.join s6068 (Column.join s6069 s6070))) (Column.join (Column.join s6071 (Column.join s6072 s6073)) (Column.join s6074 (Column.join s6075 s6076)))))) (Column.join (Column.join (Column.join (Column.join (Column.join s6077 s6078) (Column.join s6079 (Column.join s6080 s6081))) (Column.join (Column.join s6082 s6083) (Column.join s6084 (Column.join s6085 s6086)))) (Column.join (Column.join (Column.join s6087 s6088) (Column.join s6089 (Column.join s6090 s6091))) (Column.join (Column.join s6092 (Column.join s6093 s6094)) (Column.join s6095 (Column.join s6096 s6097))))) (Column.join (Column.join (Column.join (Column.join s6098 s6099) (Column.join s6100 (Column.join s6101 s6102))) (Column.join (Column.join s6103 s6104) (Column.join s6105 (Column.join s6106 s6107)))) (Column.join (Column.join (Column.join s6108 s6109) (Column.join s6110 (Column.join s6111 s6112))) (Column.join (Column.join s6113 (Column.join s6114 s6115)) (Column.join s6116 (Column.join s6117 s6118)))))))

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s6128 : Column false 5 2 5 6 :=
  Column.one (Ticket.close (t := ⟨false,5,2,5⟩) (by decide +kernel) s6119 s6120 s6121 s6122 s6123 s6124 s6125 s6126 s6127)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s6162 : Column false 5 2 6 7 :=
  Column.one (Ticket.close (t := ⟨false,5,2,6⟩) (by decide +kernel) s6129 s6134 s6139 s6144 s6145 s6146 s6147 s6152 s6157)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s6172 : Column false 5 2 7 8 :=
  Column.one (Ticket.close (t := ⟨false,5,2,7⟩) (by decide +kernel) s6163 s6164 s6165 s6166 s6167 s6168 s6169 s6170 s6171)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s6183 : Column false 5 2 9 10 :=
  Column.one (Ticket.close (t := ⟨false,5,2,9⟩) (by decide +kernel) s6174 s6175 s6176 s6177 s6178 s6179 s6180 s6181 s6182)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s6193 : Column false 5 2 10 11 :=
  Column.one (Ticket.close (t := ⟨false,5,2,10⟩) (by decide +kernel) s6184 s6185 s6186 s6187 s6188 s6189 s6190 s6191 s6192)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s6204 : Column false 5 2 13 14 :=
  Column.one (Ticket.close (t := ⟨false,5,2,13⟩) (by decide +kernel) s6195 s6196 s6197 s6198 s6199 s6200 s6201 s6202 s6203)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s6215 : Column false 5 2 15 16 :=
  Column.one (Ticket.close (t := ⟨false,5,2,15⟩) (by decide +kernel) s6206 s6207 s6208 s6209 s6210 s6211 s6212 s6213 s6214)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s6226 : Column false 5 2 18 19 :=
  Column.one (Ticket.close (t := ⟨false,5,2,18⟩) (by decide +kernel) s6217 s6218 s6219 s6220 s6221 s6222 s6223 s6224 s6225)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s6236 : Column false 5 2 19 20 :=
  Column.one (Ticket.close (t := ⟨false,5,2,19⟩) (by decide +kernel) s6227 s6228 s6229 s6230 s6231 s6232 s6233 s6234 s6235)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s6247 : Column false 5 2 21 22 :=
  Column.one (Ticket.close (t := ⟨false,5,2,21⟩) (by decide +kernel) s6238 s6239 s6240 s6241 s6242 s6243 s6244 s6245 s6246)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s6257 : Column false 5 2 22 23 :=
  Column.one (Ticket.close (t := ⟨false,5,2,22⟩) (by decide +kernel) s6248 s6249 s6250 s6251 s6252 s6253 s6254 s6255 s6256)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s6268 : Column false 5 2 27 28 :=
  Column.one (Ticket.close (t := ⟨false,5,2,27⟩) (by decide +kernel) s6259 s6260 s6261 s6262 s6263 s6264 s6265 s6266 s6267)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s6279 : Column false 5 2 30 31 :=
  Column.one (Ticket.close (t := ⟨false,5,2,30⟩) (by decide +kernel) s6270 s6271 s6272 s6273 s6274 s6275 s6276 s6277 s6278)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s6289 : Column false 5 2 31 32 :=
  Column.one (Ticket.close (t := ⟨false,5,2,31⟩) (by decide +kernel) s6280 s6281 s6282 s6283 s6284 s6285 s6286 s6287 s6288)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s6300 : Column false 5 2 34 35 :=
  Column.one (Ticket.close (t := ⟨false,5,2,34⟩) (by decide +kernel) s6291 s6292 s6293 s6294 s6295 s6296 s6297 s6298 s6299)

theorem row0_5_2 : Row false 5 2 :=
  (Column.join (Column.join (Column.join (Column.join (Column.join (Column.join s6128 s6162) (Column.join s6172 (Column.join s6173 s6183))) (Column.join (Column.join s6193 s6194) (Column.join s6204 (Column.join s6205 s6215)))) (Column.join (Column.join (Column.join s6216 s6226) (Column.join s6236 (Column.join s6237 s6247))) (Column.join (Column.join s6257 (Column.join s6258 s6268)) (Column.join s6269 (Column.join s6279 s6289))))) (Column.join (Column.join (Column.join (Column.join s6290 s6300) (Column.join s6301 (Column.join s6302 s6303))) (Column.join (Column.join s6304 s6305) (Column.join s6306 (Column.join s6307 s6308)))) (Column.join (Column.join (Column.join s6309 s6310) (Column.join s6311 (Column.join s6312 s6313))) (Column.join (Column.join s6314 (Column.join s6315 s6316)) (Column.join s6317 (Column.join s6318 s6319)))))) (Column.join (Column.join (Column.join (Column.join (Column.join s6320 s6321) (Column.join s6322 (Column.join s6323 s6324))) (Column.join (Column.join s6325 s6326) (Column.join s6327 (Column.join s6328 s6329)))) (Column.join (Column.join (Column.join s6330 s6331) (Column.join s6332 (Column.join s6333 s6334))) (Column.join (Column.join s6335 (Column.join s6336 s6337)) (Column.join s6338 (Column.join s6339 s6340))))) (Column.join (Column.join (Column.join (Column.join s6341 s6342) (Column.join s6343 (Column.join s6344 s6345))) (Column.join (Column.join s6346 (Column.join s6347 s6348)) (Column.join s6349 (Column.join s6350 s6351)))) (Column.join (Column.join (Column.join s6352 s6353) (Column.join s6354 (Column.join s6355 s6356))) (Column.join (Column.join s6357 (Column.join s6358 s6359)) (Column.join s6360 (Column.join s6361 s6362)))))))

theorem vert0_5 : Vertical false 5 6 :=
  Vertical.one (Horizontal.join (Horizontal.one row0_5_0) (Horizontal.join (Horizontal.one row0_5_1) (Horizontal.one row0_5_2)))

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s6373 : Column false 6 0 7 8 :=
  Column.one (Ticket.close (t := ⟨false,6,0,7⟩) (by decide +kernel) s6364 s6365 s6366 s6367 s6368 s6369 s6370 s6371 s6372)

theorem row0_6_0 : Row false 6 0 :=
  (Column.join (Column.join (Column.join (Column.join s6363 s6373) (Column.join s6374 s6375)) (Column.join (Column.join s6376 s6377) (Column.join s6378 s6379))) (Column.join (Column.join (Column.join s6380 s6381) (Column.join s6382 s6383)) (Column.join (Column.join s6384 s6385) (Column.join s6386 s6387))))

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s6398 : Column false 6 1 7 8 :=
  Column.one (Ticket.close (t := ⟨false,6,1,7⟩) (by decide +kernel) s6389 s6390 s6391 s6392 s6393 s6394 s6395 s6396 s6397)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s6409 : Column false 6 1 9 10 :=
  Column.one (Ticket.close (t := ⟨false,6,1,9⟩) (by decide +kernel) s6400 s6401 s6402 s6403 s6404 s6405 s6406 s6407 s6408)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s6420 : Column false 6 1 11 12 :=
  Column.one (Ticket.close (t := ⟨false,6,1,11⟩) (by decide +kernel) s6411 s6412 s6413 s6414 s6415 s6416 s6417 s6418 s6419)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s6431 : Column false 6 1 13 14 :=
  Column.one (Ticket.close (t := ⟨false,6,1,13⟩) (by decide +kernel) s6422 s6423 s6424 s6425 s6426 s6427 s6428 s6429 s6430)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s6442 : Column false 6 1 15 16 :=
  Column.one (Ticket.close (t := ⟨false,6,1,15⟩) (by decide +kernel) s6433 s6434 s6435 s6436 s6437 s6438 s6439 s6440 s6441)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s6453 : Column false 6 1 17 18 :=
  Column.one (Ticket.close (t := ⟨false,6,1,17⟩) (by decide +kernel) s6444 s6445 s6446 s6447 s6448 s6449 s6450 s6451 s6452)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s6464 : Column false 6 1 19 20 :=
  Column.one (Ticket.close (t := ⟨false,6,1,19⟩) (by decide +kernel) s6455 s6456 s6457 s6458 s6459 s6460 s6461 s6462 s6463)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s6475 : Column false 6 1 23 24 :=
  Column.one (Ticket.close (t := ⟨false,6,1,23⟩) (by decide +kernel) s6466 s6467 s6468 s6469 s6470 s6471 s6472 s6473 s6474)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s6486 : Column false 6 1 25 26 :=
  Column.one (Ticket.close (t := ⟨false,6,1,25⟩) (by decide +kernel) s6477 s6478 s6479 s6480 s6481 s6482 s6483 s6484 s6485)

theorem row0_6_1 : Row false 6 1 :=
  (Column.join (Column.join (Column.join (Column.join (Column.join s6388 (Column.join s6398 s6399)) (Column.join (Column.join s6409 s6410) (Column.join s6420 s6421))) (Column.join (Column.join (Column.join s6431 s6432) (Column.join s6442 s6443)) (Column.join (Column.join s6453 s6454) (Column.join s6464 s6465)))) (Column.join (Column.join (Column.join s6475 (Column.join s6476 s6486)) (Column.join (Column.join s6487 s6488) (Column.join s6489 s6490))) (Column.join (Column.join (Column.join s6491 s6492) (Column.join s6493 s6494)) (Column.join (Column.join s6495 s6496) (Column.join s6497 s6498))))) (Column.join (Column.join (Column.join (Column.join s6499 (Column.join s6500 s6501)) (Column.join (Column.join s6502 s6503) (Column.join s6504 s6505))) (Column.join (Column.join (Column.join s6506 s6507) (Column.join s6508 s6509)) (Column.join (Column.join s6510 s6511) (Column.join s6512 s6513)))) (Column.join (Column.join (Column.join s6514 (Column.join s6515 s6516)) (Column.join (Column.join s6517 s6518) (Column.join s6519 s6520))) (Column.join (Column.join (Column.join s6521 s6522) (Column.join s6523 s6524)) (Column.join (Column.join s6525 s6526) (Column.join s6527 s6528))))))

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s6539 : Column false 6 2 7 8 :=
  Column.one (Ticket.close (t := ⟨false,6,2,7⟩) (by decide +kernel) s6530 s6531 s6532 s6533 s6534 s6535 s6536 s6537 s6538)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s6550 : Column false 6 2 11 12 :=
  Column.one (Ticket.close (t := ⟨false,6,2,11⟩) (by decide +kernel) s6541 s6542 s6543 s6544 s6545 s6546 s6547 s6548 s6549)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s6561 : Column false 6 2 13 14 :=
  Column.one (Ticket.close (t := ⟨false,6,2,13⟩) (by decide +kernel) s6552 s6553 s6554 s6555 s6556 s6557 s6558 s6559 s6560)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s6572 : Column false 6 2 15 16 :=
  Column.one (Ticket.close (t := ⟨false,6,2,15⟩) (by decide +kernel) s6563 s6564 s6565 s6566 s6567 s6568 s6569 s6570 s6571)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s6583 : Column false 6 2 19 20 :=
  Column.one (Ticket.close (t := ⟨false,6,2,19⟩) (by decide +kernel) s6574 s6575 s6576 s6577 s6578 s6579 s6580 s6581 s6582)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s6594 : Column false 6 2 21 22 :=
  Column.one (Ticket.close (t := ⟨false,6,2,21⟩) (by decide +kernel) s6585 s6586 s6587 s6588 s6589 s6590 s6591 s6592 s6593)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s6605 : Column false 6 2 23 24 :=
  Column.one (Ticket.close (t := ⟨false,6,2,23⟩) (by decide +kernel) s6596 s6597 s6598 s6599 s6600 s6601 s6602 s6603 s6604)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s6616 : Column false 6 2 25 26 :=
  Column.one (Ticket.close (t := ⟨false,6,2,25⟩) (by decide +kernel) s6607 s6608 s6609 s6610 s6611 s6612 s6613 s6614 s6615)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s6627 : Column false 6 2 27 28 :=
  Column.one (Ticket.close (t := ⟨false,6,2,27⟩) (by decide +kernel) s6618 s6619 s6620 s6621 s6622 s6623 s6624 s6625 s6626)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s6638 : Column false 6 2 29 30 :=
  Column.one (Ticket.close (t := ⟨false,6,2,29⟩) (by decide +kernel) s6629 s6630 s6631 s6632 s6633 s6634 s6635 s6636 s6637)

theorem row0_6_2 : Row false 6 2 :=
  (Column.join (Column.join (Column.join (Column.join (Column.join s6529 (Column.join s6539 s6540)) (Column.join (Column.join s6550 s6551) (Column.join s6561 s6562))) (Column.join (Column.join (Column.join s6572 s6573) (Column.join s6583 s6584)) (Column.join (Column.join s6594 s6595) (Column.join s6605 s6606)))) (Column.join (Column.join (Column.join (Column.join s6616 s6617) (Column.join s6627 s6628)) (Column.join (Column.join s6638 s6639) (Column.join s6640 s6641))) (Column.join (Column.join (Column.join s6642 s6643) (Column.join s6644 s6645)) (Column.join (Column.join s6646 s6647) (Column.join s6648 s6649))))) (Column.join (Column.join (Column.join (Column.join (Column.join s6650 s6651) (Column.join s6652 s6653)) (Column.join (Column.join s6654 s6655) (Column.join s6656 s6657))) (Column.join (Column.join (Column.join s6658 s6659) (Column.join s6660 s6661)) (Column.join (Column.join s6662 s6663) (Column.join s6664 s6665)))) (Column.join (Column.join (Column.join (Column.join s6666 s6667) (Column.join s6668 s6669)) (Column.join (Column.join s6670 s6671) (Column.join s6672 s6673))) (Column.join (Column.join (Column.join s6674 s6675) (Column.join s6676 s6677)) (Column.join (Column.join s6678 s6679) (Column.join s6680 s6681))))))

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s6692 : Column false 6 3 7 8 :=
  Column.one (Ticket.close (t := ⟨false,6,3,7⟩) (by decide +kernel) s6683 s6684 s6685 s6686 s6687 s6688 s6689 s6690 s6691)

theorem row0_6_3 : Row false 6 3 :=
  (Column.join (Column.join (Column.join (Column.join s6682 s6692) (Column.join s6693 s6694)) (Column.join (Column.join s6695 s6696) (Column.join s6697 s6698))) (Column.join (Column.join (Column.join s6699 s6700) (Column.join s6701 s6702)) (Column.join (Column.join s6703 s6704) (Column.join s6705 (Column.join s6706 s6707)))))

theorem vert0_6 : Vertical false 6 7 :=
  Vertical.one (Horizontal.join (Horizontal.join (Horizontal.one row0_6_0) (Horizontal.one row0_6_1)) (Horizontal.join (Horizontal.one row0_6_2) (Horizontal.one row0_6_3)))

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s6718 : Column false 7 0 10 11 :=
  Column.one (Ticket.close (t := ⟨false,7,0,10⟩) (by decide +kernel) s6709 s6710 s6711 s6712 s6713 s6714 s6715 s6716 s6717)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s6728 : Column false 7 0 11 12 :=
  Column.one (Ticket.close (t := ⟨false,7,0,11⟩) (by decide +kernel) s6719 s6720 s6721 s6722 s6723 s6724 s6725 s6726 s6727)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s6739 : Column false 7 0 13 14 :=
  Column.one (Ticket.close (t := ⟨false,7,0,13⟩) (by decide +kernel) s6730 s6731 s6732 s6733 s6734 s6735 s6736 s6737 s6738)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s6750 : Column false 7 0 17 18 :=
  Column.one (Ticket.close (t := ⟨false,7,0,17⟩) (by decide +kernel) s6741 s6742 s6743 s6744 s6745 s6746 s6747 s6748 s6749)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s6761 : Column false 7 0 19 20 :=
  Column.one (Ticket.close (t := ⟨false,7,0,19⟩) (by decide +kernel) s6752 s6753 s6754 s6755 s6756 s6757 s6758 s6759 s6760)

theorem row0_7_0 : Row false 7 0 :=
  (Column.join (Column.join (Column.join (Column.join (Column.join s6708 s6718) (Column.join s6728 (Column.join s6729 s6739))) (Column.join (Column.join s6740 s6750) (Column.join s6751 (Column.join s6761 s6762)))) (Column.join (Column.join (Column.join s6763 s6764) (Column.join s6765 (Column.join s6766 s6767))) (Column.join (Column.join s6768 (Column.join s6769 s6770)) (Column.join s6771 (Column.join s6772 s6773))))) (Column.join (Column.join (Column.join (Column.join s6774 s6775) (Column.join s6776 (Column.join s6777 s6778))) (Column.join (Column.join s6779 s6780) (Column.join s6781 (Column.join s6782 s6783)))) (Column.join (Column.join (Column.join s6784 s6785) (Column.join s6786 (Column.join s6787 s6788))) (Column.join (Column.join s6789 (Column.join s6790 s6791)) (Column.join s6792 (Column.join s6793 s6794))))))

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s6805 : Column false 7 1 8 9 :=
  Column.one (Ticket.close (t := ⟨false,7,1,8⟩) (by decide +kernel) s6796 s6797 s6798 s6799 s6800 s6801 s6802 s6803 s6804)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s6815 : Column false 7 1 9 10 :=
  Column.one (Ticket.close (t := ⟨false,7,1,9⟩) (by decide +kernel) s6806 s6807 s6808 s6809 s6810 s6811 s6812 s6813 s6814)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s6826 : Column false 7 1 12 13 :=
  Column.one (Ticket.close (t := ⟨false,7,1,12⟩) (by decide +kernel) s6817 s6818 s6819 s6820 s6821 s6822 s6823 s6824 s6825)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s6837 : Column false 7 1 14 15 :=
  Column.one (Ticket.close (t := ⟨false,7,1,14⟩) (by decide +kernel) s6828 s6829 s6830 s6831 s6832 s6833 s6834 s6835 s6836)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s6848 : Column false 7 1 17 18 :=
  Column.one (Ticket.close (t := ⟨false,7,1,17⟩) (by decide +kernel) s6839 s6840 s6841 s6842 s6843 s6844 s6845 s6846 s6847)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s6859 : Column false 7 1 20 21 :=
  Column.one (Ticket.close (t := ⟨false,7,1,20⟩) (by decide +kernel) s6850 s6851 s6852 s6853 s6854 s6855 s6856 s6857 s6858)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s6869 : Column false 7 1 21 22 :=
  Column.one (Ticket.close (t := ⟨false,7,1,21⟩) (by decide +kernel) s6860 s6861 s6862 s6863 s6864 s6865 s6866 s6867 s6868)

theorem row0_7_1 : Row false 7 1 :=
  (Column.join (Column.join (Column.join (Column.join (Column.join s6795 (Column.join s6805 s6815)) (Column.join (Column.join s6816 s6826) (Column.join s6827 s6837))) (Column.join (Column.join s6838 (Column.join s6848 s6849)) (Column.join (Column.join s6859 s6869) (Column.join s6870 s6871)))) (Column.join (Column.join (Column.join s6872 (Column.join s6873 s6874)) (Column.join (Column.join s6875 s6876) (Column.join s6877 s6878))) (Column.join (Column.join (Column.join s6879 s6880) (Column.join s6881 s6882)) (Column.join (Column.join s6883 s6884) (Column.join s6885 s6886))))) (Column.join (Column.join (Column.join (Column.join s6887 (Column.join s6888 s6889)) (Column.join (Column.join s6890 s6891) (Column.join s6892 s6893))) (Column.join (Column.join s6894 (Column.join s6895 s6896)) (Column.join (Column.join s6897 s6898) (Column.join s6899 s6900)))) (Column.join (Column.join (Column.join s6901 (Column.join s6902 s6903)) (Column.join (Column.join s6904 s6905) (Column.join s6906 s6907))) (Column.join (Column.join (Column.join s6908 s6909) (Column.join s6910 s6911)) (Column.join (Column.join s6912 s6913) (Column.join s6914 s6915))))))

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s6926 : Column false 7 2 9 10 :=
  Column.one (Ticket.close (t := ⟨false,7,2,9⟩) (by decide +kernel) s6917 s6918 s6919 s6920 s6921 s6922 s6923 s6924 s6925)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s6937 : Column false 7 2 11 12 :=
  Column.one (Ticket.close (t := ⟨false,7,2,11⟩) (by decide +kernel) s6928 s6929 s6930 s6931 s6932 s6933 s6934 s6935 s6936)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s6948 : Column false 7 2 14 15 :=
  Column.one (Ticket.close (t := ⟨false,7,2,14⟩) (by decide +kernel) s6939 s6940 s6941 s6942 s6943 s6944 s6945 s6946 s6947)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s6958 : Column false 7 2 15 16 :=
  Column.one (Ticket.close (t := ⟨false,7,2,15⟩) (by decide +kernel) s6949 s6950 s6951 s6952 s6953 s6954 s6955 s6956 s6957)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s6969 : Column false 7 2 17 18 :=
  Column.one (Ticket.close (t := ⟨false,7,2,17⟩) (by decide +kernel) s6960 s6961 s6962 s6963 s6964 s6965 s6966 s6967 s6968)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s6979 : Column false 7 2 18 19 :=
  Column.one (Ticket.close (t := ⟨false,7,2,18⟩) (by decide +kernel) s6970 s6971 s6972 s6973 s6974 s6975 s6976 s6977 s6978)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s6991 : Column false 7 2 23 24 :=
  Column.one (Ticket.close (t := ⟨false,7,2,23⟩) (by decide +kernel) s6982 s6983 s6984 s6985 s6986 s6987 s6988 s6989 s6990)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s7002 : Column false 7 2 26 27 :=
  Column.one (Ticket.close (t := ⟨false,7,2,26⟩) (by decide +kernel) s6993 s6994 s6995 s6996 s6997 s6998 s6999 s7000 s7001)

theorem row0_7_2 : Row false 7 2 :=
  (Column.join (Column.join (Column.join (Column.join (Column.join s6916 (Column.join s6926 s6927)) (Column.join (Column.join s6937 s6938) (Column.join s6948 s6958))) (Column.join (Column.join s6959 (Column.join s6969 s6979)) (Column.join (Column.join s6980 s6981) (Column.join s6991 s6992)))) (Column.join (Column.join (Column.join s7002 (Column.join s7003 s7004)) (Column.join (Column.join s7005 s7006) (Column.join s7007 s7008))) (Column.join (Column.join s7009 (Column.join s7010 s7011)) (Column.join (Column.join s7012 s7013) (Column.join s7014 s7015))))) (Column.join (Column.join (Column.join (Column.join s7016 (Column.join s7017 s7018)) (Column.join (Column.join s7019 s7020) (Column.join s7021 s7022))) (Column.join (Column.join s7023 (Column.join s7024 s7025)) (Column.join (Column.join s7026 s7027) (Column.join s7028 s7029)))) (Column.join (Column.join (Column.join s7030 (Column.join s7031 s7032)) (Column.join (Column.join s7033 s7034) (Column.join s7035 s7036))) (Column.join (Column.join (Column.join s7037 s7038) (Column.join s7039 s7040)) (Column.join (Column.join s7041 s7042) (Column.join s7043 s7044))))))

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s7055 : Column false 7 3 8 9 :=
  Column.one (Ticket.close (t := ⟨false,7,3,8⟩) (by decide +kernel) s7046 s7047 s7048 s7049 s7050 s7051 s7052 s7053 s7054)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s7066 : Column false 7 3 10 11 :=
  Column.one (Ticket.close (t := ⟨false,7,3,10⟩) (by decide +kernel) s7057 s7058 s7059 s7060 s7061 s7062 s7063 s7064 s7065)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s7077 : Column false 7 3 13 14 :=
  Column.one (Ticket.close (t := ⟨false,7,3,13⟩) (by decide +kernel) s7068 s7069 s7070 s7071 s7072 s7073 s7074 s7075 s7076)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s7087 : Column false 7 3 14 15 :=
  Column.one (Ticket.close (t := ⟨false,7,3,14⟩) (by decide +kernel) s7078 s7079 s7080 s7081 s7082 s7083 s7084 s7085 s7086)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s7098 : Column false 7 3 16 17 :=
  Column.one (Ticket.close (t := ⟨false,7,3,16⟩) (by decide +kernel) s7089 s7090 s7091 s7092 s7093 s7094 s7095 s7096 s7097)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s7108 : Column false 7 3 17 18 :=
  Column.one (Ticket.close (t := ⟨false,7,3,17⟩) (by decide +kernel) s7099 s7100 s7101 s7102 s7103 s7104 s7105 s7106 s7107)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s7119 : Column false 7 3 20 21 :=
  Column.one (Ticket.close (t := ⟨false,7,3,20⟩) (by decide +kernel) s7110 s7111 s7112 s7113 s7114 s7115 s7116 s7117 s7118)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s7130 : Column false 7 3 22 23 :=
  Column.one (Ticket.close (t := ⟨false,7,3,22⟩) (by decide +kernel) s7121 s7122 s7123 s7124 s7125 s7126 s7127 s7128 s7129)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s7141 : Column false 7 3 25 26 :=
  Column.one (Ticket.close (t := ⟨false,7,3,25⟩) (by decide +kernel) s7132 s7133 s7134 s7135 s7136 s7137 s7138 s7139 s7140)

theorem row0_7_3 : Row false 7 3 :=
  (Column.join (Column.join (Column.join (Column.join (Column.join s7045 (Column.join s7055 s7056)) (Column.join (Column.join s7066 s7067) (Column.join s7077 s7087))) (Column.join (Column.join s7088 (Column.join s7098 s7108)) (Column.join (Column.join s7109 s7119) (Column.join s7120 s7130)))) (Column.join (Column.join (Column.join s7131 (Column.join s7141 s7142)) (Column.join (Column.join s7143 s7144) (Column.join s7145 s7146))) (Column.join (Column.join (Column.join s7147 s7148) (Column.join s7149 s7150)) (Column.join (Column.join s7151 s7152) (Column.join s7153 s7154))))) (Column.join (Column.join (Column.join (Column.join s7155 (Column.join s7156 s7157)) (Column.join (Column.join s7158 s7159) (Column.join s7160 s7161))) (Column.join (Column.join (Column.join s7162 s7163) (Column.join s7164 s7165)) (Column.join (Column.join s7166 s7167) (Column.join s7168 s7169)))) (Column.join (Column.join (Column.join s7170 (Column.join s7171 s7172)) (Column.join (Column.join s7173 s7174) (Column.join s7175 s7176))) (Column.join (Column.join (Column.join s7177 s7178) (Column.join s7179 s7180)) (Column.join (Column.join s7181 s7182) (Column.join s7183 s7184))))))

theorem vert0_7 : Vertical false 7 8 :=
  Vertical.one (Horizontal.join (Horizontal.join (Horizontal.one row0_7_0) (Horizontal.one row0_7_1)) (Horizontal.join (Horizontal.one row0_7_2) (Horizontal.one row0_7_3)))

theorem row0_8_0 : Row false 8 0 :=
  s7185

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s7196 : Column false 8 1 9 10 :=
  Column.one (Ticket.close (t := ⟨false,8,1,9⟩) (by decide +kernel) s7187 s7188 s7189 s7190 s7191 s7192 s7193 s7194 s7195)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s7207 : Column false 8 1 13 14 :=
  Column.one (Ticket.close (t := ⟨false,8,1,13⟩) (by decide +kernel) s7198 s7199 s7200 s7201 s7202 s7203 s7204 s7205 s7206)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s7218 : Column false 8 1 15 16 :=
  Column.one (Ticket.close (t := ⟨false,8,1,15⟩) (by decide +kernel) s7209 s7210 s7211 s7212 s7213 s7214 s7215 s7216 s7217)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s7229 : Column false 8 1 19 20 :=
  Column.one (Ticket.close (t := ⟨false,8,1,19⟩) (by decide +kernel) s7220 s7221 s7222 s7223 s7224 s7225 s7226 s7227 s7228)

theorem row0_8_1 : Row false 8 1 :=
  (Column.join (Column.join (Column.join (Column.join (Column.join s7186 s7196) (Column.join s7197 s7207)) (Column.join (Column.join s7208 s7218) (Column.join s7219 s7229))) (Column.join (Column.join (Column.join s7230 s7231) (Column.join s7232 s7233)) (Column.join (Column.join s7234 s7235) (Column.join s7236 s7237)))) (Column.join (Column.join (Column.join (Column.join s7238 s7239) (Column.join s7240 s7241)) (Column.join (Column.join s7242 s7243) (Column.join s7244 s7245))) (Column.join (Column.join (Column.join s7246 s7247) (Column.join s7248 s7249)) (Column.join (Column.join s7250 s7251) (Column.join s7252 (Column.join s7253 s7254))))))

theorem row0_8_2 : Row false 8 2 :=
  s7255

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s7266 : Column false 8 3 11 12 :=
  Column.one (Ticket.close (t := ⟨false,8,3,11⟩) (by decide +kernel) s7257 s7258 s7259 s7260 s7261 s7262 s7263 s7264 s7265)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s7277 : Column false 8 3 13 14 :=
  Column.one (Ticket.close (t := ⟨false,8,3,13⟩) (by decide +kernel) s7268 s7269 s7270 s7271 s7272 s7273 s7274 s7275 s7276)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s7288 : Column false 8 3 17 18 :=
  Column.one (Ticket.close (t := ⟨false,8,3,17⟩) (by decide +kernel) s7279 s7280 s7281 s7282 s7283 s7284 s7285 s7286 s7287)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s7299 : Column false 8 3 19 20 :=
  Column.one (Ticket.close (t := ⟨false,8,3,19⟩) (by decide +kernel) s7290 s7291 s7292 s7293 s7294 s7295 s7296 s7297 s7298)

theorem row0_8_3 : Row false 8 3 :=
  (Column.join (Column.join (Column.join (Column.join (Column.join s7256 s7266) (Column.join s7267 s7277)) (Column.join (Column.join s7278 s7288) (Column.join s7289 s7299))) (Column.join (Column.join (Column.join s7300 s7301) (Column.join s7302 s7303)) (Column.join (Column.join s7304 s7305) (Column.join s7306 s7307)))) (Column.join (Column.join (Column.join (Column.join s7308 s7309) (Column.join s7310 s7311)) (Column.join (Column.join s7312 s7313) (Column.join s7314 s7315))) (Column.join (Column.join (Column.join s7316 s7317) (Column.join s7318 s7319)) (Column.join (Column.join s7320 s7321) (Column.join s7322 s7323)))))

theorem row0_8_4 : Row false 8 4 :=
  s7324

theorem vert0_8 : Vertical false 8 9 :=
  Vertical.one (Horizontal.join (Horizontal.join (Horizontal.one row0_8_0) (Horizontal.one row0_8_1)) (Horizontal.join (Horizontal.one row0_8_2) (Horizontal.join (Horizontal.one row0_8_3) (Horizontal.one row0_8_4))))

theorem row0_9_0 : Row false 9 0 :=
  s7325

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s7336 : Column false 9 1 10 11 :=
  Column.one (Ticket.close (t := ⟨false,9,1,10⟩) (by decide +kernel) s7327 s7328 s7329 s7330 s7331 s7332 s7333 s7334 s7335)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s7347 : Column false 9 1 12 13 :=
  Column.one (Ticket.close (t := ⟨false,9,1,12⟩) (by decide +kernel) s7338 s7339 s7340 s7341 s7342 s7343 s7344 s7345 s7346)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s7358 : Column false 9 1 15 16 :=
  Column.one (Ticket.close (t := ⟨false,9,1,15⟩) (by decide +kernel) s7349 s7350 s7351 s7352 s7353 s7354 s7355 s7356 s7357)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s7370 : Column false 9 1 19 20 :=
  Column.one (Ticket.close (t := ⟨false,9,1,19⟩) (by decide +kernel) s7361 s7362 s7363 s7364 s7365 s7366 s7367 s7368 s7369)

theorem row0_9_1 : Row false 9 1 :=
  (Column.join (Column.join (Column.join (Column.join (Column.join s7326 (Column.join s7336 s7337)) (Column.join s7347 (Column.join s7348 s7358))) (Column.join (Column.join s7359 (Column.join s7360 s7370)) (Column.join (Column.join s7371 s7372) (Column.join s7373 s7374)))) (Column.join (Column.join (Column.join s7375 (Column.join s7376 s7377)) (Column.join s7378 (Column.join s7379 s7380))) (Column.join (Column.join s7381 (Column.join s7382 s7383)) (Column.join (Column.join s7384 s7385) (Column.join s7386 s7387))))) (Column.join (Column.join (Column.join (Column.join s7388 (Column.join s7389 s7390)) (Column.join s7391 (Column.join s7392 s7393))) (Column.join (Column.join s7394 (Column.join s7395 s7396)) (Column.join (Column.join s7397 s7398) (Column.join s7399 s7400)))) (Column.join (Column.join (Column.join s7401 (Column.join s7402 s7403)) (Column.join s7404 (Column.join s7405 s7406))) (Column.join (Column.join s7407 (Column.join s7408 s7409)) (Column.join (Column.join s7410 s7411) (Column.join s7412 s7413))))))

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s7423 : Column false 9 2 9 10 :=
  Column.one (Ticket.close (t := ⟨false,9,2,9⟩) (by decide +kernel) s7414 s7415 s7416 s7417 s7418 s7419 s7420 s7421 s7422)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s7433 : Column false 9 2 10 11 :=
  Column.one (Ticket.close (t := ⟨false,9,2,10⟩) (by decide +kernel) s7424 s7425 s7426 s7427 s7428 s7429 s7430 s7431 s7432)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s7443 : Column false 9 2 11 12 :=
  Column.one (Ticket.close (t := ⟨false,9,2,11⟩) (by decide +kernel) s7434 s7435 s7436 s7437 s7438 s7439 s7440 s7441 s7442)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s7454 : Column false 9 2 13 14 :=
  Column.one (Ticket.close (t := ⟨false,9,2,13⟩) (by decide +kernel) s7445 s7446 s7447 s7448 s7449 s7450 s7451 s7452 s7453)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s7464 : Column false 9 2 14 15 :=
  Column.one (Ticket.close (t := ⟨false,9,2,14⟩) (by decide +kernel) s7455 s7456 s7457 s7458 s7459 s7460 s7461 s7462 s7463)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s7474 : Column false 9 2 15 16 :=
  Column.one (Ticket.close (t := ⟨false,9,2,15⟩) (by decide +kernel) s7465 s7466 s7467 s7468 s7469 s7470 s7471 s7472 s7473)

theorem row0_9_2 : Row false 9 2 :=
  (Column.join (Column.join (Column.join (Column.join (Column.join s7423 (Column.join s7433 s7443)) (Column.join s7444 (Column.join s7454 s7464))) (Column.join (Column.join s7474 (Column.join s7475 s7476)) (Column.join (Column.join s7477 s7478) (Column.join s7479 s7480)))) (Column.join (Column.join (Column.join s7481 (Column.join s7482 s7483)) (Column.join s7484 (Column.join s7485 s7486))) (Column.join (Column.join s7487 (Column.join s7488 s7489)) (Column.join (Column.join s7490 s7491) (Column.join s7492 s7493))))) (Column.join (Column.join (Column.join (Column.join s7494 (Column.join s7495 s7496)) (Column.join s7497 (Column.join s7498 s7499))) (Column.join (Column.join s7500 (Column.join s7501 s7502)) (Column.join (Column.join s7503 s7504) (Column.join s7505 s7506)))) (Column.join (Column.join (Column.join s7507 (Column.join s7508 s7509)) (Column.join (Column.join s7510 s7511) (Column.join s7512 s7513))) (Column.join (Column.join s7514 (Column.join s7515 s7516)) (Column.join (Column.join s7517 s7518) (Column.join s7519 s7520))))))

theorem row0_9_3 : Row false 9 3 :=
  s7521

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s7531 : Column false 9 4 9 10 :=
  Column.one (Ticket.close (t := ⟨false,9,4,9⟩) (by decide +kernel) s7522 s7523 s7524 s7525 s7526 s7527 s7528 s7529 s7530)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s7541 : Column false 9 4 10 11 :=
  Column.one (Ticket.close (t := ⟨false,9,4,10⟩) (by decide +kernel) s7532 s7533 s7534 s7535 s7536 s7537 s7538 s7539 s7540)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s7551 : Column false 9 4 11 12 :=
  Column.one (Ticket.close (t := ⟨false,9,4,11⟩) (by decide +kernel) s7542 s7543 s7544 s7545 s7546 s7547 s7548 s7549 s7550)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s7562 : Column false 9 4 13 14 :=
  Column.one (Ticket.close (t := ⟨false,9,4,13⟩) (by decide +kernel) s7553 s7554 s7555 s7556 s7557 s7558 s7559 s7560 s7561)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s7572 : Column false 9 4 14 15 :=
  Column.one (Ticket.close (t := ⟨false,9,4,14⟩) (by decide +kernel) s7563 s7564 s7565 s7566 s7567 s7568 s7569 s7570 s7571)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s7582 : Column false 9 4 15 16 :=
  Column.one (Ticket.close (t := ⟨false,9,4,15⟩) (by decide +kernel) s7573 s7574 s7575 s7576 s7577 s7578 s7579 s7580 s7581)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s7593 : Column false 9 4 17 18 :=
  Column.one (Ticket.close (t := ⟨false,9,4,17⟩) (by decide +kernel) s7584 s7585 s7586 s7587 s7588 s7589 s7590 s7591 s7592)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s7603 : Column false 9 4 18 19 :=
  Column.one (Ticket.close (t := ⟨false,9,4,18⟩) (by decide +kernel) s7594 s7595 s7596 s7597 s7598 s7599 s7600 s7601 s7602)

theorem row0_9_4 : Row false 9 4 :=
  (Column.join (Column.join (Column.join (Column.join (Column.join s7531 (Column.join s7541 s7551)) (Column.join s7552 (Column.join s7562 s7572))) (Column.join (Column.join s7582 (Column.join s7583 s7593)) (Column.join (Column.join s7603 s7604) (Column.join s7605 s7606)))) (Column.join (Column.join (Column.join s7607 (Column.join s7608 s7609)) (Column.join (Column.join s7610 s7611) (Column.join s7612 s7613))) (Column.join (Column.join s7614 (Column.join s7615 s7616)) (Column.join (Column.join s7617 s7618) (Column.join s7619 s7620))))) (Column.join (Column.join (Column.join (Column.join s7621 (Column.join s7622 s7623)) (Column.join s7624 (Column.join s7625 s7626))) (Column.join (Column.join s7627 (Column.join s7628 s7629)) (Column.join (Column.join s7630 s7631) (Column.join s7632 s7633)))) (Column.join (Column.join (Column.join s7634 (Column.join s7635 s7636)) (Column.join (Column.join s7637 s7638) (Column.join s7639 s7640))) (Column.join (Column.join s7641 (Column.join s7642 s7643)) (Column.join (Column.join s7644 s7645) (Column.join s7646 s7647))))))

theorem vert0_9 : Vertical false 9 10 :=
  Vertical.one (Horizontal.join (Horizontal.join (Horizontal.one row0_9_0) (Horizontal.one row0_9_1)) (Horizontal.join (Horizontal.one row0_9_2) (Horizontal.join (Horizontal.one row0_9_3) (Horizontal.one row0_9_4))))

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s7658 : Column false 10 0 11 12 :=
  Column.one (Ticket.close (t := ⟨false,10,0,11⟩) (by decide +kernel) s7649 s7650 s7651 s7652 s7653 s7654 s7655 s7656 s7657)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s7669 : Column false 10 0 13 14 :=
  Column.one (Ticket.close (t := ⟨false,10,0,13⟩) (by decide +kernel) s7660 s7661 s7662 s7663 s7664 s7665 s7666 s7667 s7668)

theorem row0_10_0 : Row false 10 0 :=
  (Column.join (Column.join (Column.join (Column.join s7648 s7658) (Column.join s7659 s7669)) (Column.join (Column.join s7670 s7671) (Column.join s7672 (Column.join s7673 s7674)))) (Column.join (Column.join (Column.join s7675 s7676) (Column.join s7677 (Column.join s7678 s7679))) (Column.join (Column.join s7680 s7681) (Column.join s7682 (Column.join s7683 s7684)))))

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s7695 : Column false 10 1 11 12 :=
  Column.one (Ticket.close (t := ⟨false,10,1,11⟩) (by decide +kernel) s7686 s7687 s7688 s7689 s7690 s7691 s7692 s7693 s7694)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s7706 : Column false 10 1 15 16 :=
  Column.one (Ticket.close (t := ⟨false,10,1,15⟩) (by decide +kernel) s7697 s7698 s7699 s7700 s7701 s7702 s7703 s7704 s7705)

theorem row0_10_1 : Row false 10 1 :=
  (Column.join (Column.join (Column.join (Column.join s7685 s7695) (Column.join s7696 (Column.join s7706 s7707))) (Column.join (Column.join s7708 (Column.join s7709 s7710)) (Column.join s7711 (Column.join s7712 s7713)))) (Column.join (Column.join (Column.join s7714 s7715) (Column.join s7716 (Column.join s7717 s7718))) (Column.join (Column.join s7719 (Column.join s7720 s7721)) (Column.join s7722 (Column.join s7723 s7724)))))

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s7735 : Column false 10 2 11 12 :=
  Column.one (Ticket.close (t := ⟨false,10,2,11⟩) (by decide +kernel) s7726 s7727 s7728 s7729 s7730 s7731 s7732 s7733 s7734)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s7746 : Column false 10 2 15 16 :=
  Column.one (Ticket.close (t := ⟨false,10,2,15⟩) (by decide +kernel) s7737 s7738 s7739 s7740 s7741 s7742 s7743 s7744 s7745)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s7757 : Column false 10 2 17 18 :=
  Column.one (Ticket.close (t := ⟨false,10,2,17⟩) (by decide +kernel) s7748 s7749 s7750 s7751 s7752 s7753 s7754 s7755 s7756)

theorem row0_10_2 : Row false 10 2 :=
  (Column.join (Column.join (Column.join (Column.join s7725 (Column.join s7735 s7736)) (Column.join (Column.join s7746 s7747) (Column.join s7757 s7758))) (Column.join (Column.join s7759 (Column.join s7760 s7761)) (Column.join (Column.join s7762 s7763) (Column.join s7764 s7765)))) (Column.join (Column.join (Column.join s7766 (Column.join s7767 s7768)) (Column.join (Column.join s7769 s7770) (Column.join s7771 s7772))) (Column.join (Column.join s7773 (Column.join s7774 s7775)) (Column.join (Column.join s7776 s7777) (Column.join s7778 s7779)))))

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s7790 : Column false 10 3 11 12 :=
  Column.one (Ticket.close (t := ⟨false,10,3,11⟩) (by decide +kernel) s7781 s7782 s7783 s7784 s7785 s7786 s7787 s7788 s7789)

theorem row0_10_3 : Row false 10 3 :=
  (Column.join (Column.join (Column.join (Column.join s7780 s7790) (Column.join s7791 (Column.join s7792 s7793))) (Column.join (Column.join s7794 (Column.join s7795 s7796)) (Column.join s7797 (Column.join s7798 s7799)))) (Column.join (Column.join (Column.join s7800 (Column.join s7801 s7802)) (Column.join s7803 (Column.join s7804 s7805))) (Column.join (Column.join s7806 (Column.join s7807 s7808)) (Column.join s7809 (Column.join s7810 s7811)))))

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s7822 : Column false 10 4 11 12 :=
  Column.one (Ticket.close (t := ⟨false,10,4,11⟩) (by decide +kernel) s7813 s7814 s7815 s7816 s7817 s7818 s7819 s7820 s7821)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s7833 : Column false 10 4 15 16 :=
  Column.one (Ticket.close (t := ⟨false,10,4,15⟩) (by decide +kernel) s7824 s7825 s7826 s7827 s7828 s7829 s7830 s7831 s7832)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s7844 : Column false 10 4 17 18 :=
  Column.one (Ticket.close (t := ⟨false,10,4,17⟩) (by decide +kernel) s7835 s7836 s7837 s7838 s7839 s7840 s7841 s7842 s7843)

theorem row0_10_4 : Row false 10 4 :=
  (Column.join (Column.join (Column.join (Column.join s7812 (Column.join s7822 s7823)) (Column.join (Column.join s7833 s7834) (Column.join s7844 s7845))) (Column.join (Column.join s7846 (Column.join s7847 s7848)) (Column.join (Column.join s7849 s7850) (Column.join s7851 s7852)))) (Column.join (Column.join (Column.join s7853 (Column.join s7854 s7855)) (Column.join (Column.join s7856 s7857) (Column.join s7858 s7859))) (Column.join (Column.join (Column.join s7860 s7861) (Column.join s7862 s7863)) (Column.join (Column.join s7864 s7865) (Column.join s7866 s7867)))))

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s7878 : Column false 10 5 11 12 :=
  Column.one (Ticket.close (t := ⟨false,10,5,11⟩) (by decide +kernel) s7869 s7870 s7871 s7872 s7873 s7874 s7875 s7876 s7877)

theorem row0_10_5 : Row false 10 5 :=
  (Column.join (Column.join (Column.join (Column.join s7868 s7878) (Column.join s7879 s7880)) (Column.join (Column.join s7881 s7882) (Column.join s7883 s7884))) (Column.join (Column.join (Column.join s7885 s7886) (Column.join s7887 s7888)) (Column.join (Column.join s7889 s7890) (Column.join s7891 (Column.join s7892 s7893)))))

theorem vert0_10 : Vertical false 10 11 :=
  Vertical.one (Horizontal.join (Horizontal.join (Horizontal.one row0_10_0) (Horizontal.join (Horizontal.one row0_10_1) (Horizontal.one row0_10_2))) (Horizontal.join (Horizontal.one row0_10_3) (Horizontal.join (Horizontal.one row0_10_4) (Horizontal.one row0_10_5))))

theorem row0_11_0 : Row false 11 0 :=
  (Column.join (Column.join (Column.join (Column.join s7894 s7895) (Column.join s7896 (Column.join s7897 s7898))) (Column.join (Column.join s7899 (Column.join s7900 s7901)) (Column.join s7902 (Column.join s7903 s7904)))) (Column.join (Column.join (Column.join s7905 s7906) (Column.join s7907 (Column.join s7908 s7909))) (Column.join (Column.join s7910 (Column.join s7911 s7912)) (Column.join s7913 (Column.join s7914 s7915)))))

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s7926 : Column false 11 1 12 13 :=
  Column.one (Ticket.close (t := ⟨false,11,1,12⟩) (by decide +kernel) s7917 s7918 s7919 s7920 s7921 s7922 s7923 s7924 s7925)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s7936 : Column false 11 1 13 14 :=
  Column.one (Ticket.close (t := ⟨false,11,1,13⟩) (by decide +kernel) s7927 s7928 s7929 s7930 s7931 s7932 s7933 s7934 s7935)

theorem row0_11_1 : Row false 11 1 :=
  (Column.join (Column.join (Column.join (Column.join s7916 (Column.join s7926 s7936)) (Column.join (Column.join s7937 s7938) (Column.join s7939 s7940))) (Column.join (Column.join (Column.join s7941 s7942) (Column.join s7943 s7944)) (Column.join (Column.join s7945 s7946) (Column.join s7947 s7948)))) (Column.join (Column.join (Column.join (Column.join s7949 s7950) (Column.join s7951 s7952)) (Column.join (Column.join s7953 s7954) (Column.join s7955 s7956))) (Column.join (Column.join (Column.join s7957 s7958) (Column.join s7959 s7960)) (Column.join (Column.join s7961 s7962) (Column.join s7963 s7964)))))

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s7975 : Column false 11 2 13 14 :=
  Column.one (Ticket.close (t := ⟨false,11,2,13⟩) (by decide +kernel) s7966 s7967 s7968 s7969 s7970 s7971 s7972 s7973 s7974)

theorem row0_11_2 : Row false 11 2 :=
  (Column.join (Column.join (Column.join (Column.join s7965 (Column.join s7975 s7976)) (Column.join (Column.join s7977 s7978) (Column.join s7979 s7980))) (Column.join (Column.join (Column.join s7981 s7982) (Column.join s7983 s7984)) (Column.join (Column.join s7985 s7986) (Column.join s7987 s7988)))) (Column.join (Column.join (Column.join s7989 (Column.join s7990 s7991)) (Column.join (Column.join s7992 s7993) (Column.join s7994 s7995))) (Column.join (Column.join (Column.join s7996 s7997) (Column.join s7998 s7999)) (Column.join (Column.join s8000 s8001) (Column.join s8002 s8003)))))

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s8014 : Column false 11 3 13 14 :=
  Column.one (Ticket.close (t := ⟨false,11,3,13⟩) (by decide +kernel) s8005 s8006 s8007 s8008 s8009 s8010 s8011 s8012 s8013)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s8024 : Column false 11 3 14 15 :=
  Column.one (Ticket.close (t := ⟨false,11,3,14⟩) (by decide +kernel) s8015 s8016 s8017 s8018 s8019 s8020 s8021 s8022 s8023)

theorem row0_11_3 : Row false 11 3 :=
  (Column.join (Column.join (Column.join (Column.join s8004 (Column.join s8014 s8024)) (Column.join (Column.join s8025 s8026) (Column.join s8027 s8028))) (Column.join (Column.join (Column.join s8029 s8030) (Column.join s8031 s8032)) (Column.join (Column.join s8033 s8034) (Column.join s8035 s8036)))) (Column.join (Column.join (Column.join s8037 (Column.join s8038 s8039)) (Column.join (Column.join s8040 s8041) (Column.join s8042 s8043))) (Column.join (Column.join (Column.join s8044 s8045) (Column.join s8046 s8047)) (Column.join (Column.join s8048 s8049) (Column.join s8050 s8051)))))

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s8062 : Column false 11 4 13 14 :=
  Column.one (Ticket.close (t := ⟨false,11,4,13⟩) (by decide +kernel) s8053 s8054 s8055 s8056 s8057 s8058 s8059 s8060 s8061)

theorem row0_11_4 : Row false 11 4 :=
  (Column.join (Column.join (Column.join (Column.join s8052 (Column.join s8062 s8063)) (Column.join (Column.join s8064 s8065) (Column.join s8066 s8067))) (Column.join (Column.join s8068 (Column.join s8069 s8070)) (Column.join (Column.join s8071 s8072) (Column.join s8073 s8074)))) (Column.join (Column.join (Column.join s8075 (Column.join s8076 s8077)) (Column.join (Column.join s8078 s8079) (Column.join s8080 s8081))) (Column.join (Column.join (Column.join s8082 s8083) (Column.join s8084 s8085)) (Column.join (Column.join s8086 s8087) (Column.join s8088 s8089)))))

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s8100 : Column false 11 5 12 13 :=
  Column.one (Ticket.close (t := ⟨false,11,5,12⟩) (by decide +kernel) s8091 s8092 s8093 s8094 s8095 s8096 s8097 s8098 s8099)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
theorem s8110 : Column false 11 5 13 14 :=
  Column.one (Ticket.close (t := ⟨false,11,5,13⟩) (by decide +kernel) s8101 s8102 s8103 s8104 s8105 s8106 s8107 s8108 s8109)

theorem row0_11_5 : Row false 11 5 :=
  (Column.join (Column.join (Column.join (Column.join s8090 (Column.join s8100 s8110)) (Column.join (Column.join s8111 s8112) (Column.join s8113 s8114))) (Column.join (Column.join (Column.join s8115 s8116) (Column.join s8117 s8118)) (Column.join (Column.join s8119 s8120) (Column.join s8121 s8122)))) (Column.join (Column.join (Column.join (Column.join s8123 s8124) (Column.join s8125 s8126)) (Column.join (Column.join s8127 s8128) (Column.join s8129 s8130))) (Column.join (Column.join (Column.join s8131 s8132) (Column.join s8133 s8134)) (Column.join (Column.join s8135 s8136) (Column.join s8137 s8138)))))

theorem vert0_11 : Vertical false 11 12 :=
  Vertical.one (Horizontal.join (Horizontal.join (Horizontal.one row0_11_0) (Horizontal.join (Horizontal.one row0_11_1) (Horizontal.one row0_11_2))) (Horizontal.join (Horizontal.one row0_11_3) (Horizontal.join (Horizontal.one row0_11_4) (Horizontal.one row0_11_5))))

end BealWork.Packed
