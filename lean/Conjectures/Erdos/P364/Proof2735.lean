import Conjectures.Erdos.P364.Masks

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, verify the finite EMW search and its bounds by kernel reduction.
-/

/- Slice2735.lean -/
section
namespace BealWork.Sieve

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2735 : Screened 2735 2737 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2737 : Screened 2737 2741 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2741 : Screened 2741 2743 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2743 : Screened 2743 2747 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2747 : Screened 2747 2753 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2753 : Screened 2753 2758 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2758 : Screened 2758 2759 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2759 : Screened 2759 2762 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2762 : Screened 2762 2763 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2763 : Screened 2763 2767 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2767 : Screened 2767 2770 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2770 : Screened 2770 2773 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2773 : Screened 2773 2774 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2774 : Screened 2774 2777 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2777 : Screened 2777 2779 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2779 : Screened 2779 2782 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2782 : Screened 2782 2783 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2783 : Screened 2783 2789 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2789 : Screened 2789 2795 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2795 : Screened 2795 2797 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2797 : Screened 2797 2798 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2798 : Screened 2798 2801 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2801 : Screened 2801 2805 :=
  screenPass (by decide +kernel)

theorem slice2735 : Screened 2735 2805 :=
  (Screened.join (Screened.join (Screened.join (Screened.join segment2735 segment2737) (Screened.join segment2741 (Screened.join segment2743 segment2747))) (Screened.join (Screened.join segment2753 (Screened.join segment2758 segment2759)) (Screened.join segment2762 (Screened.join segment2763 segment2767)))) (Screened.join (Screened.join (Screened.join segment2770 (Screened.join segment2773 segment2774)) (Screened.join segment2777 (Screened.join segment2779 segment2782))) (Screened.join (Screened.join segment2783 (Screened.join segment2789 segment2795)) (Screened.join segment2797 (Screened.join segment2798 segment2801)))))

end BealWork.Sieve
end

/- Slice2805.lean -/
section
namespace BealWork.Sieve

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2805 : Screened 2805 2810 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2810 : Screened 2810 2811 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2811 : Screened 2811 2815 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2815 : Screened 2815 2818 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2818 : Screened 2818 2821 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2821 : Screened 2821 2823 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2823 : Screened 2823 2829 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2829 : Screened 2829 2831 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2831 : Screened 2831 2837 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2837 : Screened 2837 2843 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2843 : Screened 2843 2846 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2846 : Screened 2846 2854 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2854 : Screened 2854 2857 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2857 : Screened 2857 2858 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2858 : Screened 2858 2861 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2861 : Screened 2861 2866 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2866 : Screened 2866 2869 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2869 : Screened 2869 2870 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2870 : Screened 2870 2871 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2871 : Screened 2871 2878 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2878 : Screened 2878 2879 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2879 : Screened 2879 2882 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2882 : Screened 2882 2885 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2885 : Screened 2885 2893 :=
  screenPass (by decide +kernel)

theorem slice2805 : Screened 2805 2893 :=
  (Screened.join (Screened.join (Screened.join (Screened.join segment2805 (Screened.join segment2810 segment2811)) (Screened.join segment2815 (Screened.join segment2818 segment2821))) (Screened.join (Screened.join segment2823 (Screened.join segment2829 segment2831)) (Screened.join segment2837 (Screened.join segment2843 segment2846)))) (Screened.join (Screened.join (Screened.join segment2854 (Screened.join segment2857 segment2858)) (Screened.join segment2861 (Screened.join segment2866 segment2869))) (Screened.join (Screened.join segment2870 (Screened.join segment2871 segment2878)) (Screened.join segment2879 (Screened.join segment2882 segment2885)))))

end BealWork.Sieve
end

/- Slice2893.lean -/
section
namespace BealWork.Sieve

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2893 : Screened 2893 2895 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2895 : Screened 2895 2902 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2902 : Screened 2902 2903 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2903 : Screened 2903 2906 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2906 : Screened 2906 2914 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2914 : Screened 2914 2917 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2917 : Screened 2917 2918 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2918 : Screened 2918 2919 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2919 : Screened 2919 2926 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2926 : Screened 2926 2929 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2929 : Screened 2929 2930 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2930 : Screened 2930 2931 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2931 : Screened 2931 2937 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2937 : Screened 2937 2938 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2938 : Screened 2938 2939 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2939 : Screened 2939 2945 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2945 : Screened 2945 2947 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2947 : Screened 2947 2953 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2953 : Screened 2953 2957 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2957 : Screened 2957 2962 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2962 : Screened 2962 2963 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2963 : Screened 2963 2966 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2966 : Screened 2966 2974 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2974 : Screened 2974 2978 :=
  screenPass (by decide +kernel)

theorem slice2893 : Screened 2893 2978 :=
  (Screened.join (Screened.join (Screened.join (Screened.join segment2893 (Screened.join segment2895 segment2902)) (Screened.join segment2903 (Screened.join segment2906 segment2914))) (Screened.join (Screened.join segment2917 (Screened.join segment2918 segment2919)) (Screened.join segment2926 (Screened.join segment2929 segment2930)))) (Screened.join (Screened.join (Screened.join segment2931 (Screened.join segment2937 segment2938)) (Screened.join segment2939 (Screened.join segment2945 segment2947))) (Screened.join (Screened.join segment2953 (Screened.join segment2957 segment2962)) (Screened.join segment2963 (Screened.join segment2966 segment2974)))))

end BealWork.Sieve
end

/- Slice2978.lean -/
section
namespace BealWork.Sieve

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2978 : Screened 2978 2982 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2982 : Screened 2982 2986 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2986 : Screened 2986 2990 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2990 : Screened 2990 2993 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2993 : Screened 2993 2998 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2998 : Screened 2998 2999 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2999 : Screened 2999 3002 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3002 : Screened 3002 3003 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3003 : Screened 3003 3010 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3010 : Screened 3010 3011 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3011 : Screened 3011 3017 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3017 : Screened 3017 3022 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3022 : Screened 3022 3023 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3023 : Screened 3023 3029 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3029 : Screened 3029 3035 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3035 : Screened 3035 3043 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3043 : Screened 3043 3047 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3047 : Screened 3047 3053 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3053 : Screened 3053 3055 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3055 : Screened 3055 3058 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3058 : Screened 3058 3062 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3062 : Screened 3062 3065 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3065 : Screened 3065 3070 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment3070 : Screened 3070 3072 :=
  screenPass (by decide +kernel)

theorem slice2978 : Screened 2978 3072 :=
  (Screened.join (Screened.join (Screened.join (Screened.join segment2978 (Screened.join segment2982 segment2986)) (Screened.join segment2990 (Screened.join segment2993 segment2998))) (Screened.join (Screened.join segment2999 (Screened.join segment3002 segment3003)) (Screened.join segment3010 (Screened.join segment3011 segment3017)))) (Screened.join (Screened.join (Screened.join segment3022 (Screened.join segment3023 segment3029)) (Screened.join segment3035 (Screened.join segment3043 segment3047))) (Screened.join (Screened.join segment3053 (Screened.join segment3055 segment3058)) (Screened.join segment3062 (Screened.join segment3065 segment3070)))))

end BealWork.Sieve
end
