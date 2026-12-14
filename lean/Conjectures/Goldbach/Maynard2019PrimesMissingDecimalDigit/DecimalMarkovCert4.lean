import Conjectures.Goldbach.Maynard2019PrimesMissingDecimalDigit.DecimalMarkovCerts

/-!
# Decimal Markov Certificate for `a₀ = 4` (`J = 4`) and Unified Lemmas 10.3 & 10.4

Certifies `a₀ = 4` at `J = 4` (5,000 symmetric states split into 20 chunks of 256 states,
checking both `t = 1` and `t = 235/154` in a single pass), then combines `a₀ ∈ {0..4}`
with `F10_symm_digit` to export Maynard (2019) Lemmas 10.3 and 10.4 for ALL `a₀ < 10`.
-/

namespace Maynard2019PrimesMissingDecimalDigit

open scoped BigOperators

section Cert4

def vKnots_4_t1 : PwlinTree :=
  (.node 99 (.node 49 (.node 24 (.node 12 (.node 6 (.node 3 (.node 1 (.node 0 (.leaf 702464 702477) (.leaf 702477 702495)) (.node 2 (.leaf 702495 702524) (.leaf 702524 702561))) (.node 5 (.node 4 (.leaf 702561 702603) (.leaf 702603 702667)) (.leaf 702667 702734))) (.node 9 (.node 8 (.node 7 (.leaf 702734 702809) (.leaf 702809 702896)) (.leaf 702896 702996)) (.node 11 (.node 10 (.leaf 702996 703118) (.leaf 703118 703243)) (.leaf 703243 703380)))) (.node 18 (.node 15 (.node 14 (.node 13 (.leaf 703380 703541) (.leaf 703541 703702)) (.leaf 703702 703894)) (.node 17 (.node 16 (.leaf 703894 704096) (.leaf 704096 704307)) (.leaf 704307 704545))) (.node 21 (.node 20 (.node 19 (.leaf 704545 704804) (.leaf 704804 705092)) (.leaf 705092 705405)) (.node 23 (.node 22 (.leaf 705405 705734) (.leaf 705734 706101)) (.leaf 706101 706506))))) (.node 37 (.node 31 (.node 28 (.node 26 (.node 25 (.leaf 706506 706953) (.leaf 706953 707450)) (.node 27 (.leaf 707450 707998) (.leaf 707998 708603))) (.node 30 (.node 29 (.leaf 708603 709277) (.leaf 709277 710038)) (.leaf 710038 710877))) (.node 34 (.node 33 (.node 32 (.leaf 710877 711823) (.leaf 711823 712872)) (.leaf 712872 714027)) (.node 36 (.node 35 (.leaf 714027 715309) (.leaf 715309 716694)) (.leaf 716694 718195)))) (.node 43 (.node 40 (.node 39 (.node 38 (.leaf 718195 719795) (.leaf 719795 721512)) (.leaf 721512 723303)) (.node 42 (.node 41 (.leaf 723303 725181) (.leaf 725181 727128)) (.leaf 727128 729127))) (.node 46 (.node 45 (.node 44 (.leaf 729127 731182) (.leaf 731182 733303)) (.leaf 733303 735448)) (.node 48 (.node 47 (.leaf 735448 737643) (.leaf 737643 739874)) (.leaf 739874 742123)))))) (.node 74 (.node 62 (.node 56 (.node 53 (.node 51 (.node 50 (.leaf 742123 744400) (.leaf 744400 746721)) (.node 52 (.leaf 746721 749054) (.leaf 749054 751405))) (.node 55 (.node 54 (.leaf 751405 753784) (.leaf 753784 756178)) (.leaf 756178 758580))) (.node 59 (.node 58 (.node 57 (.leaf 758580 761004) (.leaf 761004 763452)) (.leaf 763452 765897)) (.node 61 (.node 60 (.leaf 765897 768342) (.leaf 768342 770808)) (.leaf 770808 773281)))) (.node 68 (.node 65 (.node 64 (.node 63 (.leaf 773281 775758) (.leaf 775758 778248)) (.leaf 778248 780753)) (.node 67 (.node 66 (.leaf 780753 783264) (.leaf 783264 785770)) (.leaf 785770 788285))) (.node 71 (.node 70 (.node 69 (.leaf 788285 790817) (.leaf 790817 793351)) (.leaf 793351 795878)) (.node 73 (.node 72 (.leaf 795878 798411) (.leaf 798411 800959)) (.leaf 800959 803503))))) (.node 87 (.node 81 (.node 78 (.node 76 (.node 75 (.leaf 803503 806035) (.leaf 806035 808571)) (.node 77 (.leaf 808571 811108) (.leaf 811108 813648))) (.node 80 (.node 79 (.leaf 813648 816184) (.leaf 816184 818711)) (.leaf 818711 821239))) (.node 84 (.node 83 (.node 82 (.leaf 821239 823764) (.leaf 823764 826289)) (.leaf 826289 828814)) (.node 86 (.node 85 (.leaf 828814 831338) (.leaf 831338 833846)) (.leaf 833846 836354)))) (.node 93 (.node 90 (.node 89 (.node 88 (.leaf 836354 838853) (.leaf 838853 841357)) (.leaf 841357 843852)) (.node 92 (.node 91 (.leaf 843852 846334) (.leaf 846334 848797)) (.leaf 848797 851254))) (.node 96 (.node 95 (.node 94 (.leaf 851254 853700) (.leaf 853700 856143)) (.leaf 856143 858577)) (.node 98 (.node 97 (.leaf 858577 860997) (.leaf 860997 863400)) (.leaf 863400 865809))))))) (.node 149 (.node 124 (.node 112 (.node 106 (.node 103 (.node 101 (.node 100 (.leaf 865809 868214) (.leaf 868214 870610)) (.node 102 (.leaf 870610 872980) (.leaf 872980 875320))) (.node 105 (.node 104 (.leaf 875320 877653) (.leaf 877653 879971)) (.leaf 879971 882282))) (.node 109 (.node 108 (.node 107 (.leaf 882282 884575) (.leaf 884575 886857)) (.leaf 886857 889135)) (.node 111 (.node 110 (.leaf 889135 891395) (.leaf 891395 893649)) (.leaf 893649 895880)))) (.node 118 (.node 115 (.node 114 (.node 113 (.leaf 895880 898068) (.leaf 898068 900237)) (.leaf 900237 902403)) (.node 117 (.node 116 (.leaf 902403 904551) (.leaf 904551 906690)) (.leaf 906690 908812))) (.node 121 (.node 120 (.node 119 (.leaf 908812 910910) (.leaf 910910 913002)) (.leaf 913002 915068)) (.node 123 (.node 122 (.leaf 915068 917119) (.leaf 917119 919129)) (.leaf 919129 921123))))) (.node 137 (.node 131 (.node 128 (.node 126 (.node 125 (.leaf 921123 923091) (.leaf 923091 925044)) (.node 127 (.leaf 925044 926988) (.leaf 926988 928901))) (.node 130 (.node 129 (.leaf 928901 930815) (.leaf 930815 932698)) (.leaf 932698 934546))) (.node 134 (.node 133 (.node 132 (.leaf 934546 936370) (.leaf 936370 938171)) (.leaf 938171 939966)) (.node 136 (.node 135 (.leaf 939966 941733) (.leaf 941733 943483)) (.leaf 943483 945221)))) (.node 143 (.node 140 (.node 139 (.node 138 (.leaf 945221 946913) (.leaf 946913 948571)) (.leaf 948571 950201)) (.node 142 (.node 141 (.leaf 950201 951809) (.leaf 951809 953410)) (.leaf 953410 954984))) (.node 146 (.node 145 (.node 144 (.leaf 954984 956539) (.leaf 956539 958089)) (.leaf 958089 959580)) (.node 148 (.node 147 (.leaf 959580 961045) (.leaf 961045 962498)) (.leaf 962498 963914)))))) (.node 174 (.node 162 (.node 156 (.node 153 (.node 151 (.node 150 (.leaf 963914 965314) (.leaf 965314 966702)) (.node 152 (.leaf 966702 968052) (.leaf 968052 969380))) (.node 155 (.node 154 (.leaf 969380 970673) (.leaf 970673 971928)) (.leaf 971928 973163))) (.node 159 (.node 158 (.node 157 (.leaf 973163 974388) (.leaf 974388 975584)) (.leaf 975584 976756)) (.node 161 (.node 160 (.leaf 976756 977892) (.leaf 977892 979004)) (.leaf 979004 980076)))) (.node 168 (.node 165 (.node 164 (.node 163 (.leaf 980076 981134) (.leaf 981134 982170)) (.leaf 982170 983163)) (.node 167 (.node 166 (.leaf 983163 984121) (.leaf 984121 985054)) (.leaf 985054 985963))) (.node 171 (.node 170 (.node 169 (.leaf 985963 986839) (.leaf 986839 987699)) (.leaf 987699 988546)) (.node 173 (.node 172 (.leaf 988546 989343) (.leaf 989343 990104)) (.leaf 990104 990849))))) (.node 187 (.node 181 (.node 178 (.node 176 (.node 175 (.leaf 990849 991579) (.leaf 991579 992259)) (.node 177 (.leaf 992259 992924) (.leaf 992924 993549))) (.node 180 (.node 179 (.leaf 993549 994153) (.leaf 994153 994713)) (.leaf 994713 995256))) (.node 184 (.node 183 (.node 182 (.leaf 995256 995781) (.leaf 995781 996278)) (.leaf 996278 996713)) (.node 186 (.node 185 (.leaf 996713 997134) (.leaf 997134 997538)) (.leaf 997538 997925)))) (.node 193 (.node 190 (.node 189 (.node 188 (.leaf 997925 998259) (.leaf 998259 998553)) (.leaf 998553 998828)) (.node 192 (.node 191 (.leaf 998828 999084) (.leaf 999084 999304)) (.leaf 999304 999492))) (.node 196 (.node 195 (.node 194 (.leaf 999492 999639) (.leaf 999639 999772)) (.leaf 999772 999881)) (.node 198 (.node 197 (.leaf 999881 999952) (.leaf 999952 999992)) (.leaf 999992 1000000))))))))

def vKnots_4_t2 : PwlinTree :=
  (.node 99 (.node 49 (.node 24 (.node 12 (.node 6 (.node 3 (.node 1 (.node 0 (.leaf 768600 768613) (.leaf 768613 768643)) (.node 2 (.leaf 768643 768692) (.leaf 768692 768759))) (.node 5 (.node 4 (.leaf 768759 768842) (.leaf 768842 768949)) (.leaf 768949 769071))) (.node 9 (.node 8 (.node 7 (.leaf 769071 769213) (.leaf 769213 769373)) (.leaf 769373 769553)) (.node 11 (.node 10 (.leaf 769553 769757) (.leaf 769757 769978)) (.leaf 769978 770218)))) (.node 18 (.node 15 (.node 14 (.node 13 (.leaf 770218 770484) (.leaf 770484 770765)) (.leaf 770765 771073)) (.node 17 (.node 16 (.leaf 771073 771401) (.leaf 771401 771748)) (.leaf 771748 772121))) (.node 21 (.node 20 (.node 19 (.leaf 772121 772519) (.leaf 772519 772943)) (.leaf 772943 773393)) (.node 23 (.node 22 (.leaf 773393 773865) (.leaf 773865 774368)) (.leaf 774368 774900))))) (.node 37 (.node 31 (.node 28 (.node 26 (.node 25 (.leaf 774900 775464) (.leaf 775464 776061)) (.node 27 (.leaf 776061 776692) (.leaf 776692 777357))) (.node 30 (.node 29 (.leaf 777357 778061) (.leaf 778061 778808)) (.leaf 778808 779594))) (.node 34 (.node 33 (.node 32 (.leaf 779594 780429) (.leaf 780429 781309)) (.leaf 781309 782232)) (.node 36 (.node 35 (.leaf 782232 783206) (.leaf 783206 784223)) (.leaf 784223 785291)))) (.node 43 (.node 40 (.node 39 (.node 38 (.leaf 785291 786400) (.leaf 786400 787564)) (.leaf 787564 788763)) (.node 42 (.node 41 (.leaf 788763 790007) (.leaf 790007 791288)) (.leaf 791288 792601))) (.node 46 (.node 45 (.node 44 (.leaf 792601 793947) (.leaf 793947 795336)) (.leaf 795336 796743)) (.node 48 (.node 47 (.leaf 796743 798186) (.leaf 798186 799656)) (.leaf 799656 801147)))))) (.node 74 (.node 62 (.node 56 (.node 53 (.node 51 (.node 50 (.leaf 801147 802662) (.leaf 802662 804211)) (.node 52 (.leaf 804211 805774) (.leaf 805774 807360))) (.node 55 (.node 54 (.leaf 807360 808968) (.leaf 808968 810597)) (.leaf 810597 812236))) (.node 59 (.node 58 (.node 57 (.leaf 812236 813901) (.leaf 813901 815585)) (.leaf 815585 817278)) (.node 61 (.node 60 (.leaf 817278 818970) (.leaf 818970 820687)) (.leaf 820687 822413)))) (.node 68 (.node 65 (.node 64 (.node 63 (.leaf 822413 824153) (.leaf 824153 825905)) (.leaf 825905 827676)) (.node 67 (.node 66 (.leaf 827676 829455) (.leaf 829455 831242)) (.leaf 831242 833038))) (.node 71 (.node 70 (.node 69 (.leaf 833038 834854) (.leaf 834854 836676)) (.leaf 836676 838503)) (.node 73 (.node 72 (.leaf 838503 840338) (.leaf 840338 842190)) (.leaf 842190 844044))))) (.node 87 (.node 81 (.node 78 (.node 76 (.node 75 (.leaf 844044 845901) (.leaf 845901 847761)) (.node 77 (.leaf 847761 849622) (.leaf 849622 851487))) (.node 80 (.node 79 (.leaf 851487 853359) (.leaf 853359 855226)) (.leaf 855226 857103))) (.node 84 (.node 83 (.node 82 (.leaf 857103 858981) (.leaf 858981 860867)) (.leaf 860867 862754)) (.node 86 (.node 85 (.leaf 862754 864646) (.leaf 864646 866532)) (.leaf 866532 868426)))) (.node 93 (.node 90 (.node 89 (.node 88 (.leaf 868426 870316) (.leaf 870316 872215)) (.leaf 872215 874106)) (.node 92 (.node 91 (.leaf 874106 875987) (.leaf 875987 877859)) (.leaf 877859 879733))) (.node 96 (.node 95 (.node 94 (.leaf 879733 881603) (.leaf 881603 883477)) (.leaf 883477 885346)) (.node 98 (.node 97 (.leaf 885346 887213) (.leaf 887213 889067)) (.leaf 889067 890932))))))) (.node 149 (.node 124 (.node 112 (.node 106 (.node 103 (.node 101 (.node 100 (.leaf 890932 892792) (.leaf 892792 894653)) (.node 102 (.leaf 894653 896493) (.leaf 896493 898315))) (.node 105 (.node 104 (.leaf 898315 900132) (.leaf 900132 901944)) (.leaf 901944 903751))) (.node 109 (.node 108 (.node 107 (.leaf 903751 905552) (.leaf 905552 907344)) (.leaf 907344 909138)) (.node 111 (.node 110 (.leaf 909138 910920) (.leaf 910920 912703)) (.leaf 912703 914470)))) (.node 118 (.node 115 (.node 114 (.node 113 (.leaf 914470 916203) (.leaf 916203 917922)) (.leaf 917922 919644)) (.node 117 (.node 116 (.leaf 919644 921352) (.leaf 921352 923058)) (.leaf 923058 924751))) (.node 121 (.node 120 (.node 119 (.leaf 924751 926433) (.leaf 926433 928109)) (.leaf 928109 929772)) (.node 123 (.node 122 (.leaf 929772 931417) (.leaf 931417 933033)) (.leaf 933033 934637))))) (.node 137 (.node 131 (.node 128 (.node 126 (.node 125 (.leaf 934637 936227) (.leaf 936227 937805)) (.node 127 (.leaf 937805 939380) (.leaf 939380 940932))) (.node 130 (.node 129 (.leaf 940932 942488) (.leaf 942488 944020)) (.leaf 944020 945522))) (.node 134 (.node 133 (.node 132 (.leaf 945522 947004) (.leaf 947004 948473)) (.leaf 948473 949936)) (.node 136 (.node 135 (.leaf 949936 951382) (.leaf 951382 952813)) (.leaf 952813 954239)))) (.node 143 (.node 140 (.node 139 (.node 138 (.leaf 954239 955631) (.leaf 955631 956994)) (.leaf 956994 958334)) (.node 142 (.node 141 (.leaf 958334 959660) (.leaf 959660 960978)) (.leaf 960978 962279))) (.node 146 (.node 145 (.node 144 (.leaf 962279 963564) (.leaf 963564 964847)) (.leaf 964847 966081)) (.node 148 (.node 147 (.leaf 966081 967293) (.leaf 967293 968495)) (.leaf 968495 969671)))))) (.node 174 (.node 162 (.node 156 (.node 153 (.node 151 (.node 150 (.leaf 969671 970833) (.leaf 970833 971990)) (.node 152 (.leaf 971990 973116) (.leaf 973116 974222))) (.node 155 (.node 154 (.leaf 974222 975297) (.leaf 975297 976345)) (.leaf 976345 977375))) (.node 159 (.node 158 (.node 157 (.leaf 977375 978400) (.leaf 978400 979401)) (.leaf 979401 980384)) (.node 161 (.node 160 (.leaf 980384 981332) (.leaf 981332 982261)) (.leaf 982261 983157)))) (.node 168 (.node 165 (.node 164 (.node 163 (.leaf 983157 984045) (.leaf 984045 984917)) (.leaf 984917 985757)) (.node 167 (.node 166 (.leaf 985757 986564) (.leaf 986564 987349)) (.leaf 987349 988115))) (.node 171 (.node 170 (.node 169 (.leaf 988115 988854) (.leaf 988854 989580)) (.leaf 989580 990299)) (.node 173 (.node 172 (.leaf 990299 990970) (.leaf 990970 991611)) (.leaf 991611 992238))))) (.node 187 (.node 181 (.node 178 (.node 176 (.node 175 (.leaf 992238 992856) (.leaf 992856 993432)) (.node 177 (.leaf 993432 993996) (.leaf 993996 994523))) (.node 180 (.node 179 (.leaf 994523 995034) (.leaf 995034 995506)) (.leaf 995506 995967))) (.node 184 (.node 183 (.node 182 (.leaf 995967 996414) (.leaf 996414 996837)) (.leaf 996837 997203)) (.node 186 (.node 185 (.leaf 997203 997558) (.leaf 997558 997901)) (.leaf 997901 998233)))) (.node 193 (.node 190 (.node 189 (.node 188 (.leaf 998233 998517) (.leaf 998517 998765)) (.leaf 998765 998999)) (.node 192 (.node 191 (.leaf 998999 999219) (.leaf 999219 999408)) (.leaf 999408 999568))) (.node 196 (.node 195 (.node 194 (.leaf 999568 999692) (.leaf 999692 999805)) (.leaf 999805 999901)) (.node 198 (.node 197 (.leaf 999901 999960) (.leaf 999960 999994)) (.leaf 999994 1000000))))))))

private def boundsCheck4 (s : ℕ) : Bool :=
  Nat.ble 5000 s || (
    Nat.ble 17561600 (pwlinTreeEval vKnots_4_t1 25 s) &&
    Nat.ble (pwlinTreeEval vKnots_4_t1 25 s) 24999992 &&
    Nat.ble 19215000 (pwlinTreeEval vKnots_4_t2 25 s) &&
    Nat.ble (pwlinTreeEval vKnots_4_t2 25 s) 24999994)

private def rowCheck4 (s : ℕ) : Bool :=
  Nat.ble 5000 s ||
  checkBothRow 7 6 5 4 4 4 3 2 1 10000 1000 100000 120 25 22420700000 13686150000
    tree1 tree2 vKnots_4_t1 vKnots_4_t2 s

private lemma vKnots_4_bounds_0 : checkTree boundsCheck4 12 0 = true := by decide
private lemma vKnots_4_bounds_1 : checkTree boundsCheck4 12 4096 = true := by decide

private lemma vKnots_4_bounds_sound (s : ℕ) (hs : s < 5000) :
    (17561600 ≤ pwlinTreeEval vKnots_4_t1 25 s ∧ pwlinTreeEval vKnots_4_t1 25 s ≤ 24999992) ∧
    (19215000 ≤ pwlinTreeEval vKnots_4_t2 25 s ∧ pwlinTreeEval vKnots_4_t2 25 s ≤ 24999994) := by
  have h : boundsCheck4 s = true := by
    by_cases hlt : s < 4096
    · exact checkTree_sound _ 12 0 vKnots_4_bounds_0 s (Nat.zero_le s) (by omega)
    · exact checkTree_sound _ 12 4096 vKnots_4_bounds_1 s (by omega) (by omega)
  unfold boundsCheck4 at h
  have hble5000 : Nat.ble 5000 s = false := by
    cases h5 : Nat.ble 5000 s
    · rfl
    · have := Nat.ble_eq.mp h5; omega
  rw [hble5000, Bool.false_or] at h
  simp only [Bool.and_eq_true, Nat.ble_eq] at h
  exact ⟨⟨h.1.1.1, h.1.1.2⟩, ⟨h.1.2, h.2⟩⟩

set_option maxHeartbeats 1600000 in
private lemma cert_4_chunk_0 : checkTree rowCheck4 8 0 = true := by decide
set_option maxHeartbeats 1600000 in
private lemma cert_4_chunk_1 : checkTree rowCheck4 8 256 = true := by decide
set_option maxHeartbeats 1600000 in
private lemma cert_4_chunk_2 : checkTree rowCheck4 8 512 = true := by decide
set_option maxHeartbeats 1600000 in
private lemma cert_4_chunk_3 : checkTree rowCheck4 8 768 = true := by decide
set_option maxHeartbeats 1600000 in
private lemma cert_4_chunk_4 : checkTree rowCheck4 8 1024 = true := by decide
set_option maxHeartbeats 1600000 in
private lemma cert_4_chunk_5 : checkTree rowCheck4 8 1280 = true := by decide
set_option maxHeartbeats 1600000 in
private lemma cert_4_chunk_6 : checkTree rowCheck4 8 1536 = true := by decide
set_option maxHeartbeats 1600000 in
private lemma cert_4_chunk_7 : checkTree rowCheck4 8 1792 = true := by decide
set_option maxHeartbeats 1600000 in
private lemma cert_4_chunk_8 : checkTree rowCheck4 8 2048 = true := by decide
set_option maxHeartbeats 1600000 in
private lemma cert_4_chunk_9 : checkTree rowCheck4 8 2304 = true := by decide
set_option maxHeartbeats 1600000 in
private lemma cert_4_chunk_10 : checkTree rowCheck4 8 2560 = true := by decide
set_option maxHeartbeats 1600000 in
private lemma cert_4_chunk_11 : checkTree rowCheck4 8 2816 = true := by decide
set_option maxHeartbeats 1600000 in
private lemma cert_4_chunk_12 : checkTree rowCheck4 8 3072 = true := by decide
set_option maxHeartbeats 1600000 in
private lemma cert_4_chunk_13 : checkTree rowCheck4 8 3328 = true := by decide
set_option maxHeartbeats 1600000 in
private lemma cert_4_chunk_14 : checkTree rowCheck4 8 3584 = true := by decide
set_option maxHeartbeats 1600000 in
private lemma cert_4_chunk_15 : checkTree rowCheck4 8 3840 = true := by decide
set_option maxHeartbeats 1600000 in
private lemma cert_4_chunk_16 : checkTree rowCheck4 8 4096 = true := by decide
set_option maxHeartbeats 1600000 in
private lemma cert_4_chunk_17 : checkTree rowCheck4 8 4352 = true := by decide
set_option maxHeartbeats 1600000 in
private lemma cert_4_chunk_18 : checkTree rowCheck4 8 4608 = true := by decide
set_option maxHeartbeats 1600000 in
private lemma cert_4_chunk_19 : checkTree rowCheck4 8 4864 = true := by decide

private lemma cert_4_all (s : ℕ) (hs : s < 5000) :
    checkBothRow 7 6 5 4 4 4 3 2 1 10000 1000 100000 120 25 22420700000 13686150000
      tree1 tree2 vKnots_4_t1 vKnots_4_t2 s = true := by
  have h : rowCheck4 s = true := by
    by_cases c0 : s < 256
    · exact checkTree_sound _ 8 0 cert_4_chunk_0 s (Nat.zero_le s) (by omega)
    · by_cases c1 : s < 512
      · exact checkTree_sound _ 8 256 cert_4_chunk_1 s (by omega) (by omega)
      · by_cases c2 : s < 768
        · exact checkTree_sound _ 8 512 cert_4_chunk_2 s (by omega) (by omega)
        · by_cases c3 : s < 1024
          · exact checkTree_sound _ 8 768 cert_4_chunk_3 s (by omega) (by omega)
          · by_cases c4 : s < 1280
            · exact checkTree_sound _ 8 1024 cert_4_chunk_4 s (by omega) (by omega)
            · by_cases c5 : s < 1536
              · exact checkTree_sound _ 8 1280 cert_4_chunk_5 s (by omega) (by omega)
              · by_cases c6 : s < 1792
                · exact checkTree_sound _ 8 1536 cert_4_chunk_6 s (by omega) (by omega)
                · by_cases c7 : s < 2048
                  · exact checkTree_sound _ 8 1792 cert_4_chunk_7 s (by omega) (by omega)
                  · by_cases c8 : s < 2304
                    · exact checkTree_sound _ 8 2048 cert_4_chunk_8 s (by omega) (by omega)
                    · by_cases c9 : s < 2560
                      · exact checkTree_sound _ 8 2304 cert_4_chunk_9 s (by omega) (by omega)
                      · by_cases c10 : s < 2816
                        · exact checkTree_sound _ 8 2560 cert_4_chunk_10 s (by omega) (by omega)
                        · by_cases c11 : s < 3072
                          · exact checkTree_sound _ 8 2816 cert_4_chunk_11 s (by omega) (by omega)
                          · by_cases c12 : s < 3328
                            · exact checkTree_sound _ 8 3072 cert_4_chunk_12 s (by omega) (by omega)
                            · by_cases c13 : s < 3584
                              · exact checkTree_sound _ 8 3328 cert_4_chunk_13 s (by omega) (by omega)
                              · by_cases c14 : s < 3840
                                · exact checkTree_sound _ 8 3584 cert_4_chunk_14 s (by omega) (by omega)
                                · by_cases c15 : s < 4096
                                  · exact checkTree_sound _ 8 3840 cert_4_chunk_15 s (by omega) (by omega)
                                  · by_cases c16 : s < 4352
                                    · exact checkTree_sound _ 8 4096 cert_4_chunk_16 s (by omega) (by omega)
                                    · by_cases c17 : s < 4608
                                      · exact checkTree_sound _ 8 4352 cert_4_chunk_17 s (by omega) (by omega)
                                      · by_cases c18 : s < 4864
                                        · exact checkTree_sound _ 8 4608 cert_4_chunk_18 s (by omega) (by omega)
                                        · exact checkTree_sound _ 8 4864 cert_4_chunk_19 s (by omega) (by omega)
  unfold rowCheck4 at h
  have hble5000 : Nat.ble 5000 s = false := by
    cases h5 : Nat.ble 5000 s
    · rfl
    · have := Nat.ble_eq.mp h5; omega
  rwa [hble5000, Bool.false_or] at h

theorem markov_t1_4 (k : ℕ) (β : ℝ) :
    ∑ a ∈ Finset.range (10 ^ k), F10 4 k (β + (a : ℝ) / ((10 ^ k : ℕ) : ℝ)) ^ (1 : ℝ) ≤
      ((24999992 : ℝ) / (17561600 : ℝ)) * ((22420700000 : ℝ) / (S10 : ℝ)) ^ k := by
  refine markov_symm_cert (a₀ := 4) (J := 4) (by omega)
    (W_nat := wUpperCheb 7 6 5 4 4 4 3 2 1 100000 120 tree1)
    (v_nat := fun s => pwlinTreeEval vKnots_4_t1 25 s)
    (lam_nat := 22420700000) (v_min_nat := 17561600) (v_max_nat := 24999992) (t := 1)
    (by omega) (by norm_num) ?_ ?_ ?_ k β
  · intro s hs
    exact (vKnots_4_bounds_sound s hs).1
  · intro m _ θ hlo hhi
    have hw := wUpperCheb_ge (a₀ := 4) (c1 := 7) (c2 := 6) (c3 := 5)
      (c4 := 4) (c5 := 4) (c6 := 4) (c7 := 3) (c8 := 2) (c9 := 1)
      (M := 100000) (sec_err := 120) (p_num := 1) (p_den := 2) (tr := tree1)
      (by decide) (by omega) (by norm_num [S10]) (by omega) (by omega) tree1_valid
      hc_eq_4 (by decide) (by decide) m hlo hhi
    rw [show (2 : ℝ) * (((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) = 1 by norm_num] at hw; exact hw
  · intro s hs
    exact (checkBothRow_sound 7 6 5 4 4 4 3 2 1 10000 1000 100000 120 25 22420700000 13686150000
      tree1 tree2 vKnots_4_t1 vKnots_4_t2 s (cert_4_all s hs)).1

theorem markov_t2_4 (k : ℕ) (β : ℝ) :
    ∑ a ∈ Finset.range (10 ^ k), F10 4 k (β + (a : ℝ) / ((10 ^ k : ℕ) : ℝ)) ^ ((235 : ℝ) / 154) ≤
      ((24999994 : ℝ) / (19215000 : ℝ)) * ((13686150000 : ℝ) / (S10 : ℝ)) ^ k := by
  refine markov_symm_cert (a₀ := 4) (J := 4) (by omega)
    (W_nat := wUpperCheb 7 6 5 4 4 4 3 2 1 100000 120 tree2)
    (v_nat := fun s => pwlinTreeEval vKnots_4_t2 25 s)
    (lam_nat := 13686150000) (v_min_nat := 19215000) (v_max_nat := 24999994) (t := (235 : ℝ) / 154)
    (by omega) (by norm_num) ?_ ?_ ?_ k β
  · intro s hs
    exact (vKnots_4_bounds_sound s hs).2
  · intro m _ θ hlo hhi
    have hw := wUpperCheb_ge (a₀ := 4) (c1 := 7) (c2 := 6) (c3 := 5)
      (c4 := 4) (c5 := 4) (c6 := 4) (c7 := 3) (c8 := 2) (c9 := 1)
      (M := 100000) (sec_err := 120) (p_num := 235) (p_den := 308) (tr := tree2)
      (by decide) (by omega) (by norm_num [S10]) (by omega) (by omega) tree2_valid
      hc_eq_4 (by decide) (by decide) m hlo hhi
    rw [show (2 : ℝ) * (((235 : ℕ) : ℝ) / ((308 : ℕ) : ℝ)) = (235 : ℝ) / 154 by norm_num] at hw; exact hw
  · intro s hs
    exact (checkBothRow_sound 7 6 5 4 4 4 3 2 1 10000 1000 100000 120 25 22420700000 13686150000
      tree1 tree2 vKnots_4_t1 vKnots_4_t2 s (cert_4_all s hs)).2

end Cert4

section UnifiedMoments

private lemma sq_step {r : ℝ} {n n₂ : ℕ} {m₁ m₂ : ℝ} {e₁ e₂ : ℕ}
    (hr : 0 ≤ r) (hn : 2 * n = n₂)
    (h1 : r ^ n ≤ m₁ / (10 : ℝ) ^ 7 * (10 : ℝ) ^ e₁)
    (hm : m₁ ^ 2 ≤ m₂ * (10 : ℝ) ^ 7 * (10 : ℝ) ^ (e₂ - 2 * e₁))
    (he : 2 * e₁ ≤ e₂) :
    r ^ n₂ ≤ m₂ / (10 : ℝ) ^ 7 * (10 : ℝ) ^ e₂ := by
  rw [← hn]
  have hsq : r ^ (2 * n) = (r ^ n) ^ 2 := by rw [mul_comm, pow_mul]
  rw [hsq]
  calc (r ^ n) ^ 2 ≤ (m₁ / (10 : ℝ) ^ 7 * (10 : ℝ) ^ e₁) ^ 2 :=
        pow_le_pow_left₀ (pow_nonneg hr n) h1 2
    _ = m₁ ^ 2 / (10 : ℝ) ^ 14 * (10 : ℝ) ^ (2 * e₁) := by
        rw [mul_pow, div_pow, ← pow_mul, ← pow_mul]; ring
    _ ≤ (m₂ * (10 : ℝ) ^ 7 * (10 : ℝ) ^ (e₂ - 2 * e₁)) / (10 : ℝ) ^ 14 * (10 : ℝ) ^ (2 * e₁) := by
        gcongr
    _ = m₂ / (10 : ℝ) ^ 7 * ((10 : ℝ) ^ (e₂ - 2 * e₁) * (10 : ℝ) ^ (2 * e₁)) := by ring
    _ = m₂ / (10 : ℝ) ^ 7 * (10 : ℝ) ^ e₂ := by
        rw [← pow_add, Nat.sub_add_cancel he]

private lemma lam1_le_ten_rpow :
    (22420700000 : ℝ) / (S10 : ℝ) ≤ (10 : ℝ) ^ ((27 : ℝ) / 77) := by
  set r : ℝ := (22420700000 : ℝ) / (S10 : ℝ)
  have hr : 0 ≤ r := by dsimp [r]; norm_num [S10]
  have h0 : r ^ 1 ≤ (22420700 : ℝ) / (10 : ℝ) ^ 7 * (10 : ℝ) ^ 0 := by dsimp [r]; norm_num [S10]
  have h1 : r ^ 2 ≤ (50268779 : ℝ) / (10 : ℝ) ^ 7 * (10 : ℝ) ^ 0 :=
    sq_step hr (by norm_num) h0 (by norm_num) (by omega)
  have h2 : r ^ 4 ≤ (25269502 : ℝ) / (10 : ℝ) ^ 7 * (10 : ℝ) ^ 1 :=
    sq_step hr (by norm_num) h1 (by norm_num) (by omega)
  have h3 : r ^ 8 ≤ (63854774 : ℝ) / (10 : ℝ) ^ 7 * (10 : ℝ) ^ 2 :=
    sq_step hr (by norm_num) h2 (by norm_num) (by omega)
  have h4 : r ^ 16 ≤ (40774322 : ℝ) / (10 : ℝ) ^ 7 * (10 : ℝ) ^ 5 :=
    sq_step hr (by norm_num) h3 (by norm_num) (by omega)
  have h5 : r ^ 32 ≤ (16625454 : ℝ) / (10 : ℝ) ^ 7 * (10 : ℝ) ^ 11 :=
    sq_step hr (by norm_num) h4 (by norm_num) (by omega)
  have h6 : r ^ 64 ≤ (27640573 : ℝ) / (10 : ℝ) ^ 7 * (10 : ℝ) ^ 22 :=
    sq_step hr (by norm_num) h5 (by norm_num) (by omega)
  have hpow : r ^ (77 : ℕ) ≤ ((10 : ℝ) ^ ((27 : ℝ) / 77)) ^ (77 : ℕ) := by
    rw [← Real.rpow_natCast ((10 : ℝ) ^ ((27 : ℝ) / 77)) 77,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10)]
    have hdiv : (27 : ℝ) / 77 * (77 : ℕ) = (27 : ℝ) := by norm_num
    rw [hdiv, show (10 : ℝ) ^ (27 : ℝ) = (10 : ℝ) ^ (27 : ℕ) by norm_cast]
    have hsplit : r ^ (77 : ℕ) = r ^ 64 * r ^ 8 * r ^ 4 * r ^ 1 := by
      have heq : (77 : ℕ) = ((64 + 8) + 4) + 1 := by norm_num
      rw [heq, pow_add, pow_add, pow_add]
    rw [hsplit]
    have hmul : r ^ 64 * r ^ 8 * r ^ 4 * r ^ 1 ≤
        ((27640573 : ℝ) / (10 : ℝ) ^ 7 * (10 : ℝ) ^ 22) *
        ((63854774 : ℝ) / (10 : ℝ) ^ 7 * (10 : ℝ) ^ 2) *
        ((25269502 : ℝ) / (10 : ℝ) ^ 7 * (10 : ℝ) ^ 1) *
        ((22420700 : ℝ) / (10 : ℝ) ^ 7 * (10 : ℝ) ^ 0) := by
      gcongr
    refine hmul.trans ?_
    have hcoeff :
        (27640573 : ℝ) * 63854774 * 25269502 * 22420700 / (10 : ℝ) ^ 28 ≤ (10 : ℝ) ^ 2 := by
      norm_num
    have h10_25 : (10 : ℝ) ^ 22 * (10 : ℝ) ^ 2 * (10 : ℝ) ^ 1 * (10 : ℝ) ^ 0 = (10 : ℝ) ^ 25 := by
      have heq : ((22 + 2) + 1) + 0 = (25 : ℕ) := by norm_num
      rw [← pow_add, ← pow_add, ← pow_add, heq]
    have h10_27 : (10 : ℝ) ^ 2 * (10 : ℝ) ^ 25 = (10 : ℝ) ^ (27 : ℕ) := by
      have heq : 2 + 25 = (27 : ℕ) := by norm_num
      rw [← pow_add, heq]
    calc ((27640573 : ℝ) / (10 : ℝ) ^ 7 * (10 : ℝ) ^ 22) *
          ((63854774 : ℝ) / (10 : ℝ) ^ 7 * (10 : ℝ) ^ 2) *
          ((25269502 : ℝ) / (10 : ℝ) ^ 7 * (10 : ℝ) ^ 1) *
          ((22420700 : ℝ) / (10 : ℝ) ^ 7 * (10 : ℝ) ^ 0)
        = ((27640573 : ℝ) * 63854774 * 25269502 * 22420700 / (10 : ℝ) ^ 28) *
            ((10 : ℝ) ^ 22 * (10 : ℝ) ^ 2 * (10 : ℝ) ^ 1 * (10 : ℝ) ^ 0) := by
          ring
      _ = ((27640573 : ℝ) * 63854774 * 25269502 * 22420700 / (10 : ℝ) ^ 28) *
            (10 : ℝ) ^ 25 := by
          rw [h10_25]
      _ ≤ (10 : ℝ) ^ 2 * (10 : ℝ) ^ 25 := mul_le_mul_of_nonneg_right hcoeff (by positivity)
      _ = (10 : ℝ) ^ (27 : ℕ) := h10_27
  exact le_of_pow_le_pow_left₀ (by norm_num : 77 ≠ 0) (by positivity) hpow

private lemma lam2_le_ten_rpow :
    (13686150000 : ℝ) / (S10 : ℝ) ≤ (10 : ℝ) ^ ((228 : ℝ) / 1673) := by
  set r : ℝ := (13686150000 : ℝ) / (S10 : ℝ)
  have hr : 0 ≤ r := by dsimp [r]; norm_num [S10]
  have h0 : r ^ 1 ≤ (13686150 : ℝ) / (10 : ℝ) ^ 7 * (10 : ℝ) ^ 0 := by dsimp [r]; norm_num [S10]
  have h1 : r ^ 2 ≤ (18731071 : ℝ) / (10 : ℝ) ^ 7 * (10 : ℝ) ^ 0 :=
    sq_step hr (by norm_num) h0 (by norm_num) (by omega)
  have h2 : r ^ 4 ≤ (35085303 : ℝ) / (10 : ℝ) ^ 7 * (10 : ℝ) ^ 0 :=
    sq_step hr (by norm_num) h1 (by norm_num) (by omega)
  have h3 : r ^ 8 ≤ (12309785 : ℝ) / (10 : ℝ) ^ 7 * (10 : ℝ) ^ 1 :=
    sq_step hr (by norm_num) h2 (by norm_num) (by omega)
  have h4 : r ^ 16 ≤ (15153081 : ℝ) / (10 : ℝ) ^ 7 * (10 : ℝ) ^ 2 :=
    sq_step hr (by norm_num) h3 (by norm_num) (by omega)
  have h5 : r ^ 32 ≤ (22961587 : ℝ) / (10 : ℝ) ^ 7 * (10 : ℝ) ^ 4 :=
    sq_step hr (by norm_num) h4 (by norm_num) (by omega)
  have h6 : r ^ 64 ≤ (52723448 : ℝ) / (10 : ℝ) ^ 7 * (10 : ℝ) ^ 8 :=
    sq_step hr (by norm_num) h5 (by norm_num) (by omega)
  have h7 : r ^ 128 ≤ (27797620 : ℝ) / (10 : ℝ) ^ 7 * (10 : ℝ) ^ 17 :=
    sq_step hr (by norm_num) h6 (by norm_num) (by omega)
  have h8 : r ^ 256 ≤ (77270768 : ℝ) / (10 : ℝ) ^ 7 * (10 : ℝ) ^ 34 :=
    sq_step hr (by norm_num) h7 (by norm_num) (by omega)
  have h9 : r ^ 512 ≤ (59707716 : ℝ) / (10 : ℝ) ^ 7 * (10 : ℝ) ^ 69 :=
    sq_step hr (by norm_num) h8 (by norm_num) (by omega)
  have h10 : r ^ 1024 ≤ (35650114 : ℝ) / (10 : ℝ) ^ 7 * (10 : ℝ) ^ 139 :=
    sq_step hr (by norm_num) h9 (by norm_num) (by omega)
  have hpow : r ^ (1673 : ℕ) ≤ ((10 : ℝ) ^ ((228 : ℝ) / 1673)) ^ (1673 : ℕ) := by
    rw [← Real.rpow_natCast ((10 : ℝ) ^ ((228 : ℝ) / 1673)) 1673,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10)]
    have hdiv : (228 : ℝ) / 1673 * (1673 : ℕ) = (228 : ℝ) := by norm_num
    rw [hdiv, show (10 : ℝ) ^ (228 : ℝ) = (10 : ℝ) ^ (228 : ℕ) by norm_cast]
    have hsplit : r ^ (1673 : ℕ) = r ^ 1024 * r ^ 512 * r ^ 128 * r ^ 8 * r ^ 1 := by
      have heq : (1673 : ℕ) = (((1024 + 512) + 128) + 8) + 1 := by norm_num
      rw [heq, pow_add, pow_add, pow_add, pow_add]
    rw [hsplit]
    have hmul : r ^ 1024 * r ^ 512 * r ^ 128 * r ^ 8 * r ^ 1 ≤
        ((35650114 : ℝ) / (10 : ℝ) ^ 7 * (10 : ℝ) ^ 139) *
        ((59707716 : ℝ) / (10 : ℝ) ^ 7 * (10 : ℝ) ^ 69) *
        ((27797620 : ℝ) / (10 : ℝ) ^ 7 * (10 : ℝ) ^ 17) *
        ((12309785 : ℝ) / (10 : ℝ) ^ 7 * (10 : ℝ) ^ 1) *
        ((13686150 : ℝ) / (10 : ℝ) ^ 7 * (10 : ℝ) ^ 0) := by
      gcongr
    refine hmul.trans ?_
    have hcoeff :
        (35650114 : ℝ) * 59707716 * 27797620 * 12309785 * 13686150 / (10 : ℝ) ^ 35 ≤ (10 : ℝ) ^ 2 := by
      norm_num
    have h10_226 : (10 : ℝ) ^ 139 * (10 : ℝ) ^ 69 * (10 : ℝ) ^ 17 * (10 : ℝ) ^ 1 * (10 : ℝ) ^ 0 =
        (10 : ℝ) ^ 226 := by
      have heq : (((139 + 69) + 17) + 1) + 0 = (226 : ℕ) := by norm_num
      rw [← pow_add, ← pow_add, ← pow_add, ← pow_add, heq]
    have h10_228 : (10 : ℝ) ^ 2 * (10 : ℝ) ^ 226 = (10 : ℝ) ^ (228 : ℕ) := by
      have heq : 2 + 226 = (228 : ℕ) := by norm_num
      rw [← pow_add, heq]
    calc ((35650114 : ℝ) / (10 : ℝ) ^ 7 * (10 : ℝ) ^ 139) *
          ((59707716 : ℝ) / (10 : ℝ) ^ 7 * (10 : ℝ) ^ 69) *
          ((27797620 : ℝ) / (10 : ℝ) ^ 7 * (10 : ℝ) ^ 17) *
          ((12309785 : ℝ) / (10 : ℝ) ^ 7 * (10 : ℝ) ^ 1) *
          ((13686150 : ℝ) / (10 : ℝ) ^ 7 * (10 : ℝ) ^ 0)
        = ((35650114 : ℝ) * 59707716 * 27797620 * 12309785 * 13686150 / (10 : ℝ) ^ 35) *
            ((10 : ℝ) ^ 139 * (10 : ℝ) ^ 69 * (10 : ℝ) ^ 17 * (10 : ℝ) ^ 1 * (10 : ℝ) ^ 0) := by
          ring
      _ = ((35650114 : ℝ) * 59707716 * 27797620 * 12309785 * 13686150 / (10 : ℝ) ^ 35) *
            (10 : ℝ) ^ 226 := by
          rw [h10_226]
      _ ≤ (10 : ℝ) ^ 2 * (10 : ℝ) ^ 226 := mul_le_mul_of_nonneg_right hcoeff (by positivity)
      _ = (10 : ℝ) ^ (228 : ℕ) := h10_228
  exact le_of_pow_le_pow_left₀ (by norm_num : 1673 ≠ 0) (by positivity) hpow

private lemma markov_t1_le5 (a₀ : ℕ) (ha₀ : a₀ < 5) (k : ℕ) (β : ℝ) :
    ∑ a ∈ Finset.range (10 ^ k), F10 a₀ k (β + (a : ℝ) / ((10 ^ k : ℕ) : ℝ)) ^ (1 : ℝ) ≤
      2 * ((22420700000 : ℝ) / (S10 : ℝ)) ^ k := by
  have hpow_nn : (0 : ℝ) ≤ ((22420700000 : ℝ) / (S10 : ℝ)) ^ k := by positivity
  interval_cases a₀
  · exact (markov_t1_0 k β).trans (mul_le_mul_of_nonneg_right (by norm_num) hpow_nn)
  · exact (markov_t1_1 k β).trans (mul_le_mul_of_nonneg_right (by norm_num) hpow_nn)
  · exact (markov_t1_2 k β).trans (mul_le_mul_of_nonneg_right (by norm_num) hpow_nn)
  · exact (markov_t1_3 k β).trans (mul_le_mul_of_nonneg_right (by norm_num) hpow_nn)
  · exact (markov_t1_4 k β).trans (mul_le_mul_of_nonneg_right (by norm_num) hpow_nn)

private lemma markov_t2_le5 (a₀ : ℕ) (ha₀ : a₀ < 5) (k : ℕ) (β : ℝ) :
    ∑ a ∈ Finset.range (10 ^ k), F10 a₀ k (β + (a : ℝ) / ((10 ^ k : ℕ) : ℝ)) ^ ((235 : ℝ) / 154) ≤
      2 * ((13686150000 : ℝ) / (S10 : ℝ)) ^ k := by
  have hpow_nn : (0 : ℝ) ≤ ((13686150000 : ℝ) / (S10 : ℝ)) ^ k := by positivity
  interval_cases a₀
  · exact (markov_t2_0 k β).trans (mul_le_mul_of_nonneg_right (by norm_num) hpow_nn)
  · exact (markov_t2_1 k β).trans (mul_le_mul_of_nonneg_right (by norm_num) hpow_nn)
  · exact (markov_t2_2 k β).trans (mul_le_mul_of_nonneg_right (by norm_num) hpow_nn)
  · exact (markov_t2_3 k β).trans (mul_le_mul_of_nonneg_right (by norm_num) hpow_nn)
  · exact (markov_t2_4 k β).trans (mul_le_mul_of_nonneg_right (by norm_num) hpow_nn)

/-- Maynard (2019) Lemma 10.3 (L1 grid bound):
    For every decimal digit `a₀ < 10`, every `k : ℕ`, and every shift `β : ℝ`,
    `∑_{a < 10^k} F10 a₀ k (β + a / 10^k) ≤ 2 * (10^k)^(27/77)`. -/
theorem l1_bound_F10_grid (a₀ : ℕ) (ha₀ : a₀ < 10) (k : ℕ) (β : ℝ) :
    ∑ a ∈ Finset.range (10 ^ k), F10 a₀ k (β + (a : ℝ) / ((10 ^ k : ℕ) : ℝ)) ≤
      2 * ((10 ^ k : ℕ) : ℝ) ^ ((27 : ℝ) / 77) := by
  have hbase : ∑ a ∈ Finset.range (10 ^ k),
      F10 a₀ k (β + (a : ℝ) / ((10 ^ k : ℕ) : ℝ)) ^ (1 : ℝ) ≤
      2 * ((22420700000 : ℝ) / (S10 : ℝ)) ^ k := by
    by_cases h5 : a₀ < 5
    · exact markov_t1_le5 a₀ h5 k β
    · have hsym : ∑ a ∈ Finset.range (10 ^ k),
          F10 a₀ k (β + (a : ℝ) / ((10 ^ k : ℕ) : ℝ)) ^ (1 : ℝ) =
          ∑ a ∈ Finset.range (10 ^ k),
          F10 (9 - a₀) k (β + (a : ℝ) / ((10 ^ k : ℕ) : ℝ)) ^ (1 : ℝ) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [F10_symm_digit ha₀ k]
      rw [hsym]
      exact markov_t1_le5 (9 - a₀) (by omega) k β
  have hrpow1 : ∀ a ∈ Finset.range (10 ^ k),
      F10 a₀ k (β + (a : ℝ) / ((10 ^ k : ℕ) : ℝ)) ^ (1 : ℝ) =
      F10 a₀ k (β + (a : ℝ) / ((10 ^ k : ℕ) : ℝ)) := fun a _ => Real.rpow_one _
  rw [Finset.sum_congr rfl hrpow1] at hbase
  refine hbase.trans ?_
  have h10k : (((10 ^ k : ℕ) : ℝ)) ^ ((27 : ℝ) / 77) = ((10 : ℝ) ^ ((27 : ℝ) / 77)) ^ k := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (10 : ℝ) k,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10),
        mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10), Real.rpow_natCast]
  rw [h10k]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by norm_num [S10]) lam1_le_ten_rpow k) (by norm_num)

/-- Maynard (2019) Lemma 10.4 (`235/154`-th moment grid bound):
    For every decimal digit `a₀ < 10`, every `k : ℕ`, and every shift `β : ℝ`,
    `∑_{a < 10^k} F10 a₀ k (β + a / 10^k)^(235/154) ≤ 2 * (10^k)^(228/1673)`. -/
theorem moment_235_154_bound_F10 (a₀ : ℕ) (ha₀ : a₀ < 10) (k : ℕ) (β : ℝ) :
    ∑ a ∈ Finset.range (10 ^ k),
      F10 a₀ k (β + (a : ℝ) / ((10 ^ k : ℕ) : ℝ)) ^ ((235 : ℝ) / 154) ≤
      2 * ((10 ^ k : ℕ) : ℝ) ^ ((228 : ℝ) / 1673) := by
  have hbase : ∑ a ∈ Finset.range (10 ^ k),
      F10 a₀ k (β + (a : ℝ) / ((10 ^ k : ℕ) : ℝ)) ^ ((235 : ℝ) / 154) ≤
      2 * ((13686150000 : ℝ) / (S10 : ℝ)) ^ k := by
    by_cases h5 : a₀ < 5
    · exact markov_t2_le5 a₀ h5 k β
    · have hsym : ∑ a ∈ Finset.range (10 ^ k),
          F10 a₀ k (β + (a : ℝ) / ((10 ^ k : ℕ) : ℝ)) ^ ((235 : ℝ) / 154) =
          ∑ a ∈ Finset.range (10 ^ k),
          F10 (9 - a₀) k (β + (a : ℝ) / ((10 ^ k : ℕ) : ℝ)) ^ ((235 : ℝ) / 154) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [F10_symm_digit ha₀ k]
      rw [hsym]
      exact markov_t2_le5 (9 - a₀) (by omega) k β
  refine hbase.trans ?_
  have h10k : (((10 ^ k : ℕ) : ℝ)) ^ ((228 : ℝ) / 1673) = ((10 : ℝ) ^ ((228 : ℝ) / 1673)) ^ k := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (10 : ℝ) k,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10),
        mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10), Real.rpow_natCast]
  rw [h10k]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by norm_num [S10]) lam2_le_ten_rpow k) (by norm_num)

/-- Corollary for Proposition 9.2 (Generic minor arcs):
    `∑_{a < 10^k} F10 a₀ k (β + a / 10^k)^(235/154) ≤ 2 * (10^k)^(1679/12320)`. -/
theorem moment_235_154_bound_F10_prop92 (a₀ : ℕ) (ha₀ : a₀ < 10) (k : ℕ) (β : ℝ) :
    ∑ a ∈ Finset.range (10 ^ k),
      F10 a₀ k (β + (a : ℝ) / ((10 ^ k : ℕ) : ℝ)) ^ ((235 : ℝ) / 154) ≤
      2 * ((10 ^ k : ℕ) : ℝ) ^ ((1679 : ℝ) / 12320) := by
  refine (moment_235_154_bound_F10 a₀ ha₀ k β).trans ?_
  have h1 : (1 : ℝ) ≤ ((10 ^ k : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow k 10 (by omega)
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)) (by norm_num)

end UnifiedMoments

end Maynard2019PrimesMissingDecimalDigit
