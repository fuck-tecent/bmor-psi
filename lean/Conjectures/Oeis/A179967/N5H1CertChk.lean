import Conjectures.Oeis.A179967.N5H1CertData1
import Conjectures.Oeis.A179967.N5H1CertData2

noncomputable section

namespace A179967N5H1Cert

open A179967BSTCore


theorem chk_s0_T0 : BST.checkSortedSum false 0 false 0 T0 = (true, 1) := by decide +kernel
theorem s0 : BST.checkSortedSum false 0 false 0 T0 = (true, 1) := chk_s0_T0

theorem chk_s1_T1 : BST.checkSortedSum false 0 false 0 T1 = (true, 3) := by decide +kernel
theorem s1 : BST.checkSortedSum false 0 false 0 T1 = (true, 3) := chk_s1_T1

theorem chk_s2_T2 : BST.checkSortedSum false 0 false 0 T2 = (true, 17) := by decide +kernel
theorem s2 : BST.checkSortedSum false 0 false 0 T2 = (true, 17) := chk_s2_T2

theorem chk_s3_T3 : BST.checkSortedSum false 0 false 0 T3 = (true, 67) := by decide +kernel
theorem s3 : BST.checkSortedSum false 0 false 0 T3 = (true, 67) := chk_s3_T3

theorem chk_s4_T4 : BST.checkSortedSum false 0 false 0 T4 = (true, 599) := by decide +kernel
theorem s4 : BST.checkSortedSum false 0 false 0 T4 = (true, 599) := chk_s4_T4

theorem chk_s5_T5 : BST.checkSortedSum false 0 false 0 T5 = (true, 2725) := by decide +kernel
theorem s5 : BST.checkSortedSum false 0 false 0 T5 = (true, 2725) := chk_s5_T5

theorem chk_s6_T6L : BST.checkSortedSum false 0 true 2621449 T6L = (true, 16852) := by decide +kernel
theorem chk_s6_T6R : BST.checkSortedSum true 2621449 false 0 T6R = (true, 18053) := by decide +kernel
theorem chk_s6_T6 : BST.checkSortedSum false 0 false 0 T6 = (true, 34945) := BST.checkSortedSum_node (by decide +kernel) chk_s6_T6L chk_s6_T6R (by decide +kernel)
theorem s6 : BST.checkSortedSum false 0 false 0 T6 = (true, 34945) := chk_s6_T6

theorem chk_s7_T7LL : BST.checkSortedSum false 0 true 266753 T7LL = (true, 50747) := by decide +kernel
theorem chk_s7_T7LR : BST.checkSortedSum true 266753 true 2359313 T7LR = (true, 45565) := by decide +kernel
theorem chk_s7_T7L : BST.checkSortedSum false 0 true 2359313 T7L = (true, 98379) := BST.checkSortedSum_node (by decide +kernel) chk_s7_T7LL chk_s7_T7LR (by decide +kernel)
theorem chk_s7_T7RL : BST.checkSortedSum true 2359313 true 17043970 T7RL = (true, 49418) := by decide +kernel
theorem chk_s7_T7RR : BST.checkSortedSum true 17043970 false 0 T7RR = (true, 27834) := by decide +kernel
theorem chk_s7_T7R : BST.checkSortedSum true 2359313 false 0 T7R = (true, 78204) := BST.checkSortedSum_node (by decide +kernel) chk_s7_T7RL chk_s7_T7RR (by decide +kernel)
theorem chk_s7_T7 : BST.checkSortedSum false 0 false 0 T7 = (true, 176683) := BST.checkSortedSum_node (by decide +kernel) chk_s7_T7L chk_s7_T7R (by decide +kernel)
theorem s7 : BST.checkSortedSum false 0 false 0 T7 = (true, 176683) := chk_s7_T7

theorem chk_s8_T8LLL : BST.checkSortedSum false 0 true 41089 T8LLL = (true, 384722) := by decide +kernel
theorem chk_s8_T8LLR : BST.checkSortedSum true 41089 true 360515 T8LLR = (true, 448823) := by decide +kernel
theorem chk_s8_T8LL : BST.checkSortedSum false 0 true 360515 T8LL = (true, 836080) := BST.checkSortedSum_node (by decide +kernel) chk_s8_T8LLL chk_s8_T8LLR (by decide +kernel)
theorem chk_s8_T8LRL : BST.checkSortedSum true 360515 true 2101378 T8LRL = (true, 282563) := by decide +kernel
theorem chk_s8_T8LRR : BST.checkSortedSum true 2101378 true 4227075 T8LRR = (true, 458853) := by decide +kernel
theorem chk_s8_T8LR : BST.checkSortedSum true 360515 true 4227075 T8LR = (true, 759034) := BST.checkSortedSum_node (by decide +kernel) chk_s8_T8LRL chk_s8_T8LRR (by decide +kernel)
theorem chk_s8_T8L : BST.checkSortedSum false 0 true 4227075 T8L = (true, 1595314) := BST.checkSortedSum_node (by decide +kernel) chk_s8_T8LL chk_s8_T8LR (by decide +kernel)
theorem chk_s8_T8RLL : BST.checkSortedSum true 4227075 true 16842827 T8RLL = (true, 527676) := by decide +kernel
theorem chk_s8_T8RLR : BST.checkSortedSum true 16842827 true 18878602 T8RLR = (true, 472798) := by decide +kernel
theorem chk_s8_T8RL : BST.checkSortedSum true 4227075 true 18878602 T8RL = (true, 1000813) := BST.checkSortedSum_node (by decide +kernel) chk_s8_T8RLL chk_s8_T8RLR (by decide +kernel)
theorem chk_s8_T8RRL : BST.checkSortedSum true 18878602 true 33591307 T8RRL = (true, 324393) := by decide +kernel
theorem chk_s8_T8RRR : BST.checkSortedSum true 33591307 false 0 T8RRR = (true, 111616) := by decide +kernel
theorem chk_s8_T8RR : BST.checkSortedSum true 18878602 false 0 T8RR = (true, 439126) := BST.checkSortedSum_node (by decide +kernel) chk_s8_T8RRL chk_s8_T8RRR (by decide +kernel)
theorem chk_s8_T8R : BST.checkSortedSum true 4227075 false 0 T8R = (true, 1441051) := BST.checkSortedSum_node (by decide +kernel) chk_s8_T8RL chk_s8_T8RR (by decide +kernel)
theorem chk_s8_T8 : BST.checkSortedSum false 0 false 0 T8 = (true, 3041756) := BST.checkSortedSum_node (by decide +kernel) chk_s8_T8L chk_s8_T8R (by decide +kernel)
theorem s8 : BST.checkSortedSum false 0 false 0 T8 = (true, 3041756) := chk_s8_T8

theorem chk_s9_T9LLL : BST.checkSortedSum false 0 true 36874 T9LLL = (true, 2110867) := by decide +kernel
theorem chk_s9_T9LLR : BST.checkSortedSum true 36874 true 278656 T9LLR = (true, 2685866) := by decide +kernel
theorem chk_s9_T9LL : BST.checkSortedSum false 0 true 278656 T9LL = (true, 4939457) := BST.checkSortedSum_node (by decide +kernel) chk_s9_T9LLL chk_s9_T9LLR (by decide +kernel)
theorem chk_s9_T9LRL : BST.checkSortedSum true 278656 true 799232 T9LRL = (true, 1612468) := by decide +kernel
theorem chk_s9_T9LRR : BST.checkSortedSum true 799232 true 2367490 T9LRR = (true, 2832242) := by decide +kernel
theorem chk_s9_T9LR : BST.checkSortedSum true 278656 true 2367490 T9LR = (true, 4444830) := BST.checkSortedSum_node (by decide +kernel) chk_s9_T9LRL chk_s9_T9LRR (by decide +kernel)
theorem chk_s9_T9L : BST.checkSortedSum false 0 true 2367490 T9L = (true, 9384362) := BST.checkSortedSum_node (by decide +kernel) chk_s9_T9LL chk_s9_T9LR (by decide +kernel)
theorem chk_s9_T9RLL : BST.checkSortedSum true 2367490 true 6324228 T9RLL = (true, 1450295) := by decide +kernel
theorem chk_s9_T9RLR : BST.checkSortedSum true 6324228 true 17047619 T9RLR = (true, 2733335) := by decide +kernel
theorem chk_s9_T9RL : BST.checkSortedSum true 2367490 true 17047619 T9RL = (true, 4185114) := BST.checkSortedSum_node (by decide +kernel) chk_s9_T9RLL chk_s9_T9RLR (by decide +kernel)
theorem chk_s9_T9RRL : BST.checkSortedSum true 17047619 true 19144771 T9RRL = (true, 1920701) := by decide +kernel
theorem chk_s9_T9RRR : BST.checkSortedSum true 19144771 false 0 T9RRR = (true, 765650) := by decide +kernel
theorem chk_s9_T9RR : BST.checkSortedSum true 17047619 false 0 T9RR = (true, 2709599) := BST.checkSortedSum_node (by decide +kernel) chk_s9_T9RRL chk_s9_T9RRR (by decide +kernel)
theorem chk_s9_T9R : BST.checkSortedSum true 2367490 false 0 T9R = (true, 6934195) := BST.checkSortedSum_node (by decide +kernel) chk_s9_T9RL chk_s9_T9RR (by decide +kernel)
theorem chk_s9_T9 : BST.checkSortedSum false 0 false 0 T9 = (true, 16466260) := BST.checkSortedSum_node (by decide +kernel) chk_s9_T9L chk_s9_T9R (by decide +kernel)
theorem s9 : BST.checkSortedSum false 0 false 0 T9 = (true, 16466260) := chk_s9_T9

theorem chk_s10_T10LLLL : BST.checkSortedSum false 0 true 8400 T10LLLL = (true, 20757183) := by decide +kernel
theorem chk_s10_T10LLLR : BST.checkSortedSum true 8400 true 66115 T10LLLR = (true, 24469429) := by decide +kernel
theorem chk_s10_T10LLL : BST.checkSortedSum false 0 true 66115 T10LLL = (true, 45227272) := BST.checkSortedSum_node (by decide +kernel) chk_s10_T10LLLL chk_s10_T10LLLR (by decide +kernel)
theorem chk_s10_T10LLRL : BST.checkSortedSum true 66115 true 271424 T10LLRL = (true, 27059685) := by decide +kernel
theorem chk_s10_T10LLRR : BST.checkSortedSum true 271424 true 524313 T10LLRR = (true, 24245477) := by decide +kernel
theorem chk_s10_T10LLR : BST.checkSortedSum true 66115 true 524313 T10LLR = (true, 51309404) := BST.checkSortedSum_node (by decide +kernel) chk_s10_T10LLRL chk_s10_T10LLRR (by decide +kernel)
theorem chk_s10_T10LL : BST.checkSortedSum false 0 true 524313 T10LL = (true, 96707718) := BST.checkSortedSum_node (by decide +kernel) chk_s10_T10LLL chk_s10_T10LLR (by decide +kernel)
theorem chk_s10_T10LRLL : BST.checkSortedSum true 524313 true 569345 T10LRLL = (true, 13495079) := by decide +kernel
theorem chk_s10_T10LRLR : BST.checkSortedSum true 569345 true 2097802 T10LRLR = (true, 6208640) := by decide +kernel
theorem chk_s10_T10LRL : BST.checkSortedSum true 524313 true 2097802 T10LRL = (true, 19730418) := BST.checkSortedSum_node (by decide +kernel) chk_s10_T10LRLL chk_s10_T10LRLR (by decide +kernel)
theorem chk_s10_T10LRRL : BST.checkSortedSum true 2097802 true 2359385 T10LRRL = (true, 35061474) := by decide +kernel
theorem chk_s10_T10LRRR : BST.checkSortedSum true 2359385 true 2626050 T10LRRR = (true, 30644229) := by decide +kernel
theorem chk_s10_T10LRR : BST.checkSortedSum true 2097802 true 2626050 T10LRR = (true, 65707495) := BST.checkSortedSum_node (by decide +kernel) chk_s10_T10LRRL chk_s10_T10LRRR (by decide +kernel)
theorem chk_s10_T10LR : BST.checkSortedSum true 524313 true 2626050 T10LR = (true, 85473439) := BST.checkSortedSum_node (by decide +kernel) chk_s10_T10LRL chk_s10_T10LRR (by decide +kernel)
theorem chk_s10_T10L : BST.checkSortedSum false 0 true 2626050 T10L = (true, 182183877) := BST.checkSortedSum_node (by decide +kernel) chk_s10_T10LL chk_s10_T10LR (by decide +kernel)
theorem chk_s10_T10RLLL : BST.checkSortedSum true 2626050 true 4457034 T10RLLL = (true, 14460753) := by decide +kernel
theorem chk_s10_T10RLLR : BST.checkSortedSum true 4457034 true 16782402 T10RLLR = (true, 17535701) := by decide +kernel
theorem chk_s10_T10RLL : BST.checkSortedSum true 2626050 true 16782402 T10RLL = (true, 32009138) := BST.checkSortedSum_node (by decide +kernel) chk_s10_T10RLLL chk_s10_T10RLLR (by decide +kernel)
theorem chk_s10_T10RLRL : BST.checkSortedSum true 16782402 true 17040394 T10RLRL = (true, 36912744) := by decide +kernel
theorem chk_s10_T10RLRR : BST.checkSortedSum true 17040394 true 17305611 T10RLRR = (true, 31387040) := by decide +kernel
theorem chk_s10_T10RLR : BST.checkSortedSum true 16782402 true 17305611 T10RLR = (true, 68314358) := BST.checkSortedSum_node (by decide +kernel) chk_s10_T10RLRL chk_s10_T10RLRR (by decide +kernel)
theorem chk_s10_T10RL : BST.checkSortedSum true 2626050 true 17305611 T10RL = (true, 100673180) := BST.checkSortedSum_node (by decide +kernel) chk_s10_T10RLL chk_s10_T10RLR (by decide +kernel)
theorem chk_s10_T10RRLL : BST.checkSortedSum true 17305611 true 18883202 T10RRLL = (true, 24252694) := by decide +kernel
theorem chk_s10_T10RRLR : BST.checkSortedSum true 18883202 true 20975748 T10RRLR = (true, 21591713) := by decide +kernel
theorem chk_s10_T10RRL : BST.checkSortedSum true 17305611 true 20975748 T10RRL = (true, 45976703) := BST.checkSortedSum_node (by decide +kernel) chk_s10_T10RRLL chk_s10_T10RRLR (by decide +kernel)
theorem chk_s10_T10RRRL : BST.checkSortedSum true 20975748 true 33821188 T10RRRL = (true, 12662026) := by decide +kernel
theorem chk_s10_T10RRRR : BST.checkSortedSum true 33821188 false 0 T10RRRR = (true, 8983638) := by decide +kernel
theorem chk_s10_T10RRR : BST.checkSortedSum true 20975748 false 0 T10RRR = (true, 21692937) := BST.checkSortedSum_node (by decide +kernel) chk_s10_T10RRRL chk_s10_T10RRRR (by decide +kernel)
theorem chk_s10_T10RR : BST.checkSortedSum true 17305611 false 0 T10RR = (true, 67699662) := BST.checkSortedSum_node (by decide +kernel) chk_s10_T10RRL chk_s10_T10RRR (by decide +kernel)
theorem chk_s10_T10R : BST.checkSortedSum true 2626050 false 0 T10R = (true, 168493563) := BST.checkSortedSum_node (by decide +kernel) chk_s10_T10RL chk_s10_T10RR (by decide +kernel)
theorem chk_s10_T10 : BST.checkSortedSum false 0 false 0 T10 = (true, 351283664) := BST.checkSortedSum_node (by decide +kernel) chk_s10_T10L chk_s10_T10R (by decide +kernel)
theorem s10 : BST.checkSortedSum false 0 false 0 T10 = (true, 351283664) := chk_s10_T10

theorem chk_s11_T11LLL : BST.checkSortedSum false 0 true 20544 T11LLL = (true, 197509868) := by decide +kernel
theorem chk_s11_T11LLR : BST.checkSortedSum true 20544 true 270353 T11LLR = (true, 253355825) := by decide +kernel
theorem chk_s11_T11LL : BST.checkSortedSum false 0 true 270353 T11LL = (true, 450865694) := BST.checkSortedSum_node (by decide +kernel) chk_s11_T11LLL chk_s11_T11LLR (by decide +kernel)
theorem chk_s11_T11LRL : BST.checkSortedSum true 270353 true 529921 T11LRL = (true, 227324859) := by decide +kernel
theorem chk_s11_T11LRR : BST.checkSortedSum true 529921 true 2102274 T11LRR = (true, 146707624) := by decide +kernel
theorem chk_s11_T11LR : BST.checkSortedSum true 270353 true 2102274 T11LR = (true, 374080739) := BST.checkSortedSum_node (by decide +kernel) chk_s11_T11LRL chk_s11_T11LRR (by decide +kernel)
theorem chk_s11_T11L : BST.checkSortedSum false 0 true 2102274 T11L = (true, 826360258) := BST.checkSortedSum_node (by decide +kernel) chk_s11_T11LL chk_s11_T11LR (by decide +kernel)
theorem chk_s11_T11RLL : BST.checkSortedSum true 2102274 true 2371657 T11RLL = (true, 312841367) := by decide +kernel
theorem chk_s11_T11RLR : BST.checkSortedSum true 2371657 true 16781324 T11RLR = (true, 126258328) := by decide +kernel
theorem chk_s11_T11RL : BST.checkSortedSum true 2102274 true 16781324 T11RL = (true, 439451073) := BST.checkSortedSum_node (by decide +kernel) chk_s11_T11RLL chk_s11_T11RLR (by decide +kernel)
theorem chk_s11_T11RRL : BST.checkSortedSum true 16781324 true 17052162 T11RRL = (true, 288711495) := by decide +kernel
theorem chk_s11_T11RRR : BST.checkSortedSum true 17052162 false 0 T11RRR = (true, 173779298) := by decide +kernel
theorem chk_s11_T11RR : BST.checkSortedSum true 16781324 false 0 T11RR = (true, 467127459) := BST.checkSortedSum_node (by decide +kernel) chk_s11_T11RRL chk_s11_T11RRR (by decide +kernel)
theorem chk_s11_T11R : BST.checkSortedSum true 2102274 false 0 T11R = (true, 908860275) := BST.checkSortedSum_node (by decide +kernel) chk_s11_T11RL chk_s11_T11RR (by decide +kernel)
theorem chk_s11_T11 : BST.checkSortedSum false 0 false 0 T11 = (true, 1739102740) := BST.checkSortedSum_node (by decide +kernel) chk_s11_T11L chk_s11_T11R (by decide +kernel)
theorem s11 : BST.checkSortedSum false 0 false 0 T11 = (true, 1739102740) := chk_s11_T11

theorem chk_s12_T12LLLL : BST.checkSortedSum false 0 true 8329 T12LLLL = (true, 1329765253) := by decide +kernel
theorem chk_s12_T12LLLR : BST.checkSortedSum true 8329 true 41544 T12LLLR = (true, 1988108322) := by decide +kernel
theorem chk_s12_T12LLL : BST.checkSortedSum false 0 true 41544 T12LLL = (true, 3391165047) := BST.checkSortedSum_node (by decide +kernel) chk_s12_T12LLLL chk_s12_T12LLLR (by decide +kernel)
theorem chk_s12_T12LLRL : BST.checkSortedSum true 41544 true 267265 T12LLRL = (true, 890139438) := by decide +kernel
theorem chk_s12_T12LLRR : BST.checkSortedSum true 267265 true 299600 T12LLRR = (true, 2136983911) := by decide +kernel
theorem chk_s12_T12LLR : BST.checkSortedSum true 41544 true 299600 T12LLR = (true, 3065835941) := BST.checkSortedSum_node (by decide +kernel) chk_s12_T12LLRL chk_s12_T12LLRR (by decide +kernel)
theorem chk_s12_T12LL : BST.checkSortedSum false 0 true 299600 T12LL = (true, 6459457572) := BST.checkSortedSum_node (by decide +kernel) chk_s12_T12LLL chk_s12_T12LLR (by decide +kernel)
theorem chk_s12_T12LRLL : BST.checkSortedSum true 299600 true 532482 T12LRLL = (true, 1457676085) := by decide +kernel
theorem chk_s12_T12LRLR : BST.checkSortedSum true 532482 true 569920 T12LRLR = (true, 1124882125) := by decide +kernel
theorem chk_s12_T12LRL : BST.checkSortedSum true 299600 true 569920 T12LRL = (true, 2695205250) := BST.checkSortedSum_node (by decide +kernel) chk_s12_T12LRLL chk_s12_T12LRLR (by decide +kernel)
theorem chk_s12_T12LRRL : BST.checkSortedSum true 569920 true 2101776 T12LRRL = (true, 941545450) := by decide +kernel
theorem chk_s12_T12LRRR : BST.checkSortedSum true 2101776 true 2138625 T12LRRR = (true, 2449462570) := by decide +kernel
theorem chk_s12_T12LRR : BST.checkSortedSum true 569920 true 2138625 T12LRR = (true, 3392152625) := BST.checkSortedSum_node (by decide +kernel) chk_s12_T12LRRL chk_s12_T12LRRR (by decide +kernel)
theorem chk_s12_T12LR : BST.checkSortedSum true 299600 true 2138625 T12LR = (true, 6088459166) := BST.checkSortedSum_node (by decide +kernel) chk_s12_T12LRL chk_s12_T12LRR (by decide +kernel)
theorem chk_s12_T12L : BST.checkSortedSum false 0 true 2138625 T12L = (true, 12548746214) := BST.checkSortedSum_node (by decide +kernel) chk_s12_T12LL chk_s12_T12LR (by decide +kernel)
theorem chk_s12_T12RLLL : BST.checkSortedSum true 2138625 true 2368001 T12RLLL = (true, 1772505816) := by decide +kernel
theorem chk_s12_T12RLLR : BST.checkSortedSum true 2368001 true 4194457 T12RLLR = (true, 1440595182) := by decide +kernel
theorem chk_s12_T12RLL : BST.checkSortedSum true 2138625 true 4194457 T12RLL = (true, 3286072194) := BST.checkSortedSum_node (by decide +kernel) chk_s12_T12RLLL chk_s12_T12RLLR (by decide +kernel)
theorem chk_s12_T12RLRL : BST.checkSortedSum true 4194457 true 16777306 T12RLRL = (true, 1015894200) := by decide +kernel
theorem chk_s12_T12RLRR : BST.checkSortedSum true 16777306 true 16787008 T12RLRR = (true, 1865491836) := by decide +kernel
theorem chk_s12_T12RLR : BST.checkSortedSum true 4194457 true 16787008 T12RLR = (true, 2881569034) := BST.checkSortedSum_node (by decide +kernel) chk_s12_T12RLRL chk_s12_T12RLRR (by decide +kernel)
theorem chk_s12_T12RL : BST.checkSortedSum true 2138625 true 16787008 T12RL = (true, 6167657106) := BST.checkSortedSum_node (by decide +kernel) chk_s12_T12RLL chk_s12_T12RLR (by decide +kernel)
theorem chk_s12_T12RRLL : BST.checkSortedSum true 16787008 true 17043524 T12RRLL = (true, 1486012816) := by decide +kernel
theorem chk_s12_T12RRLR : BST.checkSortedSum true 17043524 true 17076242 T12RRLR = (true, 1873196117) := by decide +kernel
theorem chk_s12_T12RRL : BST.checkSortedSum true 16787008 true 17076242 T12RRL = (true, 3360018869) := BST.checkSortedSum_node (by decide +kernel) chk_s12_T12RRLL chk_s12_T12RRLR (by decide +kernel)
theorem chk_s12_T12RRRL : BST.checkSortedSum true 17076242 true 18886722 T12RRRL = (true, 2287017621) := by decide +kernel
theorem chk_s12_T12RRRR : BST.checkSortedSum true 18886722 false 0 T12RRRR = (true, 1050393105) := by decide +kernel
theorem chk_s12_T12RRR : BST.checkSortedSum true 17076242 false 0 T12RRR = (true, 3450323136) := BST.checkSortedSum_node (by decide +kernel) chk_s12_T12RRRL chk_s12_T12RRRR (by decide +kernel)
theorem chk_s12_T12RR : BST.checkSortedSum true 16787008 false 0 T12RR = (true, 6825003739) := BST.checkSortedSum_node (by decide +kernel) chk_s12_T12RRL chk_s12_T12RRR (by decide +kernel)
theorem chk_s12_T12R : BST.checkSortedSum true 2138625 false 0 T12R = (true, 12992947300) := BST.checkSortedSum_node (by decide +kernel) chk_s12_T12RL chk_s12_T12RR (by decide +kernel)
theorem chk_s12_T12 : BST.checkSortedSum false 0 false 0 T12 = (true, 25551170194) := BST.checkSortedSum_node (by decide +kernel) chk_s12_T12L chk_s12_T12R (by decide +kernel)
theorem s12 : BST.checkSortedSum false 0 false 0 T12 = (true, 25551170194) := chk_s12_T12

theorem chk_s13_T13LL : BST.checkSortedSum false 0 true 32794 T13LL = (true, 15410909113) := by decide +kernel
theorem chk_s13_T13LR : BST.checkSortedSum true 32794 true 270921 T13LR = (true, 16390801476) := by decide +kernel
theorem chk_s13_T13L : BST.checkSortedSum false 0 true 270921 T13L = (true, 31813932283) := BST.checkSortedSum_node (by decide +kernel) chk_s13_T13LL chk_s13_T13LR (by decide +kernel)
theorem chk_s13_T13RL : BST.checkSortedSum true 270921 true 2098704 T13RL = (true, 14465597570) := by decide +kernel
theorem chk_s13_T13RR : BST.checkSortedSum true 2098704 false 0 T13RR = (true, 22519690379) := by decide +kernel
theorem chk_s13_T13R : BST.checkSortedSum true 270921 false 0 T13R = (true, 36985474349) := BST.checkSortedSum_node (by decide +kernel) chk_s13_T13RL chk_s13_T13RR (by decide +kernel)
theorem chk_s13_T13 : BST.checkSortedSum false 0 false 0 T13 = (true, 69284371872) := BST.checkSortedSum_node (by decide +kernel) chk_s13_T13L chk_s13_T13R (by decide +kernel)
theorem s13 : BST.checkSortedSum false 0 false 0 T13 = (true, 69284371872) := chk_s13_T13

theorem chk_u0_T0 : T0.checkAll (fun k _ => SafeUC9 k) = true := by decide +kernel

theorem chk_p0_T1 : T1.checkAll (fun k w => Safe9 k && okBound9 7 k && predUC T0 k == w) = true := by decide +kernel
theorem p0 : T1.checkAll (fun k w => Safe9 k && okBound9 7 k && predUC T0 k == w) = true := chk_p0_T1

theorem chk_m0_T0 : T0.sumMap (outMassUC 7) = 3 := by decide +kernel
theorem m0 : T0.sumMap (outMassUC 7) = 3 := chk_m0_T0

theorem chk_u1_T1 : T1.checkAll (fun k _ => SafeUC9 k) = true := by decide +kernel

theorem chk_p1_T2 : T2.checkAll (fun k w => Safe9 k && okBound9 7 k && predUC T1 k == w) = true := by decide +kernel
theorem p1 : T2.checkAll (fun k w => Safe9 k && okBound9 7 k && predUC T1 k == w) = true := chk_p1_T2

theorem chk_m1_T1 : T1.sumMap (outMassUC 7) = 17 := by decide +kernel
theorem m1 : T1.sumMap (outMassUC 7) = 17 := chk_m1_T1

theorem chk_p2_T3 : T3.checkAll (fun k w => Safe9 k && (if false then okFinal9 k else okBound9 6 k) && predV T2 k == w) = true := by decide +kernel
theorem p2 : T3.checkAll (fun k w => Safe9 k && (if false then okFinal9 k else okBound9 6 k) && predV T2 k == w) = true := chk_p2_T3

theorem chk_m2_T2 : T2.sumMap (outMassV false 6) = 67 := by decide +kernel
theorem m2 : T2.sumMap (outMassV false 6) = 67 := chk_m2_T2

theorem chk_u3_T3 : T3.checkAll (fun k _ => SafeUC9 k) = true := by decide +kernel

theorem chk_p3_T4 : T4.checkAll (fun k w => Safe9 k && okBound9 6 k && predUC T3 k == w) = true := by decide +kernel
theorem p3 : T4.checkAll (fun k w => Safe9 k && okBound9 6 k && predUC T3 k == w) = true := chk_p3_T4

theorem chk_m3_T3 : T3.sumMap (outMassUC 6) = 599 := by decide +kernel
theorem m3 : T3.sumMap (outMassUC 6) = 599 := chk_m3_T3

theorem chk_p4_T5 : T5.checkAll (fun k w => Safe9 k && (if false then okFinal9 k else okBound9 5 k) && predV T4 k == w) = true := by decide +kernel
theorem p4 : T5.checkAll (fun k w => Safe9 k && (if false then okFinal9 k else okBound9 5 k) && predV T4 k == w) = true := chk_p4_T5

theorem chk_m4_T4 : T4.sumMap (outMassV false 5) = 2725 := by decide +kernel
theorem m4 : T4.sumMap (outMassV false 5) = 2725 := chk_m4_T4

theorem chk_u5_T5 : T5.checkAll (fun k _ => SafeUC9 k) = true := by decide +kernel

theorem chk_p5_T6L : T6L.checkAll (fun k w => Safe9 k && okBound9 5 k && predUC T5 k == w) = true := by decide +kernel
theorem chk_p5_T6R : T6R.checkAll (fun k w => Safe9 k && okBound9 5 k && predUC T5 k == w) = true := by decide +kernel
theorem chk_p5_T6 : T6.checkAll (fun k w => Safe9 k && okBound9 5 k && predUC T5 k == w) = true := BST.checkAll_node (by decide +kernel) chk_p5_T6L chk_p5_T6R
theorem p5 : T6.checkAll (fun k w => Safe9 k && okBound9 5 k && predUC T5 k == w) = true := chk_p5_T6

theorem chk_m5_T5 : T5.sumMap (outMassUC 5) = 34945 := by decide +kernel
theorem m5 : T5.sumMap (outMassUC 5) = 34945 := chk_m5_T5

theorem chk_p6_T7LL : T7LL.checkAll (fun k w => Safe9 k && (if false then okFinal9 k else okBound9 4 k) && predV T6 k == w) = true := by decide +kernel
theorem chk_p6_T7LR : T7LR.checkAll (fun k w => Safe9 k && (if false then okFinal9 k else okBound9 4 k) && predV T6 k == w) = true := by decide +kernel
theorem chk_p6_T7L : T7L.checkAll (fun k w => Safe9 k && (if false then okFinal9 k else okBound9 4 k) && predV T6 k == w) = true := BST.checkAll_node (by decide +kernel) chk_p6_T7LL chk_p6_T7LR
theorem chk_p6_T7RL : T7RL.checkAll (fun k w => Safe9 k && (if false then okFinal9 k else okBound9 4 k) && predV T6 k == w) = true := by decide +kernel
theorem chk_p6_T7RR : T7RR.checkAll (fun k w => Safe9 k && (if false then okFinal9 k else okBound9 4 k) && predV T6 k == w) = true := by decide +kernel
theorem chk_p6_T7R : T7R.checkAll (fun k w => Safe9 k && (if false then okFinal9 k else okBound9 4 k) && predV T6 k == w) = true := BST.checkAll_node (by decide +kernel) chk_p6_T7RL chk_p6_T7RR
theorem chk_p6_T7 : T7.checkAll (fun k w => Safe9 k && (if false then okFinal9 k else okBound9 4 k) && predV T6 k == w) = true := BST.checkAll_node (by decide +kernel) chk_p6_T7L chk_p6_T7R
theorem p6 : T7.checkAll (fun k w => Safe9 k && (if false then okFinal9 k else okBound9 4 k) && predV T6 k == w) = true := chk_p6_T7

theorem chk_m6_T6L : T6L.sumMap (outMassV false 4) = 63307 := by decide +kernel
theorem chk_m6_T6R : T6R.sumMap (outMassV false 4) = 113216 := by decide +kernel
theorem chk_m6_T6 : T6.sumMap (outMassV false 4) = 176683 := BST.sumMap_node chk_m6_T6L chk_m6_T6R (by decide +kernel)
theorem m6 : T6.sumMap (outMassV false 4) = 176683 := chk_m6_T6

theorem chk_u7_T7LL : T7LL.checkAll (fun k _ => SafeUC9 k) = true := by decide +kernel
theorem chk_u7_T7LR : T7LR.checkAll (fun k _ => SafeUC9 k) = true := by decide +kernel
theorem chk_u7_T7L : T7L.checkAll (fun k _ => SafeUC9 k) = true := BST.checkAll_node (by decide +kernel) chk_u7_T7LL chk_u7_T7LR
theorem chk_u7_T7RL : T7RL.checkAll (fun k _ => SafeUC9 k) = true := by decide +kernel
theorem chk_u7_T7RR : T7RR.checkAll (fun k _ => SafeUC9 k) = true := by decide +kernel
theorem chk_u7_T7R : T7R.checkAll (fun k _ => SafeUC9 k) = true := BST.checkAll_node (by decide +kernel) chk_u7_T7RL chk_u7_T7RR
theorem chk_u7_T7 : T7.checkAll (fun k _ => SafeUC9 k) = true := BST.checkAll_node (by decide +kernel) chk_u7_T7L chk_u7_T7R

theorem chk_p7_T8LLL : T8LLL.checkAll (fun k w => Safe9 k && okBound9 4 k && predUC T7 k == w) = true := by decide +kernel
theorem chk_p7_T8LLR : T8LLR.checkAll (fun k w => Safe9 k && okBound9 4 k && predUC T7 k == w) = true := by decide +kernel
theorem chk_p7_T8LL : T8LL.checkAll (fun k w => Safe9 k && okBound9 4 k && predUC T7 k == w) = true := BST.checkAll_node (by decide +kernel) chk_p7_T8LLL chk_p7_T8LLR
theorem chk_p7_T8LRL : T8LRL.checkAll (fun k w => Safe9 k && okBound9 4 k && predUC T7 k == w) = true := by decide +kernel
theorem chk_p7_T8LRR : T8LRR.checkAll (fun k w => Safe9 k && okBound9 4 k && predUC T7 k == w) = true := by decide +kernel
theorem chk_p7_T8LR : T8LR.checkAll (fun k w => Safe9 k && okBound9 4 k && predUC T7 k == w) = true := BST.checkAll_node (by decide +kernel) chk_p7_T8LRL chk_p7_T8LRR
theorem chk_p7_T8L : T8L.checkAll (fun k w => Safe9 k && okBound9 4 k && predUC T7 k == w) = true := BST.checkAll_node (by decide +kernel) chk_p7_T8LL chk_p7_T8LR
theorem chk_p7_T8RLL : T8RLL.checkAll (fun k w => Safe9 k && okBound9 4 k && predUC T7 k == w) = true := by decide +kernel
theorem chk_p7_T8RLR : T8RLR.checkAll (fun k w => Safe9 k && okBound9 4 k && predUC T7 k == w) = true := by decide +kernel
theorem chk_p7_T8RL : T8RL.checkAll (fun k w => Safe9 k && okBound9 4 k && predUC T7 k == w) = true := BST.checkAll_node (by decide +kernel) chk_p7_T8RLL chk_p7_T8RLR
theorem chk_p7_T8RRL : T8RRL.checkAll (fun k w => Safe9 k && okBound9 4 k && predUC T7 k == w) = true := by decide +kernel
theorem chk_p7_T8RRR : T8RRR.checkAll (fun k w => Safe9 k && okBound9 4 k && predUC T7 k == w) = true := by decide +kernel
theorem chk_p7_T8RR : T8RR.checkAll (fun k w => Safe9 k && okBound9 4 k && predUC T7 k == w) = true := BST.checkAll_node (by decide +kernel) chk_p7_T8RRL chk_p7_T8RRR
theorem chk_p7_T8R : T8R.checkAll (fun k w => Safe9 k && okBound9 4 k && predUC T7 k == w) = true := BST.checkAll_node (by decide +kernel) chk_p7_T8RL chk_p7_T8RR
theorem chk_p7_T8 : T8.checkAll (fun k w => Safe9 k && okBound9 4 k && predUC T7 k == w) = true := BST.checkAll_node (by decide +kernel) chk_p7_T8L chk_p7_T8R
theorem p7 : T8.checkAll (fun k w => Safe9 k && okBound9 4 k && predUC T7 k == w) = true := chk_p7_T8

theorem chk_m7_T7LL : T7LL.sumMap (outMassUC 4) = 782681 := by decide +kernel
theorem chk_m7_T7LR : T7LR.sumMap (outMassUC 4) = 750052 := by decide +kernel
theorem chk_m7_T7L : T7L.sumMap (outMassUC 4) = 1559604 := BST.sumMap_node chk_m7_T7LL chk_m7_T7LR (by decide +kernel)
theorem chk_m7_T7RL : T7RL.sumMap (outMassUC 4) = 897741 := by decide +kernel
theorem chk_m7_T7RR : T7RR.sumMap (outMassUC 4) = 562619 := by decide +kernel
theorem chk_m7_T7R : T7R.sumMap (outMassUC 4) = 1480352 := BST.sumMap_node chk_m7_T7RL chk_m7_T7RR (by decide +kernel)
theorem chk_m7_T7 : T7.sumMap (outMassUC 4) = 3041756 := BST.sumMap_node chk_m7_T7L chk_m7_T7R (by decide +kernel)
theorem m7 : T7.sumMap (outMassUC 4) = 3041756 := chk_m7_T7

theorem chk_p8_T9LLL : T9LLL.checkAll (fun k w => Safe9 k && (if false then okFinal9 k else okBound9 3 k) && predV T8 k == w) = true := by decide +kernel
theorem chk_p8_T9LLR : T9LLR.checkAll (fun k w => Safe9 k && (if false then okFinal9 k else okBound9 3 k) && predV T8 k == w) = true := by decide +kernel
theorem chk_p8_T9LL : T9LL.checkAll (fun k w => Safe9 k && (if false then okFinal9 k else okBound9 3 k) && predV T8 k == w) = true := BST.checkAll_node (by decide +kernel) chk_p8_T9LLL chk_p8_T9LLR
theorem chk_p8_T9LRL : T9LRL.checkAll (fun k w => Safe9 k && (if false then okFinal9 k else okBound9 3 k) && predV T8 k == w) = true := by decide +kernel
theorem chk_p8_T9LRR : T9LRR.checkAll (fun k w => Safe9 k && (if false then okFinal9 k else okBound9 3 k) && predV T8 k == w) = true := by decide +kernel
theorem chk_p8_T9LR : T9LR.checkAll (fun k w => Safe9 k && (if false then okFinal9 k else okBound9 3 k) && predV T8 k == w) = true := BST.checkAll_node (by decide +kernel) chk_p8_T9LRL chk_p8_T9LRR
theorem chk_p8_T9L : T9L.checkAll (fun k w => Safe9 k && (if false then okFinal9 k else okBound9 3 k) && predV T8 k == w) = true := BST.checkAll_node (by decide +kernel) chk_p8_T9LL chk_p8_T9LR
theorem chk_p8_T9RLL : T9RLL.checkAll (fun k w => Safe9 k && (if false then okFinal9 k else okBound9 3 k) && predV T8 k == w) = true := by decide +kernel
theorem chk_p8_T9RLR : T9RLR.checkAll (fun k w => Safe9 k && (if false then okFinal9 k else okBound9 3 k) && predV T8 k == w) = true := by decide +kernel
theorem chk_p8_T9RL : T9RL.checkAll (fun k w => Safe9 k && (if false then okFinal9 k else okBound9 3 k) && predV T8 k == w) = true := BST.checkAll_node (by decide +kernel) chk_p8_T9RLL chk_p8_T9RLR
theorem chk_p8_T9RRL : T9RRL.checkAll (fun k w => Safe9 k && (if false then okFinal9 k else okBound9 3 k) && predV T8 k == w) = true := by decide +kernel
theorem chk_p8_T9RRR : T9RRR.checkAll (fun k w => Safe9 k && (if false then okFinal9 k else okBound9 3 k) && predV T8 k == w) = true := by decide +kernel
theorem chk_p8_T9RR : T9RR.checkAll (fun k w => Safe9 k && (if false then okFinal9 k else okBound9 3 k) && predV T8 k == w) = true := BST.checkAll_node (by decide +kernel) chk_p8_T9RRL chk_p8_T9RRR
theorem chk_p8_T9R : T9R.checkAll (fun k w => Safe9 k && (if false then okFinal9 k else okBound9 3 k) && predV T8 k == w) = true := BST.checkAll_node (by decide +kernel) chk_p8_T9RL chk_p8_T9RR
theorem chk_p8_T9 : T9.checkAll (fun k w => Safe9 k && (if false then okFinal9 k else okBound9 3 k) && predV T8 k == w) = true := BST.checkAll_node (by decide +kernel) chk_p8_T9L chk_p8_T9R
theorem p8 : T9.checkAll (fun k w => Safe9 k && (if false then okFinal9 k else okBound9 3 k) && predV T8 k == w) = true := chk_p8_T9

theorem chk_m8_T8LLL : T8LLL.sumMap (outMassV false 3) = 930316 := by decide +kernel
theorem chk_m8_T8LLR : T8LLR.sumMap (outMassV false 3) = 1887588 := by decide +kernel
theorem chk_m8_T8LL : T8LL.sumMap (outMassV false 3) = 2828044 := BST.sumMap_node chk_m8_T8LLL chk_m8_T8LLR (by decide +kernel)
theorem chk_m8_T8LRL : T8LRL.sumMap (outMassV false 3) = 1184845 := by decide +kernel
theorem chk_m8_T8LRR : T8LRR.sumMap (outMassV false 3) = 2444328 := by decide +kernel
theorem chk_m8_T8LR : T8LR.sumMap (outMassV false 3) = 3734881 := BST.sumMap_node chk_m8_T8LRL chk_m8_T8LRR (by decide +kernel)
theorem chk_m8_T8L : T8L.sumMap (outMassV false 3) = 6564525 := BST.sumMap_node chk_m8_T8LL chk_m8_T8LR (by decide +kernel)
theorem chk_m8_T8RLL : T8RLL.sumMap (outMassV false 3) = 2596412 := by decide +kernel
theorem chk_m8_T8RLR : T8RLR.sumMap (outMassV false 3) = 3299275 := by decide +kernel
theorem chk_m8_T8RL : T8RL.sumMap (outMassV false 3) = 5898060 := BST.sumMap_node chk_m8_T8RLL chk_m8_T8RLR (by decide +kernel)
theorem chk_m8_T8RRL : T8RRL.sumMap (outMassV false 3) = 2676689 := by decide +kernel
theorem chk_m8_T8RRR : T8RRR.sumMap (outMassV false 3) = 1251238 := by decide +kernel
theorem chk_m8_T8RR : T8RR.sumMap (outMassV false 3) = 3959097 := BST.sumMap_node chk_m8_T8RRL chk_m8_T8RRR (by decide +kernel)
theorem chk_m8_T8R : T8R.sumMap (outMassV false 3) = 9869389 := BST.sumMap_node chk_m8_T8RL chk_m8_T8RR (by decide +kernel)
theorem chk_m8_T8 : T8.sumMap (outMassV false 3) = 16466260 := BST.sumMap_node chk_m8_T8L chk_m8_T8R (by decide +kernel)
theorem m8 : T8.sumMap (outMassV false 3) = 16466260 := chk_m8_T8

theorem chk_u9_T9LLL : T9LLL.checkAll (fun k _ => SafeUC9 k) = true := by decide +kernel
theorem chk_u9_T9LLR : T9LLR.checkAll (fun k _ => SafeUC9 k) = true := by decide +kernel
theorem chk_u9_T9LL : T9LL.checkAll (fun k _ => SafeUC9 k) = true := BST.checkAll_node (by decide +kernel) chk_u9_T9LLL chk_u9_T9LLR
theorem chk_u9_T9LRL : T9LRL.checkAll (fun k _ => SafeUC9 k) = true := by decide +kernel
theorem chk_u9_T9LRR : T9LRR.checkAll (fun k _ => SafeUC9 k) = true := by decide +kernel
theorem chk_u9_T9LR : T9LR.checkAll (fun k _ => SafeUC9 k) = true := BST.checkAll_node (by decide +kernel) chk_u9_T9LRL chk_u9_T9LRR
theorem chk_u9_T9L : T9L.checkAll (fun k _ => SafeUC9 k) = true := BST.checkAll_node (by decide +kernel) chk_u9_T9LL chk_u9_T9LR
theorem chk_u9_T9RLL : T9RLL.checkAll (fun k _ => SafeUC9 k) = true := by decide +kernel
theorem chk_u9_T9RLR : T9RLR.checkAll (fun k _ => SafeUC9 k) = true := by decide +kernel
theorem chk_u9_T9RL : T9RL.checkAll (fun k _ => SafeUC9 k) = true := BST.checkAll_node (by decide +kernel) chk_u9_T9RLL chk_u9_T9RLR
theorem chk_u9_T9RRL : T9RRL.checkAll (fun k _ => SafeUC9 k) = true := by decide +kernel
theorem chk_u9_T9RRR : T9RRR.checkAll (fun k _ => SafeUC9 k) = true := by decide +kernel
theorem chk_u9_T9RR : T9RR.checkAll (fun k _ => SafeUC9 k) = true := BST.checkAll_node (by decide +kernel) chk_u9_T9RRL chk_u9_T9RRR
theorem chk_u9_T9R : T9R.checkAll (fun k _ => SafeUC9 k) = true := BST.checkAll_node (by decide +kernel) chk_u9_T9RL chk_u9_T9RR
theorem chk_u9_T9 : T9.checkAll (fun k _ => SafeUC9 k) = true := BST.checkAll_node (by decide +kernel) chk_u9_T9L chk_u9_T9R

theorem chk_p9_T10LLLL : T10LLLL.checkAll (fun k w => Safe9 k && okBound9 3 k && predUC T9 k == w) = true := by decide +kernel
theorem chk_p9_T10LLLR : T10LLLR.checkAll (fun k w => Safe9 k && okBound9 3 k && predUC T9 k == w) = true := by decide +kernel
theorem chk_p9_T10LLL : T10LLL.checkAll (fun k w => Safe9 k && okBound9 3 k && predUC T9 k == w) = true := BST.checkAll_node (by decide +kernel) chk_p9_T10LLLL chk_p9_T10LLLR
theorem chk_p9_T10LLRL : T10LLRL.checkAll (fun k w => Safe9 k && okBound9 3 k && predUC T9 k == w) = true := by decide +kernel
theorem chk_p9_T10LLRR : T10LLRR.checkAll (fun k w => Safe9 k && okBound9 3 k && predUC T9 k == w) = true := by decide +kernel
theorem chk_p9_T10LLR : T10LLR.checkAll (fun k w => Safe9 k && okBound9 3 k && predUC T9 k == w) = true := BST.checkAll_node (by decide +kernel) chk_p9_T10LLRL chk_p9_T10LLRR
theorem chk_p9_T10LL : T10LL.checkAll (fun k w => Safe9 k && okBound9 3 k && predUC T9 k == w) = true := BST.checkAll_node (by decide +kernel) chk_p9_T10LLL chk_p9_T10LLR
theorem chk_p9_T10LRLL : T10LRLL.checkAll (fun k w => Safe9 k && okBound9 3 k && predUC T9 k == w) = true := by decide +kernel
theorem chk_p9_T10LRLR : T10LRLR.checkAll (fun k w => Safe9 k && okBound9 3 k && predUC T9 k == w) = true := by decide +kernel
theorem chk_p9_T10LRL : T10LRL.checkAll (fun k w => Safe9 k && okBound9 3 k && predUC T9 k == w) = true := BST.checkAll_node (by decide +kernel) chk_p9_T10LRLL chk_p9_T10LRLR
theorem chk_p9_T10LRRL : T10LRRL.checkAll (fun k w => Safe9 k && okBound9 3 k && predUC T9 k == w) = true := by decide +kernel
theorem chk_p9_T10LRRR : T10LRRR.checkAll (fun k w => Safe9 k && okBound9 3 k && predUC T9 k == w) = true := by decide +kernel
theorem chk_p9_T10LRR : T10LRR.checkAll (fun k w => Safe9 k && okBound9 3 k && predUC T9 k == w) = true := BST.checkAll_node (by decide +kernel) chk_p9_T10LRRL chk_p9_T10LRRR
theorem chk_p9_T10LR : T10LR.checkAll (fun k w => Safe9 k && okBound9 3 k && predUC T9 k == w) = true := BST.checkAll_node (by decide +kernel) chk_p9_T10LRL chk_p9_T10LRR
theorem chk_p9_T10L : T10L.checkAll (fun k w => Safe9 k && okBound9 3 k && predUC T9 k == w) = true := BST.checkAll_node (by decide +kernel) chk_p9_T10LL chk_p9_T10LR
theorem chk_p9_T10RLLL : T10RLLL.checkAll (fun k w => Safe9 k && okBound9 3 k && predUC T9 k == w) = true := by decide +kernel
theorem chk_p9_T10RLLR : T10RLLR.checkAll (fun k w => Safe9 k && okBound9 3 k && predUC T9 k == w) = true := by decide +kernel
theorem chk_p9_T10RLL : T10RLL.checkAll (fun k w => Safe9 k && okBound9 3 k && predUC T9 k == w) = true := BST.checkAll_node (by decide +kernel) chk_p9_T10RLLL chk_p9_T10RLLR
theorem chk_p9_T10RLRL : T10RLRL.checkAll (fun k w => Safe9 k && okBound9 3 k && predUC T9 k == w) = true := by decide +kernel
theorem chk_p9_T10RLRR : T10RLRR.checkAll (fun k w => Safe9 k && okBound9 3 k && predUC T9 k == w) = true := by decide +kernel
theorem chk_p9_T10RLR : T10RLR.checkAll (fun k w => Safe9 k && okBound9 3 k && predUC T9 k == w) = true := BST.checkAll_node (by decide +kernel) chk_p9_T10RLRL chk_p9_T10RLRR
theorem chk_p9_T10RL : T10RL.checkAll (fun k w => Safe9 k && okBound9 3 k && predUC T9 k == w) = true := BST.checkAll_node (by decide +kernel) chk_p9_T10RLL chk_p9_T10RLR
theorem chk_p9_T10RRLL : T10RRLL.checkAll (fun k w => Safe9 k && okBound9 3 k && predUC T9 k == w) = true := by decide +kernel
theorem chk_p9_T10RRLR : T10RRLR.checkAll (fun k w => Safe9 k && okBound9 3 k && predUC T9 k == w) = true := by decide +kernel
theorem chk_p9_T10RRL : T10RRL.checkAll (fun k w => Safe9 k && okBound9 3 k && predUC T9 k == w) = true := BST.checkAll_node (by decide +kernel) chk_p9_T10RRLL chk_p9_T10RRLR
theorem chk_p9_T10RRRL : T10RRRL.checkAll (fun k w => Safe9 k && okBound9 3 k && predUC T9 k == w) = true := by decide +kernel
theorem chk_p9_T10RRRR : T10RRRR.checkAll (fun k w => Safe9 k && okBound9 3 k && predUC T9 k == w) = true := by decide +kernel
theorem chk_p9_T10RRR : T10RRR.checkAll (fun k w => Safe9 k && okBound9 3 k && predUC T9 k == w) = true := BST.checkAll_node (by decide +kernel) chk_p9_T10RRRL chk_p9_T10RRRR
theorem chk_p9_T10RR : T10RR.checkAll (fun k w => Safe9 k && okBound9 3 k && predUC T9 k == w) = true := BST.checkAll_node (by decide +kernel) chk_p9_T10RRL chk_p9_T10RRR
theorem chk_p9_T10R : T10R.checkAll (fun k w => Safe9 k && okBound9 3 k && predUC T9 k == w) = true := BST.checkAll_node (by decide +kernel) chk_p9_T10RL chk_p9_T10RR
theorem chk_p9_T10 : T10.checkAll (fun k w => Safe9 k && okBound9 3 k && predUC T9 k == w) = true := BST.checkAll_node (by decide +kernel) chk_p9_T10L chk_p9_T10R
theorem p9 : T10.checkAll (fun k w => Safe9 k && okBound9 3 k && predUC T9 k == w) = true := chk_p9_T10

theorem chk_m9_T9LLL : T9LLL.sumMap (outMassUC 3) = 40237579 := by decide +kernel
theorem chk_m9_T9LLR : T9LLR.sumMap (outMassUC 3) = 52811379 := by decide +kernel
theorem chk_m9_T9LL : T9LL.sumMap (outMassUC 3) = 95475266 := BST.sumMap_node chk_m9_T9LLL chk_m9_T9LLR (by decide +kernel)
theorem chk_m9_T9LRL : T9LRL.sumMap (outMassUC 3) = 35452601 := by decide +kernel
theorem chk_m9_T9LRR : T9LRR.sumMap (outMassUC 3) = 60259825 := by decide +kernel
theorem chk_m9_T9LR : T9LR.sumMap (outMassUC 3) = 95713506 := BST.sumMap_node chk_m9_T9LRL chk_m9_T9LRR (by decide +kernel)
theorem chk_m9_T9L : T9L.sumMap (outMassUC 3) = 191189597 := BST.sumMap_node chk_m9_T9LL chk_m9_T9LR (by decide +kernel)
theorem chk_m9_T9RLL : T9RLL.sumMap (outMassUC 3) = 31755740 := by decide +kernel
theorem chk_m9_T9RLR : T9RLR.sumMap (outMassUC 3) = 61367683 := by decide +kernel
theorem chk_m9_T9RL : T9RL.sumMap (outMassUC 3) = 93160523 := BST.sumMap_node chk_m9_T9RLL chk_m9_T9RLR (by decide +kernel)
theorem chk_m9_T9RRL : T9RRL.sumMap (outMassUC 3) = 45041102 := by decide +kernel
theorem chk_m9_T9RRR : T9RRR.sumMap (outMassUC 3) = 17513619 := by decide +kernel
theorem chk_m9_T9RR : T9RR.sumMap (outMassUC 3) = 63159169 := BST.sumMap_node chk_m9_T9RRL chk_m9_T9RRR (by decide +kernel)
theorem chk_m9_T9R : T9R.sumMap (outMassUC 3) = 157583116 := BST.sumMap_node chk_m9_T9RL chk_m9_T9RR (by decide +kernel)
theorem chk_m9_T9 : T9.sumMap (outMassUC 3) = 351283664 := BST.sumMap_node chk_m9_T9L chk_m9_T9R (by decide +kernel)
theorem m9 : T9.sumMap (outMassUC 3) = 351283664 := chk_m9_T9

theorem chk_p10_T11LLL : T11LLL.checkAll (fun k w => Safe9 k && (if false then okFinal9 k else okBound9 2 k) && predV T10 k == w) = true := by decide +kernel
theorem chk_p10_T11LLR : T11LLR.checkAll (fun k w => Safe9 k && (if false then okFinal9 k else okBound9 2 k) && predV T10 k == w) = true := by decide +kernel
theorem chk_p10_T11LL : T11LL.checkAll (fun k w => Safe9 k && (if false then okFinal9 k else okBound9 2 k) && predV T10 k == w) = true := BST.checkAll_node (by decide +kernel) chk_p10_T11LLL chk_p10_T11LLR
theorem chk_p10_T11LRL : T11LRL.checkAll (fun k w => Safe9 k && (if false then okFinal9 k else okBound9 2 k) && predV T10 k == w) = true := by decide +kernel
theorem chk_p10_T11LRR : T11LRR.checkAll (fun k w => Safe9 k && (if false then okFinal9 k else okBound9 2 k) && predV T10 k == w) = true := by decide +kernel
theorem chk_p10_T11LR : T11LR.checkAll (fun k w => Safe9 k && (if false then okFinal9 k else okBound9 2 k) && predV T10 k == w) = true := BST.checkAll_node (by decide +kernel) chk_p10_T11LRL chk_p10_T11LRR
theorem chk_p10_T11L : T11L.checkAll (fun k w => Safe9 k && (if false then okFinal9 k else okBound9 2 k) && predV T10 k == w) = true := BST.checkAll_node (by decide +kernel) chk_p10_T11LL chk_p10_T11LR
theorem chk_p10_T11RLL : T11RLL.checkAll (fun k w => Safe9 k && (if false then okFinal9 k else okBound9 2 k) && predV T10 k == w) = true := by decide +kernel
theorem chk_p10_T11RLR : T11RLR.checkAll (fun k w => Safe9 k && (if false then okFinal9 k else okBound9 2 k) && predV T10 k == w) = true := by decide +kernel
theorem chk_p10_T11RL : T11RL.checkAll (fun k w => Safe9 k && (if false then okFinal9 k else okBound9 2 k) && predV T10 k == w) = true := BST.checkAll_node (by decide +kernel) chk_p10_T11RLL chk_p10_T11RLR
theorem chk_p10_T11RRL : T11RRL.checkAll (fun k w => Safe9 k && (if false then okFinal9 k else okBound9 2 k) && predV T10 k == w) = true := by decide +kernel
theorem chk_p10_T11RRR : T11RRR.checkAll (fun k w => Safe9 k && (if false then okFinal9 k else okBound9 2 k) && predV T10 k == w) = true := by decide +kernel
theorem chk_p10_T11RR : T11RR.checkAll (fun k w => Safe9 k && (if false then okFinal9 k else okBound9 2 k) && predV T10 k == w) = true := BST.checkAll_node (by decide +kernel) chk_p10_T11RRL chk_p10_T11RRR
theorem chk_p10_T11R : T11R.checkAll (fun k w => Safe9 k && (if false then okFinal9 k else okBound9 2 k) && predV T10 k == w) = true := BST.checkAll_node (by decide +kernel) chk_p10_T11RL chk_p10_T11RR
theorem chk_p10_T11 : T11.checkAll (fun k w => Safe9 k && (if false then okFinal9 k else okBound9 2 k) && predV T10 k == w) = true := BST.checkAll_node (by decide +kernel) chk_p10_T11L chk_p10_T11R
theorem p10 : T11.checkAll (fun k w => Safe9 k && (if false then okFinal9 k else okBound9 2 k) && predV T10 k == w) = true := chk_p10_T11

theorem chk_m10_T10LLLL : T10LLLL.sumMap (outMassV false 2) = 40789932 := by decide +kernel
theorem chk_m10_T10LLLR : T10LLLR.sumMap (outMassV false 2) = 64620200 := by decide +kernel
theorem chk_m10_T10LLL : T10LLL.sumMap (outMassV false 2) = 105412112 := BST.sumMap_node chk_m10_T10LLLL chk_m10_T10LLLR (by decide +kernel)
theorem chk_m10_T10LLRL : T10LLRL.sumMap (outMassV false 2) = 89194544 := by decide +kernel
theorem chk_m10_T10LLRR : T10LLRR.sumMap (outMassV false 2) = 124699176 := by decide +kernel
theorem chk_m10_T10LLR : T10LLR.sumMap (outMassV false 2) = 213910688 := BST.sumMap_node chk_m10_T10LLRL chk_m10_T10LLRR (by decide +kernel)
theorem chk_m10_T10LL : T10LL.sumMap (outMassV false 2) = 319835926 := BST.sumMap_node chk_m10_T10LLL chk_m10_T10LLR (by decide +kernel)
theorem chk_m10_T10LRLL : T10LRLL.sumMap (outMassV false 2) = 72467400 := by decide +kernel
theorem chk_m10_T10LRLR : T10LRLR.sumMap (outMassV false 2) = 28293842 := by decide +kernel
theorem chk_m10_T10LRL : T10LRL.sumMap (outMassV false 2) = 100921436 := BST.sumMap_node chk_m10_T10LRLL chk_m10_T10LRLR (by decide +kernel)
theorem chk_m10_T10LRRL : T10LRRL.sumMap (outMassV false 2) = 153710620 := by decide +kernel
theorem chk_m10_T10LRRR : T10LRRR.sumMap (outMassV false 2) = 169104549 := by decide +kernel
theorem chk_m10_T10LRR : T10LRR.sumMap (outMassV false 2) = 322825921 := BST.sumMap_node chk_m10_T10LRRL chk_m10_T10LRRR (by decide +kernel)
theorem chk_m10_T10LR : T10LR.sumMap (outMassV false 2) = 423960513 := BST.sumMap_node chk_m10_T10LRL chk_m10_T10LRR (by decide +kernel)
theorem chk_m10_T10L : T10L.sumMap (outMassV false 2) = 743804599 := BST.sumMap_node chk_m10_T10LL chk_m10_T10LR (by decide +kernel)
theorem chk_m10_T10RLLL : T10RLLL.sumMap (outMassV false 2) = 79189539 := by decide +kernel
theorem chk_m10_T10RLLR : T10RLLR.sumMap (outMassV false 2) = 72012737 := by decide +kernel
theorem chk_m10_T10RLL : T10RLL.sumMap (outMassV false 2) = 151278380 := BST.sumMap_node chk_m10_T10RLLL chk_m10_T10RLLR (by decide +kernel)
theorem chk_m10_T10RLRL : T10RLRL.sumMap (outMassV false 2) = 172048136 := by decide +kernel
theorem chk_m10_T10RLRR : T10RLRR.sumMap (outMassV false 2) = 213656398 := by decide +kernel
theorem chk_m10_T10RLR : T10RLR.sumMap (outMassV false 2) = 385777404 := BST.sumMap_node chk_m10_T10RLRL chk_m10_T10RLRR (by decide +kernel)
theorem chk_m10_T10RL : T10RL.sumMap (outMassV false 2) = 538804204 := BST.sumMap_node chk_m10_T10RLL chk_m10_T10RLR (by decide +kernel)
theorem chk_m10_T10RRLL : T10RRLL.sumMap (outMassV false 2) = 154053449 := by decide +kernel
theorem chk_m10_T10RRLR : T10RRLR.sumMap (outMassV false 2) = 147757927 := by decide +kernel
theorem chk_m10_T10RRL : T10RRL.sumMap (outMassV false 2) = 302869744 := BST.sumMap_node chk_m10_T10RRLL chk_m10_T10RRLR (by decide +kernel)
theorem chk_m10_T10RRRL : T10RRRL.sumMap (outMassV false 2) = 88352531 := by decide +kernel
theorem chk_m10_T10RRRR : T10RRRR.sumMap (outMassV false 2) = 62278298 := by decide +kernel
theorem chk_m10_T10RRR : T10RRR.sumMap (outMassV false 2) = 150961740 := BST.sumMap_node chk_m10_T10RRRL chk_m10_T10RRRR (by decide +kernel)
theorem chk_m10_T10RR : T10RR.sumMap (outMassV false 2) = 454071660 := BST.sumMap_node chk_m10_T10RRL chk_m10_T10RRR (by decide +kernel)
theorem chk_m10_T10R : T10R.sumMap (outMassV false 2) = 993479469 := BST.sumMap_node chk_m10_T10RL chk_m10_T10RR (by decide +kernel)
theorem chk_m10_T10 : T10.sumMap (outMassV false 2) = 1739102740 := BST.sumMap_node chk_m10_T10L chk_m10_T10R (by decide +kernel)
theorem m10 : T10.sumMap (outMassV false 2) = 1739102740 := chk_m10_T10

theorem chk_p11_T12LLLL : T12LLLL.checkAll (fun k w => Safe9 k && okBound9 2 k && predC T11 k == w) = true := by decide +kernel
theorem chk_p11_T12LLLR : T12LLLR.checkAll (fun k w => Safe9 k && okBound9 2 k && predC T11 k == w) = true := by decide +kernel
theorem chk_p11_T12LLL : T12LLL.checkAll (fun k w => Safe9 k && okBound9 2 k && predC T11 k == w) = true := BST.checkAll_node (by decide +kernel) chk_p11_T12LLLL chk_p11_T12LLLR
theorem chk_p11_T12LLRL : T12LLRL.checkAll (fun k w => Safe9 k && okBound9 2 k && predC T11 k == w) = true := by decide +kernel
theorem chk_p11_T12LLRR : T12LLRR.checkAll (fun k w => Safe9 k && okBound9 2 k && predC T11 k == w) = true := by decide +kernel
theorem chk_p11_T12LLR : T12LLR.checkAll (fun k w => Safe9 k && okBound9 2 k && predC T11 k == w) = true := BST.checkAll_node (by decide +kernel) chk_p11_T12LLRL chk_p11_T12LLRR
theorem chk_p11_T12LL : T12LL.checkAll (fun k w => Safe9 k && okBound9 2 k && predC T11 k == w) = true := BST.checkAll_node (by decide +kernel) chk_p11_T12LLL chk_p11_T12LLR
theorem chk_p11_T12LRLL : T12LRLL.checkAll (fun k w => Safe9 k && okBound9 2 k && predC T11 k == w) = true := by decide +kernel
theorem chk_p11_T12LRLR : T12LRLR.checkAll (fun k w => Safe9 k && okBound9 2 k && predC T11 k == w) = true := by decide +kernel
theorem chk_p11_T12LRL : T12LRL.checkAll (fun k w => Safe9 k && okBound9 2 k && predC T11 k == w) = true := BST.checkAll_node (by decide +kernel) chk_p11_T12LRLL chk_p11_T12LRLR
theorem chk_p11_T12LRRL : T12LRRL.checkAll (fun k w => Safe9 k && okBound9 2 k && predC T11 k == w) = true := by decide +kernel
theorem chk_p11_T12LRRR : T12LRRR.checkAll (fun k w => Safe9 k && okBound9 2 k && predC T11 k == w) = true := by decide +kernel
theorem chk_p11_T12LRR : T12LRR.checkAll (fun k w => Safe9 k && okBound9 2 k && predC T11 k == w) = true := BST.checkAll_node (by decide +kernel) chk_p11_T12LRRL chk_p11_T12LRRR
theorem chk_p11_T12LR : T12LR.checkAll (fun k w => Safe9 k && okBound9 2 k && predC T11 k == w) = true := BST.checkAll_node (by decide +kernel) chk_p11_T12LRL chk_p11_T12LRR
theorem chk_p11_T12L : T12L.checkAll (fun k w => Safe9 k && okBound9 2 k && predC T11 k == w) = true := BST.checkAll_node (by decide +kernel) chk_p11_T12LL chk_p11_T12LR
theorem chk_p11_T12RLLL : T12RLLL.checkAll (fun k w => Safe9 k && okBound9 2 k && predC T11 k == w) = true := by decide +kernel
theorem chk_p11_T12RLLR : T12RLLR.checkAll (fun k w => Safe9 k && okBound9 2 k && predC T11 k == w) = true := by decide +kernel
theorem chk_p11_T12RLL : T12RLL.checkAll (fun k w => Safe9 k && okBound9 2 k && predC T11 k == w) = true := BST.checkAll_node (by decide +kernel) chk_p11_T12RLLL chk_p11_T12RLLR
theorem chk_p11_T12RLRL : T12RLRL.checkAll (fun k w => Safe9 k && okBound9 2 k && predC T11 k == w) = true := by decide +kernel
theorem chk_p11_T12RLRR : T12RLRR.checkAll (fun k w => Safe9 k && okBound9 2 k && predC T11 k == w) = true := by decide +kernel
theorem chk_p11_T12RLR : T12RLR.checkAll (fun k w => Safe9 k && okBound9 2 k && predC T11 k == w) = true := BST.checkAll_node (by decide +kernel) chk_p11_T12RLRL chk_p11_T12RLRR
theorem chk_p11_T12RL : T12RL.checkAll (fun k w => Safe9 k && okBound9 2 k && predC T11 k == w) = true := BST.checkAll_node (by decide +kernel) chk_p11_T12RLL chk_p11_T12RLR
theorem chk_p11_T12RRLL : T12RRLL.checkAll (fun k w => Safe9 k && okBound9 2 k && predC T11 k == w) = true := by decide +kernel
theorem chk_p11_T12RRLR : T12RRLR.checkAll (fun k w => Safe9 k && okBound9 2 k && predC T11 k == w) = true := by decide +kernel
theorem chk_p11_T12RRL : T12RRL.checkAll (fun k w => Safe9 k && okBound9 2 k && predC T11 k == w) = true := BST.checkAll_node (by decide +kernel) chk_p11_T12RRLL chk_p11_T12RRLR
theorem chk_p11_T12RRRL : T12RRRL.checkAll (fun k w => Safe9 k && okBound9 2 k && predC T11 k == w) = true := by decide +kernel
theorem chk_p11_T12RRRR : T12RRRR.checkAll (fun k w => Safe9 k && okBound9 2 k && predC T11 k == w) = true := by decide +kernel
theorem chk_p11_T12RRR : T12RRR.checkAll (fun k w => Safe9 k && okBound9 2 k && predC T11 k == w) = true := BST.checkAll_node (by decide +kernel) chk_p11_T12RRRL chk_p11_T12RRRR
theorem chk_p11_T12RR : T12RR.checkAll (fun k w => Safe9 k && okBound9 2 k && predC T11 k == w) = true := BST.checkAll_node (by decide +kernel) chk_p11_T12RRL chk_p11_T12RRR
theorem chk_p11_T12R : T12R.checkAll (fun k w => Safe9 k && okBound9 2 k && predC T11 k == w) = true := BST.checkAll_node (by decide +kernel) chk_p11_T12RL chk_p11_T12RR
theorem chk_p11_T12 : T12.checkAll (fun k w => Safe9 k && okBound9 2 k && predC T11 k == w) = true := BST.checkAll_node (by decide +kernel) chk_p11_T12L chk_p11_T12R
theorem p11 : T12.checkAll (fun k w => Safe9 k && okBound9 2 k && predC T11 k == w) = true := chk_p11_T12

theorem chk_m11_T11LLL : T11LLL.sumMap (outMassC 2) = 2792595998 := by decide +kernel
theorem chk_m11_T11LLR : T11LLR.sumMap (outMassC 2) = 3751709924 := by decide +kernel
theorem chk_m11_T11LL : T11LL.sumMap (outMassC 2) = 6544305924 := BST.sumMap_node chk_m11_T11LLL chk_m11_T11LLR (by decide +kernel)
theorem chk_m11_T11LRL : T11LRL.sumMap (outMassC 2) = 3568522827 := by decide +kernel
theorem chk_m11_T11LRR : T11LRR.sumMap (outMassC 2) = 2392824616 := by decide +kernel
theorem chk_m11_T11LR : T11LR.sumMap (outMassC 2) = 5961878259 := BST.sumMap_node chk_m11_T11LRL chk_m11_T11LRR (by decide +kernel)
theorem chk_m11_T11L : T11L.sumMap (outMassC 2) = 12521736258 := BST.sumMap_node chk_m11_T11LL chk_m11_T11LR (by decide +kernel)
theorem chk_m11_T11RLL : T11RLL.sumMap (outMassC 2) = 4494413413 := by decide +kernel
theorem chk_m11_T11RLR : T11RLR.sumMap (outMassC 2) = 1718440684 := by decide +kernel
theorem chk_m11_T11RL : T11RL.sumMap (outMassC 2) = 6215313743 := BST.sumMap_node chk_m11_T11RLL chk_m11_T11RLR (by decide +kernel)
theorem chk_m11_T11RRL : T11RRL.sumMap (outMassC 2) = 4428768562 := by decide +kernel
theorem chk_m11_T11RRR : T11RRR.sumMap (outMassC 2) = 2229190962 := by decide +kernel
theorem chk_m11_T11RR : T11RR.sumMap (outMassC 2) = 6704326184 := BST.sumMap_node chk_m11_T11RRL chk_m11_T11RRR (by decide +kernel)
theorem chk_m11_T11R : T11R.sumMap (outMassC 2) = 12978965245 := BST.sumMap_node chk_m11_T11RL chk_m11_T11RR (by decide +kernel)
theorem chk_m11_T11 : T11.sumMap (outMassC 2) = 25551170194 := BST.sumMap_node chk_m11_T11L chk_m11_T11R (by decide +kernel)
theorem m11 : T11.sumMap (outMassC 2) = 25551170194 := chk_m11_T11

theorem chk_p12_T13LL : T13LL.checkAll (fun k w => Safe9 k && (if true then okFinal9 k else okBound9 1 k) && predV T12 k == w) = true := by decide +kernel
theorem chk_p12_T13LR : T13LR.checkAll (fun k w => Safe9 k && (if true then okFinal9 k else okBound9 1 k) && predV T12 k == w) = true := by decide +kernel
theorem chk_p12_T13L : T13L.checkAll (fun k w => Safe9 k && (if true then okFinal9 k else okBound9 1 k) && predV T12 k == w) = true := BST.checkAll_node (by decide +kernel) chk_p12_T13LL chk_p12_T13LR
theorem chk_p12_T13RL : T13RL.checkAll (fun k w => Safe9 k && (if true then okFinal9 k else okBound9 1 k) && predV T12 k == w) = true := by decide +kernel
theorem chk_p12_T13RR : T13RR.checkAll (fun k w => Safe9 k && (if true then okFinal9 k else okBound9 1 k) && predV T12 k == w) = true := by decide +kernel
theorem chk_p12_T13R : T13R.checkAll (fun k w => Safe9 k && (if true then okFinal9 k else okBound9 1 k) && predV T12 k == w) = true := BST.checkAll_node (by decide +kernel) chk_p12_T13RL chk_p12_T13RR
theorem chk_p12_T13 : T13.checkAll (fun k w => Safe9 k && (if true then okFinal9 k else okBound9 1 k) && predV T12 k == w) = true := BST.checkAll_node (by decide +kernel) chk_p12_T13L chk_p12_T13R
theorem p12 : T13.checkAll (fun k w => Safe9 k && (if true then okFinal9 k else okBound9 1 k) && predV T12 k == w) = true := chk_p12_T13

theorem chk_m12_T12LLLL : T12LLLL.sumMap (outMassV true 1) = 2219528682 := by decide +kernel
theorem chk_m12_T12LLLR : T12LLLR.sumMap (outMassV true 1) = 3926545308 := by decide +kernel
theorem chk_m12_T12LLL : T12LLL.sumMap (outMassV true 1) = 6292656934 := BST.sumMap_node chk_m12_T12LLLL chk_m12_T12LLLR (by decide +kernel)
theorem chk_m12_T12LLRL : T12LLRL.sumMap (outMassV true 1) = 2206891800 := by decide +kernel
theorem chk_m12_T12LLRR : T12LLRR.sumMap (outMassV true 1) = 7618991258 := by decide +kernel
theorem chk_m12_T12LLR : T12LLR.sumMap (outMassV true 1) = 9903308242 := BST.sumMap_node chk_m12_T12LLRL chk_m12_T12LLRR (by decide +kernel)
theorem chk_m12_T12LL : T12LL.sumMap (outMassV true 1) = 16200878344 := BST.sumMap_node chk_m12_T12LLL chk_m12_T12LLR (by decide +kernel)
theorem chk_m12_T12LRLL : T12LRLL.sumMap (outMassV true 1) = 5610881550 := by decide +kernel
theorem chk_m12_T12LRLR : T12LRLR.sumMap (outMassV true 1) = 4057111314 := by decide +kernel
theorem chk_m12_T12LRL : T12LRL.sumMap (outMassV true 1) = 9893286944 := BST.sumMap_node chk_m12_T12LRLL chk_m12_T12LRLR (by decide +kernel)
theorem chk_m12_T12LRRL : T12LRRL.sumMap (outMassV true 1) = 2774427504 := by decide +kernel
theorem chk_m12_T12LRRR : T12LRRR.sumMap (outMassV true 1) = 9341955858 := by decide +kernel
theorem chk_m12_T12LRR : T12LRR.sumMap (outMassV true 1) = 12118672572 := BST.sumMap_node chk_m12_T12LRRL chk_m12_T12LRRR (by decide +kernel)
theorem chk_m12_T12LR : T12LR.sumMap (outMassV true 1) = 22016364680 := BST.sumMap_node chk_m12_T12LRL chk_m12_T12LRR (by decide +kernel)
theorem chk_m12_T12L : T12L.sumMap (outMassV true 1) = 38220560928 := BST.sumMap_node chk_m12_T12LL chk_m12_T12LR (by decide +kernel)
theorem chk_m12_T12RLLL : T12RLLL.sumMap (outMassV true 1) = 5420918564 := by decide +kernel
theorem chk_m12_T12RLLR : T12RLLR.sumMap (outMassV true 1) = 5671945840 := by decide +kernel
theorem chk_m12_T12RLL : T12RLL.sumMap (outMassV true 1) = 11238806796 := BST.sumMap_node chk_m12_T12RLLL chk_m12_T12RLLR (by decide +kernel)
theorem chk_m12_T12RLRL : T12RLRL.sumMap (outMassV true 1) = 3453406952 := by decide +kernel
theorem chk_m12_T12RLRR : T12RLRR.sumMap (outMassV true 1) = 3730983672 := by decide +kernel
theorem chk_m12_T12RLR : T12RLR.sumMap (outMassV true 1) = 7184756620 := BST.sumMap_node chk_m12_T12RLRL chk_m12_T12RLRR (by decide +kernel)
theorem chk_m12_T12RL : T12RL.sumMap (outMassV true 1) = 18423626928 := BST.sumMap_node chk_m12_T12RLL chk_m12_T12RLR (by decide +kernel)
theorem chk_m12_T12RRLL : T12RRLL.sumMap (outMassV true 1) = 2972025632 := by decide +kernel
theorem chk_m12_T12RRLR : T12RRLR.sumMap (outMassV true 1) = 3746392234 := by decide +kernel
theorem chk_m12_T12RRL : T12RRL.sumMap (outMassV true 1) = 6720037738 := BST.sumMap_node chk_m12_T12RRLL chk_m12_T12RRLR (by decide +kernel)
theorem chk_m12_T12RRRL : T12RRRL.sumMap (outMassV true 1) = 4574035242 := by decide +kernel
theorem chk_m12_T12RRRR : T12RRRR.sumMap (outMassV true 1) = 1052483118 := by decide +kernel
theorem chk_m12_T12RRR : T12RRR.sumMap (outMassV true 1) = 5852343180 := BST.sumMap_node chk_m12_T12RRRL chk_m12_T12RRRR (by decide +kernel)
theorem chk_m12_T12RR : T12RR.sumMap (outMassV true 1) = 12601704386 := BST.sumMap_node chk_m12_T12RRL chk_m12_T12RRR (by decide +kernel)
theorem chk_m12_T12R : T12R.sumMap (outMassV true 1) = 31025904224 := BST.sumMap_node chk_m12_T12RL chk_m12_T12RR (by decide +kernel)
theorem chk_m12_T12 : T12.sumMap (outMassV true 1) = 69284371872 := BST.sumMap_node chk_m12_T12L chk_m12_T12R (by decide +kernel)
theorem m12 : T12.sumMap (outMassV true 1) = 69284371872 := chk_m12_T12

end A179967N5H1Cert
