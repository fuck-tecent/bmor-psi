import Conjectures.Oeis.A179967.N5H3CertTrees

noncomputable section

namespace A179967H3Cert

open A179967BSTCore


theorem chk_s0_T0 : BST.checkSortedSum false 0 false 0 T0 = (true, 1) := by decide +kernel
theorem s0 : BST.checkSortedSum false 0 false 0 T0 = (true, 1) := chk_s0_T0

theorem chk_s1_T1 : BST.checkSortedSum false 0 false 0 T1 = (true, 5) := by decide +kernel
theorem s1 : BST.checkSortedSum false 0 false 0 T1 = (true, 5) := chk_s1_T1

theorem chk_s2_T2 : BST.checkSortedSum false 0 false 0 T2 = (true, 10) := by decide +kernel
theorem s2 : BST.checkSortedSum false 0 false 0 T2 = (true, 10) := chk_s2_T2

theorem chk_s3_T3 : BST.checkSortedSum false 0 false 0 T3 = (true, 79) := by decide +kernel
theorem s3 : BST.checkSortedSum false 0 false 0 T3 = (true, 79) := chk_s3_T3

theorem chk_s4_T4 : BST.checkSortedSum false 0 false 0 T4 = (true, 225) := by decide +kernel
theorem s4 : BST.checkSortedSum false 0 false 0 T4 = (true, 225) := chk_s4_T4

theorem chk_s5_T5L : BST.checkSortedSum false 0 true 2105345 T5L = (true, 1363) := by decide +kernel
theorem chk_s5_T5R : BST.checkSortedSum true 2105345 false 0 T5R = (true, 1210) := by decide +kernel
theorem chk_s5_T5 : BST.checkSortedSum false 0 false 0 T5 = (true, 2585) := BST.checkSortedSum_node (by decide +kernel) chk_s5_T5L chk_s5_T5R (by decide +kernel)
theorem s5 : BST.checkSortedSum false 0 false 0 T5 = (true, 2585) := chk_s5_T5

theorem chk_s6_T6L : BST.checkSortedSum false 0 true 2101329 T6L = (true, 4968) := by decide +kernel
theorem chk_s6_T6R : BST.checkSortedSum true 2101329 false 0 T6R = (true, 4159) := by decide +kernel
theorem chk_s6_T6 : BST.checkSortedSum false 0 false 0 T6 = (true, 9164) := BST.checkSortedSum_node (by decide +kernel) chk_s6_T6L chk_s6_T6R (by decide +kernel)
theorem s6 : BST.checkSortedSum false 0 false 0 T6 = (true, 9164) := chk_s6_T6

theorem chk_s7_T7LL : BST.checkSortedSum false 0 true 274497 T7LL = (true, 40296) := by decide +kernel
theorem chk_s7_T7LR : BST.checkSortedSum true 274497 true 2367625 T7LR = (true, 44121) := by decide +kernel
theorem chk_s7_T7L : BST.checkSortedSum false 0 true 2367625 T7L = (true, 84881) := BST.checkSortedSum_node (by decide +kernel) chk_s7_T7LL chk_s7_T7LR (by decide +kernel)
theorem chk_s7_T7RL : BST.checkSortedSum true 2367625 true 17044489 T7RL = (true, 33029) := by decide +kernel
theorem chk_s7_T7RR : BST.checkSortedSum true 17044489 false 0 T7RR = (true, 25366) := by decide +kernel
theorem chk_s7_T7R : BST.checkSortedSum true 2367625 false 0 T7R = (true, 58426) := BST.checkSortedSum_node (by decide +kernel) chk_s7_T7RL chk_s7_T7RR (by decide +kernel)
theorem chk_s7_T7 : BST.checkSortedSum false 0 false 0 T7 = (true, 143409) := BST.checkSortedSum_node (by decide +kernel) chk_s7_T7L chk_s7_T7R (by decide +kernel)
theorem s7 : BST.checkSortedSum false 0 false 0 T7 = (true, 143409) := chk_s7_T7

theorem chk_s8_T8LLL : BST.checkSortedSum false 0 true 16449 T8LLL = (true, 101531) := by decide +kernel
theorem chk_s8_T8LLR : BST.checkSortedSum true 16449 true 267784 T8LLR = (true, 72656) := by decide +kernel
theorem chk_s8_T8LL : BST.checkSortedSum false 0 true 267784 T8LL = (true, 174666) := BST.checkSortedSum_node (by decide +kernel) chk_s8_T8LLL chk_s8_T8LLR (by decide +kernel)
theorem chk_s8_T8LRL : BST.checkSortedSum true 267784 true 565769 T8LRL = (true, 82399) := by decide +kernel
theorem chk_s8_T8LRR : BST.checkSortedSum true 565769 true 2138115 T8LRR = (true, 101395) := by decide +kernel
theorem chk_s8_T8LR : BST.checkSortedSum true 267784 true 2138115 T8LR = (true, 184026) := BST.checkSortedSum_node (by decide +kernel) chk_s8_T8LRL chk_s8_T8LRR (by decide +kernel)
theorem chk_s8_T8L : BST.checkSortedSum false 0 true 2138115 T8L = (true, 358707) := BST.checkSortedSum_node (by decide +kernel) chk_s8_T8LL chk_s8_T8LR (by decide +kernel)
theorem chk_s8_T8RLL : BST.checkSortedSum true 2138115 true 4202499 T8RLL = (true, 67798) := by decide +kernel
theorem chk_s8_T8RLR : BST.checkSortedSum true 4202499 true 16793609 T8RLR = (true, 70977) := by decide +kernel
theorem chk_s8_T8RL : BST.checkSortedSum true 2138115 true 16793609 T8RL = (true, 142806) := BST.checkSortedSum_node (by decide +kernel) chk_s8_T8RLL chk_s8_T8RLR (by decide +kernel)
theorem chk_s8_T8RRL : BST.checkSortedSum true 16793609 true 18890754 T8RRL = (true, 63553) := by decide +kernel
theorem chk_s8_T8RRR : BST.checkSortedSum true 18890754 false 0 T8RRR = (true, 21517) := by decide +kernel
theorem chk_s8_T8RR : BST.checkSortedSum true 16793609 false 0 T8RR = (true, 85414) := BST.checkSortedSum_node (by decide +kernel) chk_s8_T8RRL chk_s8_T8RRR (by decide +kernel)
theorem chk_s8_T8R : BST.checkSortedSum true 2138115 false 0 T8R = (true, 228395) := BST.checkSortedSum_node (by decide +kernel) chk_s8_T8RL chk_s8_T8RR (by decide +kernel)
theorem chk_s8_T8 : BST.checkSortedSum false 0 false 0 T8 = (true, 591760) := BST.checkSortedSum_node (by decide +kernel) chk_s8_T8L chk_s8_T8R (by decide +kernel)
theorem s8 : BST.checkSortedSum false 0 false 0 T8 = (true, 591760) := chk_s8_T8

theorem chk_s9_T9LLLL : BST.checkSortedSum false 0 true 8784 T9LLLL = (true, 887279) := by decide +kernel
theorem chk_s9_T9LLLR : BST.checkSortedSum true 8784 true 40977 T9LLLR = (true, 752395) := by decide +kernel
theorem chk_s9_T9LLL : BST.checkSortedSum false 0 true 40977 T9LLL = (true, 1641126) := BST.checkSortedSum_node (by decide +kernel) chk_s9_T9LLLL chk_s9_T9LLLR (by decide +kernel)
theorem chk_s9_T9LLRL : BST.checkSortedSum true 40977 true 267848 T9LLRL = (true, 630905) := by decide +kernel
theorem chk_s9_T9LLRR : BST.checkSortedSum true 267848 true 303682 T9LLRR = (true, 1204374) := by decide +kernel
theorem chk_s9_T9LLR : BST.checkSortedSum true 40977 true 303682 T9LLR = (true, 1835309) := BST.checkSortedSum_node (by decide +kernel) chk_s9_T9LLRL chk_s9_T9LLRR (by decide +kernel)
theorem chk_s9_T9LL : BST.checkSortedSum false 0 true 303682 T9LL = (true, 3489287) := BST.checkSortedSum_node (by decide +kernel) chk_s9_T9LLL chk_s9_T9LLR (by decide +kernel)
theorem chk_s9_T9LRLL : BST.checkSortedSum true 303682 true 565329 T9LRLL = (true, 446113) := by decide +kernel
theorem chk_s9_T9LRLR : BST.checkSortedSum true 565329 true 2102338 T9LRLR = (true, 433756) := by decide +kernel
theorem chk_s9_T9LRL : BST.checkSortedSum true 303682 true 2102338 T9LRL = (true, 881261) := BST.checkSortedSum_node (by decide +kernel) chk_s9_T9LRLL chk_s9_T9LRLR (by decide +kernel)
theorem chk_s9_T9LRRL : BST.checkSortedSum true 2102338 true 2162707 T9LRRL = (true, 1546704) := by decide +kernel
theorem chk_s9_T9LRRR : BST.checkSortedSum true 2162707 true 2396682 T9LRRR = (true, 913704) := by decide +kernel
theorem chk_s9_T9LRR : BST.checkSortedSum true 2102338 true 2396682 T9LRR = (true, 2461183) := BST.checkSortedSum_node (by decide +kernel) chk_s9_T9LRRL chk_s9_T9LRRR (by decide +kernel)
theorem chk_s9_T9LR : BST.checkSortedSum true 303682 true 2396682 T9LR = (true, 3344267) := BST.checkSortedSum_node (by decide +kernel) chk_s9_T9LRL chk_s9_T9LRR (by decide +kernel)
theorem chk_s9_T9L : BST.checkSortedSum false 0 true 2396682 T9L = (true, 6836338) := BST.checkSortedSum_node (by decide +kernel) chk_s9_T9LL chk_s9_T9LR (by decide +kernel)
theorem chk_s9_T9RLLL : BST.checkSortedSum true 2396682 true 4198986 T9RLLL = (true, 536282) := by decide +kernel
theorem chk_s9_T9RLLR : BST.checkSortedSum true 4198986 true 6292043 T9RLLR = (true, 583180) := by decide +kernel
theorem chk_s9_T9RLL : BST.checkSortedSum true 2396682 true 6292043 T9RLL = (true, 1127668) := BST.checkSortedSum_node (by decide +kernel) chk_s9_T9RLLL chk_s9_T9RLLR (by decide +kernel)
theorem chk_s9_T9RLRL : BST.checkSortedSum true 6292043 true 16789635 T9RLRL = (true, 939273) := by decide +kernel
theorem chk_s9_T9RLRR : BST.checkSortedSum true 16789635 true 17048081 T9RLRR = (true, 743638) := by decide +kernel
theorem chk_s9_T9RLR : BST.checkSortedSum true 6292043 true 17048081 T9RLR = (true, 1687495) := BST.checkSortedSum_node (by decide +kernel) chk_s9_T9RLRL chk_s9_T9RLRR (by decide +kernel)
theorem chk_s9_T9RL : BST.checkSortedSum true 2396682 true 17048081 T9RL = (true, 2815203) := BST.checkSortedSum_node (by decide +kernel) chk_s9_T9RLL chk_s9_T9RLR (by decide +kernel)
theorem chk_s9_T9RRLL : BST.checkSortedSum true 17048081 true 18878490 T9RRLL = (true, 586547) := by decide +kernel
theorem chk_s9_T9RRLR : BST.checkSortedSum true 18878490 true 19148867 T9RRLR = (true, 993201) := by decide +kernel
theorem chk_s9_T9RRL : BST.checkSortedSum true 17048081 true 19148867 T9RRL = (true, 1583159) := BST.checkSortedSum_node (by decide +kernel) chk_s9_T9RRLL chk_s9_T9RRLR (by decide +kernel)
theorem chk_s9_T9RRRL : BST.checkSortedSum true 19148867 true 33567242 T9RRRL = (true, 354338) := by decide +kernel
theorem chk_s9_T9RRRR : BST.checkSortedSum true 33567242 false 0 T9RRRR = (true, 214938) := by decide +kernel
theorem chk_s9_T9RRR : BST.checkSortedSum true 19148867 false 0 T9RRR = (true, 577116) := BST.checkSortedSum_node (by decide +kernel) chk_s9_T9RRRL chk_s9_T9RRRR (by decide +kernel)
theorem chk_s9_T9RR : BST.checkSortedSum true 17048081 false 0 T9RR = (true, 2170783) := BST.checkSortedSum_node (by decide +kernel) chk_s9_T9RRL chk_s9_T9RRR (by decide +kernel)
theorem chk_s9_T9R : BST.checkSortedSum true 2396682 false 0 T9R = (true, 4991436) := BST.checkSortedSum_node (by decide +kernel) chk_s9_T9RL chk_s9_T9RR (by decide +kernel)
theorem chk_s9_T9 : BST.checkSortedSum false 0 false 0 T9 = (true, 11842942) := BST.checkSortedSum_node (by decide +kernel) chk_s9_T9L chk_s9_T9R (by decide +kernel)
theorem s9 : BST.checkSortedSum false 0 false 0 T9 = (true, 11842942) := chk_s9_T9

theorem chk_s10_T10LLL : BST.checkSortedSum false 0 true 16464 T10LLL = (true, 7714155) := by decide +kernel
theorem chk_s10_T10LLR : BST.checkSortedSum true 16464 true 267785 T10LLR = (true, 5786788) := by decide +kernel
theorem chk_s10_T10LL : BST.checkSortedSum false 0 true 267785 T10LL = (true, 13501607) := BST.checkSortedSum_node (by decide +kernel) chk_s10_T10LLL chk_s10_T10LLR (by decide +kernel)
theorem chk_s10_T10LRL : BST.checkSortedSum true 267785 true 532505 T10LRL = (true, 7141444) := by decide +kernel
theorem chk_s10_T10LRR : BST.checkSortedSum true 532505 true 2106377 T10LRR = (true, 5184830) := by decide +kernel
theorem chk_s10_T10LR : BST.checkSortedSum true 267785 true 2106377 T10LR = (true, 12334914) := BST.checkSortedSum_node (by decide +kernel) chk_s10_T10LRL chk_s10_T10LRR (by decide +kernel)
theorem chk_s10_T10L : BST.checkSortedSum false 0 true 2106377 T10L = (true, 25839608) := BST.checkSortedSum_node (by decide +kernel) chk_s10_T10LL chk_s10_T10LR (by decide +kernel)
theorem chk_s10_T10RLL : BST.checkSortedSum true 2106377 true 2371601 T10RLL = (true, 8711881) := by decide +kernel
theorem chk_s10_T10RLR : BST.checkSortedSum true 2371601 true 4235332 T10RLR = (true, 4539112) := by decide +kernel
theorem chk_s10_T10RL : BST.checkSortedSum true 2106377 true 4235332 T10RL = (true, 13294429) := BST.checkSortedSum_node (by decide +kernel) chk_s10_T10RLL chk_s10_T10RLR (by decide +kernel)
theorem chk_s10_T10RRL : BST.checkSortedSum true 4235332 true 17051730 T10RRL = (true, 6276833) := by decide +kernel
theorem chk_s10_T10RRR : BST.checkSortedSum true 17051730 false 0 T10RRR = (true, 4482097) := by decide +kernel
theorem chk_s10_T10RR : BST.checkSortedSum true 4235332 false 0 T10RR = (true, 10794638) := BST.checkSortedSum_node (by decide +kernel) chk_s10_T10RRL chk_s10_T10RRR (by decide +kernel)
theorem chk_s10_T10R : BST.checkSortedSum true 2106377 false 0 T10R = (true, 24104847) := BST.checkSortedSum_node (by decide +kernel) chk_s10_T10RL chk_s10_T10RR (by decide +kernel)
theorem chk_s10_T10 : BST.checkSortedSum false 0 false 0 T10 = (true, 49979642) := BST.checkSortedSum_node (by decide +kernel) chk_s10_T10L chk_s10_T10R (by decide +kernel)
theorem s10 : BST.checkSortedSum false 0 false 0 T10 = (true, 49979642) := chk_s10_T10

theorem chk_s11_T11LL : BST.checkSortedSum false 0 true 16898 T11LL = (true, 36066477) := by decide +kernel
theorem chk_s11_T11LR : BST.checkSortedSum true 16898 true 274528 T11LR = (true, 24941149) := by decide +kernel
theorem chk_s11_T11L : BST.checkSortedSum false 0 true 274528 T11L = (true, 61880176) := BST.checkSortedSum_node (by decide +kernel) chk_s11_T11LL chk_s11_T11LR (by decide +kernel)
theorem chk_s11_T11RL : BST.checkSortedSum true 274528 true 2105370 T11RL = (true, 21573610) := by decide +kernel
theorem chk_s11_T11RR : BST.checkSortedSum true 2105370 false 0 T11RR = (true, 38618683) := by decide +kernel
theorem chk_s11_T11R : BST.checkSortedSum true 274528 false 0 T11R = (true, 60742406) := BST.checkSortedSum_node (by decide +kernel) chk_s11_T11RL chk_s11_T11RR (by decide +kernel)
theorem chk_s11_T11 : BST.checkSortedSum false 0 false 0 T11 = (true, 122623152) := BST.checkSortedSum_node (by decide +kernel) chk_s11_T11L chk_s11_T11R (by decide +kernel)
theorem s11 : BST.checkSortedSum false 0 false 0 T11 = (true, 122623152) := chk_s11_T11

theorem chk_u0_T0 : T0.checkAll (fun k _ => SafeUC9 k) = true := by decide +kernel

theorem chk_p0_T1 : T1.checkAll (fun k w => Safe9 k && okBound9 7 k && predUC T0 k == w) = true := by decide +kernel
theorem p0 : T1.checkAll (fun k w => Safe9 k && okBound9 7 k && predUC T0 k == w) = true := chk_p0_T1

theorem chk_m0_T0 : T0.sumMap (outMassUC 7) = 5 := by decide +kernel
theorem m0 : T0.sumMap (outMassUC 7) = 5 := chk_m0_T0

theorem chk_p1_T2 : T2.checkAll (fun k w => Safe9 k && (if false then okFinal9 k else okBound9 6 k) && predV T1 k == w) = true := by decide +kernel
theorem p1 : T2.checkAll (fun k w => Safe9 k && (if false then okFinal9 k else okBound9 6 k) && predV T1 k == w) = true := chk_p1_T2

theorem chk_m1_T1 : T1.sumMap (outMassV false 6) = 10 := by decide +kernel
theorem m1 : T1.sumMap (outMassV false 6) = 10 := chk_m1_T1

theorem chk_u2_T2 : T2.checkAll (fun k _ => SafeUC9 k) = true := by decide +kernel

theorem chk_p2_T3 : T3.checkAll (fun k w => Safe9 k && okBound9 6 k && predUC T2 k == w) = true := by decide +kernel
theorem p2 : T3.checkAll (fun k w => Safe9 k && okBound9 6 k && predUC T2 k == w) = true := chk_p2_T3

theorem chk_m2_T2 : T2.sumMap (outMassUC 6) = 79 := by decide +kernel
theorem m2 : T2.sumMap (outMassUC 6) = 79 := chk_m2_T2

theorem chk_p3_T4 : T4.checkAll (fun k w => Safe9 k && (if false then okFinal9 k else okBound9 5 k) && predV T3 k == w) = true := by decide +kernel
theorem p3 : T4.checkAll (fun k w => Safe9 k && (if false then okFinal9 k else okBound9 5 k) && predV T3 k == w) = true := chk_p3_T4

theorem chk_m3_T3 : T3.sumMap (outMassV false 5) = 225 := by decide +kernel
theorem m3 : T3.sumMap (outMassV false 5) = 225 := chk_m3_T3

theorem chk_u4_T4 : T4.checkAll (fun k _ => SafeUC9 k) = true := by decide +kernel

theorem chk_p4_T5L : T5L.checkAll (fun k w => Safe9 k && okBound9 5 k && predUC T4 k == w) = true := by decide +kernel
theorem chk_p4_T5R : T5R.checkAll (fun k w => Safe9 k && okBound9 5 k && predUC T4 k == w) = true := by decide +kernel
theorem chk_p4_T5 : T5.checkAll (fun k w => Safe9 k && okBound9 5 k && predUC T4 k == w) = true := BST.checkAll_node (by decide +kernel) chk_p4_T5L chk_p4_T5R
theorem p4 : T5.checkAll (fun k w => Safe9 k && okBound9 5 k && predUC T4 k == w) = true := chk_p4_T5

theorem chk_m4_T4 : T4.sumMap (outMassUC 5) = 2585 := by decide +kernel
theorem m4 : T4.sumMap (outMassUC 5) = 2585 := chk_m4_T4

theorem chk_p5_T6L : T6L.checkAll (fun k w => Safe9 k && (if false then okFinal9 k else okBound9 4 k) && predV T5 k == w) = true := by decide +kernel
theorem chk_p5_T6R : T6R.checkAll (fun k w => Safe9 k && (if false then okFinal9 k else okBound9 4 k) && predV T5 k == w) = true := by decide +kernel
theorem chk_p5_T6 : T6.checkAll (fun k w => Safe9 k && (if false then okFinal9 k else okBound9 4 k) && predV T5 k == w) = true := BST.checkAll_node (by decide +kernel) chk_p5_T6L chk_p5_T6R
theorem p5 : T6.checkAll (fun k w => Safe9 k && (if false then okFinal9 k else okBound9 4 k) && predV T5 k == w) = true := chk_p5_T6

theorem chk_m5_T5L : T5L.sumMap (outMassV false 4) = 3478 := by decide +kernel
theorem chk_m5_T5R : T5R.sumMap (outMassV false 4) = 5662 := by decide +kernel
theorem chk_m5_T5 : T5.sumMap (outMassV false 4) = 9164 := BST.sumMap_node chk_m5_T5L chk_m5_T5R (by decide +kernel)
theorem m5 : T5.sumMap (outMassV false 4) = 9164 := chk_m5_T5

theorem chk_u6_T6L : T6L.checkAll (fun k _ => SafeUC9 k) = true := by decide +kernel
theorem chk_u6_T6R : T6R.checkAll (fun k _ => SafeUC9 k) = true := by decide +kernel
theorem chk_u6_T6 : T6.checkAll (fun k _ => SafeUC9 k) = true := BST.checkAll_node (by decide +kernel) chk_u6_T6L chk_u6_T6R

theorem chk_p6_T7LL : T7LL.checkAll (fun k w => Safe9 k && okBound9 4 k && predUC T6 k == w) = true := by decide +kernel
theorem chk_p6_T7LR : T7LR.checkAll (fun k w => Safe9 k && okBound9 4 k && predUC T6 k == w) = true := by decide +kernel
theorem chk_p6_T7L : T7L.checkAll (fun k w => Safe9 k && okBound9 4 k && predUC T6 k == w) = true := BST.checkAll_node (by decide +kernel) chk_p6_T7LL chk_p6_T7LR
theorem chk_p6_T7RL : T7RL.checkAll (fun k w => Safe9 k && okBound9 4 k && predUC T6 k == w) = true := by decide +kernel
theorem chk_p6_T7RR : T7RR.checkAll (fun k w => Safe9 k && okBound9 4 k && predUC T6 k == w) = true := by decide +kernel
theorem chk_p6_T7R : T7R.checkAll (fun k w => Safe9 k && okBound9 4 k && predUC T6 k == w) = true := BST.checkAll_node (by decide +kernel) chk_p6_T7RL chk_p6_T7RR
theorem chk_p6_T7 : T7.checkAll (fun k w => Safe9 k && okBound9 4 k && predUC T6 k == w) = true := BST.checkAll_node (by decide +kernel) chk_p6_T7L chk_p6_T7R
theorem p6 : T7.checkAll (fun k w => Safe9 k && okBound9 4 k && predUC T6 k == w) = true := chk_p6_T7

theorem chk_m6_T6L : T6L.sumMap (outMassUC 4) = 73250 := by decide +kernel
theorem chk_m6_T6R : T6R.sumMap (outMassUC 4) = 69567 := by decide +kernel
theorem chk_m6_T6 : T6.sumMap (outMassUC 4) = 143409 := BST.sumMap_node chk_m6_T6L chk_m6_T6R (by decide +kernel)
theorem m6 : T6.sumMap (outMassUC 4) = 143409 := chk_m6_T6

theorem chk_p7_T8LLL : T8LLL.checkAll (fun k w => Safe9 k && (if false then okFinal9 k else okBound9 3 k) && predV T7 k == w) = true := by decide +kernel
theorem chk_p7_T8LLR : T8LLR.checkAll (fun k w => Safe9 k && (if false then okFinal9 k else okBound9 3 k) && predV T7 k == w) = true := by decide +kernel
theorem chk_p7_T8LL : T8LL.checkAll (fun k w => Safe9 k && (if false then okFinal9 k else okBound9 3 k) && predV T7 k == w) = true := BST.checkAll_node (by decide +kernel) chk_p7_T8LLL chk_p7_T8LLR
theorem chk_p7_T8LRL : T8LRL.checkAll (fun k w => Safe9 k && (if false then okFinal9 k else okBound9 3 k) && predV T7 k == w) = true := by decide +kernel
theorem chk_p7_T8LRR : T8LRR.checkAll (fun k w => Safe9 k && (if false then okFinal9 k else okBound9 3 k) && predV T7 k == w) = true := by decide +kernel
theorem chk_p7_T8LR : T8LR.checkAll (fun k w => Safe9 k && (if false then okFinal9 k else okBound9 3 k) && predV T7 k == w) = true := BST.checkAll_node (by decide +kernel) chk_p7_T8LRL chk_p7_T8LRR
theorem chk_p7_T8L : T8L.checkAll (fun k w => Safe9 k && (if false then okFinal9 k else okBound9 3 k) && predV T7 k == w) = true := BST.checkAll_node (by decide +kernel) chk_p7_T8LL chk_p7_T8LR
theorem chk_p7_T8RLL : T8RLL.checkAll (fun k w => Safe9 k && (if false then okFinal9 k else okBound9 3 k) && predV T7 k == w) = true := by decide +kernel
theorem chk_p7_T8RLR : T8RLR.checkAll (fun k w => Safe9 k && (if false then okFinal9 k else okBound9 3 k) && predV T7 k == w) = true := by decide +kernel
theorem chk_p7_T8RL : T8RL.checkAll (fun k w => Safe9 k && (if false then okFinal9 k else okBound9 3 k) && predV T7 k == w) = true := BST.checkAll_node (by decide +kernel) chk_p7_T8RLL chk_p7_T8RLR
theorem chk_p7_T8RRL : T8RRL.checkAll (fun k w => Safe9 k && (if false then okFinal9 k else okBound9 3 k) && predV T7 k == w) = true := by decide +kernel
theorem chk_p7_T8RRR : T8RRR.checkAll (fun k w => Safe9 k && (if false then okFinal9 k else okBound9 3 k) && predV T7 k == w) = true := by decide +kernel
theorem chk_p7_T8RR : T8RR.checkAll (fun k w => Safe9 k && (if false then okFinal9 k else okBound9 3 k) && predV T7 k == w) = true := BST.checkAll_node (by decide +kernel) chk_p7_T8RRL chk_p7_T8RRR
theorem chk_p7_T8R : T8R.checkAll (fun k w => Safe9 k && (if false then okFinal9 k else okBound9 3 k) && predV T7 k == w) = true := BST.checkAll_node (by decide +kernel) chk_p7_T8RL chk_p7_T8RR
theorem chk_p7_T8 : T8.checkAll (fun k w => Safe9 k && (if false then okFinal9 k else okBound9 3 k) && predV T7 k == w) = true := BST.checkAll_node (by decide +kernel) chk_p7_T8L chk_p7_T8R
theorem p7 : T8.checkAll (fun k w => Safe9 k && (if false then okFinal9 k else okBound9 3 k) && predV T7 k == w) = true := chk_p7_T8

theorem chk_m7_T7LL : T7LL.sumMap (outMassV false 3) = 91940 := by decide +kernel
theorem chk_m7_T7LR : T7LR.sumMap (outMassV false 3) = 169010 := by decide +kernel
theorem chk_m7_T7L : T7L.sumMap (outMassV false 3) = 262806 := BST.sumMap_node chk_m7_T7LL chk_m7_T7LR (by decide +kernel)
theorem chk_m7_T7RL : T7RL.sumMap (outMassV false 3) = 150592 := by decide +kernel
theorem chk_m7_T7RR : T7RR.sumMap (outMassV false 3) = 177289 := by decide +kernel
theorem chk_m7_T7R : T7R.sumMap (outMassV false 3) = 328036 := BST.sumMap_node chk_m7_T7RL chk_m7_T7RR (by decide +kernel)
theorem chk_m7_T7 : T7.sumMap (outMassV false 3) = 591760 := BST.sumMap_node chk_m7_T7L chk_m7_T7R (by decide +kernel)
theorem m7 : T7.sumMap (outMassV false 3) = 591760 := chk_m7_T7

theorem chk_u8_T8LLL : T8LLL.checkAll (fun k _ => SafeUC9 k) = true := by decide +kernel
theorem chk_u8_T8LLR : T8LLR.checkAll (fun k _ => SafeUC9 k) = true := by decide +kernel
theorem chk_u8_T8LL : T8LL.checkAll (fun k _ => SafeUC9 k) = true := BST.checkAll_node (by decide +kernel) chk_u8_T8LLL chk_u8_T8LLR
theorem chk_u8_T8LRL : T8LRL.checkAll (fun k _ => SafeUC9 k) = true := by decide +kernel
theorem chk_u8_T8LRR : T8LRR.checkAll (fun k _ => SafeUC9 k) = true := by decide +kernel
theorem chk_u8_T8LR : T8LR.checkAll (fun k _ => SafeUC9 k) = true := BST.checkAll_node (by decide +kernel) chk_u8_T8LRL chk_u8_T8LRR
theorem chk_u8_T8L : T8L.checkAll (fun k _ => SafeUC9 k) = true := BST.checkAll_node (by decide +kernel) chk_u8_T8LL chk_u8_T8LR
theorem chk_u8_T8RLL : T8RLL.checkAll (fun k _ => SafeUC9 k) = true := by decide +kernel
theorem chk_u8_T8RLR : T8RLR.checkAll (fun k _ => SafeUC9 k) = true := by decide +kernel
theorem chk_u8_T8RL : T8RL.checkAll (fun k _ => SafeUC9 k) = true := BST.checkAll_node (by decide +kernel) chk_u8_T8RLL chk_u8_T8RLR
theorem chk_u8_T8RRL : T8RRL.checkAll (fun k _ => SafeUC9 k) = true := by decide +kernel
theorem chk_u8_T8RRR : T8RRR.checkAll (fun k _ => SafeUC9 k) = true := by decide +kernel
theorem chk_u8_T8RR : T8RR.checkAll (fun k _ => SafeUC9 k) = true := BST.checkAll_node (by decide +kernel) chk_u8_T8RRL chk_u8_T8RRR
theorem chk_u8_T8R : T8R.checkAll (fun k _ => SafeUC9 k) = true := BST.checkAll_node (by decide +kernel) chk_u8_T8RL chk_u8_T8RR
theorem chk_u8_T8 : T8.checkAll (fun k _ => SafeUC9 k) = true := BST.checkAll_node (by decide +kernel) chk_u8_T8L chk_u8_T8R

theorem chk_p8_T9LLLL : T9LLLL.checkAll (fun k w => Safe9 k && okBound9 3 k && predUC T8 k == w) = true := by decide +kernel
theorem chk_p8_T9LLLR : T9LLLR.checkAll (fun k w => Safe9 k && okBound9 3 k && predUC T8 k == w) = true := by decide +kernel
theorem chk_p8_T9LLL : T9LLL.checkAll (fun k w => Safe9 k && okBound9 3 k && predUC T8 k == w) = true := BST.checkAll_node (by decide +kernel) chk_p8_T9LLLL chk_p8_T9LLLR
theorem chk_p8_T9LLRL : T9LLRL.checkAll (fun k w => Safe9 k && okBound9 3 k && predUC T8 k == w) = true := by decide +kernel
theorem chk_p8_T9LLRR : T9LLRR.checkAll (fun k w => Safe9 k && okBound9 3 k && predUC T8 k == w) = true := by decide +kernel
theorem chk_p8_T9LLR : T9LLR.checkAll (fun k w => Safe9 k && okBound9 3 k && predUC T8 k == w) = true := BST.checkAll_node (by decide +kernel) chk_p8_T9LLRL chk_p8_T9LLRR
theorem chk_p8_T9LL : T9LL.checkAll (fun k w => Safe9 k && okBound9 3 k && predUC T8 k == w) = true := BST.checkAll_node (by decide +kernel) chk_p8_T9LLL chk_p8_T9LLR
theorem chk_p8_T9LRLL : T9LRLL.checkAll (fun k w => Safe9 k && okBound9 3 k && predUC T8 k == w) = true := by decide +kernel
theorem chk_p8_T9LRLR : T9LRLR.checkAll (fun k w => Safe9 k && okBound9 3 k && predUC T8 k == w) = true := by decide +kernel
theorem chk_p8_T9LRL : T9LRL.checkAll (fun k w => Safe9 k && okBound9 3 k && predUC T8 k == w) = true := BST.checkAll_node (by decide +kernel) chk_p8_T9LRLL chk_p8_T9LRLR
theorem chk_p8_T9LRRL : T9LRRL.checkAll (fun k w => Safe9 k && okBound9 3 k && predUC T8 k == w) = true := by decide +kernel
theorem chk_p8_T9LRRR : T9LRRR.checkAll (fun k w => Safe9 k && okBound9 3 k && predUC T8 k == w) = true := by decide +kernel
theorem chk_p8_T9LRR : T9LRR.checkAll (fun k w => Safe9 k && okBound9 3 k && predUC T8 k == w) = true := BST.checkAll_node (by decide +kernel) chk_p8_T9LRRL chk_p8_T9LRRR
theorem chk_p8_T9LR : T9LR.checkAll (fun k w => Safe9 k && okBound9 3 k && predUC T8 k == w) = true := BST.checkAll_node (by decide +kernel) chk_p8_T9LRL chk_p8_T9LRR
theorem chk_p8_T9L : T9L.checkAll (fun k w => Safe9 k && okBound9 3 k && predUC T8 k == w) = true := BST.checkAll_node (by decide +kernel) chk_p8_T9LL chk_p8_T9LR
theorem chk_p8_T9RLLL : T9RLLL.checkAll (fun k w => Safe9 k && okBound9 3 k && predUC T8 k == w) = true := by decide +kernel
theorem chk_p8_T9RLLR : T9RLLR.checkAll (fun k w => Safe9 k && okBound9 3 k && predUC T8 k == w) = true := by decide +kernel
theorem chk_p8_T9RLL : T9RLL.checkAll (fun k w => Safe9 k && okBound9 3 k && predUC T8 k == w) = true := BST.checkAll_node (by decide +kernel) chk_p8_T9RLLL chk_p8_T9RLLR
theorem chk_p8_T9RLRL : T9RLRL.checkAll (fun k w => Safe9 k && okBound9 3 k && predUC T8 k == w) = true := by decide +kernel
theorem chk_p8_T9RLRR : T9RLRR.checkAll (fun k w => Safe9 k && okBound9 3 k && predUC T8 k == w) = true := by decide +kernel
theorem chk_p8_T9RLR : T9RLR.checkAll (fun k w => Safe9 k && okBound9 3 k && predUC T8 k == w) = true := BST.checkAll_node (by decide +kernel) chk_p8_T9RLRL chk_p8_T9RLRR
theorem chk_p8_T9RL : T9RL.checkAll (fun k w => Safe9 k && okBound9 3 k && predUC T8 k == w) = true := BST.checkAll_node (by decide +kernel) chk_p8_T9RLL chk_p8_T9RLR
theorem chk_p8_T9RRLL : T9RRLL.checkAll (fun k w => Safe9 k && okBound9 3 k && predUC T8 k == w) = true := by decide +kernel
theorem chk_p8_T9RRLR : T9RRLR.checkAll (fun k w => Safe9 k && okBound9 3 k && predUC T8 k == w) = true := by decide +kernel
theorem chk_p8_T9RRL : T9RRL.checkAll (fun k w => Safe9 k && okBound9 3 k && predUC T8 k == w) = true := BST.checkAll_node (by decide +kernel) chk_p8_T9RRLL chk_p8_T9RRLR
theorem chk_p8_T9RRRL : T9RRRL.checkAll (fun k w => Safe9 k && okBound9 3 k && predUC T8 k == w) = true := by decide +kernel
theorem chk_p8_T9RRRR : T9RRRR.checkAll (fun k w => Safe9 k && okBound9 3 k && predUC T8 k == w) = true := by decide +kernel
theorem chk_p8_T9RRR : T9RRR.checkAll (fun k w => Safe9 k && okBound9 3 k && predUC T8 k == w) = true := BST.checkAll_node (by decide +kernel) chk_p8_T9RRRL chk_p8_T9RRRR
theorem chk_p8_T9RR : T9RR.checkAll (fun k w => Safe9 k && okBound9 3 k && predUC T8 k == w) = true := BST.checkAll_node (by decide +kernel) chk_p8_T9RRL chk_p8_T9RRR
theorem chk_p8_T9R : T9R.checkAll (fun k w => Safe9 k && okBound9 3 k && predUC T8 k == w) = true := BST.checkAll_node (by decide +kernel) chk_p8_T9RL chk_p8_T9RR
theorem chk_p8_T9 : T9.checkAll (fun k w => Safe9 k && okBound9 3 k && predUC T8 k == w) = true := BST.checkAll_node (by decide +kernel) chk_p8_T9L chk_p8_T9R
theorem p8 : T9.checkAll (fun k w => Safe9 k && okBound9 3 k && predUC T8 k == w) = true := chk_p8_T9

theorem chk_m8_T8LLL : T8LLL.sumMap (outMassUC 3) = 1731870 := by decide +kernel
theorem chk_m8_T8LLR : T8LLR.sumMap (outMassUC 3) = 1420561 := by decide +kernel
theorem chk_m8_T8LL : T8LL.sumMap (outMassUC 3) = 3157221 := BST.sumMap_node chk_m8_T8LLL chk_m8_T8LLR (by decide +kernel)
theorem chk_m8_T8LRL : T8LRL.sumMap (outMassUC 3) = 1655556 := by decide +kernel
theorem chk_m8_T8LRR : T8LRR.sumMap (outMassUC 3) = 1962664 := by decide +kernel
theorem chk_m8_T8LR : T8LR.sumMap (outMassUC 3) = 3623324 := BST.sumMap_node chk_m8_T8LRL chk_m8_T8LRR (by decide +kernel)
theorem chk_m8_T8L : T8L.sumMap (outMassUC 3) = 6780800 := BST.sumMap_node chk_m8_T8LL chk_m8_T8LR (by decide +kernel)
theorem chk_m8_T8RLL : T8RLL.sumMap (outMassUC 3) = 1431808 := by decide +kernel
theorem chk_m8_T8RLR : T8RLR.sumMap (outMassUC 3) = 1469147 := by decide +kernel
theorem chk_m8_T8RL : T8RL.sumMap (outMassUC 3) = 2985606 := BST.sumMap_node chk_m8_T8RLL chk_m8_T8RLR (by decide +kernel)
theorem chk_m8_T8RRL : T8RRL.sumMap (outMassUC 3) = 1474954 := by decide +kernel
theorem chk_m8_T8RRR : T8RRR.sumMap (outMassUC 3) = 497542 := by decide +kernel
theorem chk_m8_T8RR : T8RR.sumMap (outMassUC 3) = 1976968 := BST.sumMap_node chk_m8_T8RRL chk_m8_T8RRR (by decide +kernel)
theorem chk_m8_T8R : T8R.sumMap (outMassUC 3) = 4964324 := BST.sumMap_node chk_m8_T8RL chk_m8_T8RR (by decide +kernel)
theorem chk_m8_T8 : T8.sumMap (outMassUC 3) = 11842942 := BST.sumMap_node chk_m8_T8L chk_m8_T8R (by decide +kernel)
theorem m8 : T8.sumMap (outMassUC 3) = 11842942 := chk_m8_T8

theorem chk_p9_T10LLL : T10LLL.checkAll (fun k w => Safe9 k && (if false then okFinal9 k else okBound9 2 k) && predV T9 k == w) = true := by decide +kernel
theorem chk_p9_T10LLR : T10LLR.checkAll (fun k w => Safe9 k && (if false then okFinal9 k else okBound9 2 k) && predV T9 k == w) = true := by decide +kernel
theorem chk_p9_T10LL : T10LL.checkAll (fun k w => Safe9 k && (if false then okFinal9 k else okBound9 2 k) && predV T9 k == w) = true := BST.checkAll_node (by decide +kernel) chk_p9_T10LLL chk_p9_T10LLR
theorem chk_p9_T10LRL : T10LRL.checkAll (fun k w => Safe9 k && (if false then okFinal9 k else okBound9 2 k) && predV T9 k == w) = true := by decide +kernel
theorem chk_p9_T10LRR : T10LRR.checkAll (fun k w => Safe9 k && (if false then okFinal9 k else okBound9 2 k) && predV T9 k == w) = true := by decide +kernel
theorem chk_p9_T10LR : T10LR.checkAll (fun k w => Safe9 k && (if false then okFinal9 k else okBound9 2 k) && predV T9 k == w) = true := BST.checkAll_node (by decide +kernel) chk_p9_T10LRL chk_p9_T10LRR
theorem chk_p9_T10L : T10L.checkAll (fun k w => Safe9 k && (if false then okFinal9 k else okBound9 2 k) && predV T9 k == w) = true := BST.checkAll_node (by decide +kernel) chk_p9_T10LL chk_p9_T10LR
theorem chk_p9_T10RLL : T10RLL.checkAll (fun k w => Safe9 k && (if false then okFinal9 k else okBound9 2 k) && predV T9 k == w) = true := by decide +kernel
theorem chk_p9_T10RLR : T10RLR.checkAll (fun k w => Safe9 k && (if false then okFinal9 k else okBound9 2 k) && predV T9 k == w) = true := by decide +kernel
theorem chk_p9_T10RL : T10RL.checkAll (fun k w => Safe9 k && (if false then okFinal9 k else okBound9 2 k) && predV T9 k == w) = true := BST.checkAll_node (by decide +kernel) chk_p9_T10RLL chk_p9_T10RLR
theorem chk_p9_T10RRL : T10RRL.checkAll (fun k w => Safe9 k && (if false then okFinal9 k else okBound9 2 k) && predV T9 k == w) = true := by decide +kernel
theorem chk_p9_T10RRR : T10RRR.checkAll (fun k w => Safe9 k && (if false then okFinal9 k else okBound9 2 k) && predV T9 k == w) = true := by decide +kernel
theorem chk_p9_T10RR : T10RR.checkAll (fun k w => Safe9 k && (if false then okFinal9 k else okBound9 2 k) && predV T9 k == w) = true := BST.checkAll_node (by decide +kernel) chk_p9_T10RRL chk_p9_T10RRR
theorem chk_p9_T10R : T10R.checkAll (fun k w => Safe9 k && (if false then okFinal9 k else okBound9 2 k) && predV T9 k == w) = true := BST.checkAll_node (by decide +kernel) chk_p9_T10RL chk_p9_T10RR
theorem chk_p9_T10 : T10.checkAll (fun k w => Safe9 k && (if false then okFinal9 k else okBound9 2 k) && predV T9 k == w) = true := BST.checkAll_node (by decide +kernel) chk_p9_T10L chk_p9_T10R
theorem p9 : T10.checkAll (fun k w => Safe9 k && (if false then okFinal9 k else okBound9 2 k) && predV T9 k == w) = true := chk_p9_T10

theorem chk_m9_T9LLLL : T9LLLL.sumMap (outMassV false 2) = 1431443 := by decide +kernel
theorem chk_m9_T9LLLR : T9LLLR.sumMap (outMassV false 2) = 1655239 := by decide +kernel
theorem chk_m9_T9LLL : T9LLL.sumMap (outMassV false 2) = 3089586 := BST.sumMap_node chk_m9_T9LLLL chk_m9_T9LLLR (by decide +kernel)
theorem chk_m9_T9LLRL : T9LLRL.sumMap (outMassV false 2) = 1773652 := by decide +kernel
theorem chk_m9_T9LLRR : T9LLRR.sumMap (outMassV false 2) = 4327474 := by decide +kernel
theorem chk_m9_T9LLR : T9LLR.sumMap (outMassV false 2) = 6101246 := BST.sumMap_node chk_m9_T9LLRL chk_m9_T9LLRR (by decide +kernel)
theorem chk_m9_T9LL : T9LL.sumMap (outMassV false 2) = 9216536 := BST.sumMap_node chk_m9_T9LLL chk_m9_T9LLR (by decide +kernel)
theorem chk_m9_T9LRLL : T9LRLL.sumMap (outMassV false 2) = 2160734 := by decide +kernel
theorem chk_m9_T9LRLR : T9LRLR.sumMap (outMassV false 2) = 1406370 := by decide +kernel
theorem chk_m9_T9LRL : T9LRL.sumMap (outMassV false 2) = 3579632 := BST.sumMap_node chk_m9_T9LRLL chk_m9_T9LRLR (by decide +kernel)
theorem chk_m9_T9LRRL : T9LRRL.sumMap (outMassV false 2) = 6042384 := by decide +kernel
theorem chk_m9_T9LRRR : T9LRRR.sumMap (outMassV false 2) = 4001484 := by decide +kernel
theorem chk_m9_T9LRR : T9LRR.sumMap (outMassV false 2) = 10048518 := BST.sumMap_node chk_m9_T9LRRL chk_m9_T9LRRR (by decide +kernel)
theorem chk_m9_T9LR : T9LR.sumMap (outMassV false 2) = 13635442 := BST.sumMap_node chk_m9_T9LRL chk_m9_T9LRR (by decide +kernel)
theorem chk_m9_T9L : T9L.sumMap (outMassV false 2) = 22868682 := BST.sumMap_node chk_m9_T9LL chk_m9_T9LR (by decide +kernel)
theorem chk_m9_T9RLLL : T9RLLL.sumMap (outMassV false 2) = 2788653 := by decide +kernel
theorem chk_m9_T9RLLR : T9RLLR.sumMap (outMassV false 2) = 2812605 := by decide +kernel
theorem chk_m9_T9RLL : T9RLL.sumMap (outMassV false 2) = 5650494 := BST.sumMap_node chk_m9_T9RLLL chk_m9_T9RLLR (by decide +kernel)
theorem chk_m9_T9RLRL : T9RLRL.sumMap (outMassV false 2) = 3540621 := by decide +kernel
theorem chk_m9_T9RLRR : T9RLRR.sumMap (outMassV false 2) = 3716186 := by decide +kernel
theorem chk_m9_T9RLR : T9RLR.sumMap (outMassV false 2) = 7279727 := BST.sumMap_node chk_m9_T9RLRL chk_m9_T9RLRR (by decide +kernel)
theorem chk_m9_T9RL : T9RL.sumMap (outMassV false 2) = 12930461 := BST.sumMap_node chk_m9_T9RLL chk_m9_T9RLR (by decide +kernel)
theorem chk_m9_T9RRLL : T9RRLL.sumMap (outMassV false 2) = 3867913 := by decide +kernel
theorem chk_m9_T9RRLR : T9RRLR.sumMap (outMassV false 2) = 6154371 := by decide +kernel
theorem chk_m9_T9RRL : T9RRL.sumMap (outMassV false 2) = 10039339 := BST.sumMap_node chk_m9_T9RRLL chk_m9_T9RRLR (by decide +kernel)
theorem chk_m9_T9RRRL : T9RRRL.sumMap (outMassV false 2) = 2388474 := by decide +kernel
theorem chk_m9_T9RRRR : T9RRRR.sumMap (outMassV false 2) = 1495484 := by decide +kernel
theorem chk_m9_T9RRR : T9RRR.sumMap (outMassV false 2) = 3938838 := BST.sumMap_node chk_m9_T9RRRL chk_m9_T9RRRR (by decide +kernel)
theorem chk_m9_T9RR : T9RR.sumMap (outMassV false 2) = 14062241 := BST.sumMap_node chk_m9_T9RRL chk_m9_T9RRR (by decide +kernel)
theorem chk_m9_T9R : T9R.sumMap (outMassV false 2) = 27019952 := BST.sumMap_node chk_m9_T9RL chk_m9_T9RR (by decide +kernel)
theorem chk_m9_T9 : T9.sumMap (outMassV false 2) = 49979642 := BST.sumMap_node chk_m9_T9L chk_m9_T9R (by decide +kernel)
theorem m9 : T9.sumMap (outMassV false 2) = 49979642 := chk_m9_T9

theorem chk_p10_T11LL : T11LL.checkAll (fun k w => Safe9 k && (if true then okFinal9 k else okBound9 1 k) && predV T10 k == w) = true := by decide +kernel
theorem chk_p10_T11LR : T11LR.checkAll (fun k w => Safe9 k && (if true then okFinal9 k else okBound9 1 k) && predV T10 k == w) = true := by decide +kernel
theorem chk_p10_T11L : T11L.checkAll (fun k w => Safe9 k && (if true then okFinal9 k else okBound9 1 k) && predV T10 k == w) = true := BST.checkAll_node (by decide +kernel) chk_p10_T11LL chk_p10_T11LR
theorem chk_p10_T11RL : T11RL.checkAll (fun k w => Safe9 k && (if true then okFinal9 k else okBound9 1 k) && predV T10 k == w) = true := by decide +kernel
theorem chk_p10_T11RR : T11RR.checkAll (fun k w => Safe9 k && (if true then okFinal9 k else okBound9 1 k) && predV T10 k == w) = true := by decide +kernel
theorem chk_p10_T11R : T11R.checkAll (fun k w => Safe9 k && (if true then okFinal9 k else okBound9 1 k) && predV T10 k == w) = true := BST.checkAll_node (by decide +kernel) chk_p10_T11RL chk_p10_T11RR
theorem chk_p10_T11 : T11.checkAll (fun k w => Safe9 k && (if true then okFinal9 k else okBound9 1 k) && predV T10 k == w) = true := BST.checkAll_node (by decide +kernel) chk_p10_T11L chk_p10_T11R
theorem p10 : T11.checkAll (fun k w => Safe9 k && (if true then okFinal9 k else okBound9 1 k) && predV T10 k == w) = true := chk_p10_T11

theorem chk_m10_T10LLL : T10LLL.sumMap (outMassV true 1) = 11297172 := by decide +kernel
theorem chk_m10_T10LLR : T10LLR.sumMap (outMassV true 1) = 11565162 := by decide +kernel
theorem chk_m10_T10LL : T10LL.sumMap (outMassV true 1) = 22863662 := BST.sumMap_node chk_m10_T10LLL chk_m10_T10LLR (by decide +kernel)
theorem chk_m10_T10LRL : T10LRL.sumMap (outMassV true 1) = 22487768 := by decide +kernel
theorem chk_m10_T10LRR : T10LRR.sumMap (outMassV true 1) = 13754428 := by decide +kernel
theorem chk_m10_T10LR : T10LR.sumMap (outMassV true 1) = 36259476 := BST.sumMap_node chk_m10_T10LRL chk_m10_T10LRR (by decide +kernel)
theorem chk_m10_T10L : T10L.sumMap (outMassV true 1) = 59129312 := BST.sumMap_node chk_m10_T10LL chk_m10_T10LR (by decide +kernel)
theorem chk_m10_T10RLL : T10RLL.sumMap (outMassV true 1) = 27628754 := by decide +kernel
theorem chk_m10_T10RLR : T10RLR.sumMap (outMassV true 1) = 14527840 := by decide +kernel
theorem chk_m10_T10RL : T10RL.sumMap (outMassV true 1) = 42243466 := BST.sumMap_node chk_m10_T10RLL chk_m10_T10RLR (by decide +kernel)
theorem chk_m10_T10RRL : T10RRL.sumMap (outMassV true 1) = 12925430 := by decide +kernel
theorem chk_m10_T10RRR : T10RRR.sumMap (outMassV true 1) = 8120034 := by decide +kernel
theorem chk_m10_T10RR : T10RR.sumMap (outMassV true 1) = 21116880 := BST.sumMap_node chk_m10_T10RRL chk_m10_T10RRR (by decide +kernel)
theorem chk_m10_T10R : T10R.sumMap (outMassV true 1) = 63423466 := BST.sumMap_node chk_m10_T10RL chk_m10_T10RR (by decide +kernel)
theorem chk_m10_T10 : T10.sumMap (outMassV true 1) = 122623152 := BST.sumMap_node chk_m10_T10L chk_m10_T10R (by decide +kernel)
theorem m10 : T10.sumMap (outMassV true 1) = 122623152 := chk_m10_T10

theorem chk_h3_eval_T11LL : T11LL.sumMap (fun k w => w * clsKey9 k) = 4314295848 := by decide +kernel
theorem chk_h3_eval_T11LR : T11LR.sumMap (fun k w => w * clsKey9 k) = 1645346304 := by decide +kernel
theorem chk_h3_eval_T11L : T11L.sumMap (fun k w => w * clsKey9 k) = 5959642152 := BST.sumMap_node chk_h3_eval_T11LL chk_h3_eval_T11LR (by decide +kernel)
theorem chk_h3_eval_T11RL : T11RL.sumMap (fun k w => w * clsKey9 k) = 950113116 := by decide +kernel
theorem chk_h3_eval_T11RR : T11RR.sumMap (fun k w => w * clsKey9 k) = 2014007580 := by decide +kernel
theorem chk_h3_eval_T11R : T11R.sumMap (fun k w => w * clsKey9 k) = 3096147816 := BST.sumMap_node chk_h3_eval_T11RL chk_h3_eval_T11RR (by decide +kernel)
theorem chk_h3_eval_T11 : T11.sumMap (fun k w => w * clsKey9 k) = 9055789968 := BST.sumMap_node chk_h3_eval_T11L chk_h3_eval_T11R (by decide +kernel)
theorem h3_eval : T11.sumMap (fun k w => w * clsKey9 k) = 9055789968 := chk_h3_eval_T11

end A179967H3Cert
