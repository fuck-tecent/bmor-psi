import Conjectures.Cuts.Task4791bc7b846a11d507c88136.BaseRank1

namespace Task4791Rank
open Low43 Low43.LogShort Low43.Density Low43.SharpLong Low43.Rank Low43.CRTBase
private def rankV_2451570 : ℕ → ℕ → ℕ := (stepFast 2 23 1 (stepFast 2 19 1 (stepFast 2 17 1 (stepFast 2 11 1 (stepFast 2 5 1 (stepFast 2 3 1 (rank0 2)))))))
private theorem correctV_2451570 : RankCorrect 2 2451570 rankV_2451570 := by
  have a0 := initial (q := 2) (by decide)
  have a1 := extendFast (p := 3) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a0
  have a2 := extendFast (p := 5) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a1
  have a3 := extendFast (p := 11) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a2
  have a4 := extendFast (p := 17) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a3
  have a5 := extendFast (p := 19) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a4
  have a6 := extendFast (p := 23) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a5
  exact a6
-- 一个分段的输入、输出都是精确的前缀计数。所有分段都由内核独立核验。
private structure WheelPlan where
  w : ℕ
  len : ℕ
  v : ℕ
  ph : ℕ
  lo : ℕ
  hi : ℕ
  fixed : List ℕ
  varying : List ℕ

private def runSegment (s : WheelPlan) (n start c : ℕ) : Option ℕ :=
  wheelChunkLoop s.w s.len s.v s.ph s.lo s.hi (Low43.HistLanes.ones s.w s.len)
    (sieve s.w s.len s.fixed) (s.ph * Low43.HistLanes.prefixW s.w s.len (Low43.HistLanes.ones s.w s.len))
    (Low43.HistLanes.ones s.w s.len * (1 <<< (s.w - 1))) (mkMarks s.w s.len s.varying) n start c

-- 拼接时仅需比较边界索引，避免为判断两个类型相等再次展开整段计算。
private structure Segment (s : WheelPlan) (n start c last : ℕ) : Prop where
  checked : runSegment s n start c = some last

private theorem joinSegments {s : WheelPlan} {n m start c mid last : ℕ}
    (first : Segment s n start c mid)
    (second : Segment s m (start + n * s.len) mid last) :
    Segment s (n + m) start c last := by
  obtain ⟨left⟩ := first
  obtain ⟨right⟩ := second
  constructor
  unfold runSegment at *
  induction n generalizing start c with
  | zero =>
    simp only [wheelChunkLoop, Option.some.injEq] at left
    simpa only [Nat.zero_add, Nat.zero_mul, Nat.add_zero, left] using right
  | succ n ih =>
    rw [Nat.succ_add, wheelChunkLoop]
    rw [wheelChunkLoop] at left
    split at left
    · contradiction
    · apply ih left
      rw [Nat.succ_mul, ← Nat.add_assoc, Nat.add_right_comm] at right
      exact right

private theorem finishWheel (s : WheelPlan) (hrem : Nat.mod s.v s.len = 0)
    (allSegments : Segment s (s.v / s.len) 0 0 s.ph) :
    wheelChunkTest s.w s.len s.v s.ph s.lo s.hi s.fixed s.varying = true := by
  obtain ⟨check⟩ := allSegments
  unfold wheelChunkTest
  unfold runSegment at check
  simp only [hrem, beq_self_eq_true, ↓reduceIte, check]

private def plan2624622 : WheelPlan :=
  ⟨40, 124982, 2624622, 570240, 24144054, 24714294, [2, 11, 13, 19, 23], [3, 7]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def seg2624622_0 : PLift (Segment plan2624622 21 0 0 570240) :=
  ⟨⟨by decide +kernel⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bounds_2624622 : CRTBase.Bounds 2624622 570240 24144054 24714294 :=
  bounds_of_wheelChunks (w := 40) (chunkLen := 124982)
    (psFixed := [2, 11, 13, 19, 23]) (psVar := [3, 7])
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (finishWheel plan2624622 (by decide) seg2624622_0.down)
private def rankV_2624622 : ℕ → ℕ → ℕ := (stepFast 2 23 1 (stepFast 2 19 1 (stepFast 2 13 1 (stepFast 2 11 1 (stepFast 2 7 1 (stepFast 2 3 1 (rank0 2)))))))
private theorem correctV_2624622 : RankCorrect 2 2624622 rankV_2624622 := by
  have a0 := initial (q := 2) (by decide)
  have a1 := extendFast (p := 3) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a0
  have a2 := extendFast (p := 7) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a1
  have a3 := extendFast (p := 11) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a2
  have a4 := extendFast (p := 13) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a3
  have a5 := extendFast (p := 19) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a4
  have a6 := extendFast (p := 23) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a5
  exact a6
private def plan2897310 : WheelPlan :=
  ⟨40, 125970, 2897310, 608256, 23337870, 23946126, [2, 3, 5, 13, 17, 19], [23]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def seg2897310_0 : PLift (Segment plan2897310 23 0 0 608256) :=
  ⟨⟨by decide +kernel⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bounds_2897310 : CRTBase.Bounds 2897310 608256 23337870 23946126 :=
  bounds_of_wheelChunks (w := 40) (chunkLen := 125970)
    (psFixed := [2, 3, 5, 13, 17, 19]) (psVar := [23])
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (finishWheel plan2897310 (by decide) seg2897310_0.down)
private def rankV_2897310 : ℕ → ℕ → ℕ := (stepFast 2 23 1 (stepFast 2 19 1 (stepFast 2 17 1 (stepFast 2 13 1 (stepFast 2 5 1 (stepFast 2 3 1 (rank0 2)))))))
private theorem correctV_2897310 : RankCorrect 2 2897310 rankV_2897310 := by
  have a0 := initial (q := 2) (by decide)
  have a1 := extendFast (p := 3) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a0
  have a2 := extendFast (p := 5) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a1
  have a3 := extendFast (p := 13) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a2
  have a4 := extendFast (p := 17) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a3
  have a5 := extendFast (p := 19) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a4
  have a6 := extendFast (p := 23) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a5
  exact a6
private def plan3233230 : WheelPlan :=
  ⟨40, 124355, 3233230, 829440, 23848670, 24678110, [5, 7, 11, 17, 19], [2, 13]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def seg3233230_0 : PLift (Segment plan3233230 24 0 0 765637) :=
  ⟨⟨by decide +kernel⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def seg3233230_24 : PLift (Segment plan3233230 2 2984520 765637 829440) :=
  ⟨⟨by decide +kernel⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bounds_3233230 : CRTBase.Bounds 3233230 829440 23848670 24678110 :=
  bounds_of_wheelChunks (w := 40) (chunkLen := 124355)
    (psFixed := [5, 7, 11, 17, 19]) (psVar := [2, 13])
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (finishWheel plan3233230 (by decide) (joinSegments seg3233230_0.down seg3233230_24.down))
private def rankV_3233230 : ℕ → ℕ → ℕ := (stepFast 2 19 1 (stepFast 2 17 1 (stepFast 2 13 1 (stepFast 2 11 1 (stepFast 2 7 1 (stepFast 2 5 1 (rank0 2)))))))
private theorem correctV_3233230 : RankCorrect 2 3233230 rankV_3233230 := by
  have a0 := initial (q := 2) (by decide)
  have a1 := extendFast (p := 5) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a0
  have a2 := extendFast (p := 7) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a1
  have a3 := extendFast (p := 11) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a2
  have a4 := extendFast (p := 13) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a3
  have a5 := extendFast (p := 17) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a4
  have a6 := extendFast (p := 19) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a5
  exact a6
private def plan3432198 : WheelPlan :=
  ⟨40, 104006, 3432198, 760320, 31115304, 31875624, [2, 7, 17, 19, 23], [3, 11]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def seg3432198_0 : PLift (Segment plan3432198 28 0 0 645122) :=
  ⟨⟨by decide +kernel⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def seg3432198_28 : PLift (Segment plan3432198 5 2912168 645122 760320) :=
  ⟨⟨by decide +kernel⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bounds_3432198 : CRTBase.Bounds 3432198 760320 31115304 31875624 :=
  bounds_of_wheelChunks (w := 40) (chunkLen := 104006)
    (psFixed := [2, 7, 17, 19, 23]) (psVar := [3, 11])
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (finishWheel plan3432198 (by decide) (joinSegments seg3432198_0.down seg3432198_28.down))
private def rankV_3432198 : ℕ → ℕ → ℕ := (stepFast 2 23 1 (stepFast 2 19 1 (stepFast 2 17 1 (stepFast 2 11 1 (stepFast 2 7 1 (stepFast 2 3 1 (rank0 2)))))))
private theorem correctV_3432198 : RankCorrect 2 3432198 rankV_3432198 := by
  have a0 := initial (q := 2) (by decide)
  have a1 := extendFast (p := 3) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a0
  have a2 := extendFast (p := 7) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a1
  have a3 := extendFast (p := 11) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a2
  have a4 := extendFast (p := 17) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a3
  have a5 := extendFast (p := 19) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a4
  have a6 := extendFast (p := 23) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a5
  exact a6
private def plan3913910 : WheelPlan :=
  ⟨40, 115115, 3913910, 1013760, 28743000, 29756760, [5, 7, 11, 13, 23], [2, 17]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def seg3913910_0 : PLift (Segment plan3913910 26 0 0 775230) :=
  ⟨⟨by decide +kernel⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def seg3913910_26 : PLift (Segment plan3913910 8 2992990 775230 1013760) :=
  ⟨⟨by decide +kernel⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bounds_3913910 : CRTBase.Bounds 3913910 1013760 28743000 29756760 :=
  bounds_of_wheelChunks (w := 40) (chunkLen := 115115)
    (psFixed := [5, 7, 11, 13, 23]) (psVar := [2, 17])
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (finishWheel plan3913910 (by decide) (joinSegments seg3913910_0.down seg3913910_26.down))
private def rankV_3913910 : ℕ → ℕ → ℕ := (stepFast 2 23 1 (stepFast 2 17 1 (stepFast 2 13 1 (stepFast 2 11 1 (stepFast 2 7 1 (stepFast 2 5 1 (rank0 2)))))))
private theorem correctV_3913910 : RankCorrect 2 3913910 rankV_3913910 := by
  have a0 := initial (q := 2) (by decide)
  have a1 := extendFast (p := 5) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a0
  have a2 := extendFast (p := 7) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a1
  have a3 := extendFast (p := 11) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a2
  have a4 := extendFast (p := 13) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a3
  have a5 := extendFast (p := 17) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a4
  have a6 := extendFast (p := 23) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a5
  exact a6
private def plan4056234 : WheelPlan :=
  ⟨40, 119301, 4056234, 912384, 27740364, 28652748, [3, 7, 13, 19, 23], [2, 17]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def seg4056234_0 : PLift (Segment plan4056234 25 0 0 670872) :=
  ⟨⟨by decide +kernel⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def seg4056234_25 : PLift (Segment plan4056234 9 2982525 670872 912384) :=
  ⟨⟨by decide +kernel⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bounds_4056234 : CRTBase.Bounds 4056234 912384 27740364 28652748 :=
  bounds_of_wheelChunks (w := 40) (chunkLen := 119301)
    (psFixed := [3, 7, 13, 19, 23]) (psVar := [2, 17])
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (finishWheel plan4056234 (by decide) (joinSegments seg4056234_0.down seg4056234_25.down))
private def rankV_4056234 : ℕ → ℕ → ℕ := (stepFast 2 23 1 (stepFast 2 19 1 (stepFast 2 17 1 (stepFast 2 13 1 (stepFast 2 7 1 (stepFast 2 3 1 (rank0 2)))))))
private theorem correctV_4056234 : RankCorrect 2 4056234 rankV_4056234 := by
  have a0 := initial (q := 2) (by decide)
  have a1 := extendFast (p := 3) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a0
  have a2 := extendFast (p := 7) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a1
  have a3 := extendFast (p := 13) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a2
  have a4 := extendFast (p := 17) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a3
  have a5 := extendFast (p := 19) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a4
  have a6 := extendFast (p := 23) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a5
  exact a6
private def plan4374370 : WheelPlan :=
  ⟨40, 124982, 4374370, 1140480, 31607070, 32747550, [2, 11, 13, 19, 23], [5, 7]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def seg4374370_0 : PLift (Segment plan4374370 24 0 0 782044) :=
  ⟨⟨by decide +kernel⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def seg4374370_24 : PLift (Segment plan4374370 11 2999568 782044 1140480) :=
  ⟨⟨by decide +kernel⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bounds_4374370 : CRTBase.Bounds 4374370 1140480 31607070 32747550 :=
  bounds_of_wheelChunks (w := 40) (chunkLen := 124982)
    (psFixed := [2, 11, 13, 19, 23]) (psVar := [5, 7])
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (finishWheel plan4374370 (by decide) (joinSegments seg4374370_0.down seg4374370_24.down))
private def rankV_4374370 : ℕ → ℕ → ℕ := (stepFast 2 23 1 (stepFast 2 19 1 (stepFast 2 13 1 (stepFast 2 11 1 (stepFast 2 7 1 (stepFast 2 5 1 (rank0 2)))))))
private theorem correctV_4374370 : RankCorrect 2 4374370 rankV_4374370 := by
  have a0 := initial (q := 2) (by decide)
  have a1 := extendFast (p := 5) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a0
  have a2 := extendFast (p := 7) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a1
  have a3 := extendFast (p := 11) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a2
  have a4 := extendFast (p := 13) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a3
  have a5 := extendFast (p := 19) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a4
  have a6 := extendFast (p := 23) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a5
  exact a6
private def plan5720330 : WheelPlan :=
  ⟨41, 124355, 5720330, 1520640, 45609080, 47129720, [5, 7, 11, 17, 19], [2, 23]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def seg5720330_0 : PLift (Segment plan5720330 24 0 0 793377) :=
  ⟨⟨by decide +kernel⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def seg5720330_24 : PLift (Segment plan5720330 22 2984520 793377 1520640) :=
  ⟨⟨by decide +kernel⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bounds_5720330 : CRTBase.Bounds 5720330 1520640 45609080 47129720 :=
  bounds_of_wheelChunks (w := 41) (chunkLen := 124355)
    (psFixed := [5, 7, 11, 17, 19]) (psVar := [2, 23])
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (finishWheel plan5720330 (by decide) (joinSegments seg5720330_0.down seg5720330_24.down))
private def rankV_5720330 : ℕ → ℕ → ℕ := (stepFast 2 23 1 (stepFast 2 19 1 (stepFast 2 17 1 (stepFast 2 11 1 (stepFast 2 7 1 (stepFast 2 5 1 (rank0 2)))))))
private theorem correctV_5720330 : RankCorrect 2 5720330 rankV_5720330 := by
  have a0 := initial (q := 2) (by decide)
  have a1 := extendFast (p := 5) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a0
  have a2 := extendFast (p := 7) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a1
  have a3 := extendFast (p := 11) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a2
  have a4 := extendFast (p := 17) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a3
  have a5 := extendFast (p := 19) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a4
  have a6 := extendFast (p := 23) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a5
  exact a6
private def plan6374082 : WheelPlan :=
  ⟨41, 124982, 6374082, 1520640, 46139874, 47660514, [2, 11, 13, 19, 23], [3, 17]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def seg6374082_0 : PLift (Segment plan6374082 24 0 0 715594) :=
  ⟨⟨by decide +kernel⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def seg6374082_24 : PLift (Segment plan6374082 24 2999568 715594 1431192) :=
  ⟨⟨by decide +kernel⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def seg6374082_48 : PLift (Segment plan6374082 3 5999136 1431192 1520640) :=
  ⟨⟨by decide +kernel⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bounds_6374082 : CRTBase.Bounds 6374082 1520640 46139874 47660514 :=
  bounds_of_wheelChunks (w := 41) (chunkLen := 124982)
    (psFixed := [2, 11, 13, 19, 23]) (psVar := [3, 17])
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (finishWheel plan6374082 (by decide) (joinSegments (joinSegments seg6374082_0.down seg6374082_24.down) seg6374082_48.down))
private def rankV_6374082 : ℕ → ℕ → ℕ := (stepFast 2 23 1 (stepFast 2 19 1 (stepFast 2 17 1 (stepFast 2 13 1 (stepFast 2 11 1 (stepFast 2 3 1 (rank0 2)))))))
private theorem correctV_6374082 : RankCorrect 2 6374082 rankV_6374082 := by
  have a0 := initial (q := 2) (by decide)
  have a1 := extendFast (p := 3) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a0
  have a2 := extendFast (p := 11) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a1
  have a3 := extendFast (p := 13) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a2
  have a4 := extendFast (p := 17) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a3
  have a5 := extendFast (p := 19) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a4
  have a6 := extendFast (p := 23) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a5
  exact a6
private def plan6760390 : WheelPlan :=
  ⟨41, 104006, 6760390, 1824768, 51117304, 52942072, [2, 7, 17, 19, 23], [5, 13]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def seg6760390_0 : PLift (Segment plan6760390 28 0 0 786052) :=
  ⟨⟨by decide +kernel⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def seg6760390_28 : PLift (Segment plan6760390 28 2912168 786052 1572109) :=
  ⟨⟨by decide +kernel⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def seg6760390_56 : PLift (Segment plan6760390 9 5824336 1572109 1824768) :=
  ⟨⟨by decide +kernel⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bounds_6760390 : CRTBase.Bounds 6760390 1824768 51117304 52942072 :=
  bounds_of_wheelChunks (w := 41) (chunkLen := 104006)
    (psFixed := [2, 7, 17, 19, 23]) (psVar := [5, 13])
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (finishWheel plan6760390 (by decide) (joinSegments (joinSegments seg6760390_0.down seg6760390_28.down) seg6760390_56.down))
private def rankV_6760390 : ℕ → ℕ → ℕ := (stepFast 2 23 1 (stepFast 2 19 1 (stepFast 2 17 1 (stepFast 2 13 1 (stepFast 2 7 1 (stepFast 2 5 1 (rank0 2)))))))
private theorem correctV_6760390 : RankCorrect 2 6760390 rankV_6760390 := by
  have a0 := initial (q := 2) (by decide)
  have a1 := extendFast (p := 5) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a0
  have a2 := extendFast (p := 7) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a1
  have a3 := extendFast (p := 13) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a2
  have a4 := extendFast (p := 17) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a3
  have a5 := extendFast (p := 19) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a4
  have a6 := extendFast (p := 23) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a5
  exact a6
private def plan10623470 : WheelPlan :=
  ⟨42, 124982, 10623470, 3041280, 93411670, 96452950, [2, 11, 13, 19, 23], [5, 17]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def seg10623470_0 : PLift (Segment plan10623470 24 0 0 858713) :=
  ⟨⟨by decide +kernel⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def seg10623470_24 : PLift (Segment plan10623470 24 2999568 858713 1717432) :=
  ⟨⟨by decide +kernel⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def seg10623470_48 : PLift (Segment plan10623470 24 5999136 1717432 2576143) :=
  ⟨⟨by decide +kernel⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def seg10623470_72 : PLift (Segment plan10623470 13 8998704 2576143 3041280) :=
  ⟨⟨by decide +kernel⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bounds_10623470 : CRTBase.Bounds 10623470 3041280 93411670 96452950 :=
  bounds_of_wheelChunks (w := 42) (chunkLen := 124982)
    (psFixed := [2, 11, 13, 19, 23]) (psVar := [5, 17])
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (finishWheel plan10623470 (by decide) (joinSegments (joinSegments seg10623470_0.down seg10623470_24.down) (joinSegments seg10623470_48.down seg10623470_72.down)))
private def rankV_10623470 : ℕ → ℕ → ℕ := (stepFast 2 23 1 (stepFast 2 19 1 (stepFast 2 17 1 (stepFast 2 13 1 (stepFast 2 11 1 (stepFast 2 5 1 (rank0 2)))))))
private theorem correctV_10623470 : RankCorrect 2 10623470 rankV_10623470 := by
  have a0 := initial (q := 2) (by decide)
  have a1 := extendFast (p := 5) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a0
  have a2 := extendFast (p := 11) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a1
  have a3 := extendFast (p := 13) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a2
  have a4 := extendFast (p := 17) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a3
  have a5 := extendFast (p := 19) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a4
  have a6 := extendFast (p := 23) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a5
  exact a6
private def plan14872858 : WheelPlan :=
  ⟨42, 124982, 14872858, 4561920, 123000702, 127562622, [2, 11, 13, 19, 23], [7, 17]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def seg14872858_0 : PLift (Segment plan14872858 24 0 0 920051) :=
  ⟨⟨by decide +kernel⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def seg14872858_24 : PLift (Segment plan14872858 24 2999568 920051 1840102) :=
  ⟨⟨by decide +kernel⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def seg14872858_48 : PLift (Segment plan14872858 24 5999136 1840102 2760152) :=
  ⟨⟨by decide +kernel⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def seg14872858_72 : PLift (Segment plan14872858 24 8998704 2760152 3680204) :=
  ⟨⟨by decide +kernel⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def seg14872858_96 : PLift (Segment plan14872858 23 11998272 3680204 4561920) :=
  ⟨⟨by decide +kernel⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bounds_14872858 : CRTBase.Bounds 14872858 4561920 123000702 127562622 :=
  bounds_of_wheelChunks (w := 42) (chunkLen := 124982)
    (psFixed := [2, 11, 13, 19, 23]) (psVar := [7, 17])
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (finishWheel plan14872858 (by decide) (joinSegments (joinSegments (joinSegments seg14872858_0.down seg14872858_24.down) (joinSegments seg14872858_48.down seg14872858_72.down)) seg14872858_96.down))
private def rankV_14872858 : ℕ → ℕ → ℕ := (stepFast 2 23 1 (stepFast 2 19 1 (stepFast 2 17 1 (stepFast 2 13 1 (stepFast 2 11 1 (stepFast 2 7 1 (rank0 2)))))))
private theorem correctV_14872858 : RankCorrect 2 14872858 rankV_14872858 := by
  have a0 := initial (q := 2) (by decide)
  have a1 := extendFast (p := 7) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a0
  have a2 := extendFast (p := 11) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a1
  have a3 := extendFast (p := 13) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a2
  have a4 := extendFast (p := 17) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a3
  have a5 := extendFast (p := 19) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a4
  have a6 := extendFast (p := 23) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a5
  exact a6
private def plan31870410 : WheelPlan :=
  ⟨43, 129030, 31870410, 6082560, 332619210, 338701770, [2, 3, 5, 11, 17, 23], [13, 19]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def seg31870410_0 : PLift (Segment plan31870410 23 0 0 566392) :=
  ⟨⟨by decide +kernel⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def seg31870410_23 : PLift (Segment plan31870410 23 2967690 566392 1132784) :=
  ⟨⟨by decide +kernel⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def seg31870410_46 : PLift (Segment plan31870410 23 5935380 1132784 1699178) :=
  ⟨⟨by decide +kernel⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def seg31870410_69 : PLift (Segment plan31870410 23 8903070 1699178 2265569) :=
  ⟨⟨by decide +kernel⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def seg31870410_92 : PLift (Segment plan31870410 23 11870760 2265569 2831961) :=
  ⟨⟨by decide +kernel⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def seg31870410_115 : PLift (Segment plan31870410 23 14838450 2831961 3398352) :=
  ⟨⟨by decide +kernel⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def seg31870410_138 : PLift (Segment plan31870410 23 17806140 3398352 3964747) :=
  ⟨⟨by decide +kernel⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def seg31870410_161 : PLift (Segment plan31870410 23 20773830 3964747 4531137) :=
  ⟨⟨by decide +kernel⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def seg31870410_184 : PLift (Segment plan31870410 23 23741520 4531137 5097528) :=
  ⟨⟨by decide +kernel⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def seg31870410_207 : PLift (Segment plan31870410 23 26709210 5097528 5663923) :=
  ⟨⟨by decide +kernel⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def seg31870410_230 : PLift (Segment plan31870410 17 29676900 5663923 6082560) :=
  ⟨⟨by decide +kernel⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bounds_31870410 : CRTBase.Bounds 31870410 6082560 332619210 338701770 :=
  bounds_of_wheelChunks (w := 43) (chunkLen := 129030)
    (psFixed := [2, 3, 5, 11, 17, 23]) (psVar := [13, 19])
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (finishWheel plan31870410 (by decide) (joinSegments (joinSegments (joinSegments (joinSegments seg31870410_0.down seg31870410_23.down) (joinSegments seg31870410_46.down seg31870410_69.down)) (joinSegments (joinSegments seg31870410_92.down seg31870410_115.down) (joinSegments seg31870410_138.down seg31870410_161.down))) (joinSegments (joinSegments seg31870410_184.down seg31870410_207.down) seg31870410_230.down)))
private def rankV_31870410 : ℕ → ℕ → ℕ := (stepFast 2 23 1 (stepFast 2 19 1 (stepFast 2 17 1 (stepFast 2 13 1 (stepFast 2 11 1 (stepFast 2 5 1 (stepFast 2 3 1 (rank0 2))))))))
private theorem correctV_31870410 : RankCorrect 2 31870410 rankV_31870410 := by
  have a0 := initial (q := 2) (by decide)
  have a1 := extendFast (p := 3) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a0
  have a2 := extendFast (p := 5) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a1
  have a3 := extendFast (p := 11) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a2
  have a4 := extendFast (p := 13) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a3
  have a5 := extendFast (p := 17) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a4
  have a6 := extendFast (p := 19) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a5
  have a7 := extendFast (p := 23) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a6
  exact a7
private def plan44618574 : WheelPlan :=
  ⟨44, 124982, 44618574, 9123840, 515517024, 524640864, [2, 11, 13, 19, 23], [3, 7, 17]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def seg44618574_0 : PLift (Segment plan44618574 24 0 0 613365) :=
  ⟨⟨by decide +kernel⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def seg44618574_24 : PLift (Segment plan44618574 24 2999568 613365 1226735) :=
  ⟨⟨by decide +kernel⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def seg44618574_48 : PLift (Segment plan44618574 24 5999136 1226735 1840101) :=
  ⟨⟨by decide +kernel⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def seg44618574_72 : PLift (Segment plan44618574 24 8998704 1840101 2453473) :=
  ⟨⟨by decide +kernel⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def seg44618574_96 : PLift (Segment plan44618574 24 11998272 2453473 3066838) :=
  ⟨⟨by decide +kernel⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def seg44618574_120 : PLift (Segment plan44618574 24 14997840 3066838 3680203) :=
  ⟨⟨by decide +kernel⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def seg44618574_144 : PLift (Segment plan44618574 24 17997408 3680203 4293572) :=
  ⟨⟨by decide +kernel⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def seg44618574_168 : PLift (Segment plan44618574 24 20996976 4293572 4906935) :=
  ⟨⟨by decide +kernel⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def seg44618574_192 : PLift (Segment plan44618574 24 23996544 4906935 5520304) :=
  ⟨⟨by decide +kernel⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def seg44618574_216 : PLift (Segment plan44618574 24 26996112 5520304 6133672) :=
  ⟨⟨by decide +kernel⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def seg44618574_240 : PLift (Segment plan44618574 24 29995680 6133672 6747043) :=
  ⟨⟨by decide +kernel⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def seg44618574_264 : PLift (Segment plan44618574 24 32995248 6747043 7360412) :=
  ⟨⟨by decide +kernel⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def seg44618574_288 : PLift (Segment plan44618574 24 35994816 7360412 7973779) :=
  ⟨⟨by decide +kernel⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def seg44618574_312 : PLift (Segment plan44618574 24 38994384 7973779 8587142) :=
  ⟨⟨by decide +kernel⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def seg44618574_336 : PLift (Segment plan44618574 21 41993952 8587142 9123840) :=
  ⟨⟨by decide +kernel⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bounds_44618574 : CRTBase.Bounds 44618574 9123840 515517024 524640864 :=
  bounds_of_wheelChunks (w := 44) (chunkLen := 124982)
    (psFixed := [2, 11, 13, 19, 23]) (psVar := [3, 7, 17])
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (finishWheel plan44618574 (by decide) (joinSegments (joinSegments (joinSegments (joinSegments seg44618574_0.down seg44618574_24.down) (joinSegments seg44618574_48.down seg44618574_72.down)) (joinSegments (joinSegments seg44618574_96.down seg44618574_120.down) (joinSegments seg44618574_144.down seg44618574_168.down))) (joinSegments (joinSegments (joinSegments seg44618574_192.down seg44618574_216.down) (joinSegments seg44618574_240.down seg44618574_264.down)) (joinSegments (joinSegments seg44618574_288.down seg44618574_312.down) seg44618574_336.down))))
private def rankV_44618574 : ℕ → ℕ → ℕ := (stepFast 2 23 1 (stepFast 2 19 1 (stepFast 2 17 1 (stepFast 2 13 1 (stepFast 2 11 1 (stepFast 2 7 1 (stepFast 2 3 1 (rank0 2))))))))
private theorem correctV_44618574 : RankCorrect 2 44618574 rankV_44618574 := by
  have a0 := initial (q := 2) (by decide)
  have a1 := extendFast (p := 3) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a0
  have a2 := extendFast (p := 7) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a1
  have a3 := extendFast (p := 11) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a2
  have a4 := extendFast (p := 13) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a3
  have a5 := extendFast (p := 17) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a4
  have a6 := extendFast (p := 19) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a5
  have a7 := extendFast (p := 23) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a6
  exact a7
private def plan74364290 : WheelPlan :=
  ⟨45, 124982, 74364290, 18247680, 873539810, 891787490, [2, 11, 13, 19, 23], [5, 7, 17]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def seg74364290_0 : PLift (Segment plan74364290 24 0 0 736040) :=
  ⟨⟨by decide +kernel⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def seg74364290_24 : PLift (Segment plan74364290 24 2999568 736040 1472083) :=
  ⟨⟨by decide +kernel⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def seg74364290_48 : PLift (Segment plan74364290 24 5999136 1472083 2208121) :=
  ⟨⟨by decide +kernel⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def seg74364290_72 : PLift (Segment plan74364290 24 8998704 2208121 2944165) :=
  ⟨⟨by decide +kernel⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def seg74364290_96 : PLift (Segment plan74364290 24 11998272 2944165 3680207) :=
  ⟨⟨by decide +kernel⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def seg74364290_120 : PLift (Segment plan74364290 24 14997840 3680207 4416244) :=
  ⟨⟨by decide +kernel⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def seg74364290_144 : PLift (Segment plan74364290 24 17997408 4416244 5152287) :=
  ⟨⟨by decide +kernel⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def seg74364290_168 : PLift (Segment plan74364290 24 20996976 5152287 5888328) :=
  ⟨⟨by decide +kernel⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def seg74364290_192 : PLift (Segment plan74364290 24 23996544 5888328 6624364) :=
  ⟨⟨by decide +kernel⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def seg74364290_216 : PLift (Segment plan74364290 24 26996112 6624364 7360409) :=
  ⟨⟨by decide +kernel⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def seg74364290_240 : PLift (Segment plan74364290 24 29995680 7360409 8096450) :=
  ⟨⟨by decide +kernel⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def seg74364290_264 : PLift (Segment plan74364290 24 32995248 8096450 8832492) :=
  ⟨⟨by decide +kernel⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def seg74364290_288 : PLift (Segment plan74364290 24 35994816 8832492 9568534) :=
  ⟨⟨by decide +kernel⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def seg74364290_312 : PLift (Segment plan74364290 24 38994384 9568534 10304569) :=
  ⟨⟨by decide +kernel⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def seg74364290_336 : PLift (Segment plan74364290 24 41993952 10304569 11040615) :=
  ⟨⟨by decide +kernel⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def seg74364290_360 : PLift (Segment plan74364290 24 44993520 11040615 11776652) :=
  ⟨⟨by decide +kernel⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def seg74364290_384 : PLift (Segment plan74364290 24 47993088 11776652 12512694) :=
  ⟨⟨by decide +kernel⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def seg74364290_408 : PLift (Segment plan74364290 24 50992656 12512694 13248734) :=
  ⟨⟨by decide +kernel⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def seg74364290_432 : PLift (Segment plan74364290 24 53992224 13248734 13984780) :=
  ⟨⟨by decide +kernel⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def seg74364290_456 : PLift (Segment plan74364290 24 56991792 13984780 14720816) :=
  ⟨⟨by decide +kernel⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def seg74364290_480 : PLift (Segment plan74364290 24 59991360 14720816 15456857) :=
  ⟨⟨by decide +kernel⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def seg74364290_504 : PLift (Segment plan74364290 24 62990928 15456857 16192900) :=
  ⟨⟨by decide +kernel⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def seg74364290_528 : PLift (Segment plan74364290 24 65990496 16192900 16928940) :=
  ⟨⟨by decide +kernel⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def seg74364290_552 : PLift (Segment plan74364290 24 68990064 16928940 17664980) :=
  ⟨⟨by decide +kernel⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def seg74364290_576 : PLift (Segment plan74364290 19 71989632 17664980 18247680) :=
  ⟨⟨by decide +kernel⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bounds_74364290 : CRTBase.Bounds 74364290 18247680 873539810 891787490 :=
  bounds_of_wheelChunks (w := 45) (chunkLen := 124982)
    (psFixed := [2, 11, 13, 19, 23]) (psVar := [5, 7, 17])
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (finishWheel plan74364290 (by decide) (joinSegments (joinSegments (joinSegments (joinSegments (joinSegments seg74364290_0.down seg74364290_24.down) (joinSegments seg74364290_48.down seg74364290_72.down)) (joinSegments (joinSegments seg74364290_96.down seg74364290_120.down) (joinSegments seg74364290_144.down seg74364290_168.down))) (joinSegments (joinSegments (joinSegments seg74364290_192.down seg74364290_216.down) (joinSegments seg74364290_240.down seg74364290_264.down)) (joinSegments (joinSegments seg74364290_288.down seg74364290_312.down) (joinSegments seg74364290_336.down seg74364290_360.down)))) (joinSegments (joinSegments (joinSegments (joinSegments seg74364290_384.down seg74364290_408.down) (joinSegments seg74364290_432.down seg74364290_456.down)) (joinSegments (joinSegments seg74364290_480.down seg74364290_504.down) (joinSegments seg74364290_528.down seg74364290_552.down))) seg74364290_576.down)))
private def rankV_74364290 : ℕ → ℕ → ℕ := (stepFast 2 23 1 (stepFast 2 19 1 (stepFast 2 17 1 (stepFast 2 13 1 (stepFast 2 11 1 (stepFast 2 7 1 (stepFast 2 5 1 (rank0 2))))))))
private theorem correctV_74364290 : RankCorrect 2 74364290 rankV_74364290 := by
  have a0 := initial (q := 2) (by decide)
  have a1 := extendFast (p := 5) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a0
  have a2 := extendFast (p := 7) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a1
  have a3 := extendFast (p := 11) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a2
  have a4 := extendFast (p := 13) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a3
  have a5 := extendFast (p := 17) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a4
  have a6 := extendFast (p := 19) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a5
  have a7 := extendFast (p := 23) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a6
  exact a7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound_9 : ErrorBound 9 wheel43 (rho 9) (uniform 9) := by
  have t0 := base_of_bounds (q := 9) (by decide) (by decide) (by decide) bounds_74364290
    (origins_of_check (e := 8026087410) (z := 8262699) (by decide) correctV_74364290 (by decide +kernel))
  have t1 := Density.lift (p := 29) (by decide) (by decide) (by decide) (by decide +kernel) t0
  have t2 := Density.lift (p := 31) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := Density.lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := Density.lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := Density.lift (p := 43) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have final := wheel_transfer (k := 4) t5 (by decide) (by decide)
  intro a ha hc x hx
  have res := final a ha hc x hx
  norm_num [rho, denominator, phi26, numerator, primorial43, uniform, uniformNum, uniformDen] at res ⊢
  exact res
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound_15 : ErrorBound 15 wheel43 (rho 15) (uniform 15) := by
  have t0 := base_of_bounds (q := 15) (by decide) (by decide) (by decide) bounds_14872858
    (origins_of_check (e := 1913439330) (z := 7932191) (by decide) correctV_14872858 (by decide +kernel))
  have t1 := Density.lift (p := 29) (by decide) (by decide) (by decide) (by decide +kernel) t0
  have t2 := Density.lift (p := 31) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := Density.lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := Density.lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := Density.lift (p := 43) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have final := wheel_transfer (k := 4) t5 (by decide) (by decide)
  intro a ha hc x hx
  have res := final a ha hc x hx
  norm_num [rho, denominator, phi26, numerator, primorial43, uniform, uniformNum, uniformDen] at res ⊢
  exact res
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound_21 : ErrorBound 21 wheel43 (rho 21) (uniform 21) := by
  have t0 := base_of_bounds (q := 21) (by decide) (by decide) (by decide) bounds_10623470
    (origins_of_check (e := 2312345640) (z := 9611711) (by decide) correctV_10623470 (by decide +kernel))
  have t1 := Density.lift (p := 29) (by decide) (by decide) (by decide) (by decide +kernel) t0
  have t2 := Density.lift (p := 31) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := Density.lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := Density.lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := Density.lift (p := 43) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have final := wheel_transfer (k := 4) t5 (by decide) (by decide)
  intro a ha hc x hx
  have res := final a ha hc x hx
  norm_num [rho, denominator, phi26, numerator, primorial43, uniform, uniformNum, uniformDen] at res ⊢
  exact res
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound_25 : ErrorBound 25 wheel43 (rho 25) (uniform 25) := by
  have t0 := base_of_bounds (q := 25) (by decide) (by decide) (by decide) bounds_44618574
    (origins_of_check (e := 17354786130) (z := 1784743) (by decide) correctV_44618574 (by decide +kernel))
  have t1 := Density.lift (p := 29) (by decide) (by decide) (by decide) (by decide +kernel) t0
  have t2 := Density.lift (p := 31) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := Density.lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := Density.lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := Density.lift (p := 43) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have final := wheel_transfer (k := 4) t5 (by decide) (by decide)
  intro a ha hc x hx
  have res := final a ha hc x hx
  norm_num [rho, denominator, phi26, numerator, primorial43, uniform, uniformNum, uniformDen] at res ⊢
  exact res
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound_27 : ErrorBound 27 wheel43 (rho 27) (uniform 27) := by
  have t0 := base_of_bounds (q := 27) (by decide) (by decide) (by decide) bounds_74364290
    (origins_of_check (e := 28093933890) (z := 2754233) (by decide) correctV_74364290 (by decide +kernel))
  have t1 := Density.lift (p := 29) (by decide) (by decide) (by decide) (by decide +kernel) t0
  have t2 := Density.lift (p := 31) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := Density.lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := Density.lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := Density.lift (p := 43) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have final := wheel_transfer (k := 4) t5 (by decide) (by decide)
  intro a ha hc x hx
  have res := final a ha hc x hx
  norm_num [rho, denominator, phi26, numerator, primorial43, uniform, uniformNum, uniformDen] at res ⊢
  exact res
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound_33 : ErrorBound 33 wheel43 (rho 33) (uniform 33) := by
  have t0 := base_of_bounds (q := 33) (by decide) (by decide) (by decide) bounds_6760390
    (origins_of_check (e := 2639459856) (z := 4711787) (by decide) correctV_6760390 (by decide +kernel))
  have t1 := Density.lift (p := 29) (by decide) (by decide) (by decide) (by decide +kernel) t0
  have t2 := Density.lift (p := 31) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := Density.lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := Density.lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := Density.lift (p := 43) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have final := wheel_transfer (k := 4) t5 (by decide) (by decide)
  intro a ha hc x hx
  have res := final a ha hc x hx
  norm_num [rho, denominator, phi26, numerator, primorial43, uniform, uniformNum, uniformDen] at res ⊢
  exact res
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound_35 : ErrorBound 35 wheel43 (rho 35) (uniform 35) := by
  have t0 := base_of_bounds (q := 35) (by decide) (by decide) (by decide) bounds_6374082
    (origins_of_check (e := 1986822090) (z := 4917149) (by decide) correctV_6374082 (by decide +kernel))
  have t1 := Density.lift (p := 29) (by decide) (by decide) (by decide) (by decide +kernel) t0
  have t2 := Density.lift (p := 31) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := Density.lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := Density.lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := Density.lift (p := 43) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have final := wheel_transfer (k := 4) t5 (by decide) (by decide)
  intro a ha hc x hx
  have res := final a ha hc x hx
  norm_num [rho, denominator, phi26, numerator, primorial43, uniform, uniformNum, uniformDen] at res ⊢
  exact res
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound_39 : ErrorBound 39 wheel43 (rho 39) (uniform 39) := by
  have t0 := base_of_bounds (q := 39) (by decide) (by decide) (by decide) bounds_5720330
    (origins_of_check (e := 2146956900) (z := 4546929) (by decide) correctV_5720330 (by decide +kernel))
  have t1 := Density.lift (p := 29) (by decide) (by decide) (by decide) (by decide +kernel) t0
  have t2 := Density.lift (p := 31) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := Density.lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := Density.lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := Density.lift (p := 43) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have final := wheel_transfer (k := 4) t5 (by decide) (by decide)
  intro a ha hc x hx
  have res := final a ha hc x hx
  norm_num [rho, denominator, phi26, numerator, primorial43, uniform, uniformNum, uniformDen] at res ⊢
  exact res
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound_45 : ErrorBound 45 wheel43 (rho 45) (uniform 45) := by
  have t0 := base_of_bounds (q := 45) (by decide) (by decide) (by decide) bounds_14872858
    (origins_of_check (e := 9755989650) (z := 7601683) (by decide) correctV_14872858 (by decide +kernel))
  have t1 := Density.lift (p := 29) (by decide) (by decide) (by decide) (by decide +kernel) t0
  have t2 := Density.lift (p := 31) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := Density.lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := Density.lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := Density.lift (p := 43) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have final := wheel_transfer (k := 4) t5 (by decide) (by decide)
  intro a ha hc x hx
  have res := final a ha hc x hx
  norm_num [rho, denominator, phi26, numerator, primorial43, uniform, uniformNum, uniformDen] at res ⊢
  exact res
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound_49 : ErrorBound 49 wheel43 (rho 49) (uniform 49) := by
  have t0 := base_of_bounds (q := 49) (by decide) (by decide) (by decide) bounds_31870410
    (origins_of_check (e := 20803280850) (z := 20813329) (by decide) correctV_31870410 (by decide +kernel))
  have t1 := Density.lift (p := 29) (by decide) (by decide) (by decide) (by decide +kernel) t0
  have t2 := Density.lift (p := 31) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := Density.lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := Density.lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := Density.lift (p := 43) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have final := wheel_transfer (k := 4) t5 (by decide) (by decide)
  intro a ha hc x hx
  have res := final a ha hc x hx
  norm_num [rho, denominator, phi26, numerator, primorial43, uniform, uniformNum, uniformDen] at res ⊢
  exact res
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound_51 : ErrorBound 51 wheel43 (rho 51) (uniform 51) := by
  have t0 := base_of_bounds (q := 51) (by decide) (by decide) (by decide) bounds_4374370
    (origins_of_check (e := 2601865860) (z := 2230071) (by decide) correctV_4374370 (by decide +kernel))
  have t1 := Density.lift (p := 29) (by decide) (by decide) (by decide) (by decide +kernel) t0
  have t2 := Density.lift (p := 31) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := Density.lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := Density.lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := Density.lift (p := 43) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have final := wheel_transfer (k := 4) t5 (by decide) (by decide)
  intro a ha hc x hx
  have res := final a ha hc x hx
  norm_num [rho, denominator, phi26, numerator, primorial43, uniform, uniformNum, uniformDen] at res ⊢
  exact res
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound_55 : ErrorBound 55 wheel43 (rho 55) (uniform 55) := by
  have t0 := base_of_bounds (q := 55) (by decide) (by decide) (by decide) bounds_4056234
    (origins_of_check (e := 2646746916) (z := 2286241) (by decide) correctV_4056234 (by decide +kernel))
  have t1 := Density.lift (p := 29) (by decide) (by decide) (by decide) (by decide +kernel) t0
  have t2 := Density.lift (p := 31) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := Density.lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := Density.lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := Density.lift (p := 43) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have final := wheel_transfer (k := 4) t5 (by decide) (by decide)
  intro a ha hc x hx
  have res := final a ha hc x hx
  norm_num [rho, denominator, phi26, numerator, primorial43, uniform, uniformNum, uniformDen] at res ⊢
  exact res
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound_57 : ErrorBound 57 wheel43 (rho 57) (uniform 57) := by
  have t0 := base_of_bounds (q := 57) (by decide) (by decide) (by decide) bounds_3913910
    (origins_of_check (e := 2776374480) (z := 2334613) (by decide) correctV_3913910 (by decide +kernel))
  have t1 := Density.lift (p := 29) (by decide) (by decide) (by decide) (by decide +kernel) t0
  have t2 := Density.lift (p := 31) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := Density.lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := Density.lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := Density.lift (p := 43) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have final := wheel_transfer (k := 4) t5 (by decide) (by decide)
  intro a ha hc x hx
  have res := final a ha hc x hx
  norm_num [rho, denominator, phi26, numerator, primorial43, uniform, uniformNum, uniformDen] at res ⊢
  exact res
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound_63 : ErrorBound 63 wheel43 (rho 63) (uniform 63) := by
  have t0 := base_of_bounds (q := 63) (by decide) (by decide) (by decide) bounds_10623470
    (origins_of_check (e := 9518540130) (z := 10286217) (by decide) correctV_10623470 (by decide +kernel))
  have t1 := Density.lift (p := 29) (by decide) (by decide) (by decide) (by decide +kernel) t0
  have t2 := Density.lift (p := 31) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := Density.lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := Density.lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := Density.lift (p := 43) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have final := wheel_transfer (k := 4) t5 (by decide) (by decide)
  intro a ha hc x hx
  have res := final a ha hc x hx
  norm_num [rho, denominator, phi26, numerator, primorial43, uniform, uniformNum, uniformDen] at res ⊢
  exact res
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound_65 : ErrorBound 65 wheel43 (rho 65) (uniform 65) := by
  have t0 := base_of_bounds (q := 65) (by decide) (by decide) (by decide) bounds_3432198
    (origins_of_check (e := 3050091990) (z := 2270531) (by decide) correctV_3432198 (by decide +kernel))
  have t1 := Density.lift (p := 29) (by decide) (by decide) (by decide) (by decide +kernel) t0
  have t2 := Density.lift (p := 31) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := Density.lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := Density.lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := Density.lift (p := 43) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have final := wheel_transfer (k := 4) t5 (by decide) (by decide)
  intro a ha hc x hx
  have res := final a ha hc x hx
  norm_num [rho, denominator, phi26, numerator, primorial43, uniform, uniformNum, uniformDen] at res ⊢
  exact res
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound_69 : ErrorBound 69 wheel43 (rho 69) (uniform 69) := by
  have t0 := base_of_bounds (q := 69) (by decide) (by decide) (by decide) bounds_3233230
    (origins_of_check (e := 2333269440) (z := 1499469) (by decide) correctV_3233230 (by decide +kernel))
  have t1 := Density.lift (p := 29) (by decide) (by decide) (by decide) (by decide +kernel) t0
  have t2 := Density.lift (p := 31) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := Density.lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := Density.lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := Density.lift (p := 43) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have final := wheel_transfer (k := 4) t5 (by decide) (by decide)
  intro a ha hc x hx
  have res := final a ha hc x hx
  norm_num [rho, denominator, phi26, numerator, primorial43, uniform, uniformNum, uniformDen] at res ⊢
  exact res
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound_75 : ErrorBound 75 wheel43 (rho 75) (uniform 75) := by
  have t0 := base_of_bounds (q := 75) (by decide) (by decide) (by decide) bounds_14872858
    (origins_of_check (e := 14698332660) (z := 10510153) (by decide) correctV_14872858 (by decide +kernel))
  have t1 := Density.lift (p := 29) (by decide) (by decide) (by decide) (by decide +kernel) t0
  have t2 := Density.lift (p := 31) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := Density.lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := Density.lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := Density.lift (p := 43) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have final := wheel_transfer (k := 4) t5 (by decide) (by decide)
  intro a ha hc x hx
  have res := final a ha hc x hx
  norm_num [rho, denominator, phi26, numerator, primorial43, uniform, uniformNum, uniformDen] at res ⊢
  exact res
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound_77 : ErrorBound 77 wheel43 (rho 77) (uniform 77) := by
  have t0 := base_of_bounds (q := 77) (by decide) (by decide) (by decide) bounds_2897310
    (origins_of_check (e := 2258167032) (z := 2709173) (by decide) correctV_2897310 (by decide +kernel))
  have t1 := Density.lift (p := 29) (by decide) (by decide) (by decide) (by decide +kernel) t0
  have t2 := Density.lift (p := 31) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := Density.lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := Density.lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := Density.lift (p := 43) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have final := wheel_transfer (k := 4) t5 (by decide) (by decide)
  intro a ha hc x hx
  have res := final a ha hc x hx
  norm_num [rho, denominator, phi26, numerator, primorial43, uniform, uniformNum, uniformDen] at res ⊢
  exact res
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound_81 : ErrorBound 81 wheel43 (rho 81) (uniform 81) := by
  have t0 := base_of_bounds (q := 81) (by decide) (by decide) (by decide) bounds_74364290
    (origins_of_check (e := 90305309160) (z := 50494271) (by decide) correctV_74364290 (by decide +kernel))
  have t1 := Density.lift (p := 29) (by decide) (by decide) (by decide) (by decide +kernel) t0
  have t2 := Density.lift (p := 31) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := Density.lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := Density.lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := Density.lift (p := 43) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have final := wheel_transfer (k := 4) t5 (by decide) (by decide)
  intro a ha hc x hx
  have res := final a ha hc x hx
  norm_num [rho, denominator, phi26, numerator, primorial43, uniform, uniformNum, uniformDen] at res ⊢
  exact res
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound_85 : ErrorBound 85 wheel43 (rho 85) (uniform 85) := by
  have t0 := base_of_bounds (q := 85) (by decide) (by decide) (by decide) bounds_2624622
    (origins_of_check (e := 2966840250) (z := 988093) (by decide) correctV_2624622 (by decide +kernel))
  have t1 := Density.lift (p := 29) (by decide) (by decide) (by decide) (by decide +kernel) t0
  have t2 := Density.lift (p := 31) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := Density.lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := Density.lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := Density.lift (p := 43) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have final := wheel_transfer (k := 4) t5 (by decide) (by decide)
  intro a ha hc x hx
  have res := final a ha hc x hx
  norm_num [rho, denominator, phi26, numerator, primorial43, uniform, uniformNum, uniformDen] at res ⊢
  exact res
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound_87 : ErrorBound 87 wheel43 (rho 87) (uniform 87) := by
  have t0 := base_of_bounds (q := 87) (by decide) (by decide) (by decide) bounds_74364290
    (origins_of_check (e := 106364491860) (z := 18804763) (by decide) correctV_74364290 (by decide +kernel))
  have t1 := Density.lift (p := 31) (by decide) (by decide) (by decide) (by decide +kernel) t0
  have t2 := Density.lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := Density.lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := Density.lift (p := 43) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have final := wheel_transfer (k := 4) t4 (by decide) (by decide)
  intro a ha hc x hx
  have res := final a ha hc x hx
  norm_num [rho, denominator, phi26, numerator, primorial43, uniform, uniformNum, uniformDen] at res ⊢
  exact res
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound_91 : ErrorBound 91 wheel43 (rho 91) (uniform 91) := by
  have t0 := base_of_bounds (q := 91) (by decide) (by decide) (by decide) bounds_2451570
    (origins_of_check (e := 2063905800) (z := 80821) (by decide) correctV_2451570 (by decide +kernel))
  have t1 := Density.lift (p := 29) (by decide) (by decide) (by decide) (by decide +kernel) t0
  have t2 := Density.lift (p := 31) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := Density.lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := Density.lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := Density.lift (p := 43) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have final := wheel_transfer (k := 4) t5 (by decide) (by decide)
  intro a ha hc x hx
  have res := final a ha hc x hx
  norm_num [rho, denominator, phi26, numerator, primorial43, uniform, uniformNum, uniformDen] at res ⊢
  exact res
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound_93 : ErrorBound 93 wheel43 (rho 93) (uniform 93) := by
  have t0 := base_of_bounds (q := 93) (by decide) (by decide) (by decide) bounds_74364290
    (origins_of_check (e := 114169238370) (z := 36782337) (by decide) correctV_74364290 (by decide +kernel))
  have t1 := Density.lift (p := 29) (by decide) (by decide) (by decide) (by decide +kernel) t0
  have t2 := Density.lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := Density.lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := Density.lift (p := 43) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have final := wheel_transfer (k := 4) t4 (by decide) (by decide)
  intro a ha hc x hx
  have res := final a ha hc x hx
  norm_num [rho, denominator, phi26, numerator, primorial43, uniform, uniformNum, uniformDen] at res ⊢
  exact res
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound_95 : ErrorBound 95 wheel43 (rho 95) (uniform 95) := by
  have t0 := base_of_bounds (q := 95) (by decide) (by decide) (by decide) bounds_2348346
    (origins_of_check (e := 2265366510) (z := 1087655) (by decide) correctV_2348346 (by decide +kernel))
  have t1 := Density.lift (p := 29) (by decide) (by decide) (by decide) (by decide +kernel) t0
  have t2 := Density.lift (p := 31) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := Density.lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := Density.lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := Density.lift (p := 43) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have final := wheel_transfer (k := 4) t5 (by decide) (by decide)
  intro a ha hc x hx
  have res := final a ha hc x hx
  norm_num [rho, denominator, phi26, numerator, primorial43, uniform, uniformNum, uniformDen] at res ⊢
  exact res
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound_99 : ErrorBound 99 wheel43 (rho 99) (uniform 99) := by
  have t0 := base_of_bounds (q := 99) (by decide) (by decide) (by decide) bounds_6760390
    (origins_of_check (e := 7918379568) (z := 3824059) (by decide) correctV_6760390 (by decide +kernel))
  have t1 := Density.lift (p := 29) (by decide) (by decide) (by decide) (by decide +kernel) t0
  have t2 := Density.lift (p := 31) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := Density.lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := Density.lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := Density.lift (p := 43) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have final := wheel_transfer (k := 4) t5 (by decide) (by decide)
  intro a ha hc x hx
  have res := final a ha hc x hx
  norm_num [rho, denominator, phi26, numerator, primorial43, uniform, uniformNum, uniformDen] at res ⊢
  exact res
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound_105 : ErrorBound 105 wheel43 (rho 105) (uniform 105) := by
  have t0 := base_of_bounds (q := 105) (by decide) (by decide) (by decide) bounds_2124694
    (origins_of_check (e := 1951378110) (z := 222587) (by decide) correctV_2124694 (by decide +kernel))
  have t1 := Density.lift (p := 29) (by decide) (by decide) (by decide) (by decide +kernel) t0
  have t2 := Density.lift (p := 31) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := Density.lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := Density.lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := Density.lift (p := 43) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have final := wheel_transfer (k := 4) t5 (by decide) (by decide)
  intro a ha hc x hx
  have res := final a ha hc x hx
  norm_num [rho, denominator, phi26, numerator, primorial43, uniform, uniformNum, uniformDen] at res ⊢
  exact res
theorem errorBound_all {q : ℕ} (hq : q ∈ mods26) : ErrorBound q wheel43 (rho q) (uniform q) := by
  simp only [mods26, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bound_9
  · exact bound_15
  · exact bound_21
  · exact bound_25
  · exact bound_27
  · exact bound_33
  · exact bound_35
  · exact bound_39
  · exact bound_45
  · exact bound_49
  · exact bound_51
  · exact bound_55
  · exact bound_57
  · exact bound_63
  · exact bound_65
  · exact bound_69
  · exact bound_75
  · exact bound_77
  · exact bound_81
  · exact bound_85
  · exact bound_87
  · exact bound_91
  · exact bound_93
  · exact bound_95
  · exact bound_99
  · exact bound_105
theorem longD_ok {q : ℕ} (hq : q ∈ mods26) : 4 * uniform q + 3 * endpointError q ≤ 3 * (longD q : ℝ) := by
  simp only [mods26, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [uniform, uniformNum, uniformDen, endpointError, errNum, denominator, phi26, primorial43, longD]
end Task4791Rank
