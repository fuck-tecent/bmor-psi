import Conjectures.OddPerfect.ZelinskyZ08.Jobs

namespace Zed08

theorem splitJob (P T m r d lo hi v : ℕ)
    (h1 : Job P T m r d lo v) (h2 : Job P T m r d v hi) : Job P T m r d lo hi := by
  intro hP hT hT2 hPT hm hr hd hu x xs hxl hxu
  by_cases hv : x < v
  · exact h1 hP hT hT2 hPT hm hr hd hu x xs hxl hv
  · exact h2 hP hT hT2 hPT hm hr hd hu x xs (not_lt.mp hv) hxu

def itemDs (p k : ℕ) : List (ℕ × ℕ × ℕ) :=
  ((List.range (k-1+p)).filter fun d =>
    decide (d % 2 = 1 ∧ (k ≤ 7 ∨ (5 ≤ p ∧ 2*d < k-1+p)))).map
      fun d => (p,k,d)

def itemKs (k : ℕ) : List (ℕ × ℕ × ℕ) :=
  (([3,5,7,11,13,17,19] : List ℕ).filter fun p => decide (p < 2*k)).flatMap
    fun p => itemDs p k

def items : List (ℕ × ℕ × ℕ) :=
  [3,4,5,6,7,8,9,10].flatMap itemKs

theorem toItems {p k d : ℕ} (hp : p.Prime) (ho : Odd p) (hk : 3 ≤ k) (hk' : k ≤ 10)
    (hlt : p < 2*k) (hd : Odd d)
    (hs : (k ≤ 7 ∧ d < k-1+p) ∨ (8 ≤ k ∧ 5 ≤ p ∧ 2*d < k-1+p)) :
    (p,k,d) ∈ items := by
  have ht : ∀ q : Fin 20, q.val.Prime → q.val % 2 = 1 →
      q.val ∈ ([3,5,7,11,13,17,19] : List ℕ) := by decide +kernel
  have hps := ht ⟨p, by omega⟩ hp (Nat.odd_iff.mp ho)
  refine List.mem_flatMap.mpr ⟨k, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil]
    omega
  refine List.mem_flatMap.mpr ⟨p, List.mem_filter.mpr ⟨hps,decide_eq_true hlt⟩, ?_⟩
  apply List.mem_map.mpr
  refine ⟨d,List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), ?_⟩,rfl⟩
  exact decide_eq_true ⟨Nat.odd_iff.mp hd, by omega⟩

def allJobs (l : List (ℕ × ℕ × ℕ)) : Prop :=
  ∀ i ∈ l, Job i.1 (2*(i.1-1)) i.1 (i.2.1-1) i.2.2 0 ((i.2.1-1)*(2*(i.1-1))+1)

theorem allJobsNil : allJobs [] := by simp [allJobs]

theorem allJobsCons (p k d : ℕ) {l : List (ℕ × ℕ × ℕ)}
    (h : Job p (2*(p-1)) p (k-1) d 0 ((k-1)*(2*(p-1))+1))
    (hs : allJobs l) : allJobs ((p,k,d)::l) := by
  intro i hi
  rcases List.mem_cons.mp hi with rfl | hi
  · exact h
  · exact hs i hi

theorem viaItemsList (h : allJobs items) : Roots := by
  intro p k d hp ho hk hk' hlt hd hs l hpw hpr hl he
  have h3 := hp.odd_iff.mp ho
  have hd0 : 0 < d := by have := Nat.odd_iff.mp hd; omega
  have hpt : p < 2*(p-1) := by omega
  have hj : Job p (2*(p-1)) p (k-1) d 0 ((k-1)*(2*(p-1))+1) :=
    h _ (toItems hp ho hk hk' hlt hd hs)
  cases l with
  | nil => simp at hl; omega
  | cons x xs =>
    have hpos : 0 < x := (hpr x (List.mem_cons_self ..)).1.pos
    have hu : x < (k-1)*(2*(p-1)) + 1 := by
      have hbound := upperNext hpt (qs := x::xs)
        (fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact le_rfl
          · exact ((List.pairwise_cons.mp hpw).1 z hz').le)
        hpos (by omega)
      rw [hl] at hbound
      have hw := Nat.mul_le_mul_right x (show 1 ≤ 2*(p-1)-p by omega)
      rw [one_mul] at hw
      omega
    exact hj ho (even_two.mul_right _) (by omega) hpt hp.two_le (by omega) hd0
      (by omega) x xs (Nat.zero_le _) hu hpw hpr hl he

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
theorem viaItems
    (h0 : Job 3 4 3 2 1 0 9)
    (h1 : Job 3 4 3 2 3 0 9)
    (h2 : Job 5 8 5 2 1 0 17)
    (h3 : Job 5 8 5 2 3 0 17)
    (h4 : Job 5 8 5 2 5 0 17)
    (h5 : Job 3 4 3 3 1 0 13)
    (h6 : Job 3 4 3 3 3 0 13)
    (h7 : Job 3 4 3 3 5 0 13)
    (h8 : Job 5 8 5 3 1 0 25)
    (h9 : Job 5 8 5 3 3 0 25)
    (h10 : Job 5 8 5 3 5 0 25)
    (h11 : Job 5 8 5 3 7 0 25)
    (h12 : Job 7 12 7 3 1 0 37)
    (h13 : Job 7 12 7 3 3 0 37)
    (h14 : Job 7 12 7 3 5 0 37)
    (h15 : Job 7 12 7 3 7 0 37)
    (h16 : Job 7 12 7 3 9 0 37)
    (h17 : Job 3 4 3 4 1 0 17)
    (h18 : Job 3 4 3 4 3 0 17)
    (h19 : Job 3 4 3 4 5 0 17)
    (h20 : Job 5 8 5 4 1 0 33)
    (h21 : Job 5 8 5 4 3 0 33)
    (h22 : Job 5 8 5 4 5 0 33)
    (h23 : Job 5 8 5 4 7 0 33)
    (h24 : Job 7 12 7 4 1 0 49)
    (h25 : Job 7 12 7 4 3 0 49)
    (h26 : Job 7 12 7 4 5 0 49)
    (h27 : Job 7 12 7 4 7 0 49)
    (h28 : Job 7 12 7 4 9 0 49)
    (h29 : Job 3 4 3 5 1 0 21)
    (h30 : Job 3 4 3 5 3 0 21)
    (h31 : Job 3 4 3 5 5 0 21)
    (h32 : Job 3 4 3 5 7 0 21)
    (h33 : Job 5 8 5 5 1 0 41)
    (h34 : Job 5 8 5 5 3 0 41)
    (h35 : Job 5 8 5 5 5 0 41)
    (h36 : Job 5 8 5 5 7 0 41)
    (h37 : Job 5 8 5 5 9 0 41)
    (h38 : Job 7 12 7 5 1 0 61)
    (h39 : Job 7 12 7 5 3 0 61)
    (h40 : Job 7 12 7 5 5 0 61)
    (h41 : Job 7 12 7 5 7 0 61)
    (h42 : Job 7 12 7 5 9 0 61)
    (h43 : Job 7 12 7 5 11 0 61)
    (h44 : Job 11 20 11 5 1 0 101)
    (h45 : Job 11 20 11 5 3 0 101)
    (h46 : Job 11 20 11 5 5 0 101)
    (h47 : Job 11 20 11 5 7 0 101)
    (h48 : Job 11 20 11 5 9 0 101)
    (h49 : Job 11 20 11 5 11 0 101)
    (h50 : Job 11 20 11 5 13 0 101)
    (h51 : Job 11 20 11 5 15 0 101)
    (h52 : Job 3 4 3 6 1 0 25)
    (h53 : Job 3 4 3 6 3 0 25)
    (h54 : Job 3 4 3 6 5 0 25)
    (h55 : Job 3 4 3 6 7 0 25)
    (h56 : Job 5 8 5 6 1 0 49)
    (h57 : Job 5 8 5 6 3 0 49)
    (h58 : Job 5 8 5 6 5 0 49)
    (h59 : Job 5 8 5 6 7 0 49)
    (h60 : Job 5 8 5 6 9 0 49)
    (h61 : Job 7 12 7 6 1 0 73)
    (h62 : Job 7 12 7 6 3 0 73)
    (h63 : Job 7 12 7 6 5 0 73)
    (h64 : Job 7 12 7 6 7 0 73)
    (h65 : Job 7 12 7 6 9 0 73)
    (h66 : Job 7 12 7 6 11 0 73)
    (h67 : Job 11 20 11 6 1 0 121)
    (h68 : Job 11 20 11 6 3 0 121)
    (h69 : Job 11 20 11 6 5 0 121)
    (h70 : Job 11 20 11 6 7 0 121)
    (h71 : Job 11 20 11 6 9 0 121)
    (h72 : Job 11 20 11 6 11 0 121)
    (h73 : Job 11 20 11 6 13 0 121)
    (h74 : Job 11 20 11 6 15 0 121)
    (h75 : Job 13 24 13 6 1 0 145)
    (h76 : Job 13 24 13 6 3 0 145)
    (h77 : Job 13 24 13 6 5 0 145)
    (h78 : Job 13 24 13 6 7 0 145)
    (h79 : Job 13 24 13 6 9 0 145)
    (h80 : Job 13 24 13 6 11 0 145)
    (h81 : Job 13 24 13 6 13 0 145)
    (h82 : Job 13 24 13 6 15 0 145)
    (h83 : Job 13 24 13 6 17 0 145)
    (h84 : Job 5 8 5 7 1 0 57)
    (h85 : Job 5 8 5 7 3 0 57)
    (h86 : Job 5 8 5 7 5 0 57)
    (h87 : Job 7 12 7 7 1 0 85)
    (h88 : Job 7 12 7 7 3 0 85)
    (h89 : Job 7 12 7 7 5 0 85)
    (h90 : Job 11 20 11 7 1 0 141)
    (h91 : Job 11 20 11 7 3 0 141)
    (h92 : Job 11 20 11 7 5 0 141)
    (h93 : Job 11 20 11 7 7 0 141)
    (h94 : Job 13 24 13 7 1 0 169)
    (h95 : Job 13 24 13 7 3 0 169)
    (h96 : Job 13 24 13 7 5 0 169)
    (h97 : Job 13 24 13 7 7 0 169)
    (h98 : Job 13 24 13 7 9 0 169)
    (h99 : Job 5 8 5 8 1 0 65)
    (h100 : Job 5 8 5 8 3 0 65)
    (h101 : Job 5 8 5 8 5 0 65)
    (h102 : Job 7 12 7 8 1 0 97)
    (h103 : Job 7 12 7 8 3 0 97)
    (h104 : Job 7 12 7 8 5 0 97)
    (h105 : Job 7 12 7 8 7 0 97)
    (h106 : Job 11 20 11 8 1 0 161)
    (h107 : Job 11 20 11 8 3 0 161)
    (h108 : Job 11 20 11 8 5 0 161)
    (h109 : Job 11 20 11 8 7 0 161)
    (h110 : Job 11 20 11 8 9 0 161)
    (h111 : Job 13 24 13 8 1 0 193)
    (h112 : Job 13 24 13 8 3 0 193)
    (h113 : Job 13 24 13 8 5 0 193)
    (h114 : Job 13 24 13 8 7 0 193)
    (h115 : Job 13 24 13 8 9 0 193)
    (h116 : Job 17 32 17 8 1 0 257)
    (h117 : Job 17 32 17 8 3 0 257)
    (h118 : Job 17 32 17 8 5 0 257)
    (h119 : Job 17 32 17 8 7 0 257)
    (h120 : Job 17 32 17 8 9 0 257)
    (h121 : Job 17 32 17 8 11 0 257)
    (h122 : Job 5 8 5 9 1 0 73)
    (h123 : Job 5 8 5 9 3 0 73)
    (h124 : Job 5 8 5 9 5 0 73)
    (h125 : Job 7 12 7 9 1 0 109)
    (h126 : Job 7 12 7 9 3 0 109)
    (h127 : Job 7 12 7 9 5 0 109)
    (h128 : Job 7 12 7 9 7 0 109)
    (h129 : Job 11 20 11 9 1 0 181)
    (h130 : Job 11 20 11 9 3 0 181)
    (h131 : Job 11 20 11 9 5 0 181)
    (h132 : Job 11 20 11 9 7 0 181)
    (h133 : Job 11 20 11 9 9 0 181)
    (h134 : Job 13 24 13 9 1 0 217)
    (h135 : Job 13 24 13 9 3 0 217)
    (h136 : Job 13 24 13 9 5 0 217)
    (h137 : Job 13 24 13 9 7 0 217)
    (h138 : Job 13 24 13 9 9 0 217)
    (h139 : Job 17 32 17 9 1 0 289)
    (h140 : Job 17 32 17 9 3 0 289)
    (h141 : Job 17 32 17 9 5 0 289)
    (h142 : Job 17 32 17 9 7 0 289)
    (h143 : Job 17 32 17 9 9 0 289)
    (h144 : Job 17 32 17 9 11 0 289)
    (h145 : Job 19 36 19 9 1 0 325)
    (h146 : Job 19 36 19 9 3 0 325)
    (h147 : Job 19 36 19 9 5 0 325)
    (h148 : Job 19 36 19 9 7 0 325)
    (h149 : Job 19 36 19 9 9 0 325)
    (h150 : Job 19 36 19 9 11 0 325)
    (h151 : Job 19 36 19 9 13 0 325)
    : Roots := by
  exact viaItemsList
    (allJobsCons 3 3 1 h0
    (allJobsCons 3 3 3 h1
    (allJobsCons 5 3 1 h2
    (allJobsCons 5 3 3 h3
    (allJobsCons 5 3 5 h4
    (allJobsCons 3 4 1 h5
    (allJobsCons 3 4 3 h6
    (allJobsCons 3 4 5 h7
    (allJobsCons 5 4 1 h8
    (allJobsCons 5 4 3 h9
    (allJobsCons 5 4 5 h10
    (allJobsCons 5 4 7 h11
    (allJobsCons 7 4 1 h12
    (allJobsCons 7 4 3 h13
    (allJobsCons 7 4 5 h14
    (allJobsCons 7 4 7 h15
    (allJobsCons 7 4 9 h16
    (allJobsCons 3 5 1 h17
    (allJobsCons 3 5 3 h18
    (allJobsCons 3 5 5 h19
    (allJobsCons 5 5 1 h20
    (allJobsCons 5 5 3 h21
    (allJobsCons 5 5 5 h22
    (allJobsCons 5 5 7 h23
    (allJobsCons 7 5 1 h24
    (allJobsCons 7 5 3 h25
    (allJobsCons 7 5 5 h26
    (allJobsCons 7 5 7 h27
    (allJobsCons 7 5 9 h28
    (allJobsCons 3 6 1 h29
    (allJobsCons 3 6 3 h30
    (allJobsCons 3 6 5 h31
    (allJobsCons 3 6 7 h32
    (allJobsCons 5 6 1 h33
    (allJobsCons 5 6 3 h34
    (allJobsCons 5 6 5 h35
    (allJobsCons 5 6 7 h36
    (allJobsCons 5 6 9 h37
    (allJobsCons 7 6 1 h38
    (allJobsCons 7 6 3 h39
    (allJobsCons 7 6 5 h40
    (allJobsCons 7 6 7 h41
    (allJobsCons 7 6 9 h42
    (allJobsCons 7 6 11 h43
    (allJobsCons 11 6 1 h44
    (allJobsCons 11 6 3 h45
    (allJobsCons 11 6 5 h46
    (allJobsCons 11 6 7 h47
    (allJobsCons 11 6 9 h48
    (allJobsCons 11 6 11 h49
    (allJobsCons 11 6 13 h50
    (allJobsCons 11 6 15 h51
    (allJobsCons 3 7 1 h52
    (allJobsCons 3 7 3 h53
    (allJobsCons 3 7 5 h54
    (allJobsCons 3 7 7 h55
    (allJobsCons 5 7 1 h56
    (allJobsCons 5 7 3 h57
    (allJobsCons 5 7 5 h58
    (allJobsCons 5 7 7 h59
    (allJobsCons 5 7 9 h60
    (allJobsCons 7 7 1 h61
    (allJobsCons 7 7 3 h62
    (allJobsCons 7 7 5 h63
    (allJobsCons 7 7 7 h64
    (allJobsCons 7 7 9 h65
    (allJobsCons 7 7 11 h66
    (allJobsCons 11 7 1 h67
    (allJobsCons 11 7 3 h68
    (allJobsCons 11 7 5 h69
    (allJobsCons 11 7 7 h70
    (allJobsCons 11 7 9 h71
    (allJobsCons 11 7 11 h72
    (allJobsCons 11 7 13 h73
    (allJobsCons 11 7 15 h74
    (allJobsCons 13 7 1 h75
    (allJobsCons 13 7 3 h76
    (allJobsCons 13 7 5 h77
    (allJobsCons 13 7 7 h78
    (allJobsCons 13 7 9 h79
    (allJobsCons 13 7 11 h80
    (allJobsCons 13 7 13 h81
    (allJobsCons 13 7 15 h82
    (allJobsCons 13 7 17 h83
    (allJobsCons 5 8 1 h84
    (allJobsCons 5 8 3 h85
    (allJobsCons 5 8 5 h86
    (allJobsCons 7 8 1 h87
    (allJobsCons 7 8 3 h88
    (allJobsCons 7 8 5 h89
    (allJobsCons 11 8 1 h90
    (allJobsCons 11 8 3 h91
    (allJobsCons 11 8 5 h92
    (allJobsCons 11 8 7 h93
    (allJobsCons 13 8 1 h94
    (allJobsCons 13 8 3 h95
    (allJobsCons 13 8 5 h96
    (allJobsCons 13 8 7 h97
    (allJobsCons 13 8 9 h98
    (allJobsCons 5 9 1 h99
    (allJobsCons 5 9 3 h100
    (allJobsCons 5 9 5 h101
    (allJobsCons 7 9 1 h102
    (allJobsCons 7 9 3 h103
    (allJobsCons 7 9 5 h104
    (allJobsCons 7 9 7 h105
    (allJobsCons 11 9 1 h106
    (allJobsCons 11 9 3 h107
    (allJobsCons 11 9 5 h108
    (allJobsCons 11 9 7 h109
    (allJobsCons 11 9 9 h110
    (allJobsCons 13 9 1 h111
    (allJobsCons 13 9 3 h112
    (allJobsCons 13 9 5 h113
    (allJobsCons 13 9 7 h114
    (allJobsCons 13 9 9 h115
    (allJobsCons 17 9 1 h116
    (allJobsCons 17 9 3 h117
    (allJobsCons 17 9 5 h118
    (allJobsCons 17 9 7 h119
    (allJobsCons 17 9 9 h120
    (allJobsCons 17 9 11 h121
    (allJobsCons 5 10 1 h122
    (allJobsCons 5 10 3 h123
    (allJobsCons 5 10 5 h124
    (allJobsCons 7 10 1 h125
    (allJobsCons 7 10 3 h126
    (allJobsCons 7 10 5 h127
    (allJobsCons 7 10 7 h128
    (allJobsCons 11 10 1 h129
    (allJobsCons 11 10 3 h130
    (allJobsCons 11 10 5 h131
    (allJobsCons 11 10 7 h132
    (allJobsCons 11 10 9 h133
    (allJobsCons 13 10 1 h134
    (allJobsCons 13 10 3 h135
    (allJobsCons 13 10 5 h136
    (allJobsCons 13 10 7 h137
    (allJobsCons 13 10 9 h138
    (allJobsCons 17 10 1 h139
    (allJobsCons 17 10 3 h140
    (allJobsCons 17 10 5 h141
    (allJobsCons 17 10 7 h142
    (allJobsCons 17 10 9 h143
    (allJobsCons 17 10 11 h144
    (allJobsCons 19 10 1 h145
    (allJobsCons 19 10 3 h146
    (allJobsCons 19 10 5 h147
    (allJobsCons 19 10 7 h148
    (allJobsCons 19 10 9 h149
    (allJobsCons 19 10 11 h150
    (allJobsCons 19 10 13 h151
      allJobsNil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

end Zed08
