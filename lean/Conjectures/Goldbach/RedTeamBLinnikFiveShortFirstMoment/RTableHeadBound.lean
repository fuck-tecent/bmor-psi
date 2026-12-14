import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.RTableHead
import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.ROrbitDivisors
import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.ROrbitHead
import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.ROrbitControl
import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.ROrderTable

/-! Short-shift estimates adapted from BlueLinnikSubpowerTripleVariance.TableHeadBound
(Goldbach-Proofs, d602db3e9). -/

/- AliasHeadRows -/
section

/-!
The rounded second moment is summed in independent blocks. All block
values are checked by kernel reduction.
-/

namespace GBLin.Alias.KHead

def expected (n : ℕ) : ℤ :=
  if n < 50 then
    if n < 25 then
      if n < 12 then
        if n < 6 then
          if n < 3 then
            if n < 1 then
              -22900290896874159
            else
              if n < 2 then
                -20367115397141292
              else
                -19692781942457932
          else
            if n < 4 then
              -23160881603533194
            else
              if n < 5 then
                -22290342842913825
              else
                -23392544880843519
        else
          if n < 9 then
            if n < 7 then
              -14643358245575209
            else
              if n < 8 then
                -27860611203920438
              else
                -21863674438721052
          else
            if n < 10 then
              -11900060752076843
            else
              if n < 11 then
                -21854878690076704
              else
                -21865209667661904
      else
        if n < 18 then
          if n < 15 then
            if n < 13 then
              -21852645342261526
            else
              if n < 14 then
                -21855623418093750
              else
                -13993219907706508
          else
            if n < 16 then
              -10927291020306941
            else
              if n < 17 then
                -14643867263261469
              else
                -21866512527727146
        else
          if n < 21 then
            if n < 19 then
              -21851282428746558
            else
              if n < 20 then
                -21856148499001956
              else
                -10931841365277933
          else
            if n < 23 then
              if n < 22 then
                -10927565779075636
              else
                -10926438976321283
            else
              if n < 24 then
                -10932917197191321
              else
                -10926102872493261
    else
      if n < 37 then
        if n < 31 then
          if n < 28 then
            if n < 26 then
              -10927961524235191
            else
              if n < 27 then
                -10931775226292119
              else
                -10927324729160863
          else
            if n < 29 then
              -10926758661261793
            else
              if n < 30 then
                -10932675166011655
              else
                -10926073572580610
        else
          if n < 34 then
            if n < 32 then
              -10927885422010226
            else
              if n < 33 then
                -10931818611038431
              else
                -3597479854751543
          else
            if n < 35 then
              0
            else
              if n < 36 then
                0
              else
                0
      else
        if n < 43 then
          if n < 40 then
            if n < 38 then
              0
            else
              if n < 39 then
                0
              else
                0
          else
            if n < 41 then
              0
            else
              if n < 42 then
                0
              else
                0
        else
          if n < 46 then
            if n < 44 then
              0
            else
              if n < 45 then
                0
              else
                0
          else
            if n < 48 then
              if n < 47 then
                0
              else
                0
            else
              if n < 49 then
                0
              else
                0
  else
    if n < 75 then
      if n < 62 then
        if n < 56 then
          if n < 53 then
            if n < 51 then
              10931585427752042
            else
              if n < 52 then
                10927165672139153
              else
                10926923766810425
          else
            if n < 54 then
              10932994993707066
            else
              if n < 55 then
                10926173923977819
              else
                10928414078061692
        else
          if n < 59 then
            if n < 57 then
              10931234018159530
            else
              if n < 58 then
                10927471756327445
              else
                10926267165397359
          else
            if n < 60 then
              10933100205985254
            else
              if n < 61 then
                10925956333677540
              else
                10927982158178164
      else
        if n < 68 then
          if n < 65 then
            if n < 63 then
              10932296027383955
            else
              if n < 64 then
                10926777219547115
              else
                10926959240584492
          else
            if n < 66 then
              10932821061810898
            else
              if n < 67 then
                10926383861755522
              else
                10927466429255664
        else
          if n < 71 then
            if n < 69 then
              10931684478953534
            else
              if n < 70 then
                10927601546176276
              else
                10926650272438110
          else
            if n < 73 then
              if n < 72 then
                10933286559419861
              else
                10925571423141537
            else
              if n < 74 then
                10928260380222746
              else
                10931242921252556
    else
      if n < 87 then
        if n < 81 then
          if n < 78 then
            if n < 76 then
              10927487393405368
            else
              if n < 77 then
                10927123023699157
              else
                10932724135648926
          else
            if n < 79 then
              10926006686697625
            else
              if n < 80 then
                10927913045302406
              else
                10932038193092394
        else
          if n < 84 then
            if n < 82 then
              10926740456083991
            else
              if n < 83 then
                10926964864191824
              else
                10933144432554558
          else
            if n < 85 then
              10926070078513694
            else
              if n < 86 then
                10927572592891014
              else
                10931550004147095
      else
        if n < 93 then
          if n < 90 then
            if n < 88 then
              10927694432599191
            else
              if n < 89 then
                10926677384327674
              else
                10933227877010587
          else
            if n < 91 then
              10926049482788591
            else
              if n < 92 then
                10927979831410905
              else
                10931369189379268
        else
          if n < 96 then
            if n < 94 then
              10927312990493462
            else
              if n < 95 then
                10926496981843845
              else
                10932993054280973
          else
            if n < 98 then
              if n < 97 then
                10925941315685489
              else
                10928503077952094
            else
              if n < 99 then
                10931996062580862
              else
                10926961305147414

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem b0 : block 10000 0 = expected 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem b1 : block 10000 1 = expected 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem b2 : block 10000 2 = expected 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem b3 : block 10000 3 = expected 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem b4 : block 10000 4 = expected 4 := by decide +kernel
set_option maxHeartbeats 10000000 in
private theorem b5 : block 10000 5 = expected 5 := by decide +kernel
set_option maxHeartbeats 10000000 in
private theorem b6 : block 10000 6 = expected 6 := by decide +kernel
set_option maxHeartbeats 10000000 in
private theorem b7 : block 10000 7 = expected 7 := by decide +kernel
set_option maxHeartbeats 10000000 in
private theorem b8 : block 10000 8 = expected 8 := by decide +kernel
set_option maxHeartbeats 10000000 in
private theorem b9 : block 10000 9 = expected 9 := by decide +kernel
set_option maxHeartbeats 10000000 in
private theorem b10 : block 10000 10 = expected 10 := by decide +kernel
set_option maxHeartbeats 10000000 in
private theorem b11 : block 10000 11 = expected 11 := by decide +kernel
set_option maxHeartbeats 10000000 in
private theorem b12 : block 10000 12 = expected 12 := by decide +kernel
set_option maxHeartbeats 10000000 in
private theorem b13 : block 10000 13 = expected 13 := by decide +kernel
set_option maxHeartbeats 10000000 in
private theorem b14 : block 10000 14 = expected 14 := by decide +kernel
set_option maxHeartbeats 10000000 in
private theorem b15 : block 10000 15 = expected 15 := by decide +kernel
set_option maxHeartbeats 10000000 in
private theorem b16 : block 10000 16 = expected 16 := by decide +kernel
set_option maxHeartbeats 10000000 in
private theorem b17 : block 10000 17 = expected 17 := by decide +kernel
set_option maxHeartbeats 10000000 in
private theorem b18 : block 10000 18 = expected 18 := by decide +kernel
set_option maxHeartbeats 10000000 in
private theorem b19 : block 10000 19 = expected 19 := by decide +kernel
set_option maxHeartbeats 10000000 in
private theorem b20 : block 10000 20 = expected 20 := by decide +kernel
set_option maxHeartbeats 10000000 in
private theorem b21 : block 10000 21 = expected 21 := by decide +kernel
set_option maxHeartbeats 10000000 in
private theorem b22 : block 10000 22 = expected 22 := by decide +kernel
set_option maxHeartbeats 10000000 in
private theorem b23 : block 10000 23 = expected 23 := by decide +kernel
set_option maxHeartbeats 10000000 in
private theorem b24 : block 10000 24 = expected 24 := by decide +kernel
set_option maxHeartbeats 10000000 in
private theorem b25 : block 10000 25 = expected 25 := by decide +kernel
set_option maxHeartbeats 10000000 in
private theorem b26 : block 10000 26 = expected 26 := by decide +kernel
set_option maxHeartbeats 10000000 in
private theorem b27 : block 10000 27 = expected 27 := by decide +kernel
set_option maxHeartbeats 10000000 in
private theorem b28 : block 10000 28 = expected 28 := by decide +kernel
set_option maxHeartbeats 10000000 in
private theorem b29 : block 10000 29 = expected 29 := by decide +kernel
set_option maxHeartbeats 10000000 in
private theorem b30 : block 10000 30 = expected 30 := by decide +kernel
set_option maxHeartbeats 10000000 in
private theorem b31 : block 10000 31 = expected 31 := by decide +kernel
set_option maxHeartbeats 10000000 in
private theorem b32 : block 10000 32 = expected 32 := by decide +kernel
set_option maxHeartbeats 10000000 in
private theorem b33 : block 10000 33 = expected 33 := by decide +kernel
set_option maxHeartbeats 10000000 in
private theorem b34 : block 10000 34 = expected 34 := by decide +kernel
set_option maxHeartbeats 10000000 in
private theorem b35 : block 10000 35 = expected 35 := by decide +kernel
set_option maxHeartbeats 10000000 in
private theorem b36 : block 10000 36 = expected 36 := by decide +kernel
set_option maxHeartbeats 10000000 in
private theorem b37 : block 10000 37 = expected 37 := by decide +kernel
set_option maxHeartbeats 10000000 in
private theorem b38 : block 10000 38 = expected 38 := by decide +kernel
set_option maxHeartbeats 10000000 in
private theorem b39 : block 10000 39 = expected 39 := by decide +kernel
set_option maxHeartbeats 10000000 in
private theorem b40 : block 10000 40 = expected 40 := by decide +kernel
set_option maxHeartbeats 10000000 in
private theorem b41 : block 10000 41 = expected 41 := by decide +kernel
set_option maxHeartbeats 10000000 in
private theorem b42 : block 10000 42 = expected 42 := by decide +kernel
set_option maxHeartbeats 10000000 in
private theorem b43 : block 10000 43 = expected 43 := by decide +kernel
set_option maxHeartbeats 10000000 in
private theorem b44 : block 10000 44 = expected 44 := by decide +kernel
set_option maxHeartbeats 10000000 in
private theorem b45 : block 10000 45 = expected 45 := by decide +kernel
set_option maxHeartbeats 10000000 in
private theorem b46 : block 10000 46 = expected 46 := by decide +kernel
set_option maxHeartbeats 10000000 in
private theorem b47 : block 10000 47 = expected 47 := by decide +kernel
set_option maxHeartbeats 10000000 in
private theorem b48 : block 10000 48 = expected 48 := by decide +kernel
set_option maxHeartbeats 10000000 in
private theorem b49 : block 10000 49 = expected 49 := by decide +kernel
set_option maxHeartbeats 10000000 in
private theorem b50 : block 10000 50 = expected 50 := by decide +kernel
set_option maxHeartbeats 10000000 in
private theorem b51 : block 10000 51 = expected 51 := by decide +kernel
set_option maxHeartbeats 10000000 in
private theorem b52 : block 10000 52 = expected 52 := by decide +kernel
set_option maxHeartbeats 10000000 in
private theorem b53 : block 10000 53 = expected 53 := by decide +kernel
set_option maxHeartbeats 10000000 in
private theorem b54 : block 10000 54 = expected 54 := by decide +kernel
set_option maxHeartbeats 10000000 in
private theorem b55 : block 10000 55 = expected 55 := by decide +kernel
set_option maxHeartbeats 10000000 in
private theorem b56 : block 10000 56 = expected 56 := by decide +kernel
set_option maxHeartbeats 10000000 in
private theorem b57 : block 10000 57 = expected 57 := by decide +kernel
set_option maxHeartbeats 10000000 in
private theorem b58 : block 10000 58 = expected 58 := by decide +kernel
set_option maxHeartbeats 10000000 in
private theorem b59 : block 10000 59 = expected 59 := by decide +kernel
set_option maxHeartbeats 10000000 in
private theorem b60 : block 10000 60 = expected 60 := by decide +kernel
set_option maxHeartbeats 10000000 in
private theorem b61 : block 10000 61 = expected 61 := by decide +kernel
set_option maxHeartbeats 10000000 in
private theorem b62 : block 10000 62 = expected 62 := by decide +kernel
set_option maxHeartbeats 10000000 in
private theorem b63 : block 10000 63 = expected 63 := by decide +kernel
set_option maxHeartbeats 10000000 in
private theorem b64 : block 10000 64 = expected 64 := by decide +kernel
set_option maxHeartbeats 10000000 in
private theorem b65 : block 10000 65 = expected 65 := by decide +kernel
set_option maxHeartbeats 10000000 in
private theorem b66 : block 10000 66 = expected 66 := by decide +kernel
set_option maxHeartbeats 10000000 in
private theorem b67 : block 10000 67 = expected 67 := by decide +kernel
set_option maxHeartbeats 10000000 in
private theorem b68 : block 10000 68 = expected 68 := by decide +kernel
set_option maxHeartbeats 10000000 in
private theorem b69 : block 10000 69 = expected 69 := by decide +kernel
set_option maxHeartbeats 10000000 in
private theorem b70 : block 10000 70 = expected 70 := by decide +kernel
set_option maxHeartbeats 10000000 in
private theorem b71 : block 10000 71 = expected 71 := by decide +kernel
set_option maxHeartbeats 10000000 in
private theorem b72 : block 10000 72 = expected 72 := by decide +kernel
set_option maxHeartbeats 10000000 in
private theorem b73 : block 10000 73 = expected 73 := by decide +kernel
set_option maxHeartbeats 10000000 in
private theorem b74 : block 10000 74 = expected 74 := by decide +kernel
set_option maxHeartbeats 10000000 in
private theorem b75 : block 10000 75 = expected 75 := by decide +kernel
set_option maxHeartbeats 10000000 in
private theorem b76 : block 10000 76 = expected 76 := by decide +kernel
set_option maxHeartbeats 10000000 in
private theorem b77 : block 10000 77 = expected 77 := by decide +kernel
set_option maxHeartbeats 10000000 in
private theorem b78 : block 10000 78 = expected 78 := by decide +kernel
set_option maxHeartbeats 10000000 in
private theorem b79 : block 10000 79 = expected 79 := by decide +kernel
set_option maxHeartbeats 10000000 in
private theorem b80 : block 10000 80 = expected 80 := by decide +kernel
set_option maxHeartbeats 10000000 in
private theorem b81 : block 10000 81 = expected 81 := by decide +kernel
set_option maxHeartbeats 10000000 in
private theorem b82 : block 10000 82 = expected 82 := by decide +kernel
set_option maxHeartbeats 10000000 in
private theorem b83 : block 10000 83 = expected 83 := by decide +kernel
set_option maxHeartbeats 10000000 in
private theorem b84 : block 10000 84 = expected 84 := by decide +kernel
set_option maxHeartbeats 10000000 in
private theorem b85 : block 10000 85 = expected 85 := by decide +kernel
set_option maxHeartbeats 10000000 in
private theorem b86 : block 10000 86 = expected 86 := by decide +kernel
set_option maxHeartbeats 10000000 in
private theorem b87 : block 10000 87 = expected 87 := by decide +kernel
set_option maxHeartbeats 10000000 in
private theorem b88 : block 10000 88 = expected 88 := by decide +kernel
set_option maxHeartbeats 10000000 in
private theorem b89 : block 10000 89 = expected 89 := by decide +kernel
set_option maxHeartbeats 10000000 in
private theorem b90 : block 10000 90 = expected 90 := by decide +kernel
set_option maxHeartbeats 10000000 in
private theorem b91 : block 10000 91 = expected 91 := by decide +kernel
set_option maxHeartbeats 10000000 in
private theorem b92 : block 10000 92 = expected 92 := by decide +kernel
set_option maxHeartbeats 10000000 in
private theorem b93 : block 10000 93 = expected 93 := by decide +kernel
set_option maxHeartbeats 10000000 in
private theorem b94 : block 10000 94 = expected 94 := by decide +kernel
set_option maxHeartbeats 10000000 in
private theorem b95 : block 10000 95 = expected 95 := by decide +kernel
set_option maxHeartbeats 10000000 in
private theorem b96 : block 10000 96 = expected 96 := by decide +kernel
set_option maxHeartbeats 10000000 in
private theorem b97 : block 10000 97 = expected 97 := by decide +kernel
set_option maxHeartbeats 10000000 in
private theorem b98 : block 10000 98 = expected 98 := by decide +kernel
set_option maxHeartbeats 10000000 in
private theorem b99 : block 10000 99 = expected 99 := by decide +kernel

set_option maxHeartbeats 1800000 in
private theorem all_blocks (i : ℕ) (hi : i < 100) : block 10000 i = expected i := by
  interval_cases i
  · exact b0
  · exact b1
  · exact b2
  · exact b3
  · exact b4
  · exact b5
  · exact b6
  · exact b7
  · exact b8
  · exact b9
  · exact b10
  · exact b11
  · exact b12
  · exact b13
  · exact b14
  · exact b15
  · exact b16
  · exact b17
  · exact b18
  · exact b19
  · exact b20
  · exact b21
  · exact b22
  · exact b23
  · exact b24
  · exact b25
  · exact b26
  · exact b27
  · exact b28
  · exact b29
  · exact b30
  · exact b31
  · exact b32
  · exact b33
  · exact b34
  · exact b35
  · exact b36
  · exact b37
  · exact b38
  · exact b39
  · exact b40
  · exact b41
  · exact b42
  · exact b43
  · exact b44
  · exact b45
  · exact b46
  · exact b47
  · exact b48
  · exact b49
  · exact b50
  · exact b51
  · exact b52
  · exact b53
  · exact b54
  · exact b55
  · exact b56
  · exact b57
  · exact b58
  · exact b59
  · exact b60
  · exact b61
  · exact b62
  · exact b63
  · exact b64
  · exact b65
  · exact b66
  · exact b67
  · exact b68
  · exact b69
  · exact b70
  · exact b71
  · exact b72
  · exact b73
  · exact b74
  · exact b75
  · exact b76
  · exact b77
  · exact b78
  · exact b79
  · exact b80
  · exact b81
  · exact b82
  · exact b83
  · exact b84
  · exact b85
  · exact b86
  · exact b87
  · exact b88
  · exact b89
  · exact b90
  · exact b91
  · exact b92
  · exact b93
  · exact b94
  · exact b95
  · exact b96
  · exact b97
  · exact b98
  · exact b99

theorem total_rows : total 10000 = 127848887240372 := by
  have he : (List.range 100).map (block 10000) = (List.range 100).map expected :=
    List.map_congr_left fun i hi => all_blocks i (List.mem_range.mp hi)
  change ((List.range 100).map (block 10000)).sum = _
  rw [he]
  decide +kernel

end GBLin.Alias.KHead

end

/- AliasHeadMoment -/
section

/-!
A probabilistic Euler product for the primitive second moment. The
squarefree divisor parametrization follows the one used for A_sum in
AliasTailKnownDefs. The inclusion probability of p is 1/(p-1)^2.
-/

noncomputable section
open Finset
namespace GBLin.Alias.KHead

def primes (n : ℕ) : Finset ℕ := knownPrimes.filter fun p => tailOrder p ∣ n

def num (s : Finset ℕ) := ∏ p ∈ s, p

def alpha (p : ℕ) : ℝ := 1 / ((p:ℝ)-1)^2

def beta (p : ℕ) : ℝ := ((p:ℝ)*((p:ℝ)-2)) / ((p:ℝ)-1)^2

def gammaP (p : ℕ) : ℝ := 1 / ((p:ℝ)-2)

def cFac (n : ℕ) : ℝ := ∏ p ∈ primes n, beta p

def lFac (n : ℕ) : ℝ := ∏ p ∈ primes n, ((p:ℝ)-1)/((p:ℝ)-2)

def exactMass (n : ℕ) : ℝ :=
  ∑ q ∈ knownQ.filter (fun q => tailOrder q = n), tailMoment q 1

def allMass (n : ℕ) : ℝ :=
  ∑ q ∈ knownQ.filter (fun q => tailOrder q ∣ n), tailMoment q 1

theorem exact_nonneg (n : ℕ) : 0 ≤ exactMass n := sum_nonneg fun _ _ => tailMoment_nonneg _ _

theorem exact_group (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ n.divisors, exactMass d = allMass n := by
  simp only [allMass,exactMass,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  simp only [sum_ite_eq,Nat.mem_divisors,and_iff_left hn.ne']

theorem p_prime {s : Finset ℕ} (hs : s ⊆ knownPrimes) (p : ℕ) (hp : p ∈ s) : Nat.Prime p :=
  (mem_knownPrimes.mp (hs hp)).2.1

theorem p_gt {p : ℕ} (hp : p ∈ knownPrimes) : 2 < p := by
  obtain ⟨_,hpr,ho⟩ := mem_knownPrimes.mp hp
  obtain ⟨i,hi⟩ := ho
  have := hpr.two_le
  omega

theorem num_mem {s : Finset ℕ} (hs : s ⊆ knownPrimes) : num s ∈ knownQ := by
  have hp : 0 < ∏ p ∈ knownPrimes, p := prod_pos fun _ hp => (mem_knownPrimes.mp hp).2.1.pos
  exact Nat.mem_divisors.mpr ⟨prod_dvd_prod_of_subset _ _ id hs,hp.ne'⟩

theorem num_pf {s : Finset ℕ} (hs : s ⊆ knownPrimes) : (num s).primeFactors = s :=
  Nat.primeFactors_prod (p_prime hs)

theorem sub_iff {s : Finset ℕ} (hs : s ⊆ knownPrimes) (n : ℕ) :
    s ⊆ primes n ↔ tailOrder (num s) ∣ n := by
  rw [tailOrder_dvd_primes (mem_knownQ.mp (num_mem hs)).2.1,num_pf hs]
  exact ⟨fun h _ hp => (mem_filter.mp (h hp)).2,fun h _ hp => mem_filter.mpr ⟨hs hp,h _ hp⟩⟩

theorem primes_sub (n : ℕ) : primes n ⊆ knownPrimes := filter_subset _ _

private theorem all_to_sub (n : ℕ) :
    allMass n = ∑ s ∈ (primes n).powerset, tailMoment (num s) 1 := by
  symm
  refine sum_bij (fun s _ => num s) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro s hs
    have h := mem_powerset.mp hs
    have hp := h.trans (primes_sub n)
    exact mem_filter.mpr ⟨num_mem hp,(sub_iff hp n).mp h⟩
  · intro s hs t ht he
    have h := congrArg Nat.primeFactors he
    rwa [num_pf ((mem_powerset.mp hs).trans (primes_sub n)),
      num_pf ((mem_powerset.mp ht).trans (primes_sub n))] at h
  · intro q hq
    obtain ⟨hq,hd⟩ := mem_filter.mp hq
    obtain ⟨ho,hs,hk⟩ := mem_knownQ.mp hq
    refine ⟨q.primeFactors,mem_powerset.mpr ?_,Nat.prod_primeFactors_of_squarefree hs⟩
    intro p hp
    exact mem_filter.mpr ⟨mem_knownPrimes.mpr ⟨hk _ hp,Nat.prime_of_mem_primeFactors hp,
      ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)⟩,(tailOrder_dvd_primes hs).mp hd p hp⟩

private theorem primitive_eq {s : Finset ℕ} (hs : s ⊆ knownPrimes) :
    tailMoment (num s) 1 = (∏ p ∈ s, alpha p) * AliasPack.prim (num s) 1 := by
  have hφ : ((num s).totient : ℝ) = ∏ p ∈ s, ((p:ℝ)-1) := by
    rw [Nat.totient_eq_div_primeFactors_mul, num_pf hs,
      show (∏ p ∈ s, p) = num s from rfl,Nat.div_self (mem_knownQ.mp (num_mem hs)).1.pos,
      one_mul,Nat.cast_prod]
    exact prod_congr rfl fun p hp => by rw [Nat.cast_sub (p_prime hs p hp).one_le,Nat.cast_one]
  rw [tailMoment,hφ]
  unfold alpha
  rw [prod_div_distrib,prod_const_one,prod_pow,one_div,div_eq_inv_mul]

private theorem raw_to_sub {u : Finset ℕ} (hu : u ⊆ knownPrimes) :
    AliasPack.raw (num u) 1 = ∑ s ∈ u.powerset, AliasPack.prim (num s) 1 := by
  have ho := (mem_knownQ.mp (num_mem hu)).1
  rw [AliasPack.raw_eq_sum ho]
  symm
  refine sum_bij (fun s _ => num s) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro s hs
    exact Nat.mem_divisors.mpr ⟨prod_dvd_prod_of_subset _ _ id (mem_powerset.mp hs),ho.pos.ne'⟩
  · intro s hs t ht he
    have h := congrArg Nat.primeFactors he
    rwa [num_pf ((mem_powerset.mp hs).trans hu),num_pf ((mem_powerset.mp ht).trans hu)] at h
  · intro q hq
    have hd := (Nat.mem_divisors.mp hq).1
    have h := Nat.primeFactors_mono hd ho.pos.ne'
    rw [num_pf hu] at h
    exact ⟨q.primeFactors,mem_powerset.mpr h,Nat.prod_primeFactors_of_squarefree
      ((mem_knownQ.mp (num_mem hu)).2.1.squarefree_of_dvd hd)⟩

private def mass (P u : Finset ℕ) : ℝ := (∏ p ∈ u, alpha p) * (∏ p ∈ P \ u, beta p)

private theorem total_supersets {P s : Finset ℕ} (hP : P ⊆ knownPrimes) (hs : s ⊆ P) :
    (∑ u ∈ P.powerset, if s ⊆ u then mass P u else 0) = ∏ p ∈ s, alpha p := by
  let b (p : ℕ) := if p ∈ s then 0 else beta p
  calc
    _ = ∏ p ∈ P, (alpha p + b p) := by
      rw [prod_add]
      refine sum_congr rfl fun u _ => ?_
      by_cases h : s ⊆ u
      · rw [ite_eq_left h]
        refine congrArg ((∏ p ∈ u, alpha p) * ·) (prod_congr rfl fun p hp => ?_)
        exact (ite_eq_right (show p ∉ s from fun hps => (mem_sdiff.mp hp).2 (h hps))).symm
      obtain ⟨p,hp,hpu⟩ := Finset.not_subset.mp h
      have he : ∏ p ∈ P \ u, b p = 0 :=
        prod_eq_zero (mem_sdiff.mpr ⟨hs hp,hpu⟩) (ite_eq_left hp)
      rw [ite_eq_right h,he,mul_zero]
    _ = ∏ p ∈ P, if p ∈ s then alpha p else 1 := by
      refine prod_congr rfl fun p hp => ?_
      unfold b
      split
      · exact add_zero _
      have h : (2:ℝ) < p := by exact_mod_cast p_gt (hP hp)
      have h' : 0 < (p:ℝ)-1 := by linarith
      unfold alpha beta
      field_simp
      ring
    _ = _ := by rw [prod_ite_mem,inter_eq_right.mpr hs]

private theorem raw_mass (n : ℕ) :
    allMass n = ∑ u ∈ (primes n).powerset, mass (primes n) u * AliasPack.raw (num u) 1 := by
  have hraw (u : Finset ℕ) (hu : u ∈ (primes n).powerset) :
      mass (primes n) u * AliasPack.raw (num u) 1 =
      ∑ s ∈ (primes n).powerset, (if s ⊆ u then mass (primes n) u else 0) *
        AliasPack.prim (num s) 1 := by
    have hp := mem_powerset.mp hu
    have he : ((primes n).powerset.filter fun s => s ⊆ u) = u.powerset := by
      ext s
      simp only [mem_filter,mem_powerset,and_iff_right_iff_imp]
      exact fun h => h.trans hp
    rw [raw_to_sub (hp.trans (primes_sub n)),mul_sum]
    simp only [ite_mul, zero_mul, ← sum_filter, he]
  rw [all_to_sub,sum_congr rfl hraw,sum_comm]
  refine sum_congr rfl fun s hs => ?_
  have hp := mem_powerset.mp hs
  rw [← sum_mul,total_supersets (primes_sub n) hp,primitive_eq (hp.trans (primes_sub n))]

theorem all_sum (n : ℕ) :
    allMass n = cFac n *
      ∑ u ∈ (primes n).powerset, (∏ p ∈ u, gammaP p) / (tailOrder (num u):ℝ) := by
  rw [raw_mass,mul_sum]
  refine sum_congr rfl fun u hu => ?_
  have hp := mem_powerset.mp hu
  have hq := (mem_knownQ.mp (num_mem (hp.trans (primes_sub n)))).1
  rw [AliasPack.raw_one hq (h:=tailOrder (num u)) rfl,mass,cFac,← prod_sdiff hp,
    ← mul_div_assoc, ← mul_div_assoc]
  congr 1
  rw [mul_comm (∏ p ∈ u, alpha p),mul_assoc,mul_assoc]
  congr 1
  rw [num,Nat.cast_prod,← prod_mul_distrib,← prod_mul_distrib]
  refine prod_congr rfl fun p h => ?_
  have hgt : (2:ℝ) < p := by exact_mod_cast p_gt (primes_sub n (hp h))
  have h₂ : 0 < (p:ℝ)-2 := by linarith
  have h₁ : 0 < (p:ℝ)-1 := by linarith
  unfold alpha beta gammaP
  field_simp

private theorem l_sum (n : ℕ) :
    lFac n = ∑ u ∈ (primes n).powerset, ∏ p ∈ u, gammaP p := by
  rw [← prod_one_add]
  refine prod_congr rfl fun p hp => ?_
  have h : (2:ℝ) < p := by exact_mod_cast p_gt (primes_sub n hp)
  have h' : 0 < (p:ℝ)-2 := by linarith
  unfold gammaP
  field_simp
  ring

private theorem totient_sum {n t : ℕ} (hn : 0 < n) (ht : t ∣ n) :
    (∑ d ∈ n.divisors, if t ∣ n/d then (d.totient:ℝ) else 0) = (n:ℝ)/t := by
  have ht₀ := Nat.pos_of_dvd_of_pos ht hn
  have htn := Nat.div_pos (Nat.le_of_dvd hn ht) ht₀
  have he : (n.divisors.filter (fun d => t ∣ n/d)) = (n/t).divisors := by
    ext d
    rw [mem_filter,Nat.mem_divisors,Nat.mem_divisors,and_iff_left hn.ne',
      and_iff_left htn.ne',Nat.dvd_div_iff_mul_dvd ht]
    exact ⟨fun h => by rw [mul_comm]; exact (Nat.dvd_div_iff_mul_dvd h.1).mp h.2,
      fun h => ⟨dvd_of_mul_left_dvd h,Nat.dvd_div_of_mul_dvd (by rwa [mul_comm])⟩⟩
  rw [← sum_filter,he,← Nat.cast_sum,Nat.sum_totient,Nat.cast_div ht (by positivity)]

theorem all_eq (n : ℕ) (hn : 0 < n) :
    allMass n = cFac n * (∑ d ∈ n.divisors, (d.totient:ℝ) * lFac (n/d)) / n := by
  have hsum (d : ℕ) (hd : d ∈ n.divisors) :
      (d.totient:ℝ) * lFac (n/d) = ∑ u ∈ (primes n).powerset,
        (if tailOrder (num u) ∣ n/d then (d.totient:ℝ) else 0) * ∏ p ∈ u, gammaP p := by
    have h : primes (n/d) ⊆ primes n := by
      intro p hp
      obtain ⟨hm,hp⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨hm,hp.trans (Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hd).1)⟩
    have he : ((primes n).powerset.filter fun u => tailOrder (num u) ∣ n/d) =
        (primes (n/d)).powerset := by
      ext u
      simp only [mem_filter,mem_powerset]
      exact ⟨fun h' => (sub_iff (h'.1.trans (primes_sub n)) _).mpr h'.2,
        fun h' => ⟨h'.trans h,(sub_iff (h'.trans (primes_sub (n/d))) _).mp h'⟩⟩
    rw [l_sum,mul_sum]
    simp only [ite_mul,zero_mul,← sum_filter,he]
  rw [all_sum,sum_congr rfl hsum,sum_comm,mul_div_assoc,sum_div]
  refine congrArg (cFac n * ·) ?_
  refine sum_congr rfl fun u hu => ?_
  have hp := mem_powerset.mp hu
  have ht := (sub_iff (hp.trans (primes_sub n)) n).mp hp
  rw [← sum_mul,totient_sum hn ht]
  have hn' : 0 < (n:ℝ) := by positivity
  field_simp

end GBLin.Alias.KHead

end

end

/- AliasHeadBound -/
section

/-!
Verified outward rounding of each primitive second moment. The
recursion for phiCore follows the small-factor argument of
AliasTailKnownInverse.muCore_eq. No precision is assumed for the
tabulated evaluations.
-/
noncomputable section
open Finset ArithmeticFunction
namespace GBLin.Alias.KHead

def DataOK : Prop := ∀ {n : ℕ}, 0 < n → n ≤ 150000 →
  (data n).Nodup ∧ (data n).toFinset = primes n

private theorem phi_eq (i n : ℕ) (hn : 0 < n) (hn' : n ≤ 150000)
    (hi : n < 2^i) : phiCore i n = n.totient := by
  induction i generalizing n with
  | zero => norm_num at hi; omega
  | succ i ih =>
    by_cases h1 : n = 1
    · simp [phiCore,h1]
    obtain ⟨hp,hd⟩ := factor150_prime (show 2 ≤ n by omega) hn'
    let p := factor150 n
    let m := n/p
    have hp2 : 2 ≤ p := hp.two_le
    have he : p*m = n := Nat.mul_div_cancel' hd
    have hm : 0 < m := Nat.div_pos (Nat.le_of_dvd hn hd) hp.pos
    have hm2 : m*2 ≤ n := by
      rw [← he,mul_comm]
      exact Nat.mul_le_mul_right m hp2
    have hmi : m < 2^i := by rw [pow_succ] at hi; omega
    rw [phiCore, ite_eq_right (by simpa only [beq_iff_eq] using h1)]
    change (if m % p == 0 then p else p-1) * phiCore i m = n.totient
    rw [ih m hm (by omega) hmi,← he]
    simp only [beq_iff_eq,← Nat.dvd_iff_mod_eq_zero]
    split
    · exact (Nat.totient_mul_of_dvd ‹p ∣ m›).symm
    · exact (Nat.totient_mul_of_prime_of_not_dvd hp ‹¬ p ∣ m›).symm

private theorem frac_eq (u v : ℕ → ℕ) {n : ℕ} (hok : DataOK) (hn : 0 < n) (hn' : n ≤ 150000)
    (hv : ∀ p ∈ knownPrimes, 0 < v p) :
    0 < (frac u v n).2 ∧
    ((frac u v n).1:ℝ)/(frac u v n).2 = ∏ p ∈ primes n, (u p:ℝ)/(v p:ℝ) := by
  have aux (l : List ℕ) :
      l.foldr (fun p (z : ℕ × ℕ) => (u p * z.1,v p * z.2)) (1,1) =
        ((l.map u).prod,(l.map v).prod) := by
    induction l with
    | nil => rfl
    | cons p l ih => simp only [List.foldr_cons,ih,List.map_cons,List.prod_cons]
  obtain ⟨hnd, he⟩ := hok hn hn'
  rw [frac, aux,← List.prod_toFinset _ hnd, ← List.prod_toFinset _ hnd, he]
  simp only [Nat.cast_prod,prod_div_distrib, and_true]
  exact prod_pos fun p hp => hv p (primes_sub n hp)

private theorem round_bounds (a b : ℕ) (hb : 0 < b) :
    ((a/b:ℕ):ℝ) ≤ (a:ℝ)/b ∧ (a:ℝ)/b ≤ ((a/b:ℕ):ℝ)+1 := by
  refine ⟨Nat.cast_div_le, (div_le_iff₀ (by positivity)).mpr ?_⟩
  rw [mul_comm]
  exact_mod_cast (Nat.lt_mul_div_succ a hb).le

private theorem lLow_bounds (hok : DataOK) {n : ℕ} (hn : 0 < n) (hn' : n ≤ 150000) :
    (lLow n:ℝ) ≤ (scale:ℝ)*lFac n ∧ (scale:ℝ)*lFac n ≤ (lLow n:ℝ)+1 := by
  let z := frac (fun p => p-1) (fun p => p-2) n
  have hh : 0 < z.2 ∧ (z.1:ℝ)/z.2 = lFac n := by
    obtain ⟨h,h'⟩ := frac_eq (fun p => p-1) (fun p => p-2) hok hn hn'
      (fun p hp => Nat.sub_pos_of_lt (p_gt hp))
    refine ⟨h,h'.trans ?_⟩
    refine prod_congr rfl fun p hp => ?_
    have hgt := p_gt (primes_sub n hp)
    rw [Nat.cast_sub (by omega : 1 ≤ p),Nat.cast_sub hgt.le,Nat.cast_one,Nat.cast_ofNat]
  have h := round_bounds (scale*z.1) z.2 hh.1
  rw [Nat.cast_mul,mul_div_assoc,hh.2] at h
  exact h

private def innerExact (n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors, (d.totient:ℝ)*lFac (n/d)

private theorem inner_bounds (hok : DataOK) {n : ℕ} (hn : 0 < n) (hn' : n ≤ 150000) :
    (inner n:ℝ) ≤ (scale:ℝ)*innerExact n ∧ (scale:ℝ)*innerExact n ≤ (inner n:ℝ)+n := by
  have he : (inner n:ℝ) = ∑ d ∈ n.divisors, (d.totient:ℝ)*(lLow (n/d):ℝ) := by
    rw [inner,← List.sum_toFinset _ (divs_nodup hn hn'), divs_eq hn hn',Nat.cast_sum]
    refine sum_congr rfl fun d hd => ?_
    have hdp := Nat.pos_of_mem_divisors hd
    have hdn := Nat.le_of_dvd hn (Nat.mem_divisors.mp hd).1
    rw [Nat.cast_mul,(cached_eq hdp).2,(cached_eq (Nat.div_pos hdn hdp)).1,
      phi_eq 18 d hdp (hdn.trans hn') (by omega)]
  rw [he,innerExact,mul_sum]
  have hh (d : ℕ) (hd : d ∈ n.divisors) :=
    lLow_bounds hok (Nat.div_pos (Nat.le_of_dvd hn (Nat.mem_divisors.mp hd).1)
      (Nat.pos_of_mem_divisors hd)) ((Nat.div_le_self _ _).trans hn')
  constructor
  · refine sum_le_sum fun d hd => ?_
    rw [mul_left_comm (scale:ℝ)]
    exact mul_le_mul_of_nonneg_left (hh d hd).1 (by positivity)
  · have het : (n:ℝ) = ∑ d ∈ n.divisors, (d.totient:ℝ) := by
      rw [← Nat.cast_sum,Nat.sum_totient]
    rw [het,← sum_add_distrib]
    refine sum_le_sum fun d hd => ?_
    rw [mul_left_comm (scale:ℝ)]
    simpa only [mul_add,mul_one] using mul_le_mul_of_nonneg_left (hh d hd).2
      (Nat.cast_nonneg d.totient)

private theorem cFac_bounds (n : ℕ) : 0 ≤ cFac n ∧ cFac n ≤ 1 := by
  have hh (p : ℕ) (hp : p ∈ primes n) : 0 ≤ beta p ∧ beta p ≤ 1 := by
    have h : (2:ℝ) < p := by exact_mod_cast p_gt (primes_sub n hp)
    have h₁ : 0 < (p:ℝ)-1 := by linarith
    rw [beta]
    refine ⟨div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr h.le)) (sq_nonneg _),
      (div_le_iff₀ (sq_pos_of_pos h₁)).mpr ?_⟩
    linarith only
  exact ⟨prod_nonneg fun p hp => (hh p hp).1,
    prod_le_one₀ (fun p hp => (hh p hp).1) (fun p hp => (hh p hp).2)⟩

theorem low_bounds (hok : DataOK) {n : ℕ} (hn : 0 < n) (hn' : n ≤ 150000) :
    (low n:ℝ) ≤ (scale:ℝ)*allMass n ∧ (scale:ℝ)*allMass n ≤ (low n:ℝ)+2 := by
  let z := frac (fun p => p*(p-2)) (fun p => (p-1)^2) n
  have hh : 0 < z.2 ∧ (z.1:ℝ)/z.2 = cFac n := by
    obtain ⟨h,h'⟩ := frac_eq (fun p => p*(p-2)) (fun p => (p-1)^2) hok hn hn'
      (fun p hp => pow_pos (Nat.sub_pos_of_lt (by have := p_gt hp; omega)) 2)
    refine ⟨h,h'.trans ?_⟩
    refine prod_congr rfl fun p hp => ?_
    have hgt := p_gt (primes_sub n hp)
    rw [beta,Nat.cast_mul,Nat.cast_pow,Nat.cast_sub (by omega : 1 ≤ p),
      Nat.cast_sub hgt.le,Nat.cast_one,Nat.cast_ofNat]
  have h : (low n:ℝ) ≤ cFac n * ((inner n:ℝ)/n) ∧
      cFac n * ((inner n:ℝ)/n) ≤ (low n:ℝ)+1 := by
    have h := round_bounds (z.1*inner n) (z.2*n) (Nat.mul_pos hh.1 hn)
    rw [Nat.cast_mul,Nat.cast_mul,← div_mul_div_comm,hh.2] at h
    exact h
  have hh₂ : (scale:ℝ)*allMass n = cFac n * ((scale:ℝ)*innerExact n/n) := by
    rw [all_eq n hn,innerExact]
    ring
  rw [hh₂]
  obtain ⟨hc0,hc1⟩ := cFac_bounds n
  obtain ⟨hs,hs'⟩ := inner_bounds hok hn hn'
  have hn0 : 0 < (n:ℝ) := by positivity
  constructor
  · exact h.1.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hs hn0.le) hc0)
  · refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hs' hn0.le) hc0).trans ?_
    rw [add_div,div_self hn0.ne',mul_add,mul_one]
    linarith only [h.2,hc1]

private theorem mertens_eq {n : ℕ} (hn : n ≤ 150000) :
    (mertens n:ℝ) = ∑ i ∈ Icc 1 n, (moebius i:ℝ) := by
  rw [mertens,← List.sum_toFinset _ List.nodup_range,List.toFinset_range,Int.cast_sum]
  rw [show Icc 1 n = Ico 1 (n+1) by ext; simp,sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  rw [mu150_eq (by omega) (by omega),add_comm i]

theorem score_le (hok : DataOK) {D n : ℕ} (hD : D ≤ 150000) (hn : 0 < n) (hn' : n ≤ D) :
    (scale:ℝ) * (allMass n * ∑ i ∈ Icc 1 (D/n), (moebius i:ℝ)) ≤ (score D n:ℝ) := by
  obtain ⟨hl,hu⟩ := low_bounds hok hn (hn'.trans hD)
  rw [← mertens_eq ((Nat.div_le_self _ _).trans hD),← mul_assoc,mul_comm]
  simp only [score,beq_iff_eq]
  split_ifs with hz hneg
  · simp [hz]
  · push_cast
    rw [add_zero]
    exact mul_le_mul_of_nonpos_left hl (by exact_mod_cast hneg.le)
  · push_cast
    exact mul_le_mul_of_nonneg_left hu (by exact_mod_cast le_of_not_gt hneg)

set_option maxRecDepth 4000 in
private theorem total_eq :
    (total 10000:ℝ) = ∑ n ∈ Icc 1 10000, (score 10000 n:ℝ) := by
  change ((((List.range 100).map (block 10000)).sum:ℤ):ℝ) = _
  rw [← List.sum_toFinset _ List.nodup_range,List.toFinset_range,Int.cast_sum]
  simp only [block,← List.sum_toFinset _ List.nodup_range,List.toFinset_range,Int.cast_sum]
  rw [← sum_product']
  refine sum_bij' (fun x _ => x.1*100+(x.2+1)) (fun n _ => ((n-1)/100,(n-1) % 100))
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨i,j⟩ h
    simp only [mem_product,mem_range,mem_Icc] at h ⊢
    omega
  · intro n hn
    simp only [mem_Icc,mem_product,mem_range] at hn ⊢
    omega
  · rintro ⟨i,j⟩ h
    simp only [mem_product,mem_range,Prod.mk.injEq] at h ⊢
    omega
  · intro n hn
    simp only [mem_Icc] at hn
    omega
  · intro x hx
    rfl

theorem k11_head_of (hok : DataOK) (h : total 10000 = 127848887240372) :
    (∑ n ∈ Icc 1 10000, exactMass n) ≤ 1.278490 := by
  have h' := inv_dual exactMass allMass (fun _ => 1) exact_group 10000
  simp only [mul_one] at h'
  rw [h']
  have hu := sum_le_sum (s:=Icc 1 10000) (fun n hn =>
    score_le hok (show 10000 ≤ 150000 by decide) (mem_Icc.mp hn).1 (mem_Icc.mp hn).2)
  rw [← mul_sum,← total_eq,h,scale] at hu
  norm_num at hu
  linarith only [hu]

end GBLin.Alias.KHead

end

end

/- AliasTailPrime -/
section

/-! Counting large primes by the product of distinct factors of a Mersenne number. -/

noncomputable section
namespace GBLin.Alias
open Finset

theorem tailOrder_dvd_iff (q f : ℕ) :
    tailOrder q ∣ f ↔ q ∣ 2^f - 1 := by
  rw [tailOrder, orderOf_dvd_iff_pow_eq_one, ← ZMod.natCast_eq_zero_iff,
    Nat.cast_sub (one_le_pow₀ (by decide : 1 ≤ (2:ℕ))), Nat.cast_pow, Nat.cast_ofNat,
    Nat.cast_one, sub_eq_zero]

theorem tailOrder_mul {p u : ℕ} (h : p.Coprime u) :
    tailOrder (p*u) = Nat.lcm (tailOrder p) (tailOrder u) := by
  apply Nat.dvd_antisymm
  · rw [tailOrder_dvd_iff]
    exact h.mul_dvd_of_dvd_of_dvd ((tailOrder_dvd_iff p _).mp (Nat.dvd_lcm_left _ _))
      ((tailOrder_dvd_iff u _).mp (Nat.dvd_lcm_right _ _))
  · exact Nat.lcm_dvd (tailOrder_dvd (dvd_mul_right p u)) (tailOrder_dvd (dvd_mul_left u p))

theorem tailWeight_mul {p u : ℕ} (h : p.Coprime u) :
    tailWeight (p*u) = tailWeight p * tailWeight u := by
  rw [tailWeight, tailWeight, tailWeight, Nat.totient_mul h, Nat.cast_mul, Nat.cast_mul,
    mul_pow, div_mul_div_comm]

theorem tail_prime_count (S : Finset ℕ) (f : ℕ) (hf : 0 < f)
    (hS : ∀ p ∈ S, Nat.Prime p ∧ 30000000 < p ∧ tailOrder p ∣ f) :
    49 * S.card ≤ 2 * f := by
  have hn : 0 < 2^f - (1:ℕ) := Nat.sub_pos_of_lt (one_lt_pow₀ (by decide) hf.ne')
  have hs : S ⊆ (2^f - 1).primeFactors := by
    intro p hp
    obtain ⟨hp₁, -, hp₂⟩ := hS p hp
    exact Nat.mem_primeFactors.mpr ⟨hp₁, (tailOrder_dvd_iff p f).mp hp₂, hn.ne'⟩
  have hl : 30000000 ^ S.card ≤ 2^f := calc
    _ ≤ ∏ p ∈ S, p := pow_card_le_prod S id 30000000 (fun p hp => (hS p hp).2.1.le)
    _ ≤ 2^f - 1 := Nat.le_of_dvd hn ((prod_dvd_prod_of_subset _ _ id hs).trans
      (Nat.prod_primeFactors_dvd _))
    _ ≤ 2^f := Nat.sub_le _ _
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp
  calc
    _ = (2^49)^S.card := pow_mul _ _ _
    _ ≤ (30000000^2)^S.card := Nat.pow_le_pow_left (by decide) _
    _ = (30000000^S.card)^2 := by rw [← pow_mul, Nat.mul_comm, pow_mul]
    _ ≤ (2^f)^2 := Nat.pow_le_pow_left hl _
    _ = 2^(2*f) := by rw [← pow_mul, Nat.mul_comm]

theorem tail_large_prime {p : ℕ} (hp : p.Prime) (h : 30000000 < p) :
    tailWeight p ≤ 1.000001 / p := by
  have h' : (30000000:ℝ) < p := by exact_mod_cast h
  rw [tailWeight, Nat.totient_prime hp, Nat.cast_sub hp.one_le, Nat.cast_one]
  have h₁ : (0:ℝ) < p - 1 := by linarith
  have h₂ : (0:ℝ) < p := by linarith
  field_simp
  nlinarith [sq_nonneg ((p:ℝ) - 30000000)]

theorem tail_prime_weight_dvd (S : Finset ℕ) (f : ℕ) (hf : 0 < f)
    (hS : ∀ p ∈ S, Nat.Prime p ∧ 30000000 < p ∧ tailOrder p ∣ f) :
    (∑ p ∈ S, tailWeight p) ≤ (0.695 / (17*30000000)) * f := by
  have hc : 49 * (S.card:ℝ) ≤ 2 * f := by exact_mod_cast tail_prime_count S f hf hS
  calc
    _ ≤ ∑ _p ∈ S, (1.000001 / 30000000:ℝ) := by
      refine sum_le_sum fun p hp => (tail_large_prime (hS p hp).1 (hS p hp).2.1).trans ?_
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num)
        (by exact_mod_cast (hS p hp).2.1.le)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      linarith [Nat.cast_nonneg (α := ℝ) f]

theorem tail_prime_weight (S : Finset ℕ) (f : ℕ) (hf : 0 < f)
    (hS : ∀ p ∈ S, Nat.Prime p ∧ 30000000 < p ∧ tailOrder p = f) :
    (∑ p ∈ S, tailWeight p) ≤ (0.695 / (17*30000000)) * f :=
  tail_prime_weight_dvd S f hf fun p hp =>
    ⟨(hS p hp).1, (hS p hp).2.1, dvd_of_eq (hS p hp).2.2⟩

end GBLin.Alias

end

end
