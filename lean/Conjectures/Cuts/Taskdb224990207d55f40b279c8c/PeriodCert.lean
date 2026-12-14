import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Analytic
import Conjectures.Cuts.Taskdb224990207d55f40b279c8c.Parameters

namespace Even4AP.RankEven
open Finset PrimePowerAP PrimePowerAP.Density PrimePowerAP.Rank

def checkedEven (q : ℕ) (f : ℕ → ℕ → ℕ) : Bool :=
  (List.range q).all fun a => !decide (a.Coprime q) ||
    decide (denominator q * f a 1000000000 ≤ numerator * 1000000000 + Even4AP.errNum q ∧
      numerator * 1000000000 ≤ denominator q * f a 1000000000 + Even4AP.errNum q)

private theorem endpoint_of_rank_even {q w : ℕ} {f : ℕ → ℕ → ℕ}
    (hf : RankCorrect q w f) (hw : w ∣ LogShort.wheel ^ 5) (hW : LogShort.wheel ∣ w ^ 3)
    (hd : 0 < denominator q) (ok : checkedEven q f = true) :
    SharpLong.AtEndpoint q LogShort.wheel (rho q) 1000000000 (Even4AP.endpointError q) := by
  intro a ha hc
  have hcopy (n : ℕ) : n.Coprime LogShort.wheel ↔ n.Coprime w :=
    ⟨fun h => (h.pow_right 5).coprime_dvd_right hw, fun h => (h.pow_right 3).coprime_dvd_right hW⟩
  have rank : count q LogShort.wheel a 1000000000 = f a 1000000000 := by
    have eqn : points q LogShort.wheel a 1000000000 = points q w a 1000000000 := by
      ext n
      simp only [points, mem_filter, hcopy]
    exact (congrArg Finset.card eqn).trans (hf a ha hc 1000000000)
  have claim := List.all_eq_true.mp ok a (List.mem_range.mpr ha)
  change (!decide (a.Coprime q) || decide (_ ∧ _)) = true at claim
  have bound := of_decide_eq_true ((Bool.or_eq_true_iff.mp claim).resolve_left (by simp [hc]))
  have l : (denominator q : ℝ) * (f a 1000000000 : ℝ) ≤ numerator * 1000000000 + (Even4AP.errNum q : ℝ) := by
    exact_mod_cast bound.1
  have u : (numerator : ℝ) * 1000000000 ≤ (denominator q : ℝ) * (f a 1000000000 : ℝ) + (Even4AP.errNum q : ℝ) := by
    exact_mod_cast bound.2
  have pos : (0 : ℝ) < denominator q := by exact_mod_cast hd
  rw [rank, abs_le]
  unfold rho Even4AP.endpointError
  constructor <;> field_simp <;> linarith only [l, u]

private def rank12 := (step 12 41 5 (step 12 37 1 (step 12 31 7 (step 12 29 5 (step 12 23 11 (step 12 19 7 (step 12 17 5 (step 12 13 1 (step 12 11 11 (step 12 7 7 (step 12 5 5 (rank0 12))))))))))))
private theorem correct12 : RankCorrect 12 608500527054420 rank12 := by
  have h0 := initial (q := 12) (by decide)
  have h1 := extend (p := 5) (z := 5) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extend (p := 7) (z := 7) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extend (p := 11) (z := 11) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extend (p := 13) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extend (p := 17) (z := 5) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extend (p := 19) (z := 7) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extend (p := 23) (z := 11) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extend (p := 29) (z := 5) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extend (p := 31) (z := 7) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extend (p := 37) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extend (p := 41) (z := 5) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  exact h11

set_option maxHeartbeats 0 in
private theorem endpoint12 : SharpLong.AtEndpoint 12 LogShort.wheel (rho 12) 1000000000 (Even4AP.endpointError 12) :=
  endpoint_of_rank_even correct12 (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)
private def rank20 := (step 20 41 1 (step 20 37 13 (step 20 31 11 (step 20 29 9 (step 20 23 7 (step 20 19 19 (step 20 17 13 (step 20 13 17 (step 20 11 11 (step 20 7 3 (step 20 3 7 (rank0 20))))))))))))
private theorem correct20 : RankCorrect 20 608500527054420 rank20 := by
  have h0 := initial (q := 20) (by decide)
  have h1 := extend (p := 3) (z := 7) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extend (p := 7) (z := 3) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extend (p := 11) (z := 11) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extend (p := 13) (z := 17) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extend (p := 17) (z := 13) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extend (p := 19) (z := 19) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extend (p := 23) (z := 7) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extend (p := 29) (z := 9) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extend (p := 31) (z := 11) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extend (p := 37) (z := 13) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extend (p := 41) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  exact h11

set_option maxHeartbeats 0 in
private theorem endpoint20 : SharpLong.AtEndpoint 20 LogShort.wheel (rho 20) 1000000000 (Even4AP.endpointError 20) :=
  endpoint_of_rank_even correct20 (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)
private def rank24 := (step 24 41 17 (step 24 37 13 (step 24 31 7 (step 24 29 5 (step 24 23 23 (step 24 19 19 (step 24 17 17 (step 24 13 13 (step 24 11 11 (step 24 7 7 (step 24 5 5 (rank0 24))))))))))))
private theorem correct24 : RankCorrect 24 1217001054108840 rank24 := by
  have h0 := initial (q := 24) (by decide)
  have h1 := extend (p := 5) (z := 5) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extend (p := 7) (z := 7) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extend (p := 11) (z := 11) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extend (p := 13) (z := 13) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extend (p := 17) (z := 17) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extend (p := 19) (z := 19) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extend (p := 23) (z := 23) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extend (p := 29) (z := 5) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extend (p := 31) (z := 7) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extend (p := 37) (z := 13) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extend (p := 41) (z := 17) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  exact h11

set_option maxHeartbeats 0 in
private theorem endpoint24 : SharpLong.AtEndpoint 24 LogShort.wheel (rho 24) 1000000000 (Even4AP.endpointError 24) :=
  endpoint_of_rank_even correct24 (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)
private def rank28 := (step 28 41 13 (step 28 37 25 (step 28 31 19 (step 28 29 1 (step 28 23 11 (step 28 19 3 (step 28 17 5 (step 28 13 13 (step 28 11 23 (step 28 5 17 (step 28 3 19 (rank0 28))))))))))))
private theorem correct28 : RankCorrect 28 608500527054420 rank28 := by
  have h0 := initial (q := 28) (by decide)
  have h1 := extend (p := 3) (z := 19) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extend (p := 5) (z := 17) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extend (p := 11) (z := 23) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extend (p := 13) (z := 13) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extend (p := 17) (z := 5) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extend (p := 19) (z := 3) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extend (p := 23) (z := 11) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extend (p := 29) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extend (p := 31) (z := 19) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extend (p := 37) (z := 25) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extend (p := 41) (z := 13) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  exact h11

set_option maxHeartbeats 0 in
private theorem endpoint28 : SharpLong.AtEndpoint 28 LogShort.wheel (rho 28) 1000000000 (Even4AP.endpointError 28) :=
  endpoint_of_rank_even correct28 (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)
private def rank36 := (step 36 41 29 (step 36 37 1 (step 36 31 7 (step 36 29 5 (step 36 23 11 (step 36 19 19 (step 36 17 17 (step 36 13 25 (step 36 11 23 (step 36 7 31 (step 36 5 29 (rank0 36))))))))))))
private theorem correct36 : RankCorrect 36 1825501581163260 rank36 := by
  have h0 := initial (q := 36) (by decide)
  have h1 := extend (p := 5) (z := 29) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extend (p := 7) (z := 31) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extend (p := 11) (z := 23) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extend (p := 13) (z := 25) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extend (p := 17) (z := 17) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extend (p := 19) (z := 19) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extend (p := 23) (z := 11) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extend (p := 29) (z := 5) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extend (p := 31) (z := 7) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extend (p := 37) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extend (p := 41) (z := 29) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  exact h11

set_option maxHeartbeats 0 in
private theorem endpoint36 : SharpLong.AtEndpoint 36 LogShort.wheel (rho 36) 1000000000 (Even4AP.endpointError 36) :=
  endpoint_of_rank_even correct36 (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)
private def rank40 := (step 40 41 1 (step 40 37 13 (step 40 31 31 (step 40 29 29 (step 40 23 7 (step 40 19 19 (step 40 17 33 (step 40 13 37 (step 40 11 11 (step 40 7 23 (step 40 3 27 (rank0 40))))))))))))
private theorem correct40 : RankCorrect 40 1217001054108840 rank40 := by
  have h0 := initial (q := 40) (by decide)
  have h1 := extend (p := 3) (z := 27) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extend (p := 7) (z := 23) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extend (p := 11) (z := 11) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extend (p := 13) (z := 37) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extend (p := 17) (z := 33) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extend (p := 19) (z := 19) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extend (p := 23) (z := 7) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extend (p := 29) (z := 29) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extend (p := 31) (z := 31) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extend (p := 37) (z := 13) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extend (p := 41) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  exact h11

set_option maxHeartbeats 0 in
private theorem endpoint40 : SharpLong.AtEndpoint 40 LogShort.wheel (rho 40) 1000000000 (Even4AP.endpointError 40) :=
  endpoint_of_rank_even correct40 (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)
private def rank44 := (step 44 41 29 (step 44 37 25 (step 44 31 27 (step 44 29 41 (step 44 23 23 (step 44 19 7 (step 44 17 13 (step 44 13 17 (step 44 7 19 (step 44 5 9 (step 44 3 15 (rank0 44))))))))))))
private theorem correct44 : RankCorrect 44 608500527054420 rank44 := by
  have h0 := initial (q := 44) (by decide)
  have h1 := extend (p := 3) (z := 15) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extend (p := 5) (z := 9) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extend (p := 7) (z := 19) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extend (p := 13) (z := 17) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extend (p := 17) (z := 13) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extend (p := 19) (z := 7) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extend (p := 23) (z := 23) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extend (p := 29) (z := 41) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extend (p := 31) (z := 27) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extend (p := 37) (z := 25) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extend (p := 41) (z := 29) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  exact h11

set_option maxHeartbeats 0 in
private theorem endpoint44 : SharpLong.AtEndpoint 44 LogShort.wheel (rho 44) 1000000000 (Even4AP.endpointError 44) :=
  endpoint_of_rank_even correct44 (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)
private def rank48 := (step 48 41 41 (step 48 37 13 (step 48 31 31 (step 48 29 5 (step 48 23 23 (step 48 19 43 (step 48 17 17 (step 48 13 37 (step 48 11 35 (step 48 7 7 (step 48 5 29 (rank0 48))))))))))))
private theorem correct48 : RankCorrect 48 2434002108217680 rank48 := by
  have h0 := initial (q := 48) (by decide)
  have h1 := extend (p := 5) (z := 29) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extend (p := 7) (z := 7) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extend (p := 11) (z := 35) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extend (p := 13) (z := 37) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extend (p := 17) (z := 17) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extend (p := 19) (z := 43) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extend (p := 23) (z := 23) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extend (p := 29) (z := 5) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extend (p := 31) (z := 31) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extend (p := 37) (z := 13) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extend (p := 41) (z := 41) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  exact h11

set_option maxHeartbeats 0 in
private theorem endpoint48 : SharpLong.AtEndpoint 48 LogShort.wheel (rho 48) 1000000000 (Even4AP.endpointError 48) :=
  endpoint_of_rank_even correct48 (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)
private def rank52 := (step 52 41 33 (step 52 37 45 (step 52 31 47 (step 52 29 9 (step 52 23 43 (step 52 19 11 (step 52 17 49 (step 52 11 19 (step 52 7 15 (step 52 5 21 (step 52 3 35 (rank0 52))))))))))))
private theorem correct52 : RankCorrect 52 608500527054420 rank52 := by
  have h0 := initial (q := 52) (by decide)
  have h1 := extend (p := 3) (z := 35) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extend (p := 5) (z := 21) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extend (p := 7) (z := 15) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extend (p := 11) (z := 19) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extend (p := 17) (z := 49) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extend (p := 19) (z := 11) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extend (p := 23) (z := 43) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extend (p := 29) (z := 9) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extend (p := 31) (z := 47) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extend (p := 37) (z := 45) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extend (p := 41) (z := 33) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  exact h11

set_option maxHeartbeats 0 in
private theorem endpoint52 : SharpLong.AtEndpoint 52 LogShort.wheel (rho 52) 1000000000 (Even4AP.endpointError 52) :=
  endpoint_of_rank_even correct52 (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)
private def rank56 := (step 56 41 41 (step 56 37 53 (step 56 31 47 (step 56 29 29 (step 56 23 39 (step 56 19 3 (step 56 17 33 (step 56 13 13 (step 56 11 51 (step 56 5 45 (step 56 3 19 (rank0 56))))))))))))
private theorem correct56 : RankCorrect 56 1217001054108840 rank56 := by
  have h0 := initial (q := 56) (by decide)
  have h1 := extend (p := 3) (z := 19) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extend (p := 5) (z := 45) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extend (p := 11) (z := 51) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extend (p := 13) (z := 13) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extend (p := 17) (z := 33) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extend (p := 19) (z := 3) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extend (p := 23) (z := 39) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extend (p := 29) (z := 29) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extend (p := 31) (z := 47) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extend (p := 37) (z := 53) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extend (p := 41) (z := 41) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  exact h11

set_option maxHeartbeats 0 in
private theorem endpoint56 : SharpLong.AtEndpoint 56 LogShort.wheel (rho 56) 1000000000 (Even4AP.endpointError 56) :=
  endpoint_of_rank_even correct56 (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)
private def rank60 := (step 60 41 41 (step 60 37 13 (step 60 31 31 (step 60 29 29 (step 60 23 47 (step 60 19 19 (step 60 17 53 (step 60 13 37 (step 60 11 11 (step 60 7 43 (rank0 60)))))))))))
private theorem correct60 : RankCorrect 60 608500527054420 rank60 := by
  have h0 := initial (q := 60) (by decide)
  have h1 := extend (p := 7) (z := 43) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extend (p := 11) (z := 11) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extend (p := 13) (z := 37) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extend (p := 17) (z := 53) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extend (p := 19) (z := 19) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extend (p := 23) (z := 47) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extend (p := 29) (z := 29) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extend (p := 31) (z := 31) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extend (p := 37) (z := 13) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extend (p := 41) (z := 41) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  exact h10

set_option maxHeartbeats 0 in
private theorem endpoint60 : SharpLong.AtEndpoint 60 LogShort.wheel (rho 60) 1000000000 (Even4AP.endpointError 60) :=
  endpoint_of_rank_even correct60 (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)
private def rank68 := (step 68 41 5 (step 68 37 57 (step 68 31 11 (step 68 29 61 (step 68 23 3 (step 68 19 43 (step 68 13 21 (step 68 11 31 (step 68 7 39 (step 68 5 41 (step 68 3 23 (rank0 68))))))))))))
private theorem correct68 : RankCorrect 68 608500527054420 rank68 := by
  have h0 := initial (q := 68) (by decide)
  have h1 := extend (p := 3) (z := 23) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extend (p := 5) (z := 41) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extend (p := 7) (z := 39) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extend (p := 11) (z := 31) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extend (p := 13) (z := 21) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extend (p := 19) (z := 43) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extend (p := 23) (z := 3) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extend (p := 29) (z := 61) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extend (p := 31) (z := 11) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extend (p := 37) (z := 57) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extend (p := 41) (z := 5) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  exact h11

set_option maxHeartbeats 0 in
private theorem endpoint68 : SharpLong.AtEndpoint 68 LogShort.wheel (rho 68) 1000000000 (Even4AP.endpointError 68) :=
  endpoint_of_rank_even correct68 (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)
private def rank72 := (step 72 41 65 (step 72 37 37 (step 72 31 7 (step 72 29 5 (step 72 23 47 (step 72 19 19 (step 72 17 17 (step 72 13 61 (step 72 11 59 (step 72 7 31 (step 72 5 29 (rank0 72))))))))))))
private theorem correct72 : RankCorrect 72 3651003162326520 rank72 := by
  have h0 := initial (q := 72) (by decide)
  have h1 := extend (p := 5) (z := 29) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extend (p := 7) (z := 31) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extend (p := 11) (z := 59) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extend (p := 13) (z := 61) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extend (p := 17) (z := 17) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extend (p := 19) (z := 19) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extend (p := 23) (z := 47) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extend (p := 29) (z := 5) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extend (p := 31) (z := 7) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extend (p := 37) (z := 37) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extend (p := 41) (z := 65) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  exact h11

set_option maxHeartbeats 0 in
private theorem endpoint72 : SharpLong.AtEndpoint 72 LogShort.wheel (rho 72) 1000000000 (Even4AP.endpointError 72) :=
  endpoint_of_rank_even correct72 (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)
private def rank76 := (step 76 41 13 (step 76 37 37 (step 76 31 27 (step 76 29 21 (step 76 23 43 (step 76 17 9 (step 76 13 41 (step 76 11 7 (step 76 7 11 (step 76 5 61 (step 76 3 51 (rank0 76))))))))))))
private theorem correct76 : RankCorrect 76 608500527054420 rank76 := by
  have h0 := initial (q := 76) (by decide)
  have h1 := extend (p := 3) (z := 51) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extend (p := 5) (z := 61) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extend (p := 7) (z := 11) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extend (p := 11) (z := 7) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extend (p := 13) (z := 41) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extend (p := 17) (z := 9) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extend (p := 23) (z := 43) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extend (p := 29) (z := 21) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extend (p := 31) (z := 27) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extend (p := 37) (z := 37) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extend (p := 41) (z := 13) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  exact h11

set_option maxHeartbeats 0 in
private theorem endpoint76 : SharpLong.AtEndpoint 76 LogShort.wheel (rho 76) 1000000000 (Even4AP.endpointError 76) :=
  endpoint_of_rank_even correct76 (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)
private def rank80 := (step 80 41 41 (step 80 37 13 (step 80 31 31 (step 80 29 69 (step 80 23 7 (step 80 19 59 (step 80 17 33 (step 80 13 37 (step 80 11 51 (step 80 7 23 (step 80 3 27 (rank0 80))))))))))))
private theorem correct80 : RankCorrect 80 2434002108217680 rank80 := by
  have h0 := initial (q := 80) (by decide)
  have h1 := extend (p := 3) (z := 27) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extend (p := 7) (z := 23) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extend (p := 11) (z := 51) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extend (p := 13) (z := 37) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extend (p := 17) (z := 33) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extend (p := 19) (z := 59) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extend (p := 23) (z := 7) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extend (p := 29) (z := 69) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extend (p := 31) (z := 31) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extend (p := 37) (z := 13) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extend (p := 41) (z := 41) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  exact h11

set_option maxHeartbeats 0 in
private theorem endpoint80 : SharpLong.AtEndpoint 80 LogShort.wheel (rho 80) 1000000000 (Even4AP.endpointError 80) :=
  endpoint_of_rank_even correct80 (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)
private def rank84 := (step 84 41 41 (step 84 37 25 (step 84 31 19 (step 84 29 29 (step 84 23 11 (step 84 19 31 (step 84 17 5 (step 84 13 13 (step 84 11 23 (step 84 5 17 (rank0 84)))))))))))
private theorem correct84 : RankCorrect 84 608500527054420 rank84 := by
  have h0 := initial (q := 84) (by decide)
  have h1 := extend (p := 5) (z := 17) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extend (p := 11) (z := 23) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extend (p := 13) (z := 13) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extend (p := 17) (z := 5) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extend (p := 19) (z := 31) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extend (p := 23) (z := 11) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extend (p := 29) (z := 29) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extend (p := 31) (z := 19) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extend (p := 37) (z := 25) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extend (p := 41) (z := 41) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  exact h10

set_option maxHeartbeats 0 in
private theorem endpoint84 : SharpLong.AtEndpoint 84 LogShort.wheel (rho 84) 1000000000 (Even4AP.endpointError 84) :=
  endpoint_of_rank_even correct84 (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)
private def rank88 := (step 88 41 73 (step 88 37 69 (step 88 31 71 (step 88 29 85 (step 88 23 23 (step 88 19 51 (step 88 17 57 (step 88 13 61 (step 88 7 63 (step 88 5 53 (step 88 3 59 (rank0 88))))))))))))
private theorem correct88 : RankCorrect 88 1217001054108840 rank88 := by
  have h0 := initial (q := 88) (by decide)
  have h1 := extend (p := 3) (z := 59) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extend (p := 5) (z := 53) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extend (p := 7) (z := 63) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extend (p := 13) (z := 61) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extend (p := 17) (z := 57) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extend (p := 19) (z := 51) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extend (p := 23) (z := 23) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extend (p := 29) (z := 85) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extend (p := 31) (z := 71) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extend (p := 37) (z := 69) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extend (p := 41) (z := 73) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  exact h11

set_option maxHeartbeats 0 in
private theorem endpoint88 : SharpLong.AtEndpoint 88 LogShort.wheel (rho 88) 1000000000 (Even4AP.endpointError 88) :=
  endpoint_of_rank_even correct88 (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)
private def rank92 := (step 92 41 9 (step 92 37 5 (step 92 31 3 (step 92 29 73 (step 92 19 63 (step 92 17 65 (step 92 13 85 (step 92 11 67 (step 92 7 79 (step 92 5 37 (step 92 3 31 (rank0 92))))))))))))
private theorem correct92 : RankCorrect 92 608500527054420 rank92 := by
  have h0 := initial (q := 92) (by decide)
  have h1 := extend (p := 3) (z := 31) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extend (p := 5) (z := 37) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extend (p := 7) (z := 79) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extend (p := 11) (z := 67) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extend (p := 13) (z := 85) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extend (p := 17) (z := 65) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extend (p := 19) (z := 63) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extend (p := 29) (z := 73) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extend (p := 31) (z := 3) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extend (p := 37) (z := 5) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extend (p := 41) (z := 9) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  exact h11

set_option maxHeartbeats 0 in
private theorem endpoint92 : SharpLong.AtEndpoint 92 LogShort.wheel (rho 92) 1000000000 (Even4AP.endpointError 92) :=
  endpoint_of_rank_even correct92 (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)
private def rank96 := (step 96 41 89 (step 96 37 13 (step 96 31 31 (step 96 29 53 (step 96 23 71 (step 96 19 91 (step 96 17 17 (step 96 13 37 (step 96 11 35 (step 96 7 55 (step 96 5 77 (rank0 96))))))))))))
private theorem correct96 : RankCorrect 96 4868004216435360 rank96 := by
  have h0 := initial (q := 96) (by decide)
  have h1 := extend (p := 5) (z := 77) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extend (p := 7) (z := 55) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extend (p := 11) (z := 35) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extend (p := 13) (z := 37) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extend (p := 17) (z := 17) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extend (p := 19) (z := 91) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extend (p := 23) (z := 71) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extend (p := 29) (z := 53) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extend (p := 31) (z := 31) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extend (p := 37) (z := 13) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extend (p := 41) (z := 89) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  exact h11

set_option maxHeartbeats 0 in
private theorem endpoint96 : SharpLong.AtEndpoint 96 LogShort.wheel (rho 96) 1000000000 (Even4AP.endpointError 96) :=
  endpoint_of_rank_even correct96 (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)
private def rank100 := (step 100 41 61 (step 100 37 73 (step 100 31 71 (step 100 29 69 (step 100 23 87 (step 100 19 79 (step 100 17 53 (step 100 13 77 (step 100 11 91 (step 100 7 43 (step 100 3 67 (rank0 100))))))))))))
private theorem correct100 : RankCorrect 100 3042502635272100 rank100 := by
  have h0 := initial (q := 100) (by decide)
  have h1 := extend (p := 3) (z := 67) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extend (p := 7) (z := 43) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extend (p := 11) (z := 91) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extend (p := 13) (z := 77) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extend (p := 17) (z := 53) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extend (p := 19) (z := 79) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extend (p := 23) (z := 87) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extend (p := 29) (z := 69) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extend (p := 31) (z := 71) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extend (p := 37) (z := 73) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extend (p := 41) (z := 61) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  exact h11

set_option maxHeartbeats 0 in
private theorem endpoint100 : SharpLong.AtEndpoint 100 LogShort.wheel (rho 100) 1000000000 (Even4AP.endpointError 100) :=
  endpoint_of_rank_even correct100 (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)
private def rank104 := (step 104 41 33 (step 104 37 45 (step 104 31 47 (step 104 29 61 (step 104 23 95 (step 104 19 11 (step 104 17 49 (step 104 11 19 (step 104 7 15 (step 104 5 21 (step 104 3 35 (rank0 104))))))))))))
private theorem correct104 : RankCorrect 104 1217001054108840 rank104 := by
  have h0 := initial (q := 104) (by decide)
  have h1 := extend (p := 3) (z := 35) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extend (p := 5) (z := 21) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extend (p := 7) (z := 15) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extend (p := 11) (z := 19) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extend (p := 17) (z := 49) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extend (p := 19) (z := 11) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extend (p := 23) (z := 95) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extend (p := 29) (z := 61) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extend (p := 31) (z := 47) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extend (p := 37) (z := 45) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extend (p := 41) (z := 33) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  exact h11

set_option maxHeartbeats 0 in
private theorem endpoint104 : SharpLong.AtEndpoint 104 LogShort.wheel (rho 104) 1000000000 (Even4AP.endpointError 104) :=
  endpoint_of_rank_even correct104 (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

end Even4AP.RankEven

namespace Even4AP

theorem endpoint {q : ℕ} (hm : Good q) :
    PrimePowerAP.SharpLong.AtEndpoint q PrimePowerAP.LogShort.wheel (PrimePowerAP.Rank.rho q) 1000000000 (endpointError q) := by
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact RankEven.endpoint12
  · exact RankEven.endpoint20
  · exact RankEven.endpoint24
  · exact RankEven.endpoint28
  · exact RankEven.endpoint36
  · exact RankEven.endpoint40
  · exact RankEven.endpoint44
  · exact RankEven.endpoint48
  · exact RankEven.endpoint52
  · exact RankEven.endpoint56
  · exact RankEven.endpoint60
  · exact RankEven.endpoint68
  · exact RankEven.endpoint72
  · exact RankEven.endpoint76
  · exact RankEven.endpoint80
  · exact RankEven.endpoint84
  · exact RankEven.endpoint88
  · exact RankEven.endpoint92
  · exact RankEven.endpoint96
  · exact RankEven.endpoint100
  · exact RankEven.endpoint104

end Even4AP

namespace Even4AP.PeriodEven
open Finset PrimePowerAP PrimePowerAP.Density PrimePowerAP.WordOps PrimePowerAP.Rank PrimePowerAP.Period

private theorem initial1 : RankCorrect 1 1 (fun _ n => n) := by
  intro a ha _ n
  obtain rfl : a = 0 := Nat.lt_one_iff.mp ha
  change ((Icc 1 ⌊(n : ℝ)⌋₊).filter (fun k => k.Coprime 1 ∧ Nat.mod k 1 = 0)).card = n
  rw [Nat.floor_natCast]
  rw [Finset.filter_true_of_mem (fun k _ => ⟨Nat.coprime_one_right k, Nat.mod_one k⟩), Nat.card_Icc]
  omega

private theorem prefix_rank_one {V : ℕ} {f : ℕ → ℕ → ℕ}
    (hf : RankCorrect 1 V f) (n : ℕ) : prefixCount V n = f 0 n := by
  have hcnt := hf 0 (by decide) (by decide) n
  rw [← hcnt]
  let T := (range n).filter (fun i => (i + 1).Coprime V)
  have ct : T.card = prefixCount V n := by simp only [T, card_filter, prefixCount, total, flag]
  rw [← ct]
  change T.card = ((Icc 1 ⌊(n : ℝ)⌋₊).filter _).card
  rw [Nat.floor_natCast]
  apply card_bij (fun i _ => i + 1)
  · intro i hi
    obtain ⟨hi, cp⟩ := mem_filter.mp hi
    have il := mem_range.mp hi
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, cp, Nat.mod_one _⟩
  · intro i _ j _ eqn; omega
  · intro a ha
    obtain ⟨⟨lo, up⟩, cp, _⟩ := (by simpa only [mem_filter, mem_Icc] using ha :
      (1 ≤ a ∧ a ≤ n) ∧ a.Coprime V ∧ Nat.mod a 1 = 0)
    have eqn : a - 1 + 1 = a := by omega
    exact ⟨a - 1, mem_filter.mpr ⟨mem_range.mpr (by omega), eqn ▸ cp⟩, eqn⟩

private def originCheck1 (q V ph A B e z : ℕ) (f : ℕ → ℕ → ℕ) : Bool :=
  (List.range q).all fun a =>
    !decide (a.Coprime q) ||
      let s := phase V z a
      let c := f 0 s
      decide (Nat.mod (q * (s + 1)) V = Nat.mod a V ∧
        q * (V * c + A) + ph * a ≤ e + q * ph * s ∧
        q * (B + ph * s) + ph * (q - a) ≤ e + q * V * c)

private theorem origins1 {q V ph A B e z : ℕ} {f : ℕ → ℕ → ℕ}
    (hf : RankCorrect 1 V f) (ok : originCheck1 q V ph A B e z f = true) :
    ∀ a < q, a.Coprime q → ∃ s, (q * (s + 1) ≡ a [MOD V]) ∧ OriginOK q V ph A B e a s := by
  intro a ha hc
  have check := List.all_eq_true.mp ok a (List.mem_range.mpr ha)
  change (!decide (a.Coprime q) || decide _) = true at check
  obtain ⟨hz, low, up⟩ := of_decide_eq_true ((Bool.or_eq_true_iff.mp check).resolve_left (by simp [hc]))
  refine ⟨phase V z a, hz, ?_⟩
  unfold OriginOK
  rw [prefix_rank_one hf]
  exact ⟨low, up⟩

private theorem wheel_transfer_even {q w : ℕ} {ρ E : ℝ}
    (prev : ErrorBound q w ρ E) (dvd1 : w ∣ LogShort.wheel ^ 5) (dvd2 : LogShort.wheel ∣ w ^ 3) :
    ErrorBound q LogShort.wheel ρ E := by
  intro a ha hc t ht
  have cop (n : ℕ) : n.Coprime LogShort.wheel ↔ n.Coprime w :=
    ⟨fun h => (h.pow_right 5).coprime_dvd_right dvd1, fun h => (h.pow_right 3).coprime_dvd_right dvd2⟩
  have sets : points q LogShort.wheel a t = points q w a t := by ext n; simp only [points, mem_filter, cop]
  have cnt := congrArg Finset.card sets
  exact (show count q LogShort.wheel a t = count q w a t from cnt) ▸ prev a ha hc t ht

private def psP5711131719 : List ℕ := [5, 7, 11, 13, 17, 19]
set_option maxHeartbeats 0 in
private theorem profileP5711131719 : Bounds 1616615 829440 11509615 12339055 :=
  test_sound (ps := psP5711131719) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)
private def fP5711131719 := (step 1 19 0 (step 1 17 0 (step 1 13 0 (step 1 11 0 (step 1 7 0 (step 1 5 0 (fun _ n => n)))))))
private theorem rP5711131719 : RankCorrect 1 1616615 fP5711131719 := by
  have a0 := initial1
  have a1 := extend (p := 5) (z := 0) (by decide) (by decide) (by decide) (by decide) (by decide) a0
  have a2 := extend (p := 7) (z := 0) (by decide) (by decide) (by decide) (by decide) (by decide) a1
  have a3 := extend (p := 11) (z := 0) (by decide) (by decide) (by decide) (by decide) (by decide) a2
  have a4 := extend (p := 13) (z := 0) (by decide) (by decide) (by decide) (by decide) (by decide) a3
  have a5 := extend (p := 17) (z := 0) (by decide) (by decide) (by decide) (by decide) (by decide) a4
  have a6 := extend (p := 19) (z := 0) (by decide) (by decide) (by decide) (by decide) (by decide) a5
  exact a6
private def psP3711131719 : List ℕ := [3, 7, 11, 13, 17, 19]
set_option maxHeartbeats 0 in
private theorem profileP3711131719 : Bounds 969969 414720 6332751 6747471 :=
  test_sound (ps := psP3711131719) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)
private def fP3711131719 := (step 1 19 0 (step 1 17 0 (step 1 13 0 (step 1 11 0 (step 1 7 0 (step 1 3 0 (fun _ n => n)))))))
private theorem rP3711131719 : RankCorrect 1 969969 fP3711131719 := by
  have a0 := initial1
  have a1 := extend (p := 3) (z := 0) (by decide) (by decide) (by decide) (by decide) (by decide) a0
  have a2 := extend (p := 7) (z := 0) (by decide) (by decide) (by decide) (by decide) (by decide) a1
  have a3 := extend (p := 11) (z := 0) (by decide) (by decide) (by decide) (by decide) (by decide) a2
  have a4 := extend (p := 13) (z := 0) (by decide) (by decide) (by decide) (by decide) (by decide) a3
  have a5 := extend (p := 17) (z := 0) (by decide) (by decide) (by decide) (by decide) (by decide) a4
  have a6 := extend (p := 19) (z := 0) (by decide) (by decide) (by decide) (by decide) (by decide) a5
  exact a6
private def psP3511131719 : List ℕ := [3, 5, 11, 13, 17, 19]
set_option maxHeartbeats 0 in
private theorem profileP3511131719 : Bounds 692835 276480 4180965 4457445 :=
  test_sound (ps := psP3511131719) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)
private def fP3511131719 := (step 1 19 0 (step 1 17 0 (step 1 13 0 (step 1 11 0 (step 1 5 0 (step 1 3 0 (fun _ n => n)))))))
private theorem rP3511131719 : RankCorrect 1 692835 fP3511131719 := by
  have a0 := initial1
  have a1 := extend (p := 3) (z := 0) (by decide) (by decide) (by decide) (by decide) (by decide) a0
  have a2 := extend (p := 5) (z := 0) (by decide) (by decide) (by decide) (by decide) (by decide) a1
  have a3 := extend (p := 11) (z := 0) (by decide) (by decide) (by decide) (by decide) (by decide) a2
  have a4 := extend (p := 13) (z := 0) (by decide) (by decide) (by decide) (by decide) (by decide) a3
  have a5 := extend (p := 17) (z := 0) (by decide) (by decide) (by decide) (by decide) (by decide) a4
  have a6 := extend (p := 19) (z := 0) (by decide) (by decide) (by decide) (by decide) (by decide) a5
  exact a6
private def psP3711131729 : List ℕ := [3, 7, 11, 13, 17, 29]
set_option maxHeartbeats 0 in
private theorem profileP3711131729 : Bounds 1480479 645120 8970066 9615186 :=
  test_sound (ps := psP3711131729) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)
private def fP3711131729 := (step 1 29 0 (step 1 17 0 (step 1 13 0 (step 1 11 0 (step 1 7 0 (step 1 3 0 (fun _ n => n)))))))
private theorem rP3711131729 : RankCorrect 1 1480479 fP3711131729 := by
  have a0 := initial1
  have a1 := extend (p := 3) (z := 0) (by decide) (by decide) (by decide) (by decide) (by decide) a0
  have a2 := extend (p := 7) (z := 0) (by decide) (by decide) (by decide) (by decide) (by decide) a1
  have a3 := extend (p := 11) (z := 0) (by decide) (by decide) (by decide) (by decide) (by decide) a2
  have a4 := extend (p := 13) (z := 0) (by decide) (by decide) (by decide) (by decide) (by decide) a3
  have a5 := extend (p := 17) (z := 0) (by decide) (by decide) (by decide) (by decide) (by decide) a4
  have a6 := extend (p := 29) (z := 0) (by decide) (by decide) (by decide) (by decide) (by decide) a5
  exact a6
private def psP357233141 : List ℕ := [3, 5, 7, 23, 31, 41]
set_option maxHeartbeats 0 in
private theorem profileP357233141 : Bounds 3069465 1267200 18997815 20265015 :=
  test_sound (ps := psP357233141) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)
private def fP357233141 := (step 1 41 0 (step 1 31 0 (step 1 23 0 (step 1 7 0 (step 1 5 0 (step 1 3 0 (fun _ n => n)))))))
private theorem rP357233141 : RankCorrect 1 3069465 fP357233141 := by
  have a0 := initial1
  have a1 := extend (p := 3) (z := 0) (by decide) (by decide) (by decide) (by decide) (by decide) a0
  have a2 := extend (p := 5) (z := 0) (by decide) (by decide) (by decide) (by decide) (by decide) a1
  have a3 := extend (p := 7) (z := 0) (by decide) (by decide) (by decide) (by decide) (by decide) a2
  have a4 := extend (p := 23) (z := 0) (by decide) (by decide) (by decide) (by decide) (by decide) a3
  have a5 := extend (p := 31) (z := 0) (by decide) (by decide) (by decide) (by decide) (by decide) a4
  have a6 := extend (p := 41) (z := 0) (by decide) (by decide) (by decide) (by decide) (by decide) a5
  exact a6
private def psP5711131923 : List ℕ := [5, 7, 11, 13, 19, 23]
set_option maxHeartbeats 0 in
private theorem profileP5711131923 : Bounds 2187185 1140480 15233295 16373775 :=
  test_sound (ps := psP5711131923) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)
private def fP5711131923 := (step 1 23 0 (step 1 19 0 (step 1 13 0 (step 1 11 0 (step 1 7 0 (step 1 5 0 (fun _ n => n)))))))
private theorem rP5711131923 : RankCorrect 1 2187185 fP5711131923 := by
  have a0 := initial1
  have a1 := extend (p := 5) (z := 0) (by decide) (by decide) (by decide) (by decide) (by decide) a0
  have a2 := extend (p := 7) (z := 0) (by decide) (by decide) (by decide) (by decide) (by decide) a1
  have a3 := extend (p := 11) (z := 0) (by decide) (by decide) (by decide) (by decide) (by decide) a2
  have a4 := extend (p := 13) (z := 0) (by decide) (by decide) (by decide) (by decide) (by decide) a3
  have a5 := extend (p := 19) (z := 0) (by decide) (by decide) (by decide) (by decide) (by decide) a4
  have a6 := extend (p := 23) (z := 0) (by decide) (by decide) (by decide) (by decide) (by decide) a5
  exact a6
private def psP357111719 : List ℕ := [3, 5, 7, 11, 17, 19]
set_option maxHeartbeats 0 in
private theorem profileP357111719 : Bounds 373065 138240 2338785 2477025 :=
  test_sound (ps := psP357111719) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)
private def fP357111719 := (step 1 19 0 (step 1 17 0 (step 1 11 0 (step 1 7 0 (step 1 5 0 (step 1 3 0 (fun _ n => n)))))))
private theorem rP357111719 : RankCorrect 1 373065 fP357111719 := by
  have a0 := initial1
  have a1 := extend (p := 3) (z := 0) (by decide) (by decide) (by decide) (by decide) (by decide) a0
  have a2 := extend (p := 5) (z := 0) (by decide) (by decide) (by decide) (by decide) (by decide) a1
  have a3 := extend (p := 7) (z := 0) (by decide) (by decide) (by decide) (by decide) (by decide) a2
  have a4 := extend (p := 11) (z := 0) (by decide) (by decide) (by decide) (by decide) (by decide) a3
  have a5 := extend (p := 17) (z := 0) (by decide) (by decide) (by decide) (by decide) (by decide) a4
  have a6 := extend (p := 19) (z := 0) (by decide) (by decide) (by decide) (by decide) (by decide) a5
  exact a6
private def psP711131719 : List ℕ := [7, 11, 13, 17, 19]
set_option maxHeartbeats 0 in
private theorem profileP711131719 : Bounds 323323 207360 1578926 1786286 :=
  test_sound (ps := psP711131719) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)
private def fP711131719 := (step 1 19 0 (step 1 17 0 (step 1 13 0 (step 1 11 0 (step 1 7 0 (fun _ n => n))))))
private theorem rP711131719 : RankCorrect 1 323323 fP711131719 := by
  have a0 := initial1
  have a1 := extend (p := 7) (z := 0) (by decide) (by decide) (by decide) (by decide) (by decide) a0
  have a2 := extend (p := 11) (z := 0) (by decide) (by decide) (by decide) (by decide) (by decide) a1
  have a3 := extend (p := 13) (z := 0) (by decide) (by decide) (by decide) (by decide) (by decide) a2
  have a4 := extend (p := 17) (z := 0) (by decide) (by decide) (by decide) (by decide) (by decide) a3
  have a5 := extend (p := 19) (z := 0) (by decide) (by decide) (by decide) (by decide) (by decide) a4
  exact a5
private def psP357192941 : List ℕ := [3, 5, 7, 19, 29, 41]
set_option maxHeartbeats 0 in
private theorem profileP357192941 : Bounds 2372055 967680 14133315 15100995 :=
  test_sound (ps := psP357192941) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)
private def fP357192941 := (step 1 41 0 (step 1 29 0 (step 1 19 0 (step 1 7 0 (step 1 5 0 (step 1 3 0 (fun _ n => n)))))))
private theorem rP357192941 : RankCorrect 1 2372055 fP357192941 := by
  have a0 := initial1
  have a1 := extend (p := 3) (z := 0) (by decide) (by decide) (by decide) (by decide) (by decide) a0
  have a2 := extend (p := 5) (z := 0) (by decide) (by decide) (by decide) (by decide) (by decide) a1
  have a3 := extend (p := 7) (z := 0) (by decide) (by decide) (by decide) (by decide) (by decide) a2
  have a4 := extend (p := 19) (z := 0) (by decide) (by decide) (by decide) (by decide) (by decide) a3
  have a5 := extend (p := 29) (z := 0) (by decide) (by decide) (by decide) (by decide) (by decide) a4
  have a6 := extend (p := 41) (z := 0) (by decide) (by decide) (by decide) (by decide) (by decide) a5
  exact a6
private def psP357173137 : List ℕ := [3, 5, 7, 17, 31, 37]
set_option maxHeartbeats 0 in
private theorem profileP357173137 : Bounds 2047395 829440 12729345 13558785 :=
  test_sound (ps := psP357173137) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)
private def fP357173137 := (step 1 37 0 (step 1 31 0 (step 1 17 0 (step 1 7 0 (step 1 5 0 (step 1 3 0 (fun _ n => n)))))))
private theorem rP357173137 : RankCorrect 1 2047395 fP357173137 := by
  have a0 := initial1
  have a1 := extend (p := 3) (z := 0) (by decide) (by decide) (by decide) (by decide) (by decide) a0
  have a2 := extend (p := 5) (z := 0) (by decide) (by decide) (by decide) (by decide) (by decide) a1
  have a3 := extend (p := 7) (z := 0) (by decide) (by decide) (by decide) (by decide) (by decide) a2
  have a4 := extend (p := 17) (z := 0) (by decide) (by decide) (by decide) (by decide) (by decide) a3
  have a5 := extend (p := 31) (z := 0) (by decide) (by decide) (by decide) (by decide) (by decide) a4
  have a6 := extend (p := 37) (z := 0) (by decide) (by decide) (by decide) (by decide) (by decide) a5
  exact a6
private def psP3711131731 : List ℕ := [3, 7, 11, 13, 17, 31]
set_option maxHeartbeats 0 in
private theorem profileP3711131731 : Bounds 1582581 691200 10090275 10781475 :=
  test_sound (ps := psP3711131731) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)
private def fP3711131731 := (step 1 31 0 (step 1 17 0 (step 1 13 0 (step 1 11 0 (step 1 7 0 (step 1 3 0 (fun _ n => n)))))))
private theorem rP3711131731 : RankCorrect 1 1582581 fP3711131731 := by
  have a0 := initial1
  have a1 := extend (p := 3) (z := 0) (by decide) (by decide) (by decide) (by decide) (by decide) a0
  have a2 := extend (p := 7) (z := 0) (by decide) (by decide) (by decide) (by decide) (by decide) a1
  have a3 := extend (p := 11) (z := 0) (by decide) (by decide) (by decide) (by decide) (by decide) a2
  have a4 := extend (p := 13) (z := 0) (by decide) (by decide) (by decide) (by decide) (by decide) a3
  have a5 := extend (p := 17) (z := 0) (by decide) (by decide) (by decide) (by decide) (by decide) a4
  have a6 := extend (p := 31) (z := 0) (by decide) (by decide) (by decide) (by decide) (by decide) a5
  exact a6
private def psP511131719 : List ℕ := [5, 11, 13, 17, 19]
set_option maxHeartbeats 0 in
private theorem profileP511131719 : Bounds 230945 138240 1074630 1212870 :=
  test_sound (ps := psP511131719) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)
private def fP511131719 := (step 1 19 0 (step 1 17 0 (step 1 13 0 (step 1 11 0 (step 1 5 0 (fun _ n => n))))))
private theorem rP511131719 : RankCorrect 1 230945 fP511131719 := by
  have a0 := initial1
  have a1 := extend (p := 5) (z := 0) (by decide) (by decide) (by decide) (by decide) (by decide) a0
  have a2 := extend (p := 11) (z := 0) (by decide) (by decide) (by decide) (by decide) (by decide) a1
  have a3 := extend (p := 13) (z := 0) (by decide) (by decide) (by decide) (by decide) (by decide) a2
  have a4 := extend (p := 17) (z := 0) (by decide) (by decide) (by decide) (by decide) (by decide) a3
  have a5 := extend (p := 19) (z := 0) (by decide) (by decide) (by decide) (by decide) (by decide) a4
  exact a5
private def psP357172331 : List ℕ := [3, 5, 7, 17, 23, 31]
set_option maxHeartbeats 0 in
private theorem profileP357172331 : Bounds 1272705 506880 7555530 8062410 :=
  test_sound (ps := psP357172331) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)
private def fP357172331 := (step 1 31 0 (step 1 23 0 (step 1 17 0 (step 1 7 0 (step 1 5 0 (step 1 3 0 (fun _ n => n)))))))
private theorem rP357172331 : RankCorrect 1 1272705 fP357172331 := by
  have a0 := initial1
  have a1 := extend (p := 3) (z := 0) (by decide) (by decide) (by decide) (by decide) (by decide) a0
  have a2 := extend (p := 5) (z := 0) (by decide) (by decide) (by decide) (by decide) (by decide) a1
  have a3 := extend (p := 7) (z := 0) (by decide) (by decide) (by decide) (by decide) (by decide) a2
  have a4 := extend (p := 17) (z := 0) (by decide) (by decide) (by decide) (by decide) (by decide) a3
  have a5 := extend (p := 23) (z := 0) (by decide) (by decide) (by decide) (by decide) (by decide) a4
  have a6 := extend (p := 31) (z := 0) (by decide) (by decide) (by decide) (by decide) (by decide) a5
  exact a6
private def psP357111317 : List ℕ := [3, 5, 7, 11, 13, 17]
set_option maxHeartbeats 0 in
private theorem profileP357111317 : Bounds 255255 92160 1296120 1388280 :=
  test_sound (ps := psP357111317) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)
private def fP357111317 := (step 1 17 0 (step 1 13 0 (step 1 11 0 (step 1 7 0 (step 1 5 0 (step 1 3 0 (fun _ n => n)))))))
private theorem rP357111317 : RankCorrect 1 255255 fP357111317 := by
  have a0 := initial1
  have a1 := extend (p := 3) (z := 0) (by decide) (by decide) (by decide) (by decide) (by decide) a0
  have a2 := extend (p := 5) (z := 0) (by decide) (by decide) (by decide) (by decide) (by decide) a1
  have a3 := extend (p := 7) (z := 0) (by decide) (by decide) (by decide) (by decide) (by decide) a2
  have a4 := extend (p := 11) (z := 0) (by decide) (by decide) (by decide) (by decide) (by decide) a3
  have a5 := extend (p := 13) (z := 0) (by decide) (by decide) (by decide) (by decide) (by decide) a4
  have a6 := extend (p := 17) (z := 0) (by decide) (by decide) (by decide) (by decide) (by decide) a5
  exact a6
private def psP5713171923 : List ℕ := [5, 7, 13, 17, 19, 23]
set_option maxHeartbeats 0 in
private theorem profileP5713171923 : Bounds 3380195 1824768 24646268 26471036 :=
  test_sound (ps := psP5713171923) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)
private def fP5713171923 := (step 1 23 0 (step 1 19 0 (step 1 17 0 (step 1 13 0 (step 1 7 0 (step 1 5 0 (fun _ n => n)))))))
private theorem rP5713171923 : RankCorrect 1 3380195 fP5713171923 := by
  have a0 := initial1
  have a1 := extend (p := 5) (z := 0) (by decide) (by decide) (by decide) (by decide) (by decide) a0
  have a2 := extend (p := 7) (z := 0) (by decide) (by decide) (by decide) (by decide) (by decide) a1
  have a3 := extend (p := 13) (z := 0) (by decide) (by decide) (by decide) (by decide) (by decide) a2
  have a4 := extend (p := 17) (z := 0) (by decide) (by decide) (by decide) (by decide) (by decide) a3
  have a5 := extend (p := 19) (z := 0) (by decide) (by decide) (by decide) (by decide) (by decide) a4
  have a6 := extend (p := 23) (z := 0) (by decide) (by decide) (by decide) (by decide) (by decide) a5
  exact a6
private def psP3711132931 : List ℕ := [3, 7, 11, 13, 29, 31]
set_option maxHeartbeats 0 in
private theorem profileP3711132931 : Bounds 2699697 1209600 17544849 18754449 :=
  test_sound (ps := psP3711132931) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)
private def fP3711132931 := (step 1 31 0 (step 1 29 0 (step 1 13 0 (step 1 11 0 (step 1 7 0 (step 1 3 0 (fun _ n => n)))))))
private theorem rP3711132931 : RankCorrect 1 2699697 fP3711132931 := by
  have a0 := initial1
  have a1 := extend (p := 3) (z := 0) (by decide) (by decide) (by decide) (by decide) (by decide) a0
  have a2 := extend (p := 7) (z := 0) (by decide) (by decide) (by decide) (by decide) (by decide) a1
  have a3 := extend (p := 11) (z := 0) (by decide) (by decide) (by decide) (by decide) (by decide) a2
  have a4 := extend (p := 13) (z := 0) (by decide) (by decide) (by decide) (by decide) (by decide) a3
  have a5 := extend (p := 29) (z := 0) (by decide) (by decide) (by decide) (by decide) (by decide) a4
  have a6 := extend (p := 31) (z := 0) (by decide) (by decide) (by decide) (by decide) (by decide) a5
  exact a6
private def psP357111737 : List ℕ := [3, 5, 7, 11, 17, 37]
set_option maxHeartbeats 0 in
private theorem profileP357111737 : Bounds 726495 276480 4013010 4289490 :=
  test_sound (ps := psP357111737) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)
private def fP357111737 := (step 1 37 0 (step 1 17 0 (step 1 11 0 (step 1 7 0 (step 1 5 0 (step 1 3 0 (fun _ n => n)))))))
private theorem rP357111737 : RankCorrect 1 726495 fP357111737 := by
  have a0 := initial1
  have a1 := extend (p := 3) (z := 0) (by decide) (by decide) (by decide) (by decide) (by decide) a0
  have a2 := extend (p := 5) (z := 0) (by decide) (by decide) (by decide) (by decide) (by decide) a1
  have a3 := extend (p := 7) (z := 0) (by decide) (by decide) (by decide) (by decide) (by decide) a2
  have a4 := extend (p := 11) (z := 0) (by decide) (by decide) (by decide) (by decide) (by decide) a3
  have a5 := extend (p := 17) (z := 0) (by decide) (by decide) (by decide) (by decide) (by decide) a4
  have a6 := extend (p := 37) (z := 0) (by decide) (by decide) (by decide) (by decide) (by decide) a5
  exact a6

theorem bound12 : ErrorBound 12 LogShort.wheel (rho 12) (Even4AP.uniform 12) := by
  have t := base_of_bounds (q := 12) (by decide) (by decide) (by decide) profileP5711131719
    (origins1 (e := 148068660) (z := 134718) rP5711131719 (by decide +kernel))
  have t1 := lift (p := 23) (by decide) (by decide) (by decide) (by decide +kernel) t
  have t2 := lift (p := 29) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := lift (p := 31) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have final := wheel_transfer_even t5 (by decide +kernel) (by decide +kernel)
  intro a ha hc x hx
  have z := final a ha hc x hx
  norm_num [rho, denominator, numerator, Even4AP.uniform, Even4AP.uniformNum, Even4AP.uniformDen, show Nat.totient 12 = 4 by decide] at z ⊢
  exact z
theorem bound20 : ErrorBound 20 LogShort.wheel (rho 20) (Even4AP.uniform 20) := by
  have t := base_of_bounds (q := 20) (by decide) (by decide) (by decide) profileP3711131719
    (origins1 (e := 134949420) (z := 533483) rP3711131719 (by decide +kernel))
  have t1 := lift (p := 23) (by decide) (by decide) (by decide) (by decide +kernel) t
  have t2 := lift (p := 29) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := lift (p := 31) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have final := wheel_transfer_even t5 (by decide +kernel) (by decide +kernel)
  intro a ha hc x hx
  have z := final a ha hc x hx
  norm_num [rho, denominator, numerator, Even4AP.uniform, Even4AP.uniformNum, Even4AP.uniformDen, show Nat.totient 20 = 8 by decide] at z ⊢
  exact z
theorem bound24 : ErrorBound 24 LogShort.wheel (rho 24) (Even4AP.uniform 24) := by
  have t := base_of_bounds (q := 24) (by decide) (by decide) (by decide) profileP5711131719
    (origins1 (e := 296137320) (z := 67359) rP5711131719 (by decide +kernel))
  have t1 := lift (p := 23) (by decide) (by decide) (by decide) (by decide +kernel) t
  have t2 := lift (p := 29) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := lift (p := 31) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have final := wheel_transfer_even t5 (by decide +kernel) (by decide +kernel)
  intro a ha hc x hx
  have z := final a ha hc x hx
  norm_num [rho, denominator, numerator, Even4AP.uniform, Even4AP.uniformNum, Even4AP.uniformDen, show Nat.totient 24 = 8 by decide] at z ⊢
  exact z
theorem bound28 : ErrorBound 28 LogShort.wheel (rho 28) (Even4AP.uniform 28) := by
  have t := base_of_bounds (q := 28) (by decide) (by decide) (by decide) profileP3511131719
    (origins1 (e := 138665160) (z := 222697) rP3511131719 (by decide +kernel))
  have t1 := lift (p := 23) (by decide) (by decide) (by decide) (by decide +kernel) t
  have t2 := lift (p := 29) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := lift (p := 31) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have final := wheel_transfer_even t5 (by decide +kernel) (by decide +kernel)
  intro a ha hc x hx
  have z := final a ha hc x hx
  norm_num [rho, denominator, numerator, Even4AP.uniform, Even4AP.uniformNum, Even4AP.uniformDen, show Nat.totient 28 = 12 by decide] at z ⊢
  exact z
theorem bound36 : ErrorBound 36 LogShort.wheel (rho 36) (Even4AP.uniform 36) := by
  have t := base_of_bounds (q := 36) (by decide) (by decide) (by decide) profileP5711131719
    (origins1 (e := 444205980) (z := 44906) rP5711131719 (by decide +kernel))
  have t1 := lift (p := 23) (by decide) (by decide) (by decide) (by decide +kernel) t
  have t2 := lift (p := 29) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := lift (p := 31) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have final := wheel_transfer_even t5 (by decide +kernel) (by decide +kernel)
  intro a ha hc x hx
  have z := final a ha hc x hx
  norm_num [rho, denominator, numerator, Even4AP.uniform, Even4AP.uniformNum, Even4AP.uniformDen, show Nat.totient 36 = 12 by decide] at z ⊢
  exact z
theorem bound40 : ErrorBound 40 LogShort.wheel (rho 40) (Even4AP.uniform 40) := by
  have t := base_of_bounds (q := 40) (by decide) (by decide) (by decide) profileP3711131729
    (origins1 (e := 384607440) (z := 37012) rP3711131729 (by decide +kernel))
  have t1 := lift (p := 19) (by decide) (by decide) (by decide) (by decide +kernel) t
  have t2 := lift (p := 23) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := lift (p := 31) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have final := wheel_transfer_even t5 (by decide +kernel) (by decide +kernel)
  intro a ha hc x hx
  have z := final a ha hc x hx
  norm_num [rho, denominator, numerator, Even4AP.uniform, Even4AP.uniformNum, Even4AP.uniformDen, show Nat.totient 40 = 16 by decide] at z ⊢
  exact z
theorem bound44 : ErrorBound 44 LogShort.wheel (rho 44) (Even4AP.uniform 44) := by
  have t := base_of_bounds (q := 44) (by decide) (by decide) (by decide) profileP357233141
    (origins1 (e := 1026717120) (z := 488324) rP357233141 (by decide +kernel))
  have t1 := lift (p := 13) (by decide) (by decide) (by decide) (by decide +kernel) t
  have t2 := lift (p := 17) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := lift (p := 19) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := lift (p := 29) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have final := wheel_transfer_even t5 (by decide +kernel) (by decide +kernel)
  intro a ha hc x hx
  have z := final a ha hc x hx
  norm_num [rho, denominator, numerator, Even4AP.uniform, Even4AP.uniformNum, Even4AP.uniformDen, show Nat.totient 44 = 20 by decide] at z ⊢
  exact z
theorem bound48 : ErrorBound 48 LogShort.wheel (rho 48) (Even4AP.uniform 48) := by
  have t := base_of_bounds (q := 48) (by decide) (by decide) (by decide) profileP5711131923
    (origins1 (e := 785941200) (z := 1412557) rP5711131923 (by decide +kernel))
  have t1 := lift (p := 17) (by decide) (by decide) (by decide) (by decide +kernel) t
  have t2 := lift (p := 29) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := lift (p := 31) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have final := wheel_transfer_even t5 (by decide +kernel) (by decide +kernel)
  intro a ha hc x hx
  have z := final a ha hc x hx
  norm_num [rho, denominator, numerator, Even4AP.uniform, Even4AP.uniformNum, Even4AP.uniformDen, show Nat.totient 48 = 16 by decide] at z ⊢
  exact z
theorem bound52 : ErrorBound 52 LogShort.wheel (rho 52) (Even4AP.uniform 52) := by
  have t := base_of_bounds (q := 52) (by decide) (by decide) (by decide) profileP357111719
    (origins1 (e := 194464740) (z := 21523) rP357111719 (by decide +kernel))
  have t1 := lift (p := 23) (by decide) (by decide) (by decide) (by decide +kernel) t
  have t2 := lift (p := 29) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := lift (p := 31) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have final := wheel_transfer_even t5 (by decide +kernel) (by decide +kernel)
  intro a ha hc x hx
  have z := final a ha hc x hx
  norm_num [rho, denominator, numerator, Even4AP.uniform, Even4AP.uniformNum, Even4AP.uniformDen, show Nat.totient 52 = 24 by decide] at z ⊢
  exact z
theorem bound56 : ErrorBound 56 LogShort.wheel (rho 56) (Even4AP.uniform 56) := by
  have t := base_of_bounds (q := 56) (by decide) (by decide) (by decide) profileP3511131719
    (origins1 (e := 377098560) (z := 457766) rP3511131719 (by decide +kernel))
  have t1 := lift (p := 23) (by decide) (by decide) (by decide) (by decide +kernel) t
  have t2 := lift (p := 29) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := lift (p := 31) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have final := wheel_transfer_even t5 (by decide +kernel) (by decide +kernel)
  intro a ha hc x hx
  have z := final a ha hc x hx
  norm_num [rho, denominator, numerator, Even4AP.uniform, Even4AP.uniformNum, Even4AP.uniformDen, show Nat.totient 56 = 24 by decide] at z ⊢
  exact z
theorem bound60 : ErrorBound 60 LogShort.wheel (rho 60) (Even4AP.uniform 60) := by
  have t := base_of_bounds (q := 60) (by decide) (by decide) (by decide) profileP711131719
    (origins1 (e := 107177160) (z := 285602) rP711131719 (by decide +kernel))
  have t1 := lift (p := 23) (by decide) (by decide) (by decide) (by decide +kernel) t
  have t2 := lift (p := 29) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := lift (p := 31) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have final := wheel_transfer_even t5 (by decide +kernel) (by decide +kernel)
  intro a ha hc x hx
  have z := final a ha hc x hx
  norm_num [rho, denominator, numerator, Even4AP.uniform, Even4AP.uniformNum, Even4AP.uniformDen, show Nat.totient 60 = 16 by decide] at z ⊢
  exact z
theorem bound68 : ErrorBound 68 LogShort.wheel (rho 68) (Even4AP.uniform 68) := by
  have t := base_of_bounds (q := 68) (by decide) (by decide) (by decide) profileP357192941
    (origins1 (e := 1311514260) (z := 1290677) rP357192941 (by decide +kernel))
  have t1 := lift (p := 11) (by decide) (by decide) (by decide) (by decide +kernel) t
  have t2 := lift (p := 13) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := lift (p := 23) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := lift (p := 31) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have final := wheel_transfer_even t5 (by decide +kernel) (by decide +kernel)
  intro a ha hc x hx
  have z := final a ha hc x hx
  norm_num [rho, denominator, numerator, Even4AP.uniform, Even4AP.uniformNum, Even4AP.uniformDen, show Nat.totient 68 = 32 by decide] at z ⊢
  exact z
theorem bound72 : ErrorBound 72 LogShort.wheel (rho 72) (Even4AP.uniform 72) := by
  have t := base_of_bounds (q := 72) (by decide) (by decide) (by decide) profileP5711131719
    (origins1 (e := 1237600800) (z := 22453) rP5711131719 (by decide +kernel))
  have t1 := lift (p := 23) (by decide) (by decide) (by decide) (by decide +kernel) t
  have t2 := lift (p := 29) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := lift (p := 31) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have final := wheel_transfer_even t5 (by decide +kernel) (by decide +kernel)
  intro a ha hc x hx
  have z := final a ha hc x hx
  norm_num [rho, denominator, numerator, Even4AP.uniform, Even4AP.uniformNum, Even4AP.uniformDen, show Nat.totient 72 = 24 by decide] at z ⊢
  exact z
theorem bound76 : ErrorBound 76 LogShort.wheel (rho 76) (Even4AP.uniform 76) := by
  have t := base_of_bounds (q := 76) (by decide) (by decide) (by decide) profileP357173137
    (origins1 (e := 1202448840) (z := 1320031) rP357173137 (by decide +kernel))
  have t1 := lift (p := 11) (by decide) (by decide) (by decide) (by decide +kernel) t
  have t2 := lift (p := 13) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := lift (p := 23) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := lift (p := 29) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have final := wheel_transfer_even t5 (by decide +kernel) (by decide +kernel)
  intro a ha hc x hx
  have z := final a ha hc x hx
  norm_num [rho, denominator, numerator, Even4AP.uniform, Even4AP.uniformNum, Even4AP.uniformDen, show Nat.totient 76 = 36 by decide] at z ⊢
  exact z
theorem bound80 : ErrorBound 80 LogShort.wheel (rho 80) (Even4AP.uniform 80) := by
  have t := base_of_bounds (q := 80) (by decide) (by decide) (by decide) profileP3711131731
    (origins1 (e := 1115730960) (z := 375863) rP3711131731 (by decide +kernel))
  have t1 := lift (p := 19) (by decide) (by decide) (by decide) (by decide +kernel) t
  have t2 := lift (p := 23) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := lift (p := 29) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have final := wheel_transfer_even t5 (by decide +kernel) (by decide +kernel)
  intro a ha hc x hx
  have z := final a ha hc x hx
  norm_num [rho, denominator, numerator, Even4AP.uniform, Even4AP.uniformNum, Even4AP.uniformDen, show Nat.totient 80 = 32 by decide] at z ⊢
  exact z
theorem bound84 : ErrorBound 84 LogShort.wheel (rho 84) (Even4AP.uniform 84) := by
  have t := base_of_bounds (q := 84) (by decide) (by decide) (by decide) profileP511131719
    (origins1 (e := 165621900) (z := 151214) rP511131719 (by decide +kernel))
  have t1 := lift (p := 23) (by decide) (by decide) (by decide) (by decide +kernel) t
  have t2 := lift (p := 29) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := lift (p := 31) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have final := wheel_transfer_even t5 (by decide +kernel) (by decide +kernel)
  intro a ha hc x hx
  have z := final a ha hc x hx
  norm_num [rho, denominator, numerator, Even4AP.uniform, Even4AP.uniformNum, Even4AP.uniformDen, show Nat.totient 84 = 24 by decide] at z ⊢
  exact z
theorem bound88 : ErrorBound 88 LogShort.wheel (rho 88) (Even4AP.uniform 88) := by
  have t := base_of_bounds (q := 88) (by decide) (by decide) (by decide) profileP357172331
    (origins1 (e := 821490120) (z := 1142542) rP357172331 (by decide +kernel))
  have t1 := lift (p := 13) (by decide) (by decide) (by decide) (by decide +kernel) t
  have t2 := lift (p := 19) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := lift (p := 29) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have final := wheel_transfer_even t5 (by decide +kernel) (by decide +kernel)
  intro a ha hc x hx
  have z := final a ha hc x hx
  norm_num [rho, denominator, numerator, Even4AP.uniform, Even4AP.uniformNum, Even4AP.uniformDen, show Nat.totient 88 = 40 by decide] at z ⊢
  exact z
theorem bound92 : ErrorBound 92 LogShort.wheel (rho 92) (Even4AP.uniform 92) := by
  have t := base_of_bounds (q := 92) (by decide) (by decide) (by decide) profileP357111317
    (origins1 (e := 178772760) (z := 124853) rP357111317 (by decide +kernel))
  have t1 := lift (p := 19) (by decide) (by decide) (by decide) (by decide +kernel) t
  have t2 := lift (p := 29) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := lift (p := 31) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have final := wheel_transfer_even t5 (by decide +kernel) (by decide +kernel)
  intro a ha hc x hx
  have z := final a ha hc x hx
  norm_num [rho, denominator, numerator, Even4AP.uniform, Even4AP.uniformNum, Even4AP.uniformDen, show Nat.totient 92 = 44 by decide] at z ⊢
  exact z
theorem bound96 : ErrorBound 96 LogShort.wheel (rho 96) (Even4AP.uniform 96) := by
  have t := base_of_bounds (q := 96) (by decide) (by decide) (by decide) profileP5713171923
    (origins1 (e := 2865718176) (z := 2992881) rP5713171923 (by decide +kernel))
  have t1 := lift (p := 11) (by decide) (by decide) (by decide) (by decide +kernel) t
  have t2 := lift (p := 29) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := lift (p := 31) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have final := wheel_transfer_even t5 (by decide +kernel) (by decide +kernel)
  intro a ha hc x hx
  have z := final a ha hc x hx
  norm_num [rho, denominator, numerator, Even4AP.uniform, Even4AP.uniformNum, Even4AP.uniformDen, show Nat.totient 96 = 32 by decide] at z ⊢
  exact z
theorem bound100 : ErrorBound 100 LogShort.wheel (rho 100) (Even4AP.uniform 100) := by
  have t := base_of_bounds (q := 100) (by decide) (by decide) (by decide) profileP3711132931
    (origins1 (e := 2415384300) (z := 1808797) rP3711132931 (by decide +kernel))
  have t1 := lift (p := 17) (by decide) (by decide) (by decide) (by decide +kernel) t
  have t2 := lift (p := 19) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := lift (p := 23) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have final := wheel_transfer_even t5 (by decide +kernel) (by decide +kernel)
  intro a ha hc x hx
  have z := final a ha hc x hx
  norm_num [rho, denominator, numerator, Even4AP.uniform, Even4AP.uniformNum, Even4AP.uniformDen, show Nat.totient 100 = 40 by decide] at z ⊢
  exact z
theorem bound104 : ErrorBound 104 LogShort.wheel (rho 104) (Even4AP.uniform 104) := by
  have t := base_of_bounds (q := 104) (by decide) (by decide) (by decide) profileP357111737
    (origins1 (e := 661149480) (z := 118754) rP357111737 (by decide +kernel))
  have t1 := lift (p := 19) (by decide) (by decide) (by decide) (by decide +kernel) t
  have t2 := lift (p := 23) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := lift (p := 29) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := lift (p := 31) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have final := wheel_transfer_even t5 (by decide +kernel) (by decide +kernel)
  intro a ha hc x hx
  have z := final a ha hc x hx
  norm_num [rho, denominator, numerator, Even4AP.uniform, Even4AP.uniformNum, Even4AP.uniformDen, show Nat.totient 104 = 48 by decide] at z ⊢
  exact z

end Even4AP.PeriodEven

namespace Even4AP

theorem uniform_bounds (q : ℕ) (hm : Good q) :
    PrimePowerAP.Density.ErrorBound q PrimePowerAP.LogShort.wheel (PrimePowerAP.Rank.rho q) (uniform q) := by
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact PeriodEven.bound12
  · exact PeriodEven.bound20
  · exact PeriodEven.bound24
  · exact PeriodEven.bound28
  · exact PeriodEven.bound36
  · exact PeriodEven.bound40
  · exact PeriodEven.bound44
  · exact PeriodEven.bound48
  · exact PeriodEven.bound52
  · exact PeriodEven.bound56
  · exact PeriodEven.bound60
  · exact PeriodEven.bound68
  · exact PeriodEven.bound72
  · exact PeriodEven.bound76
  · exact PeriodEven.bound80
  · exact PeriodEven.bound84
  · exact PeriodEven.bound88
  · exact PeriodEven.bound92
  · exact PeriodEven.bound96
  · exact PeriodEven.bound100
  · exact PeriodEven.bound104

end Even4AP
