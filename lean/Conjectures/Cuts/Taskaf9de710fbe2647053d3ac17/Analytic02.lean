import Conjectures.Cuts.Taskaf9de710fbe2647053d3ac17.Analytic01

noncomputable section

namespace AnalyticTail64
open Real Finset ScanData64
open Conjectures.Goldbach.GmUnsmoothPsiApAux

theorem tail_33 (a n:ℕ) (ha:a.Coprime 33) (hn:Xcut64 33 ≤ n) :
    |∑ k ∈ Finset.range (n+1) with k % 33 = a % 33, ArithmeticFunction.vonMangoldt k -
      (n:ℝ)/((33:ℕ).totient:ℝ)| ≤ (n:ℝ)/(862*Real.log (n:ℝ)) := by
  have h2:=Y3; have h3:=Y8; have h5:=Y5; have hpi:=QN
  have hφN:Nat.totient 33 = 20:=by decide
  have hφ:((33:ℕ).totient:ℝ) = 20:=by rw [hφN]; norm_num
  have Z7:(∑ χ:DirichletCharacter ℂ 33,Real.log (χ.conductor:ℝ)) ≤ (((33:ℕ).totient:ℝ) - 1)*((57:ℝ)/20):=by
    have hl_dvd:∀ pm ∈ ([(3,11),(11,3)]:List (ℕ × ℕ)),0 < pm.2 ∧ pm.2 ∣ 33:=by
      intro pm hpm; simp only [List.mem_cons,List.not_mem_nil,or_false] at hpm
      rcases hpm with rfl | rfl <;> decide
    have hlog:∀ q:ℕ,0 < q → q ∣ 33 → Real.log (q:ℝ) = (([(3,11),(11,3)]:List (ℕ × ℕ)).map (fun pm =>if ¬ q ∣ pm.2 then Real.log (pm.1:ℝ) else 0)).sum:=by
      intro q hq0 hqd
      have hq_le:q ≤ 33:=Nat.le_of_dvd (by decide) hqd
      have hcases:q = 1 ∨ q = 3 ∨ q = 11 ∨ q = 33:=by
        have:∀ k ∈ Finset.Icc 1 33,k ∣ 33 → k = 1 ∨ k = 3 ∨ k = 11 ∨ k = 33:=by decide
        exact this q (Finset.mem_Icc.mpr ⟨hq0,hq_le⟩) hqd
      rcases hcases with rfl | rfl | rfl | rfl
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        have hfac:(33:ℝ) = (3:ℝ)*(11:ℝ):=by norm_num
        norm_num; rw [hfac]
        repeat rw [Real.log_mul (by positivity) (by positivity)]
    have ZM:=Q1 (d:=33) [(3,11),(11,3)] hl_dvd hlog
    rw [ZM,hφ]
    have htot3:Nat.totient 3 = 2:=by decide
    have htot11:Nat.totient 11 = 10:=by decide
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,hφN,htot3,htot11]
    have hp3:=plog_3; have hp11:=plog_11
    norm_num; linarith only [hp3,hp11]
  have hbeta:((35553:ℝ)/10000) ≤ Real.log ((70:ℝ)/2) ∧ Real.log ((70:ℝ)/2) ≤ ((17777:ℝ)/5000):=by
    rw [show (70:ℝ)/2 = (35:ℝ) by norm_num]
    have hs:=Zj (1) (7) (-3) (((4374:ℝ)/125)) (by norm_num)
    have hr:=Zi (r:=(35:ℝ)) (s:=((4374:ℝ)/125)) (by norm_num) (by norm_num)
    constructor <;> linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr.1,hr.2]
  have hld:Real.log (33:ℝ) ≤ ((17483:ℝ)/5000):=by
    have hs:=Zj (-24) (11) (5) (((553584375:ℝ)/16777216)) (by norm_num)
    have hr:=(Zi (r:=(33:ℝ)) (s:=((553584375:ℝ)/16777216)) (by norm_num) (by norm_num)).2
    linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hu_hi:Real.log ((979000000000:ℕ):ℝ) ≤ ((138049:ℝ)/5000):=by
    have Ya:((979000000000:ℕ):ℝ) = (2:ℝ)^(9:ℕ)*(5:ℝ)^(9:ℕ)*(979:ℝ):=by norm_num
    rw [Ya,Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    have hs:=Zj (19) (6) (-8) (((382205952:ℝ)/390625)) (by norm_num)
    have hr:=(Zi (r:=(979:ℝ)) (s:=((382205952:ℝ)/390625)) (by norm_num) (by norm_num)).2
    norm_num only [Nat.cast_ofNat]; linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hP2:1/(8*Real.pi) ≤ ((39789:ℝ)/1000000):=by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1]
  have hP1:(((57:ℝ)/20) - ((35553:ℝ)/10000))/(2*Real.pi) - 0.208 ≤ (-(320251:ℝ)/1000000):=by
    have h1:(((57:ℝ)/20) - ((35553:ℝ)/10000))/(2*Real.pi) ≤ (((57:ℝ)/20) - ((35553:ℝ)/10000))/(2*(3.141593:ℝ)):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  have hP0:(((17777:ℝ)/5000)^2/2 - ((57:ℝ)/20)*((35553:ℝ)/10000))/Real.pi + 0.416*((17777:ℝ)/5000) + 1.922*((57:ℝ)/20) + 11.232 ≤ ((169753:ℝ)/10000):=by
    have h1:(((17777:ℝ)/5000)^2/2 - ((57:ℝ)/20)*((35553:ℝ)/10000))/Real.pi ≤ (((17777:ℝ)/5000)^2/2 - ((57:ℝ)/20)*((35553:ℝ)/10000))/(3.141593:ℝ):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  exact Q2 (d:=33) (a:=a) (X:=979000000000) (c:=70) (L_avg:=((57:ℝ)/20))
    (A2:=((199:ℝ)/5000)) (A1:=(-(30429:ℝ)/100000)) (A0:=((7853:ℝ)/400))
    (u_hi:=((138049:ℝ)/5000)) (s_lo:=989444)
    (by decide) (by decide) ha (by decide) (by norm_num) (by norm_num) (by norm_num) Z7
    (by norm_num) (by norm_num) hu_hi (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun u h1 h2 => by nlinarith [sq_nonneg u])
    (by norm_num)
    (QS (ex0:=((81:ℝ)/2500000)) (ex1:=((113:ℝ)/10000000))
      hφ (by norm_num) (by norm_num) (by norm_num) (by norm_num) hbeta (by norm_num) (by norm_num)
      hld (by norm_num) hP2 hP1 hP0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun u hu => by nlinarith [sq_nonneg u])) n hn
theorem tail_35 (a n:ℕ) (ha:a.Coprime 35) (hn:Xcut64 35 ≤ n) :
    |∑ k ∈ Finset.range (n+1) with k % 35 = a % 35, ArithmeticFunction.vonMangoldt k -
      (n:ℝ)/((35:ℕ).totient:ℝ)| ≤ (n:ℝ)/(862*Real.log (n:ℝ)) := by
  have h2:=Y3; have h3:=Y8; have h5:=Y5; have hpi:=QN
  have hφN:Nat.totient 35 = 24:=by decide
  have hφ:((35:ℕ).totient:ℝ) = 24:=by rw [hφN]; norm_num
  have Z7:(∑ χ:DirichletCharacter ℂ 35,Real.log (χ.conductor:ℝ)) ≤ (((35:ℕ).totient:ℝ) - 1)*((29517:ℝ)/10000):=by
    have hl_dvd:∀ pm ∈ ([(5,7),(7,5)]:List (ℕ × ℕ)),0 < pm.2 ∧ pm.2 ∣ 35:=by
      intro pm hpm; simp only [List.mem_cons,List.not_mem_nil,or_false] at hpm
      rcases hpm with rfl | rfl <;> decide
    have hlog:∀ q:ℕ,0 < q → q ∣ 35 → Real.log (q:ℝ) = (([(5,7),(7,5)]:List (ℕ × ℕ)).map (fun pm =>if ¬ q ∣ pm.2 then Real.log (pm.1:ℝ) else 0)).sum:=by
      intro q hq0 hqd
      have hq_le:q ≤ 35:=Nat.le_of_dvd (by decide) hqd
      have hcases:q = 1 ∨ q = 5 ∨ q = 7 ∨ q = 35:=by
        have:∀ k ∈ Finset.Icc 1 35,k ∣ 35 → k = 1 ∨ k = 5 ∨ k = 7 ∨ k = 35:=by decide
        exact this q (Finset.mem_Icc.mpr ⟨hq0,hq_le⟩) hqd
      rcases hcases with rfl | rfl | rfl | rfl
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        have hfac:(35:ℝ) = (5:ℝ)*(7:ℝ):=by norm_num
        norm_num; rw [hfac]
        repeat rw [Real.log_mul (by positivity) (by positivity)]
    have ZM:=Q1 (d:=35) [(5,7),(7,5)] hl_dvd hlog
    rw [ZM,hφ]
    have htot5:Nat.totient 5 = 4:=by decide
    have htot7:Nat.totient 7 = 6:=by decide
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,hφN,htot5,htot7]
    have hp5:=plog_5; have hp7:=plog_7
    norm_num; linarith only [hp5,hp7]
  have hbeta:((2336:ℝ)/625) ≤ Real.log ((84:ℝ)/2) ∧ Real.log ((84:ℝ)/2) ≤ ((37377:ℝ)/10000):=by
    rw [show (84:ℝ)/2 = (42:ℝ) by norm_num]
    have hs:=Zj (2) (8) (-4) (((26244:ℝ)/625)) (by norm_num)
    have hr:=Zi (r:=(42:ℝ)) (s:=((26244:ℝ)/625)) (by norm_num) (by norm_num)
    constructor <;> linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr.1,hr.2]
  have hld:Real.log (35:ℝ) ≤ ((17777:ℝ)/5000):=by
    have hs:=Zj (1) (7) (-3) (((4374:ℝ)/125)) (by norm_num)
    have hr:=(Zi (r:=(35:ℝ)) (s:=((4374:ℝ)/125)) (by norm_num) (by norm_num)).2
    linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hu_hi:Real.log ((975000000000:ℕ):ℝ) ≤ ((138029:ℝ)/5000):=by
    have Ya:((975000000000:ℕ):ℝ) = (2:ℝ)^(9:ℕ)*(5:ℝ)^(9:ℕ)*(975:ℝ):=by norm_num
    rw [Ya,Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    have hs:=Zj (11) (-8) (5) (((6400000:ℝ)/6561)) (by norm_num)
    have hr:=(Zi (r:=(975:ℝ)) (s:=((6400000:ℝ)/6561)) (by norm_num) (by norm_num)).2
    norm_num only [Nat.cast_ofNat]; linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hP2:1/(8*Real.pi) ≤ ((39789:ℝ)/1000000):=by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1]
  have hP1:(((29517:ℝ)/10000) - ((2336:ℝ)/625))/(2*Real.pi) - 0.208 ≤ (-(333079:ℝ)/1000000):=by
    have h1:(((29517:ℝ)/10000) - ((2336:ℝ)/625))/(2*Real.pi) ≤ (((29517:ℝ)/10000) - ((2336:ℝ)/625))/(2*(3.141593:ℝ)):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  have hP0:(((37377:ℝ)/10000)^2/2 - ((29517:ℝ)/10000)*((2336:ℝ)/625))/Real.pi + 0.416*((37377:ℝ)/10000) + 1.922*((29517:ℝ)/10000) + 11.232 ≤ ((1717183:ℝ)/100000):=by
    have h1:(((37377:ℝ)/10000)^2/2 - ((29517:ℝ)/10000)*((2336:ℝ)/625))/Real.pi ≤ (((37377:ℝ)/10000)^2/2 - ((29517:ℝ)/10000)*((2336:ℝ)/625))/(3.141593:ℝ):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  exact Q2 (d:=35) (a:=a) (X:=975000000000) (c:=84) (L_avg:=((29517:ℝ)/10000))
    (A2:=((199:ℝ)/5000)) (A1:=(-(15963:ℝ)/50000)) (A0:=((24953:ℝ)/1250))
    (u_hi:=((138029:ℝ)/5000)) (s_lo:=987420)
    (by decide) (by decide) ha (by decide) (by norm_num) (by norm_num) (by norm_num) Z7
    (by norm_num) (by norm_num) hu_hi (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun u h1 h2 => by nlinarith [sq_nonneg u])
    (by norm_num)
    (QS (ex0:=((41:ℝ)/1250000)) (ex1:=((57:ℝ)/5000000))
      hφ (by norm_num) (by norm_num) (by norm_num) (by norm_num) hbeta (by norm_num) (by norm_num)
      hld (by norm_num) hP2 hP1 hP0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun u hu => by nlinarith [sq_nonneg u])) n hn
theorem tail_36 (a n:ℕ) (ha:a.Coprime 36) (hn:Xcut64 36 ≤ n) :
    |∑ k ∈ Finset.range (n+1) with k % 36 = a % 36, ArithmeticFunction.vonMangoldt k -
      (n:ℝ)/((36:ℕ).totient:ℝ)| ≤ (n:ℝ)/(862*Real.log (n:ℝ)) := by
  have h2:=Y3; have h3:=Y8; have h5:=Y5; have hpi:=QN
  have hφN:Nat.totient 36 = 12:=by decide
  have hφ:((36:ℕ).totient:ℝ) = 12:=by rw [hφN]; norm_num
  have Z7:(∑ χ:DirichletCharacter ℂ 36,Real.log (χ.conductor:ℝ)) ≤ (((36:ℕ).totient:ℝ) - 1)*((1277:ℝ)/500):=by
    have hl_dvd:∀ pm ∈ ([(2,18),(2,9),(3,12),(3,4)]:List (ℕ × ℕ)),0 < pm.2 ∧ pm.2 ∣ 36:=by
      intro pm hpm; simp only [List.mem_cons,List.not_mem_nil,or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl <;> decide
    have hlog:∀ q:ℕ,0 < q → q ∣ 36 → Real.log (q:ℝ) = (([(2,18),(2,9),(3,12),(3,4)]:List (ℕ × ℕ)).map (fun pm =>if ¬ q ∣ pm.2 then Real.log (pm.1:ℝ) else 0)).sum:=by
      intro q hq0 hqd
      have hq_le:q ≤ 36:=Nat.le_of_dvd (by decide) hqd
      have hcases:q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 6 ∨ q = 9 ∨ q = 12 ∨ q = 18 ∨ q = 36:=by
        have:∀ k ∈ Finset.Icc 1 36,k ∣ 36 → k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 6 ∨ k = 9 ∨ k = 12 ∨ k = 18 ∨ k = 36:=by decide
        exact this q (Finset.mem_Icc.mpr ⟨hq0,hq_le⟩) hqd
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        have hfac:(4:ℝ) = (2:ℝ)*(2:ℝ):=by norm_num
        norm_num; rw [hfac]
        repeat rw [Real.log_mul (by positivity) (by positivity)]
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        have hfac:(6:ℝ) = (2:ℝ)*(3:ℝ):=by norm_num
        norm_num; rw [hfac]
        repeat rw [Real.log_mul (by positivity) (by positivity)]
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        have hfac:(9:ℝ) = (3:ℝ)*(3:ℝ):=by norm_num
        norm_num; rw [hfac]
        repeat rw [Real.log_mul (by positivity) (by positivity)]
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        have hfac:(12:ℝ) = (2:ℝ)*(2:ℝ)*(3:ℝ):=by norm_num
        norm_num; rw [hfac]
        repeat rw [Real.log_mul (by positivity) (by positivity)]
        ring
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        have hfac:(18:ℝ) = (2:ℝ)*(3:ℝ)*(3:ℝ):=by norm_num
        norm_num; rw [hfac]
        repeat rw [Real.log_mul (by positivity) (by positivity)]
        ring
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        have hfac:(36:ℝ) = (2:ℝ)*(2:ℝ)*(3:ℝ)*(3:ℝ):=by norm_num
        norm_num; rw [hfac]
        repeat rw [Real.log_mul (by positivity) (by positivity)]
        ring
    have ZM:=Q1 (d:=36) [(2,18),(2,9),(3,12),(3,4)] hl_dvd hlog
    rw [ZM,hφ]
    have htot4:Nat.totient 4 = 2:=by decide
    have htot9:Nat.totient 9 = 6:=by decide
    have htot12:Nat.totient 12 = 4:=by decide
    have htot18:Nat.totient 18 = 6:=by decide
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,hφN,htot4,htot9,htot12,htot18]
    have hp2:=plog_2; have hp3:=plog_3
    norm_num; linarith only [hp2,hp3]
  have hbeta:((6089:ℝ)/2000) ≤ Real.log ((42:ℝ)/2) ∧ Real.log ((42:ℝ)/2) ≤ ((15223:ℝ)/5000):=by
    rw [show (42:ℝ)/2 = (21:ℝ) by norm_num]
    have hs:=Zj (1) (8) (-4) (((13122:ℝ)/625)) (by norm_num)
    have hr:=Zi (r:=(21:ℝ)) (s:=((13122:ℝ)/625)) (by norm_num) (by norm_num)
    constructor <;> linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr.1,hr.2]
  have hld:Real.log (36:ℝ) ≤ ((8959:ℝ)/2500):=by
    have hs:=Zj (2) (2) (0) (((36:ℝ)/1)) (by norm_num)
    have hr:=(Zi (r:=(36:ℝ)) (s:=((36:ℝ)/1)) (by norm_num) (by norm_num)).2
    linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hu_hi:Real.log ((983000000000:ℕ):ℝ) ≤ ((276139:ℝ)/10000):=by
    have Ya:((983000000000:ℕ):ℝ) = (2:ℝ)^(9:ℕ)*(5:ℝ)^(9:ℕ)*(983:ℝ):=by norm_num
    rw [Ya,Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    have hs:=Zj (13) (1) (-2) (((24576:ℝ)/25)) (by norm_num)
    have hr:=(Zi (r:=(983:ℝ)) (s:=((24576:ℝ)/25)) (by norm_num) (by norm_num)).2
    norm_num only [Nat.cast_ofNat]; linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hP2:1/(8*Real.pi) ≤ ((39789:ℝ)/1000000):=by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1]
  have hP1:(((1277:ℝ)/500) - ((6089:ℝ)/2000))/(2*Real.pi) - 0.208 ≤ (-(57213:ℝ)/200000):=by
    have h1:(((1277:ℝ)/500) - ((6089:ℝ)/2000))/(2*Real.pi) ≤ (((1277:ℝ)/500) - ((6089:ℝ)/2000))/(2*(3.141593:ℝ)):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  have hP0:(((15223:ℝ)/5000)^2/2 - ((1277:ℝ)/500)*((6089:ℝ)/2000))/Real.pi + 0.416*((15223:ℝ)/5000) + 1.922*((1277:ℝ)/500) + 11.232 ≤ ((820379:ℝ)/50000):=by
    have h1:(((15223:ℝ)/5000)^2/2 - ((1277:ℝ)/500)*((6089:ℝ)/2000))/Real.pi ≤ (((15223:ℝ)/5000)^2/2 - ((1277:ℝ)/500)*((6089:ℝ)/2000))/(3.141593:ℝ):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  exact Q2 (d:=36) (a:=a) (X:=983000000000) (c:=42) (L_avg:=((1277:ℝ)/500))
    (A2:=((199:ℝ)/5000)) (A1:=(-(26227:ℝ)/100000)) (A0:=((9273:ℝ)/500))
    (u_hi:=((276139:ℝ)/10000)) (s_lo:=991463)
    (by decide) (by decide) ha (by decide) (by norm_num) (by norm_num) (by norm_num) Z7
    (by norm_num) (by norm_num) hu_hi (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun u h1 h2 => by nlinarith [sq_nonneg u])
    (by norm_num)
    (QS (ex0:=((311:ℝ)/10000000)) (ex1:=((57:ℝ)/5000000))
      hφ (by norm_num) (by norm_num) (by norm_num) (by norm_num) hbeta (by norm_num) (by norm_num)
      hld (by norm_num) hP2 hP1 hP0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun u hu => by nlinarith [sq_nonneg u])) n hn
theorem tail_37 (a n:ℕ) (ha:a.Coprime 37) (hn:Xcut64 37 ≤ n) :
    |∑ k ∈ Finset.range (n+1) with k % 37 = a % 37, ArithmeticFunction.vonMangoldt k -
      (n:ℝ)/((37:ℕ).totient:ℝ)| ≤ (n:ℝ)/(862*Real.log (n:ℝ)) := by
  have h2:=Y3; have h3:=Y8; have h5:=Y5; have hpi:=QN
  have hφN:Nat.totient 37 = 36:=by decide
  have hφ:((37:ℕ).totient:ℝ) = 36:=by rw [hφN]; norm_num
  have Z7:(∑ χ:DirichletCharacter ℂ 37,Real.log (χ.conductor:ℝ)) ≤ (((37:ℕ).totient:ℝ) - 1)*((3611:ℝ)/1000):=by
    have hl_dvd:∀ pm ∈ ([(37,1)]:List (ℕ × ℕ)),0 < pm.2 ∧ pm.2 ∣ 37:=by
      intro pm hpm; simp only [List.mem_cons,List.not_mem_nil,or_false] at hpm
      rcases hpm with rfl; decide
    have hlog:∀ q:ℕ,0 < q → q ∣ 37 → Real.log (q:ℝ) = (([(37,1)]:List (ℕ × ℕ)).map (fun pm =>if ¬ q ∣ pm.2 then Real.log (pm.1:ℝ) else 0)).sum:=by
      intro q hq0 hqd
      have hq_le:q ≤ 37:=Nat.le_of_dvd (by decide) hqd
      have hcases:q = 1 ∨ q = 37:=by
        have:∀ k ∈ Finset.Icc 1 37,k ∣ 37 → k = 1 ∨ k = 37:=by decide
        exact this q (Finset.mem_Icc.mpr ⟨hq0,hq_le⟩) hqd
      rcases hcases with rfl | rfl
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
    have ZM:=Q1 (d:=37) [(37,1)] hl_dvd hlog
    rw [ZM,hφ]
    have htot1:Nat.totient 1 = 1:=by decide
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,hφN,htot1]
    have hp37:=plog_37
    norm_num; linarith only [hp37]
  have hbeta:((8439:ℝ)/2000) ≤ Real.log ((136:ℝ)/2) ∧ Real.log ((136:ℝ)/2) ≤ ((10549:ℝ)/2500):=by
    rw [show (136:ℝ)/2 = (68:ℝ) by norm_num]
    have hs:=Zj (1) (12) (-6) (((1062882:ℝ)/15625)) (by norm_num)
    have hr:=Zi (r:=(68:ℝ)) (s:=((1062882:ℝ)/15625)) (by norm_num) (by norm_num)
    constructor <;> linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr.1,hr.2]
  have hld:Real.log (37:ℝ) ≤ ((3611:ℝ)/1000):=by
    have hs:=Zj (18) (-11) (2) (((6553600:ℝ)/177147)) (by norm_num)
    have hr:=(Zi (r:=(37:ℝ)) (s:=((6553600:ℝ)/177147)) (by norm_num) (by norm_num)).2
    linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hu_hi:Real.log ((1082000000000:ℕ):ℝ) ≤ ((277099:ℝ)/10000):=by
    have Ya:((1082000000000:ℕ):ℝ) = (2:ℝ)^(9:ℕ)*(5:ℝ)^(9:ℕ)*(1082:ℝ):=by norm_num
    rw [Ya,Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    have hs:=Zj (-12) (11) (2) (((4428675:ℝ)/4096)) (by norm_num)
    have hr:=(Zi (r:=(1082:ℝ)) (s:=((4428675:ℝ)/4096)) (by norm_num) (by norm_num)).2
    norm_num only [Nat.cast_ofNat]; linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hP2:1/(8*Real.pi) ≤ ((39789:ℝ)/1000000):=by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1]
  have hP1:(((3611:ℝ)/1000) - ((8439:ℝ)/2000))/(2*Real.pi) - 0.208 ≤ (-(60969:ℝ)/200000):=by
    have h1:(((3611:ℝ)/1000) - ((8439:ℝ)/2000))/(2*Real.pi) ≤ (((3611:ℝ)/1000) - ((8439:ℝ)/2000))/(2*(3.141593:ℝ)):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  have hP0:(((10549:ℝ)/2500)^2/2 - ((3611:ℝ)/1000)*((8439:ℝ)/2000))/Real.pi + 0.416*((10549:ℝ)/2500) + 1.922*((3611:ℝ)/1000) + 11.232 ≤ ((1791149:ℝ)/100000):=by
    have h1:(((10549:ℝ)/2500)^2/2 - ((3611:ℝ)/1000)*((8439:ℝ)/2000))/Real.pi ≤ (((10549:ℝ)/2500)^2/2 - ((3611:ℝ)/1000)*((8439:ℝ)/2000))/(3.141593:ℝ):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  exact Q2 (d:=37) (a:=a) (X:=1082000000000) (c:=136) (L_avg:=((3611:ℝ)/1000))
    (A2:=((199:ℝ)/5000)) (A1:=(-(29643:ℝ)/100000)) (A0:=((211981:ℝ)/10000))
    (u_hi:=((277099:ℝ)/10000)) (s_lo:=1040192)
    (by decide) (by decide) ha (by decide) (by norm_num) (by norm_num) (by norm_num) Z7
    (by norm_num) (by norm_num) hu_hi (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun u h1 h2 => by nlinarith [sq_nonneg u])
    (by norm_num)
    (QS (ex0:=((357:ℝ)/10000000)) (ex1:=((23:ℝ)/2000000))
      hφ (by norm_num) (by norm_num) (by norm_num) (by norm_num) hbeta (by norm_num) (by norm_num)
      hld (by norm_num) hP2 hP1 hP0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun u hu => by nlinarith [sq_nonneg u])) n hn
theorem tail_39 (a n:ℕ) (ha:a.Coprime 39) (hn:Xcut64 39 ≤ n) :
    |∑ k ∈ Finset.range (n+1) with k % 39 = a % 39, ArithmeticFunction.vonMangoldt k -
      (n:ℝ)/((39:ℕ).totient:ℝ)| ≤ (n:ℝ)/(862*Real.log (n:ℝ)) := by
  have h2:=Y3; have h3:=Y8; have h5:=Y5; have hpi:=QN
  have hφN:Nat.totient 39 = 24:=by decide
  have hφ:((39:ℕ).totient:ℝ) = 24:=by rw [hφN]; norm_num
  have Z7:(∑ χ:DirichletCharacter ℂ 39,Real.log (χ.conductor:ℝ)) ≤ (((39:ℕ).totient:ℝ) - 1)*((30267:ℝ)/10000):=by
    have hl_dvd:∀ pm ∈ ([(3,13),(13,3)]:List (ℕ × ℕ)),0 < pm.2 ∧ pm.2 ∣ 39:=by
      intro pm hpm; simp only [List.mem_cons,List.not_mem_nil,or_false] at hpm
      rcases hpm with rfl | rfl <;> decide
    have hlog:∀ q:ℕ,0 < q → q ∣ 39 → Real.log (q:ℝ) = (([(3,13),(13,3)]:List (ℕ × ℕ)).map (fun pm =>if ¬ q ∣ pm.2 then Real.log (pm.1:ℝ) else 0)).sum:=by
      intro q hq0 hqd
      have hq_le:q ≤ 39:=Nat.le_of_dvd (by decide) hqd
      have hcases:q = 1 ∨ q = 3 ∨ q = 13 ∨ q = 39:=by
        have:∀ k ∈ Finset.Icc 1 39,k ∣ 39 → k = 1 ∨ k = 3 ∨ k = 13 ∨ k = 39:=by decide
        exact this q (Finset.mem_Icc.mpr ⟨hq0,hq_le⟩) hqd
      rcases hcases with rfl | rfl | rfl | rfl
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        have hfac:(39:ℝ) = (3:ℝ)*(13:ℝ):=by norm_num
        norm_num; rw [hfac]
        repeat rw [Real.log_mul (by positivity) (by positivity)]
    have ZM:=Q1 (d:=39) [(3,13),(13,3)] hl_dvd hlog
    rw [ZM,hφ]
    have htot3:Nat.totient 3 = 2:=by decide
    have htot13:Nat.totient 13 = 12:=by decide
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,hφN,htot3,htot13]
    have hp3:=plog_3; have hp13:=plog_13
    norm_num; linarith only [hp3,hp13]
  have hbeta:((2336:ℝ)/625) ≤ Real.log ((84:ℝ)/2) ∧ Real.log ((84:ℝ)/2) ≤ ((37377:ℝ)/10000):=by
    rw [show (84:ℝ)/2 = (42:ℝ) by norm_num]
    have hs:=Zj (2) (8) (-4) (((26244:ℝ)/625)) (by norm_num)
    have hr:=Zi (r:=(42:ℝ)) (s:=((26244:ℝ)/625)) (by norm_num) (by norm_num)
    constructor <;> linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr.1,hr.2]
  have hld:Real.log (39:ℝ) ≤ ((9159:ℝ)/2500):=by
    have hs:=Zj (11) (-8) (3) (((256000:ℝ)/6561)) (by norm_num)
    have hr:=(Zi (r:=(39:ℝ)) (s:=((256000:ℝ)/6561)) (by norm_num) (by norm_num)).2
    linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hu_hi:Real.log ((995000000000:ℕ):ℝ) ≤ ((276261:ℝ)/10000):=by
    have Ya:((995000000000:ℕ):ℝ) = (2:ℝ)^(9:ℕ)*(5:ℝ)^(9:ℕ)*(995:ℝ):=by norm_num
    rw [Ya,Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    have hs:=Zj (9) (5) (-3) (((124416:ℝ)/125)) (by norm_num)
    have hr:=(Zi (r:=(995:ℝ)) (s:=((124416:ℝ)/125)) (by norm_num) (by norm_num)).2
    norm_num only [Nat.cast_ofNat]; linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hP2:1/(8*Real.pi) ≤ ((39789:ℝ)/1000000):=by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1]
  have hP1:(((30267:ℝ)/10000) - ((2336:ℝ)/625))/(2*Real.pi) - 0.208 ≤ (-(321143:ℝ)/1000000):=by
    have h1:(((30267:ℝ)/10000) - ((2336:ℝ)/625))/(2*Real.pi) ≤ (((30267:ℝ)/10000) - ((2336:ℝ)/625))/(2*(3.141593:ℝ)):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  have hP0:(((37377:ℝ)/10000)^2/2 - ((30267:ℝ)/10000)*((2336:ℝ)/625))/Real.pi + 0.416*((37377:ℝ)/10000) + 1.922*((30267:ℝ)/10000) + 11.232 ≤ ((68907:ℝ)/4000):=by
    have h1:(((37377:ℝ)/10000)^2/2 - ((30267:ℝ)/10000)*((2336:ℝ)/625))/Real.pi ≤ (((37377:ℝ)/10000)^2/2 - ((30267:ℝ)/10000)*((2336:ℝ)/625))/(3.141593:ℝ):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  exact Q2 (d:=39) (a:=a) (X:=995000000000) (c:=84) (L_avg:=((30267:ℝ)/10000))
    (A2:=((199:ℝ)/5000)) (A1:=(-(15391:ℝ)/50000)) (A0:=((4003:ℝ)/200))
    (u_hi:=((276261:ℝ)/10000)) (s_lo:=997496)
    (by decide) (by decide) ha (by decide) (by norm_num) (by norm_num) (by norm_num) Z7
    (by norm_num) (by norm_num) hu_hi (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun u h1 h2 => by nlinarith [sq_nonneg u])
    (by norm_num)
    (QS (ex0:=((331:ℝ)/10000000)) (ex1:=((23:ℝ)/2000000))
      hφ (by norm_num) (by norm_num) (by norm_num) (by norm_num) hbeta (by norm_num) (by norm_num)
      hld (by norm_num) hP2 hP1 hP0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun u hu => by nlinarith [sq_nonneg u])) n hn
theorem tail_40 (a n:ℕ) (ha:a.Coprime 40) (hn:Xcut64 40 ≤ n) :
    |∑ k ∈ Finset.range (n+1) with k % 40 = a % 40, ArithmeticFunction.vonMangoldt k -
      (n:ℝ)/((40:ℕ).totient:ℝ)| ≤ (n:ℝ)/(862*Real.log (n:ℝ)) := by
  have h2:=Y3; have h3:=Y8; have h5:=Y5; have hpi:=QN
  have hφN:Nat.totient 40 = 16:=by decide
  have hφ:((40:ℕ).totient:ℝ) = 16:=by rw [hφN]; norm_num
  have Z7:(∑ χ:DirichletCharacter ℂ 40,Real.log (χ.conductor:ℝ)) ≤ (((40:ℕ).totient:ℝ) - 1)*((27663:ℝ)/10000):=by
    have hl_dvd:∀ pm ∈ ([(2,20),(2,10),(2,5),(5,8)]:List (ℕ × ℕ)),0 < pm.2 ∧ pm.2 ∣ 40:=by
      intro pm hpm; simp only [List.mem_cons,List.not_mem_nil,or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl <;> decide
    have hlog:∀ q:ℕ,0 < q → q ∣ 40 → Real.log (q:ℝ) = (([(2,20),(2,10),(2,5),(5,8)]:List (ℕ × ℕ)).map (fun pm =>if ¬ q ∣ pm.2 then Real.log (pm.1:ℝ) else 0)).sum:=by
      intro q hq0 hqd
      have hq_le:q ≤ 40:=Nat.le_of_dvd (by decide) hqd
      have hcases:q = 1 ∨ q = 2 ∨ q = 4 ∨ q = 5 ∨ q = 8 ∨ q = 10 ∨ q = 20 ∨ q = 40:=by
        have:∀ k ∈ Finset.Icc 1 40,k ∣ 40 → k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 5 ∨ k = 8 ∨ k = 10 ∨ k = 20 ∨ k = 40:=by decide
        exact this q (Finset.mem_Icc.mpr ⟨hq0,hq_le⟩) hqd
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        have hfac:(4:ℝ) = (2:ℝ)*(2:ℝ):=by norm_num
        norm_num; rw [hfac]
        repeat rw [Real.log_mul (by positivity) (by positivity)]
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        have hfac:(8:ℝ) = (2:ℝ)*(2:ℝ)*(2:ℝ):=by norm_num
        norm_num; rw [hfac]
        repeat rw [Real.log_mul (by positivity) (by positivity)]
        ring
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        have hfac:(10:ℝ) = (2:ℝ)*(5:ℝ):=by norm_num
        norm_num; rw [hfac]
        repeat rw [Real.log_mul (by positivity) (by positivity)]
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        have hfac:(20:ℝ) = (2:ℝ)*(2:ℝ)*(5:ℝ):=by norm_num
        norm_num; rw [hfac]
        repeat rw [Real.log_mul (by positivity) (by positivity)]
        ring
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        have hfac:(40:ℝ) = (2:ℝ)*(2:ℝ)*(2:ℝ)*(5:ℝ):=by norm_num
        norm_num; rw [hfac]
        repeat rw [Real.log_mul (by positivity) (by positivity)]
        ring
    have ZM:=Q1 (d:=40) [(2,20),(2,10),(2,5),(5,8)] hl_dvd hlog
    rw [ZM,hφ]
    have htot5:Nat.totient 5 = 4:=by decide
    have htot8:Nat.totient 8 = 4:=by decide
    have htot10:Nat.totient 10 = 4:=by decide
    have htot20:Nat.totient 20 = 8:=by decide
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,hφN,htot5,htot8,htot10,htot20]
    have hp2:=plog_2; have hp5:=plog_5
    norm_num; linarith only [hp2,hp5]
  have hbeta:((16661:ℝ)/5000) ≤ Real.log ((56:ℝ)/2) ∧ Real.log ((56:ℝ)/2) ≤ ((33323:ℝ)/10000):=by
    rw [show (56:ℝ)/2 = (28:ℝ) by norm_num]
    have hs:=Zj (3) (7) (-4) (((17496:ℝ)/625)) (by norm_num)
    have hr:=Zi (r:=(28:ℝ)) (s:=((17496:ℝ)/625)) (by norm_num) (by norm_num)
    constructor <;> linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr.1,hr.2]
  have hld:Real.log (40:ℝ) ≤ ((36889:ℝ)/10000):=by
    have hs:=Zj (3) (0) (1) (((40:ℝ)/1)) (by norm_num)
    have hr:=(Zi (r:=(40:ℝ)) (s:=((40:ℝ)/1)) (by norm_num) (by norm_num)).2
    linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hu_hi:Real.log ((995000000000:ℕ):ℝ) ≤ ((276261:ℝ)/10000):=by
    have Ya:((995000000000:ℕ):ℝ) = (2:ℝ)^(9:ℕ)*(5:ℝ)^(9:ℕ)*(995:ℝ):=by norm_num
    rw [Ya,Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    have hs:=Zj (9) (5) (-3) (((124416:ℝ)/125)) (by norm_num)
    have hr:=(Zi (r:=(995:ℝ)) (s:=((124416:ℝ)/125)) (by norm_num) (by norm_num)).2
    norm_num only [Nat.cast_ofNat]; linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hP2:1/(8*Real.pi) ≤ ((39789:ℝ)/1000000):=by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1]
  have hP1:(((27663:ℝ)/10000) - ((16661:ℝ)/5000))/(2*Real.pi) - 0.208 ≤ (-(59613:ℝ)/200000):=by
    have h1:(((27663:ℝ)/10000) - ((16661:ℝ)/5000))/(2*Real.pi) ≤ (((27663:ℝ)/10000) - ((16661:ℝ)/5000))/(2*(3.141593:ℝ)):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  have hP0:(((33323:ℝ)/10000)^2/2 - ((27663:ℝ)/10000)*((16661:ℝ)/5000))/Real.pi + 0.416*((33323:ℝ)/10000) + 1.922*((27663:ℝ)/10000) + 11.232 ≤ ((1676823:ℝ)/100000):=by
    have h1:(((33323:ℝ)/10000)^2/2 - ((27663:ℝ)/10000)*((16661:ℝ)/5000))/Real.pi ≤ (((33323:ℝ)/10000)^2/2 - ((27663:ℝ)/10000)*((16661:ℝ)/5000))/(3.141593:ℝ):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  exact Q2 (d:=40) (a:=a) (X:=995000000000) (c:=56) (L_avg:=((27663:ℝ)/10000))
    (A2:=((199:ℝ)/5000)) (A1:=(-(6987:ℝ)/25000)) (A0:=((192261:ℝ)/10000))
    (u_hi:=((276261:ℝ)/10000)) (s_lo:=997496)
    (by decide) (by decide) ha (by decide) (by norm_num) (by norm_num) (by norm_num) Z7
    (by norm_num) (by norm_num) hu_hi (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun u h1 h2 => by nlinarith [sq_nonneg u])
    (by norm_num)
    (QS (ex0:=((1:ℝ)/31250)) (ex1:=((29:ℝ)/2500000))
      hφ (by norm_num) (by norm_num) (by norm_num) (by norm_num) hbeta (by norm_num) (by norm_num)
      hld (by norm_num) hP2 hP1 hP0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun u hu => by nlinarith [sq_nonneg u])) n hn
theorem tail_41 (a n:ℕ) (ha:a.Coprime 41) (hn:Xcut64 41 ≤ n) :
    |∑ k ∈ Finset.range (n+1) with k % 41 = a % 41, ArithmeticFunction.vonMangoldt k -
      (n:ℝ)/((41:ℕ).totient:ℝ)| ≤ (n:ℝ)/(862*Real.log (n:ℝ)) := by
  have h2:=Y3; have h3:=Y8; have h5:=Y5; have hpi:=QN
  have hφN:Nat.totient 41 = 40:=by decide
  have hφ:((41:ℕ).totient:ℝ) = 40:=by rw [hφN]; norm_num
  have Z7:(∑ χ:DirichletCharacter ℂ 41,Real.log (χ.conductor:ℝ)) ≤ (((41:ℕ).totient:ℝ) - 1)*((2321:ℝ)/625):=by
    have hl_dvd:∀ pm ∈ ([(41,1)]:List (ℕ × ℕ)),0 < pm.2 ∧ pm.2 ∣ 41:=by
      intro pm hpm; simp only [List.mem_cons,List.not_mem_nil,or_false] at hpm
      rcases hpm with rfl; decide
    have hlog:∀ q:ℕ,0 < q → q ∣ 41 → Real.log (q:ℝ) = (([(41,1)]:List (ℕ × ℕ)).map (fun pm =>if ¬ q ∣ pm.2 then Real.log (pm.1:ℝ) else 0)).sum:=by
      intro q hq0 hqd
      have hq_le:q ≤ 41:=Nat.le_of_dvd (by decide) hqd
      have hcases:q = 1 ∨ q = 41:=by
        have:∀ k ∈ Finset.Icc 1 41,k ∣ 41 → k = 1 ∨ k = 41:=by decide
        exact this q (Finset.mem_Icc.mpr ⟨hq0,hq_le⟩) hqd
      rcases hcases with rfl | rfl
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
    have ZM:=Q1 (d:=41) [(41,1)] hl_dvd hlog
    rw [ZM,hφ]
    have htot1:Nat.totient 1 = 1:=by decide
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,hφN,htot1]
    have hp41:=plog_41
    norm_num; linarith only [hp41]
  have hbeta:((43307:ℝ)/10000) ≤ Real.log ((152:ℝ)/2) ∧ Real.log ((152:ℝ)/2) ≤ ((10827:ℝ)/2500):=by
    rw [show (152:ℝ)/2 = (76:ℝ) by norm_num]
    have hs:=Zj (-4) (5) (1) (((1215:ℝ)/16)) (by norm_num)
    have hr:=Zi (r:=(76:ℝ)) (s:=((1215:ℝ)/16)) (by norm_num) (by norm_num)
    constructor <;> linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr.1,hr.2]
  have hld:Real.log (41:ℝ) ≤ ((2321:ℝ)/625):=by
    have hs:=Zj (-5) (8) (-1) (((6561:ℝ)/160)) (by norm_num)
    have hr:=(Zi (r:=(41:ℝ)) (s:=((6561:ℝ)/160)) (by norm_num) (by norm_num)).2
    linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hu_hi:Real.log ((1090000000000:ℕ):ℝ) ≤ ((69293:ℝ)/2500):=by
    have Ya:((1090000000000:ℕ):ℝ) = (2:ℝ)^(9:ℕ)*(5:ℝ)^(9:ℕ)*(1090:ℝ):=by norm_num
    rw [Ya,Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    have hs:=Zj (5) (12) (-6) (((17006112:ℝ)/15625)) (by norm_num)
    have hr:=(Zi (r:=(1090:ℝ)) (s:=((17006112:ℝ)/15625)) (by norm_num) (by norm_num)).2
    norm_num only [Nat.cast_ofNat]; linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hP2:1/(8*Real.pi) ≤ ((39789:ℝ)/1000000):=by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1]
  have hP1:(((2321:ℝ)/625) - ((43307:ℝ)/10000))/(2*Real.pi) - 0.208 ≤ (-(153107:ℝ)/500000):=by
    have h1:(((2321:ℝ)/625) - ((43307:ℝ)/10000))/(2*Real.pi) ≤ (((2321:ℝ)/625) - ((43307:ℝ)/10000))/(2*(3.141593:ℝ)):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  have hP0:(((10827:ℝ)/2500)^2/2 - ((2321:ℝ)/625)*((43307:ℝ)/10000))/Real.pi + 0.416*((10827:ℝ)/2500) + 1.922*((2321:ℝ)/625) + 11.232 ≤ ((1803703:ℝ)/100000):=by
    have h1:(((10827:ℝ)/2500)^2/2 - ((2321:ℝ)/625)*((43307:ℝ)/10000))/Real.pi ≤ (((10827:ℝ)/2500)^2/2 - ((2321:ℝ)/625)*((43307:ℝ)/10000))/(3.141593:ℝ):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  exact Q2 (d:=41) (a:=a) (X:=1090000000000) (c:=152) (L_avg:=((2321:ℝ)/625))
    (A2:=((199:ℝ)/5000)) (A1:=(-(29861:ℝ)/100000)) (A0:=((106963:ℝ)/5000))
    (u_hi:=((69293:ℝ)/2500)) (s_lo:=1044030)
    (by decide) (by decide) ha (by decide) (by norm_num) (by norm_num) (by norm_num) Z7
    (by norm_num) (by norm_num) hu_hi (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun u h1 h2 => by nlinarith [sq_nonneg u])
    (by norm_num)
    (QS (ex0:=((361:ℝ)/10000000)) (ex1:=((29:ℝ)/2500000))
      hφ (by norm_num) (by norm_num) (by norm_num) (by norm_num) hbeta (by norm_num) (by norm_num)
      hld (by norm_num) hP2 hP1 hP0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun u hu => by nlinarith [sq_nonneg u])) n hn
theorem tail_43 (a n:ℕ) (ha:a.Coprime 43) (hn:Xcut64 43 ≤ n) :
    |∑ k ∈ Finset.range (n+1) with k % 43 = a % 43, ArithmeticFunction.vonMangoldt k -
      (n:ℝ)/((43:ℕ).totient:ℝ)| ≤ (n:ℝ)/(862*Real.log (n:ℝ)) := by
  have h2:=Y3; have h3:=Y8; have h5:=Y5; have hpi:=QN
  have hφN:Nat.totient 43 = 42:=by decide
  have hφ:((43:ℕ).totient:ℝ) = 42:=by rw [hφN]; norm_num
  have Z7:(∑ χ:DirichletCharacter ℂ 43,Real.log (χ.conductor:ℝ)) ≤ (((43:ℕ).totient:ℝ) - 1)*((37613:ℝ)/10000):=by
    have hl_dvd:∀ pm ∈ ([(43,1)]:List (ℕ × ℕ)),0 < pm.2 ∧ pm.2 ∣ 43:=by
      intro pm hpm; simp only [List.mem_cons,List.not_mem_nil,or_false] at hpm
      rcases hpm with rfl; decide
    have hlog:∀ q:ℕ,0 < q → q ∣ 43 → Real.log (q:ℝ) = (([(43,1)]:List (ℕ × ℕ)).map (fun pm =>if ¬ q ∣ pm.2 then Real.log (pm.1:ℝ) else 0)).sum:=by
      intro q hq0 hqd
      have hq_le:q ≤ 43:=Nat.le_of_dvd (by decide) hqd
      have hcases:q = 1 ∨ q = 43:=by
        have:∀ k ∈ Finset.Icc 1 43,k ∣ 43 → k = 1 ∨ k = 43:=by decide
        exact this q (Finset.mem_Icc.mpr ⟨hq0,hq_le⟩) hqd
      rcases hcases with rfl | rfl
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
    have ZM:=Q1 (d:=43) [(43,1)] hl_dvd hlog
    rw [ZM,hφ]
    have htot1:Nat.totient 1 = 1:=by decide
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,hφN,htot1]
    have hp43:=plog_43
    norm_num; linarith only [hp43]
  have hbeta:((538:ℝ)/125) ≤ Real.log ((148:ℝ)/2) ∧ Real.log ((148:ℝ)/2) ≤ ((43041:ℝ)/10000):=by
    rw [show (148:ℝ)/2 = (74:ℝ) by norm_num]
    have hs:=Zj (19) (-11) (2) (((13107200:ℝ)/177147)) (by norm_num)
    have hr:=Zi (r:=(74:ℝ)) (s:=((13107200:ℝ)/177147)) (by norm_num) (by norm_num)
    constructor <;> linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr.1,hr.2]
  have hld:Real.log (43:ℝ) ≤ ((37613:ℝ)/10000):=by
    have hs:=Zj (9) (8) (-7) (((3359232:ℝ)/78125)) (by norm_num)
    have hr:=(Zi (r:=(43:ℝ)) (s:=((3359232:ℝ)/78125)) (by norm_num) (by norm_num)).2
    linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hu_hi:Real.log ((1094000000000:ℕ):ℝ) ≤ ((277209:ℝ)/10000):=by
    have Ya:((1094000000000:ℕ):ℝ) = (2:ℝ)^(9:ℕ)*(5:ℝ)^(9:ℕ)*(1094:ℝ):=by norm_num
    rw [Ya,Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    have hs:=Zj (-1) (7) (0) (((2187:ℝ)/2)) (by norm_num)
    have hr:=(Zi (r:=(1094:ℝ)) (s:=((2187:ℝ)/2)) (by norm_num) (by norm_num)).2
    norm_num only [Nat.cast_ofNat]; linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hP2:1/(8*Real.pi) ≤ ((39789:ℝ)/1000000):=by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1]
  have hP1:(((37613:ℝ)/10000) - ((538:ℝ)/125))/(2*Real.pi) - 0.208 ≤ (-(294373:ℝ)/1000000):=by
    have h1:(((37613:ℝ)/10000) - ((538:ℝ)/125))/(2*Real.pi) ≤ (((37613:ℝ)/10000) - ((538:ℝ)/125))/(2*(3.141593:ℝ)):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  have hP0:(((43041:ℝ)/10000)^2/2 - ((37613:ℝ)/10000)*((538:ℝ)/125))/Real.pi + 0.416*((43041:ℝ)/10000) + 1.922*((37613:ℝ)/10000) + 11.232 ≤ ((225589:ℝ)/12500):=by
    have h1:(((43041:ℝ)/10000)^2/2 - ((37613:ℝ)/10000)*((538:ℝ)/125))/Real.pi ≤ (((43041:ℝ)/10000)^2/2 - ((37613:ℝ)/10000)*((538:ℝ)/125))/(3.141593:ℝ):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  exact Q2 (d:=43) (a:=a) (X:=1094000000000) (c:=148) (L_avg:=((37613:ℝ)/10000))
    (A2:=((199:ℝ)/5000)) (A1:=(-(28741:ℝ)/100000)) (A0:=((52869:ℝ)/2500))
    (u_hi:=((277209:ℝ)/10000)) (s_lo:=1045944)
    (by decide) (by decide) ha (by decide) (by norm_num) (by norm_num) (by norm_num) Z7
    (by norm_num) (by norm_num) hu_hi (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun u h1 h2 => by nlinarith [sq_nonneg u])
    (by norm_num)
    (QS (ex0:=((91:ℝ)/2500000)) (ex1:=((117:ℝ)/10000000))
      hφ (by norm_num) (by norm_num) (by norm_num) (by norm_num) hbeta (by norm_num) (by norm_num)
      hld (by norm_num) hP2 hP1 hP0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun u hu => by nlinarith [sq_nonneg u])) n hn
theorem tail_44 (a n:ℕ) (ha:a.Coprime 44) (hn:Xcut64 44 ≤ n) :
    |∑ k ∈ Finset.range (n+1) with k % 44 = a % 44, ArithmeticFunction.vonMangoldt k -
      (n:ℝ)/((44:ℕ).totient:ℝ)| ≤ (n:ℝ)/(862*Real.log (n:ℝ)) := by
  have h2:=Y3; have h3:=Y8; have h5:=Y5; have hpi:=QN
  have hφN:Nat.totient 44 = 20:=by decide
  have hφ:((44:ℕ).totient:ℝ) = 20:=by rw [hφN]; norm_num
  have Z7:(∑ χ:DirichletCharacter ℂ 44,Real.log (χ.conductor:ℝ)) ≤ (((44:ℕ).totient:ℝ) - 1)*((15007:ℝ)/5000):=by
    have hl_dvd:∀ pm ∈ ([(2,22),(2,11),(11,4)]:List (ℕ × ℕ)),0 < pm.2 ∧ pm.2 ∣ 44:=by
      intro pm hpm; simp only [List.mem_cons,List.not_mem_nil,or_false] at hpm
      rcases hpm with rfl | rfl | rfl <;> decide
    have hlog:∀ q:ℕ,0 < q → q ∣ 44 → Real.log (q:ℝ) = (([(2,22),(2,11),(11,4)]:List (ℕ × ℕ)).map (fun pm =>if ¬ q ∣ pm.2 then Real.log (pm.1:ℝ) else 0)).sum:=by
      intro q hq0 hqd
      have hq_le:q ≤ 44:=Nat.le_of_dvd (by decide) hqd
      have hcases:q = 1 ∨ q = 2 ∨ q = 4 ∨ q = 11 ∨ q = 22 ∨ q = 44:=by
        have:∀ k ∈ Finset.Icc 1 44,k ∣ 44 → k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 11 ∨ k = 22 ∨ k = 44:=by decide
        exact this q (Finset.mem_Icc.mpr ⟨hq0,hq_le⟩) hqd
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        have hfac:(4:ℝ) = (2:ℝ)*(2:ℝ):=by norm_num
        norm_num; rw [hfac]
        repeat rw [Real.log_mul (by positivity) (by positivity)]
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        have hfac:(22:ℝ) = (2:ℝ)*(11:ℝ):=by norm_num
        norm_num; rw [hfac]
        repeat rw [Real.log_mul (by positivity) (by positivity)]
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        have hfac:(44:ℝ) = (2:ℝ)*(2:ℝ)*(11:ℝ):=by norm_num
        norm_num; rw [hfac]
        repeat rw [Real.log_mul (by positivity) (by positivity)]
        ring
    have ZM:=Q1 (d:=44) [(2,22),(2,11),(11,4)] hl_dvd hlog
    rw [ZM,hφ]
    have htot4:Nat.totient 4 = 2:=by decide
    have htot11:Nat.totient 11 = 10:=by decide
    have htot22:Nat.totient 22 = 10:=by decide
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,hφN,htot4,htot11,htot22]
    have hp2:=plog_2; have hp11:=plog_11
    norm_num; linarith only [hp2,hp11]
  have hbeta:((35553:ℝ)/10000) ≤ Real.log ((70:ℝ)/2) ∧ Real.log ((70:ℝ)/2) ≤ ((17777:ℝ)/5000):=by
    rw [show (70:ℝ)/2 = (35:ℝ) by norm_num]
    have hs:=Zj (1) (7) (-3) (((4374:ℝ)/125)) (by norm_num)
    have hr:=Zi (r:=(35:ℝ)) (s:=((4374:ℝ)/125)) (by norm_num) (by norm_num)
    constructor <;> linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr.1,hr.2]
  have hld:Real.log (44:ℝ) ≤ ((18921:ℝ)/5000):=by
    have hs:=Zj (-22) (10) (5) (((184528125:ℝ)/4194304)) (by norm_num)
    have hr:=(Zi (r:=(44:ℝ)) (s:=((184528125:ℝ)/4194304)) (by norm_num) (by norm_num)).2
    linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hu_hi:Real.log ((1022000000000:ℕ):ℝ) ≤ ((17283:ℝ)/625):=by
    have Ya:((1022000000000:ℕ):ℝ) = (2:ℝ)^(9:ℕ)*(5:ℝ)^(9:ℕ)*(1022:ℝ):=by norm_num
    rw [Ya,Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    have hs:=Zj (25) (-8) (-1) (((33554432:ℝ)/32805)) (by norm_num)
    have hr:=(Zi (r:=(1022:ℝ)) (s:=((33554432:ℝ)/32805)) (by norm_num) (by norm_num)).2
    norm_num only [Nat.cast_ofNat]; linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hP2:1/(8*Real.pi) ≤ ((39789:ℝ)/1000000):=by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1]
  have hP1:(((15007:ℝ)/5000) - ((35553:ℝ)/10000))/(2*Real.pi) - 0.208 ≤ (-(59231:ℝ)/200000):=by
    have h1:(((15007:ℝ)/5000) - ((35553:ℝ)/10000))/(2*Real.pi) ≤ (((15007:ℝ)/5000) - ((35553:ℝ)/10000))/(2*(3.141593:ℝ)):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  have hP0:(((17777:ℝ)/5000)^2/2 - ((15007:ℝ)/5000)*((35553:ℝ)/10000))/Real.pi + 0.416*((17777:ℝ)/5000) + 1.922*((15007:ℝ)/5000) + 11.232 ≤ ((341899:ℝ)/20000):=by
    have h1:(((17777:ℝ)/5000)^2/2 - ((15007:ℝ)/5000)*((35553:ℝ)/10000))/Real.pi ≤ (((17777:ℝ)/5000)^2/2 - ((15007:ℝ)/5000)*((35553:ℝ)/10000))/(3.141593:ℝ):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  exact Q2 (d:=44) (a:=a) (X:=1022000000000) (c:=70) (L_avg:=((15007:ℝ)/5000))
    (A2:=((199:ℝ)/5000)) (A1:=(-(28139:ℝ)/100000)) (A0:=((98731:ℝ)/5000))
    (u_hi:=((17283:ℝ)/625)) (s_lo:=1010940)
    (by decide) (by decide) ha (by decide) (by norm_num) (by norm_num) (by norm_num) Z7
    (by norm_num) (by norm_num) hu_hi (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun u h1 h2 => by nlinarith [sq_nonneg u])
    (by norm_num)
    (QS (ex0:=((33:ℝ)/1000000)) (ex1:=((117:ℝ)/10000000))
      hφ (by norm_num) (by norm_num) (by norm_num) (by norm_num) hbeta (by norm_num) (by norm_num)
      hld (by norm_num) hP2 hP1 hP0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun u hu => by nlinarith [sq_nonneg u])) n hn
theorem tail_45 (a n:ℕ) (ha:a.Coprime 45) (hn:Xcut64 45 ≤ n) :
    |∑ k ∈ Finset.range (n+1) with k % 45 = a % 45, ArithmeticFunction.vonMangoldt k -
      (n:ℝ)/((45:ℕ).totient:ℝ)| ≤ (n:ℝ)/(862*Real.log (n:ℝ)) := by
  have h2:=Y3; have h3:=Y8; have h5:=Y5; have hpi:=QN
  have hφN:Nat.totient 45 = 24:=by decide
  have hφ:((45:ℕ).totient:ℝ) = 24:=by rw [hφN]; norm_num
  have Z7:(∑ χ:DirichletCharacter ℂ 45,Real.log (χ.conductor:ℝ)) ≤ (((45:ℕ).totient:ℝ) - 1)*((1862:ℝ)/625):=by
    have hl_dvd:∀ pm ∈ ([(3,15),(3,5),(5,9)]:List (ℕ × ℕ)),0 < pm.2 ∧ pm.2 ∣ 45:=by
      intro pm hpm; simp only [List.mem_cons,List.not_mem_nil,or_false] at hpm
      rcases hpm with rfl | rfl | rfl <;> decide
    have hlog:∀ q:ℕ,0 < q → q ∣ 45 → Real.log (q:ℝ) = (([(3,15),(3,5),(5,9)]:List (ℕ × ℕ)).map (fun pm =>if ¬ q ∣ pm.2 then Real.log (pm.1:ℝ) else 0)).sum:=by
      intro q hq0 hqd
      have hq_le:q ≤ 45:=Nat.le_of_dvd (by decide) hqd
      have hcases:q = 1 ∨ q = 3 ∨ q = 5 ∨ q = 9 ∨ q = 15 ∨ q = 45:=by
        have:∀ k ∈ Finset.Icc 1 45,k ∣ 45 → k = 1 ∨ k = 3 ∨ k = 5 ∨ k = 9 ∨ k = 15 ∨ k = 45:=by decide
        exact this q (Finset.mem_Icc.mpr ⟨hq0,hq_le⟩) hqd
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        have hfac:(9:ℝ) = (3:ℝ)*(3:ℝ):=by norm_num
        norm_num; rw [hfac]
        repeat rw [Real.log_mul (by positivity) (by positivity)]
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        have hfac:(15:ℝ) = (3:ℝ)*(5:ℝ):=by norm_num
        norm_num; rw [hfac]
        repeat rw [Real.log_mul (by positivity) (by positivity)]
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        have hfac:(45:ℝ) = (3:ℝ)*(3:ℝ)*(5:ℝ):=by norm_num
        norm_num; rw [hfac]
        repeat rw [Real.log_mul (by positivity) (by positivity)]
        ring
    have ZM:=Q1 (d:=45) [(3,15),(3,5),(5,9)] hl_dvd hlog
    rw [ZM,hφ]
    have htot5:Nat.totient 5 = 4:=by decide
    have htot9:Nat.totient 9 = 6:=by decide
    have htot15:Nat.totient 15 = 8:=by decide
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,hφN,htot5,htot9,htot15]
    have hp3:=plog_3; have hp5:=plog_5
    norm_num; linarith only [hp3,hp5]
  have hbeta:((2336:ℝ)/625) ≤ Real.log ((84:ℝ)/2) ∧ Real.log ((84:ℝ)/2) ≤ ((37377:ℝ)/10000):=by
    rw [show (84:ℝ)/2 = (42:ℝ) by norm_num]
    have hs:=Zj (2) (8) (-4) (((26244:ℝ)/625)) (by norm_num)
    have hr:=Zi (r:=(42:ℝ)) (s:=((26244:ℝ)/625)) (by norm_num) (by norm_num)
    constructor <;> linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr.1,hr.2]
  have hld:Real.log (45:ℝ) ≤ ((38067:ℝ)/10000):=by
    have hs:=Zj (0) (2) (1) (((45:ℝ)/1)) (by norm_num)
    have hr:=(Zi (r:=(45:ℝ)) (s:=((45:ℝ)/1)) (by norm_num) (by norm_num)).2
    linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hu_hi:Real.log ((982000000000:ℕ):ℝ) ≤ ((276129:ℝ)/10000):=by
    have Ya:((982000000000:ℕ):ℝ) = (2:ℝ)^(9:ℕ)*(5:ℝ)^(9:ℕ)*(982:ℝ):=by norm_num
    rw [Ya,Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    have hs:=Zj (13) (1) (-2) (((24576:ℝ)/25)) (by norm_num)
    have hr:=(Zi (r:=(982:ℝ)) (s:=((24576:ℝ)/25)) (by norm_num) (by norm_num)).2
    norm_num only [Nat.cast_ofNat]; linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hP2:1/(8*Real.pi) ≤ ((39789:ℝ)/1000000):=by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1]
  have hP1:(((1862:ℝ)/625) - ((2336:ℝ)/625))/(2*Real.pi) - 0.208 ≤ (-(328703:ℝ)/1000000):=by
    have h1:(((1862:ℝ)/625) - ((2336:ℝ)/625))/(2*Real.pi) ≤ (((1862:ℝ)/625) - ((2336:ℝ)/625))/(2*(3.141593:ℝ)):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  have hP0:(((37377:ℝ)/10000)^2/2 - ((1862:ℝ)/625)*((2336:ℝ)/625))/Real.pi + 0.416*((37377:ℝ)/10000) + 1.922*((1862:ℝ)/625) + 11.232 ≤ ((1719197:ℝ)/100000):=by
    have h1:(((37377:ℝ)/10000)^2/2 - ((1862:ℝ)/625)*((2336:ℝ)/625))/Real.pi ≤ (((37377:ℝ)/10000)^2/2 - ((1862:ℝ)/625)*((2336:ℝ)/625))/(3.141593:ℝ):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  exact Q2 (d:=45) (a:=a) (X:=982000000000) (c:=84) (L_avg:=((1862:ℝ)/625))
    (A2:=((199:ℝ)/5000)) (A1:=(-(15753:ℝ)/50000)) (A0:=((199817:ℝ)/10000))
    (u_hi:=((276129:ℝ)/10000)) (s_lo:=990959)
    (by decide) (by decide) ha (by decide) (by norm_num) (by norm_num) (by norm_num) Z7
    (by norm_num) (by norm_num) hu_hi (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun u h1 h2 => by nlinarith [sq_nonneg u])
    (by norm_num)
    (QS (ex0:=((329:ℝ)/10000000)) (ex1:=((59:ℝ)/5000000))
      hφ (by norm_num) (by norm_num) (by norm_num) (by norm_num) hbeta (by norm_num) (by norm_num)
      hld (by norm_num) hP2 hP1 hP0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun u hu => by nlinarith [sq_nonneg u])) n hn
theorem tail_47 (a n:ℕ) (ha:a.Coprime 47) (hn:Xcut64 47 ≤ n) :
    |∑ k ∈ Finset.range (n+1) with k % 47 = a % 47, ArithmeticFunction.vonMangoldt k -
      (n:ℝ)/((47:ℕ).totient:ℝ)| ≤ (n:ℝ)/(862*Real.log (n:ℝ)) := by
  have h2:=Y3; have h3:=Y8; have h5:=Y5; have hpi:=QN
  have hφN:Nat.totient 47 = 46:=by decide
  have hφ:((47:ℕ).totient:ℝ) = 46:=by rw [hφN]; norm_num
  have Z7:(∑ χ:DirichletCharacter ℂ 47,Real.log (χ.conductor:ℝ)) ≤ (((47:ℕ).totient:ℝ) - 1)*((19251:ℝ)/5000):=by
    have hl_dvd:∀ pm ∈ ([(47,1)]:List (ℕ × ℕ)),0 < pm.2 ∧ pm.2 ∣ 47:=by
      intro pm hpm; simp only [List.mem_cons,List.not_mem_nil,or_false] at hpm
      rcases hpm with rfl; decide
    have hlog:∀ q:ℕ,0 < q → q ∣ 47 → Real.log (q:ℝ) = (([(47,1)]:List (ℕ × ℕ)).map (fun pm =>if ¬ q ∣ pm.2 then Real.log (pm.1:ℝ) else 0)).sum:=by
      intro q hq0 hqd
      have hq_le:q ≤ 47:=Nat.le_of_dvd (by decide) hqd
      have hcases:q = 1 ∨ q = 47:=by
        have:∀ k ∈ Finset.Icc 1 47,k ∣ 47 → k = 1 ∨ k = 47:=by decide
        exact this q (Finset.mem_Icc.mpr ⟨hq0,hq_le⟩) hqd
      rcases hcases with rfl | rfl
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
    have ZM:=Q1 (d:=47) [(47,1)] hl_dvd hlog
    rw [ZM,hφ]
    have htot1:Nat.totient 1 = 1:=by decide
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,hφN,htot1]
    have hp47:=plog_47
    norm_num; linarith only [hp47]
  have hbeta:((44659:ℝ)/10000) ≤ Real.log ((174:ℝ)/2) ∧ Real.log ((174:ℝ)/2) ≤ ((2233:ℝ)/500):=by
    rw [show (174:ℝ)/2 = (87:ℝ) by norm_num]
    have hs:=Zj (21) (4) (-9) (((169869312:ℝ)/1953125)) (by norm_num)
    have hr:=Zi (r:=(87:ℝ)) (s:=((169869312:ℝ)/1953125)) (by norm_num) (by norm_num)
    constructor <;> linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr.1,hr.2]
  have hld:Real.log (47:ℝ) ≤ ((19251:ℝ)/5000):=by
    have hs:=Zj (6) (-12) (8) (((25000000:ℝ)/531441)) (by norm_num)
    have hr:=(Zi (r:=(47:ℝ)) (s:=((25000000:ℝ)/531441)) (by norm_num) (by norm_num)).2
    linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hu_hi:Real.log ((1100000000000:ℕ):ℝ) ≤ ((17329:ℝ)/625):=by
    have Ya:((1100000000000:ℕ):ℝ) = (2:ℝ)^(9:ℕ)*(5:ℝ)^(9:ℕ)*(1100:ℝ):=by norm_num
    rw [Ya,Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    have hs:=Zj (-22) (10) (7) (((4613203125:ℝ)/4194304)) (by norm_num)
    have hr:=(Zi (r:=(1100:ℝ)) (s:=((4613203125:ℝ)/4194304)) (by norm_num) (by norm_num)).2
    norm_num only [Nat.cast_ofNat]; linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hP2:1/(8*Real.pi) ≤ ((39789:ℝ)/1000000):=by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1]
  have hP1:(((19251:ℝ)/5000) - ((44659:ℝ)/10000))/(2*Real.pi) - 0.208 ≤ (-(305991:ℝ)/1000000):=by
    have h1:(((19251:ℝ)/5000) - ((44659:ℝ)/10000))/(2*Real.pi) ≤ (((19251:ℝ)/5000) - ((44659:ℝ)/10000))/(2*(3.141593:ℝ)):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  have hP0:(((2233:ℝ)/500)^2/2 - ((19251:ℝ)/5000)*((44659:ℝ)/10000))/Real.pi + 0.416*((2233:ℝ)/500) + 1.922*((19251:ℝ)/5000) + 11.232 ≤ ((181911:ℝ)/10000):=by
    have h1:(((2233:ℝ)/500)^2/2 - ((19251:ℝ)/5000)*((44659:ℝ)/10000))/Real.pi ≤ (((2233:ℝ)/500)^2/2 - ((19251:ℝ)/5000)*((44659:ℝ)/10000))/(3.141593:ℝ):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  exact Q2 (d:=47) (a:=a) (X:=1100000000000) (c:=174) (L_avg:=((19251:ℝ)/5000))
    (A2:=((199:ℝ)/5000)) (A1:=(-(29939:ℝ)/100000)) (A0:=((26981:ℝ)/1250))
    (u_hi:=((17329:ℝ)/625)) (s_lo:=1048808)
    (by decide) (by decide) ha (by decide) (by norm_num) (by norm_num) (by norm_num) Z7
    (by norm_num) (by norm_num) hu_hi (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun u h1 h2 => by nlinarith [sq_nonneg u])
    (by norm_num)
    (QS (ex0:=((367:ℝ)/10000000)) (ex1:=((119:ℝ)/10000000))
      hφ (by norm_num) (by norm_num) (by norm_num) (by norm_num) hbeta (by norm_num) (by norm_num)
      hld (by norm_num) hP2 hP1 hP0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun u hu => by nlinarith [sq_nonneg u])) n hn
theorem tail_48 (a n:ℕ) (ha:a.Coprime 48) (hn:Xcut64 48 ≤ n) :
    |∑ k ∈ Finset.range (n+1) with k % 48 = a % 48, ArithmeticFunction.vonMangoldt k -
      (n:ℝ)/((48:ℕ).totient:ℝ)| ≤ (n:ℝ)/(862*Real.log (n:ℝ)) := by
  have h2:=Y3; have h3:=Y8; have h5:=Y5; have hpi:=QN
  have hφN:Nat.totient 48 = 16:=by decide
  have hφ:((48:ℕ).totient:ℝ) = 16:=by rw [hφN]; norm_num
  have Z7:(∑ χ:DirichletCharacter ℂ 48,Real.log (χ.conductor:ℝ)) ≤ (((48:ℕ).totient:ℝ) - 1)*((28041:ℝ)/10000):=by
    have hl_dvd:∀ pm ∈ ([(2,24),(2,12),(2,6),(2,3),(3,16)]:List (ℕ × ℕ)),0 < pm.2 ∧ pm.2 ∣ 48:=by
      intro pm hpm; simp only [List.mem_cons,List.not_mem_nil,or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl <;> decide
    have hlog:∀ q:ℕ,0 < q → q ∣ 48 → Real.log (q:ℝ) = (([(2,24),(2,12),(2,6),(2,3),(3,16)]:List (ℕ × ℕ)).map (fun pm =>if ¬ q ∣ pm.2 then Real.log (pm.1:ℝ) else 0)).sum:=by
      intro q hq0 hqd
      have hq_le:q ≤ 48:=Nat.le_of_dvd (by decide) hqd
      have hcases:q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 6 ∨ q = 8 ∨ q = 12 ∨ q = 16 ∨ q = 24 ∨ q = 48:=by
        have:∀ k ∈ Finset.Icc 1 48,k ∣ 48 → k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 6 ∨ k = 8 ∨ k = 12 ∨ k = 16 ∨ k = 24 ∨ k = 48:=by decide
        exact this q (Finset.mem_Icc.mpr ⟨hq0,hq_le⟩) hqd
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        have hfac:(4:ℝ) = (2:ℝ)*(2:ℝ):=by norm_num
        norm_num; rw [hfac]
        repeat rw [Real.log_mul (by positivity) (by positivity)]
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        have hfac:(6:ℝ) = (2:ℝ)*(3:ℝ):=by norm_num
        norm_num; rw [hfac]
        repeat rw [Real.log_mul (by positivity) (by positivity)]
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        have hfac:(8:ℝ) = (2:ℝ)*(2:ℝ)*(2:ℝ):=by norm_num
        norm_num; rw [hfac]
        repeat rw [Real.log_mul (by positivity) (by positivity)]
        ring
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        have hfac:(12:ℝ) = (2:ℝ)*(2:ℝ)*(3:ℝ):=by norm_num
        norm_num; rw [hfac]
        repeat rw [Real.log_mul (by positivity) (by positivity)]
        ring
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        have hfac:(16:ℝ) = (2:ℝ)*(2:ℝ)*(2:ℝ)*(2:ℝ):=by norm_num
        norm_num; rw [hfac]
        repeat rw [Real.log_mul (by positivity) (by positivity)]
        ring
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        have hfac:(24:ℝ) = (2:ℝ)*(2:ℝ)*(2:ℝ)*(3:ℝ):=by norm_num
        norm_num; rw [hfac]
        repeat rw [Real.log_mul (by positivity) (by positivity)]
        ring
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        have hfac:(48:ℝ) = (2:ℝ)*(2:ℝ)*(2:ℝ)*(2:ℝ)*(3:ℝ):=by norm_num
        norm_num; rw [hfac]
        repeat rw [Real.log_mul (by positivity) (by positivity)]
        ring
    have ZM:=Q1 (d:=48) [(2,24),(2,12),(2,6),(2,3),(3,16)] hl_dvd hlog
    rw [ZM,hφ]
    have htot3:Nat.totient 3 = 2:=by decide
    have htot6:Nat.totient 6 = 2:=by decide
    have htot12:Nat.totient 12 = 4:=by decide
    have htot16:Nat.totient 16 = 8:=by decide
    have htot24:Nat.totient 24 = 8:=by decide
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,hφN,htot3,htot6,htot12,htot16,htot24]
    have hp2:=plog_2; have hp3:=plog_3
    norm_num; linarith only [hp2,hp3]
  have hbeta:((16661:ℝ)/5000) ≤ Real.log ((56:ℝ)/2) ∧ Real.log ((56:ℝ)/2) ≤ ((33323:ℝ)/10000):=by
    rw [show (56:ℝ)/2 = (28:ℝ) by norm_num]
    have hs:=Zj (3) (7) (-4) (((17496:ℝ)/625)) (by norm_num)
    have hr:=Zi (r:=(28:ℝ)) (s:=((17496:ℝ)/625)) (by norm_num) (by norm_num)
    constructor <;> linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr.1,hr.2]
  have hld:Real.log (48:ℝ) ≤ ((38713:ℝ)/10000):=by
    have hs:=Zj (4) (1) (0) (((48:ℝ)/1)) (by norm_num)
    have hr:=(Zi (r:=(48:ℝ)) (s:=((48:ℝ)/1)) (by norm_num) (by norm_num)).2
    linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hu_hi:Real.log ((1006000000000:ℕ):ℝ) ≤ ((276371:ℝ)/10000):=by
    have Ya:((1006000000000:ℕ):ℝ) = (2:ℝ)^(9:ℕ)*(5:ℝ)^(9:ℕ)*(1006:ℝ):=by norm_num
    rw [Ya,Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    have hs:=Zj (-18) (3) (10) (((263671875:ℝ)/262144)) (by norm_num)
    have hr:=(Zi (r:=(1006:ℝ)) (s:=((263671875:ℝ)/262144)) (by norm_num) (by norm_num)).2
    norm_num only [Nat.cast_ofNat]; linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hP2:1/(8*Real.pi) ≤ ((39789:ℝ)/1000000):=by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1]
  have hP1:(((28041:ℝ)/10000) - ((16661:ℝ)/5000))/(2*Real.pi) - 0.208 ≤ (-(292049:ℝ)/1000000):=by
    have h1:(((28041:ℝ)/10000) - ((16661:ℝ)/5000))/(2*Real.pi) ≤ (((28041:ℝ)/10000) - ((16661:ℝ)/5000))/(2*(3.141593:ℝ)):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  have hP0:(((33323:ℝ)/10000)^2/2 - ((28041:ℝ)/10000)*((16661:ℝ)/5000))/Real.pi + 0.416*((33323:ℝ)/10000) + 1.922*((28041:ℝ)/10000) + 11.232 ≤ ((840039:ℝ)/50000):=by
    have h1:(((33323:ℝ)/10000)^2/2 - ((28041:ℝ)/10000)*((16661:ℝ)/5000))/Real.pi ≤ (((33323:ℝ)/10000)^2/2 - ((28041:ℝ)/10000)*((16661:ℝ)/5000))/(3.141593:ℝ):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  exact Q2 (d:=48) (a:=a) (X:=1006000000000) (c:=56) (L_avg:=((28041:ℝ)/10000))
    (A2:=((199:ℝ)/5000)) (A1:=(-(3423:ℝ)/12500)) (A0:=((96283:ℝ)/5000))
    (u_hi:=((276371:ℝ)/10000)) (s_lo:=1002995)
    (by decide) (by decide) ha (by decide) (by norm_num) (by norm_num) (by norm_num) Z7
    (by norm_num) (by norm_num) hu_hi (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun u h1 h2 => by nlinarith [sq_nonneg u])
    (by norm_num)
    (QS (ex0:=((161:ℝ)/5000000)) (ex1:=((119:ℝ)/10000000))
      hφ (by norm_num) (by norm_num) (by norm_num) (by norm_num) hbeta (by norm_num) (by norm_num)
      hld (by norm_num) hP2 hP1 hP0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun u hu => by nlinarith [sq_nonneg u])) n hn
theorem tail_49 (a n:ℕ) (ha:a.Coprime 49) (hn:Xcut64 49 ≤ n) :
    |∑ k ∈ Finset.range (n+1) with k % 49 = a % 49, ArithmeticFunction.vonMangoldt k -
      (n:ℝ)/((49:ℕ).totient:ℝ)| ≤ (n:ℝ)/(862*Real.log (n:ℝ)) := by
  have h2:=Y3; have h3:=Y8; have h5:=Y5; have hpi:=QN
  have hφN:Nat.totient 49 = 42:=by decide
  have hφ:((49:ℕ).totient:ℝ) = 42:=by rw [hφN]; norm_num
  have Z7:(∑ χ:DirichletCharacter ℂ 49,Real.log (χ.conductor:ℝ)) ≤ (((49:ℕ).totient:ℝ) - 1)*((18273:ℝ)/5000):=by
    have hl_dvd:∀ pm ∈ ([(7,7),(7,1)]:List (ℕ × ℕ)),0 < pm.2 ∧ pm.2 ∣ 49:=by
      intro pm hpm; simp only [List.mem_cons,List.not_mem_nil,or_false] at hpm
      rcases hpm with rfl | rfl <;> decide
    have hlog:∀ q:ℕ,0 < q → q ∣ 49 → Real.log (q:ℝ) = (([(7,7),(7,1)]:List (ℕ × ℕ)).map (fun pm =>if ¬ q ∣ pm.2 then Real.log (pm.1:ℝ) else 0)).sum:=by
      intro q hq0 hqd
      have hq_le:q ≤ 49:=Nat.le_of_dvd (by decide) hqd
      have hcases:q = 1 ∨ q = 7 ∨ q = 49:=by
        have:∀ k ∈ Finset.Icc 1 49,k ∣ 49 → k = 1 ∨ k = 7 ∨ k = 49:=by decide
        exact this q (Finset.mem_Icc.mpr ⟨hq0,hq_le⟩) hqd
      rcases hcases with rfl | rfl | rfl
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        have hfac:(49:ℝ) = (7:ℝ)*(7:ℝ):=by norm_num
        norm_num; rw [hfac]
        repeat rw [Real.log_mul (by positivity) (by positivity)]
    have ZM:=Q1 (d:=49) [(7,7),(7,1)] hl_dvd hlog
    rw [ZM,hφ]
    have htot1:Nat.totient 1 = 1:=by decide
    have htot7:Nat.totient 7 = 6:=by decide
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,hφN,htot1,htot7]
    have hp7:=plog_7
    norm_num; linarith only [hp7]
  have hbeta:((2191:ℝ)/500) ≤ Real.log ((160:ℝ)/2) ∧ Real.log ((160:ℝ)/2) ≤ ((43821:ℝ)/10000):=by
    rw [show (160:ℝ)/2 = (80:ℝ) by norm_num]
    have hs:=Zj (4) (0) (1) (((80:ℝ)/1)) (by norm_num)
    have hr:=Zi (r:=(80:ℝ)) (s:=((80:ℝ)/1)) (by norm_num) (by norm_num)
    constructor <;> linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr.1,hr.2]
  have hld:Real.log (49:ℝ) ≤ ((38919:ℝ)/10000):=by
    have hs:=Zj (17) (6) (-9) (((95551488:ℝ)/1953125)) (by norm_num)
    have hr:=(Zi (r:=(49:ℝ)) (s:=((95551488:ℝ)/1953125)) (by norm_num) (by norm_num)).2
    linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hu_hi:Real.log ((1063000000000:ℕ):ℝ) ≤ ((138461:ℝ)/5000):=by
    have Ya:((1063000000000:ℕ):ℝ) = (2:ℝ)^(9:ℕ)*(5:ℝ)^(9:ℕ)*(1063:ℝ):=by norm_num
    rw [Ya,Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    have hs:=Zj (-2) (12) (-3) (((531441:ℝ)/500)) (by norm_num)
    have hr:=(Zi (r:=(1063:ℝ)) (s:=((531441:ℝ)/500)) (by norm_num) (by norm_num)).2
    norm_num only [Nat.cast_ofNat]; linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hP2:1/(8*Real.pi) ≤ ((39789:ℝ)/1000000):=by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1]
  have hP1:(((18273:ℝ)/5000) - ((2191:ℝ)/500))/(2*Real.pi) - 0.208 ≤ (-(323769:ℝ)/1000000):=by
    have h1:(((18273:ℝ)/5000) - ((2191:ℝ)/500))/(2*Real.pi) ≤ (((18273:ℝ)/5000) - ((2191:ℝ)/500))/(2*(3.141593:ℝ)):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  have hP0:(((43821:ℝ)/10000)^2/2 - ((18273:ℝ)/5000)*((2191:ℝ)/500))/Real.pi + 0.416*((43821:ℝ)/10000) + 1.922*((18273:ℝ)/5000) + 11.232 ≤ ((56368:ℝ)/3125):=by
    have h1:(((43821:ℝ)/10000)^2/2 - ((18273:ℝ)/5000)*((2191:ℝ)/500))/Real.pi ≤ (((43821:ℝ)/10000)^2/2 - ((18273:ℝ)/5000)*((2191:ℝ)/500))/(3.141593:ℝ):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  exact Q2 (d:=49) (a:=a) (X:=1063000000000) (c:=160) (L_avg:=((18273:ℝ)/5000))
    (A2:=((199:ℝ)/5000)) (A1:=(-(7903:ℝ)/25000)) (A0:=((214243:ℝ)/10000))
    (u_hi:=((138461:ℝ)/5000)) (s_lo:=1031018)
    (by decide) (by decide) ha (by decide) (by norm_num) (by norm_num) (by norm_num) Z7
    (by norm_num) (by norm_num) hu_hi (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun u h1 h2 => by nlinarith [sq_nonneg u])
    (by norm_num)
    (QS (ex0:=((359:ℝ)/10000000)) (ex1:=((119:ℝ)/10000000))
      hφ (by norm_num) (by norm_num) (by norm_num) (by norm_num) hbeta (by norm_num) (by norm_num)
      hld (by norm_num) hP2 hP1 hP0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun u hu => by nlinarith [sq_nonneg u])) n hn
theorem tail_51 (a n:ℕ) (ha:a.Coprime 51) (hn:Xcut64 51 ≤ n) :
    |∑ k ∈ Finset.range (n+1) with k % 51 = a % 51, ArithmeticFunction.vonMangoldt k -
      (n:ℝ)/((51:ℕ).totient:ℝ)| ≤ (n:ℝ)/(862*Real.log (n:ℝ)) := by
  have h2:=Y3; have h3:=Y8; have h5:=Y5; have hpi:=QN
  have hφN:Nat.totient 51 = 32:=by decide
  have hφ:((51:ℕ).totient:ℝ) = 32:=by rw [hφN]; norm_num
  have Z7:(∑ χ:DirichletCharacter ℂ 51,Real.log (χ.conductor:ℝ)) ≤ (((51:ℕ).totient:ℝ) - 1)*((33089:ℝ)/10000):=by
    have hl_dvd:∀ pm ∈ ([(3,17),(17,3)]:List (ℕ × ℕ)),0 < pm.2 ∧ pm.2 ∣ 51:=by
      intro pm hpm; simp only [List.mem_cons,List.not_mem_nil,or_false] at hpm
      rcases hpm with rfl | rfl <;> decide
    have hlog:∀ q:ℕ,0 < q → q ∣ 51 → Real.log (q:ℝ) = (([(3,17),(17,3)]:List (ℕ × ℕ)).map (fun pm =>if ¬ q ∣ pm.2 then Real.log (pm.1:ℝ) else 0)).sum:=by
      intro q hq0 hqd
      have hq_le:q ≤ 51:=Nat.le_of_dvd (by decide) hqd
      have hcases:q = 1 ∨ q = 3 ∨ q = 17 ∨ q = 51:=by
        have:∀ k ∈ Finset.Icc 1 51,k ∣ 51 → k = 1 ∨ k = 3 ∨ k = 17 ∨ k = 51:=by decide
        exact this q (Finset.mem_Icc.mpr ⟨hq0,hq_le⟩) hqd
      rcases hcases with rfl | rfl | rfl | rfl
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        have hfac:(51:ℝ) = (3:ℝ)*(17:ℝ):=by norm_num
        norm_num; rw [hfac]
        repeat rw [Real.log_mul (by positivity) (by positivity)]
    have ZM:=Q1 (d:=51) [(3,17),(17,3)] hl_dvd hlog
    rw [ZM,hφ]
    have htot3:Nat.totient 3 = 2:=by decide
    have htot17:Nat.totient 17 = 16:=by decide
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,hφN,htot3,htot17]
    have hp3:=plog_3; have hp17:=plog_17
    norm_num; linarith only [hp3,hp17]
  have hbeta:((40253:ℝ)/10000) ≤ Real.log ((112:ℝ)/2) ∧ Real.log ((112:ℝ)/2) ≤ ((20127:ℝ)/5000):=by
    rw [show (112:ℝ)/2 = (56:ℝ) by norm_num]
    have hs:=Zj (4) (7) (-4) (((34992:ℝ)/625)) (by norm_num)
    have hr:=Zi (r:=(56:ℝ)) (s:=((34992:ℝ)/625)) (by norm_num) (by norm_num)
    constructor <;> linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr.1,hr.2]
  have hld:Real.log (51:ℝ) ≤ ((39319:ℝ)/10000):=by
    have hs:=Zj (14) (5) (-7) (((3981312:ℝ)/78125)) (by norm_num)
    have hr:=(Zi (r:=(51:ℝ)) (s:=((3981312:ℝ)/78125)) (by norm_num) (by norm_num)).2
    linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hu_hi:Real.log ((1020000000000:ℕ):ℝ) ≤ ((276509:ℝ)/10000):=by
    have Ya:((1020000000000:ℕ):ℝ) = (2:ℝ)^(9:ℕ)*(5:ℝ)^(9:ℕ)*(1020:ℝ):=by norm_num
    rw [Ya,Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    have hs:=Zj (16) (5) (-6) (((15925248:ℝ)/15625)) (by norm_num)
    have hr:=(Zi (r:=(1020:ℝ)) (s:=((15925248:ℝ)/15625)) (by norm_num) (by norm_num)).2
    norm_num only [Nat.cast_ofNat]; linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hP2:1/(8*Real.pi) ≤ ((39789:ℝ)/1000000):=by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1]
  have hP1:(((33089:ℝ)/10000) - ((40253:ℝ)/10000))/(2*Real.pi) - 0.208 ≤ (-(161009:ℝ)/500000):=by
    have h1:(((33089:ℝ)/10000) - ((40253:ℝ)/10000))/(2*Real.pi) ≤ (((33089:ℝ)/10000) - ((40253:ℝ)/10000))/(2*(3.141593:ℝ)):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  have hP0:(((20127:ℝ)/5000)^2/2 - ((33089:ℝ)/10000)*((40253:ℝ)/10000))/Real.pi + 0.416*((20127:ℝ)/5000) + 1.922*((33089:ℝ)/10000) + 11.232 ≤ ((1760553:ℝ)/100000):=by
    have h1:(((20127:ℝ)/5000)^2/2 - ((33089:ℝ)/10000)*((40253:ℝ)/10000))/Real.pi ≤ (((20127:ℝ)/5000)^2/2 - ((33089:ℝ)/10000)*((40253:ℝ)/10000))/(3.141593:ℝ):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  exact Q2 (d:=51) (a:=a) (X:=1020000000000) (c:=112) (L_avg:=((33089:ℝ)/10000))
    (A2:=((199:ℝ)/5000)) (A1:=(-(31201:ℝ)/100000)) (A0:=((41123:ℝ)/2000))
    (u_hi:=((276509:ℝ)/10000)) (s_lo:=1009950)
    (by decide) (by decide) ha (by decide) (by norm_num) (by norm_num) (by norm_num) Z7
    (by norm_num) (by norm_num) hu_hi (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun u h1 h2 => by nlinarith [sq_nonneg u])
    (by norm_num)
    (QS (ex0:=((43:ℝ)/1250000)) (ex1:=((3:ℝ)/250000))
      hφ (by norm_num) (by norm_num) (by norm_num) (by norm_num) hbeta (by norm_num) (by norm_num)
      hld (by norm_num) hP2 hP1 hP0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun u hu => by nlinarith [sq_nonneg u])) n hn
theorem tail_52 (a n:ℕ) (ha:a.Coprime 52) (hn:Xcut64 52 ≤ n) :
    |∑ k ∈ Finset.range (n+1) with k % 52 = a % 52, ArithmeticFunction.vonMangoldt k -
      (n:ℝ)/((52:ℕ).totient:ℝ)| ≤ (n:ℝ)/(862*Real.log (n:ℝ)) := by
  have h2:=Y3; have h3:=Y8; have h5:=Y5; have hpi:=QN
  have hφN:Nat.totient 52 = 24:=by decide
  have hφ:((52:ℕ).totient:ℝ) = 24:=by rw [hφN]; norm_num
  have Z7:(∑ χ:DirichletCharacter ℂ 52,Real.log (χ.conductor:ℝ)) ≤ (((52:ℕ).totient:ℝ) - 1)*((3971:ℝ)/1250):=by
    have hl_dvd:∀ pm ∈ ([(2,26),(2,13),(13,4)]:List (ℕ × ℕ)),0 < pm.2 ∧ pm.2 ∣ 52:=by
      intro pm hpm; simp only [List.mem_cons,List.not_mem_nil,or_false] at hpm
      rcases hpm with rfl | rfl | rfl <;> decide
    have hlog:∀ q:ℕ,0 < q → q ∣ 52 → Real.log (q:ℝ) = (([(2,26),(2,13),(13,4)]:List (ℕ × ℕ)).map (fun pm =>if ¬ q ∣ pm.2 then Real.log (pm.1:ℝ) else 0)).sum:=by
      intro q hq0 hqd
      have hq_le:q ≤ 52:=Nat.le_of_dvd (by decide) hqd
      have hcases:q = 1 ∨ q = 2 ∨ q = 4 ∨ q = 13 ∨ q = 26 ∨ q = 52:=by
        have:∀ k ∈ Finset.Icc 1 52,k ∣ 52 → k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 13 ∨ k = 26 ∨ k = 52:=by decide
        exact this q (Finset.mem_Icc.mpr ⟨hq0,hq_le⟩) hqd
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        have hfac:(4:ℝ) = (2:ℝ)*(2:ℝ):=by norm_num
        norm_num; rw [hfac]
        repeat rw [Real.log_mul (by positivity) (by positivity)]
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        have hfac:(26:ℝ) = (2:ℝ)*(13:ℝ):=by norm_num
        norm_num; rw [hfac]
        repeat rw [Real.log_mul (by positivity) (by positivity)]
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        have hfac:(52:ℝ) = (2:ℝ)*(2:ℝ)*(13:ℝ):=by norm_num
        norm_num; rw [hfac]
        repeat rw [Real.log_mul (by positivity) (by positivity)]
        ring
    have ZM:=Q1 (d:=52) [(2,26),(2,13),(13,4)] hl_dvd hlog
    rw [ZM,hφ]
    have htot4:Nat.totient 4 = 2:=by decide
    have htot13:Nat.totient 13 = 12:=by decide
    have htot26:Nat.totient 26 = 12:=by decide
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,hφN,htot4,htot13,htot26]
    have hp2:=plog_2; have hp13:=plog_13
    norm_num; linarith only [hp2,hp13]
  have hbeta:((2336:ℝ)/625) ≤ Real.log ((84:ℝ)/2) ∧ Real.log ((84:ℝ)/2) ≤ ((37377:ℝ)/10000):=by
    rw [show (84:ℝ)/2 = (42:ℝ) by norm_num]
    have hs:=Zj (2) (8) (-4) (((26244:ℝ)/625)) (by norm_num)
    have hr:=Zi (r:=(42:ℝ)) (s:=((26244:ℝ)/625)) (by norm_num) (by norm_num)
    constructor <;> linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr.1,hr.2]
  have hld:Real.log (52:ℝ) ≤ ((39513:ℝ)/10000):=by
    have hs:=Zj (13) (-9) (3) (((1024000:ℝ)/19683)) (by norm_num)
    have hr:=(Zi (r:=(52:ℝ)) (s:=((1024000:ℝ)/19683)) (by norm_num) (by norm_num)).2
    linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hu_hi:Real.log ((1038000000000:ℕ):ℝ) ≤ ((69171:ℝ)/2500):=by
    have Ya:((1038000000000:ℕ):ℝ) = (2:ℝ)^(9:ℕ)*(5:ℝ)^(9:ℕ)*(1038:ℝ):=by norm_num
    rw [Ya,Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    have hs:=Zj (-9) (12) (0) (((531441:ℝ)/512)) (by norm_num)
    have hr:=(Zi (r:=(1038:ℝ)) (s:=((531441:ℝ)/512)) (by norm_num) (by norm_num)).2
    norm_num only [Nat.cast_ofNat]; linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hP2:1/(8*Real.pi) ≤ ((39789:ℝ)/1000000):=by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1]
  have hP1:(((3971:ℝ)/1250) - ((2336:ℝ)/625))/(2*Real.pi) - 0.208 ≤ (-(148627:ℝ)/500000):=by
    have h1:(((3971:ℝ)/1250) - ((2336:ℝ)/625))/(2*Real.pi) ≤ (((3971:ℝ)/1250) - ((2336:ℝ)/625))/(2*(3.141593:ℝ)):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  have hP0:(((37377:ℝ)/10000)^2/2 - ((3971:ℝ)/1250)*((2336:ℝ)/625))/Real.pi + 0.416*((37377:ℝ)/10000) + 1.922*((3971:ℝ)/1250) + 11.232 ≤ ((1733667:ℝ)/100000):=by
    have h1:(((37377:ℝ)/10000)^2/2 - ((3971:ℝ)/1250)*((2336:ℝ)/625))/Real.pi ≤ (((37377:ℝ)/10000)^2/2 - ((3971:ℝ)/1250)*((2336:ℝ)/625))/(3.141593:ℝ):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  exact Q2 (d:=52) (a:=a) (X:=1038000000000) (c:=84) (L_avg:=((3971:ℝ)/1250))
    (A2:=((199:ℝ)/5000)) (A1:=(-(7123:ℝ)/25000)) (A0:=((50301:ℝ)/2500))
    (u_hi:=((69171:ℝ)/2500)) (s_lo:=1018822)
    (by decide) (by decide) ha (by decide) (by norm_num) (by norm_num) (by norm_num) Z7
    (by norm_num) (by norm_num) hu_hi (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun u h1 h2 => by nlinarith [sq_nonneg u])
    (by norm_num)
    (QS (ex0:=((169:ℝ)/5000000)) (ex1:=((3:ℝ)/250000))
      hφ (by norm_num) (by norm_num) (by norm_num) (by norm_num) hbeta (by norm_num) (by norm_num)
      hld (by norm_num) hP2 hP1 hP0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun u hu => by nlinarith [sq_nonneg u])) n hn
theorem tail_53 (a n:ℕ) (ha:a.Coprime 53) (hn:Xcut64 53 ≤ n) :
    |∑ k ∈ Finset.range (n+1) with k % 53 = a % 53, ArithmeticFunction.vonMangoldt k -
      (n:ℝ)/((53:ℕ).totient:ℝ)| ≤ (n:ℝ)/(862*Real.log (n:ℝ)) := by
  have h2:=Y3; have h3:=Y8; have h5:=Y5; have hpi:=QN
  have hφN:Nat.totient 53 = 52:=by decide
  have hφ:((53:ℕ).totient:ℝ) = 52:=by rw [hφN]; norm_num
  have Z7:(∑ χ:DirichletCharacter ℂ 53,Real.log (χ.conductor:ℝ)) ≤ (((53:ℕ).totient:ℝ) - 1)*((39703:ℝ)/10000):=by
    have hl_dvd:∀ pm ∈ ([(53,1)]:List (ℕ × ℕ)),0 < pm.2 ∧ pm.2 ∣ 53:=by
      intro pm hpm; simp only [List.mem_cons,List.not_mem_nil,or_false] at hpm
      rcases hpm with rfl; decide
    have hlog:∀ q:ℕ,0 < q → q ∣ 53 → Real.log (q:ℝ) = (([(53,1)]:List (ℕ × ℕ)).map (fun pm =>if ¬ q ∣ pm.2 then Real.log (pm.1:ℝ) else 0)).sum:=by
      intro q hq0 hqd
      have hq_le:q ≤ 53:=Nat.le_of_dvd (by decide) hqd
      have hcases:q = 1 ∨ q = 53:=by
        have:∀ k ∈ Finset.Icc 1 53,k ∣ 53 → k = 1 ∨ k = 53:=by decide
        exact this q (Finset.mem_Icc.mpr ⟨hq0,hq_le⟩) hqd
      rcases hcases with rfl | rfl
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
    have ZM:=Q1 (d:=53) [(53,1)] hl_dvd hlog
    rw [ZM,hφ]
    have htot1:Nat.totient 1 = 1:=by decide
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,hφN,htot1]
    have hp53:=plog_53
    norm_num; linarith only [hp53]
  have hbeta:((11277:ℝ)/2500) ≤ Real.log ((182:ℝ)/2) ∧ Real.log ((182:ℝ)/2) ≤ ((45109:ℝ)/10000):=by
    rw [show (182:ℝ)/2 = (91:ℝ) by norm_num]
    have hs:=Zj (12) (-2) (-1) (((4096:ℝ)/45)) (by norm_num)
    have hr:=Zi (r:=(91:ℝ)) (s:=((4096:ℝ)/45)) (by norm_num) (by norm_num)
    constructor <;> linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr.1,hr.2]
  have hld:Real.log (53:ℝ) ≤ ((39703:ℝ)/10000):=by
    have hs:=Zj (-12) (-2) (9) (((1953125:ℝ)/36864)) (by norm_num)
    have hr:=(Zi (r:=(53:ℝ)) (s:=((1953125:ℝ)/36864)) (by norm_num) (by norm_num)).2
    linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hu_hi:Real.log ((1109000000000:ℕ):ℝ) ≤ ((55469:ℝ)/2000):=by
    have Ya:((1109000000000:ℕ):ℝ) = (2:ℝ)^(9:ℕ)*(5:ℝ)^(9:ℕ)*(1109:ℝ):=by norm_num
    rw [Ya,Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    have hs:=Zj (19) (-10) (3) (((65536000:ℝ)/59049)) (by norm_num)
    have hr:=(Zi (r:=(1109:ℝ)) (s:=((65536000:ℝ)/59049)) (by norm_num) (by norm_num)).2
    norm_num only [Nat.cast_ofNat]; linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hP2:1/(8*Real.pi) ≤ ((39789:ℝ)/1000000):=by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1]
  have hP1:(((39703:ℝ)/10000) - ((11277:ℝ)/2500))/(2*Real.pi) - 0.208 ≤ (-(294023:ℝ)/1000000):=by
    have h1:(((39703:ℝ)/10000) - ((11277:ℝ)/2500))/(2*Real.pi) ≤ (((39703:ℝ)/10000) - ((11277:ℝ)/2500))/(2*(3.141593:ℝ)):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  have hP0:(((45109:ℝ)/10000)^2/2 - ((39703:ℝ)/10000)*((11277:ℝ)/2500))/Real.pi + 0.416*((45109:ℝ)/10000) + 1.922*((39703:ℝ)/10000) + 11.232 ≤ ((1827729:ℝ)/100000):=by
    have h1:(((45109:ℝ)/10000)^2/2 - ((39703:ℝ)/10000)*((11277:ℝ)/2500))/Real.pi ≤ (((45109:ℝ)/10000)^2/2 - ((39703:ℝ)/10000)*((11277:ℝ)/2500))/(3.141593:ℝ):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  exact Q2 (d:=53) (a:=a) (X:=1109000000000) (c:=182) (L_avg:=((39703:ℝ)/10000))
    (A2:=((199:ℝ)/5000)) (A1:=(-(14421:ℝ)/50000)) (A0:=((107161:ℝ)/5000))
    (u_hi:=((55469:ℝ)/2000)) (s_lo:=1053090)
    (by decide) (by decide) ha (by decide) (by norm_num) (by norm_num) (by norm_num) Z7
    (by norm_num) (by norm_num) hu_hi (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun u h1 h2 => by nlinarith [sq_nonneg u])
    (by norm_num)
    (QS (ex0:=((373:ℝ)/10000000)) (ex1:=((3:ℝ)/250000))
      hφ (by norm_num) (by norm_num) (by norm_num) (by norm_num) hbeta (by norm_num) (by norm_num)
      hld (by norm_num) hP2 hP1 hP0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun u hu => by nlinarith [sq_nonneg u])) n hn
theorem tail_55 (a n:ℕ) (ha:a.Coprime 55) (hn:Xcut64 55 ≤ n) :
    |∑ k ∈ Finset.range (n+1) with k % 55 = a % 55, ArithmeticFunction.vonMangoldt k -
      (n:ℝ)/((55:ℕ).totient:ℝ)| ≤ (n:ℝ)/(862*Real.log (n:ℝ)) := by
  have h2:=Y3; have h3:=Y8; have h5:=Y5; have hpi:=QN
  have hφN:Nat.totient 55 = 40:=by decide
  have hφ:((55:ℕ).totient:ℝ) = 40:=by rw [hφN]; norm_num
  have Z7:(∑ χ:DirichletCharacter ℂ 55,Real.log (χ.conductor:ℝ)) ≤ (((55:ℕ).totient:ℝ) - 1)*((6903:ℝ)/2000):=by
    have hl_dvd:∀ pm ∈ ([(5,11),(11,5)]:List (ℕ × ℕ)),0 < pm.2 ∧ pm.2 ∣ 55:=by
      intro pm hpm; simp only [List.mem_cons,List.not_mem_nil,or_false] at hpm
      rcases hpm with rfl | rfl <;> decide
    have hlog:∀ q:ℕ,0 < q → q ∣ 55 → Real.log (q:ℝ) = (([(5,11),(11,5)]:List (ℕ × ℕ)).map (fun pm =>if ¬ q ∣ pm.2 then Real.log (pm.1:ℝ) else 0)).sum:=by
      intro q hq0 hqd
      have hq_le:q ≤ 55:=Nat.le_of_dvd (by decide) hqd
      have hcases:q = 1 ∨ q = 5 ∨ q = 11 ∨ q = 55:=by
        have:∀ k ∈ Finset.Icc 1 55,k ∣ 55 → k = 1 ∨ k = 5 ∨ k = 11 ∨ k = 55:=by decide
        exact this q (Finset.mem_Icc.mpr ⟨hq0,hq_le⟩) hqd
      rcases hcases with rfl | rfl | rfl | rfl
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        have hfac:(55:ℝ) = (5:ℝ)*(11:ℝ):=by norm_num
        norm_num; rw [hfac]
        repeat rw [Real.log_mul (by positivity) (by positivity)]
    have ZM:=Q1 (d:=55) [(5,11),(11,5)] hl_dvd hlog
    rw [ZM,hφ]
    have htot5:Nat.totient 5 = 4:=by decide
    have htot11:Nat.totient 11 = 10:=by decide
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,hφN,htot5,htot11]
    have hp5:=plog_5; have hp11:=plog_11
    norm_num; linarith only [hp5,hp11]
  have hbeta:((10621:ℝ)/2500) ≤ Real.log ((140:ℝ)/2) ∧ Real.log ((140:ℝ)/2) ≤ ((8497:ℝ)/2000):=by
    rw [show (140:ℝ)/2 = (70:ℝ) by norm_num]
    have hs:=Zj (2) (7) (-3) (((8748:ℝ)/125)) (by norm_num)
    have hr:=Zi (r:=(70:ℝ)) (s:=((8748:ℝ)/125)) (by norm_num) (by norm_num)
    constructor <;> linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr.1,hr.2]
  have hld:Real.log (55:ℝ) ≤ ((20037:ℝ)/5000):=by
    have hs:=Zj (-24) (10) (6) (((922640625:ℝ)/16777216)) (by norm_num)
    have hr:=(Zi (r:=(55:ℝ)) (s:=((922640625:ℝ)/16777216)) (by norm_num) (by norm_num)).2
    linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hu_hi:Real.log ((1016000000000:ℕ):ℝ) ≤ ((276469:ℝ)/10000):=by
    have Ya:((1016000000000:ℕ):ℝ) = (2:ℝ)^(9:ℕ)*(5:ℝ)^(9:ℕ)*(1016:ℝ):=by norm_num
    rw [Ya,Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    have hs:=Zj (8) (-9) (7) (((20000000:ℝ)/19683)) (by norm_num)
    have hr:=(Zi (r:=(1016:ℝ)) (s:=((20000000:ℝ)/19683)) (by norm_num) (by norm_num)).2
    norm_num only [Nat.cast_ofNat]; linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hP2:1/(8*Real.pi) ≤ ((39789:ℝ)/1000000):=by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1]
  have hP1:(((6903:ℝ)/2000) - ((10621:ℝ)/2500))/(2*Real.pi) - 0.208 ≤ (-(33483:ℝ)/100000):=by
    have h1:(((6903:ℝ)/2000) - ((10621:ℝ)/2500))/(2*Real.pi) ≤ (((6903:ℝ)/2000) - ((10621:ℝ)/2500))/(2*(3.141593:ℝ)):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  have hP0:(((8497:ℝ)/2000)^2/2 - ((6903:ℝ)/2000)*((10621:ℝ)/2500))/Real.pi + 0.416*((8497:ℝ)/2000) + 1.922*((6903:ℝ)/2000) + 11.232 ≤ ((891919:ℝ)/50000):=by
    have h1:(((8497:ℝ)/2000)^2/2 - ((6903:ℝ)/2000)*((10621:ℝ)/2500))/Real.pi ≤ (((8497:ℝ)/2000)^2/2 - ((6903:ℝ)/2000)*((10621:ℝ)/2500))/(3.141593:ℝ):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  exact Q2 (d:=55) (a:=a) (X:=1016000000000) (c:=140) (L_avg:=((6903:ℝ)/2000))
    (A2:=((199:ℝ)/5000)) (A1:=(-(8163:ℝ)/25000)) (A0:=((208987:ℝ)/10000))
    (u_hi:=((276469:ℝ)/10000)) (s_lo:=1007968)
    (by decide) (by decide) ha (by decide) (by norm_num) (by norm_num) (by norm_num) Z7
    (by norm_num) (by norm_num) hu_hi (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun u h1 h2 => by nlinarith [sq_nonneg u])
    (by norm_num)
    (QS (ex0:=((7:ℝ)/200000)) (ex1:=((121:ℝ)/10000000))
      hφ (by norm_num) (by norm_num) (by norm_num) (by norm_num) hbeta (by norm_num) (by norm_num)
      hld (by norm_num) hP2 hP1 hP0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun u hu => by nlinarith [sq_nonneg u])) n hn
theorem tail_56 (a n:ℕ) (ha:a.Coprime 56) (hn:Xcut64 56 ≤ n) :
    |∑ k ∈ Finset.range (n+1) with k % 56 = a % 56, ArithmeticFunction.vonMangoldt k -
      (n:ℝ)/((56:ℕ).totient:ℝ)| ≤ (n:ℝ)/(862*Real.log (n:ℝ)) := by
  have h2:=Y3; have h3:=Y8; have h5:=Y5; have hpi:=QN
  have hφN:Nat.totient 56 = 24:=by decide
  have hφ:((56:ℕ).totient:ℝ) = 24:=by rw [hφN]; norm_num
  have Z7:(∑ χ:DirichletCharacter ℂ 56,Real.log (χ.conductor:ℝ)) ≤ (((56:ℕ).totient:ℝ) - 1)*((31387:ℝ)/10000):=by
    have hl_dvd:∀ pm ∈ ([(2,28),(2,14),(2,7),(7,8)]:List (ℕ × ℕ)),0 < pm.2 ∧ pm.2 ∣ 56:=by
      intro pm hpm; simp only [List.mem_cons,List.not_mem_nil,or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl <;> decide
    have hlog:∀ q:ℕ,0 < q → q ∣ 56 → Real.log (q:ℝ) = (([(2,28),(2,14),(2,7),(7,8)]:List (ℕ × ℕ)).map (fun pm =>if ¬ q ∣ pm.2 then Real.log (pm.1:ℝ) else 0)).sum:=by
      intro q hq0 hqd
      have hq_le:q ≤ 56:=Nat.le_of_dvd (by decide) hqd
      have hcases:q = 1 ∨ q = 2 ∨ q = 4 ∨ q = 7 ∨ q = 8 ∨ q = 14 ∨ q = 28 ∨ q = 56:=by
        have:∀ k ∈ Finset.Icc 1 56,k ∣ 56 → k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 7 ∨ k = 8 ∨ k = 14 ∨ k = 28 ∨ k = 56:=by decide
        exact this q (Finset.mem_Icc.mpr ⟨hq0,hq_le⟩) hqd
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        have hfac:(4:ℝ) = (2:ℝ)*(2:ℝ):=by norm_num
        norm_num; rw [hfac]
        repeat rw [Real.log_mul (by positivity) (by positivity)]
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        have hfac:(8:ℝ) = (2:ℝ)*(2:ℝ)*(2:ℝ):=by norm_num
        norm_num; rw [hfac]
        repeat rw [Real.log_mul (by positivity) (by positivity)]
        ring
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        have hfac:(14:ℝ) = (2:ℝ)*(7:ℝ):=by norm_num
        norm_num; rw [hfac]
        repeat rw [Real.log_mul (by positivity) (by positivity)]
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        have hfac:(28:ℝ) = (2:ℝ)*(2:ℝ)*(7:ℝ):=by norm_num
        norm_num; rw [hfac]
        repeat rw [Real.log_mul (by positivity) (by positivity)]
        ring
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        have hfac:(56:ℝ) = (2:ℝ)*(2:ℝ)*(2:ℝ)*(7:ℝ):=by norm_num
        norm_num; rw [hfac]
        repeat rw [Real.log_mul (by positivity) (by positivity)]
        ring
    have ZM:=Q1 (d:=56) [(2,28),(2,14),(2,7),(7,8)] hl_dvd hlog
    rw [ZM,hφ]
    have htot7:Nat.totient 7 = 6:=by decide
    have htot8:Nat.totient 8 = 4:=by decide
    have htot14:Nat.totient 14 = 6:=by decide
    have htot28:Nat.totient 28 = 12:=by decide
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,hφN,htot7,htot8,htot14,htot28]
    have hp2:=plog_2; have hp7:=plog_7
    norm_num; linarith only [hp2,hp7]
  have hbeta:((2336:ℝ)/625) ≤ Real.log ((84:ℝ)/2) ∧ Real.log ((84:ℝ)/2) ≤ ((37377:ℝ)/10000):=by
    rw [show (84:ℝ)/2 = (42:ℝ) by norm_num]
    have hs:=Zj (2) (8) (-4) (((26244:ℝ)/625)) (by norm_num)
    have hr:=Zi (r:=(42:ℝ)) (s:=((26244:ℝ)/625)) (by norm_num) (by norm_num)
    constructor <;> linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr.1,hr.2]
  have hld:Real.log (56:ℝ) ≤ ((20127:ℝ)/5000):=by
    have hs:=Zj (4) (7) (-4) (((34992:ℝ)/625)) (by norm_num)
    have hr:=(Zi (r:=(56:ℝ)) (s:=((34992:ℝ)/625)) (by norm_num) (by norm_num)).2
    linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hu_hi:Real.log ((1027000000000:ℕ):ℝ) ≤ ((276577:ℝ)/10000):=by
    have Ya:((1027000000000:ℕ):ℝ) = (2:ℝ)^(9:ℕ)*(5:ℝ)^(9:ℕ)*(1027:ℝ):=by norm_num
    rw [Ya,Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    have hs:=Zj (4) (-5) (6) (((250000:ℝ)/243)) (by norm_num)
    have hr:=(Zi (r:=(1027:ℝ)) (s:=((250000:ℝ)/243)) (by norm_num) (by norm_num)).2
    norm_num only [Nat.cast_ofNat]; linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hP2:1/(8*Real.pi) ≤ ((39789:ℝ)/1000000):=by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1]
  have hP1:(((31387:ℝ)/10000) - ((2336:ℝ)/625))/(2*Real.pi) - 0.208 ≤ (-(303317:ℝ)/1000000):=by
    have h1:(((31387:ℝ)/10000) - ((2336:ℝ)/625))/(2*Real.pi) ≤ (((31387:ℝ)/10000) - ((2336:ℝ)/625))/(2*(3.141593:ℝ)):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  have hP0:(((37377:ℝ)/10000)^2/2 - ((31387:ℝ)/10000)*((2336:ℝ)/625))/Real.pi + 0.416*((37377:ℝ)/10000) + 1.922*((31387:ℝ)/10000) + 11.232 ≤ ((1730877:ℝ)/100000):=by
    have h1:(((37377:ℝ)/10000)^2/2 - ((31387:ℝ)/10000)*((2336:ℝ)/625))/Real.pi ≤ (((37377:ℝ)/10000)^2/2 - ((31387:ℝ)/10000)*((2336:ℝ)/625))/(3.141593:ℝ):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  exact Q2 (d:=56) (a:=a) (X:=1027000000000) (c:=84) (L_avg:=((31387:ℝ)/10000))
    (A2:=((199:ℝ)/5000)) (A1:=(-(29073:ℝ)/100000)) (A0:=((25117:ℝ)/1250))
    (u_hi:=((276577:ℝ)/10000)) (s_lo:=1013410)
    (by decide) (by decide) ha (by decide) (by norm_num) (by norm_num) (by norm_num) Z7
    (by norm_num) (by norm_num) hu_hi (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun u h1 h2 => by nlinarith [sq_nonneg u])
    (by norm_num)
    (QS (ex0:=((21:ℝ)/625000)) (ex1:=((121:ℝ)/10000000))
      hφ (by norm_num) (by norm_num) (by norm_num) (by norm_num) hbeta (by norm_num) (by norm_num)
      hld (by norm_num) hP2 hP1 hP0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun u hu => by nlinarith [sq_nonneg u])) n hn
theorem tail_57 (a n:ℕ) (ha:a.Coprime 57) (hn:Xcut64 57 ≤ n) :
    |∑ k ∈ Finset.range (n+1) with k % 57 = a % 57, ArithmeticFunction.vonMangoldt k -
      (n:ℝ)/((57:ℕ).totient:ℝ)| ≤ (n:ℝ)/(862*Real.log (n:ℝ)) := by
  have h2:=Y3; have h3:=Y8; have h5:=Y5; have hpi:=QN
  have hφN:Nat.totient 57 = 36:=by decide
  have hφ:((57:ℕ).totient:ℝ) = 36:=by rw [hφN]; norm_num
  have Z7:(∑ χ:DirichletCharacter ℂ 57,Real.log (χ.conductor:ℝ)) ≤ (((57:ℕ).totient:ℝ) - 1)*((17127:ℝ)/5000):=by
    have hl_dvd:∀ pm ∈ ([(3,19),(19,3)]:List (ℕ × ℕ)),0 < pm.2 ∧ pm.2 ∣ 57:=by
      intro pm hpm; simp only [List.mem_cons,List.not_mem_nil,or_false] at hpm
      rcases hpm with rfl | rfl <;> decide
    have hlog:∀ q:ℕ,0 < q → q ∣ 57 → Real.log (q:ℝ) = (([(3,19),(19,3)]:List (ℕ × ℕ)).map (fun pm =>if ¬ q ∣ pm.2 then Real.log (pm.1:ℝ) else 0)).sum:=by
      intro q hq0 hqd
      have hq_le:q ≤ 57:=Nat.le_of_dvd (by decide) hqd
      have hcases:q = 1 ∨ q = 3 ∨ q = 19 ∨ q = 57:=by
        have:∀ k ∈ Finset.Icc 1 57,k ∣ 57 → k = 1 ∨ k = 3 ∨ k = 19 ∨ k = 57:=by decide
        exact this q (Finset.mem_Icc.mpr ⟨hq0,hq_le⟩) hqd
      rcases hcases with rfl | rfl | rfl | rfl
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        have hfac:(57:ℝ) = (3:ℝ)*(19:ℝ):=by norm_num
        norm_num; rw [hfac]
        repeat rw [Real.log_mul (by positivity) (by positivity)]
    have ZM:=Q1 (d:=57) [(3,19),(19,3)] hl_dvd hlog
    rw [ZM,hφ]
    have htot3:Nat.totient 3 = 2:=by decide
    have htot19:Nat.totient 19 = 18:=by decide
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,hφN,htot3,htot19]
    have hp3:=plog_3; have hp19:=plog_19
    norm_num; linarith only [hp3,hp19]
  have hbeta:((41431:ℝ)/10000) ≤ Real.log ((126:ℝ)/2) ∧ Real.log ((126:ℝ)/2) ≤ ((5179:ℝ)/1250):=by
    rw [show (126:ℝ)/2 = (63:ℝ) by norm_num]
    have hs:=Zj (1) (9) (-4) (((39366:ℝ)/625)) (by norm_num)
    have hr:=Zi (r:=(63:ℝ)) (s:=((39366:ℝ)/625)) (by norm_num) (by norm_num)
    constructor <;> linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr.1,hr.2]
  have hld:Real.log (57:ℝ) ≤ ((40431:ℝ)/10000):=by
    have hs:=Zj (-6) (6) (1) (((3645:ℝ)/64)) (by norm_num)
    have hr:=(Zi (r:=(57:ℝ)) (s:=((3645:ℝ)/64)) (by norm_num) (by norm_num)).2
    linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hu_hi:Real.log ((1030000000000:ℕ):ℝ) ≤ ((138303:ℝ)/5000):=by
    have Ya:((1030000000000:ℕ):ℝ) = (2:ℝ)^(9:ℕ)*(5:ℝ)^(9:ℕ)*(1030:ℝ):=by norm_num
    rw [Ya,Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    have hs:=Zj (-11) (3) (7) (((2109375:ℝ)/2048)) (by norm_num)
    have hr:=(Zi (r:=(1030:ℝ)) (s:=((2109375:ℝ)/2048)) (by norm_num) (by norm_num)).2
    norm_num only [Nat.cast_ofNat]; linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hP2:1/(8*Real.pi) ≤ ((39789:ℝ)/1000000):=by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1]
  have hP1:(((17127:ℝ)/5000) - ((41431:ℝ)/10000))/(2*Real.pi) - 0.208 ≤ (-(12889:ℝ)/40000):=by
    have h1:(((17127:ℝ)/5000) - ((41431:ℝ)/10000))/(2*Real.pi) ≤ (((17127:ℝ)/5000) - ((41431:ℝ)/10000))/(2*(3.141593:ℝ)):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  have hP0:(((5179:ℝ)/1250)^2/2 - ((17127:ℝ)/5000)*((41431:ℝ)/10000))/Real.pi + 0.416*((5179:ℝ)/1250) + 1.922*((17127:ℝ)/5000) + 11.232 ≤ ((443847:ℝ)/25000):=by
    have h1:(((5179:ℝ)/1250)^2/2 - ((17127:ℝ)/5000)*((41431:ℝ)/10000))/Real.pi ≤ (((5179:ℝ)/1250)^2/2 - ((17127:ℝ)/5000)*((41431:ℝ)/10000))/(3.141593:ℝ):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  exact Q2 (d:=57) (a:=a) (X:=1030000000000) (c:=126) (L_avg:=((17127:ℝ)/5000))
    (A2:=((199:ℝ)/5000)) (A1:=(-(31333:ℝ)/100000)) (A0:=((207669:ℝ)/10000))
    (u_hi:=((138303:ℝ)/5000)) (s_lo:=1014889)
    (by decide) (by decide) ha (by decide) (by norm_num) (by norm_num) (by norm_num) Z7
    (by norm_num) (by norm_num) hu_hi (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun u h1 h2 => by nlinarith [sq_nonneg u])
    (by norm_num)
    (QS (ex0:=((349:ℝ)/10000000)) (ex1:=((61:ℝ)/5000000))
      hφ (by norm_num) (by norm_num) (by norm_num) (by norm_num) hbeta (by norm_num) (by norm_num)
      hld (by norm_num) hP2 hP1 hP0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun u hu => by nlinarith [sq_nonneg u])) n hn
theorem tail_59 (a n:ℕ) (ha:a.Coprime 59) (hn:Xcut64 59 ≤ n) :
    |∑ k ∈ Finset.range (n+1) with k % 59 = a % 59, ArithmeticFunction.vonMangoldt k -
      (n:ℝ)/((59:ℕ).totient:ℝ)| ≤ (n:ℝ)/(862*Real.log (n:ℝ)) := by
  have h2:=Y3; have h3:=Y8; have h5:=Y5; have hpi:=QN
  have hφN:Nat.totient 59 = 58:=by decide
  have hφ:((59:ℕ).totient:ℝ) = 58:=by rw [hφN]; norm_num
  have Z7:(∑ χ:DirichletCharacter ℂ 59,Real.log (χ.conductor:ℝ)) ≤ (((59:ℕ).totient:ℝ) - 1)*((5097:ℝ)/1250):=by
    have hl_dvd:∀ pm ∈ ([(59,1)]:List (ℕ × ℕ)),0 < pm.2 ∧ pm.2 ∣ 59:=by
      intro pm hpm; simp only [List.mem_cons,List.not_mem_nil,or_false] at hpm
      rcases hpm with rfl; decide
    have hlog:∀ q:ℕ,0 < q → q ∣ 59 → Real.log (q:ℝ) = (([(59,1)]:List (ℕ × ℕ)).map (fun pm =>if ¬ q ∣ pm.2 then Real.log (pm.1:ℝ) else 0)).sum:=by
      intro q hq0 hqd
      have hq_le:q ≤ 59:=Nat.le_of_dvd (by decide) hqd
      have hcases:q = 1 ∨ q = 59:=by
        have:∀ k ∈ Finset.Icc 1 59,k ∣ 59 → k = 1 ∨ k = 59:=by decide
        exact this q (Finset.mem_Icc.mpr ⟨hq0,hq_le⟩) hqd
      rcases hcases with rfl | rfl
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
    have ZM:=Q1 (d:=59) [(59,1)] hl_dvd hlog
    rw [ZM,hφ]
    have htot1:Nat.totient 1 = 1:=by decide
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,hφN,htot1]
    have hp59:=plog_59
    norm_num; linarith only [hp59]
  have hbeta:((11751:ℝ)/2500) ≤ Real.log ((220:ℝ)/2) ∧ Real.log ((220:ℝ)/2) ≤ ((9401:ℝ)/2000):=by
    rw [show (220:ℝ)/2 = (110:ℝ) by norm_num]
    have hs:=Zj (-23) (10) (6) (((922640625:ℝ)/8388608)) (by norm_num)
    have hr:=Zi (r:=(110:ℝ)) (s:=((922640625:ℝ)/8388608)) (by norm_num) (by norm_num)
    constructor <;> linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr.1,hr.2]
  have hld:Real.log (59:ℝ) ≤ ((5097:ℝ)/1250):=by
    have hs:=Zj (12) (2) (-4) (((36864:ℝ)/625)) (by norm_num)
    have hr:=(Zi (r:=(59:ℝ)) (s:=((36864:ℝ)/625)) (by norm_num) (by norm_num)).2
    linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hu_hi:Real.log ((1116000000000:ℕ):ℝ) ≤ ((17338:ℝ)/625):=by
    have Ya:((1116000000000:ℕ):ℝ) = (2:ℝ)^(9:ℕ)*(5:ℝ)^(9:ℕ)*(1116:ℝ):=by norm_num
    rw [Ya,Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    have hs:=Zj (-2) (-7) (10) (((9765625:ℝ)/8748)) (by norm_num)
    have hr:=(Zi (r:=(1116:ℝ)) (s:=((9765625:ℝ)/8748)) (by norm_num) (by norm_num)).2
    norm_num only [Nat.cast_ofNat]; linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hP2:1/(8*Real.pi) ≤ ((39789:ℝ)/1000000):=by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1]
  have hP1:(((5097:ℝ)/1250) - ((11751:ℝ)/2500))/(2*Real.pi) - 0.208 ≤ (-(307121:ℝ)/1000000):=by
    have h1:(((5097:ℝ)/1250) - ((11751:ℝ)/2500))/(2*Real.pi) ≤ (((5097:ℝ)/1250) - ((11751:ℝ)/2500))/(2*(3.141593:ℝ)):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  have hP0:(((9401:ℝ)/2000)^2/2 - ((5097:ℝ)/1250)*((11751:ℝ)/2500))/Real.pi + 0.416*((9401:ℝ)/2000) + 1.922*((5097:ℝ)/1250) + 11.232 ≤ ((92201:ℝ)/5000):=by
    have h1:(((9401:ℝ)/2000)^2/2 - ((5097:ℝ)/1250)*((11751:ℝ)/2500))/Real.pi ≤ (((9401:ℝ)/2000)^2/2 - ((5097:ℝ)/1250)*((11751:ℝ)/2500))/(3.141593:ℝ):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  exact Q2 (d:=59) (a:=a) (X:=1116000000000) (c:=220) (L_avg:=((5097:ℝ)/1250))
    (A2:=((199:ℝ)/5000)) (A1:=(-(7547:ℝ)/25000)) (A0:=((10961:ℝ)/500))
    (u_hi:=((17338:ℝ)/625)) (s_lo:=1056409)
    (by decide) (by decide) ha (by decide) (by norm_num) (by norm_num) (by norm_num) Z7
    (by norm_num) (by norm_num) hu_hi (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun u h1 h2 => by nlinarith [sq_nonneg u])
    (by norm_num)
    (QS (ex0:=((377:ℝ)/10000000)) (ex1:=((61:ℝ)/5000000))
      hφ (by norm_num) (by norm_num) (by norm_num) (by norm_num) hbeta (by norm_num) (by norm_num)
      hld (by norm_num) hP2 hP1 hP0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun u hu => by nlinarith [sq_nonneg u])) n hn
theorem tail_60 (a n:ℕ) (ha:a.Coprime 60) (hn:Xcut64 60 ≤ n) :
    |∑ k ∈ Finset.range (n+1) with k % 60 = a % 60, ArithmeticFunction.vonMangoldt k -
      (n:ℝ)/((60:ℕ).totient:ℝ)| ≤ (n:ℝ)/(862*Real.log (n:ℝ)) := by
  have h2:=Y3; have h3:=Y8; have h5:=Y5; have hpi:=QN
  have hφN:Nat.totient 60 = 16:=by decide
  have hφ:((60:ℕ).totient:ℝ) = 16:=by rw [hφN]; norm_num
  have Z7:(∑ χ:DirichletCharacter ℂ 60,Real.log (χ.conductor:ℝ)) ≤ (((60:ℕ).totient:ℝ) - 1)*((26129:ℝ)/10000):=by
    have hl_dvd:∀ pm ∈ ([(2,30),(2,15),(3,20),(5,12)]:List (ℕ × ℕ)),0 < pm.2 ∧ pm.2 ∣ 60:=by
      intro pm hpm; simp only [List.mem_cons,List.not_mem_nil,or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl <;> decide
    have hlog:∀ q:ℕ,0 < q → q ∣ 60 → Real.log (q:ℝ) = (([(2,30),(2,15),(3,20),(5,12)]:List (ℕ × ℕ)).map (fun pm =>if ¬ q ∣ pm.2 then Real.log (pm.1:ℝ) else 0)).sum:=by
      intro q hq0 hqd
      have hq_le:q ≤ 60:=Nat.le_of_dvd (by decide) hqd
      have hcases:q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 10 ∨ q = 12 ∨ q = 15 ∨ q = 20 ∨ q = 30 ∨ q = 60:=by
        have:∀ k ∈ Finset.Icc 1 60,k ∣ 60 → k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 10 ∨ k = 12 ∨ k = 15 ∨ k = 20 ∨ k = 30 ∨ k = 60:=by decide
        exact this q (Finset.mem_Icc.mpr ⟨hq0,hq_le⟩) hqd
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        have hfac:(4:ℝ) = (2:ℝ)*(2:ℝ):=by norm_num
        norm_num; rw [hfac]
        repeat rw [Real.log_mul (by positivity) (by positivity)]
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        have hfac:(6:ℝ) = (2:ℝ)*(3:ℝ):=by norm_num
        norm_num; rw [hfac]
        repeat rw [Real.log_mul (by positivity) (by positivity)]
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        have hfac:(10:ℝ) = (2:ℝ)*(5:ℝ):=by norm_num
        norm_num; rw [hfac]
        repeat rw [Real.log_mul (by positivity) (by positivity)]
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        have hfac:(12:ℝ) = (2:ℝ)*(2:ℝ)*(3:ℝ):=by norm_num
        norm_num; rw [hfac]
        repeat rw [Real.log_mul (by positivity) (by positivity)]
        ring
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        have hfac:(15:ℝ) = (3:ℝ)*(5:ℝ):=by norm_num
        norm_num; rw [hfac]
        repeat rw [Real.log_mul (by positivity) (by positivity)]
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        have hfac:(20:ℝ) = (2:ℝ)*(2:ℝ)*(5:ℝ):=by norm_num
        norm_num; rw [hfac]
        repeat rw [Real.log_mul (by positivity) (by positivity)]
        ring
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        have hfac:(30:ℝ) = (2:ℝ)*(3:ℝ)*(5:ℝ):=by norm_num
        norm_num; rw [hfac]
        repeat rw [Real.log_mul (by positivity) (by positivity)]
        ring
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        have hfac:(60:ℝ) = (2:ℝ)*(2:ℝ)*(3:ℝ)*(5:ℝ):=by norm_num
        norm_num; rw [hfac]
        repeat rw [Real.log_mul (by positivity) (by positivity)]
        ring
    have ZM:=Q1 (d:=60) [(2,30),(2,15),(3,20),(5,12)] hl_dvd hlog
    rw [ZM,hφ]
    have htot12:Nat.totient 12 = 4:=by decide
    have htot15:Nat.totient 15 = 8:=by decide
    have htot20:Nat.totient 20 = 8:=by decide
    have htot30:Nat.totient 30 = 8:=by decide
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,hφN,htot12,htot15,htot20,htot30]
    have hp2:=plog_2; have hp3:=plog_3; have hp5:=plog_5
    norm_num; linarith only [hp2,hp3,hp5]
  have hbeta:((1629:ℝ)/500) ≤ Real.log ((52:ℝ)/2) ∧ Real.log ((52:ℝ)/2) ≤ ((32581:ℝ)/10000):=by
    rw [show (52:ℝ)/2 = (26:ℝ) by norm_num]
    have hs:=Zj (12) (-9) (3) (((512000:ℝ)/19683)) (by norm_num)
    have hr:=Zi (r:=(26:ℝ)) (s:=((512000:ℝ)/19683)) (by norm_num) (by norm_num)
    constructor <;> linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr.1,hr.2]
  have hld:Real.log (60:ℝ) ≤ ((2559:ℝ)/625):=by
    have hs:=Zj (2) (1) (1) (((60:ℝ)/1)) (by norm_num)
    have hr:=(Zi (r:=(60:ℝ)) (s:=((60:ℝ)/1)) (by norm_num) (by norm_num)).2
    linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hu_hi:Real.log ((953000000000:ℕ):ℝ) ≤ ((275829:ℝ)/10000):=by
    have Ya:((953000000000:ℕ):ℝ) = (2:ℝ)^(9:ℕ)*(5:ℝ)^(9:ℕ)*(953:ℝ):=by norm_num
    rw [Ya,Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    have hs:=Zj (4) (-8) (8) (((6250000:ℝ)/6561)) (by norm_num)
    have hr:=(Zi (r:=(953:ℝ)) (s:=((6250000:ℝ)/6561)) (by norm_num) (by norm_num)).2
    norm_num only [Nat.cast_ofNat]; linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hP2:1/(8*Real.pi) ≤ ((39789:ℝ)/1000000):=by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1]
  have hP1:(((26129:ℝ)/10000) - ((1629:ℝ)/500))/(2*Real.pi) - 0.208 ≤ (-(31067:ℝ)/100000):=by
    have h1:(((26129:ℝ)/10000) - ((1629:ℝ)/500))/(2*Real.pi) ≤ (((26129:ℝ)/10000) - ((1629:ℝ)/500))/(2*(3.141593:ℝ)):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  have hP0:(((32581:ℝ)/10000)^2/2 - ((26129:ℝ)/10000)*((1629:ℝ)/500))/Real.pi + 0.416*((32581:ℝ)/10000) + 1.922*((26129:ℝ)/10000) + 11.232 ≤ ((51841:ℝ)/3125):=by
    have h1:(((32581:ℝ)/10000)^2/2 - ((26129:ℝ)/10000)*((1629:ℝ)/500))/Real.pi ≤ (((32581:ℝ)/10000)^2/2 - ((26129:ℝ)/10000)*((1629:ℝ)/500))/(3.141593:ℝ):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  exact Q2 (d:=60) (a:=a) (X:=953000000000) (c:=52) (L_avg:=((26129:ℝ)/10000))
    (A2:=((199:ℝ)/5000)) (A1:=(-(2913:ℝ)/10000)) (A0:=((2351:ℝ)/125))
    (u_hi:=((275829:ℝ)/10000)) (s_lo:=976217)
    (by decide) (by decide) ha (by decide) (by norm_num) (by norm_num) (by norm_num) Z7
    (by norm_num) (by norm_num) hu_hi (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun u h1 h2 => by nlinarith [sq_nonneg u])
    (by norm_num)
    (QS (ex0:=((313:ℝ)/10000000)) (ex1:=((61:ℝ)/5000000))
      hφ (by norm_num) (by norm_num) (by norm_num) (by norm_num) hbeta (by norm_num) (by norm_num)
      hld (by norm_num) hP2 hP1 hP0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun u hu => by nlinarith [sq_nonneg u])) n hn
theorem tail_61 (a n:ℕ) (ha:a.Coprime 61) (hn:Xcut64 61 ≤ n) :
    |∑ k ∈ Finset.range (n+1) with k % 61 = a % 61, ArithmeticFunction.vonMangoldt k -
      (n:ℝ)/((61:ℕ).totient:ℝ)| ≤ (n:ℝ)/(862*Real.log (n:ℝ)) := by
  have h2:=Y3; have h3:=Y8; have h5:=Y5; have hpi:=QN
  have hφN:Nat.totient 61 = 60:=by decide
  have hφ:((61:ℕ).totient:ℝ) = 60:=by rw [hφN]; norm_num
  have Z7:(∑ χ:DirichletCharacter ℂ 61,Real.log (χ.conductor:ℝ)) ≤ (((61:ℕ).totient:ℝ) - 1)*((41109:ℝ)/10000):=by
    have hl_dvd:∀ pm ∈ ([(61,1)]:List (ℕ × ℕ)),0 < pm.2 ∧ pm.2 ∣ 61:=by
      intro pm hpm; simp only [List.mem_cons,List.not_mem_nil,or_false] at hpm
      rcases hpm with rfl; decide
    have hlog:∀ q:ℕ,0 < q → q ∣ 61 → Real.log (q:ℝ) = (([(61,1)]:List (ℕ × ℕ)).map (fun pm =>if ¬ q ∣ pm.2 then Real.log (pm.1:ℝ) else 0)).sum:=by
      intro q hq0 hqd
      have hq_le:q ≤ 61:=Nat.le_of_dvd (by decide) hqd
      have hcases:q = 1 ∨ q = 61:=by
        have:∀ k ∈ Finset.Icc 1 61,k ∣ 61 → k = 1 ∨ k = 61:=by decide
        exact this q (Finset.mem_Icc.mpr ⟨hq0,hq_le⟩) hqd
      rcases hcases with rfl | rfl
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
    have ZM:=Q1 (d:=61) [(61,1)] hl_dvd hlog
    rw [ZM,hφ]
    have htot1:Nat.totient 1 = 1:=by decide
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,hφN,htot1]
    have hp61:=plog_61
    norm_num; linarith only [hp61]
  have hbeta:((46539:ℝ)/10000) ≤ Real.log ((210:ℝ)/2) ∧ Real.log ((210:ℝ)/2) ≤ ((2327:ℝ)/500):=by
    rw [show (210:ℝ)/2 = (105:ℝ) by norm_num]
    have hs:=Zj (1) (8) (-3) (((13122:ℝ)/125)) (by norm_num)
    have hr:=Zi (r:=(105:ℝ)) (s:=((13122:ℝ)/125)) (by norm_num) (by norm_num)
    constructor <;> linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr.1,hr.2]
  have hld:Real.log (61:ℝ) ≤ ((41109:ℝ)/10000):=by
    have hs:=Zj (7) (-8) (5) (((400000:ℝ)/6561)) (by norm_num)
    have hr:=(Zi (r:=(61:ℝ)) (s:=((400000:ℝ)/6561)) (by norm_num) (by norm_num)).2
    linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hu_hi:Real.log ((1119000000000:ℕ):ℝ) ≤ ((55487:ℝ)/2000):=by
    have Ya:((1119000000000:ℕ):ℝ) = (2:ℝ)^(9:ℕ)*(5:ℝ)^(9:ℕ)*(1119:ℝ):=by norm_num
    rw [Ya,Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    have hs:=Zj (21) (-1) (-4) (((2097152:ℝ)/1875)) (by norm_num)
    have hr:=(Zi (r:=(1119:ℝ)) (s:=((2097152:ℝ)/1875)) (by norm_num) (by norm_num)).2
    norm_num only [Nat.cast_ofNat]; linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hP2:1/(8*Real.pi) ≤ ((39789:ℝ)/1000000):=by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1]
  have hP1:(((41109:ℝ)/10000) - ((46539:ℝ)/10000))/(2*Real.pi) - 0.208 ≤ (-(294421:ℝ)/1000000):=by
    have h1:(((41109:ℝ)/10000) - ((46539:ℝ)/10000))/(2*Real.pi) ≤ (((41109:ℝ)/10000) - ((46539:ℝ)/10000))/(2*(3.141593:ℝ)):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  have hP0:(((2327:ℝ)/500)^2/2 - ((41109:ℝ)/10000)*((46539:ℝ)/10000))/Real.pi + 0.416*((2327:ℝ)/500) + 1.922*((41109:ℝ)/10000) + 11.232 ≤ ((921333:ℝ)/50000):=by
    have h1:(((2327:ℝ)/500)^2/2 - ((41109:ℝ)/10000)*((46539:ℝ)/10000))/Real.pi ≤ (((2327:ℝ)/500)^2/2 - ((41109:ℝ)/10000)*((46539:ℝ)/10000))/(3.141593:ℝ):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  exact Q2 (d:=61) (a:=a) (X:=1119000000000) (c:=210) (L_avg:=((41109:ℝ)/10000))
    (A2:=((199:ℝ)/5000)) (A1:=(-(28957:ℝ)/100000)) (A0:=((10813:ℝ)/500))
    (u_hi:=((55487:ℝ)/2000)) (s_lo:=1057827)
    (by decide) (by decide) ha (by decide) (by norm_num) (by norm_num) (by norm_num) Z7
    (by norm_num) (by norm_num) hu_hi (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun u h1 h2 => by nlinarith [sq_nonneg u])
    (by norm_num)
    (QS (ex0:=((379:ℝ)/10000000)) (ex1:=((123:ℝ)/10000000))
      hφ (by norm_num) (by norm_num) (by norm_num) (by norm_num) hbeta (by norm_num) (by norm_num)
      hld (by norm_num) hP2 hP1 hP0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun u hu => by nlinarith [sq_nonneg u])) n hn

end AnalyticTail64

end
