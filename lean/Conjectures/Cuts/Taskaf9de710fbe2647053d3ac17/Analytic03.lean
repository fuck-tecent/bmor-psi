import Conjectures.Cuts.Taskaf9de710fbe2647053d3ac17.Analytic02

noncomputable section

namespace AnalyticTail64
open Real Finset ScanData64
open Conjectures.Goldbach.GmUnsmoothPsiApAux

theorem tail_63 (a n:ℕ) (ha:a.Coprime 63) (hn:Xcut64 63 ≤ n) :
    |∑ k ∈ Finset.range (n+1) with k % 63 = a % 63, ArithmeticFunction.vonMangoldt k -
      (n:ℝ)/((63:ℕ).totient:ℝ)| ≤ (n:ℝ)/(862*Real.log (n:ℝ)) := by
  have h2:=Y3; have h3:=Y8; have h5:=Y5; have hpi:=QN
  have hφN:Nat.totient 63 = 36:=by decide
  have hφ:((63:ℕ).totient:ℝ) = 36:=by rw [hφN]; norm_num
  have Z7:(∑ χ:DirichletCharacter ℂ 63,Real.log (χ.conductor:ℝ)) ≤ (((63:ℕ).totient:ℝ) - 1)*((3363:ℝ)/1000):=by
    have hl_dvd:∀ pm ∈ ([(3,21),(3,7),(7,9)]:List (ℕ × ℕ)),0 < pm.2 ∧ pm.2 ∣ 63:=by
      intro pm hpm; simp only [List.mem_cons,List.not_mem_nil,or_false] at hpm
      rcases hpm with rfl | rfl | rfl <;> decide
    have hlog:∀ q:ℕ,0 < q → q ∣ 63 → Real.log (q:ℝ) = (([(3,21),(3,7),(7,9)]:List (ℕ × ℕ)).map (fun pm =>if ¬ q ∣ pm.2 then Real.log (pm.1:ℝ) else 0)).sum:=by
      intro q hq0 hqd
      have hq_le:q ≤ 63:=Nat.le_of_dvd (by decide) hqd
      have hcases:q = 1 ∨ q = 3 ∨ q = 7 ∨ q = 9 ∨ q = 21 ∨ q = 63:=by
        have:∀ k ∈ Finset.Icc 1 63,k ∣ 63 → k = 1 ∨ k = 3 ∨ k = 7 ∨ k = 9 ∨ k = 21 ∨ k = 63:=by decide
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
        have hfac:(21:ℝ) = (3:ℝ)*(7:ℝ):=by norm_num
        norm_num; rw [hfac]
        repeat rw [Real.log_mul (by positivity) (by positivity)]
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        have hfac:(63:ℝ) = (3:ℝ)*(3:ℝ)*(7:ℝ):=by norm_num
        norm_num; rw [hfac]
        repeat rw [Real.log_mul (by positivity) (by positivity)]
        ring
    have ZM:=Q1 (d:=63) [(3,21),(3,7),(7,9)] hl_dvd hlog
    rw [ZM,hφ]
    have htot7:Nat.totient 7 = 6:=by decide
    have htot9:Nat.totient 9 = 6:=by decide
    have htot21:Nat.totient 21 = 12:=by decide
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,hφN,htot7,htot9,htot21]
    have hp3:=plog_3; have hp7:=plog_7
    norm_num; linarith only [hp3,hp7]
  have hbeta:((41431:ℝ)/10000) ≤ Real.log ((126:ℝ)/2) ∧ Real.log ((126:ℝ)/2) ≤ ((5179:ℝ)/1250):=by
    rw [show (126:ℝ)/2 = (63:ℝ) by norm_num]
    have hs:=Zj (1) (9) (-4) (((39366:ℝ)/625)) (by norm_num)
    have hr:=Zi (r:=(63:ℝ)) (s:=((39366:ℝ)/625)) (by norm_num) (by norm_num)
    constructor <;> linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr.1,hr.2]
  have hld:Real.log (63:ℝ) ≤ ((5179:ℝ)/1250):=by
    have hs:=Zj (1) (9) (-4) (((39366:ℝ)/625)) (by norm_num)
    have hr:=(Zi (r:=(63:ℝ)) (s:=((39366:ℝ)/625)) (by norm_num) (by norm_num)).2
    linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hu_hi:Real.log ((1012000000000:ℕ):ℝ) ≤ ((27643:ℝ)/1000):=by
    have Ya:((1012000000000:ℕ):ℝ) = (2:ℝ)^(9:ℕ)*(5:ℝ)^(9:ℕ)*(1012:ℝ):=by norm_num
    rw [Ya,Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    have hs:=Zj (-1) (4) (2) (((2025:ℝ)/2)) (by norm_num)
    have hr:=(Zi (r:=(1012:ℝ)) (s:=((2025:ℝ)/2)) (by norm_num) (by norm_num)).2
    norm_num only [Nat.cast_ofNat]; linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hP2:1/(8*Real.pi) ≤ ((39789:ℝ)/1000000):=by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1]
  have hP1:(((3363:ℝ)/1000) - ((41431:ℝ)/10000))/(2*Real.pi) - 0.208 ≤ (-(83039:ℝ)/250000):=by
    have h1:(((3363:ℝ)/1000) - ((41431:ℝ)/10000))/(2*Real.pi) ≤ (((3363:ℝ)/1000) - ((41431:ℝ)/10000))/(2*(3.141593:ℝ)):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  have hP0:(((5179:ℝ)/1250)^2/2 - ((3363:ℝ)/1000)*((41431:ℝ)/10000))/Real.pi + 0.416*((5179:ℝ)/1250) + 1.922*((3363:ℝ)/1000) + 11.232 ≤ ((221453:ℝ)/12500):=by
    have h1:(((5179:ℝ)/1250)^2/2 - ((3363:ℝ)/1000)*((41431:ℝ)/10000))/Real.pi ≤ (((5179:ℝ)/1250)^2/2 - ((3363:ℝ)/1000)*((41431:ℝ)/10000))/(3.141593:ℝ):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  exact Q2 (d:=63) (a:=a) (X:=1012000000000) (c:=126) (L_avg:=((3363:ℝ)/1000))
    (A2:=((199:ℝ)/5000)) (A1:=(-(32299:ℝ)/100000)) (A0:=((207303:ℝ)/10000))
    (u_hi:=((27643:ℝ)/1000)) (s_lo:=1005982)
    (by decide) (by decide) ha (by decide) (by norm_num) (by norm_num) (by norm_num) Z7
    (by norm_num) (by norm_num) hu_hi (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun u h1 h2 => by nlinarith [sq_nonneg u])
    (by norm_num)
    (QS (ex0:=((173:ℝ)/5000000)) (ex1:=((123:ℝ)/10000000))
      hφ (by norm_num) (by norm_num) (by norm_num) (by norm_num) hbeta (by norm_num) (by norm_num)
      hld (by norm_num) hP2 hP1 hP0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun u hu => by nlinarith [sq_nonneg u])) n hn
theorem tail_64 (a n:ℕ) (ha:a.Coprime 64) (hn:Xcut64 64 ≤ n) :
    |∑ k ∈ Finset.range (n+1) with k % 64 = a % 64, ArithmeticFunction.vonMangoldt k -
      (n:ℝ)/((64:ℕ).totient:ℝ)| ≤ (n:ℝ)/(862*Real.log (n:ℝ)) := by
  have h2:=Y3; have h3:=Y8; have h5:=Y5; have hpi:=QN
  have hφN:Nat.totient 64 = 32:=by decide
  have hφ:((64:ℕ).totient:ℝ) = 32:=by rw [hφN]; norm_num
  have Z7:(∑ χ:DirichletCharacter ℂ 64,Real.log (χ.conductor:ℝ)) ≤ (((64:ℕ).totient:ℝ) - 1)*((2236:ℝ)/625):=by
    have hl_dvd:∀ pm ∈ ([(2,32),(2,16),(2,8),(2,4),(2,2),(2,1)]:List (ℕ × ℕ)),0 < pm.2 ∧ pm.2 ∣ 64:=by
      intro pm hpm; simp only [List.mem_cons,List.not_mem_nil,or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hlog:∀ q:ℕ,0 < q → q ∣ 64 → Real.log (q:ℝ) = (([(2,32),(2,16),(2,8),(2,4),(2,2),(2,1)]:List (ℕ × ℕ)).map (fun pm =>if ¬ q ∣ pm.2 then Real.log (pm.1:ℝ) else 0)).sum:=by
      intro q hq0 hqd
      have hq_le:q ≤ 64:=Nat.le_of_dvd (by decide) hqd
      have hcases:q = 1 ∨ q = 2 ∨ q = 4 ∨ q = 8 ∨ q = 16 ∨ q = 32 ∨ q = 64:=by
        have:∀ k ∈ Finset.Icc 1 64,k ∣ 64 → k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 8 ∨ k = 16 ∨ k = 32 ∨ k = 64:=by decide
        exact this q (Finset.mem_Icc.mpr ⟨hq0,hq_le⟩) hqd
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        have hfac:(4:ℝ) = (2:ℝ)*(2:ℝ):=by norm_num
        norm_num; rw [hfac]
        repeat rw [Real.log_mul (by positivity) (by positivity)]
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        have hfac:(8:ℝ) = (2:ℝ)*(2:ℝ)*(2:ℝ):=by norm_num
        norm_num; rw [hfac]
        repeat rw [Real.log_mul (by positivity) (by positivity)]
        ring
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        have hfac:(16:ℝ) = (2:ℝ)*(2:ℝ)*(2:ℝ)*(2:ℝ):=by norm_num
        norm_num; rw [hfac]
        repeat rw [Real.log_mul (by positivity) (by positivity)]
        ring
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        have hfac:(32:ℝ) = (2:ℝ)*(2:ℝ)*(2:ℝ)*(2:ℝ)*(2:ℝ):=by norm_num
        norm_num; rw [hfac]
        repeat rw [Real.log_mul (by positivity) (by positivity)]
        ring
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        have hfac:(64:ℝ) = (2:ℝ)*(2:ℝ)*(2:ℝ)*(2:ℝ)*(2:ℝ)*(2:ℝ):=by norm_num
        norm_num; rw [hfac]
        repeat rw [Real.log_mul (by positivity) (by positivity)]
        ring
    have ZM:=Q1 (d:=64) [(2,32),(2,16),(2,8),(2,4),(2,2),(2,1)] hl_dvd hlog
    rw [ZM,hφ]
    have htot1:Nat.totient 1 = 1:=by decide
    have htot2:Nat.totient 2 = 1:=by decide
    have htot4:Nat.totient 4 = 2:=by decide
    have htot8:Nat.totient 8 = 4:=by decide
    have htot16:Nat.totient 16 = 8:=by decide
    have htot32:Nat.totient 32 = 16:=by decide
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,hφN,htot1,htot2,htot4,htot8,htot16,htot32]
    have hp2:=plog_2
    norm_num; linarith only [hp2]
  have hbeta:((40253:ℝ)/10000) ≤ Real.log ((112:ℝ)/2) ∧ Real.log ((112:ℝ)/2) ≤ ((20127:ℝ)/5000):=by
    rw [show (112:ℝ)/2 = (56:ℝ) by norm_num]
    have hs:=Zj (4) (7) (-4) (((34992:ℝ)/625)) (by norm_num)
    have hr:=Zi (r:=(56:ℝ)) (s:=((34992:ℝ)/625)) (by norm_num) (by norm_num)
    constructor <;> linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr.1,hr.2]
  have hld:Real.log (64:ℝ) ≤ ((41589:ℝ)/10000):=by
    have hs:=Zj (6) (0) (0) (((64:ℝ)/1)) (by norm_num)
    have hr:=(Zi (r:=(64:ℝ)) (s:=((64:ℝ)/1)) (by norm_num) (by norm_num)).2
    linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hu_hi:Real.log ((1097000000000:ℕ):ℝ) ≤ ((277237:ℝ)/10000):=by
    have Ya:((1097000000000:ℕ):ℝ) = (2:ℝ)^(9:ℕ)*(5:ℝ)^(9:ℕ)*(1097:ℝ):=by norm_num
    rw [Ya,Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    have hs:=Zj (8) (-6) (5) (((800000:ℝ)/729)) (by norm_num)
    have hr:=(Zi (r:=(1097:ℝ)) (s:=((800000:ℝ)/729)) (by norm_num) (by norm_num)).2
    norm_num only [Nat.cast_ofNat]; linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hP2:1/(8*Real.pi) ≤ ((39789:ℝ)/1000000):=by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1]
  have hP1:(((2236:ℝ)/625) - ((40253:ℝ)/10000))/(2*Real.pi) - 0.208 ≤ (-(279253:ℝ)/1000000):=by
    have h1:(((2236:ℝ)/625) - ((40253:ℝ)/10000))/(2*Real.pi) ≤ (((2236:ℝ)/625) - ((40253:ℝ)/10000))/(2*(3.141593:ℝ)):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  have hP0:(((20127:ℝ)/5000)^2/2 - ((2236:ℝ)/625)*((40253:ℝ)/10000))/Real.pi + 0.416*((20127:ℝ)/5000) + 1.922*((2236:ℝ)/625) + 11.232 ≤ ((1777769:ℝ)/100000):=by
    have h1:(((20127:ℝ)/5000)^2/2 - ((2236:ℝ)/625)*((40253:ℝ)/10000))/Real.pi ≤ (((20127:ℝ)/5000)^2/2 - ((2236:ℝ)/625)*((40253:ℝ)/10000))/(3.141593:ℝ):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  exact Q2 (d:=64) (a:=a) (X:=1097000000000) (c:=112) (L_avg:=((2236:ℝ)/625))
    (A2:=((199:ℝ)/5000)) (A1:=(-(27057:ℝ)/100000)) (A0:=((207283:ℝ)/10000))
    (u_hi:=((277237:ℝ)/10000)) (s_lo:=1047377)
    (by decide) (by decide) ha (by decide) (by norm_num) (by norm_num) (by norm_num) Z7
    (by norm_num) (by norm_num) hu_hi (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun u h1 h2 => by nlinarith [sq_nonneg u])
    (by norm_num)
    (QS (ex0:=((89:ℝ)/2500000)) (ex1:=((123:ℝ)/10000000))
      hφ (by norm_num) (by norm_num) (by norm_num) (by norm_num) hbeta (by norm_num) (by norm_num)
      hld (by norm_num) hP2 hP1 hP0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun u hu => by nlinarith [sq_nonneg u])) n hn
theorem tail_65 (a n:ℕ) (ha:a.Coprime 65) (hn:Xcut64 65 ≤ n) :
    |∑ k ∈ Finset.range (n+1) with k % 65 = a % 65, ArithmeticFunction.vonMangoldt k -
      (n:ℝ)/((65:ℕ).totient:ℝ)| ≤ (n:ℝ)/(862*Real.log (n:ℝ)) := by
  have h2:=Y3; have h3:=Y8; have h5:=Y5; have hpi:=QN
  have hφN:Nat.totient 65 = 48:=by decide
  have hφ:((65:ℕ).totient:ℝ) = 48:=by rw [hφN]; norm_num
  have Z7:(∑ χ:DirichletCharacter ℂ 65,Real.log (χ.conductor:ℝ)) ≤ (((65:ℕ).totient:ℝ) - 1)*((1817:ℝ)/500):=by
    have hl_dvd:∀ pm ∈ ([(5,13),(13,5)]:List (ℕ × ℕ)),0 < pm.2 ∧ pm.2 ∣ 65:=by
      intro pm hpm; simp only [List.mem_cons,List.not_mem_nil,or_false] at hpm
      rcases hpm with rfl | rfl <;> decide
    have hlog:∀ q:ℕ,0 < q → q ∣ 65 → Real.log (q:ℝ) = (([(5,13),(13,5)]:List (ℕ × ℕ)).map (fun pm =>if ¬ q ∣ pm.2 then Real.log (pm.1:ℝ) else 0)).sum:=by
      intro q hq0 hqd
      have hq_le:q ≤ 65:=Nat.le_of_dvd (by decide) hqd
      have hcases:q = 1 ∨ q = 5 ∨ q = 13 ∨ q = 65:=by
        have:∀ k ∈ Finset.Icc 1 65,k ∣ 65 → k = 1 ∨ k = 5 ∨ k = 13 ∨ k = 65:=by decide
        exact this q (Finset.mem_Icc.mpr ⟨hq0,hq_le⟩) hqd
      rcases hcases with rfl | rfl | rfl | rfl
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        have hfac:(65:ℝ) = (5:ℝ)*(13:ℝ):=by norm_num
        norm_num; rw [hfac]
        repeat rw [Real.log_mul (by positivity) (by positivity)]
    have ZM:=Q1 (d:=65) [(5,13),(13,5)] hl_dvd hlog
    rw [ZM,hφ]
    have htot5:Nat.totient 5 = 4:=by decide
    have htot13:Nat.totient 13 = 12:=by decide
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,hφN,htot5,htot13]
    have hp5:=plog_5; have hp13:=plog_13
    norm_num; linarith only [hp5,hp13]
  have hbeta:((11077:ℝ)/2500) ≤ Real.log ((168:ℝ)/2) ∧ Real.log ((168:ℝ)/2) ≤ ((44309:ℝ)/10000):=by
    rw [show (168:ℝ)/2 = (84:ℝ) by norm_num]
    have hs:=Zj (3) (8) (-4) (((52488:ℝ)/625)) (by norm_num)
    have hr:=Zi (r:=(84:ℝ)) (s:=((52488:ℝ)/625)) (by norm_num) (by norm_num)
    constructor <;> linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr.1,hr.2]
  have hld:Real.log (65:ℝ) ≤ ((2609:ℝ)/625):=by
    have hs:=Zj (11) (-9) (4) (((1280000:ℝ)/19683)) (by norm_num)
    have hr:=(Zi (r:=(65:ℝ)) (s:=((1280000:ℝ)/19683)) (by norm_num) (by norm_num)).2
    linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hu_hi:Real.log ((1031000000000:ℕ):ℝ) ≤ ((34577:ℝ)/1250):=by
    have Ya:((1031000000000:ℕ):ℝ) = (2:ℝ)^(9:ℕ)*(5:ℝ)^(9:ℕ)*(1031:ℝ):=by norm_num
    rw [Ya,Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    have hs:=Zj (12) (9) (-7) (((80621568:ℝ)/78125)) (by norm_num)
    have hr:=(Zi (r:=(1031:ℝ)) (s:=((80621568:ℝ)/78125)) (by norm_num) (by norm_num)).2
    norm_num only [Nat.cast_ofNat]; linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hP2:1/(8*Real.pi) ≤ ((39789:ℝ)/1000000):=by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1]
  have hP1:(((1817:ℝ)/500) - ((11077:ℝ)/2500))/(2*Real.pi) - 0.208 ≤ (-(167407:ℝ)/500000):=by
    have h1:(((1817:ℝ)/500) - ((11077:ℝ)/2500))/(2*Real.pi) ≤ (((1817:ℝ)/500) - ((11077:ℝ)/2500))/(2*(3.141593:ℝ)):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  have hP0:(((44309:ℝ)/10000)^2/2 - ((1817:ℝ)/500)*((11077:ℝ)/2500))/Real.pi + 0.416*((44309:ℝ)/10000) + 1.922*((1817:ℝ)/500) + 11.232 ≤ ((11287:ℝ)/625):=by
    have h1:(((44309:ℝ)/10000)^2/2 - ((1817:ℝ)/500)*((11077:ℝ)/2500))/Real.pi ≤ (((44309:ℝ)/10000)^2/2 - ((1817:ℝ)/500)*((11077:ℝ)/2500))/(3.141593:ℝ):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  exact Q2 (d:=65) (a:=a) (X:=1031000000000) (c:=168) (L_avg:=((1817:ℝ)/500))
    (A2:=((199:ℝ)/5000)) (A1:=(-(3279:ℝ)/10000)) (A0:=((211893:ℝ)/10000))
    (u_hi:=((34577:ℝ)/1250)) (s_lo:=1015381)
    (by decide) (by decide) ha (by decide) (by norm_num) (by norm_num) (by norm_num) Z7
    (by norm_num) (by norm_num) hu_hi (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun u h1 h2 => by nlinarith [sq_nonneg u])
    (by norm_num)
    (QS (ex0:=((179:ℝ)/5000000)) (ex1:=((31:ℝ)/2500000))
      hφ (by norm_num) (by norm_num) (by norm_num) (by norm_num) hbeta (by norm_num) (by norm_num)
      hld (by norm_num) hP2 hP1 hP0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun u hu => by nlinarith [sq_nonneg u])) n hn
theorem tail_67 (a n:ℕ) (ha:a.Coprime 67) (hn:Xcut64 67 ≤ n) :
    |∑ k ∈ Finset.range (n+1) with k % 67 = a % 67, ArithmeticFunction.vonMangoldt k -
      (n:ℝ)/((67:ℕ).totient:ℝ)| ≤ (n:ℝ)/(862*Real.log (n:ℝ)) := by
  have h2:=Y3; have h3:=Y8; have h5:=Y5; have hpi:=QN
  have hφN:Nat.totient 67 = 66:=by decide
  have hφ:((67:ℕ).totient:ℝ) = 66:=by rw [hφN]; norm_num
  have Z7:(∑ χ:DirichletCharacter ℂ 67,Real.log (χ.conductor:ℝ)) ≤ (((67:ℕ).totient:ℝ) - 1)*((42047:ℝ)/10000):=by
    have hl_dvd:∀ pm ∈ ([(67,1)]:List (ℕ × ℕ)),0 < pm.2 ∧ pm.2 ∣ 67:=by
      intro pm hpm; simp only [List.mem_cons,List.not_mem_nil,or_false] at hpm
      rcases hpm with rfl; decide
    have hlog:∀ q:ℕ,0 < q → q ∣ 67 → Real.log (q:ℝ) = (([(67,1)]:List (ℕ × ℕ)).map (fun pm =>if ¬ q ∣ pm.2 then Real.log (pm.1:ℝ) else 0)).sum:=by
      intro q hq0 hqd
      have hq_le:q ≤ 67:=Nat.le_of_dvd (by decide) hqd
      have hcases:q = 1 ∨ q = 67:=by
        have:∀ k ∈ Finset.Icc 1 67,k ∣ 67 → k = 1 ∨ k = 67:=by decide
        exact this q (Finset.mem_Icc.mpr ⟨hq0,hq_le⟩) hqd
      rcases hcases with rfl | rfl
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
    have ZM:=Q1 (d:=67) [(67,1)] hl_dvd hlog
    rw [ZM,hφ]
    have htot1:Nat.totient 1 = 1:=by decide
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,hφN,htot1]
    have hp67:=plog_67
    norm_num; linarith only [hp67]
  have hbeta:((9507:ℝ)/2000) ≤ Real.log ((232:ℝ)/2) ∧ Real.log ((232:ℝ)/2) ≤ ((2971:ℝ)/625):=by
    rw [show (232:ℝ)/2 = (116:ℝ) by norm_num]
    have hs:=Zj (23) (3) (-9) (((226492416:ℝ)/1953125)) (by norm_num)
    have hr:=Zi (r:=(116:ℝ)) (s:=((226492416:ℝ)/1953125)) (by norm_num) (by norm_num)
    constructor <;> linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr.1,hr.2]
  have hld:Real.log (67:ℝ) ≤ ((42047:ℝ)/10000):=by
    have hs:=Zj (-3) (-6) (8) (((390625:ℝ)/5832)) (by norm_num)
    have hr:=(Zi (r:=(67:ℝ)) (s:=((390625:ℝ)/5832)) (by norm_num) (by norm_num)).2
    linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hu_hi:Real.log ((1125000000000:ℕ):ℝ) ≤ ((277489:ℝ)/10000):=by
    have Ya:((1125000000000:ℕ):ℝ) = (2:ℝ)^(9:ℕ)*(5:ℝ)^(9:ℕ)*(1125:ℝ):=by norm_num
    rw [Ya,Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    have hs:=Zj (0) (2) (3) (((1125:ℝ)/1)) (by norm_num)
    have hr:=(Zi (r:=(1125:ℝ)) (s:=((1125:ℝ)/1)) (by norm_num) (by norm_num)).2
    norm_num only [Nat.cast_ofNat]; linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hP2:1/(8*Real.pi) ≤ ((39789:ℝ)/1000000):=by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1]
  have hP1:(((42047:ℝ)/10000) - ((9507:ℝ)/2000))/(2*Real.pi) - 0.208 ≤ (-(18459:ℝ)/62500):=by
    have h1:(((42047:ℝ)/10000) - ((9507:ℝ)/2000))/(2*Real.pi) ≤ (((42047:ℝ)/10000) - ((9507:ℝ)/2000))/(2*(3.141593:ℝ)):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  have hP0:(((2971:ℝ)/625)^2/2 - ((42047:ℝ)/10000)*((9507:ℝ)/2000))/Real.pi + 0.416*((2971:ℝ)/625) + 1.922*((42047:ℝ)/10000) + 11.232 ≤ ((463131:ℝ)/25000):=by
    have h1:(((2971:ℝ)/625)^2/2 - ((42047:ℝ)/10000)*((9507:ℝ)/2000))/Real.pi ≤ (((2971:ℝ)/625)^2/2 - ((42047:ℝ)/10000)*((9507:ℝ)/2000))/(3.141593:ℝ):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  exact Q2 (d:=67) (a:=a) (X:=1125000000000) (c:=232) (L_avg:=((42047:ℝ)/10000))
    (A2:=((199:ℝ)/5000)) (A1:=(-(7273:ℝ)/25000)) (A0:=((108831:ℝ)/5000))
    (u_hi:=((277489:ℝ)/10000)) (s_lo:=1060660)
    (by decide) (by decide) ha (by decide) (by norm_num) (by norm_num) (by norm_num) Z7
    (by norm_num) (by norm_num) hu_hi (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun u h1 h2 => by nlinarith [sq_nonneg u])
    (by norm_num)
    (QS (ex0:=((383:ℝ)/10000000)) (ex1:=((31:ℝ)/2500000))
      hφ (by norm_num) (by norm_num) (by norm_num) (by norm_num) hbeta (by norm_num) (by norm_num)
      hld (by norm_num) hP2 hP1 hP0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun u hu => by nlinarith [sq_nonneg u])) n hn
theorem tail_68 (a n:ℕ) (ha:a.Coprime 68) (hn:Xcut64 68 ≤ n) :
    |∑ k ∈ Finset.range (n+1) with k % 68 = a % 68, ArithmeticFunction.vonMangoldt k -
      (n:ℝ)/((68:ℕ).totient:ℝ)| ≤ (n:ℝ)/(862*Real.log (n:ℝ)) := by
  have h2:=Y3; have h3:=Y8; have h5:=Y5; have hpi:=QN
  have hφN:Nat.totient 68 = 32:=by decide
  have hφ:((68:ℕ).totient:ℝ) = 32:=by rw [hφN]; norm_num
  have Z7:(∑ χ:DirichletCharacter ℂ 68,Real.log (χ.conductor:ℝ)) ≤ (((68:ℕ).totient:ℝ) - 1)*((17287:ℝ)/5000):=by
    have hl_dvd:∀ pm ∈ ([(2,34),(2,17),(17,4)]:List (ℕ × ℕ)),0 < pm.2 ∧ pm.2 ∣ 68:=by
      intro pm hpm; simp only [List.mem_cons,List.not_mem_nil,or_false] at hpm
      rcases hpm with rfl | rfl | rfl <;> decide
    have hlog:∀ q:ℕ,0 < q → q ∣ 68 → Real.log (q:ℝ) = (([(2,34),(2,17),(17,4)]:List (ℕ × ℕ)).map (fun pm =>if ¬ q ∣ pm.2 then Real.log (pm.1:ℝ) else 0)).sum:=by
      intro q hq0 hqd
      have hq_le:q ≤ 68:=Nat.le_of_dvd (by decide) hqd
      have hcases:q = 1 ∨ q = 2 ∨ q = 4 ∨ q = 17 ∨ q = 34 ∨ q = 68:=by
        have:∀ k ∈ Finset.Icc 1 68,k ∣ 68 → k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 17 ∨ k = 34 ∨ k = 68:=by decide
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
        have hfac:(34:ℝ) = (2:ℝ)*(17:ℝ):=by norm_num
        norm_num; rw [hfac]
        repeat rw [Real.log_mul (by positivity) (by positivity)]
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        have hfac:(68:ℝ) = (2:ℝ)*(2:ℝ)*(17:ℝ):=by norm_num
        norm_num; rw [hfac]
        repeat rw [Real.log_mul (by positivity) (by positivity)]
        ring
    have ZM:=Q1 (d:=68) [(2,34),(2,17),(17,4)] hl_dvd hlog
    rw [ZM,hφ]
    have htot4:Nat.totient 4 = 2:=by decide
    have htot17:Nat.totient 17 = 16:=by decide
    have htot34:Nat.totient 34 = 16:=by decide
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,hφN,htot4,htot17,htot34]
    have hp2:=plog_2; have hp17:=plog_17
    norm_num; linarith only [hp2,hp17]
  have hbeta:((40253:ℝ)/10000) ≤ Real.log ((112:ℝ)/2) ∧ Real.log ((112:ℝ)/2) ≤ ((20127:ℝ)/5000):=by
    rw [show (112:ℝ)/2 = (56:ℝ) by norm_num]
    have hs:=Zj (4) (7) (-4) (((34992:ℝ)/625)) (by norm_num)
    have hr:=Zi (r:=(56:ℝ)) (s:=((34992:ℝ)/625)) (by norm_num) (by norm_num)
    constructor <;> linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr.1,hr.2]
  have hld:Real.log (68:ℝ) ≤ ((10549:ℝ)/2500):=by
    have hs:=Zj (1) (12) (-6) (((1062882:ℝ)/15625)) (by norm_num)
    have hr:=(Zi (r:=(68:ℝ)) (s:=((1062882:ℝ)/15625)) (by norm_num) (by norm_num)).2
    linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hu_hi:Real.log ((1062000000000:ℕ):ℝ) ≤ ((17307:ℝ)/625):=by
    have Ya:((1062000000000:ℕ):ℝ) = (2:ℝ)^(9:ℕ)*(5:ℝ)^(9:ℕ)*(1062:ℝ):=by norm_num
    rw [Ya,Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    have hs:=Zj (13) (4) (-4) (((663552:ℝ)/625)) (by norm_num)
    have hr:=(Zi (r:=(1062:ℝ)) (s:=((663552:ℝ)/625)) (by norm_num) (by norm_num)).2
    norm_num only [Nat.cast_ofNat]; linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hP2:1/(8*Real.pi) ≤ ((39789:ℝ)/1000000):=by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1]
  have hP1:(((17287:ℝ)/5000) - ((40253:ℝ)/10000))/(2*Real.pi) - 0.208 ≤ (-(18649:ℝ)/62500):=by
    have h1:(((17287:ℝ)/5000) - ((40253:ℝ)/10000))/(2*Real.pi) ≤ (((17287:ℝ)/5000) - ((40253:ℝ)/10000))/(2*(3.141593:ℝ)):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  have hP0:(((20127:ℝ)/5000)^2/2 - ((17287:ℝ)/5000)*((40253:ℝ)/10000))/Real.pi + 0.416*((20127:ℝ)/5000) + 1.922*((17287:ℝ)/5000) + 11.232 ≤ ((1770067:ℝ)/100000):=by
    have h1:(((20127:ℝ)/5000)^2/2 - ((17287:ℝ)/5000)*((40253:ℝ)/10000))/Real.pi ≤ (((20127:ℝ)/5000)^2/2 - ((17287:ℝ)/5000)*((40253:ℝ)/10000))/(3.141593:ℝ):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  exact Q2 (d:=68) (a:=a) (X:=1062000000000) (c:=112) (L_avg:=((17287:ℝ)/5000))
    (A2:=((199:ℝ)/5000)) (A1:=(-(28911:ℝ)/100000)) (A0:=((206537:ℝ)/10000))
    (u_hi:=((17307:ℝ)/625)) (s_lo:=1030533)
    (by decide) (by decide) ha (by decide) (by norm_num) (by norm_num) (by norm_num) Z7
    (by norm_num) (by norm_num) hu_hi (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun u h1 h2 => by nlinarith [sq_nonneg u])
    (by norm_num)
    (QS (ex0:=((7:ℝ)/200000)) (ex1:=((31:ℝ)/2500000))
      hφ (by norm_num) (by norm_num) (by norm_num) (by norm_num) hbeta (by norm_num) (by norm_num)
      hld (by norm_num) hP2 hP1 hP0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun u hu => by nlinarith [sq_nonneg u])) n hn
theorem tail_69 (a n:ℕ) (ha:a.Coprime 69) (hn:Xcut64 69 ≤ n) :
    |∑ k ∈ Finset.range (n+1) with k % 69 = a % 69, ArithmeticFunction.vonMangoldt k -
      (n:ℝ)/((69:ℕ).totient:ℝ)| ≤ (n:ℝ)/(862*Real.log (n:ℝ)) := by
  have h2:=Y3; have h3:=Y8; have h5:=Y5; have hpi:=QN
  have hφN:Nat.totient 69 = 44:=by decide
  have hφ:((69:ℕ).totient:ℝ) = 44:=by rw [hφN]; norm_num
  have Z7:(∑ χ:DirichletCharacter ℂ 69,Real.log (χ.conductor:ℝ)) ≤ (((69:ℕ).totient:ℝ) - 1)*((36247:ℝ)/10000):=by
    have hl_dvd:∀ pm ∈ ([(3,23),(23,3)]:List (ℕ × ℕ)),0 < pm.2 ∧ pm.2 ∣ 69:=by
      intro pm hpm; simp only [List.mem_cons,List.not_mem_nil,or_false] at hpm
      rcases hpm with rfl | rfl <;> decide
    have hlog:∀ q:ℕ,0 < q → q ∣ 69 → Real.log (q:ℝ) = (([(3,23),(23,3)]:List (ℕ × ℕ)).map (fun pm =>if ¬ q ∣ pm.2 then Real.log (pm.1:ℝ) else 0)).sum:=by
      intro q hq0 hqd
      have hq_le:q ≤ 69:=Nat.le_of_dvd (by decide) hqd
      have hcases:q = 1 ∨ q = 3 ∨ q = 23 ∨ q = 69:=by
        have:∀ k ∈ Finset.Icc 1 69,k ∣ 69 → k = 1 ∨ k = 3 ∨ k = 23 ∨ k = 69:=by decide
        exact this q (Finset.mem_Icc.mpr ⟨hq0,hq_le⟩) hqd
      rcases hcases with rfl | rfl | rfl | rfl
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        have hfac:(69:ℝ) = (3:ℝ)*(23:ℝ):=by norm_num
        norm_num; rw [hfac]
        repeat rw [Real.log_mul (by positivity) (by positivity)]
    have ZM:=Q1 (d:=69) [(3,23),(23,3)] hl_dvd hlog
    rw [ZM,hφ]
    have htot3:Nat.totient 3 = 2:=by decide
    have htot23:Nat.totient 23 = 22:=by decide
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,hφN,htot3,htot23]
    have hp3:=plog_3; have hp23:=plog_23
    norm_num; linarith only [hp3,hp23]
  have hbeta:((21719:ℝ)/5000) ≤ Real.log ((154:ℝ)/2) ∧ Real.log ((154:ℝ)/2) ≤ ((43439:ℝ)/10000):=by
    rw [show (154:ℝ)/2 = (77:ℝ) by norm_num]
    have hs:=Zj (16) (-12) (4) (((40960000:ℝ)/531441)) (by norm_num)
    have hr:=Zi (r:=(77:ℝ)) (s:=((40960000:ℝ)/531441)) (by norm_num) (by norm_num)
    constructor <;> linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr.1,hr.2]
  have hld:Real.log (69:ℝ) ≤ ((21171:ℝ)/5000):=by
    have hs:=Zj (21) (-5) (-3) (((2097152:ℝ)/30375)) (by norm_num)
    have hr:=(Zi (r:=(69:ℝ)) (s:=((2097152:ℝ)/30375)) (by norm_num) (by norm_num)).2
    linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hu_hi:Real.log ((1046000000000:ℕ):ℝ) ≤ ((6919:ℝ)/250):=by
    have Ya:((1046000000000:ℕ):ℝ) = (2:ℝ)^(9:ℕ)*(5:ℝ)^(9:ℕ)*(1046:ℝ):=by norm_num
    rw [Ya,Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    have hs:=Zj (23) (5) (-9) (((2038431744:ℝ)/1953125)) (by norm_num)
    have hr:=(Zi (r:=(1046:ℝ)) (s:=((2038431744:ℝ)/1953125)) (by norm_num) (by norm_num)).2
    norm_num only [Nat.cast_ofNat]; linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hP2:1/(8*Real.pi) ≤ ((39789:ℝ)/1000000):=by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1]
  have hP1:(((36247:ℝ)/10000) - ((21719:ℝ)/5000))/(2*Real.pi) - 0.208 ≤ (-(20153:ℝ)/62500):=by
    have h1:(((36247:ℝ)/10000) - ((21719:ℝ)/5000))/(2*Real.pi) ≤ (((36247:ℝ)/10000) - ((21719:ℝ)/5000))/(2*(3.141593:ℝ)):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  have hP0:(((43439:ℝ)/10000)^2/2 - ((36247:ℝ)/10000)*((21719:ℝ)/5000))/Real.pi + 0.416*((43439:ℝ)/10000) + 1.922*((36247:ℝ)/10000) + 11.232 ≤ ((1799713:ℝ)/100000):=by
    have h1:(((43439:ℝ)/10000)^2/2 - ((36247:ℝ)/10000)*((21719:ℝ)/5000))/Real.pi ≤ (((43439:ℝ)/10000)^2/2 - ((36247:ℝ)/10000)*((21719:ℝ)/5000))/(3.141593:ℝ):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  exact Q2 (d:=69) (a:=a) (X:=1046000000000) (c:=154) (L_avg:=((36247:ℝ)/10000))
    (A2:=((199:ℝ)/5000)) (A1:=(-(15759:ℝ)/50000)) (A0:=((13184:ℝ)/625))
    (u_hi:=((6919:ℝ)/250)) (s_lo:=1022741)
    (by decide) (by decide) ha (by decide) (by norm_num) (by norm_num) (by norm_num) Z7
    (by norm_num) (by norm_num) hu_hi (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun u h1 h2 => by nlinarith [sq_nonneg u])
    (by norm_num)
    (QS (ex0:=((179:ℝ)/5000000)) (ex1:=((1:ℝ)/80000))
      hφ (by norm_num) (by norm_num) (by norm_num) (by norm_num) hbeta (by norm_num) (by norm_num)
      hld (by norm_num) hP2 hP1 hP0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun u hu => by nlinarith [sq_nonneg u])) n hn
theorem tail_71 (a n:ℕ) (ha:a.Coprime 71) (hn:Xcut64 71 ≤ n) :
    |∑ k ∈ Finset.range (n+1) with k % 71 = a % 71, ArithmeticFunction.vonMangoldt k -
      (n:ℝ)/((71:ℕ).totient:ℝ)| ≤ (n:ℝ)/(862*Real.log (n:ℝ)) := by
  have h2:=Y3; have h3:=Y8; have h5:=Y5; have hpi:=QN
  have hφN:Nat.totient 71 = 70:=by decide
  have hφ:((71:ℕ).totient:ℝ) = 70:=by rw [hφN]; norm_num
  have Z7:(∑ χ:DirichletCharacter ℂ 71,Real.log (χ.conductor:ℝ)) ≤ (((71:ℕ).totient:ℝ) - 1)*((42627:ℝ)/10000):=by
    have hl_dvd:∀ pm ∈ ([(71,1)]:List (ℕ × ℕ)),0 < pm.2 ∧ pm.2 ∣ 71:=by
      intro pm hpm; simp only [List.mem_cons,List.not_mem_nil,or_false] at hpm
      rcases hpm with rfl; decide
    have hlog:∀ q:ℕ,0 < q → q ∣ 71 → Real.log (q:ℝ) = (([(71,1)]:List (ℕ × ℕ)).map (fun pm =>if ¬ q ∣ pm.2 then Real.log (pm.1:ℝ) else 0)).sum:=by
      intro q hq0 hqd
      have hq_le:q ≤ 71:=Nat.le_of_dvd (by decide) hqd
      have hcases:q = 1 ∨ q = 71:=by
        have:∀ k ∈ Finset.Icc 1 71,k ∣ 71 → k = 1 ∨ k = 71:=by decide
        exact this q (Finset.mem_Icc.mpr ⟨hq0,hq_le⟩) hqd
      rcases hcases with rfl | rfl
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
    have ZM:=Q1 (d:=71) [(71,1)] hl_dvd hlog
    rw [ZM,hφ]
    have htot1:Nat.totient 1 = 1:=by decide
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,hφN,htot1]
    have hp71:=plog_71
    norm_num; linarith only [hp71]
  have hbeta:((1201:ℝ)/250) ≤ Real.log ((244:ℝ)/2) ∧ Real.log ((244:ℝ)/2) ≤ ((48041:ℝ)/10000):=by
    rw [show (244:ℝ)/2 = (122:ℝ) by norm_num]
    have hs:=Zj (8) (-8) (5) (((800000:ℝ)/6561)) (by norm_num)
    have hr:=Zi (r:=(122:ℝ)) (s:=((800000:ℝ)/6561)) (by norm_num) (by norm_num)
    constructor <;> linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr.1,hr.2]
  have hld:Real.log (71:ℝ) ≤ ((42627:ℝ)/10000):=by
    have hs:=Zj (22) (-10) (0) (((4194304:ℝ)/59049)) (by norm_num)
    have hr:=(Zi (r:=(71:ℝ)) (s:=((4194304:ℝ)/59049)) (by norm_num) (by norm_num)).2
    linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hu_hi:Real.log ((1129000000000:ℕ):ℝ) ≤ ((69381:ℝ)/2500):=by
    have Ya:((1129000000000:ℕ):ℝ) = (2:ℝ)^(9:ℕ)*(5:ℝ)^(9:ℕ)*(1129:ℝ):=by norm_num
    rw [Ya,Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    have hs:=Zj (9) (-11) (8) (((200000000:ℝ)/177147)) (by norm_num)
    have hr:=(Zi (r:=(1129:ℝ)) (s:=((200000000:ℝ)/177147)) (by norm_num) (by norm_num)).2
    norm_num only [Nat.cast_ofNat]; linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hP2:1/(8*Real.pi) ≤ ((39789:ℝ)/1000000):=by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1]
  have hP1:(((42627:ℝ)/10000) - ((1201:ℝ)/250))/(2*Real.pi) - 0.208 ≤ (-(5883:ℝ)/20000):=by
    have h1:(((42627:ℝ)/10000) - ((1201:ℝ)/250))/(2*Real.pi) ≤ (((42627:ℝ)/10000) - ((1201:ℝ)/250))/(2*(3.141593:ℝ)):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  have hP0:(((48041:ℝ)/10000)^2/2 - ((42627:ℝ)/10000)*((1201:ℝ)/250))/Real.pi + 0.416*((48041:ℝ)/10000) + 1.922*((42627:ℝ)/10000) + 11.232 ≤ ((928913:ℝ)/50000):=by
    have h1:(((48041:ℝ)/10000)^2/2 - ((42627:ℝ)/10000)*((1201:ℝ)/250))/Real.pi ≤ (((48041:ℝ)/10000)^2/2 - ((42627:ℝ)/10000)*((1201:ℝ)/250))/(3.141593:ℝ):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  exact Q2 (d:=71) (a:=a) (X:=1129000000000) (c:=244) (L_avg:=((42627:ℝ)/10000))
    (A2:=((199:ℝ)/5000)) (A1:=(-(29:ℝ)/100)) (A0:=((4361:ℝ)/200))
    (u_hi:=((69381:ℝ)/2500)) (s_lo:=1062544)
    (by decide) (by decide) ha (by decide) (by norm_num) (by norm_num) (by norm_num) Z7
    (by norm_num) (by norm_num) hu_hi (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun u h1 h2 => by nlinarith [sq_nonneg u])
    (by norm_num)
    (QS (ex0:=((193:ℝ)/5000000)) (ex1:=((1:ℝ)/80000))
      hφ (by norm_num) (by norm_num) (by norm_num) (by norm_num) hbeta (by norm_num) (by norm_num)
      hld (by norm_num) hP2 hP1 hP0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun u hu => by nlinarith [sq_nonneg u])) n hn
theorem tail_72 (a n:ℕ) (ha:a.Coprime 72) (hn:Xcut64 72 ≤ n) :
    |∑ k ∈ Finset.range (n+1) with k % 72 = a % 72, ArithmeticFunction.vonMangoldt k -
      (n:ℝ)/((72:ℕ).totient:ℝ)| ≤ (n:ℝ)/(862*Real.log (n:ℝ)) := by
  have h2:=Y3; have h3:=Y8; have h5:=Y5; have hpi:=QN
  have hφN:Nat.totient 72 = 24:=by decide
  have hφ:((72:ℕ).totient:ℝ) = 24:=by rw [hφN]; norm_num
  have Z7:(∑ χ:DirichletCharacter ℂ 72,Real.log (χ.conductor:ℝ)) ≤ (((72:ℕ).totient:ℝ) - 1)*((15831:ℝ)/5000):=by
    have hl_dvd:∀ pm ∈ ([(2,36),(2,18),(2,9),(3,24),(3,8)]:List (ℕ × ℕ)),0 < pm.2 ∧ pm.2 ∣ 72:=by
      intro pm hpm; simp only [List.mem_cons,List.not_mem_nil,or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl <;> decide
    have hlog:∀ q:ℕ,0 < q → q ∣ 72 → Real.log (q:ℝ) = (([(2,36),(2,18),(2,9),(3,24),(3,8)]:List (ℕ × ℕ)).map (fun pm =>if ¬ q ∣ pm.2 then Real.log (pm.1:ℝ) else 0)).sum:=by
      intro q hq0 hqd
      have hq_le:q ≤ 72:=Nat.le_of_dvd (by decide) hqd
      have hcases:q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 6 ∨ q = 8 ∨ q = 9 ∨ q = 12 ∨ q = 18 ∨ q = 24 ∨ q = 36 ∨ q = 72:=by
        have:∀ k ∈ Finset.Icc 1 72,k ∣ 72 → k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 6 ∨ k = 8 ∨ k = 9 ∨ k = 12 ∨ k = 18 ∨ k = 24 ∨ k = 36 ∨ k = 72:=by decide
        exact this q (Finset.mem_Icc.mpr ⟨hq0,hq_le⟩) hqd
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
        have hfac:(24:ℝ) = (2:ℝ)*(2:ℝ)*(2:ℝ)*(3:ℝ):=by norm_num
        norm_num; rw [hfac]
        repeat rw [Real.log_mul (by positivity) (by positivity)]
        ring
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        have hfac:(36:ℝ) = (2:ℝ)*(2:ℝ)*(3:ℝ)*(3:ℝ):=by norm_num
        norm_num; rw [hfac]
        repeat rw [Real.log_mul (by positivity) (by positivity)]
        ring
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        have hfac:(72:ℝ) = (2:ℝ)*(2:ℝ)*(2:ℝ)*(3:ℝ)*(3:ℝ):=by norm_num
        norm_num; rw [hfac]
        repeat rw [Real.log_mul (by positivity) (by positivity)]
        ring
    have ZM:=Q1 (d:=72) [(2,36),(2,18),(2,9),(3,24),(3,8)] hl_dvd hlog
    rw [ZM,hφ]
    have htot8:Nat.totient 8 = 4:=by decide
    have htot9:Nat.totient 9 = 6:=by decide
    have htot18:Nat.totient 18 = 6:=by decide
    have htot24:Nat.totient 24 = 8:=by decide
    have htot36:Nat.totient 36 = 12:=by decide
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,hφN,htot8,htot9,htot18,htot24,htot36]
    have hp2:=plog_2; have hp3:=plog_3
    norm_num; linarith only [hp2,hp3]
  have hbeta:((2336:ℝ)/625) ≤ Real.log ((84:ℝ)/2) ∧ Real.log ((84:ℝ)/2) ≤ ((37377:ℝ)/10000):=by
    rw [show (84:ℝ)/2 = (42:ℝ) by norm_num]
    have hs:=Zj (2) (8) (-4) (((26244:ℝ)/625)) (by norm_num)
    have hr:=Zi (r:=(42:ℝ)) (s:=((26244:ℝ)/625)) (by norm_num) (by norm_num)
    constructor <;> linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr.1,hr.2]
  have hld:Real.log (72:ℝ) ≤ ((42767:ℝ)/10000):=by
    have hs:=Zj (3) (2) (0) (((72:ℝ)/1)) (by norm_num)
    have hr:=(Zi (r:=(72:ℝ)) (s:=((72:ℝ)/1)) (by norm_num) (by norm_num)).2
    linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hu_hi:Real.log ((1035000000000:ℕ):ℝ) ≤ ((55331:ℝ)/2000):=by
    have Ya:((1035000000000:ℕ):ℝ) = (2:ℝ)^(9:ℕ)*(5:ℝ)^(9:ℕ)*(1035:ℝ):=by norm_num
    rw [Ya,Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    have hs:=Zj (21) (-4) (-2) (((2097152:ℝ)/2025)) (by norm_num)
    have hr:=(Zi (r:=(1035:ℝ)) (s:=((2097152:ℝ)/2025)) (by norm_num) (by norm_num)).2
    norm_num only [Nat.cast_ofNat]; linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hP2:1/(8*Real.pi) ≤ ((39789:ℝ)/1000000):=by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1]
  have hP1:(((15831:ℝ)/5000) - ((2336:ℝ)/625))/(2*Real.pi) - 0.208 ≤ (-(298941:ℝ)/1000000):=by
    have h1:(((15831:ℝ)/5000) - ((2336:ℝ)/625))/(2*Real.pi) ≤ (((15831:ℝ)/5000) - ((2336:ℝ)/625))/(2*(3.141593:ℝ)):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  have hP0:(((37377:ℝ)/10000)^2/2 - ((15831:ℝ)/5000)*((2336:ℝ)/625))/Real.pi + 0.416*((37377:ℝ)/10000) + 1.922*((15831:ℝ)/5000) + 11.232 ≤ ((1732891:ℝ)/100000):=by
    have h1:(((37377:ℝ)/10000)^2/2 - ((15831:ℝ)/5000)*((2336:ℝ)/625))/Real.pi ≤ (((37377:ℝ)/10000)^2/2 - ((15831:ℝ)/5000)*((2336:ℝ)/625))/(3.141593:ℝ):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  exact Q2 (d:=72) (a:=a) (X:=1035000000000) (c:=84) (L_avg:=((15831:ℝ)/5000))
    (A2:=((199:ℝ)/5000)) (A1:=(-(28653:ℝ)/100000)) (A0:=((201129:ℝ)/10000))
    (u_hi:=((55331:ℝ)/2000)) (s_lo:=1017349)
    (by decide) (by decide) ha (by decide) (by norm_num) (by norm_num) (by norm_num) Z7
    (by norm_num) (by norm_num) hu_hi (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun u h1 h2 => by nlinarith [sq_nonneg u])
    (by norm_num)
    (QS (ex0:=((337:ℝ)/10000000)) (ex1:=((1:ℝ)/80000))
      hφ (by norm_num) (by norm_num) (by norm_num) (by norm_num) hbeta (by norm_num) (by norm_num)
      hld (by norm_num) hP2 hP1 hP0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun u hu => by nlinarith [sq_nonneg u])) n hn
theorem tail_73 (a n:ℕ) (ha:a.Coprime 73) (hn:Xcut64 73 ≤ n) :
    |∑ k ∈ Finset.range (n+1) with k % 73 = a % 73, ArithmeticFunction.vonMangoldt k -
      (n:ℝ)/((73:ℕ).totient:ℝ)| ≤ (n:ℝ)/(862*Real.log (n:ℝ)) := by
  have h2:=Y3; have h3:=Y8; have h5:=Y5; have hpi:=QN
  have hφN:Nat.totient 73 = 72:=by decide
  have hφ:((73:ℕ).totient:ℝ) = 72:=by rw [hφN]; norm_num
  have Z7:(∑ χ:DirichletCharacter ℂ 73,Real.log (χ.conductor:ℝ)) ≤ (((73:ℕ).totient:ℝ) - 1)*((8581:ℝ)/2000):=by
    have hl_dvd:∀ pm ∈ ([(73,1)]:List (ℕ × ℕ)),0 < pm.2 ∧ pm.2 ∣ 73:=by
      intro pm hpm; simp only [List.mem_cons,List.not_mem_nil,or_false] at hpm
      rcases hpm with rfl; decide
    have hlog:∀ q:ℕ,0 < q → q ∣ 73 → Real.log (q:ℝ) = (([(73,1)]:List (ℕ × ℕ)).map (fun pm =>if ¬ q ∣ pm.2 then Real.log (pm.1:ℝ) else 0)).sum:=by
      intro q hq0 hqd
      have hq_le:q ≤ 73:=Nat.le_of_dvd (by decide) hqd
      have hcases:q = 1 ∨ q = 73:=by
        have:∀ k ∈ Finset.Icc 1 73,k ∣ 73 → k = 1 ∨ k = 73:=by decide
        exact this q (Finset.mem_Icc.mpr ⟨hq0,hq_le⟩) hqd
      rcases hcases with rfl | rfl
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
    have ZM:=Q1 (d:=73) [(73,1)] hl_dvd hlog
    rw [ZM,hφ]
    have htot1:Nat.totient 1 = 1:=by decide
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,hφN,htot1]
    have hp73:=plog_73
    norm_num; linarith only [hp73]
  have hbeta:((49199:ℝ)/10000) ≤ Real.log ((274:ℝ)/2) ∧ Real.log ((274:ℝ)/2) ≤ ((123:ℝ)/25):=by
    rw [show (274:ℝ)/2 = (137:ℝ) by norm_num]
    have hs:=Zj (5) (-6) (5) (((100000:ℝ)/729)) (by norm_num)
    have hr:=Zi (r:=(137:ℝ)) (s:=((100000:ℝ)/729)) (by norm_num) (by norm_num)
    constructor <;> linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr.1,hr.2]
  have hld:Real.log (73:ℝ) ≤ ((8581:ℝ)/2000):=by
    have hs:=Zj (-1) (6) (-1) (((729:ℝ)/10)) (by norm_num)
    have hr:=(Zi (r:=(73:ℝ)) (s:=((729:ℝ)/10)) (by norm_num) (by norm_num)).2
    linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hu_hi:Real.log ((1130000000000:ℕ):ℝ) ≤ ((277533:ℝ)/10000):=by
    have Ya:((1130000000000:ℕ):ℝ) = (2:ℝ)^(9:ℕ)*(5:ℝ)^(9:ℕ)*(1130:ℝ):=by norm_num
    rw [Ya,Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    have hs:=Zj (-6) (-3) (9) (((1953125:ℝ)/1728)) (by norm_num)
    have hr:=(Zi (r:=(1130:ℝ)) (s:=((1953125:ℝ)/1728)) (by norm_num) (by norm_num)).2
    norm_num only [Nat.cast_ofNat]; linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hP2:1/(8*Real.pi) ≤ ((39789:ℝ)/1000000):=by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1]
  have hP1:(((8581:ℝ)/2000) - ((49199:ℝ)/10000))/(2*Real.pi) - 0.208 ≤ (-(77043:ℝ)/250000):=by
    have h1:(((8581:ℝ)/2000) - ((49199:ℝ)/10000))/(2*Real.pi) ≤ (((8581:ℝ)/2000) - ((49199:ℝ)/10000))/(2*(3.141593:ℝ)):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  have hP0:(((123:ℝ)/25)^2/2 - ((8581:ℝ)/2000)*((49199:ℝ)/10000))/Real.pi + 0.416*((123:ℝ)/25) + 1.922*((8581:ℝ)/2000) + 11.232 ≤ ((233231:ℝ)/12500):=by
    have h1:(((123:ℝ)/25)^2/2 - ((8581:ℝ)/2000)*((49199:ℝ)/10000))/Real.pi ≤ (((123:ℝ)/25)^2/2 - ((8581:ℝ)/2000)*((49199:ℝ)/10000))/(3.141593:ℝ):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  exact Q2 (d:=73) (a:=a) (X:=1130000000000) (c:=274) (L_avg:=((8581:ℝ)/2000))
    (A2:=((199:ℝ)/5000)) (A1:=(-(6079:ℝ)/20000)) (A0:=((55529:ℝ)/2500))
    (u_hi:=((277533:ℝ)/10000)) (s_lo:=1063014)
    (by decide) (by decide) ha (by decide) (by norm_num) (by norm_num) (by norm_num) Z7
    (by norm_num) (by norm_num) hu_hi (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun u h1 h2 => by nlinarith [sq_nonneg u])
    (by norm_num)
    (QS (ex0:=((387:ℝ)/10000000)) (ex1:=((63:ℝ)/5000000))
      hφ (by norm_num) (by norm_num) (by norm_num) (by norm_num) hbeta (by norm_num) (by norm_num)
      hld (by norm_num) hP2 hP1 hP0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun u hu => by nlinarith [sq_nonneg u])) n hn
theorem tail_75 (a n:ℕ) (ha:a.Coprime 75) (hn:Xcut64 75 ≤ n) :
    |∑ k ∈ Finset.range (n+1) with k % 75 = a % 75, ArithmeticFunction.vonMangoldt k -
      (n:ℝ)/((75:ℕ).totient:ℝ)| ≤ (n:ℝ)/(862*Real.log (n:ℝ)) := by
  have h2:=Y3; have h3:=Y8; have h5:=Y5; have hpi:=QN
  have hφN:Nat.totient 75 = 40:=by decide
  have hφ:((75:ℕ).totient:ℝ) = 40:=by rw [hφN]; norm_num
  have Z7:(∑ χ:DirichletCharacter ℂ 75,Real.log (χ.conductor:ℝ)) ≤ (((75:ℕ).totient:ℝ) - 1)*((17261:ℝ)/5000):=by
    have hl_dvd:∀ pm ∈ ([(3,25),(5,15),(5,3)]:List (ℕ × ℕ)),0 < pm.2 ∧ pm.2 ∣ 75:=by
      intro pm hpm; simp only [List.mem_cons,List.not_mem_nil,or_false] at hpm
      rcases hpm with rfl | rfl | rfl <;> decide
    have hlog:∀ q:ℕ,0 < q → q ∣ 75 → Real.log (q:ℝ) = (([(3,25),(5,15),(5,3)]:List (ℕ × ℕ)).map (fun pm =>if ¬ q ∣ pm.2 then Real.log (pm.1:ℝ) else 0)).sum:=by
      intro q hq0 hqd
      have hq_le:q ≤ 75:=Nat.le_of_dvd (by decide) hqd
      have hcases:q = 1 ∨ q = 3 ∨ q = 5 ∨ q = 15 ∨ q = 25 ∨ q = 75:=by
        have:∀ k ∈ Finset.Icc 1 75,k ∣ 75 → k = 1 ∨ k = 3 ∨ k = 5 ∨ k = 15 ∨ k = 25 ∨ k = 75:=by decide
        exact this q (Finset.mem_Icc.mpr ⟨hq0,hq_le⟩) hqd
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        have hfac:(15:ℝ) = (3:ℝ)*(5:ℝ):=by norm_num
        norm_num; rw [hfac]
        repeat rw [Real.log_mul (by positivity) (by positivity)]
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        have hfac:(25:ℝ) = (5:ℝ)*(5:ℝ):=by norm_num
        norm_num; rw [hfac]
        repeat rw [Real.log_mul (by positivity) (by positivity)]
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        have hfac:(75:ℝ) = (3:ℝ)*(5:ℝ)*(5:ℝ):=by norm_num
        norm_num; rw [hfac]
        repeat rw [Real.log_mul (by positivity) (by positivity)]
        ring
    have ZM:=Q1 (d:=75) [(3,25),(5,15),(5,3)] hl_dvd hlog
    rw [ZM,hφ]
    have htot3:Nat.totient 3 = 2:=by decide
    have htot15:Nat.totient 15 = 8:=by decide
    have htot25:Nat.totient 25 = 20:=by decide
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,hφN,htot3,htot15,htot25]
    have hp3:=plog_3; have hp5:=plog_5
    norm_num; linarith only [hp3,hp5]
  have hbeta:((10621:ℝ)/2500) ≤ Real.log ((140:ℝ)/2) ∧ Real.log ((140:ℝ)/2) ≤ ((8497:ℝ)/2000):=by
    rw [show (140:ℝ)/2 = (70:ℝ) by norm_num]
    have hs:=Zj (2) (7) (-3) (((8748:ℝ)/125)) (by norm_num)
    have hr:=Zi (r:=(70:ℝ)) (s:=((8748:ℝ)/125)) (by norm_num) (by norm_num)
    constructor <;> linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr.1,hr.2]
  have hld:Real.log (75:ℝ) ≤ ((1727:ℝ)/400):=by
    have hs:=Zj (0) (1) (2) (((75:ℝ)/1)) (by norm_num)
    have hr:=(Zi (r:=(75:ℝ)) (s:=((75:ℝ)/1)) (by norm_num) (by norm_num)).2
    linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hu_hi:Real.log ((1017000000000:ℕ):ℝ) ≤ ((276479:ℝ)/10000):=by
    have Ya:((1017000000000:ℕ):ℝ) = (2:ℝ)^(9:ℕ)*(5:ℝ)^(9:ℕ)*(1017:ℝ):=by norm_num
    rw [Ya,Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    have hs:=Zj (-7) (-1) (8) (((390625:ℝ)/384)) (by norm_num)
    have hr:=(Zi (r:=(1017:ℝ)) (s:=((390625:ℝ)/384)) (by norm_num) (by norm_num)).2
    norm_num only [Nat.cast_ofNat]; linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hP2:1/(8*Real.pi) ≤ ((39789:ℝ)/1000000):=by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1]
  have hP1:(((17261:ℝ)/5000) - ((10621:ℝ)/2500))/(2*Real.pi) - 0.208 ≤ (-(334719:ℝ)/1000000):=by
    have h1:(((17261:ℝ)/5000) - ((10621:ℝ)/2500))/(2*Real.pi) ≤ (((17261:ℝ)/5000) - ((10621:ℝ)/2500))/(2*(3.141593:ℝ)):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  have hP0:(((8497:ℝ)/2000)^2/2 - ((17261:ℝ)/5000)*((10621:ℝ)/2500))/Real.pi + 0.416*((8497:ℝ)/2000) + 1.922*((17261:ℝ)/5000) + 11.232 ≤ ((891939:ℝ)/50000):=by
    have h1:(((8497:ℝ)/2000)^2/2 - ((17261:ℝ)/5000)*((10621:ℝ)/2500))/Real.pi ≤ (((8497:ℝ)/2000)^2/2 - ((17261:ℝ)/5000)*((10621:ℝ)/2500))/(3.141593:ℝ):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  exact Q2 (d:=75) (a:=a) (X:=1017000000000) (c:=140) (L_avg:=((17261:ℝ)/5000))
    (A2:=((199:ℝ)/5000)) (A1:=(-(32641:ℝ)/100000)) (A0:=((208991:ℝ)/10000))
    (u_hi:=((276479:ℝ)/10000)) (s_lo:=1008464)
    (by decide) (by decide) ha (by decide) (by norm_num) (by norm_num) (by norm_num) Z7
    (by norm_num) (by norm_num) hu_hi (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun u h1 h2 => by nlinarith [sq_nonneg u])
    (by norm_num)
    (QS (ex0:=((7:ℝ)/200000)) (ex1:=((63:ℝ)/5000000))
      hφ (by norm_num) (by norm_num) (by norm_num) (by norm_num) hbeta (by norm_num) (by norm_num)
      hld (by norm_num) hP2 hP1 hP0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun u hu => by nlinarith [sq_nonneg u])) n hn
theorem tail_76 (a n:ℕ) (ha:a.Coprime 76) (hn:Xcut64 76 ≤ n) :
    |∑ k ∈ Finset.range (n+1) with k % 76 = a % 76, ArithmeticFunction.vonMangoldt k -
      (n:ℝ)/((76:ℕ).totient:ℝ)| ≤ (n:ℝ)/(862*Real.log (n:ℝ)) := by
  have h2:=Y3; have h3:=Y8; have h5:=Y5; have hpi:=QN
  have hφN:Nat.totient 76 = 36:=by decide
  have hφ:((76:ℕ).totient:ℝ) = 36:=by rw [hφN]; norm_num
  have Z7:(∑ χ:DirichletCharacter ℂ 76,Real.log (χ.conductor:ℝ)) ≤ (((76:ℕ).totient:ℝ) - 1)*((35733:ℝ)/10000):=by
    have hl_dvd:∀ pm ∈ ([(2,38),(2,19),(19,4)]:List (ℕ × ℕ)),0 < pm.2 ∧ pm.2 ∣ 76:=by
      intro pm hpm; simp only [List.mem_cons,List.not_mem_nil,or_false] at hpm
      rcases hpm with rfl | rfl | rfl <;> decide
    have hlog:∀ q:ℕ,0 < q → q ∣ 76 → Real.log (q:ℝ) = (([(2,38),(2,19),(19,4)]:List (ℕ × ℕ)).map (fun pm =>if ¬ q ∣ pm.2 then Real.log (pm.1:ℝ) else 0)).sum:=by
      intro q hq0 hqd
      have hq_le:q ≤ 76:=Nat.le_of_dvd (by decide) hqd
      have hcases:q = 1 ∨ q = 2 ∨ q = 4 ∨ q = 19 ∨ q = 38 ∨ q = 76:=by
        have:∀ k ∈ Finset.Icc 1 76,k ∣ 76 → k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 19 ∨ k = 38 ∨ k = 76:=by decide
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
        have hfac:(38:ℝ) = (2:ℝ)*(19:ℝ):=by norm_num
        norm_num; rw [hfac]
        repeat rw [Real.log_mul (by positivity) (by positivity)]
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        have hfac:(76:ℝ) = (2:ℝ)*(2:ℝ)*(19:ℝ):=by norm_num
        norm_num; rw [hfac]
        repeat rw [Real.log_mul (by positivity) (by positivity)]
        ring
    have ZM:=Q1 (d:=76) [(2,38),(2,19),(19,4)] hl_dvd hlog
    rw [ZM,hφ]
    have htot4:Nat.totient 4 = 2:=by decide
    have htot19:Nat.totient 19 = 18:=by decide
    have htot38:Nat.totient 38 = 18:=by decide
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,hφN,htot4,htot19,htot38]
    have hp2:=plog_2; have hp19:=plog_19
    norm_num; linarith only [hp2,hp19]
  have hbeta:((8439:ℝ)/2000) ≤ Real.log ((136:ℝ)/2) ∧ Real.log ((136:ℝ)/2) ≤ ((10549:ℝ)/2500):=by
    rw [show (136:ℝ)/2 = (68:ℝ) by norm_num]
    have hs:=Zj (1) (12) (-6) (((1062882:ℝ)/15625)) (by norm_num)
    have hr:=Zi (r:=(68:ℝ)) (s:=((1062882:ℝ)/15625)) (by norm_num) (by norm_num)
    constructor <;> linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr.1,hr.2]
  have hld:Real.log (76:ℝ) ≤ ((10827:ℝ)/2500):=by
    have hs:=Zj (-4) (5) (1) (((1215:ℝ)/16)) (by norm_num)
    have hr:=(Zi (r:=(76:ℝ)) (s:=((1215:ℝ)/16)) (by norm_num) (by norm_num)).2
    linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hu_hi:Real.log ((1071000000000:ℕ):ℝ) ≤ ((276997:ℝ)/10000):=by
    have Ya:((1071000000000:ℕ):ℝ) = (2:ℝ)^(9:ℕ)*(5:ℝ)^(9:ℕ)*(1071:ℝ):=by norm_num
    rw [Ya,Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    have hs:=Zj (1) (-6) (8) (((781250:ℝ)/729)) (by norm_num)
    have hr:=(Zi (r:=(1071:ℝ)) (s:=((781250:ℝ)/729)) (by norm_num) (by norm_num)).2
    norm_num only [Nat.cast_ofNat]; linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hP2:1/(8*Real.pi) ≤ ((39789:ℝ)/1000000):=by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1]
  have hP1:(((35733:ℝ)/10000) - ((8439:ℝ)/2000))/(2*Real.pi) - 0.208 ≤ (-(62169:ℝ)/200000):=by
    have h1:(((35733:ℝ)/10000) - ((8439:ℝ)/2000))/(2*Real.pi) ≤ (((35733:ℝ)/10000) - ((8439:ℝ)/2000))/(2*(3.141593:ℝ)):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  have hP0:(((10549:ℝ)/2500)^2/2 - ((35733:ℝ)/10000)*((8439:ℝ)/2000))/Real.pi + 0.416*((10549:ℝ)/2500) + 1.922*((35733:ℝ)/10000) + 11.232 ≤ ((1788967:ℝ)/100000):=by
    have h1:(((10549:ℝ)/2500)^2/2 - ((35733:ℝ)/10000)*((8439:ℝ)/2000))/Real.pi ≤ (((10549:ℝ)/2500)^2/2 - ((35733:ℝ)/10000)*((8439:ℝ)/2000))/(3.141593:ℝ):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  exact Q2 (d:=76) (a:=a) (X:=1071000000000) (c:=136) (L_avg:=((35733:ℝ)/10000))
    (A2:=((199:ℝ)/5000)) (A1:=(-(15113:ℝ)/50000)) (A0:=((211769:ℝ)/10000))
    (u_hi:=((276997:ℝ)/10000)) (s_lo:=1034891)
    (by decide) (by decide) ha (by decide) (by norm_num) (by norm_num) (by norm_num) Z7
    (by norm_num) (by norm_num) hu_hi (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun u h1 h2 => by nlinarith [sq_nonneg u])
    (by norm_num)
    (QS (ex0:=((71:ℝ)/2000000)) (ex1:=((63:ℝ)/5000000))
      hφ (by norm_num) (by norm_num) (by norm_num) (by norm_num) hbeta (by norm_num) (by norm_num)
      hld (by norm_num) hP2 hP1 hP0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun u hu => by nlinarith [sq_nonneg u])) n hn
theorem tail_77 (a n:ℕ) (ha:a.Coprime 77) (hn:Xcut64 77 ≤ n) :
    |∑ k ∈ Finset.range (n+1) with k % 77 = a % 77, ArithmeticFunction.vonMangoldt k -
      (n:ℝ)/((77:ℕ).totient:ℝ)| ≤ (n:ℝ)/(862*Real.log (n:ℝ)) := by
  have h2:=Y3; have h3:=Y8; have h5:=Y5; have hpi:=QN
  have hφN:Nat.totient 77 = 60:=by decide
  have hφ:((77:ℕ).totient:ℝ) = 60:=by rw [hφN]; norm_num
  have Z7:(∑ χ:DirichletCharacter ℂ 77,Real.log (χ.conductor:ℝ)) ≤ (((77:ℕ).totient:ℝ) - 1)*((19219:ℝ)/5000):=by
    have hl_dvd:∀ pm ∈ ([(7,11),(11,7)]:List (ℕ × ℕ)),0 < pm.2 ∧ pm.2 ∣ 77:=by
      intro pm hpm; simp only [List.mem_cons,List.not_mem_nil,or_false] at hpm
      rcases hpm with rfl | rfl <;> decide
    have hlog:∀ q:ℕ,0 < q → q ∣ 77 → Real.log (q:ℝ) = (([(7,11),(11,7)]:List (ℕ × ℕ)).map (fun pm =>if ¬ q ∣ pm.2 then Real.log (pm.1:ℝ) else 0)).sum:=by
      intro q hq0 hqd
      have hq_le:q ≤ 77:=Nat.le_of_dvd (by decide) hqd
      have hcases:q = 1 ∨ q = 7 ∨ q = 11 ∨ q = 77:=by
        have:∀ k ∈ Finset.Icc 1 77,k ∣ 77 → k = 1 ∨ k = 7 ∨ k = 11 ∨ k = 77:=by decide
        exact this q (Finset.mem_Icc.mpr ⟨hq0,hq_le⟩) hqd
      rcases hcases with rfl | rfl | rfl | rfl
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        have hfac:(77:ℝ) = (7:ℝ)*(11:ℝ):=by norm_num
        norm_num; rw [hfac]
        repeat rw [Real.log_mul (by positivity) (by positivity)]
    have ZM:=Q1 (d:=77) [(7,11),(11,7)] hl_dvd hlog
    rw [ZM,hφ]
    have htot7:Nat.totient 7 = 6:=by decide
    have htot11:Nat.totient 11 = 10:=by decide
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,hφN,htot7,htot11]
    have hp7:=plog_7; have hp11:=plog_11
    norm_num; linarith only [hp7,hp11]
  have hbeta:((46539:ℝ)/10000) ≤ Real.log ((210:ℝ)/2) ∧ Real.log ((210:ℝ)/2) ≤ ((2327:ℝ)/500):=by
    rw [show (210:ℝ)/2 = (105:ℝ) by norm_num]
    have hs:=Zj (1) (8) (-3) (((13122:ℝ)/125)) (by norm_num)
    have hr:=Zi (r:=(105:ℝ)) (s:=((13122:ℝ)/125)) (by norm_num) (by norm_num)
    constructor <;> linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr.1,hr.2]
  have hld:Real.log (77:ℝ) ≤ ((43439:ℝ)/10000):=by
    have hs:=Zj (16) (-12) (4) (((40960000:ℝ)/531441)) (by norm_num)
    have hr:=(Zi (r:=(77:ℝ)) (s:=((40960000:ℝ)/531441)) (by norm_num) (by norm_num)).2
    linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hu_hi:Real.log ((1044000000000:ℕ):ℝ) ≤ ((276741:ℝ)/10000):=by
    have Ya:((1044000000000:ℕ):ℝ) = (2:ℝ)^(9:ℕ)*(5:ℝ)^(9:ℕ)*(1044:ℝ):=by norm_num
    rw [Ya,Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    have hs:=Zj (23) (5) (-9) (((2038431744:ℝ)/1953125)) (by norm_num)
    have hr:=(Zi (r:=(1044:ℝ)) (s:=((2038431744:ℝ)/1953125)) (by norm_num) (by norm_num)).2
    norm_num only [Nat.cast_ofNat]; linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hP2:1/(8*Real.pi) ≤ ((39789:ℝ)/1000000):=by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1]
  have hP1:(((19219:ℝ)/5000) - ((46539:ℝ)/10000))/(2*Real.pi) - 0.208 ≤ (-(336931:ℝ)/1000000):=by
    have h1:(((19219:ℝ)/5000) - ((46539:ℝ)/10000))/(2*Real.pi) ≤ (((19219:ℝ)/5000) - ((46539:ℝ)/10000))/(2*(3.141593:ℝ)):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  have hP0:(((2327:ℝ)/500)^2/2 - ((19219:ℝ)/5000)*((46539:ℝ)/10000))/Real.pi + 0.416*((2327:ℝ)/500) + 1.922*((19219:ℝ)/5000) + 11.232 ≤ ((1830897:ℝ)/100000):=by
    have h1:(((2327:ℝ)/500)^2/2 - ((19219:ℝ)/5000)*((46539:ℝ)/10000))/Real.pi ≤ (((2327:ℝ)/500)^2/2 - ((19219:ℝ)/5000)*((46539:ℝ)/10000))/(3.141593:ℝ):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  exact Q2 (d:=77) (a:=a) (X:=1044000000000) (c:=210) (L_avg:=((19219:ℝ)/5000))
    (A2:=((199:ℝ)/5000)) (A1:=(-(16569:ℝ)/50000)) (A0:=((107551:ℝ)/5000))
    (u_hi:=((276741:ℝ)/10000)) (s_lo:=1021763)
    (by decide) (by decide) ha (by decide) (by norm_num) (by norm_num) (by norm_num) Z7
    (by norm_num) (by norm_num) hu_hi (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun u h1 h2 => by nlinarith [sq_nonneg u])
    (by norm_num)
    (QS (ex0:=((367:ℝ)/10000000)) (ex1:=((63:ℝ)/5000000))
      hφ (by norm_num) (by norm_num) (by norm_num) (by norm_num) hbeta (by norm_num) (by norm_num)
      hld (by norm_num) hP2 hP1 hP0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun u hu => by nlinarith [sq_nonneg u])) n hn
theorem tail_79 (a n:ℕ) (ha:a.Coprime 79) (hn:Xcut64 79 ≤ n) :
    |∑ k ∈ Finset.range (n+1) with k % 79 = a % 79, ArithmeticFunction.vonMangoldt k -
      (n:ℝ)/((79:ℕ).totient:ℝ)| ≤ (n:ℝ)/(862*Real.log (n:ℝ)) := by
  have h2:=Y3; have h3:=Y8; have h5:=Y5; have hpi:=QN
  have hφN:Nat.totient 79 = 78:=by decide
  have hφ:((79:ℕ).totient:ℝ) = 78:=by rw [hφN]; norm_num
  have Z7:(∑ χ:DirichletCharacter ℂ 79,Real.log (χ.conductor:ℝ)) ≤ (((79:ℕ).totient:ℝ) - 1)*((8739:ℝ)/2000):=by
    have hl_dvd:∀ pm ∈ ([(79,1)]:List (ℕ × ℕ)),0 < pm.2 ∧ pm.2 ∣ 79:=by
      intro pm hpm; simp only [List.mem_cons,List.not_mem_nil,or_false] at hpm
      rcases hpm with rfl; decide
    have hlog:∀ q:ℕ,0 < q → q ∣ 79 → Real.log (q:ℝ) = (([(79,1)]:List (ℕ × ℕ)).map (fun pm =>if ¬ q ∣ pm.2 then Real.log (pm.1:ℝ) else 0)).sum:=by
      intro q hq0 hqd
      have hq_le:q ≤ 79:=Nat.le_of_dvd (by decide) hqd
      have hcases:q = 1 ∨ q = 79:=by
        have:∀ k ∈ Finset.Icc 1 79,k ∣ 79 → k = 1 ∨ k = 79:=by decide
        exact this q (Finset.mem_Icc.mpr ⟨hq0,hq_le⟩) hqd
      rcases hcases with rfl | rfl
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
    have ZM:=Q1 (d:=79) [(79,1)] hl_dvd hlog
    rw [ZM,hφ]
    have htot1:Nat.totient 1 = 1:=by decide
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,hφN,htot1]
    have hp79:=plog_79
    norm_num; linarith only [hp79]
  have hbeta:((12493:ℝ)/2500) ≤ Real.log ((296:ℝ)/2) ∧ Real.log ((296:ℝ)/2) ≤ ((49973:ℝ)/10000):=by
    rw [show (296:ℝ)/2 = (148:ℝ) by norm_num]
    have hs:=Zj (20) (-11) (2) (((26214400:ℝ)/177147)) (by norm_num)
    have hr:=Zi (r:=(148:ℝ)) (s:=((26214400:ℝ)/177147)) (by norm_num) (by norm_num)
    constructor <;> linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr.1,hr.2]
  have hld:Real.log (79:ℝ) ≤ ((8739:ℝ)/2000):=by
    have hs:=Zj (8) (-4) (2) (((6400:ℝ)/81)) (by norm_num)
    have hr:=(Zi (r:=(79:ℝ)) (s:=((6400:ℝ)/81)) (by norm_num) (by norm_num)).2
    linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hu_hi:Real.log ((1135000000000:ℕ):ℝ) ≤ ((277577:ℝ)/10000):=by
    have Ya:((1135000000000:ℕ):ℝ) = (2:ℝ)^(9:ℕ)*(5:ℝ)^(9:ℕ)*(1135:ℝ):=by norm_num
    rw [Ya,Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    have hs:=Zj (2) (11) (-4) (((708588:ℝ)/625)) (by norm_num)
    have hr:=(Zi (r:=(1135:ℝ)) (s:=((708588:ℝ)/625)) (by norm_num) (by norm_num)).2
    norm_num only [Nat.cast_ofNat]; linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hP2:1/(8*Real.pi) ≤ ((39789:ℝ)/1000000):=by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1]
  have hP1:(((8739:ℝ)/2000) - ((12493:ℝ)/2500))/(2*Real.pi) - 0.208 ≤ (-(307901:ℝ)/1000000):=by
    have h1:(((8739:ℝ)/2000) - ((12493:ℝ)/2500))/(2*Real.pi) ≤ (((8739:ℝ)/2000) - ((12493:ℝ)/2500))/(2*(3.141593:ℝ)):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  have hP0:(((49973:ℝ)/10000)^2/2 - ((8739:ℝ)/2000)*((12493:ℝ)/2500))/Real.pi + 0.416*((49973:ℝ)/10000) + 1.922*((8739:ℝ)/2000) + 11.232 ≤ ((936663:ℝ)/50000):=by
    have h1:(((49973:ℝ)/10000)^2/2 - ((8739:ℝ)/2000)*((12493:ℝ)/2500))/Real.pi ≤ (((49973:ℝ)/10000)^2/2 - ((8739:ℝ)/2000)*((12493:ℝ)/2500))/(3.141593:ℝ):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  exact Q2 (d:=79) (a:=a) (X:=1135000000000) (c:=296) (L_avg:=((8739:ℝ)/2000))
    (A2:=((199:ℝ)/5000)) (A1:=(-(30401:ℝ)/100000)) (A0:=((222947:ℝ)/10000))
    (u_hi:=((277577:ℝ)/10000)) (s_lo:=1065363)
    (by decide) (by decide) ha (by decide) (by norm_num) (by norm_num) (by norm_num) Z7
    (by norm_num) (by norm_num) hu_hi (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun u h1 h2 => by nlinarith [sq_nonneg u])
    (by norm_num)
    (QS (ex0:=((39:ℝ)/1000000)) (ex1:=((127:ℝ)/10000000))
      hφ (by norm_num) (by norm_num) (by norm_num) (by norm_num) hbeta (by norm_num) (by norm_num)
      hld (by norm_num) hP2 hP1 hP0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun u hu => by nlinarith [sq_nonneg u])) n hn
theorem tail_80 (a n:ℕ) (ha:a.Coprime 80) (hn:Xcut64 80 ≤ n) :
    |∑ k ∈ Finset.range (n+1) with k % 80 = a % 80, ArithmeticFunction.vonMangoldt k -
      (n:ℝ)/((80:ℕ).totient:ℝ)| ≤ (n:ℝ)/(862*Real.log (n:ℝ)) := by
  have h2:=Y3; have h3:=Y8; have h5:=Y5; have hpi:=QN
  have hφN:Nat.totient 80 = 32:=by decide
  have hφ:((80:ℕ).totient:ℝ) = 32:=by rw [hφN]; norm_num
  have Z7:(∑ χ:DirichletCharacter ℂ 80,Real.log (χ.conductor:ℝ)) ≤ (((80:ℕ).totient:ℝ) - 1)*((16963:ℝ)/5000):=by
    have hl_dvd:∀ pm ∈ ([(2,40),(2,20),(2,10),(2,5),(5,16)]:List (ℕ × ℕ)),0 < pm.2 ∧ pm.2 ∣ 80:=by
      intro pm hpm; simp only [List.mem_cons,List.not_mem_nil,or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl <;> decide
    have hlog:∀ q:ℕ,0 < q → q ∣ 80 → Real.log (q:ℝ) = (([(2,40),(2,20),(2,10),(2,5),(5,16)]:List (ℕ × ℕ)).map (fun pm =>if ¬ q ∣ pm.2 then Real.log (pm.1:ℝ) else 0)).sum:=by
      intro q hq0 hqd
      have hq_le:q ≤ 80:=Nat.le_of_dvd (by decide) hqd
      have hcases:q = 1 ∨ q = 2 ∨ q = 4 ∨ q = 5 ∨ q = 8 ∨ q = 10 ∨ q = 16 ∨ q = 20 ∨ q = 40 ∨ q = 80:=by
        have:∀ k ∈ Finset.Icc 1 80,k ∣ 80 → k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 5 ∨ k = 8 ∨ k = 10 ∨ k = 16 ∨ k = 20 ∨ k = 40 ∨ k = 80:=by decide
        exact this q (Finset.mem_Icc.mpr ⟨hq0,hq_le⟩) hqd
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
        have hfac:(16:ℝ) = (2:ℝ)*(2:ℝ)*(2:ℝ)*(2:ℝ):=by norm_num
        norm_num; rw [hfac]
        repeat rw [Real.log_mul (by positivity) (by positivity)]
        ring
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
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        have hfac:(80:ℝ) = (2:ℝ)*(2:ℝ)*(2:ℝ)*(2:ℝ)*(5:ℝ):=by norm_num
        norm_num; rw [hfac]
        repeat rw [Real.log_mul (by positivity) (by positivity)]
        ring
    have ZM:=Q1 (d:=80) [(2,40),(2,20),(2,10),(2,5),(5,16)] hl_dvd hlog
    rw [ZM,hφ]
    have htot5:Nat.totient 5 = 4:=by decide
    have htot10:Nat.totient 10 = 4:=by decide
    have htot16:Nat.totient 16 = 8:=by decide
    have htot20:Nat.totient 20 = 8:=by decide
    have htot40:Nat.totient 40 = 16:=by decide
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,hφN,htot5,htot10,htot16,htot20,htot40]
    have hp2:=plog_2; have hp5:=plog_5
    norm_num; linarith only [hp2,hp5]
  have hbeta:((40253:ℝ)/10000) ≤ Real.log ((112:ℝ)/2) ∧ Real.log ((112:ℝ)/2) ≤ ((20127:ℝ)/5000):=by
    rw [show (112:ℝ)/2 = (56:ℝ) by norm_num]
    have hs:=Zj (4) (7) (-4) (((34992:ℝ)/625)) (by norm_num)
    have hr:=Zi (r:=(56:ℝ)) (s:=((34992:ℝ)/625)) (by norm_num) (by norm_num)
    constructor <;> linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr.1,hr.2]
  have hld:Real.log (80:ℝ) ≤ ((43821:ℝ)/10000):=by
    have hs:=Zj (4) (0) (1) (((80:ℝ)/1)) (by norm_num)
    have hr:=(Zi (r:=(80:ℝ)) (s:=((80:ℝ)/1)) (by norm_num) (by norm_num)).2
    linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hu_hi:Real.log ((1044000000000:ℕ):ℝ) ≤ ((276741:ℝ)/10000):=by
    have Ya:((1044000000000:ℕ):ℝ) = (2:ℝ)^(9:ℕ)*(5:ℝ)^(9:ℕ)*(1044:ℝ):=by norm_num
    rw [Ya,Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    have hs:=Zj (23) (5) (-9) (((2038431744:ℝ)/1953125)) (by norm_num)
    have hr:=(Zi (r:=(1044:ℝ)) (s:=((2038431744:ℝ)/1953125)) (by norm_num) (by norm_num)).2
    norm_num only [Nat.cast_ofNat]; linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hP2:1/(8*Real.pi) ≤ ((39789:ℝ)/1000000):=by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1]
  have hP1:(((16963:ℝ)/5000) - ((40253:ℝ)/10000))/(2*Real.pi) - 0.208 ≤ (-(308697:ℝ)/1000000):=by
    have h1:(((16963:ℝ)/5000) - ((40253:ℝ)/10000))/(2*Real.pi) ≤ (((16963:ℝ)/5000) - ((40253:ℝ)/10000))/(2*(3.141593:ℝ)):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  have hP0:(((20127:ℝ)/5000)^2/2 - ((16963:ℝ)/5000)*((40253:ℝ)/10000))/Real.pi + 0.416*((20127:ℝ)/5000) + 1.922*((16963:ℝ)/5000) + 11.232 ≤ ((441479:ℝ)/25000):=by
    have h1:(((20127:ℝ)/5000)^2/2 - ((16963:ℝ)/5000)*((40253:ℝ)/10000))/Real.pi ≤ (((20127:ℝ)/5000)^2/2 - ((16963:ℝ)/5000)*((40253:ℝ)/10000))/(3.141593:ℝ):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  exact Q2 (d:=80) (a:=a) (X:=1044000000000) (c:=112) (L_avg:=((16963:ℝ)/5000))
    (A2:=((199:ℝ)/5000)) (A1:=(-(2991:ℝ)/10000)) (A0:=((41227:ℝ)/2000))
    (u_hi:=((276741:ℝ)/10000)) (s_lo:=1021763)
    (by decide) (by decide) ha (by decide) (by norm_num) (by norm_num) (by norm_num) Z7
    (by norm_num) (by norm_num) hu_hi (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun u h1 h2 => by nlinarith [sq_nonneg u])
    (by norm_num)
    (QS (ex0:=((347:ℝ)/10000000)) (ex1:=((127:ℝ)/10000000))
      hφ (by norm_num) (by norm_num) (by norm_num) (by norm_num) hbeta (by norm_num) (by norm_num)
      hld (by norm_num) hP2 hP1 hP0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun u hu => by nlinarith [sq_nonneg u])) n hn
theorem tail_81 (a n:ℕ) (ha:a.Coprime 81) (hn:Xcut64 81 ≤ n) :
    |∑ k ∈ Finset.range (n+1) with k % 81 = a % 81, ArithmeticFunction.vonMangoldt k -
      (n:ℝ)/((81:ℕ).totient:ℝ)| ≤ (n:ℝ)/(862*Real.log (n:ℝ)) := by
  have h2:=Y3; have h3:=Y8; have h5:=Y5; have hpi:=QN
  have hφN:Nat.totient 81 = 54:=by decide
  have hφ:((81:ℕ).totient:ℝ) = 54:=by rw [hφN]; norm_num
  have Z7:(∑ χ:DirichletCharacter ℂ 81,Real.log (χ.conductor:ℝ)) ≤ (((81:ℕ).totient:ℝ) - 1)*((19589:ℝ)/5000):=by
    have hl_dvd:∀ pm ∈ ([(3,27),(3,9),(3,3),(3,1)]:List (ℕ × ℕ)),0 < pm.2 ∧ pm.2 ∣ 81:=by
      intro pm hpm; simp only [List.mem_cons,List.not_mem_nil,or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl <;> decide
    have hlog:∀ q:ℕ,0 < q → q ∣ 81 → Real.log (q:ℝ) = (([(3,27),(3,9),(3,3),(3,1)]:List (ℕ × ℕ)).map (fun pm =>if ¬ q ∣ pm.2 then Real.log (pm.1:ℝ) else 0)).sum:=by
      intro q hq0 hqd
      have hq_le:q ≤ 81:=Nat.le_of_dvd (by decide) hqd
      have hcases:q = 1 ∨ q = 3 ∨ q = 9 ∨ q = 27 ∨ q = 81:=by
        have:∀ k ∈ Finset.Icc 1 81,k ∣ 81 → k = 1 ∨ k = 3 ∨ k = 9 ∨ k = 27 ∨ k = 81:=by decide
        exact this q (Finset.mem_Icc.mpr ⟨hq0,hq_le⟩) hqd
      rcases hcases with rfl | rfl | rfl | rfl | rfl
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        have hfac:(9:ℝ) = (3:ℝ)*(3:ℝ):=by norm_num
        norm_num; rw [hfac]
        repeat rw [Real.log_mul (by positivity) (by positivity)]
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        have hfac:(27:ℝ) = (3:ℝ)*(3:ℝ)*(3:ℝ):=by norm_num
        norm_num; rw [hfac]
        repeat rw [Real.log_mul (by positivity) (by positivity)]
        ring
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        have hfac:(81:ℝ) = (3:ℝ)*(3:ℝ)*(3:ℝ)*(3:ℝ):=by norm_num
        norm_num; rw [hfac]
        repeat rw [Real.log_mul (by positivity) (by positivity)]
        ring
    have ZM:=Q1 (d:=81) [(3,27),(3,9),(3,3),(3,1)] hl_dvd hlog
    rw [ZM,hφ]
    have htot1:Nat.totient 1 = 1:=by decide
    have htot3:Nat.totient 3 = 2:=by decide
    have htot9:Nat.totient 9 = 6:=by decide
    have htot27:Nat.totient 27 = 18:=by decide
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,hφN,htot1,htot3,htot9,htot27]
    have hp3:=plog_3
    norm_num; linarith only [hp3]
  have hbeta:((5679:ℝ)/1250) ≤ Real.log ((188:ℝ)/2) ∧ Real.log ((188:ℝ)/2) ≤ ((45433:ℝ)/10000):=by
    rw [show (188:ℝ)/2 = (94:ℝ) by norm_num]
    have hs:=Zj (7) (-12) (8) (((50000000:ℝ)/531441)) (by norm_num)
    have hr:=Zi (r:=(94:ℝ)) (s:=((50000000:ℝ)/531441)) (by norm_num) (by norm_num)
    constructor <;> linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr.1,hr.2]
  have hld:Real.log (81:ℝ) ≤ ((8789:ℝ)/2000):=by
    have hs:=Zj (0) (4) (0) (((81:ℝ)/1)) (by norm_num)
    have hr:=(Zi (r:=(81:ℝ)) (s:=((81:ℝ)/1)) (by norm_num) (by norm_num)).2
    linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hu_hi:Real.log ((1086000000000:ℕ):ℝ) ≤ ((17321:ℝ)/625):=by
    have Ya:((1086000000000:ℕ):ℝ) = (2:ℝ)^(9:ℕ)*(5:ℝ)^(9:ℕ)*(1086:ℝ):=by norm_num
    rw [Ya,Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    have hs:=Zj (-18) (6) (8) (((284765625:ℝ)/262144)) (by norm_num)
    have hr:=(Zi (r:=(1086:ℝ)) (s:=((284765625:ℝ)/262144)) (by norm_num) (by norm_num)).2
    norm_num only [Nat.cast_ofNat]; linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hP2:1/(8*Real.pi) ≤ ((39789:ℝ)/1000000):=by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1]
  have hP1:(((19589:ℝ)/5000) - ((5679:ℝ)/1250))/(2*Real.pi) - 0.208 ≤ (-(61507:ℝ)/200000):=by
    have h1:(((19589:ℝ)/5000) - ((5679:ℝ)/1250))/(2*Real.pi) ≤ (((19589:ℝ)/5000) - ((5679:ℝ)/1250))/(2*(3.141593:ℝ)):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  have hP0:(((45433:ℝ)/10000)^2/2 - ((19589:ℝ)/5000)*((5679:ℝ)/1250))/Real.pi + 0.416*((45433:ℝ)/10000) + 1.922*((19589:ℝ)/5000) + 11.232 ≤ ((1827153:ℝ)/100000):=by
    have h1:(((45433:ℝ)/10000)^2/2 - ((19589:ℝ)/5000)*((5679:ℝ)/1250))/Real.pi ≤ (((45433:ℝ)/10000)^2/2 - ((19589:ℝ)/5000)*((5679:ℝ)/1250))/(3.141593:ℝ):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  exact Q2 (d:=81) (a:=a) (X:=1086000000000) (c:=188) (L_avg:=((19589:ℝ)/5000))
    (A2:=((199:ℝ)/5000)) (A1:=(-(30189:ℝ)/100000)) (A0:=((21421:ℝ)/1000))
    (u_hi:=((17321:ℝ)/625)) (s_lo:=1042113)
    (by decide) (by decide) ha (by decide) (by norm_num) (by norm_num) (by norm_num) Z7
    (by norm_num) (by norm_num) hu_hi (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun u h1 h2 => by nlinarith [sq_nonneg u])
    (by norm_num)
    (QS (ex0:=((37:ℝ)/1000000)) (ex1:=((127:ℝ)/10000000))
      hφ (by norm_num) (by norm_num) (by norm_num) (by norm_num) hbeta (by norm_num) (by norm_num)
      hld (by norm_num) hP2 hP1 hP0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun u hu => by nlinarith [sq_nonneg u])) n hn
theorem tail_83 (a n:ℕ) (ha:a.Coprime 83) (hn:Xcut64 83 ≤ n) :
    |∑ k ∈ Finset.range (n+1) with k % 83 = a % 83, ArithmeticFunction.vonMangoldt k -
      (n:ℝ)/((83:ℕ).totient:ℝ)| ≤ (n:ℝ)/(862*Real.log (n:ℝ)) := by
  have h2:=Y3; have h3:=Y8; have h5:=Y5; have hpi:=QN
  have hφN:Nat.totient 83 = 82:=by decide
  have hφ:((83:ℕ).totient:ℝ) = 82:=by rw [hφN]; norm_num
  have Z7:(∑ χ:DirichletCharacter ℂ 83,Real.log (χ.conductor:ℝ)) ≤ (((83:ℕ).totient:ℝ) - 1)*((44189:ℝ)/10000):=by
    have hl_dvd:∀ pm ∈ ([(83,1)]:List (ℕ × ℕ)),0 < pm.2 ∧ pm.2 ∣ 83:=by
      intro pm hpm; simp only [List.mem_cons,List.not_mem_nil,or_false] at hpm
      rcases hpm with rfl; decide
    have hlog:∀ q:ℕ,0 < q → q ∣ 83 → Real.log (q:ℝ) = (([(83,1)]:List (ℕ × ℕ)).map (fun pm =>if ¬ q ∣ pm.2 then Real.log (pm.1:ℝ) else 0)).sum:=by
      intro q hq0 hqd
      have hq_le:q ≤ 83:=Nat.le_of_dvd (by decide) hqd
      have hcases:q = 1 ∨ q = 83:=by
        have:∀ k ∈ Finset.Icc 1 83,k ∣ 83 → k = 1 ∨ k = 83:=by decide
        exact this q (Finset.mem_Icc.mpr ⟨hq0,hq_le⟩) hqd
      rcases hcases with rfl | rfl
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
    have ZM:=Q1 (d:=83) [(83,1)] hl_dvd hlog
    rw [ZM,hφ]
    have htot1:Nat.totient 1 = 1:=by decide
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,hφN,htot1]
    have hp83:=plog_83
    norm_num; linarith only [hp83]
  have hbeta:((25249:ℝ)/5000) ≤ Real.log ((312:ℝ)/2) ∧ Real.log ((312:ℝ)/2) ≤ ((50499:ℝ)/10000):=by
    rw [show (312:ℝ)/2 = (156:ℝ) by norm_num]
    have hs:=Zj (13) (-8) (3) (((1024000:ℝ)/6561)) (by norm_num)
    have hr:=Zi (r:=(156:ℝ)) (s:=((1024000:ℝ)/6561)) (by norm_num) (by norm_num)
    constructor <;> linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr.1,hr.2]
  have hld:Real.log (83:ℝ) ≤ ((44189:ℝ)/10000):=by
    have hs:=Zj (-8) (12) (-2) (((531441:ℝ)/6400)) (by norm_num)
    have hr:=(Zi (r:=(83:ℝ)) (s:=((531441:ℝ)/6400)) (by norm_num) (by norm_num)).2
    linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hu_hi:Real.log ((1138000000000:ℕ):ℝ) ≤ ((277603:ℝ)/10000):=by
    have Ya:((1138000000000:ℕ):ℝ) = (2:ℝ)^(9:ℕ)*(5:ℝ)^(9:ℕ)*(1138:ℝ):=by norm_num
    rw [Ya,Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    have hs:=Zj (11) (-2) (1) (((10240:ℝ)/9)) (by norm_num)
    have hr:=(Zi (r:=(1138:ℝ)) (s:=((10240:ℝ)/9)) (by norm_num) (by norm_num)).2
    norm_num only [Nat.cast_ofNat]; linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hP2:1/(8*Real.pi) ≤ ((39789:ℝ)/1000000):=by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1]
  have hP1:(((44189:ℝ)/10000) - ((25249:ℝ)/5000))/(2*Real.pi) - 0.208 ≤ (-(30841:ℝ)/100000):=by
    have h1:(((44189:ℝ)/10000) - ((25249:ℝ)/5000))/(2*Real.pi) ≤ (((44189:ℝ)/10000) - ((25249:ℝ)/5000))/(2*(3.141593:ℝ)):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  have hP0:(((50499:ℝ)/10000)^2/2 - ((44189:ℝ)/10000)*((25249:ℝ)/5000))/Real.pi + 0.416*((50499:ℝ)/10000) + 1.922*((44189:ℝ)/10000) + 11.232 ≤ ((1878163:ℝ)/100000):=by
    have h1:(((50499:ℝ)/10000)^2/2 - ((44189:ℝ)/10000)*((25249:ℝ)/5000))/Real.pi ≤ (((50499:ℝ)/10000)^2/2 - ((44189:ℝ)/10000)*((25249:ℝ)/5000))/(3.141593:ℝ):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  exact Q2 (d:=83) (a:=a) (X:=1138000000000) (c:=312) (L_avg:=((44189:ℝ)/10000))
    (A2:=((199:ℝ)/5000)) (A1:=(-(3047:ℝ)/10000)) (A0:=((111821:ℝ)/5000))
    (u_hi:=((277603:ℝ)/10000)) (s_lo:=1066770)
    (by decide) (by decide) ha (by decide) (by norm_num) (by norm_num) (by norm_num) Z7
    (by norm_num) (by norm_num) hu_hi (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun u h1 h2 => by nlinarith [sq_nonneg u])
    (by norm_num)
    (QS (ex0:=((49:ℝ)/1250000)) (ex1:=((1:ℝ)/78125))
      hφ (by norm_num) (by norm_num) (by norm_num) (by norm_num) hbeta (by norm_num) (by norm_num)
      hld (by norm_num) hP2 hP1 hP0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun u hu => by nlinarith [sq_nonneg u])) n hn
theorem tail_84 (a n:ℕ) (ha:a.Coprime 84) (hn:Xcut64 84 ≤ n) :
    |∑ k ∈ Finset.range (n+1) with k % 84 = a % 84, ArithmeticFunction.vonMangoldt k -
      (n:ℝ)/((84:ℕ).totient:ℝ)| ≤ (n:ℝ)/(862*Real.log (n:ℝ)) := by
  have h2:=Y3; have h3:=Y8; have h5:=Y5; have hpi:=QN
  have hφN:Nat.totient 84 = 24:=by decide
  have hφ:((84:ℕ).totient:ℝ) = 24:=by rw [hφN]; norm_num
  have Z7:(∑ χ:DirichletCharacter ℂ 84,Real.log (χ.conductor:ℝ)) ≤ (((84:ℕ).totient:ℝ) - 1)*((14943:ℝ)/5000):=by
    have hl_dvd:∀ pm ∈ ([(2,42),(2,21),(3,28),(7,12)]:List (ℕ × ℕ)),0 < pm.2 ∧ pm.2 ∣ 84:=by
      intro pm hpm; simp only [List.mem_cons,List.not_mem_nil,or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl <;> decide
    have hlog:∀ q:ℕ,0 < q → q ∣ 84 → Real.log (q:ℝ) = (([(2,42),(2,21),(3,28),(7,12)]:List (ℕ × ℕ)).map (fun pm =>if ¬ q ∣ pm.2 then Real.log (pm.1:ℝ) else 0)).sum:=by
      intro q hq0 hqd
      have hq_le:q ≤ 84:=Nat.le_of_dvd (by decide) hqd
      have hcases:q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 6 ∨ q = 7 ∨ q = 12 ∨ q = 14 ∨ q = 21 ∨ q = 28 ∨ q = 42 ∨ q = 84:=by
        have:∀ k ∈ Finset.Icc 1 84,k ∣ 84 → k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 6 ∨ k = 7 ∨ k = 12 ∨ k = 14 ∨ k = 21 ∨ k = 28 ∨ k = 42 ∨ k = 84:=by decide
        exact this q (Finset.mem_Icc.mpr ⟨hq0,hq_le⟩) hqd
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        have hfac:(12:ℝ) = (2:ℝ)*(2:ℝ)*(3:ℝ):=by norm_num
        norm_num; rw [hfac]
        repeat rw [Real.log_mul (by positivity) (by positivity)]
        ring
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        have hfac:(14:ℝ) = (2:ℝ)*(7:ℝ):=by norm_num
        norm_num; rw [hfac]
        repeat rw [Real.log_mul (by positivity) (by positivity)]
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        have hfac:(21:ℝ) = (3:ℝ)*(7:ℝ):=by norm_num
        norm_num; rw [hfac]
        repeat rw [Real.log_mul (by positivity) (by positivity)]
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        have hfac:(28:ℝ) = (2:ℝ)*(2:ℝ)*(7:ℝ):=by norm_num
        norm_num; rw [hfac]
        repeat rw [Real.log_mul (by positivity) (by positivity)]
        ring
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        have hfac:(42:ℝ) = (2:ℝ)*(3:ℝ)*(7:ℝ):=by norm_num
        norm_num; rw [hfac]
        repeat rw [Real.log_mul (by positivity) (by positivity)]
        ring
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        have hfac:(84:ℝ) = (2:ℝ)*(2:ℝ)*(3:ℝ)*(7:ℝ):=by norm_num
        norm_num; rw [hfac]
        repeat rw [Real.log_mul (by positivity) (by positivity)]
        ring
    have ZM:=Q1 (d:=84) [(2,42),(2,21),(3,28),(7,12)] hl_dvd hlog
    rw [ZM,hφ]
    have htot12:Nat.totient 12 = 4:=by decide
    have htot21:Nat.totient 21 = 12:=by decide
    have htot28:Nat.totient 28 = 12:=by decide
    have htot42:Nat.totient 42 = 12:=by decide
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,hφN,htot12,htot21,htot28,htot42]
    have hp2:=plog_2; have hp3:=plog_3; have hp7:=plog_7
    norm_num; linarith only [hp2,hp3,hp7]
  have hbeta:((2336:ℝ)/625) ≤ Real.log ((84:ℝ)/2) ∧ Real.log ((84:ℝ)/2) ≤ ((37377:ℝ)/10000):=by
    rw [show (84:ℝ)/2 = (42:ℝ) by norm_num]
    have hs:=Zj (2) (8) (-4) (((26244:ℝ)/625)) (by norm_num)
    have hr:=Zi (r:=(42:ℝ)) (s:=((26244:ℝ)/625)) (by norm_num) (by norm_num)
    constructor <;> linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr.1,hr.2]
  have hld:Real.log (84:ℝ) ≤ ((44309:ℝ)/10000):=by
    have hs:=Zj (3) (8) (-4) (((52488:ℝ)/625)) (by norm_num)
    have hr:=(Zi (r:=(84:ℝ)) (s:=((52488:ℝ)/625)) (by norm_num) (by norm_num)).2
    linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hu_hi:Real.log ((985000000000:ℕ):ℝ) ≤ ((3452:ℝ)/125):=by
    have Ya:((985000000000:ℕ):ℝ) = (2:ℝ)^(9:ℕ)*(5:ℝ)^(9:ℕ)*(985:ℝ):=by norm_num
    rw [Ya,Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    have hs:=Zj (-2) (9) (-1) (((19683:ℝ)/20)) (by norm_num)
    have hr:=(Zi (r:=(985:ℝ)) (s:=((19683:ℝ)/20)) (by norm_num) (by norm_num)).2
    norm_num only [Nat.cast_ofNat]; linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hP2:1/(8*Real.pi) ≤ ((39789:ℝ)/1000000):=by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1]
  have hP1:(((14943:ℝ)/5000) - ((2336:ℝ)/625))/(2*Real.pi) - 0.208 ≤ (-(327207:ℝ)/1000000):=by
    have h1:(((14943:ℝ)/5000) - ((2336:ℝ)/625))/(2*Real.pi) ≤ (((14943:ℝ)/5000) - ((2336:ℝ)/625))/(2*(3.141593:ℝ)):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  have hP0:(((37377:ℝ)/10000)^2/2 - ((14943:ℝ)/5000)*((2336:ℝ)/625))/Real.pi + 0.416*((37377:ℝ)/10000) + 1.922*((14943:ℝ)/5000) + 11.232 ≤ ((343977:ℝ)/20000):=by
    have h1:(((37377:ℝ)/10000)^2/2 - ((14943:ℝ)/5000)*((2336:ℝ)/625))/Real.pi ≤ (((37377:ℝ)/10000)^2/2 - ((14943:ℝ)/5000)*((2336:ℝ)/625))/(3.141593:ℝ):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  exact Q2 (d:=84) (a:=a) (X:=985000000000) (c:=84) (L_avg:=((14943:ℝ)/5000))
    (A2:=((199:ℝ)/5000)) (A1:=(-(31363:ℝ)/100000)) (A0:=((199883:ℝ)/10000))
    (u_hi:=((3452:ℝ)/125)) (s_lo:=992471)
    (by decide) (by decide) ha (by decide) (by norm_num) (by norm_num) (by norm_num) Z7
    (by norm_num) (by norm_num) hu_hi (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun u h1 h2 => by nlinarith [sq_nonneg u])
    (by norm_num)
    (QS (ex0:=((33:ℝ)/1000000)) (ex1:=((1:ℝ)/78125))
      hφ (by norm_num) (by norm_num) (by norm_num) (by norm_num) hbeta (by norm_num) (by norm_num)
      hld (by norm_num) hP2 hP1 hP0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun u hu => by nlinarith [sq_nonneg u])) n hn
theorem tail_85 (a n:ℕ) (ha:a.Coprime 85) (hn:Xcut64 85 ≤ n) :
    |∑ k ∈ Finset.range (n+1) with k % 85 = a % 85, ArithmeticFunction.vonMangoldt k -
      (n:ℝ)/((85:ℕ).totient:ℝ)| ≤ (n:ℝ)/(862*Real.log (n:ℝ)) := by
  have h2:=Y3; have h3:=Y8; have h5:=Y5; have hpi:=QN
  have hφN:Nat.totient 85 = 64:=by decide
  have hφ:((85:ℕ).totient:ℝ) = 64:=by rw [hφN]; norm_num
  have Z7:(∑ χ:DirichletCharacter ℂ 85,Real.log (χ.conductor:ℝ)) ≤ (((85:ℕ).totient:ℝ) - 1)*((19623:ℝ)/5000):=by
    have hl_dvd:∀ pm ∈ ([(5,17),(17,5)]:List (ℕ × ℕ)),0 < pm.2 ∧ pm.2 ∣ 85:=by
      intro pm hpm; simp only [List.mem_cons,List.not_mem_nil,or_false] at hpm
      rcases hpm with rfl | rfl <;> decide
    have hlog:∀ q:ℕ,0 < q → q ∣ 85 → Real.log (q:ℝ) = (([(5,17),(17,5)]:List (ℕ × ℕ)).map (fun pm =>if ¬ q ∣ pm.2 then Real.log (pm.1:ℝ) else 0)).sum:=by
      intro q hq0 hqd
      have hq_le:q ≤ 85:=Nat.le_of_dvd (by decide) hqd
      have hcases:q = 1 ∨ q = 5 ∨ q = 17 ∨ q = 85:=by
        have:∀ k ∈ Finset.Icc 1 85,k ∣ 85 → k = 1 ∨ k = 5 ∨ k = 17 ∨ k = 85:=by decide
        exact this q (Finset.mem_Icc.mpr ⟨hq0,hq_le⟩) hqd
      rcases hcases with rfl | rfl | rfl | rfl
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        have hfac:(85:ℝ) = (5:ℝ)*(17:ℝ):=by norm_num
        norm_num; rw [hfac]
        repeat rw [Real.log_mul (by positivity) (by positivity)]
    have ZM:=Q1 (d:=85) [(5,17),(17,5)] hl_dvd hlog
    rw [ZM,hφ]
    have htot5:Nat.totient 5 = 4:=by decide
    have htot17:Nat.totient 17 = 16:=by decide
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,hφN,htot5,htot17]
    have hp5:=plog_5; have hp17:=plog_17
    norm_num; linarith only [hp5,hp17]
  have hbeta:((2949:ℝ)/625) ≤ Real.log ((224:ℝ)/2) ∧ Real.log ((224:ℝ)/2) ≤ ((9437:ℝ)/2000):=by
    rw [show (224:ℝ)/2 = (112:ℝ) by norm_num]
    have hs:=Zj (5) (7) (-4) (((69984:ℝ)/625)) (by norm_num)
    have hr:=Zi (r:=(112:ℝ)) (s:=((69984:ℝ)/625)) (by norm_num) (by norm_num)
    constructor <;> linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr.1,hr.2]
  have hld:Real.log (85:ℝ) ≤ ((44427:ℝ)/10000):=by
    have hs:=Zj (-1) (12) (-5) (((531441:ℝ)/6250)) (by norm_num)
    have hr:=(Zi (r:=(85:ℝ)) (s:=((531441:ℝ)/6250)) (by norm_num) (by norm_num)).2
    linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hu_hi:Real.log ((1053000000000:ℕ):ℝ) ≤ ((276827:ℝ)/10000):=by
    have Ya:((1053000000000:ℕ):ℝ) = (2:ℝ)^(9:ℕ)*(5:ℝ)^(9:ℕ)*(1053:ℝ):=by norm_num
    rw [Ya,Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    have hs:=Zj (11) (-5) (3) (((256000:ℝ)/243)) (by norm_num)
    have hr:=(Zi (r:=(1053:ℝ)) (s:=((256000:ℝ)/243)) (by norm_num) (by norm_num)).2
    norm_num only [Nat.cast_ofNat]; linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hP2:1/(8*Real.pi) ≤ ((39789:ℝ)/1000000):=by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1]
  have hP1:(((19623:ℝ)/5000) - ((2949:ℝ)/625))/(2*Real.pi) - 0.208 ≤ (-(334337:ℝ)/1000000):=by
    have h1:(((19623:ℝ)/5000) - ((2949:ℝ)/625))/(2*Real.pi) ≤ (((19623:ℝ)/5000) - ((2949:ℝ)/625))/(2*(3.141593:ℝ)):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  have hP0:(((9437:ℝ)/2000)^2/2 - ((19623:ℝ)/5000)*((2949:ℝ)/625))/Real.pi + 0.416*((9437:ℝ)/2000) + 1.922*((19623:ℝ)/5000) + 11.232 ≤ ((114919:ℝ)/6250):=by
    have h1:(((9437:ℝ)/2000)^2/2 - ((19623:ℝ)/5000)*((2949:ℝ)/625))/Real.pi ≤ (((9437:ℝ)/2000)^2/2 - ((19623:ℝ)/5000)*((2949:ℝ)/625))/(3.141593:ℝ):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  exact Q2 (d:=85) (a:=a) (X:=1053000000000) (c:=224) (L_avg:=((19623:ℝ)/5000))
    (A2:=((199:ℝ)/5000)) (A1:=(-(32917:ℝ)/100000)) (A0:=((108031:ℝ)/5000))
    (u_hi:=((276827:ℝ)/10000)) (s_lo:=1026157)
    (by decide) (by decide) ha (by decide) (by norm_num) (by norm_num) (by norm_num) Z7
    (by norm_num) (by norm_num) hu_hi (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun u h1 h2 => by nlinarith [sq_nonneg u])
    (by norm_num)
    (QS (ex0:=((371:ℝ)/10000000)) (ex1:=((1:ℝ)/78125))
      hφ (by norm_num) (by norm_num) (by norm_num) (by norm_num) hbeta (by norm_num) (by norm_num)
      hld (by norm_num) hP2 hP1 hP0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun u hu => by nlinarith [sq_nonneg u])) n hn
theorem tail_87 (a n:ℕ) (ha:a.Coprime 87) (hn:Xcut64 87 ≤ n) :
    |∑ k ∈ Finset.range (n+1) with k % 87 = a % 87, ArithmeticFunction.vonMangoldt k -
      (n:ℝ)/((87:ℕ).totient:ℝ)| ≤ (n:ℝ)/(862*Real.log (n:ℝ)) := by
  have h2:=Y3; have h3:=Y8; have h5:=Y5; have hpi:=QN
  have hφN:Nat.totient 87 = 56:=by decide
  have hφ:((87:ℕ).totient:ℝ) = 56:=by rw [hφN]; norm_num
  have Z7:(∑ χ:DirichletCharacter ℂ 87,Real.log (χ.conductor:ℝ)) ≤ (((87:ℕ).totient:ℝ) - 1)*((19327:ℝ)/5000):=by
    have hl_dvd:∀ pm ∈ ([(3,29),(29,3)]:List (ℕ × ℕ)),0 < pm.2 ∧ pm.2 ∣ 87:=by
      intro pm hpm; simp only [List.mem_cons,List.not_mem_nil,or_false] at hpm
      rcases hpm with rfl | rfl <;> decide
    have hlog:∀ q:ℕ,0 < q → q ∣ 87 → Real.log (q:ℝ) = (([(3,29),(29,3)]:List (ℕ × ℕ)).map (fun pm =>if ¬ q ∣ pm.2 then Real.log (pm.1:ℝ) else 0)).sum:=by
      intro q hq0 hqd
      have hq_le:q ≤ 87:=Nat.le_of_dvd (by decide) hqd
      have hcases:q = 1 ∨ q = 3 ∨ q = 29 ∨ q = 87:=by
        have:∀ k ∈ Finset.Icc 1 87,k ∣ 87 → k = 1 ∨ k = 3 ∨ k = 29 ∨ k = 87:=by decide
        exact this q (Finset.mem_Icc.mpr ⟨hq0,hq_le⟩) hqd
      rcases hcases with rfl | rfl | rfl | rfl
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        have hfac:(87:ℝ) = (3:ℝ)*(29:ℝ):=by norm_num
        norm_num; rw [hfac]
        repeat rw [Real.log_mul (by positivity) (by positivity)]
    have ZM:=Q1 (d:=87) [(3,29),(29,3)] hl_dvd hlog
    rw [ZM,hφ]
    have htot3:Nat.totient 3 = 2:=by decide
    have htot29:Nat.totient 29 = 28:=by decide
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,hφN,htot3,htot29]
    have hp3:=plog_3; have hp29:=plog_29
    norm_num; linarith only [hp3,hp29]
  have hbeta:((45849:ℝ)/10000) ≤ Real.log ((196:ℝ)/2) ∧ Real.log ((196:ℝ)/2) ≤ ((917:ℝ)/200):=by
    rw [show (196:ℝ)/2 = (98:ℝ) by norm_num]
    have hs:=Zj (18) (6) (-9) (((191102976:ℝ)/1953125)) (by norm_num)
    have hr:=Zi (r:=(98:ℝ)) (s:=((191102976:ℝ)/1953125)) (by norm_num) (by norm_num)
    constructor <;> linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr.1,hr.2]
  have hld:Real.log (87:ℝ) ≤ ((2233:ℝ)/500):=by
    have hs:=Zj (21) (4) (-9) (((169869312:ℝ)/1953125)) (by norm_num)
    have hr:=(Zi (r:=(87:ℝ)) (s:=((169869312:ℝ)/1953125)) (by norm_num) (by norm_num)).2
    linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hu_hi:Real.log ((1064000000000:ℕ):ℝ) ≤ ((276931:ℝ)/10000):=by
    have Ya:((1064000000000:ℕ):ℝ) = (2:ℝ)^(9:ℕ)*(5:ℝ)^(9:ℕ)*(1064:ℝ):=by norm_num
    rw [Ya,Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    have hs:=Zj (-2) (12) (-3) (((531441:ℝ)/500)) (by norm_num)
    have hr:=(Zi (r:=(1064:ℝ)) (s:=((531441:ℝ)/500)) (by norm_num) (by norm_num)).2
    norm_num only [Nat.cast_ofNat]; linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hP2:1/(8*Real.pi) ≤ ((39789:ℝ)/1000000):=by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1]
  have hP1:(((19327:ℝ)/5000) - ((45849:ℝ)/10000))/(2*Real.pi) - 0.208 ≤ (-(322511:ℝ)/1000000):=by
    have h1:(((19327:ℝ)/5000) - ((45849:ℝ)/10000))/(2*Real.pi) ≤ (((19327:ℝ)/5000) - ((45849:ℝ)/10000))/(2*(3.141593:ℝ)):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  have hP0:(((917:ℝ)/200)^2/2 - ((19327:ℝ)/5000)*((45849:ℝ)/10000))/Real.pi + 0.416*((917:ℝ)/200) + 1.922*((19327:ℝ)/5000) + 11.232 ≤ ((913661:ℝ)/50000):=by
    have h1:(((917:ℝ)/200)^2/2 - ((19327:ℝ)/5000)*((45849:ℝ)/10000))/Real.pi ≤ (((917:ℝ)/200)^2/2 - ((19327:ℝ)/5000)*((45849:ℝ)/10000))/(3.141593:ℝ):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  exact Q2 (d:=87) (a:=a) (X:=1064000000000) (c:=196) (L_avg:=((19327:ℝ)/5000))
    (A2:=((199:ℝ)/5000)) (A1:=(-(31681:ℝ)/100000)) (A0:=((214533:ℝ)/10000))
    (u_hi:=((276931:ℝ)/10000)) (s_lo:=1031503)
    (by decide) (by decide) ha (by decide) (by norm_num) (by norm_num) (by norm_num) Z7
    (by norm_num) (by norm_num) hu_hi (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun u h1 h2 => by nlinarith [sq_nonneg u])
    (by norm_num)
    (QS (ex0:=((23:ℝ)/625000)) (ex1:=((1:ℝ)/78125))
      hφ (by norm_num) (by norm_num) (by norm_num) (by norm_num) hbeta (by norm_num) (by norm_num)
      hld (by norm_num) hP2 hP1 hP0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun u hu => by nlinarith [sq_nonneg u])) n hn
theorem tail_88 (a n:ℕ) (ha:a.Coprime 88) (hn:Xcut64 88 ≤ n) :
    |∑ k ∈ Finset.range (n+1) with k % 88 = a % 88, ArithmeticFunction.vonMangoldt k -
      (n:ℝ)/((88:ℕ).totient:ℝ)| ≤ (n:ℝ)/(862*Real.log (n:ℝ)) := by
  have h2:=Y3; have h3:=Y8; have h5:=Y5; have hpi:=QN
  have hφN:Nat.totient 88 = 40:=by decide
  have hφ:((88:ℕ).totient:ℝ) = 40:=by rw [hφN]; norm_num
  have Z7:(∑ χ:DirichletCharacter ℂ 88,Real.log (χ.conductor:ℝ)) ≤ (((88:ℕ).totient:ℝ) - 1)*((36353:ℝ)/10000):=by
    have hl_dvd:∀ pm ∈ ([(2,44),(2,22),(2,11),(11,8)]:List (ℕ × ℕ)),0 < pm.2 ∧ pm.2 ∣ 88:=by
      intro pm hpm; simp only [List.mem_cons,List.not_mem_nil,or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl <;> decide
    have hlog:∀ q:ℕ,0 < q → q ∣ 88 → Real.log (q:ℝ) = (([(2,44),(2,22),(2,11),(11,8)]:List (ℕ × ℕ)).map (fun pm =>if ¬ q ∣ pm.2 then Real.log (pm.1:ℝ) else 0)).sum:=by
      intro q hq0 hqd
      have hq_le:q ≤ 88:=Nat.le_of_dvd (by decide) hqd
      have hcases:q = 1 ∨ q = 2 ∨ q = 4 ∨ q = 8 ∨ q = 11 ∨ q = 22 ∨ q = 44 ∨ q = 88:=by
        have:∀ k ∈ Finset.Icc 1 88,k ∣ 88 → k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 8 ∨ k = 11 ∨ k = 22 ∨ k = 44 ∨ k = 88:=by decide
        exact this q (Finset.mem_Icc.mpr ⟨hq0,hq_le⟩) hqd
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        have hfac:(4:ℝ) = (2:ℝ)*(2:ℝ):=by norm_num
        norm_num; rw [hfac]
        repeat rw [Real.log_mul (by positivity) (by positivity)]
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        have hfac:(8:ℝ) = (2:ℝ)*(2:ℝ)*(2:ℝ):=by norm_num
        norm_num; rw [hfac]
        repeat rw [Real.log_mul (by positivity) (by positivity)]
        ring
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
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        have hfac:(88:ℝ) = (2:ℝ)*(2:ℝ)*(2:ℝ)*(11:ℝ):=by norm_num
        norm_num; rw [hfac]
        repeat rw [Real.log_mul (by positivity) (by positivity)]
        ring
    have ZM:=Q1 (d:=88) [(2,44),(2,22),(2,11),(11,8)] hl_dvd hlog
    rw [ZM,hφ]
    have htot8:Nat.totient 8 = 4:=by decide
    have htot11:Nat.totient 11 = 10:=by decide
    have htot22:Nat.totient 22 = 10:=by decide
    have htot44:Nat.totient 44 = 20:=by decide
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,hφN,htot8,htot11,htot22,htot44]
    have hp2:=plog_2; have hp11:=plog_11
    norm_num; linarith only [hp2,hp11]
  have hbeta:((10621:ℝ)/2500) ≤ Real.log ((140:ℝ)/2) ∧ Real.log ((140:ℝ)/2) ≤ ((8497:ℝ)/2000):=by
    rw [show (140:ℝ)/2 = (70:ℝ) by norm_num]
    have hs:=Zj (2) (7) (-3) (((8748:ℝ)/125)) (by norm_num)
    have hr:=Zi (r:=(70:ℝ)) (s:=((8748:ℝ)/125)) (by norm_num) (by norm_num)
    constructor <;> linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr.1,hr.2]
  have hld:Real.log (88:ℝ) ≤ ((22387:ℝ)/5000):=by
    have hs:=Zj (-21) (10) (5) (((184528125:ℝ)/2097152)) (by norm_num)
    have hr:=(Zi (r:=(88:ℝ)) (s:=((184528125:ℝ)/2097152)) (by norm_num) (by norm_num)).2
    linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hu_hi:Real.log ((1068000000000:ℕ):ℝ) ≤ ((276969:ℝ)/10000):=by
    have Ya:((1068000000000:ℕ):ℝ) = (2:ℝ)^(9:ℕ)*(5:ℝ)^(9:ℕ)*(1068:ℝ):=by norm_num
    rw [Ya,Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    have hs:=Zj (-8) (7) (3) (((273375:ℝ)/256)) (by norm_num)
    have hr:=(Zi (r:=(1068:ℝ)) (s:=((273375:ℝ)/256)) (by norm_num) (by norm_num)).2
    norm_num only [Nat.cast_ofNat]; linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hP2:1/(8*Real.pi) ≤ ((39789:ℝ)/1000000):=by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1]
  have hP1:(((36353:ℝ)/10000) - ((10621:ℝ)/2500))/(2*Real.pi) - 0.208 ≤ (-(305577:ℝ)/1000000):=by
    have h1:(((36353:ℝ)/10000) - ((10621:ℝ)/2500))/(2*Real.pi) ≤ (((36353:ℝ)/10000) - ((10621:ℝ)/2500))/(2*(3.141593:ℝ)):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  have hP0:(((8497:ℝ)/2000)^2/2 - ((36353:ℝ)/10000)*((10621:ℝ)/2500))/Real.pi + 0.416*((8497:ℝ)/2000) + 1.922*((36353:ℝ)/10000) + 11.232 ≤ ((1794309:ℝ)/100000):=by
    have h1:(((8497:ℝ)/2000)^2/2 - ((36353:ℝ)/10000)*((10621:ℝ)/2500))/Real.pi ≤ (((8497:ℝ)/2000)^2/2 - ((36353:ℝ)/10000)*((10621:ℝ)/2500))/(3.141593:ℝ):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  exact Q2 (d:=88) (a:=a) (X:=1068000000000) (c:=140) (L_avg:=((36353:ℝ)/10000))
    (A2:=((199:ℝ)/5000)) (A1:=(-(29799:ℝ)/100000)) (A0:=((26251:ℝ)/1250))
    (u_hi:=((276969:ℝ)/10000)) (s_lo:=1033440)
    (by decide) (by decide) ha (by decide) (by norm_num) (by norm_num) (by norm_num) Z7
    (by norm_num) (by norm_num) hu_hi (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun u h1 h2 => by nlinarith [sq_nonneg u])
    (by norm_num)
    (QS (ex0:=((179:ℝ)/5000000)) (ex1:=((129:ℝ)/10000000))
      hφ (by norm_num) (by norm_num) (by norm_num) (by norm_num) hbeta (by norm_num) (by norm_num)
      hld (by norm_num) hP2 hP1 hP0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun u hu => by nlinarith [sq_nonneg u])) n hn
theorem tail_89 (a n:ℕ) (ha:a.Coprime 89) (hn:Xcut64 89 ≤ n) :
    |∑ k ∈ Finset.range (n+1) with k % 89 = a % 89, ArithmeticFunction.vonMangoldt k -
      (n:ℝ)/((89:ℕ).totient:ℝ)| ≤ (n:ℝ)/(862*Real.log (n:ℝ)) := by
  have h2:=Y3; have h3:=Y8; have h5:=Y5; have hpi:=QN
  have hφN:Nat.totient 89 = 88:=by decide
  have hφ:((89:ℕ).totient:ℝ) = 88:=by rw [hφN]; norm_num
  have Z7:(∑ χ:DirichletCharacter ℂ 89,Real.log (χ.conductor:ℝ)) ≤ (((89:ℕ).totient:ℝ) - 1)*((44887:ℝ)/10000):=by
    have hl_dvd:∀ pm ∈ ([(89,1)]:List (ℕ × ℕ)),0 < pm.2 ∧ pm.2 ∣ 89:=by
      intro pm hpm; simp only [List.mem_cons,List.not_mem_nil,or_false] at hpm
      rcases hpm with rfl; decide
    have hlog:∀ q:ℕ,0 < q → q ∣ 89 → Real.log (q:ℝ) = (([(89,1)]:List (ℕ × ℕ)).map (fun pm =>if ¬ q ∣ pm.2 then Real.log (pm.1:ℝ) else 0)).sum:=by
      intro q hq0 hqd
      have hq_le:q ≤ 89:=Nat.le_of_dvd (by decide) hqd
      have hcases:q = 1 ∨ q = 89:=by
        have:∀ k ∈ Finset.Icc 1 89,k ∣ 89 → k = 1 ∨ k = 89:=by decide
        exact this q (Finset.mem_Icc.mpr ⟨hq0,hq_le⟩) hqd
      rcases hcases with rfl | rfl
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
    have ZM:=Q1 (d:=89) [(89,1)] hl_dvd hlog
    rw [ZM,hφ]
    have htot1:Nat.totient 1 = 1:=by decide
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,hφN,htot1]
    have hp89:=plog_89
    norm_num; linarith only [hp89]
  have hbeta:((50369:ℝ)/10000) ≤ Real.log ((308:ℝ)/2) ∧ Real.log ((308:ℝ)/2) ≤ ((5037:ℝ)/1000):=by
    rw [show (308:ℝ)/2 = (154:ℝ) by norm_num]
    have hs:=Zj (17) (-12) (4) (((81920000:ℝ)/531441)) (by norm_num)
    have hr:=Zi (r:=(154:ℝ)) (s:=((81920000:ℝ)/531441)) (by norm_num) (by norm_num)
    constructor <;> linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr.1,hr.2]
  have hld:Real.log (89:ℝ) ≤ ((44887:ℝ)/10000):=by
    have hs:=Zj (-10) (6) (3) (((91125:ℝ)/1024)) (by norm_num)
    have hr:=(Zi (r:=(89:ℝ)) (s:=((91125:ℝ)/1024)) (by norm_num) (by norm_num)).2
    linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hu_hi:Real.log ((1143000000000:ℕ):ℝ) ≤ ((277647:ℝ)/10000):=by
    have Ya:((1143000000000:ℕ):ℝ) = (2:ℝ)^(9:ℕ)*(5:ℝ)^(9:ℕ)*(1143:ℝ):=by norm_num
    rw [Ya,Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    have hs:=Zj (5) (-7) (7) (((2500000:ℝ)/2187)) (by norm_num)
    have hr:=(Zi (r:=(1143:ℝ)) (s:=((2500000:ℝ)/2187)) (by norm_num) (by norm_num)).2
    norm_num only [Nat.cast_ofNat]; linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hP2:1/(8*Real.pi) ≤ ((39789:ℝ)/1000000):=by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1]
  have hP1:(((44887:ℝ)/10000) - ((50369:ℝ)/10000))/(2*Real.pi) - 0.208 ≤ (-(18453:ℝ)/62500):=by
    have h1:(((44887:ℝ)/10000) - ((50369:ℝ)/10000))/(2*Real.pi) ≤ (((44887:ℝ)/10000) - ((50369:ℝ)/10000))/(2*(3.141593:ℝ)):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  have hP0:(((5037:ℝ)/1000)^2/2 - ((44887:ℝ)/10000)*((50369:ℝ)/10000))/Real.pi + 0.416*((5037:ℝ)/1000) + 1.922*((44887:ℝ)/10000) + 11.232 ≤ ((375919:ℝ)/20000):=by
    have h1:(((5037:ℝ)/1000)^2/2 - ((44887:ℝ)/10000)*((50369:ℝ)/10000))/Real.pi ≤ (((5037:ℝ)/1000)^2/2 - ((44887:ℝ)/10000)*((50369:ℝ)/10000))/(3.141593:ℝ):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  exact Q2 (d:=89) (a:=a) (X:=1143000000000) (c:=308) (L_avg:=((44887:ℝ)/10000))
    (A2:=((199:ℝ)/5000)) (A1:=(-(14597:ℝ)/50000)) (A0:=((220889:ℝ)/10000))
    (u_hi:=((277647:ℝ)/10000)) (s_lo:=1069111)
    (by decide) (by decide) ha (by decide) (by norm_num) (by norm_num) (by norm_num) Z7
    (by norm_num) (by norm_num) hu_hi (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun u h1 h2 => by nlinarith [sq_nonneg u])
    (by norm_num)
    (QS (ex0:=((99:ℝ)/2500000)) (ex1:=((129:ℝ)/10000000))
      hφ (by norm_num) (by norm_num) (by norm_num) (by norm_num) hbeta (by norm_num) (by norm_num)
      hld (by norm_num) hP2 hP1 hP0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun u hu => by nlinarith [sq_nonneg u])) n hn

end AnalyticTail64

end
