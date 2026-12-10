import Conjectures.Cuts.Taskaf9de710fbe2647053d3ac17.Analytic03

noncomputable section

namespace AnalyticTail64
open Real Finset ScanData64
open Conjectures.Goldbach.GmUnsmoothPsiApAux

theorem tail_91 (a n:ℕ) (ha:a.Coprime 91) (hn:Xcut64 91 ≤ n) :
    |∑ k ∈ Finset.range (n+1) with k % 91 = a % 91, ArithmeticFunction.vonMangoldt k -
      (n:ℝ)/((91:ℕ).totient:ℝ)| ≤ (n:ℝ)/(862*Real.log (n:ℝ)) := by
  have h2:=Y3; have h3:=Y8; have h5:=Y5; have hpi:=QN
  have hφN:Nat.totient 91 = 72:=by decide
  have hφ:((91:ℕ).totient:ℝ) = 72:=by rw [hφN]; norm_num
  have Z7:(∑ χ:DirichletCharacter ℂ 91,Real.log (χ.conductor:ℝ)) ≤ (((91:ℕ).totient:ℝ) - 1)*((2518:ℝ)/625):=by
    have hl_dvd:∀ pm ∈ ([(7,13),(13,7)]:List (ℕ × ℕ)),0 < pm.2 ∧ pm.2 ∣ 91:=by
      intro pm hpm; simp only [List.mem_cons,List.not_mem_nil,or_false] at hpm
      rcases hpm with rfl | rfl <;> decide
    have hlog:∀ q:ℕ,0 < q → q ∣ 91 → Real.log (q:ℝ) = (([(7,13),(13,7)]:List (ℕ × ℕ)).map (fun pm =>if ¬ q ∣ pm.2 then Real.log (pm.1:ℝ) else 0)).sum:=by
      intro q hq0 hqd
      have hq_le:q ≤ 91:=Nat.le_of_dvd (by decide) hqd
      have hcases:q = 1 ∨ q = 7 ∨ q = 13 ∨ q = 91:=by
        have:∀ k ∈ Finset.Icc 1 91,k ∣ 91 → k = 1 ∨ k = 7 ∨ k = 13 ∨ k = 91:=by decide
        exact this q (Finset.mem_Icc.mpr ⟨hq0,hq_le⟩) hqd
      rcases hcases with rfl | rfl | rfl | rfl
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        have hfac:(91:ℝ) = (7:ℝ)*(13:ℝ):=by norm_num
        norm_num; rw [hfac]
        repeat rw [Real.log_mul (by positivity) (by positivity)]
    have ZM:=Q1 (d:=91) [(7,13),(13,7)] hl_dvd hlog
    rw [ZM,hφ]
    have htot7:Nat.totient 7 = 6:=by decide
    have htot13:Nat.totient 13 = 12:=by decide
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,hφN,htot7,htot13]
    have hp7:=plog_7; have hp13:=plog_13
    norm_num; linarith only [hp7,hp13]
  have hbeta:((24181:ℝ)/5000) ≤ Real.log ((252:ℝ)/2) ∧ Real.log ((252:ℝ)/2) ≤ ((48363:ℝ)/10000):=by
    rw [show (252:ℝ)/2 = (126:ℝ) by norm_num]
    have hs:=Zj (2) (9) (-4) (((78732:ℝ)/625)) (by norm_num)
    have hr:=Zi (r:=(126:ℝ)) (s:=((78732:ℝ)/625)) (by norm_num) (by norm_num)
    constructor <;> linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr.1,hr.2]
  have hld:Real.log (91:ℝ) ≤ ((45109:ℝ)/10000):=by
    have hs:=Zj (12) (-2) (-1) (((4096:ℝ)/45)) (by norm_num)
    have hr:=(Zi (r:=(91:ℝ)) (s:=((4096:ℝ)/45)) (by norm_num) (by norm_num)).2
    linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hu_hi:Real.log ((1057000000000:ℕ):ℝ) ≤ ((55373:ℝ)/2000):=by
    have Ya:((1057000000000:ℕ):ℝ) = (2:ℝ)^(9:ℕ)*(5:ℝ)^(9:ℕ)*(1057:ℝ):=by norm_num
    rw [Ya,Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    have hs:=Zj (19) (9) (-10) (((10319560704:ℝ)/9765625)) (by norm_num)
    have hr:=(Zi (r:=(1057:ℝ)) (s:=((10319560704:ℝ)/9765625)) (by norm_num) (by norm_num)).2
    norm_num only [Nat.cast_ofNat]; linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hP2:1/(8*Real.pi) ≤ ((39789:ℝ)/1000000):=by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1]
  have hP1:(((2518:ℝ)/625) - ((24181:ℝ)/5000))/(2*Real.pi) - 0.208 ≤ (-(336501:ℝ)/1000000):=by
    have h1:(((2518:ℝ)/625) - ((24181:ℝ)/5000))/(2*Real.pi) ≤ (((2518:ℝ)/625) - ((24181:ℝ)/5000))/(2*(3.141593:ℝ)):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  have hP0:(((48363:ℝ)/10000)^2/2 - ((2518:ℝ)/625)*((24181:ℝ)/5000))/Real.pi + 0.416*((48363:ℝ)/10000) + 1.922*((2518:ℝ)/625) + 11.232 ≤ ((1850789:ℝ)/100000):=by
    have h1:(((48363:ℝ)/10000)^2/2 - ((2518:ℝ)/625)*((24181:ℝ)/5000))/Real.pi ≤ (((48363:ℝ)/10000)^2/2 - ((2518:ℝ)/625)*((24181:ℝ)/5000))/(3.141593:ℝ):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  exact Q2 (d:=91) (a:=a) (X:=1057000000000) (c:=252) (L_avg:=((2518:ℝ)/625))
    (A2:=((199:ℝ)/5000)) (A1:=(-(33189:ℝ)/100000)) (A0:=((217573:ℝ)/10000))
    (u_hi:=((55373:ℝ)/2000)) (s_lo:=1028105)
    (by decide) (by decide) ha (by decide) (by norm_num) (by norm_num) (by norm_num) Z7
    (by norm_num) (by norm_num) hu_hi (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun u h1 h2 => by nlinarith [sq_nonneg u])
    (by norm_num)
    (QS (ex0:=((3:ℝ)/80000)) (ex1:=((129:ℝ)/10000000))
      hφ (by norm_num) (by norm_num) (by norm_num) (by norm_num) hbeta (by norm_num) (by norm_num)
      hld (by norm_num) hP2 hP1 hP0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun u hu => by nlinarith [sq_nonneg u])) n hn
theorem tail_92 (a n:ℕ) (ha:a.Coprime 92) (hn:Xcut64 92 ≤ n) :
    |∑ k ∈ Finset.range (n+1) with k % 92 = a % 92, ArithmeticFunction.vonMangoldt k -
      (n:ℝ)/((92:ℕ).totient:ℝ)| ≤ (n:ℝ)/(862*Real.log (n:ℝ)) := by
  have h2:=Y3; have h3:=Y8; have h5:=Y5; have hpi:=QN
  have hφN:Nat.totient 92 = 44:=by decide
  have hφ:((92:ℕ).totient:ℝ) = 44:=by rw [hφN]; norm_num
  have Z7:(∑ χ:DirichletCharacter ℂ 92,Real.log (χ.conductor:ℝ)) ≤ (((92:ℕ).totient:ℝ) - 1)*((37719:ℝ)/10000):=by
    have hl_dvd:∀ pm ∈ ([(2,46),(2,23),(23,4)]:List (ℕ × ℕ)),0 < pm.2 ∧ pm.2 ∣ 92:=by
      intro pm hpm; simp only [List.mem_cons,List.not_mem_nil,or_false] at hpm
      rcases hpm with rfl | rfl | rfl <;> decide
    have hlog:∀ q:ℕ,0 < q → q ∣ 92 → Real.log (q:ℝ) = (([(2,46),(2,23),(23,4)]:List (ℕ × ℕ)).map (fun pm =>if ¬ q ∣ pm.2 then Real.log (pm.1:ℝ) else 0)).sum:=by
      intro q hq0 hqd
      have hq_le:q ≤ 92:=Nat.le_of_dvd (by decide) hqd
      have hcases:q = 1 ∨ q = 2 ∨ q = 4 ∨ q = 23 ∨ q = 46 ∨ q = 92:=by
        have:∀ k ∈ Finset.Icc 1 92,k ∣ 92 → k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 23 ∨ k = 46 ∨ k = 92:=by decide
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
        have hfac:(46:ℝ) = (2:ℝ)*(23:ℝ):=by norm_num
        norm_num; rw [hfac]
        repeat rw [Real.log_mul (by positivity) (by positivity)]
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        have hfac:(92:ℝ) = (2:ℝ)*(2:ℝ)*(23:ℝ):=by norm_num
        norm_num; rw [hfac]
        repeat rw [Real.log_mul (by positivity) (by positivity)]
        ring
    have ZM:=Q1 (d:=92) [(2,46),(2,23),(23,4)] hl_dvd hlog
    rw [ZM,hφ]
    have htot4:Nat.totient 4 = 2:=by decide
    have htot23:Nat.totient 23 = 22:=by decide
    have htot46:Nat.totient 46 = 22:=by decide
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,hφN,htot4,htot23,htot46]
    have hp2:=plog_2; have hp23:=plog_23
    norm_num; linarith only [hp2,hp23]
  have hbeta:((11077:ℝ)/2500) ≤ Real.log ((168:ℝ)/2) ∧ Real.log ((168:ℝ)/2) ≤ ((44309:ℝ)/10000):=by
    rw [show (168:ℝ)/2 = (84:ℝ) by norm_num]
    have hs:=Zj (3) (8) (-4) (((52488:ℝ)/625)) (by norm_num)
    have hr:=Zi (r:=(84:ℝ)) (s:=((52488:ℝ)/625)) (by norm_num) (by norm_num)
    constructor <;> linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr.1,hr.2]
  have hld:Real.log (92:ℝ) ≤ ((22609:ℝ)/5000):=by
    have hs:=Zj (23) (-6) (-3) (((8388608:ℝ)/91125)) (by norm_num)
    have hr:=(Zi (r:=(92:ℝ)) (s:=((8388608:ℝ)/91125)) (by norm_num) (by norm_num)).2
    linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hu_hi:Real.log ((1087000000000:ℕ):ℝ) ≤ ((55429:ℝ)/2000):=by
    have Ya:((1087000000000:ℕ):ℝ) = (2:ℝ)^(9:ℕ)*(5:ℝ)^(9:ℕ)*(1087:ℝ):=by norm_num
    rw [Ya,Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    have hs:=Zj (20) (4) (-7) (((84934656:ℝ)/78125)) (by norm_num)
    have hr:=(Zi (r:=(1087:ℝ)) (s:=((84934656:ℝ)/78125)) (by norm_num) (by norm_num)).2
    norm_num only [Nat.cast_ofNat]; linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hP2:1/(8*Real.pi) ≤ ((39789:ℝ)/1000000):=by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1]
  have hP1:(((37719:ℝ)/10000) - ((11077:ℝ)/2500))/(2*Real.pi) - 0.208 ≤ (-(312867:ℝ)/1000000):=by
    have h1:(((37719:ℝ)/10000) - ((11077:ℝ)/2500))/(2*Real.pi) ≤ (((37719:ℝ)/10000) - ((11077:ℝ)/2500))/(2*(3.141593:ℝ)):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  have hP0:(((44309:ℝ)/10000)^2/2 - ((37719:ℝ)/10000)*((11077:ℝ)/2500))/Real.pi + 0.416*((44309:ℝ)/10000) + 1.922*((37719:ℝ)/10000) + 11.232 ≤ ((113311:ℝ)/6250):=by
    have h1:(((44309:ℝ)/10000)^2/2 - ((37719:ℝ)/10000)*((11077:ℝ)/2500))/Real.pi ≤ (((44309:ℝ)/10000)^2/2 - ((37719:ℝ)/10000)*((11077:ℝ)/2500))/(3.141593:ℝ):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  exact Q2 (d:=92) (a:=a) (X:=1087000000000) (c:=168) (L_avg:=((37719:ℝ)/10000))
    (A2:=((199:ℝ)/5000)) (A1:=(-(30581:ℝ)/100000)) (A0:=((13464:ℝ)/625))
    (u_hi:=((55429:ℝ)/2000)) (s_lo:=1042592)
    (by decide) (by decide) ha (by decide) (by norm_num) (by norm_num) (by norm_num) Z7
    (by norm_num) (by norm_num) hu_hi (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun u h1 h2 => by nlinarith [sq_nonneg u])
    (by norm_num)
    (QS (ex0:=((91:ℝ)/2500000)) (ex1:=((129:ℝ)/10000000))
      hφ (by norm_num) (by norm_num) (by norm_num) (by norm_num) hbeta (by norm_num) (by norm_num)
      hld (by norm_num) hP2 hP1 hP0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun u hu => by nlinarith [sq_nonneg u])) n hn
theorem tail_93 (a n:ℕ) (ha:a.Coprime 93) (hn:Xcut64 93 ≤ n) :
    |∑ k ∈ Finset.range (n+1) with k % 93 = a % 93, ArithmeticFunction.vonMangoldt k -
      (n:ℝ)/((93:ℕ).totient:ℝ)| ≤ (n:ℝ)/(862*Real.log (n:ℝ)) := by
  have h2:=Y3; have h3:=Y8; have h5:=Y5; have hpi:=QN
  have hφN:Nat.totient 93 = 60:=by decide
  have hφ:((93:ℕ).totient:ℝ) = 60:=by rw [hφN]; norm_num
  have Z7:(∑ χ:DirichletCharacter ℂ 93,Real.log (χ.conductor:ℝ)) ≤ (((93:ℕ).totient:ℝ) - 1)*((7869:ℝ)/2000):=by
    have hl_dvd:∀ pm ∈ ([(3,31),(31,3)]:List (ℕ × ℕ)),0 < pm.2 ∧ pm.2 ∣ 93:=by
      intro pm hpm; simp only [List.mem_cons,List.not_mem_nil,or_false] at hpm
      rcases hpm with rfl | rfl <;> decide
    have hlog:∀ q:ℕ,0 < q → q ∣ 93 → Real.log (q:ℝ) = (([(3,31),(31,3)]:List (ℕ × ℕ)).map (fun pm =>if ¬ q ∣ pm.2 then Real.log (pm.1:ℝ) else 0)).sum:=by
      intro q hq0 hqd
      have hq_le:q ≤ 93:=Nat.le_of_dvd (by decide) hqd
      have hcases:q = 1 ∨ q = 3 ∨ q = 31 ∨ q = 93:=by
        have:∀ k ∈ Finset.Icc 1 93,k ∣ 93 → k = 1 ∨ k = 3 ∨ k = 31 ∨ k = 93:=by decide
        exact this q (Finset.mem_Icc.mpr ⟨hq0,hq_le⟩) hqd
      rcases hcases with rfl | rfl | rfl | rfl
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        have hfac:(93:ℝ) = (3:ℝ)*(31:ℝ):=by norm_num
        norm_num; rw [hfac]
        repeat rw [Real.log_mul (by positivity) (by positivity)]
    have ZM:=Q1 (d:=93) [(3,31),(31,3)] hl_dvd hlog
    rw [ZM,hφ]
    have htot3:Nat.totient 3 = 2:=by decide
    have htot31:Nat.totient 31 = 30:=by decide
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,hφN,htot3,htot31]
    have hp3:=plog_3; have hp31:=plog_31
    norm_num; linarith only [hp3,hp31]
  have hbeta:((46539:ℝ)/10000) ≤ Real.log ((210:ℝ)/2) ∧ Real.log ((210:ℝ)/2) ≤ ((2327:ℝ)/500):=by
    rw [show (210:ℝ)/2 = (105:ℝ) by norm_num]
    have hs:=Zj (1) (8) (-3) (((13122:ℝ)/125)) (by norm_num)
    have hr:=Zi (r:=(105:ℝ)) (s:=((13122:ℝ)/125)) (by norm_num) (by norm_num)
    constructor <;> linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr.1,hr.2]
  have hld:Real.log (93:ℝ) ≤ ((22663:ℝ)/5000):=by
    have hs:=Zj (-4) (-8) (10) (((9765625:ℝ)/104976)) (by norm_num)
    have hr:=(Zi (r:=(93:ℝ)) (s:=((9765625:ℝ)/104976)) (by norm_num) (by norm_num)).2
    linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hu_hi:Real.log ((1069000000000:ℕ):ℝ) ≤ ((138489:ℝ)/5000):=by
    have Ya:((1069000000000:ℕ):ℝ) = (2:ℝ)^(9:ℕ)*(5:ℝ)^(9:ℕ)*(1069:ℝ):=by norm_num
    rw [Ya,Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    have hs:=Zj (-8) (7) (3) (((273375:ℝ)/256)) (by norm_num)
    have hr:=(Zi (r:=(1069:ℝ)) (s:=((273375:ℝ)/256)) (by norm_num) (by norm_num)).2
    norm_num only [Nat.cast_ofNat]; linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hP2:1/(8*Real.pi) ≤ ((39789:ℝ)/1000000):=by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1]
  have hP1:(((7869:ℝ)/2000) - ((46539:ℝ)/10000))/(2*Real.pi) - 0.208 ≤ (-(5039:ℝ)/15625):=by
    have h1:(((7869:ℝ)/2000) - ((46539:ℝ)/10000))/(2*Real.pi) ≤ (((7869:ℝ)/2000) - ((46539:ℝ)/10000))/(2*(3.141593:ℝ)):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  have hP0:(((2327:ℝ)/500)^2/2 - ((7869:ℝ)/2000)*((46539:ℝ)/10000))/Real.pi + 0.416*((2327:ℝ)/500) + 1.922*((7869:ℝ)/2000) + 11.232 ≤ ((1834893:ℝ)/100000):=by
    have h1:(((2327:ℝ)/500)^2/2 - ((7869:ℝ)/2000)*((46539:ℝ)/10000))/Real.pi ≤ (((2327:ℝ)/500)^2/2 - ((7869:ℝ)/2000)*((46539:ℝ)/10000))/(3.141593:ℝ):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  exact Q2 (d:=93) (a:=a) (X:=1069000000000) (c:=210) (L_avg:=((7869:ℝ)/2000))
    (A2:=((199:ℝ)/5000)) (A1:=(-(15859:ℝ)/50000)) (A0:=((43099:ℝ)/2000))
    (u_hi:=((138489:ℝ)/5000)) (s_lo:=1033924)
    (by decide) (by decide) ha (by decide) (by norm_num) (by norm_num) (by norm_num) Z7
    (by norm_num) (by norm_num) hu_hi (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun u h1 h2 => by nlinarith [sq_nonneg u])
    (by norm_num)
    (QS (ex0:=((371:ℝ)/10000000)) (ex1:=((13:ℝ)/1000000))
      hφ (by norm_num) (by norm_num) (by norm_num) (by norm_num) hbeta (by norm_num) (by norm_num)
      hld (by norm_num) hP2 hP1 hP0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun u hu => by nlinarith [sq_nonneg u])) n hn
theorem tail_95 (a n:ℕ) (ha:a.Coprime 95) (hn:Xcut64 95 ≤ n) :
    |∑ k ∈ Finset.range (n+1) with k % 95 = a % 95, ArithmeticFunction.vonMangoldt k -
      (n:ℝ)/((95:ℕ).totient:ℝ)| ≤ (n:ℝ)/(862*Real.log (n:ℝ)) := by
  have h2:=Y3; have h3:=Y8; have h5:=Y5; have hpi:=QN
  have hφN:Nat.totient 95 = 72:=by decide
  have hφ:((95:ℕ).totient:ℝ) = 72:=by rw [hφN]; norm_num
  have Z7:(∑ χ:DirichletCharacter ℂ 95,Real.log (χ.conductor:ℝ)) ≤ (((95:ℕ).totient:ℝ) - 1)*((20221:ℝ)/5000):=by
    have hl_dvd:∀ pm ∈ ([(5,19),(19,5)]:List (ℕ × ℕ)),0 < pm.2 ∧ pm.2 ∣ 95:=by
      intro pm hpm; simp only [List.mem_cons,List.not_mem_nil,or_false] at hpm
      rcases hpm with rfl | rfl <;> decide
    have hlog:∀ q:ℕ,0 < q → q ∣ 95 → Real.log (q:ℝ) = (([(5,19),(19,5)]:List (ℕ × ℕ)).map (fun pm =>if ¬ q ∣ pm.2 then Real.log (pm.1:ℝ) else 0)).sum:=by
      intro q hq0 hqd
      have hq_le:q ≤ 95:=Nat.le_of_dvd (by decide) hqd
      have hcases:q = 1 ∨ q = 5 ∨ q = 19 ∨ q = 95:=by
        have:∀ k ∈ Finset.Icc 1 95,k ∣ 95 → k = 1 ∨ k = 5 ∨ k = 19 ∨ k = 95:=by decide
        exact this q (Finset.mem_Icc.mpr ⟨hq0,hq_le⟩) hqd
      rcases hcases with rfl | rfl | rfl | rfl
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        have hfac:(95:ℝ) = (5:ℝ)*(19:ℝ):=by norm_num
        norm_num; rw [hfac]
        repeat rw [Real.log_mul (by positivity) (by positivity)]
    have ZM:=Q1 (d:=95) [(5,19),(19,5)] hl_dvd hlog
    rw [ZM,hφ]
    have htot5:Nat.totient 5 = 4:=by decide
    have htot19:Nat.totient 19 = 18:=by decide
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,hφN,htot5,htot19]
    have hp5:=plog_5; have hp19:=plog_19
    norm_num; linarith only [hp5,hp19]
  have hbeta:((24181:ℝ)/5000) ≤ Real.log ((252:ℝ)/2) ∧ Real.log ((252:ℝ)/2) ≤ ((48363:ℝ)/10000):=by
    rw [show (252:ℝ)/2 = (126:ℝ) by norm_num]
    have hs:=Zj (2) (9) (-4) (((78732:ℝ)/625)) (by norm_num)
    have hr:=Zi (r:=(126:ℝ)) (s:=((78732:ℝ)/625)) (by norm_num) (by norm_num)
    constructor <;> linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr.1,hr.2]
  have hld:Real.log (95:ℝ) ≤ ((45539:ℝ)/10000):=by
    have hs:=Zj (-6) (5) (2) (((6075:ℝ)/64)) (by norm_num)
    have hr:=(Zi (r:=(95:ℝ)) (s:=((6075:ℝ)/64)) (by norm_num) (by norm_num)).2
    linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hu_hi:Real.log ((1062000000000:ℕ):ℝ) ≤ ((17307:ℝ)/625):=by
    have Ya:((1062000000000:ℕ):ℝ) = (2:ℝ)^(9:ℕ)*(5:ℝ)^(9:ℕ)*(1062:ℝ):=by norm_num
    rw [Ya,Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    have hs:=Zj (13) (4) (-4) (((663552:ℝ)/625)) (by norm_num)
    have hr:=(Zi (r:=(1062:ℝ)) (s:=((663552:ℝ)/625)) (by norm_num) (by norm_num)).2
    norm_num only [Nat.cast_ofNat]; linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hP2:1/(8*Real.pi) ≤ ((39789:ℝ)/1000000):=by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1]
  have hP1:(((20221:ℝ)/5000) - ((24181:ℝ)/5000))/(2*Real.pi) - 0.208 ≤ (-(6681:ℝ)/20000):=by
    have h1:(((20221:ℝ)/5000) - ((24181:ℝ)/5000))/(2*Real.pi) ≤ (((20221:ℝ)/5000) - ((24181:ℝ)/5000))/(2*(3.141593:ℝ)):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  have hP0:(((48363:ℝ)/10000)^2/2 - ((20221:ℝ)/5000)*((24181:ℝ)/5000))/Real.pi + 0.416*((48363:ℝ)/10000) + 1.922*((20221:ℝ)/5000) + 11.232 ≤ ((925689:ℝ)/50000):=by
    have h1:(((48363:ℝ)/10000)^2/2 - ((20221:ℝ)/5000)*((24181:ℝ)/5000))/Real.pi ≤ (((48363:ℝ)/10000)^2/2 - ((20221:ℝ)/5000)*((24181:ℝ)/5000))/(3.141593:ℝ):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  exact Q2 (d:=95) (a:=a) (X:=1062000000000) (c:=252) (L_avg:=((20221:ℝ)/5000))
    (A2:=((199:ℝ)/5000)) (A1:=(-(32947:ℝ)/100000)) (A0:=((217631:ℝ)/10000))
    (u_hi:=((17307:ℝ)/625)) (s_lo:=1030533)
    (by decide) (by decide) ha (by decide) (by norm_num) (by norm_num) (by norm_num) Z7
    (by norm_num) (by norm_num) hu_hi (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun u h1 h2 => by nlinarith [sq_nonneg u])
    (by norm_num)
    (QS (ex0:=((47:ℝ)/1250000)) (ex1:=((13:ℝ)/1000000))
      hφ (by norm_num) (by norm_num) (by norm_num) (by norm_num) hbeta (by norm_num) (by norm_num)
      hld (by norm_num) hP2 hP1 hP0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun u hu => by nlinarith [sq_nonneg u])) n hn
theorem tail_96 (a n:ℕ) (ha:a.Coprime 96) (hn:Xcut64 96 ≤ n) :
    |∑ k ∈ Finset.range (n+1) with k % 96 = a % 96, ArithmeticFunction.vonMangoldt k -
      (n:ℝ)/((96:ℕ).totient:ℝ)| ≤ (n:ℝ)/(862*Real.log (n:ℝ)) := by
  have h2:=Y3; have h3:=Y8; have h5:=Y5; have hpi:=QN
  have hφN:Nat.totient 96 = 32:=by decide
  have hφ:((96:ℕ).totient:ℝ) = 32:=by rw [hφN]; norm_num
  have Z7:(∑ χ:DirichletCharacter ℂ 96,Real.log (χ.conductor:ℝ)) ≤ (((96:ℕ).totient:ℝ) - 1)*((34291:ℝ)/10000):=by
    have hl_dvd:∀ pm ∈ ([(2,48),(2,24),(2,12),(2,6),(2,3),(3,32)]:List (ℕ × ℕ)),0 < pm.2 ∧ pm.2 ∣ 96:=by
      intro pm hpm; simp only [List.mem_cons,List.not_mem_nil,or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hlog:∀ q:ℕ,0 < q → q ∣ 96 → Real.log (q:ℝ) = (([(2,48),(2,24),(2,12),(2,6),(2,3),(3,32)]:List (ℕ × ℕ)).map (fun pm =>if ¬ q ∣ pm.2 then Real.log (pm.1:ℝ) else 0)).sum:=by
      intro q hq0 hqd
      have hq_le:q ≤ 96:=Nat.le_of_dvd (by decide) hqd
      have hcases:q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 6 ∨ q = 8 ∨ q = 12 ∨ q = 16 ∨ q = 24 ∨ q = 32 ∨ q = 48 ∨ q = 96:=by
        have:∀ k ∈ Finset.Icc 1 96,k ∣ 96 → k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 6 ∨ k = 8 ∨ k = 12 ∨ k = 16 ∨ k = 24 ∨ k = 32 ∨ k = 48 ∨ k = 96:=by decide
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
        have hfac:(32:ℝ) = (2:ℝ)*(2:ℝ)*(2:ℝ)*(2:ℝ)*(2:ℝ):=by norm_num
        norm_num; rw [hfac]
        repeat rw [Real.log_mul (by positivity) (by positivity)]
        ring
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        have hfac:(48:ℝ) = (2:ℝ)*(2:ℝ)*(2:ℝ)*(2:ℝ)*(3:ℝ):=by norm_num
        norm_num; rw [hfac]
        repeat rw [Real.log_mul (by positivity) (by positivity)]
        ring
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        have hfac:(96:ℝ) = (2:ℝ)*(2:ℝ)*(2:ℝ)*(2:ℝ)*(2:ℝ)*(3:ℝ):=by norm_num
        norm_num; rw [hfac]
        repeat rw [Real.log_mul (by positivity) (by positivity)]
        ring
    have ZM:=Q1 (d:=96) [(2,48),(2,24),(2,12),(2,6),(2,3),(3,32)] hl_dvd hlog
    rw [ZM,hφ]
    have htot3:Nat.totient 3 = 2:=by decide
    have htot6:Nat.totient 6 = 2:=by decide
    have htot12:Nat.totient 12 = 4:=by decide
    have htot24:Nat.totient 24 = 8:=by decide
    have htot32:Nat.totient 32 = 16:=by decide
    have htot48:Nat.totient 48 = 16:=by decide
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,hφN,htot3,htot6,htot12,htot24,htot32,htot48]
    have hp2:=plog_2; have hp3:=plog_3
    norm_num; linarith only [hp2,hp3]
  have hbeta:((40253:ℝ)/10000) ≤ Real.log ((112:ℝ)/2) ∧ Real.log ((112:ℝ)/2) ≤ ((20127:ℝ)/5000):=by
    rw [show (112:ℝ)/2 = (56:ℝ) by norm_num]
    have hs:=Zj (4) (7) (-4) (((34992:ℝ)/625)) (by norm_num)
    have hr:=Zi (r:=(56:ℝ)) (s:=((34992:ℝ)/625)) (by norm_num) (by norm_num)
    constructor <;> linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr.1,hr.2]
  have hld:Real.log (96:ℝ) ≤ ((11411:ℝ)/2500):=by
    have hs:=Zj (5) (1) (0) (((96:ℝ)/1)) (by norm_num)
    have hr:=(Zi (r:=(96:ℝ)) (s:=((96:ℝ)/1)) (by norm_num) (by norm_num)).2
    linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hu_hi:Real.log ((1054000000000:ℕ):ℝ) ≤ ((276837:ℝ)/10000):=by
    have Ya:((1054000000000:ℕ):ℝ) = (2:ℝ)^(9:ℕ)*(5:ℝ)^(9:ℕ)*(1054:ℝ):=by norm_num
    rw [Ya,Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    have hs:=Zj (11) (-5) (3) (((256000:ℝ)/243)) (by norm_num)
    have hr:=(Zi (r:=(1054:ℝ)) (s:=((256000:ℝ)/243)) (by norm_num) (by norm_num)).2
    norm_num only [Nat.cast_ofNat]; linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hP2:1/(8*Real.pi) ≤ ((39789:ℝ)/1000000):=by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1]
  have hP1:(((34291:ℝ)/10000) - ((40253:ℝ)/10000))/(2*Real.pi) - 0.208 ≤ (-(37861:ℝ)/125000):=by
    have h1:(((34291:ℝ)/10000) - ((40253:ℝ)/10000))/(2*Real.pi) ≤ (((34291:ℝ)/10000) - ((40253:ℝ)/10000))/(2*(3.141593:ℝ)):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  have hP0:(((20127:ℝ)/5000)^2/2 - ((34291:ℝ)/10000)*((40253:ℝ)/10000))/Real.pi + 0.416*((20127:ℝ)/5000) + 1.922*((34291:ℝ)/10000) + 11.232 ≤ ((884127:ℝ)/50000):=by
    have h1:(((20127:ℝ)/5000)^2/2 - ((34291:ℝ)/10000)*((40253:ℝ)/10000))/Real.pi ≤ (((20127:ℝ)/5000)^2/2 - ((34291:ℝ)/10000)*((40253:ℝ)/10000))/(3.141593:ℝ):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  exact Q2 (d:=96) (a:=a) (X:=1054000000000) (c:=112) (L_avg:=((34291:ℝ)/10000))
    (A2:=((199:ℝ)/5000)) (A1:=(-(29347:ℝ)/100000)) (A0:=((103181:ℝ)/5000))
    (u_hi:=((276837:ℝ)/10000)) (s_lo:=1026645)
    (by decide) (by decide) ha (by decide) (by norm_num) (by norm_num) (by norm_num) Z7
    (by norm_num) (by norm_num) hu_hi (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun u h1 h2 => by nlinarith [sq_nonneg u])
    (by norm_num)
    (QS (ex0:=((349:ℝ)/10000000)) (ex1:=((13:ℝ)/1000000))
      hφ (by norm_num) (by norm_num) (by norm_num) (by norm_num) hbeta (by norm_num) (by norm_num)
      hld (by norm_num) hP2 hP1 hP0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun u hu => by nlinarith [sq_nonneg u])) n hn
theorem tail_97 (a n:ℕ) (ha:a.Coprime 97) (hn:Xcut64 97 ≤ n) :
    |∑ k ∈ Finset.range (n+1) with k % 97 = a % 97, ArithmeticFunction.vonMangoldt k -
      (n:ℝ)/((97:ℕ).totient:ℝ)| ≤ (n:ℝ)/(862*Real.log (n:ℝ)) := by
  have h2:=Y3; have h3:=Y8; have h5:=Y5; have hpi:=QN
  have hφN:Nat.totient 97 = 96:=by decide
  have hφ:((97:ℕ).totient:ℝ) = 96:=by rw [hφN]; norm_num
  have Z7:(∑ χ:DirichletCharacter ℂ 97,Real.log (χ.conductor:ℝ)) ≤ (((97:ℕ).totient:ℝ) - 1)*((11437:ℝ)/2500):=by
    have hl_dvd:∀ pm ∈ ([(97,1)]:List (ℕ × ℕ)),0 < pm.2 ∧ pm.2 ∣ 97:=by
      intro pm hpm; simp only [List.mem_cons,List.not_mem_nil,or_false] at hpm
      rcases hpm with rfl; decide
    have hlog:∀ q:ℕ,0 < q → q ∣ 97 → Real.log (q:ℝ) = (([(97,1)]:List (ℕ × ℕ)).map (fun pm =>if ¬ q ∣ pm.2 then Real.log (pm.1:ℝ) else 0)).sum:=by
      intro q hq0 hqd
      have hq_le:q ≤ 97:=Nat.le_of_dvd (by decide) hqd
      have hcases:q = 1 ∨ q = 97:=by
        have:∀ k ∈ Finset.Icc 1 97,k ∣ 97 → k = 1 ∨ k = 97:=by decide
        exact this q (Finset.mem_Icc.mpr ⟨hq0,hq_le⟩) hqd
      rcases hcases with rfl | rfl
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
    have ZM:=Q1 (d:=97) [(97,1)] hl_dvd hlog
    rw [ZM,hφ]
    have htot1:Nat.totient 1 = 1:=by decide
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,hφN,htot1]
    have hp97:=plog_97
    norm_num; linarith only [hp97]
  have hbeta:((51239:ℝ)/10000) ≤ Real.log ((336:ℝ)/2) ∧ Real.log ((336:ℝ)/2) ≤ ((1281:ℝ)/250):=by
    rw [show (336:ℝ)/2 = (168:ℝ) by norm_num]
    have hs:=Zj (4) (8) (-4) (((104976:ℝ)/625)) (by norm_num)
    have hr:=Zi (r:=(168:ℝ)) (s:=((104976:ℝ)/625)) (by norm_num) (by norm_num)
    constructor <;> linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr.1,hr.2]
  have hld:Real.log (97:ℝ) ≤ ((11437:ℝ)/2500):=by
    have hs:=Zj (16) (-3) (-2) (((65536:ℝ)/675)) (by norm_num)
    have hr:=(Zi (r:=(97:ℝ)) (s:=((65536:ℝ)/675)) (by norm_num) (by norm_num)).2
    linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hu_hi:Real.log ((1148000000000:ℕ):ℝ) ≤ ((277691:ℝ)/10000):=by
    have Ya:((1148000000000:ℕ):ℝ) = (2:ℝ)^(9:ℕ)*(5:ℝ)^(9:ℕ)*(1148:ℝ):=by norm_num
    rw [Ya,Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    have hs:=Zj (13) (7) (-6) (((17915904:ℝ)/15625)) (by norm_num)
    have hr:=(Zi (r:=(1148:ℝ)) (s:=((17915904:ℝ)/15625)) (by norm_num) (by norm_num)).2
    norm_num only [Nat.cast_ofNat]; linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hP2:1/(8*Real.pi) ≤ ((39789:ℝ)/1000000):=by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1]
  have hP1:(((11437:ℝ)/2500) - ((51239:ℝ)/10000))/(2*Real.pi) - 0.208 ≤ (-(295391:ℝ)/1000000):=by
    have h1:(((11437:ℝ)/2500) - ((51239:ℝ)/10000))/(2*Real.pi) ≤ (((11437:ℝ)/2500) - ((51239:ℝ)/10000))/(2*(3.141593:ℝ)):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  have hP0:(((1281:ℝ)/250)^2/2 - ((11437:ℝ)/2500)*((51239:ℝ)/10000))/Real.pi + 0.416*((1281:ℝ)/250) + 1.922*((11437:ℝ)/2500) + 11.232 ≤ ((943679:ℝ)/50000):=by
    have h1:(((1281:ℝ)/250)^2/2 - ((11437:ℝ)/2500)*((51239:ℝ)/10000))/Real.pi ≤ (((1281:ℝ)/250)^2/2 - ((11437:ℝ)/2500)*((51239:ℝ)/10000))/(3.141593:ℝ):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  exact Q2 (d:=97) (a:=a) (X:=1148000000000) (c:=336) (L_avg:=((11437:ℝ)/2500))
    (A2:=((199:ℝ)/5000)) (A1:=(-(29237:ℝ)/100000)) (A0:=((44367:ℝ)/2000))
    (u_hi:=((277691:ℝ)/10000)) (s_lo:=1071447)
    (by decide) (by decide) ha (by decide) (by norm_num) (by norm_num) (by norm_num) Z7
    (by norm_num) (by norm_num) hu_hi (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun u h1 h2 => by nlinarith [sq_nonneg u])
    (by norm_num)
    (QS (ex0:=((399:ℝ)/10000000)) (ex1:=((13:ℝ)/1000000))
      hφ (by norm_num) (by norm_num) (by norm_num) (by norm_num) hbeta (by norm_num) (by norm_num)
      hld (by norm_num) hP2 hP1 hP0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun u hu => by nlinarith [sq_nonneg u])) n hn
theorem tail_99 (a n:ℕ) (ha:a.Coprime 99) (hn:Xcut64 99 ≤ n) :
    |∑ k ∈ Finset.range (n+1) with k % 99 = a % 99, ArithmeticFunction.vonMangoldt k -
      (n:ℝ)/((99:ℕ).totient:ℝ)| ≤ (n:ℝ)/(862*Real.log (n:ℝ)) := by
  have h2:=Y3; have h3:=Y8; have h5:=Y5; have hpi:=QN
  have hφN:Nat.totient 99 = 60:=by decide
  have hφ:((99:ℕ).totient:ℝ) = 60:=by rw [hφN]; norm_num
  have Z7:(∑ χ:DirichletCharacter ℂ 99,Real.log (χ.conductor:ℝ)) ≤ (((99:ℕ).totient:ℝ) - 1)*((19353:ℝ)/5000):=by
    have hl_dvd:∀ pm ∈ ([(3,33),(3,11),(11,9)]:List (ℕ × ℕ)),0 < pm.2 ∧ pm.2 ∣ 99:=by
      intro pm hpm; simp only [List.mem_cons,List.not_mem_nil,or_false] at hpm
      rcases hpm with rfl | rfl | rfl <;> decide
    have hlog:∀ q:ℕ,0 < q → q ∣ 99 → Real.log (q:ℝ) = (([(3,33),(3,11),(11,9)]:List (ℕ × ℕ)).map (fun pm =>if ¬ q ∣ pm.2 then Real.log (pm.1:ℝ) else 0)).sum:=by
      intro q hq0 hqd
      have hq_le:q ≤ 99:=Nat.le_of_dvd (by decide) hqd
      have hcases:q = 1 ∨ q = 3 ∨ q = 9 ∨ q = 11 ∨ q = 33 ∨ q = 99:=by
        have:∀ k ∈ Finset.Icc 1 99,k ∣ 99 → k = 1 ∨ k = 3 ∨ k = 9 ∨ k = 11 ∨ k = 33 ∨ k = 99:=by decide
        exact this q (Finset.mem_Icc.mpr ⟨hq0,hq_le⟩) hqd
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        have hfac:(9:ℝ) = (3:ℝ)*(3:ℝ):=by norm_num
        norm_num; rw [hfac]
        repeat rw [Real.log_mul (by positivity) (by positivity)]
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        have hfac:(33:ℝ) = (3:ℝ)*(11:ℝ):=by norm_num
        norm_num; rw [hfac]
        repeat rw [Real.log_mul (by positivity) (by positivity)]
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        have hfac:(99:ℝ) = (3:ℝ)*(3:ℝ)*(11:ℝ):=by norm_num
        norm_num; rw [hfac]
        repeat rw [Real.log_mul (by positivity) (by positivity)]
        ring
    have ZM:=Q1 (d:=99) [(3,33),(3,11),(11,9)] hl_dvd hlog
    rw [ZM,hφ]
    have htot9:Nat.totient 9 = 6:=by decide
    have htot11:Nat.totient 11 = 10:=by decide
    have htot33:Nat.totient 33 = 20:=by decide
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,hφN,htot9,htot11,htot33]
    have hp3:=plog_3; have hp11:=plog_11
    norm_num; linarith only [hp3,hp11]
  have hbeta:((46539:ℝ)/10000) ≤ Real.log ((210:ℝ)/2) ∧ Real.log ((210:ℝ)/2) ≤ ((2327:ℝ)/500):=by
    rw [show (210:ℝ)/2 = (105:ℝ) by norm_num]
    have hs:=Zj (1) (8) (-3) (((13122:ℝ)/125)) (by norm_num)
    have hr:=Zi (r:=(105:ℝ)) (s:=((13122:ℝ)/125)) (by norm_num) (by norm_num)
    constructor <;> linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr.1,hr.2]
  have hld:Real.log (99:ℝ) ≤ ((2872:ℝ)/625):=by
    have hs:=Zj (-24) (12) (5) (((1660753125:ℝ)/16777216)) (by norm_num)
    have hr:=(Zi (r:=(99:ℝ)) (s:=((1660753125:ℝ)/16777216)) (by norm_num) (by norm_num)).2
    linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hu_hi:Real.log ((1051000000000:ℕ):ℝ) ≤ ((34601:ℝ)/1250):=by
    have Ya:((1051000000000:ℕ):ℝ) = (2:ℝ)^(9:ℕ)*(5:ℝ)^(9:ℕ)*(1051:ℝ):=by norm_num
    rw [Ya,Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    have hs:=Zj (2) (8) (-2) (((26244:ℝ)/25)) (by norm_num)
    have hr:=(Zi (r:=(1051:ℝ)) (s:=((26244:ℝ)/25)) (by norm_num) (by norm_num)).2
    norm_num only [Nat.cast_ofNat]; linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hP2:1/(8*Real.pi) ≤ ((39789:ℝ)/1000000):=by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1]
  have hP1:(((19353:ℝ)/5000) - ((46539:ℝ)/10000))/(2*Real.pi) - 0.208 ≤ (-(166333:ℝ)/500000):=by
    have h1:(((19353:ℝ)/5000) - ((46539:ℝ)/10000))/(2*Real.pi) ≤ (((19353:ℝ)/5000) - ((46539:ℝ)/10000))/(2*(3.141593:ℝ)):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  have hP0:(((2327:ℝ)/500)^2/2 - ((19353:ℝ)/5000)*((46539:ℝ)/10000))/Real.pi + 0.416*((2327:ℝ)/500) + 1.922*((19353:ℝ)/5000) + 11.232 ≤ ((1832077:ℝ)/100000):=by
    have h1:(((2327:ℝ)/500)^2/2 - ((19353:ℝ)/5000)*((46539:ℝ)/10000))/Real.pi ≤ (((2327:ℝ)/500)^2/2 - ((19353:ℝ)/5000)*((46539:ℝ)/10000))/(3.141593:ℝ):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  exact Q2 (d:=99) (a:=a) (X:=1051000000000) (c:=210) (L_avg:=((19353:ℝ)/5000))
    (A2:=((199:ℝ)/5000)) (A1:=(-(16359:ℝ)/50000)) (A0:=((107609:ℝ)/5000))
    (u_hi:=((34601:ℝ)/1250)) (s_lo:=1025182)
    (by decide) (by decide) ha (by decide) (by norm_num) (by norm_num) (by norm_num) Z7
    (by norm_num) (by norm_num) hu_hi (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun u h1 h2 => by nlinarith [sq_nonneg u])
    (by norm_num)
    (QS (ex0:=((23:ℝ)/625000)) (ex1:=((131:ℝ)/10000000))
      hφ (by norm_num) (by norm_num) (by norm_num) (by norm_num) hbeta (by norm_num) (by norm_num)
      hld (by norm_num) hP2 hP1 hP0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun u hu => by nlinarith [sq_nonneg u])) n hn
theorem tail_100 (a n:ℕ) (ha:a.Coprime 100) (hn:Xcut64 100 ≤ n) :
    |∑ k ∈ Finset.range (n+1) with k % 100 = a % 100, ArithmeticFunction.vonMangoldt k -
      (n:ℝ)/((100:ℕ).totient:ℝ)| ≤ (n:ℝ)/(862*Real.log (n:ℝ)) := by
  have h2:=Y3; have h3:=Y8; have h5:=Y5; have hpi:=QN
  have hφN:Nat.totient 100 = 40:=by decide
  have hφ:((100:ℕ).totient:ℝ) = 40:=by rw [hφN]; norm_num
  have Z7:(∑ χ:DirichletCharacter ℂ 100,Real.log (χ.conductor:ℝ)) ≤ (((100:ℕ).totient:ℝ) - 1)*((35997:ℝ)/10000):=by
    have hl_dvd:∀ pm ∈ ([(2,50),(2,25),(5,20),(5,4)]:List (ℕ × ℕ)),0 < pm.2 ∧ pm.2 ∣ 100:=by
      intro pm hpm; simp only [List.mem_cons,List.not_mem_nil,or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl <;> decide
    have hlog:∀ q:ℕ,0 < q → q ∣ 100 → Real.log (q:ℝ) = (([(2,50),(2,25),(5,20),(5,4)]:List (ℕ × ℕ)).map (fun pm =>if ¬ q ∣ pm.2 then Real.log (pm.1:ℝ) else 0)).sum:=by
      intro q hq0 hqd
      have hq_le:q ≤ 100:=Nat.le_of_dvd (by decide) hqd
      have hcases:q = 1 ∨ q = 2 ∨ q = 4 ∨ q = 5 ∨ q = 10 ∨ q = 20 ∨ q = 25 ∨ q = 50 ∨ q = 100:=by
        have:∀ k ∈ Finset.Icc 1 100,k ∣ 100 → k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 5 ∨ k = 10 ∨ k = 20 ∨ k = 25 ∨ k = 50 ∨ k = 100:=by decide
        exact this q (Finset.mem_Icc.mpr ⟨hq0,hq_le⟩) hqd
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        have hfac:(4:ℝ) = (2:ℝ)*(2:ℝ):=by norm_num
        norm_num; rw [hfac]
        repeat rw [Real.log_mul (by positivity) (by positivity)]
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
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
        have hfac:(25:ℝ) = (5:ℝ)*(5:ℝ):=by norm_num
        norm_num; rw [hfac]
        repeat rw [Real.log_mul (by positivity) (by positivity)]
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        have hfac:(50:ℝ) = (2:ℝ)*(5:ℝ)*(5:ℝ):=by norm_num
        norm_num; rw [hfac]
        repeat rw [Real.log_mul (by positivity) (by positivity)]
        ring
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        have hfac:(100:ℝ) = (2:ℝ)*(2:ℝ)*(5:ℝ)*(5:ℝ):=by norm_num
        norm_num; rw [hfac]
        repeat rw [Real.log_mul (by positivity) (by positivity)]
        ring
    have ZM:=Q1 (d:=100) [(2,50),(2,25),(5,20),(5,4)] hl_dvd hlog
    rw [ZM,hφ]
    have htot4:Nat.totient 4 = 2:=by decide
    have htot20:Nat.totient 20 = 8:=by decide
    have htot25:Nat.totient 25 = 20:=by decide
    have htot50:Nat.totient 50 = 20:=by decide
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,hφN,htot4,htot20,htot25,htot50]
    have hp2:=plog_2; have hp5:=plog_5
    norm_num; linarith only [hp2,hp5]
  have hbeta:((10621:ℝ)/2500) ≤ Real.log ((140:ℝ)/2) ∧ Real.log ((140:ℝ)/2) ≤ ((8497:ℝ)/2000):=by
    rw [show (140:ℝ)/2 = (70:ℝ) by norm_num]
    have hs:=Zj (2) (7) (-3) (((8748:ℝ)/125)) (by norm_num)
    have hr:=Zi (r:=(70:ℝ)) (s:=((8748:ℝ)/125)) (by norm_num) (by norm_num)
    constructor <;> linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr.1,hr.2]
  have hld:Real.log (100:ℝ) ≤ ((11513:ℝ)/2500):=by
    have hs:=Zj (2) (0) (2) (((100:ℝ)/1)) (by norm_num)
    have hr:=(Zi (r:=(100:ℝ)) (s:=((100:ℝ)/1)) (by norm_num) (by norm_num)).2
    linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hu_hi:Real.log ((1058000000000:ℕ):ℝ) ≤ ((443:ℝ)/16):=by
    have Ya:((1058000000000:ℕ):ℝ) = (2:ℝ)^(9:ℕ)*(5:ℝ)^(9:ℕ)*(1058:ℝ):=by norm_num
    rw [Ya,Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    have hs:=Zj (5) (-10) (9) (((62500000:ℝ)/59049)) (by norm_num)
    have hr:=(Zi (r:=(1058:ℝ)) (s:=((62500000:ℝ)/59049)) (by norm_num) (by norm_num)).2
    norm_num only [Nat.cast_ofNat]; linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hP2:1/(8*Real.pi) ≤ ((39789:ℝ)/1000000):=by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1]
  have hP1:(((35997:ℝ)/10000) - ((10621:ℝ)/2500))/(2*Real.pi) - 0.208 ≤ (-(311243:ℝ)/1000000):=by
    have h1:(((35997:ℝ)/10000) - ((10621:ℝ)/2500))/(2*Real.pi) ≤ (((35997:ℝ)/10000) - ((10621:ℝ)/2500))/(2*(3.141593:ℝ)):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  have hP0:(((8497:ℝ)/2000)^2/2 - ((35997:ℝ)/10000)*((10621:ℝ)/2500))/Real.pi + 0.416*((8497:ℝ)/2000) + 1.922*((35997:ℝ)/10000) + 11.232 ≤ ((1792281:ℝ)/100000):=by
    have h1:(((8497:ℝ)/2000)^2/2 - ((35997:ℝ)/10000)*((10621:ℝ)/2500))/Real.pi ≤ (((8497:ℝ)/2000)^2/2 - ((35997:ℝ)/10000)*((10621:ℝ)/2500))/(3.141593:ℝ):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  exact Q2 (d:=100) (a:=a) (X:=1058000000000) (c:=140) (L_avg:=((35997:ℝ)/10000))
    (A2:=((199:ℝ)/5000)) (A1:=(-(30351:ℝ)/100000)) (A0:=((20981:ℝ)/1000))
    (u_hi:=((443:ℝ)/16)) (s_lo:=1028591)
    (by decide) (by decide) ha (by decide) (by norm_num) (by norm_num) (by norm_num) Z7
    (by norm_num) (by norm_num) hu_hi (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun u h1 h2 => by nlinarith [sq_nonneg u])
    (by norm_num)
    (QS (ex0:=((89:ℝ)/2500000)) (ex1:=((131:ℝ)/10000000))
      hφ (by norm_num) (by norm_num) (by norm_num) (by norm_num) hbeta (by norm_num) (by norm_num)
      hld (by norm_num) hP2 hP1 hP0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun u hu => by nlinarith [sq_nonneg u])) n hn
theorem tail_101 (a n:ℕ) (ha:a.Coprime 101) (hn:Xcut64 101 ≤ n) :
    |∑ k ∈ Finset.range (n+1) with k % 101 = a % 101, ArithmeticFunction.vonMangoldt k -
      (n:ℝ)/((101:ℕ).totient:ℝ)| ≤ (n:ℝ)/(862*Real.log (n:ℝ)) := by
  have h2:=Y3; have h3:=Y8; have h5:=Y5; have hpi:=QN
  have hφN:Nat.totient 101 = 100:=by decide
  have hφ:((101:ℕ).totient:ℝ) = 100:=by rw [hφN]; norm_num
  have Z7:(∑ χ:DirichletCharacter ℂ 101,Real.log (χ.conductor:ℝ)) ≤ (((101:ℕ).totient:ℝ) - 1)*((5769:ℝ)/1250):=by
    have hl_dvd:∀ pm ∈ ([(101,1)]:List (ℕ × ℕ)),0 < pm.2 ∧ pm.2 ∣ 101:=by
      intro pm hpm; simp only [List.mem_cons,List.not_mem_nil,or_false] at hpm
      rcases hpm with rfl; decide
    have hlog:∀ q:ℕ,0 < q → q ∣ 101 → Real.log (q:ℝ) = (([(101,1)]:List (ℕ × ℕ)).map (fun pm =>if ¬ q ∣ pm.2 then Real.log (pm.1:ℝ) else 0)).sum:=by
      intro q hq0 hqd
      have hq_le:q ≤ 101:=Nat.le_of_dvd (by decide) hqd
      have hcases:q = 1 ∨ q = 101:=by
        have:∀ k ∈ Finset.Icc 1 101,k ∣ 101 → k = 1 ∨ k = 101:=by decide
        exact this q (Finset.mem_Icc.mpr ⟨hq0,hq_le⟩) hqd
      rcases hcases with rfl | rfl
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
    have ZM:=Q1 (d:=101) [(101,1)] hl_dvd hlog
    rw [ZM,hφ]
    have htot1:Nat.totient 1 = 1:=by decide
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,hφN,htot1]
    have hp101:=plog_101
    norm_num; linarith only [hp101]
  have hbeta:((51647:ℝ)/10000) ≤ Real.log ((350:ℝ)/2) ∧ Real.log ((350:ℝ)/2) ≤ ((3228:ℝ)/625):=by
    rw [show (350:ℝ)/2 = (175:ℝ) by norm_num]
    have hs:=Zj (1) (7) (-2) (((4374:ℝ)/25)) (by norm_num)
    have hr:=Zi (r:=(175:ℝ)) (s:=((4374:ℝ)/25)) (by norm_num) (by norm_num)
    constructor <;> linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr.1,hr.2]
  have hld:Real.log (101:ℝ) ≤ ((5769:ℝ)/1250):=by
    have hs:=Zj (13) (-4) (0) (((8192:ℝ)/81)) (by norm_num)
    have hr:=(Zi (r:=(101:ℝ)) (s:=((8192:ℝ)/81)) (by norm_num) (by norm_num)).2
    linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hu_hi:Real.log ((1150000000000:ℕ):ℝ) ≤ ((69427:ℝ)/2500):=by
    have Ya:((1150000000000:ℕ):ℝ) = (2:ℝ)^(9:ℕ)*(5:ℝ)^(9:ℕ)*(1150:ℝ):=by norm_num
    rw [Ya,Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    have hs:=Zj (22) (-6) (-1) (((4194304:ℝ)/3645)) (by norm_num)
    have hr:=(Zi (r:=(1150:ℝ)) (s:=((4194304:ℝ)/3645)) (by norm_num) (by norm_num)).2
    norm_num only [Nat.cast_ofNat]; linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hP2:1/(8*Real.pi) ≤ ((39789:ℝ)/1000000):=by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1]
  have hP1:(((5769:ℝ)/1250) - ((51647:ℝ)/10000))/(2*Real.pi) - 0.208 ≤ (-(59091:ℝ)/200000):=by
    have h1:(((5769:ℝ)/1250) - ((51647:ℝ)/10000))/(2*Real.pi) ≤ (((5769:ℝ)/1250) - ((51647:ℝ)/10000))/(2*(3.141593:ℝ)):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  have hP0:(((3228:ℝ)/625)^2/2 - ((5769:ℝ)/1250)*((51647:ℝ)/10000))/Real.pi + 0.416*((3228:ℝ)/625) + 1.922*((5769:ℝ)/1250) + 11.232 ≤ ((1890919:ℝ)/100000):=by
    have h1:(((3228:ℝ)/625)^2/2 - ((5769:ℝ)/1250)*((51647:ℝ)/10000))/Real.pi ≤ (((3228:ℝ)/625)^2/2 - ((5769:ℝ)/1250)*((51647:ℝ)/10000))/(3.141593:ℝ):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  exact Q2 (d:=101) (a:=a) (X:=1150000000000) (c:=350) (L_avg:=((5769:ℝ)/1250))
    (A2:=((199:ℝ)/5000)) (A1:=(-(5851:ℝ)/20000)) (A0:=((222267:ℝ)/10000))
    (u_hi:=((69427:ℝ)/2500)) (s_lo:=1072380)
    (by decide) (by decide) ha (by decide) (by norm_num) (by norm_num) (by norm_num) Z7
    (by norm_num) (by norm_num) hu_hi (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun u h1 h2 => by nlinarith [sq_nonneg u])
    (by norm_num)
    (QS (ex0:=((401:ℝ)/10000000)) (ex1:=((131:ℝ)/10000000))
      hφ (by norm_num) (by norm_num) (by norm_num) (by norm_num) hbeta (by norm_num) (by norm_num)
      hld (by norm_num) hP2 hP1 hP0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun u hu => by nlinarith [sq_nonneg u])) n hn
theorem tail_103 (a n:ℕ) (ha:a.Coprime 103) (hn:Xcut64 103 ≤ n) :
    |∑ k ∈ Finset.range (n+1) with k % 103 = a % 103, ArithmeticFunction.vonMangoldt k -
      (n:ℝ)/((103:ℕ).totient:ℝ)| ≤ (n:ℝ)/(862*Real.log (n:ℝ)) := by
  have h2:=Y3; have h3:=Y8; have h5:=Y5; have hpi:=QN
  have hφN:Nat.totient 103 = 102:=by decide
  have hφ:((103:ℕ).totient:ℝ) = 102:=by rw [hφN]; norm_num
  have Z7:(∑ χ:DirichletCharacter ℂ 103,Real.log (χ.conductor:ℝ)) ≤ (((103:ℕ).totient:ℝ) - 1)*((11587:ℝ)/2500):=by
    have hl_dvd:∀ pm ∈ ([(103,1)]:List (ℕ × ℕ)),0 < pm.2 ∧ pm.2 ∣ 103:=by
      intro pm hpm; simp only [List.mem_cons,List.not_mem_nil,or_false] at hpm
      rcases hpm with rfl; decide
    have hlog:∀ q:ℕ,0 < q → q ∣ 103 → Real.log (q:ℝ) = (([(103,1)]:List (ℕ × ℕ)).map (fun pm =>if ¬ q ∣ pm.2 then Real.log (pm.1:ℝ) else 0)).sum:=by
      intro q hq0 hqd
      have hq_le:q ≤ 103:=Nat.le_of_dvd (by decide) hqd
      have hcases:q = 1 ∨ q = 103:=by
        have:∀ k ∈ Finset.Icc 1 103,k ∣ 103 → k = 1 ∨ k = 103:=by decide
        exact this q (Finset.mem_Icc.mpr ⟨hq0,hq_le⟩) hqd
      rcases hcases with rfl | rfl
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
    have ZM:=Q1 (d:=103) [(103,1)] hl_dvd hlog
    rw [ZM,hφ]
    have htot1:Nat.totient 1 = 1:=by decide
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,hφN,htot1]
    have hp103:=plog_103
    norm_num; linarith only [hp103]
  have hbeta:((26339:ℝ)/5000) ≤ Real.log ((388:ℝ)/2) ∧ Real.log ((388:ℝ)/2) ≤ ((52679:ℝ)/10000):=by
    rw [show (388:ℝ)/2 = (194:ℝ) by norm_num]
    have hs:=Zj (17) (-3) (-2) (((131072:ℝ)/675)) (by norm_num)
    have hr:=Zi (r:=(194:ℝ)) (s:=((131072:ℝ)/675)) (by norm_num) (by norm_num)
    constructor <;> linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr.1,hr.2]
  have hld:Real.log (103:ℝ) ≤ ((11587:ℝ)/2500):=by
    have hs:=Zj (-12) (3) (6) (((421875:ℝ)/4096)) (by norm_num)
    have hr:=(Zi (r:=(103:ℝ)) (s:=((421875:ℝ)/4096)) (by norm_num) (by norm_num)).2
    linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hu_hi:Real.log ((1151000000000:ℕ):ℝ) ≤ ((277717:ℝ)/10000):=by
    have Ya:((1151000000000:ℕ):ℝ) = (2:ℝ)^(9:ℕ)*(5:ℝ)^(9:ℕ)*(1151:ℝ):=by norm_num
    rw [Ya,Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    have hs:=Zj (22) (-6) (-1) (((4194304:ℝ)/3645)) (by norm_num)
    have hr:=(Zi (r:=(1151:ℝ)) (s:=((4194304:ℝ)/3645)) (by norm_num) (by norm_num)).2
    norm_num only [Nat.cast_ofNat]; linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hP2:1/(8*Real.pi) ≤ ((39789:ℝ)/1000000):=by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1]
  have hP1:(((11587:ℝ)/2500) - ((26339:ℝ)/5000))/(2*Real.pi) - 0.208 ≤ (-(61749:ℝ)/200000):=by
    have h1:(((11587:ℝ)/2500) - ((26339:ℝ)/5000))/(2*Real.pi) ≤ (((11587:ℝ)/2500) - ((26339:ℝ)/5000))/(2*(3.141593:ℝ)):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  have hP0:(((52679:ℝ)/10000)^2/2 - ((11587:ℝ)/2500)*((26339:ℝ)/5000))/Real.pi + 0.416*((52679:ℝ)/10000) + 1.922*((11587:ℝ)/2500) + 11.232 ≤ ((1897661:ℝ)/100000):=by
    have h1:(((52679:ℝ)/10000)^2/2 - ((11587:ℝ)/2500)*((26339:ℝ)/5000))/Real.pi ≤ (((52679:ℝ)/10000)^2/2 - ((11587:ℝ)/2500)*((26339:ℝ)/5000))/(3.141593:ℝ):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  exact Q2 (d:=103) (a:=a) (X:=1151000000000) (c:=388) (L_avg:=((11587:ℝ)/2500))
    (A2:=((199:ℝ)/5000)) (A1:=(-(30577:ℝ)/100000)) (A0:=((226013:ℝ)/10000))
    (u_hi:=((277717:ℝ)/10000)) (s_lo:=1072846)
    (by decide) (by decide) ha (by decide) (by norm_num) (by norm_num) (by norm_num) Z7
    (by norm_num) (by norm_num) hu_hi (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun u h1 h2 => by nlinarith [sq_nonneg u])
    (by norm_num)
    (QS (ex0:=((201:ℝ)/5000000)) (ex1:=((131:ℝ)/10000000))
      hφ (by norm_num) (by norm_num) (by norm_num) (by norm_num) hbeta (by norm_num) (by norm_num)
      hld (by norm_num) hP2 hP1 hP0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun u hu => by nlinarith [sq_nonneg u])) n hn
theorem tail_104 (a n:ℕ) (ha:a.Coprime 104) (hn:Xcut64 104 ≤ n) :
    |∑ k ∈ Finset.range (n+1) with k % 104 = a % 104, ArithmeticFunction.vonMangoldt k -
      (n:ℝ)/((104:ℕ).totient:ℝ)| ≤ (n:ℝ)/(862*Real.log (n:ℝ)) := by
  have h2:=Y3; have h3:=Y8; have h5:=Y5; have hpi:=QN
  have hφN:Nat.totient 104 = 48:=by decide
  have hφ:((104:ℕ).totient:ℝ) = 48:=by rw [hφN]; norm_num
  have Z7:(∑ χ:DirichletCharacter ℂ 104,Real.log (χ.conductor:ℝ)) ≤ (((104:ℕ).totient:ℝ) - 1)*((38171:ℝ)/10000):=by
    have hl_dvd:∀ pm ∈ ([(2,52),(2,26),(2,13),(13,8)]:List (ℕ × ℕ)),0 < pm.2 ∧ pm.2 ∣ 104:=by
      intro pm hpm; simp only [List.mem_cons,List.not_mem_nil,or_false] at hpm
      rcases hpm with rfl | rfl | rfl | rfl <;> decide
    have hlog:∀ q:ℕ,0 < q → q ∣ 104 → Real.log (q:ℝ) = (([(2,52),(2,26),(2,13),(13,8)]:List (ℕ × ℕ)).map (fun pm =>if ¬ q ∣ pm.2 then Real.log (pm.1:ℝ) else 0)).sum:=by
      intro q hq0 hqd
      have hq_le:q ≤ 104:=Nat.le_of_dvd (by decide) hqd
      have hcases:q = 1 ∨ q = 2 ∨ q = 4 ∨ q = 8 ∨ q = 13 ∨ q = 26 ∨ q = 52 ∨ q = 104:=by
        have:∀ k ∈ Finset.Icc 1 104,k ∣ 104 → k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 8 ∨ k = 13 ∨ k = 26 ∨ k = 52 ∨ k = 104:=by decide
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
        have hfac:(26:ℝ) = (2:ℝ)*(13:ℝ):=by norm_num
        norm_num; rw [hfac]
        repeat rw [Real.log_mul (by positivity) (by positivity)]
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        have hfac:(52:ℝ) = (2:ℝ)*(2:ℝ)*(13:ℝ):=by norm_num
        norm_num; rw [hfac]
        repeat rw [Real.log_mul (by positivity) (by positivity)]
        ring
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        have hfac:(104:ℝ) = (2:ℝ)*(2:ℝ)*(2:ℝ)*(13:ℝ):=by norm_num
        norm_num; rw [hfac]
        repeat rw [Real.log_mul (by positivity) (by positivity)]
        ring
    have ZM:=Q1 (d:=104) [(2,52),(2,26),(2,13),(13,8)] hl_dvd hlog
    rw [ZM,hφ]
    have htot8:Nat.totient 8 = 4:=by decide
    have htot13:Nat.totient 13 = 12:=by decide
    have htot26:Nat.totient 26 = 12:=by decide
    have htot52:Nat.totient 52 = 24:=by decide
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,hφN,htot8,htot13,htot26,htot52]
    have hp2:=plog_2; have hp13:=plog_13
    norm_num; linarith only [hp2,hp13]
  have hbeta:((11077:ℝ)/2500) ≤ Real.log ((168:ℝ)/2) ∧ Real.log ((168:ℝ)/2) ≤ ((44309:ℝ)/10000):=by
    rw [show (168:ℝ)/2 = (84:ℝ) by norm_num]
    have hs:=Zj (3) (8) (-4) (((52488:ℝ)/625)) (by norm_num)
    have hr:=Zi (r:=(84:ℝ)) (s:=((52488:ℝ)/625)) (by norm_num) (by norm_num)
    constructor <;> linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr.1,hr.2]
  have hld:Real.log (104:ℝ) ≤ ((11611:ℝ)/2500):=by
    have hs:=Zj (14) (-9) (3) (((2048000:ℝ)/19683)) (by norm_num)
    have hr:=(Zi (r:=(104:ℝ)) (s:=((2048000:ℝ)/19683)) (by norm_num) (by norm_num)).2
    linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hu_hi:Real.log ((1082000000000:ℕ):ℝ) ≤ ((277099:ℝ)/10000):=by
    have Ya:((1082000000000:ℕ):ℝ) = (2:ℝ)^(9:ℕ)*(5:ℝ)^(9:ℕ)*(1082:ℝ):=by norm_num
    rw [Ya,Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    have hs:=Zj (-12) (11) (2) (((4428675:ℝ)/4096)) (by norm_num)
    have hr:=(Zi (r:=(1082:ℝ)) (s:=((4428675:ℝ)/4096)) (by norm_num) (by norm_num)).2
    norm_num only [Nat.cast_ofNat]; linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hP2:1/(8*Real.pi) ≤ ((39789:ℝ)/1000000):=by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1]
  have hP1:(((38171:ℝ)/10000) - ((11077:ℝ)/2500))/(2*Real.pi) - 0.208 ≤ (-(305673:ℝ)/1000000):=by
    have h1:(((38171:ℝ)/10000) - ((11077:ℝ)/2500))/(2*Real.pi) ≤ (((38171:ℝ)/10000) - ((11077:ℝ)/2500))/(2*(3.141593:ℝ)):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  have hP0:(((44309:ℝ)/10000)^2/2 - ((38171:ℝ)/10000)*((11077:ℝ)/2500))/Real.pi + 0.416*((44309:ℝ)/10000) + 1.922*((38171:ℝ)/10000) + 11.232 ≤ ((226911:ℝ)/12500):=by
    have h1:(((44309:ℝ)/10000)^2/2 - ((38171:ℝ)/10000)*((11077:ℝ)/2500))/Real.pi ≤ (((44309:ℝ)/10000)^2/2 - ((38171:ℝ)/10000)*((11077:ℝ)/2500))/(3.141593:ℝ):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  exact Q2 (d:=104) (a:=a) (X:=1082000000000) (c:=168) (L_avg:=((38171:ℝ)/10000))
    (A2:=((199:ℝ)/5000)) (A1:=(-(1871:ℝ)/6250)) (A0:=((21281:ℝ)/1000))
    (u_hi:=((277099:ℝ)/10000)) (s_lo:=1040192)
    (by decide) (by decide) ha (by decide) (by norm_num) (by norm_num) (by norm_num) Z7
    (by norm_num) (by norm_num) hu_hi (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun u h1 h2 => by nlinarith [sq_nonneg u])
    (by norm_num)
    (QS (ex0:=((183:ℝ)/5000000)) (ex1:=((131:ℝ)/10000000))
      hφ (by norm_num) (by norm_num) (by norm_num) (by norm_num) hbeta (by norm_num) (by norm_num)
      hld (by norm_num) hP2 hP1 hP0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun u hu => by nlinarith [sq_nonneg u])) n hn
theorem tail_105 (a n:ℕ) (ha:a.Coprime 105) (hn:Xcut64 105 ≤ n) :
    |∑ k ∈ Finset.range (n+1) with k % 105 = a % 105, ArithmeticFunction.vonMangoldt k -
      (n:ℝ)/((105:ℕ).totient:ℝ)| ≤ (n:ℝ)/(862*Real.log (n:ℝ)) := by
  have h2:=Y3; have h3:=Y8; have h5:=Y5; have hpi:=QN
  have hφN:Nat.totient 105 = 48:=by decide
  have hφ:((105:ℕ).totient:ℝ) = 48:=by rw [hφN]; norm_num
  have Z7:(∑ χ:DirichletCharacter ℂ 105,Real.log (χ.conductor:ℝ)) ≤ (((105:ℕ).totient:ℝ) - 1)*((34499:ℝ)/10000):=by
    have hl_dvd:∀ pm ∈ ([(3,35),(5,21),(7,15)]:List (ℕ × ℕ)),0 < pm.2 ∧ pm.2 ∣ 105:=by
      intro pm hpm; simp only [List.mem_cons,List.not_mem_nil,or_false] at hpm
      rcases hpm with rfl | rfl | rfl <;> decide
    have hlog:∀ q:ℕ,0 < q → q ∣ 105 → Real.log (q:ℝ) = (([(3,35),(5,21),(7,15)]:List (ℕ × ℕ)).map (fun pm =>if ¬ q ∣ pm.2 then Real.log (pm.1:ℝ) else 0)).sum:=by
      intro q hq0 hqd
      have hq_le:q ≤ 105:=Nat.le_of_dvd (by decide) hqd
      have hcases:q = 1 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 15 ∨ q = 21 ∨ q = 35 ∨ q = 105:=by
        have:∀ k ∈ Finset.Icc 1 105,k ∣ 105 → k = 1 ∨ k = 3 ∨ k = 5 ∨ k = 7 ∨ k = 15 ∨ k = 21 ∨ k = 35 ∨ k = 105:=by decide
        exact this q (Finset.mem_Icc.mpr ⟨hq0,hq_le⟩) hqd
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; norm_num
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        have hfac:(15:ℝ) = (3:ℝ)*(5:ℝ):=by norm_num
        norm_num; rw [hfac]
        repeat rw [Real.log_mul (by positivity) (by positivity)]
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        have hfac:(21:ℝ) = (3:ℝ)*(7:ℝ):=by norm_num
        norm_num; rw [hfac]
        repeat rw [Real.log_mul (by positivity) (by positivity)]
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        have hfac:(35:ℝ) = (5:ℝ)*(7:ℝ):=by norm_num
        norm_num; rw [hfac]
        repeat rw [Real.log_mul (by positivity) (by positivity)]
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        have hfac:(105:ℝ) = (3:ℝ)*(5:ℝ)*(7:ℝ):=by norm_num
        norm_num; rw [hfac]
        repeat rw [Real.log_mul (by positivity) (by positivity)]
        ring
    have ZM:=Q1 (d:=105) [(3,35),(5,21),(7,15)] hl_dvd hlog
    rw [ZM,hφ]
    have htot15:Nat.totient 15 = 8:=by decide
    have htot21:Nat.totient 21 = 12:=by decide
    have htot35:Nat.totient 35 = 24:=by decide
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,hφN,htot15,htot21,htot35]
    have hp3:=plog_3; have hp5:=plog_5; have hp7:=plog_7
    norm_num; linarith only [hp3,hp5,hp7]
  have hbeta:((11077:ℝ)/2500) ≤ Real.log ((168:ℝ)/2) ∧ Real.log ((168:ℝ)/2) ≤ ((44309:ℝ)/10000):=by
    rw [show (168:ℝ)/2 = (84:ℝ) by norm_num]
    have hs:=Zj (3) (8) (-4) (((52488:ℝ)/625)) (by norm_num)
    have hr:=Zi (r:=(84:ℝ)) (s:=((52488:ℝ)/625)) (by norm_num) (by norm_num)
    constructor <;> linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr.1,hr.2]
  have hld:Real.log (105:ℝ) ≤ ((2327:ℝ)/500):=by
    have hs:=Zj (1) (8) (-3) (((13122:ℝ)/125)) (by norm_num)
    have hr:=(Zi (r:=(105:ℝ)) (s:=((13122:ℝ)/125)) (by norm_num) (by norm_num)).2
    linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hu_hi:Real.log ((980000000000:ℕ):ℝ) ≤ ((276109:ℝ)/10000):=by
    have Ya:((980000000000:ℕ):ℝ) = (2:ℝ)^(9:ℕ)*(5:ℝ)^(9:ℕ)*(980:ℝ):=by norm_num
    rw [Ya,Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    have hs:=Zj (19) (6) (-8) (((382205952:ℝ)/390625)) (by norm_num)
    have hr:=(Zi (r:=(980:ℝ)) (s:=((382205952:ℝ)/390625)) (by norm_num) (by norm_num)).2
    norm_num only [Nat.cast_ofNat]; linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,hs,hr]
  have hP2:1/(8*Real.pi) ≤ ((39789:ℝ)/1000000):=by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1]
  have hP1:(((34499:ℝ)/10000) - ((11077:ℝ)/2500))/(2*Real.pi) - 0.208 ≤ (-(72823:ℝ)/200000):=by
    have h1:(((34499:ℝ)/10000) - ((11077:ℝ)/2500))/(2*Real.pi) ≤ (((34499:ℝ)/10000) - ((11077:ℝ)/2500))/(2*(3.141593:ℝ)):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  have hP0:(((44309:ℝ)/10000)^2/2 - ((34499:ℝ)/10000)*((11077:ℝ)/2500))/Real.pi + 0.416*((44309:ℝ)/10000) + 1.922*((34499:ℝ)/10000) + 11.232 ≤ ((1796501:ℝ)/100000):=by
    have h1:(((44309:ℝ)/10000)^2/2 - ((34499:ℝ)/10000)*((11077:ℝ)/2500))/Real.pi ≤ (((44309:ℝ)/10000)^2/2 - ((34499:ℝ)/10000)*((11077:ℝ)/2500))/(3.141593:ℝ):=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi.1,hpi.2]
    linarith only [h1]
  exact Q2 (d:=105) (a:=a) (X:=980000000000) (c:=168) (L_avg:=((34499:ℝ)/10000))
    (A2:=((199:ℝ)/5000)) (A1:=(-(1783:ℝ)/5000)) (A0:=((21097:ℝ)/1000))
    (u_hi:=((276109:ℝ)/10000)) (s_lo:=989949)
    (by decide) (by decide) ha (by decide) (by norm_num) (by norm_num) (by norm_num) Z7
    (by norm_num) (by norm_num) hu_hi (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun u h1 h2 => by nlinarith [sq_nonneg u])
    (by norm_num)
    (QS (ex0:=((7:ℝ)/200000)) (ex1:=((131:ℝ)/10000000))
      hφ (by norm_num) (by norm_num) (by norm_num) (by norm_num) hbeta (by norm_num) (by norm_num)
      hld (by norm_num) hP2 hP1 hP0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun u hu => by nlinarith [sq_nonneg u])) n hn
theorem tail_upper_64 {d a n:ℕ} (hd:EffMod64 d) (ha:a.Coprime d) (hn:Xcut64 d ≤ n) :
    ∑ k ∈ Finset.range (n+1) with k % d = a % d, ArithmeticFunction.vonMangoldt k -
      (n:ℝ)/(d.totient:ℝ) ≤ (n:ℝ)/(840*Real.log ((2*n+1:ℕ):ℝ)) := by
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bound_862_to_840_2n1 (le_trans (by decide) hn) (tail_17 a n ha hn)
  · exact bound_862_to_840_2n1 (le_trans (by decide) hn) (tail_19 a n ha hn)
  · exact bound_862_to_840_2n1 (le_trans (by decide) hn) (tail_21 a n ha hn)
  · exact bound_862_to_840_2n1 (le_trans (by decide) hn) (tail_23 a n ha hn)
  · exact bound_862_to_840_2n1 (le_trans (by decide) hn) (tail_25 a n ha hn)
  · exact bound_862_to_840_2n1 (le_trans (by decide) hn) (tail_27 a n ha hn)
  · exact bound_862_to_840_2n1 (le_trans (by decide) hn) (tail_29 a n ha hn)
  · exact bound_862_to_840_2n1 (le_trans (by decide) hn) (tail_31 a n ha hn)
  · exact bound_862_to_840_2n1 (le_trans (by decide) hn) (tail_32 a n ha hn)
  · exact bound_862_to_840_2n1 (le_trans (by decide) hn) (tail_33 a n ha hn)
  · exact bound_862_to_840_2n1 (le_trans (by decide) hn) (tail_35 a n ha hn)
  · exact bound_862_to_840_2n1 (le_trans (by decide) hn) (tail_36 a n ha hn)
  · exact bound_862_to_840_2n1 (le_trans (by decide) hn) (tail_37 a n ha hn)
  · exact bound_862_to_840_2n1 (le_trans (by decide) hn) (tail_39 a n ha hn)
  · exact bound_862_to_840_2n1 (le_trans (by decide) hn) (tail_40 a n ha hn)
  · exact bound_862_to_840_2n1 (le_trans (by decide) hn) (tail_41 a n ha hn)
  · exact bound_862_to_840_2n1 (le_trans (by decide) hn) (tail_43 a n ha hn)
  · exact bound_862_to_840_2n1 (le_trans (by decide) hn) (tail_44 a n ha hn)
  · exact bound_862_to_840_2n1 (le_trans (by decide) hn) (tail_45 a n ha hn)
  · exact bound_862_to_840_2n1 (le_trans (by decide) hn) (tail_47 a n ha hn)
  · exact bound_862_to_840_2n1 (le_trans (by decide) hn) (tail_48 a n ha hn)
  · exact bound_862_to_840_2n1 (le_trans (by decide) hn) (tail_49 a n ha hn)
  · exact bound_862_to_840_2n1 (le_trans (by decide) hn) (tail_51 a n ha hn)
  · exact bound_862_to_840_2n1 (le_trans (by decide) hn) (tail_52 a n ha hn)
  · exact bound_862_to_840_2n1 (le_trans (by decide) hn) (tail_53 a n ha hn)
  · exact bound_862_to_840_2n1 (le_trans (by decide) hn) (tail_55 a n ha hn)
  · exact bound_862_to_840_2n1 (le_trans (by decide) hn) (tail_56 a n ha hn)
  · exact bound_862_to_840_2n1 (le_trans (by decide) hn) (tail_57 a n ha hn)
  · exact bound_862_to_840_2n1 (le_trans (by decide) hn) (tail_59 a n ha hn)
  · exact bound_862_to_840_2n1 (le_trans (by decide) hn) (tail_60 a n ha hn)
  · exact bound_862_to_840_2n1 (le_trans (by decide) hn) (tail_61 a n ha hn)
  · exact bound_862_to_840_2n1 (le_trans (by decide) hn) (tail_63 a n ha hn)
  · exact bound_862_to_840_2n1 (le_trans (by decide) hn) (tail_64 a n ha hn)
  · exact bound_862_to_840_2n1 (le_trans (by decide) hn) (tail_65 a n ha hn)
  · exact bound_862_to_840_2n1 (le_trans (by decide) hn) (tail_67 a n ha hn)
  · exact bound_862_to_840_2n1 (le_trans (by decide) hn) (tail_68 a n ha hn)
  · exact bound_862_to_840_2n1 (le_trans (by decide) hn) (tail_69 a n ha hn)
  · exact bound_862_to_840_2n1 (le_trans (by decide) hn) (tail_71 a n ha hn)
  · exact bound_862_to_840_2n1 (le_trans (by decide) hn) (tail_72 a n ha hn)
  · exact bound_862_to_840_2n1 (le_trans (by decide) hn) (tail_73 a n ha hn)
  · exact bound_862_to_840_2n1 (le_trans (by decide) hn) (tail_75 a n ha hn)
  · exact bound_862_to_840_2n1 (le_trans (by decide) hn) (tail_76 a n ha hn)
  · exact bound_862_to_840_2n1 (le_trans (by decide) hn) (tail_77 a n ha hn)
  · exact bound_862_to_840_2n1 (le_trans (by decide) hn) (tail_79 a n ha hn)
  · exact bound_862_to_840_2n1 (le_trans (by decide) hn) (tail_80 a n ha hn)
  · exact bound_862_to_840_2n1 (le_trans (by decide) hn) (tail_81 a n ha hn)
  · exact bound_862_to_840_2n1 (le_trans (by decide) hn) (tail_83 a n ha hn)
  · exact bound_862_to_840_2n1 (le_trans (by decide) hn) (tail_84 a n ha hn)
  · exact bound_862_to_840_2n1 (le_trans (by decide) hn) (tail_85 a n ha hn)
  · exact bound_862_to_840_2n1 (le_trans (by decide) hn) (tail_87 a n ha hn)
  · exact bound_862_to_840_2n1 (le_trans (by decide) hn) (tail_88 a n ha hn)
  · exact bound_862_to_840_2n1 (le_trans (by decide) hn) (tail_89 a n ha hn)
  · exact bound_862_to_840_2n1 (le_trans (by decide) hn) (tail_91 a n ha hn)
  · exact bound_862_to_840_2n1 (le_trans (by decide) hn) (tail_92 a n ha hn)
  · exact bound_862_to_840_2n1 (le_trans (by decide) hn) (tail_93 a n ha hn)
  · exact bound_862_to_840_2n1 (le_trans (by decide) hn) (tail_95 a n ha hn)
  · exact bound_862_to_840_2n1 (le_trans (by decide) hn) (tail_96 a n ha hn)
  · exact bound_862_to_840_2n1 (le_trans (by decide) hn) (tail_97 a n ha hn)
  · exact bound_862_to_840_2n1 (le_trans (by decide) hn) (tail_99 a n ha hn)
  · exact bound_862_to_840_2n1 (le_trans (by decide) hn) (tail_100 a n ha hn)
  · exact bound_862_to_840_2n1 (le_trans (by decide) hn) (tail_101 a n ha hn)
  · exact bound_862_to_840_2n1 (le_trans (by decide) hn) (tail_103 a n ha hn)
  · exact bound_862_to_840_2n1 (le_trans (by decide) hn) (tail_104 a n ha hn)
  · exact bound_862_to_840_2n1 (le_trans (by decide) hn) (tail_105 a n ha hn)

end AnalyticTail64

end
