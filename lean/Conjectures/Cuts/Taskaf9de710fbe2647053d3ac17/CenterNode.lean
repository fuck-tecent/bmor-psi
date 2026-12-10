import Conjectures.Cuts.Taskaf9de710fbe2647053d3ac17.Analytic04
import Conjectures.Cuts.Taskaf9de710fbe2647053d3ac17.Carried05a

noncomputable section

namespace Center64
open Finset B6f45 B6f45.Edges B6f45.Boxes B6f45.Words B6f45.Tiles B6f45.TilesChecked B6f45.LogShort B6f45.Long B6f45.SharpLong B6f45.CoarseShort B6f45.ScanData B6f45.Grid B6f45.Center B6f45.IntegerBin
open ScanData64 AnalyticTail64
open scoped ArithmeticFunction.Moebius

theorem edge_log_tight_39e8 {j:ℕ} (hj:j ≤ 1378559) (hbig:3900000000 ≤ B6f45.Tiles.edge j) :
    (j:ℝ)/49152 ≤ Real.log (B6f45.Tiles.edge j:ℝ) ∧
    Real.log (B6f45.Tiles.edge j:ℝ) ≤ (j:ℝ)/49152 + 1/(3221225472:ℝ) := by
  have Qo:0 < B6f45.Tiles.edge j := by omega
  have hpos1:0 < B6f45.Tiles.edge j - 1 := by omega
  have hjle:j ≤ YP (B6f45.Tiles.edge j) := (TilesChecked.cutoff hj Qo).mp le_rfl
  have hlo:(j:ℝ)/49152 ≤ Real.log (B6f45.Tiles.edge j:ℝ) := by
    have h1 := (IT Qo).1
    have h2:(j:ℝ) ≤ (YP (B6f45.Tiles.edge j):ℝ) := by exact_mod_cast hjle
    linarith only [h1,h2]
  have hnot:¬ j ≤ YP (B6f45.Tiles.edge j - 1) := by
    intro hle; have := (TilesChecked.cutoff hj hpos1).mpr hle; omega
  have hlt:YP (B6f45.Tiles.edge j - 1) + 1 ≤ j := by omega
  have hltR:((YP (B6f45.Tiles.edge j - 1):ℝ) + 1) ≤ (j:ℝ) := by exact_mod_cast hlt
  have hprev:Real.log ((B6f45.Tiles.edge j - 1:ℕ):ℝ) < (j:ℝ)/49152 := by
    have h1 := (IT hpos1).2; linarith only [h1,hltR]
  have hxR:(0:ℝ) < (B6f45.Tiles.edge j:ℝ) := by exact_mod_cast Qo
  have hx1R:(0:ℝ) < ((B6f45.Tiles.edge j - 1:ℕ):ℝ) := by exact_mod_cast hpos1
  have hdiff:Real.log (B6f45.Tiles.edge j:ℝ) - Real.log ((B6f45.Tiles.edge j - 1:ℕ):ℝ) ≤ 1/((B6f45.Tiles.edge j - 1:ℕ):ℝ) := by
    rw [← Real.log_div hxR.ne' hx1R.ne']
    have h1 := Real.log_le_sub_one_of_pos (div_pos hxR hx1R)
    have Iz:((B6f45.Tiles.edge j - 1:ℕ):ℝ) = (B6f45.Tiles.edge j:ℝ) - 1 := by
      rw [Nat.cast_sub (by omega:1 ≤ B6f45.Tiles.edge j),Nat.cast_one]
    have h2:(B6f45.Tiles.edge j:ℝ)/((B6f45.Tiles.edge j - 1:ℕ):ℝ) - 1 = 1/((B6f45.Tiles.edge j - 1:ℕ):ℝ) := by
      rw [Iz]; field_simp [show (B6f45.Tiles.edge j:ℝ) - 1 ≠ 0 by linarith only [hx1R,Iz]]; ring
    linarith only [h1,h2]
  have hinv:1/((B6f45.Tiles.edge j - 1:ℕ):ℝ) ≤ 1/(3221225472:ℝ) := by
    apply one_div_le_one_div_of_le (by norm_num)
    have:3221225472 ≤ B6f45.Tiles.edge j - 1 := by omega
    exact_mod_cast this
  exact ⟨hlo, by linarith only [hprev,hdiff,hinv]⟩

theorem interpolate_upper_2n1 (q a l n u:ℕ) (hl:2 ≤ l) (hln:l ≤ n) (hnu:n ≤ u)
    (upper:psi q a u ≤ (l:ℝ)/q.totient + (l:ℝ)/(840*Real.log ((2*u+1:ℕ):ℝ))) :
    psi q a n - (n:ℝ)/q.totient ≤ (n:ℝ)/(840*Real.log ((2*n+1:ℕ):ℝ)) := by
  have hn:1 < n := by omega
  have h2n1:1 < 2*n+1 := by omega
  have h2n1R:(1:ℝ) < ((2*n+1:ℕ):ℝ) := by exact_mod_cast h2n1
  have hlnR:(l:ℝ) ≤ n := by exact_mod_cast hln
  have h2le:((2*n+1:ℕ):ℝ) ≤ ((2*u+1:ℕ):ℝ) := by exact_mod_cast (show 2*n+1 ≤ 2*u+1 by omega)
  have hlog:0 < Real.log ((2*n+1:ℕ):ℝ) := Real.log_pos h2n1R
  have hden:0 < 840*Real.log ((2*n+1:ℕ):ℝ) := by positivity
  have hden':840*Real.log ((2*n+1:ℕ):ℝ) ≤ 840*Real.log ((2*u+1:ℕ):ℝ) :=
    mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith only [h2n1R]) h2le) (by norm_num)
  have budget:(l:ℝ)/(840*Real.log ((2*u+1:ℕ):ℝ)) ≤ (n:ℝ)/(840*Real.log ((2*n+1:ℕ):ℝ)) :=
    (div_le_div_of_nonneg_left (Nat.cast_nonneg l) hden hden').trans
      (div_le_div_of_nonneg_right hlnR hden.le)
  have lowMain := div_le_div_of_nonneg_right hlnR (Nat.cast_nonneg q.totient:(0:ℝ) ≤ _)
  linarith only [upper,zd4 q a hnu,lowMain,budget]

def JQ64 (q:ℕ):Bool :=
  q == 37 || q == 41 || q == 43 || q == 47 || q == 53 || q == 59 || q == 61 || q == 67 || q == 71 || q == 73 || q == 79 || q == 83 || q == 89 || q == 97 || q == 101 || q == 103
def zQ64 (q:ℕ):ℕ := if JQ64 q then q*(q - 1) else q.totient
def KK64 (q:ℕ):ℕ := if JQ64 q then q else 1
def VW64 (q:ℕ):ℕ := if JQ64 q then q - 1 else 1
def VK64 (q:ℕ):ℕ := if JQ64 q then QJ + Vc else QJ

theorem effMod64_props {q:ℕ} (hq:EffMod64 q) :
    0 < q ∧ 0 < q.totient ∧ 0 < zQ64 q ∧
    zQ64 q = KK64 q * q.totient ∧
    zQ64 q = VW64 q * Y7 q ∧
    (JQ64 q = true → q.Prime) ∧
    (JQ64 q = false → q ∣ zh^6) := by
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

theorem zkb_upper {q a j_l j_u n:ℕ} (hq:EffMod64 q)
    (ha:a < q) (hc:a.Coprime q)
    (hjl_lo:1086720 ≤ j_l) (hju_hi:j_u ≤ 1378559) (hst:j_l < j_u)
    (hn_lo:B6f45.Tiles.edge j_l ≤ n) (hn_hi:n ≤ B6f45.Tiles.edge j_u)
    {bud_l gHi_u nzJ_u sHiNat:ℕ}
    (hbud:bud_l*(2*(j_u+34071)) ≤ R*R*B6f45.Tiles.edge j_l)
    (hgHi:(420*(R:ℝ)*zO/zh) * ∑ d ∈ Vu q B (B6f45.Tiles.edge j_u),(μ d:ℝ)*Y1 B (B6f45.Tiles.edge j_u) d ≤
      (gHi_u:ℝ) - (VK64 q:ℝ))
    (hnz_u:(JI q B (B6f45.Tiles.edge j_u)).card*(j_u+1) = nzJ_u)
    (hsHi:(420*(R:ℝ)) * ∑ k ∈ (range (B6f45.Tiles.edge j_u+1)).filter (fun k => k % q = a % q),B6f45.WheelCert.short B k ≤
      (sHiNat:ℝ) - (Yc:ℝ))
    (hcheck_hi :
      Zm + zQ64 q*sHiNat + VW64 q*gHi_u + 420*zQ64 q*Y6_64 q*nzJ_u + 420*11*zQ64 q*(j_u+1) ≤
      Zm + zQ64 q*Yc + VW64 q*VK64 q + Q3*KK64 q*B6f45.Tiles.edge j_l + zQ64 q*bud_l) :
    psi q a n - (n:ℝ)/q.totient ≤ (n:ℝ)/(840*Real.log ((2*n+1:ℕ):ℝ)) := by
  obtain ⟨hq0,hφ0,hsS0,hSX,hSG,_,_⟩ := effMod64_props hq
  obtain ⟨hden,hep,hD⟩ := ScanData64.wheel_data_64 hq
  set l := B6f45.Tiles.edge j_l
  set u := B6f45.Tiles.edge j_u
  have he_min:3900000000 ≤ B6f45.Tiles.edge 1086720 := by decide +kernel
  have he_max:B6f45.Tiles.edge 1378559 ≤ 1516000000000 := by decide +kernel
  have hl_ge:3900000000 ≤ l := by
    have hpos_l:0 < l := by
      by_contra! hz; have hl0:l = 0 := by omega
      have h1 := (TilesChecked.cutoff (by omega:j_l ≤ 1378559) (by decide:0 < 1)).mp (by omega:l ≤ 1)
      have hlb1:YP 1 = 0 := by
        have h := IT (n:=1) (by decide)
        simp only [Nat.cast_one,Real.log_one,mul_zero] at h
        exact Nat.eq_zero_of_le_zero (by exact_mod_cast (by linarith only [h.1]:(YP 1:ℝ) ≤ 0))
      omega
    have hlj:j_l ≤ YP l := (TilesChecked.cutoff (by omega) hpos_l).mp le_rfl
    exact he_min.trans ((TilesChecked.cutoff (by decide:1086720 ≤ 1378559) hpos_l).mpr (by omega))
  have hu_le:u ≤ 1516000000000 := by
    by_contra! hgt
    have hj_le:1378559 ≤ YP 1516000000000 :=
      (TilesChecked.cutoff (by decide:1378559 ≤ 1378559) (by decide)).mp he_max
    have hlu:u ≤ 1516000000000 :=
      (TilesChecked.cutoff (by omega:j_u ≤ 1378559) (by decide)).mpr (by omega)
    omega
  have hl_le_u:l ≤ u := hn_lo.trans hn_hi
  have hlog_u := edge_log_tight_39e8 hju_hi (hl_ge.trans hl_le_u)
  have hju_lt:Real.log (u:ℝ) < ((j_u:ℝ)+1)/R := by
    have:(1:ℝ)/3221225472 < 1/(R:ℝ) := by norm_num [R]
    linarith only [hlog_u.2,this]
  have hpow_u:u^19 ≤ B^29 := (Nat.pow_le_pow_left hu_le 19).trans (by decide +kernel)
  have hlong_u := SharpLong.total (B:=B) (x:=u) (a:=a) hq0 ha hc hden (by decide) (by omega)
    (Nat.cast_nonneg _) hep (Nat.cast_nonneg _) hD hpow_u
  have hu_ltB2:u < (B+1)*(B+1) := lt_of_le_of_lt hu_le (by decide +kernel)
  have hu_lt37:u < 37^8 := lt_of_le_of_lt hu_le (by decide +kernel)
  have hmass_u := B6f45.WheelCert.full_mass_bounds B q a u (by decide) (by omega) hu_ltB2 hu_lt37
  have hamod:a % q = a := Nat.mod_eq_of_lt ha
  have hmass_split:B6f45.WheelCert.mass B q a u =
      (∑ k ∈ (range (u+1)).filter (fun k => k % q = a % q),B6f45.WheelCert.short B k) +
      (∑ k ∈ (range (u+1)).filter (fun k => k % q = a),B6f45.WheelCert.long B k) := by
    unfold B6f45.WheelCert.mass; rw [Finset.sum_add_distrib,hamod]
  have hsS_pos:(0:ℝ) < zQ64 q := by exact_mod_cast hsS0
  have hφ_pos:(0:ℝ) < q.totient := by exact_mod_cast hφ0
  have heff_pos:(0:ℝ) < Y7 q := by
    have:0 < VW64 q * Y7 q := hSG ▸ hsS0
    exact_mod_cast Nat.pos_of_mul_pos_left this
  have FL:(0:ℝ) < R := by norm_num [R]
  have hu_ge39:(3900000000:ℝ) ≤ (u:ℝ) := by exact_mod_cast (hl_ge.trans hl_le_u)
  have hu_pos:(0:ℝ) < (u:ℝ) := by linarith only [hu_ge39]
  have h2u1_pos:(0:ℝ) < ((2*u+1:ℕ):ℝ) := by positivity
  have hlog2u1_le:Real.log ((2*u+1:ℕ):ℝ) ≤ Real.log (u:ℝ) + (69315:ℝ)/100000 := by
    have hle:((2*u+1:ℕ):ℝ) ≤ ((2000001:ℝ)/1000000)*(u:ℝ) := by push_cast; linarith only [hu_ge39]
    have h1 := Real.log_le_log h2u1_pos hle
    rw [Real.log_mul (by norm_num) hu_pos.ne'] at h1
    have hr := (AnalyticTail64.Zi (r:=((2000001:ℝ)/1000000)) (s:=(2:ℝ)) (by norm_num) (by norm_num)).2
    have h2 := AnalyticTail64.Y3.2
    linarith only [h1,hr,h2]
  have hlogu_R:(R:ℝ)*Real.log (u:ℝ) ≤ (j_u:ℝ) + 1 := by
    have := mul_lt_mul_of_pos_left hju_lt FL
    rw [mul_div_cancel₀ _ FL.ne'] at this; linarith only [this]
  have hlog2u1_R:(R:ℝ)*Real.log ((2*u+1:ℕ):ℝ) ≤ (j_u:ℝ) + 34071 := by
    have hmul := mul_le_mul_of_nonneg_left hlog2u1_le FL.le
    rw [mul_add] at hmul
    have hc:(R:ℝ)*((69315:ℝ)/100000) ≤ 34070 := by norm_num [R]
    calc (R:ℝ)*Real.log ((2*u+1:ℕ):ℝ)
        ≤ (R:ℝ)*Real.log (u:ℝ) + (R:ℝ)*((69315:ℝ)/100000) := hmul
      _ ≤ ((j_u:ℝ) + 1) + 34070 := add_le_add hlogu_R hc
      _ = (j_u:ℝ) + 34071 := by ring
  have hbud_real:(bud_l:ℝ) ≤ (420*(R:ℝ))*((l:ℝ)/(840*Real.log ((2*u+1:ℕ):ℝ))) := by
    have hbudR:(bud_l:ℝ)*(2*((j_u:ℝ)+34071)) ≤ (R:ℝ)*(R:ℝ)*l := by exact_mod_cast hbud
    have hlog2_pos:0 < Real.log ((2*u+1:ℕ):ℝ) := Real.log_pos (by exact_mod_cast (show 1 < 2*u+1 by omega))
    have hden_pos:0 < 840*Real.log ((2*u+1:ℕ):ℝ) := by positivity
    rw [mul_div_assoc',le_div_iff₀ hden_pos]
    have hstep1:(bud_l:ℝ)*(840*Real.log ((2*u+1:ℕ):ℝ)) =
        420/(R:ℝ)*((bud_l:ℝ)*(2*((R:ℝ)*Real.log ((2*u+1:ℕ):ℝ)))) := by
      field_simp [FL.ne']; ring
    have hstep2:(bud_l:ℝ)*(2*((R:ℝ)*Real.log ((2*u+1:ℕ):ℝ))) ≤ (bud_l:ℝ)*(2*((j_u:ℝ)+34071)) :=
      mul_le_mul_of_nonneg_left (by linarith only [hlog2u1_R]) (Nat.cast_nonneg _)
    have hstep3 := hstep2.trans hbudR
    have hstep4 := mul_le_mul_of_nonneg_left hstep3 (by positivity:(0:ℝ) ≤ 420/(R:ℝ))
    have hstep5:420/(R:ℝ)*((R:ℝ)*(R:ℝ)*l) = (420*(R:ℝ))*l := by field_simp [FL.ne']
    rw [hstep1,← hstep5]; exact hstep4
  have hrho_eq:(zQ64 q:ℝ)*(420*(R:ℝ))*((zO:ℝ)/((zh:ℝ)*Y7 q)) = (VW64 q:ℝ)*(420*(R:ℝ)*zO/zh) := by
    have zpG:(zQ64 q:ℝ) = (VW64 q:ℝ)*(Y7 q:ℝ) := by exact_mod_cast hSG
    rw [zpG]; field_simp [heff_pos.ne',show (zh:ℝ) ≠ 0 by norm_num [zh]]
  have hmain_eq:(zQ64 q:ℝ)*(420*(R:ℝ))*((l:ℝ)/q.totient) = (Q3:ℝ)*(KK64 q:ℝ)*(l:ℝ) := by
    have zpH:(zQ64 q:ℝ) = (KK64 q:ℝ)*(q.totient:ℝ) := by exact_mod_cast hSX
    rw [zpH]; dsimp [Q3]; field_simp [hφ_pos.ne']; ring
  have hnz_uR:((JI q B u).card:ℝ)*((j_u:ℝ)+1) = (nzJ_u:ℝ) := by exact_mod_cast hnz_u
  have hchk_hiR:(zQ64 q:ℝ)*((sHiNat:ℝ) - (Yc:ℝ)) +
      (VW64 q:ℝ)*((gHi_u:ℝ) - (VK64 q:ℝ)) + 420*(zQ64 q:ℝ)*(Y6_64 q:ℝ)*(nzJ_u:ℝ) +
      420*11*(zQ64 q:ℝ)*((j_u:ℝ)+1) ≤
      (Q3:ℝ)*(KK64 q:ℝ)*(l:ℝ) + (zQ64 q:ℝ)*(bud_l:ℝ) := by
    have h1:(Zm:ℝ)+(zQ64 q:ℝ)*(sHiNat:ℝ)+(VW64 q:ℝ)*(gHi_u:ℝ)+420*(zQ64 q:ℝ)*(Y6_64 q:ℝ)*(nzJ_u:ℝ) +
        420*11*(zQ64 q:ℝ)*((j_u:ℝ)+1) ≤
        (Zm:ℝ)+(zQ64 q:ℝ)*(Yc:ℝ)+(VW64 q:ℝ)*(VK64 q:ℝ)+(Q3:ℝ)*(KK64 q:ℝ)*(l:ℝ) +
        (zQ64 q:ℝ)*(bud_l:ℝ) := by exact_mod_cast hcheck_hi
    linarith only [h1]
  have hfac_pos:(0:ℝ) < (zQ64 q:ℝ)*(420*(R:ℝ)) := by positivity
  have zdF:psi q a u ≤ (l:ℝ)/q.totient + (l:ℝ)/(840*Real.log ((2*u+1:ℕ):ℝ)) := by
    apply le_of_mul_le_mul_left _ hfac_pos
    have h1:(zQ64 q:ℝ)*(420*(R:ℝ))*psi q a u ≤
        (zQ64 q:ℝ)*((420*(R:ℝ)) * ∑ k ∈ (range (u+1)).filter (fun k => k % q = a % q),B6f45.WheelCert.short B k) +
        (zQ64 q:ℝ)*(420*(R:ℝ))*(∑ k ∈ (range (u+1)).filter (fun k => k % q = a),B6f45.WheelCert.long B k) +
        (zQ64 q:ℝ)*(420*(R:ℝ))*(11*Real.log (u:ℝ)) := by
      have hm := hmass_u.2
      rw [hmass_split] at hm
      have hmul := mul_le_mul_of_nonneg_left hm hfac_pos.le
      change (zQ64 q:ℝ)*(420*(R:ℝ))*psi q a u ≤ _ at hmul
      linarith only [hmul]
    have hsh := mul_le_mul_of_nonneg_left hsHi hsS_pos.le
    have hlg := mul_le_mul_of_nonneg_left (abs_le.mp hlong_u).2 hfac_pos.le
    have hcg := mul_le_mul_of_nonneg_left hgHi (Nat.cast_nonneg (VW64 q))
    have hnz_b:(zQ64 q:ℝ)*(420*(R:ℝ))*(((JI q B u).card:ℝ)*((Y6_64 q:ℝ)*Real.log (u:ℝ))) ≤
        420*zQ64 q*Y6_64 q*nzJ_u := by
      have hmul := mul_le_mul_of_nonneg_left hlogu_R (show (0:ℝ) ≤ 420*zQ64 q*Y6_64 q*(JI q B u).card by positivity)
      rw [← hnz_uR]; linarith only [hmul]
    have h11_b:(zQ64 q:ℝ)*(420*(R:ℝ))*(11*Real.log (u:ℝ)) ≤ 420*11*zQ64 q*((j_u:ℝ)+1) := by
      have hmul := mul_le_mul_of_nonneg_left hlogu_R (show (0:ℝ) ≤ 420*11*zQ64 q by positivity)
      linarith only [hmul]
    have hbd_b := mul_le_mul_of_nonneg_left hbud_real hsS_pos.le
    have hlg_rew:(zQ64 q:ℝ)*(420*(R:ℝ)) *
        (((zO:ℝ)/((zh:ℝ)*Y7 q)) * ∑ d ∈ Vu q B u,(μ d:ℝ)*Y1 B u d) =
        (VW64 q:ℝ)*((420*(R:ℝ)*zO/zh) * ∑ d ∈ Vu q B u,(μ d:ℝ)*Y1 B u d) := by
      rw [← mul_assoc,hrho_eq]; ring
    simp only [mul_add,mul_sub] at hlg ⊢
    rw [hlg_rew] at hlg
    rw [hmain_eq]
    have zbS:(R:ℝ) = 49152 := by norm_num [R]
    rw [zbS] at h1 hsh hlg hcg hnz_b h11_b hbd_b ⊢
    rw [← mul_assoc (zQ64 q:ℝ) (420*(49152:ℝ))] at hbd_b
    have hlong_hi:(zQ64 q:ℝ)*(420*49152) * ∑ k ∈ (range (u+1)).filter (fun k => k % q = a),B6f45.WheelCert.long B k ≤
        (VW64 q:ℝ)*((gHi_u:ℝ) - (VK64 q:ℝ)) + 420*(zQ64 q:ℝ)*(Y6_64 q:ℝ)*(nzJ_u:ℝ) := by
      linarith only [hlg,hcg,hnz_b]
    have hpsi_hi:(zQ64 q:ℝ)*(420*49152)*psi q a u ≤
        (zQ64 q:ℝ)*((sHiNat:ℝ) - (Yc:ℝ)) + (VW64 q:ℝ)*((gHi_u:ℝ) - (VK64 q:ℝ)) +
        420*(zQ64 q:ℝ)*(Y6_64 q:ℝ)*(nzJ_u:ℝ) + 420*11*(zQ64 q:ℝ)*((j_u:ℝ)+1) := by
      linarith only [h1,hsh,hlong_hi,h11_b]
    calc (zQ64 q:ℝ)*(420*49152)*psi q a u
        ≤ (zQ64 q:ℝ)*((sHiNat:ℝ) - (Yc:ℝ)) + (VW64 q:ℝ)*((gHi_u:ℝ) - (VK64 q:ℝ)) +
          420*(zQ64 q:ℝ)*(Y6_64 q:ℝ)*(nzJ_u:ℝ) + 420*11*(zQ64 q:ℝ)*((j_u:ℝ)+1) := hpsi_hi
      _ ≤ (Q3:ℝ)*(KK64 q:ℝ)*(l:ℝ) + (zQ64 q:ℝ)*(bud_l:ℝ) := by linarith only [hchk_hiR]
      _ ≤ (Q3:ℝ)*(KK64 q:ℝ)*(l:ℝ) + (zQ64 q:ℝ)*(420*49152)*((l:ℝ)/(840*Real.log ((2*u+1:ℕ):ℝ))) := by linarith only [hbd_b]
  exact interpolate_upper_2n1 q a l n u (by omega) hn_lo hn_hi zdF
end Center64
namespace NodeBase64
open Finset B6f45 B6f45.Edges B6f45.Words B6f45.Tiles B6f45.ShiftPack B6f45.LogShort B6f45.Center B6f45.NodeBase
abbrev J0_64:ℕ := 1086720
abbrev B0_64:ℕ := 4245
abbrev IP_64:ℕ := 1091
abbrev zU_64:ℕ := 139648
abbrev VA_64:ℕ := 69824
abbrev zD_64:ℕ := 139647
abbrev zP_64:ℕ := 69823
abbrev zgh64:ℕ := 262144

noncomputable def zec64 (b:ℕ):ℕ :=
  zb (Uu b) fun te =>
  zb (zfX (Nat.land te EA.val)) fun x128 =>
  zb (Nat.div Kv (Nat.mul 2 (Nat.add (Nat.mul 256 b) 34328))) fun mb =>
  zfW (Nat.land (Nat.shiftRight (Nat.mul x128 mb) 64) zfz.val)

noncomputable def Ip64 (b i:ℕ):ℕ :=
  (B6f45.Tiles.edge (256*b + 2*i) * (Kv / (2*(256*b + 34328)))) / 2^64

theorem zwo64 {b:ℕ} (hb0:B0_64 ≤ b) (hb:b < 5385) :
    zec64 b = word (2^96) 128 (Ip64 b) := by
  unfold zec64
  simp only [bindN_eq,ztW,ztV]
  have hmask:Uu b &&& EA.val = word (2^576) 128 (fun i => B6f45.Tiles.edge (256*b+2*i)) := by
    have h0 := zwq (b:=b) (par:=0) hb (by decide)
    -- Use direct lane extraction via zlg + word_pair_group + VT
    rw [zlg hb,EA.property,Kz,show (2^7:ℕ) = 128 by decide]
    have hgrp:word (2^288) 256 (fun i => B6f45.Tiles.edge (256*b+i)) =
        word (2^576) 128 (fun i => B6f45.Tiles.edge (256*b+2*i) + B6f45.Tiles.edge (256*b+2*i+1)*2^288) := by
      have h1 := word_pair_group 288 128 (fun i => B6f45.Tiles.edge (256*b+i))
      simpa only [show 2*128 = 256 by decide,show 2*288 = 576 by decide,Nat.add_assoc] using h1
    have zeY:2^48 < 2^288 := Nat.pow_lt_pow_right (by decide) (by decide)
    have YX:∀ i < 128, B6f45.Tiles.edge (256*b+2*i) + B6f45.Tiles.edge (256*b+2*i+1)*2^288 < 2^576 := fun i hi => by
      have h0' := (Fr hb (show 2*i < 256 by omega)).trans zeY
      have h1' := (Fr hb (show 2*i+1 < 256 by omega)).trans zeY
      rw [show 256*b+(2*i+1) = 256*b+2*i+1 by omega] at h1'
      have hp:2^576 = 2^288*2^288 := by rw [← pow_add]
      have hmul:(B6f45.Tiles.edge (256*b+2*i+1)+1)*2^288 ≤ 2^288*2^288 := Nat.mul_le_mul_right _ h1'
      rw [hp]; exact (Nat.add_lt_add_right h0' _).trans_le (by rwa [Nat.add_mul,Nat.one_mul,Nat.add_comm] at hmul)
    have hvt := VT (w:=576) (n:=128) (s:=0) (k:=48) (by decide) (by decide) _ YX
    simp only [Nat.shiftRight_zero] at hvt
    rw [hgrp,hvt]
    apply sum_congr rfl; intro i hi
    have hlt := mem_range.mp hi
    have h0' := Fr hb (show 2*i < 256 by omega)
    obtain ⟨c,hc⟩ := Nat.pow_dvd_pow 2 (by decide:48 ≤ 288)
    refine congrArg (· * (2^576)^i) ?_
    dsimp only
    rw [hc,show B6f45.Tiles.edge (256*b+2*i) + B6f45.Tiles.edge (256*b+2*i+1)*(2^48*c) =
        B6f45.Tiles.edge (256*b+2*i) + 2^48*(B6f45.Tiles.edge (256*b+2*i+1)*c) by ring,
      Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h0']
  change VS 7 128 96 (((VS 7 576 128 (Uu b &&& EA.val) * (Kv / (2*(256*b+34328)))) >>> 64) &&& zfz.val) = _
  have hsh1:VS 7 576 128 (Uu b &&& EA.val) = word (2^128) 128 (fun i => B6f45.Tiles.edge (256*b+2*i)) := by
    rw [hmask,show (128:ℕ) = 2^7 by decide]
    exact Pd 7 576 128 (by decide) (by decide) _ (fun i hi =>
      (Fr hb (show 2*i < 256 by omega)).trans (Nat.pow_lt_pow_right (by decide) (by decide)))
  rw [hsh1,ZQ,zfz.property,Kz,show (2^7:ℕ) = 128 by decide]
  have hmb:Kv / (2*(256*b+34328)) ≤ 2^76 := by
    have h1:2*(256*B0_64+34328) ≤ 2*(256*b+34328) := by omega
    exact (Nat.div_le_div_left h1 (by decide)).trans (by decide +kernel)
  have hfit_p:∀ i < 128, B6f45.Tiles.edge (256*b+2*i)*(Kv / (2*(256*b+34328))) < 2^128 := fun i hi => by
    have he := Fr hb (show 2*i < 256 by omega)
    have:B6f45.Tiles.edge (256*b+2*i)*(Kv / (2*(256*b+34328))) < 2^48*(2^76+1) :=
      Nat.mul_lt_mul'' he (Nat.lt_succ_of_le hmb)
    exact this.trans_le (by decide +kernel)
  rw [VT (by decide:0 < 128) (by decide:64+64 ≤ 128) _ hfit_p]
  have ziC:2^128 ≤ 2^64*2^64 := by rw [← pow_add]
  have hmod_eq:∀ i < 128, ((B6f45.Tiles.edge (256*b+2*i)*(Kv / (2*(256*b+34328)))) >>> 64) % 2^64 = Ip64 b i := fun i hi => by
    rw [Nat.shiftRight_eq_div_pow]
    have hlt:B6f45.Tiles.edge (256*b+2*i)*(Kv / (2*(256*b+34328))) / 2^64 < 2^64 :=
      (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 64)).mpr ((hfit_p i hi).trans_le ziC)
    exact Nat.mod_eq_of_lt hlt
  have zbX:word (2^128) 128 (fun i => ((B6f45.Tiles.edge (256*b+2*i)*(Kv / (2*(256*b+34328)))) >>> 64) % 2^64) =
      word (2^128) 128 (Ip64 b) :=
    sum_congr rfl fun i hi => by dsimp only; rw [hmod_eq i (mem_range.mp hi)]
  rw [zbX,show (128:ℕ) = 2^7 by decide]
  exact Pd 7 128 96 (by decide) (by decide) _ (fun i hi => by
    have hlt:Ip64 b i < 2^64 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 64)).mpr ((hfit_p i hi).trans_le ziC)
    exact hlt.trans (Nat.pow_lt_pow_right (by decide) (by decide)))

theorem zgt64 {b i δ:ℕ} (hδ:2*i + δ ≤ 34328) :
    Ip64 b i * (2*(256*b + 2*i + δ)) ≤ R*R*B6f45.Tiles.edge (256*b + 2*i) := by
  have hjle:2*(256*b + 2*i + δ) ≤ 2*(256*b + 34328) := by omega
  have h1:Ip64 b i * (2*(256*b + 2*i + δ)) * 2^64 ≤ (R*R*B6f45.Tiles.edge (256*b + 2*i))*2^64 := by
    have ha := Nat.div_mul_le_self (B6f45.Tiles.edge (256*b+2*i)*(Kv / (2*(256*b+34328)))) (2^64)
    have hb := Nat.div_mul_le_self Kv (2*(256*b+34328))
    have hc:Kv = R*R*2^64 := by decide +kernel
    calc
      Ip64 b i*(2*(256*b+2*i+δ))*2^64
        = (Ip64 b i*2^64)*(2*(256*b+2*i+δ)) := by ring
      _ ≤ (B6f45.Tiles.edge (256*b+2*i)*(Kv/(2*(256*b+34328))))*(2*(256*b+34328)) := Nat.mul_le_mul ha hjle
      _ = B6f45.Tiles.edge (256*b+2*i)*((Kv/(2*(256*b+34328)))*(2*(256*b+34328))) := by ring
      _ ≤ B6f45.Tiles.edge (256*b+2*i)*Kv := Nat.mul_le_mul_left _ hb
      _ = (R*R*B6f45.Tiles.edge (256*b+2*i))*2^64 := by rw [hc]; ring
  exact Nat.le_of_mul_le_mul_right h1 (Nat.two_pow_pos 64)

noncomputable def Fw64 (fTile:ℕ → ℕ):ℕ → ℕ → ℕ
  | 0, b => if Nat.ble (Nat.add B0_64 IP_64) b then 0 else fTile b
  | d+1, b =>
    zb (Nat.shiftLeft 1 d) fun h =>
    Nat.add (Fw64 fTile d b) (Nat.shiftLeft (Fw64 fTile d (Nat.add b h)) (Nat.mul 12288 h))

theorem zgv64 (fTile:ℕ → ℕ) (g:ℕ → ℕ)
    (hspec:∀ b, B0_64 ≤ b → b < B0_64 + IP_64 → fTile b = word (2^96) 128 (fun r => g (128*(b - B0_64) + r))) :
    Fw64 fTile 11 B0_64 = word (2^96) zU_64 g := by
  have hgen:∀ d b, B0_64 ≤ b →
      Fw64 fTile d b =
        word (2^96) (128*2^d) (fun k =>
          if b - B0_64 + k/128 < IP_64 then g (128*(b - B0_64) + k) else 0) := by
    intro d
    induction d with
    | zero =>
      intro b hb
      rw [Fw64,pow_zero,Nat.mul_one]
      by_cases hlt:b < B0_64 + IP_64
      · have hbf:Nat.ble (Nat.add B0_64 IP_64) b = false :=
          Bool.eq_false_iff.mpr (fun h => by have hle := Nat.le_of_ble_eq_true h; rw [Zg] at hle; omega)
        rw [hbf,if_neg Bool.false_ne_true,hspec b hb hlt]
        apply sum_congr rfl; intro r hr
        dsimp only
        have hrl:r < 128 := mem_range.mp hr
        rw [Nat.div_eq_of_lt hrl,Nat.add_zero,if_pos (by omega)]
      · have hbt:Nat.ble (Nat.add B0_64 IP_64) b = true := by rw [Zg]; exact Nat.ble_eq.mpr (by omega)
        rw [hbt,if_pos rfl]
        symm; apply sum_eq_zero; intro r _
        dsimp only; rw [if_neg (by omega),Nat.zero_mul]
    | succ d ih =>
      intro b hb
      rw [Fw64,bindN_eq]
      simp only [Zg,Zh,ZP,Nat.one_shiftLeft]
      have h2d:0 < 2^d := Nat.two_pow_pos d
      rw [ih b hb,ih (b+2^d) (by omega),
        show 128*2^(d+1) = 128*2^d + 128*2^d by rw [pow_succ']; ring,
        Words.split (2^96) (128*2^d) (128*2^d),
        Nat.shiftLeft_eq,show 12288*2^d = 96*(128*2^d) by ring,pow_mul,
        Nat.mul_comm _ ((2^96)^(128*2^d))]
      refine congrArg (fun z => word (2^96) (128*2^d) _ + ((2^96)^(128*2^d))*z) ?_
      apply sum_congr rfl; intro k _
      dsimp only
      have YW:(128*2^d+k)/128 = 2^d + k/128 := by rw [Nat.mul_add_div (by decide:0 < 128)]
      have Qm:b+2^d - B0_64 = b - B0_64 + 2^d := by omega
      have zE:128*(b+2^d - B0_64)+k = 128*(b - B0_64)+(128*2^d+k) := by omega
      rw [YW,zE,Qm,Nat.add_assoc]
  rw [hgen 11 B0_64 le_rfl,Z9 (by decide +kernel:zU_64 ≤ 128*2^11) g]
  apply sum_congr rfl; intro k _
  simp only [Nat.sub_self,Nat.zero_add,Nat.mul_zero]
  have hiff:k/128 < IP_64 ↔ k < zU_64 := by rw [Nat.div_lt_iff_lt_mul (by decide:0 < 128)]; rfl
  by_cases h:k < zU_64
  · rw [if_pos (hiff.mpr h),if_pos h]
  · rw [if_neg (fun hc => h (hiff.mp hc)),if_neg h]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Kw64:{v:ℕ // v = Fw64 (zed 0) 11 B0_64} := by refine ⟨?v,?h⟩; case h => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def zcO64:{v:ℕ // v = Fw64 zec64 11 B0_64} := by refine ⟨?v,?h⟩; case h => reduce; rfl

theorem Uy64 : Kw64.val = word (2^96) zU_64 (fun i => B6f45.Tiles.edge (J0_64 + 2*i)) := by
  rw [Kw64.property]
  refine zgv64 (zed 0) (fun i => B6f45.Tiles.edge (J0_64 + 2*i)) (fun b hb0 hb => ?_)
  rw [zwq (by dsimp only [B0_64,IP_64] at *; omega) (by decide)]
  apply sum_congr rfl; intro r _
  dsimp only [J0_64,B0_64] at hb0 ⊢; refine congrArg (· * (2^96)^r) ?_; congr 1; omega

noncomputable def KQ64 (i:ℕ):ℕ := Ip64 (B0_64 + i/128) (i % 128)

theorem zgf64 : zcO64.val = word (2^96) zU_64 KQ64 := by
  rw [zcO64.property]
  refine zgv64 zec64 KQ64 (fun b hb0 hb => ?_)
  rw [zwo64 hb0 (by dsimp only [B0_64,IP_64] at *; omega)]
  apply sum_congr rfl; intro r hr
  dsimp only; have hrl := mem_range.mp hr
  unfold KQ64
  rw [Nat.mul_add_div (by decide:0 < 128),Nat.div_eq_of_lt hrl,Nat.add_zero,
    Nat.mul_add_mod,Nat.mod_eq_of_lt hrl,show B0_64+(b - B0_64) = b by omega]

theorem zbm64 {i:ℕ} (hi:i < zU_64) : KQ64 i < 2^64 := by
  unfold KQ64 Ip64
  have hb:B0_64 + i/128 < 5385 := by dsimp only [B0_64,zU_64] at *; omega
  have hr:2*(i % 128) < 256 := by have := Nat.mod_lt i (by decide:0 < 128); omega
  have he := Fr hb hr
  have hmb:Kv / (2*(256*(B0_64 + i/128) + 34328)) ≤ 2^76 :=
    (Nat.div_le_div_left (by omega:2*(256*B0_64+34328) ≤ 2*(256*(B0_64+i/128)+34328)) (by decide)).trans (by decide +kernel)
  apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 64)).mpr
  exact (Nat.mul_lt_mul'' he (Nat.lt_succ_of_le hmb)).trans_le (by decide +kernel)

theorem zmn64 {i:ℕ} :
    KQ64 i * (2*(J0_64 + 2*(i+1) + 34071)) ≤ R*R*B6f45.Tiles.edge (J0_64 + 2*i) := by
  have hm := Nat.mod_lt i (by decide:0 < 128)
  have h := zgt64 (b:=B0_64 + i/128) (i:=i % 128) (δ:=34073) (by omega)
  have zE:256*(B0_64 + i/128) + 2*(i % 128) = J0_64 + 2*i := by
    have hdm := Nat.div_add_mod i 128; dsimp only [J0_64,B0_64]; omega
  simpa only [KQ64,zE,show J0_64 + 2*(i+1) + 34071 = J0_64 + 2*i + 34073 by omega] using h

theorem zmo64 {k:ℕ} :
    KQ64 (2*k) * (2*(J0_64 + 4*(k+1) + 34071)) ≤ R*R*B6f45.Tiles.edge (J0_64 + 4*k) := by
  have hm:(2*k) % 128 ≤ 126 := by omega
  have h := zgt64 (b:=B0_64 + (2*k)/128) (i:=(2*k) % 128) (δ:=34075) (by omega)
  have zE:256*(B0_64 + (2*k)/128) + 2*((2*k) % 128) = J0_64 + 4*k := by
    have hdm := Nat.div_add_mod (2*k) 128; dsimp only [J0_64,B0_64]; omega
  simpa only [KQ64,zE,show J0_64 + 4*(k+1) + 34071 = J0_64 + 4*k + 34075 by omega] using h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def zaS64:{v:ℕ // v = Yj 18 160 80} := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def zaW64:{v:ℕ // v = zm 160 zgh64} := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def zbj64:{v:ℕ // v = expand 18 96 160 Kw64.val} := ⟨_,rfl⟩
noncomputable def zc6_18 (w b:ℕ):ℕ :=
  zb (Nat.mul w (Nat.shiftLeft 1 b)) fun halfW =>
  zb (Nat.sub (Nat.shiftLeft 1 halfW) 1) fun chunk =>
  za3 (Nat.sub 17 b) (Nat.mul 2 halfW) (Nat.shiftLeft chunk halfW)

theorem zuY18 {w b j:ℕ} (hw:0 < w) (hb:b < 18) :
    (zc6_18 w b).testBit j = (decide (j/w < 2^18) && (j/w).testBit b) := by
  unfold zc6_18
  simp only [bindN_eq,zkX]
  set halfW := w*2^b
  have hhalf:0 < halfW := Nat.mul_pos hw (Nat.two_pow_pos b)
  have h2half:0 < 2*halfW := by omega
  have hchunk:((1 <<< halfW) - 1) <<< halfW < 2^(2*halfW) := by
    rw [Nat.one_shiftLeft,Nat.shiftLeft_eq,two_mul,pow_add]
    have hp := Nat.two_pow_pos halfW
    exact Nat.mul_lt_mul_of_pos_right (Nat.sub_lt hp Nat.zero_lt_one) hp
  have VD:2^(17 - b)*(2*2^b) = 2^18 := by
    rw [show 2*2^b = 2^(b+1) by rw [pow_succ'],← pow_add,show 17 - b+(b+1) = 18 by omega]
  have hbm_rw:word (2^Nat.mul 2 (w.mul (Nat.shiftLeft 1 b))) (2^Nat.sub 17 b)
      (fun _ => ((Nat.shiftLeft 1 (w.mul (Nat.shiftLeft 1 b))).sub 1).shiftLeft (w.mul (Nat.shiftLeft 1 b))) =
      word (2^(2*halfW)) (2^(17 - b)) (fun _ => ((1 <<< halfW) - 1) <<< halfW) := by
    simp only [Zh,ZN,ZP]
    rw [show (1:ℕ) <<< b = 2^b from Nat.one_shiftLeft b]
  rw [hbm_rw,QI h2half _ (fun _ _ => hchunk)]
  have hdiv2:j/(2*halfW) = (j/w)/(2*2^b) := by
    rw [Nat.div_div_eq_div_mul]; congr 1; dsimp [halfW]; ring
  have hlt_iff:j/(2*halfW) < 2^(17 - b) ↔ j/w < 2^18 := by
    rw [hdiv2,Nat.div_lt_iff_lt_mul (by positivity:0 < 2*2^b),VD]
  by_cases hlive:j/w < 2^18
  · rw [decide_eq_true (hlt_iff.mpr hlive),decide_eq_true hlive,Bool.true_and,Bool.true_and]
    rw [Nat.testBit_shiftLeft,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one]
    have hrem_lt:j % (2*halfW) < 2*halfW := Nat.mod_lt _ h2half
    have hmod_le:halfW ≤ j % (2*halfW) ↔ (j/w)/2^b % 2 = 1 := by
      have h1:j % (2*halfW)/halfW = (j/halfW) % 2 := by
        have hdm := Nat.div_add_mod j (2*halfW)
        have hdiv_r:j/halfW = 2*(j/(2*halfW))+j % (2*halfW)/halfW := by
          have hrew:2*halfW*(j/(2*halfW))+j % (2*halfW) = halfW*(2*(j/(2*halfW)))+j % (2*halfW) := by ring
          conv_lhs => rw [← hdm,hrew,Nat.mul_add_div hhalf]
        rw [hdiv_r,Nat.mul_add_mod]
        have:j % (2*halfW)/halfW < 2 := (Nat.div_lt_iff_lt_mul hhalf).mpr (by omega)
        exact (Nat.mod_eq_of_lt this).symm
      have h2:j/halfW = (j/w)/2^b := by rw [Nat.div_div_eq_div_mul]
      rw [← h2,← h1]
      have hqlt:j % (2*halfW)/halfW < 2 := (Nat.div_lt_iff_lt_mul hhalf).mpr (by omega)
      constructor
      · intro hge; have:1 ≤ j % (2*halfW)/halfW := (Nat.le_div_iff_mul_le hhalf).mpr (by omega); omega
      · intro heq1; have h1le:1*halfW ≤ j % (2*halfW) := (Nat.le_div_iff_mul_le hhalf).mp (by omega); omega
    have htb:(j/w).testBit b = decide ((j/w)/2^b % 2 = 1) := by
      rw [Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.and_comm,Nat.and_one_is_mod]
      cases h:(j/w)/2^b % 2 with
      | zero => rfl
      | succ k =>
        have:(j/w)/2^b % 2 < 2 := Nat.mod_lt _ (by decide)
        have:k = 0 := by omega
        subst this; rfl
    rw [htb]
    by_cases hge:halfW ≤ j % (2*halfW)
    · have Qm:j % (2*halfW) - halfW < halfW := by omega
      rw [decide_eq_true hge,decide_eq_true Qm,Bool.true_and,decide_eq_true (hmod_le.mp hge)]
    · rw [decide_eq_false hge,Bool.false_and,decide_eq_false (fun hc => hge (hmod_le.mpr hc))]
  · rw [decide_eq_false (fun hc => hlive (hlt_iff.mp hc)),decide_eq_false hlive,Bool.false_and,Bool.false_and]

noncomputable def EG18 (w:ℕ):ℕ → ℕ → ℕ → ℕ
  | 0,_,acc => acc
  | k+1,x,acc =>
    zb (Nat.sub 17 k) fun b =>
    zb (Nat.land x (zc6_18 w b)) fun zq6 =>
    EG18 w k x (Nat.add acc (Nat.shiftLeft zq6 b))

theorem zl8_18 {w b:ℕ} (hw:0 < w) (hb:b < 18) (f:ℕ → ℕ)
    (hf:∀ i < 2^18,f i < 2^w) :
    word (2^w) (2^18) f &&& zc6_18 w b =
      word (2^w) (2^18) (fun i => if i.testBit b then f i else 0) := by
  have YX:∀ i < 2^18,(if i.testBit b then f i else 0) < 2^w := fun i hi => by
    split_ifs; exact hf i hi; exact Nat.two_pow_pos w
  apply Nat.eq_of_testBit_eq; intro j
  rw [Nat.testBit_and,QI hw _ hf,zuY18 hw hb,QI hw _ YX]
  by_cases h:j/w < 2^18
  · cases ht:(j/w).testBit b
    · simp only [decide_eq_true h,Bool.true_and,Bool.and_false,ht,Bool.false_eq_true,↓reduceIte,Nat.zero_testBit]
    · simp only [decide_eq_true h,Bool.true_and,Bool.and_true,ht,↓reduceIte]
  · simp only [decide_eq_false h,Bool.false_and]

theorem zuj18 (n k:ℕ) (hn:n < 2^k) :
    ∑ b ∈ range k,(if n.testBit b then 2^b else 0) = n := by
  induction k generalizing n with
  | zero => simp at hn; subst hn; simp
  | succ k ih =>
    rw [sum_range_succ]
    have Ye:n % 2^k < 2^k := Nat.mod_lt _ (Nat.two_pow_pos k)
    have hlow:∀ b ∈ range k,n.testBit b = (n % 2^k).testBit b := fun b hb => by
      rw [Nat.testBit_mod_two_pow,decide_eq_true (mem_range.mp hb),Bool.true_and]
    rw [sum_congr rfl (fun b hb => by rw [hlow b hb]),ih (n % 2^k) Ye]
    have hdm := Nat.div_add_mod n (2^k)
    have hq:n/2^k < 2 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k)).mpr (by rw [pow_succ'] at hn; omega)
    have htb:n.testBit k = decide (n/2^k = 1) := by
      rw [Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.and_comm,Nat.and_one_is_mod,Nat.mod_eq_of_lt hq]
      cases hq':n/2^k with
      | zero => rfl
      | succ m =>
        have:m = 0 := by omega
        subst this; rfl
    rw [htb]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hq) with h0 | h1
    · rw [h0]; simp only [Nat.zero_ne_one,decide_false,Bool.false_eq_true,↓reduceIte,Nat.add_zero]
      rw [h0,Nat.mul_zero,Nat.zero_add] at hdm; exact hdm
    · rw [h1]; simp only [decide_true,↓reduceIte]
      rw [h1,Nat.mul_one] at hdm; exact (Nat.add_comm _ _).trans hdm

theorem zw7_18 {ι:Type*} (s:Finset ι) (b n:ℕ) (g:ι → ℕ → ℕ) :
    ∑ t ∈ s,word b n (g t) = word b n (fun i => ∑ t ∈ s,g t i) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; symm; apply Finset.sum_eq_zero; intro i _; simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha,ih,Z2]
    apply sum_congr rfl; intro i _; dsimp only; rw [Finset.sum_insert ha]

theorem zri18 {w:ℕ} (hw:0 < w) (f:ℕ → ℕ) (hf:∀ i < 2^18,f i < 2^w) :
    EG18 w 18 (word (2^w) (2^18) f) 0 = word (2^w) (2^18) (fun i => i*f i) := by
  have hgen:∀ k (acc:ℕ),k ≤ 18 →
      EG18 w k (word (2^w) (2^18) f) acc =
        acc + ∑ t ∈ range k,word (2^w) (2^18) (fun i => (if i.testBit (17 - t) then 2^(17 - t) else 0)*f i) := by
    intro k
    induction k with
    | zero => intro acc _; simp [EG18]
    | succ k ih =>
      intro acc hk
      rw [EG18,bindN_eq,bindN_eq,ih _ (by omega),sum_range_succ]
      simp only [Zg,ZN,ZP,Qy]
      rw [zl8_18 hw (by omega) f hf,Nat.shiftLeft_eq,ZQ]
      have hterm:word (2^w) (2^18) (fun i => (if i.testBit (17 - k) then f i else 0)*2^(17 - k)) =
          word (2^w) (2^18) (fun i => (if i.testBit (17 - k) then 2^(17 - k) else 0)*f i) := by
        apply sum_congr rfl; intro i _; dsimp only
        by_cases hb:i.testBit (17 - k) = true
        · rw [if_pos hb,if_pos hb,Nat.mul_comm (f i)]
        · rw [if_neg hb,if_neg hb]; simp
      rw [hterm,Nat.add_assoc]
      exact congrArg (acc + ·) (Nat.add_comm _ _)
  rw [hgen 18 0 le_rfl,Nat.zero_add,zw7_18]
  apply sum_congr rfl; intro i hi
  dsimp only; refine congrArg (· * (2^w)^i) ?_
  rw [← Finset.sum_mul]; refine congrArg (· * f i) ?_
  have hbij:∑ t ∈ range 18,(if i.testBit (17 - t) then 2^(17 - t) else 0) =
      ∑ b ∈ range 18,(if i.testBit b then 2^b else 0) := by
    apply Finset.sum_bij (fun t _ => 17 - t)
    · intro t ht; exact mem_range.mpr (by have := mem_range.mp ht; omega)
    · intro t1 ht1 t2 ht2 heq; have := mem_range.mp ht1; have := mem_range.mp ht2; omega
    · intro b hb; exact ⟨17 - b,mem_range.mpr (by have := mem_range.mp hb; omega),by have := mem_range.mp hb; omega⟩
    · intro _ _; rfl
  rw [hbij,zuj18 i 18 (mem_range.mp hi)]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def zfs64:{v:ℕ // v = EG18 160 18 zbj64.val 0} := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def zc2_64:{v:ℕ // v = Nat.add (Nat.mul zbj64.val (Nat.sub J0_64 R)) (Nat.shiftLeft zfs64.val 1)} := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def zem64:{v:ℕ //
    v = Nat.land (Nat.shiftRight (Nat.add (Nat.add (Nat.mul zc2_64.val Jc) (Nat.mul zbj64.val Jd))
      (Nat.mul zaW64.val (Nat.sub (Nat.shiftLeft 1 80) 1))) 80) zaS64.val} := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def UP64:{v:ℕ // v = VS 18 160 128 zem64.val} := by
  refine ⟨?v,?h⟩; case h => reduce; rfl

noncomputable def Qu64 (i:ℕ):ℕ :=
  (B6f45.Tiles.edge (J0_64 + 2*i) * (J0_64 + 2*i - R) * Jc +
    B6f45.Tiles.edge (J0_64 + 2*i) * Jd + (2^80 - 1)) / 2^80

theorem Ub64 {i:ℕ} (hi:i < zU_64) : B6f45.Tiles.edge (J0_64 + 2*i) < 2^48 := by
  have hb:B0_64 + i/128 < 5385 := by dsimp only [B0_64,zU_64] at *; omega
  have hr:2*(i % 128) < 256 := by have := Nat.mod_lt i (by decide:0 < 128); omega
  have h := Fr hb hr
  have zE:256*(B0_64 + i/128) + 2*(i % 128) = J0_64 + 2*i := by
    have hdm := Nat.div_add_mod i 128; dsimp only [J0_64,B0_64]; omega
  rwa [zE] at h

theorem zxc64 (kw zbj zfs zc2 zem up : ℕ)
    (hkw : kw = word (2^96) zU_64 (fun i => B6f45.Tiles.edge (J0_64 + 2*i)))
    (hzbj : zbj = expand 18 96 160 kw)
    (hzfs : zfs = EG18 160 18 zbj 0)
    (hzc2 : zc2 = Nat.add (Nat.mul zbj (Nat.sub J0_64 R)) (Nat.shiftLeft zfs 1))
    (hzem : zem = Nat.land (Nat.shiftRight (Nat.add (Nat.add (Nat.mul zc2 Jc) (Nat.mul zbj Jd))
      (Nat.mul zaW64.val (Nat.sub (Nat.shiftLeft 1 80) 1))) 80) zaS64.val)
    (hup : up = VS 18 160 128 zem) :
    up = word (2^128) zU_64 Qu64 := by
  let fx:ℕ → ℕ := fun i => if i < zU_64 then B6f45.Tiles.edge (J0_64 + 2*i) else 0
  have hfx48:∀ i < 2^18, fx i < 2^48 := fun i _ => by
    dsimp [fx]; split_ifs with h; exact Ub64 h; exact Nat.two_pow_pos 48
  have hfx96:∀ i < 2^18, fx i < 2^96 := fun i hi => (hfx48 i hi).trans (Nat.pow_lt_pow_right (by decide) (by decide))
  have hfx160:∀ i < 2^18, fx i < 2^160 := fun i hi => (hfx48 i hi).trans (Nat.pow_lt_pow_right (by decide) (by decide))
  have zpW:kw = word (2^96) (2^18) fx := hkw.trans (Z9 (by decide +kernel:zU_64 ≤ 2^18) _)
  have zfj:zbj = word (2^160) (2^18) fx := by
    rw [hzbj,zpW,znF 18 96 160 (by decide) (by decide) fx hfx96]
  have hiX_w:zfs = word (2^160) (2^18) (fun i => i * fx i) := by
    rw [hzfs,zfj,zri18 (by decide) fx hfx160]
  have ziQ:zc2 = word (2^160) (2^18) (fun i => fx i * (J0_64 + 2*i - R)) := by
    rw [hzc2,zfj,hiX_w]
    simp only [Zg,ZN,Zh,ZP,Nat.shiftLeft_eq,ZQ,Z2]
    apply sum_congr rfl; intro i _
    dsimp only; refine congrArg (· * (2^160)^i) ?_
    have:J0_64 + 2*i - R = (J0_64 - R) + 2*i := by dsimp only [J0_64,R]; omega
    rw [this]; ring
  have hhi_fit:∀ i < 2^18, fx i*(J0_64+2*i - R)*Jc + fx i*Jd + (2^80 - 1) < 2^160 := fun i hi => by
    have h1 := hfx48 i hi
    have h2:J0_64 + 2*i - R < 2^21 := by dsimp only [J0_64,R]; omega
    have h3:Jc < 2^87 := by decide +kernel
    have h4:Jd < 2^71 := by decide +kernel
    have ha:fx i*(J0_64+2*i - R)*Jc < 2^48*2^21*2^87 := Nat.mul_lt_mul'' (Nat.mul_lt_mul'' h1 h2) h3
    have hb:fx i*Jd < 2^48*2^71 := Nat.mul_lt_mul'' h1 h4
    have ZM:2^48*2^21*2^87 + 2^48*2^71 + (2^80 - 1) < 2^160 := by decide +kernel
    exact lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add ha.le hb.le) _) ZM
  have zdt:2^160 ≤ 2^80*2^80 := by rw [← pow_add]
  have ziE:2^80 < 2^128 := Nat.pow_lt_pow_right (by decide) (by decide)
  have hones_w:zaW64.val = word (2^160) (2^18) (fun _ => 1) :=
    zaW64.property.trans ((congrArg (zm 160) (by decide +kernel:zgh64 = 2^18)).trans (QG 160 (2^18) (by decide)))
  have hsum3:(zc2*Jc + zbj*Jd) + zaW64.val*(2^80 - 1) =
      word (2^160) (2^18) (fun i => fx i*(J0_64+2*i - R)*Jc + fx i*Jd + (2^80 - 1)) := by
    have ha := (congrArg (· * Jc) ziQ).trans (ZQ _ _ _ _)
    have hb := (congrArg (· * Jd) zfj).trans (ZQ _ _ _ _)
    have hc := (congrArg (· * (2^80 - 1)) hones_w).trans ((ZQ _ _ _ _).trans (zT fun _ _ => Nat.one_mul _))
    exact (congrArg₂ (· + ·) ((congrArg₂ (· + ·) ha hb).trans (Z2 _ _ _ _)) hc).trans (Z2 _ _ _ _)
  have hlt80:∀ i < 2^18, (fx i*(J0_64+2*i - R)*Jc + fx i*Jd + (2^80 - 1))/2^80 < 2^80 := fun i hi =>
    (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 80)).mpr ((hhi_fit i hi).trans_le zdt)
  have zpi:zem = word (2^160) (2^18) (fun i => if i < zU_64 then Qu64 i else 0) := by
    rw [hzem]
    simp only [Zg,ZN,Zh,ZP,Qv,Qy,Nat.one_shiftLeft]
    rw [hsum3,zaS64.property,Kz,VT (by decide:0 < 160) (by decide:80+80 ≤ 160) _ hhi_fit]
    apply sum_congr rfl; intro i hi
    dsimp only; refine congrArg (· * (2^160)^i) ?_
    have hlt := mem_range.mp hi
    rw [Nat.shiftRight_eq_div_pow,Nat.mod_eq_of_lt (hlt80 i hlt)]
    dsimp only [fx,Qu64]
    by_cases h:i < zU_64
    · rw [if_pos h,if_pos h]
    · rw [if_neg h,if_neg h,Nat.zero_mul,Nat.zero_mul,Nat.zero_mul,Nat.zero_add]
      exact Nat.div_eq_of_lt (Nat.sub_lt (Nat.two_pow_pos 80) (by decide))
  rw [hup,zpi,Pd 18 160 128 (by decide) (by decide) _ (fun i hi => by
    split_ifs with h
    · have := hlt80 i hi; dsimp [fx] at this; rw [if_pos h] at this; exact this.trans ziE
    · exact Nat.two_pow_pos 128)]
  exact (Z9 (by decide +kernel:zU_64 ≤ 2^18) Qu64).symm

theorem J6_64 : UP64.val = word (2^128) zU_64 Qu64 :=
  zxc64 Kw64.val zbj64.val zfs64.val zc2_64.val zem64.val UP64.val
    Uy64 zbj64.property zfs64.property zc2_64.property zem64.property UP64.property

theorem zlY64 (i:ℕ) :
    V5 * B6f45.Tiles.edge (J0_64 + 2*i) * (S2*(J0_64 + 2*i - R) + 1) ≤ Qu64 i * (S2 * zh) := by
  have hk1:V5*2^80 ≤ Jc*zh := by decide +kernel
  have hk2:V5*2^80 ≤ Jd*(S2*zh) := by decide +kernel
  set x := B6f45.Tiles.edge (J0_64 + 2*i)
  set jR := J0_64 + 2*i - R
  have hd:x*jR*Jc + x*Jd ≤ Qu64 i * 2^80 := by
    unfold Qu64
    have zo2:0 < 2^80 := Nat.two_pow_pos 80
    set B80 := 2^80
    change x*jR*Jc + x*Jd ≤ (x*jR*Jc + x*Jd + (B80 - 1))/B80 * B80
    have hdm := Nat.div_add_mod (x*jR*Jc + x*Jd + (B80 - 1)) B80
    have hrm := Nat.mod_lt (x*jR*Jc + x*Jd + (B80 - 1)) zo2
    rw [Nat.mul_comm] at hdm; omega
  have h1:V5*x*(S2*jR+1)*2^80 ≤ Qu64 i*(S2*zh)*2^80 := by
    calc
      V5*x*(S2*jR+1)*2^80
        = x*jR*S2*(V5*2^80) + x*(V5*2^80) := by ring
      _ ≤ x*jR*S2*(Jc*zh) + x*(Jd*(S2*zh)) := Nat.add_le_add (Nat.mul_le_mul_left _ hk1) (Nat.mul_le_mul_left _ hk2)
      _ = (x*jR*Jc + x*Jd)*(S2*zh) := by ring
      _ ≤ (Qu64 i * 2^80)*(S2*zh) := Nat.mul_le_mul_right _ hd
      _ = Qu64 i*(S2*zh)*2^80 := by ring
  exact Nat.le_of_mul_le_mul_right h1 (Nat.two_pow_pos 80)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def zaX64:{v:ℕ // v = zm 96 zU_64} := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def za0_64:{v:ℕ // v = Nat.sub (prefixW 96 zU_64 zaX64.val) zaX64.val} := ⟨_,rfl⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def K8_64:{v:ℕ // v = Nat.add (Nat.mul zaX64.val (Nat.add J0_64 1)) (Nat.shiftLeft za0_64.val 1)} := by
  refine ⟨?v,?h⟩; case h => reduce; rfl

theorem Pe64 : K8_64.val = word (2^96) zU_64 (fun i => J0_64 + 2*i + 1) := by
  have zrH:za0_64.val = word (2^96) zU_64 (fun i => i) := by
    rw [za0_64.property,zaX64.property,QG 96 zU_64 (by decide)]
    rw [ZN,zaZ (by decide) _ (by simp; decide +kernel),J4 _ _ _ _ (fun i _ => by simp)]
    apply sum_congr rfl; intro i _; simp
  have h1:Nat.mul zaX64.val (Nat.add J0_64 1) = word (2^96) zU_64 (fun _ => 1*(J0_64+1)) := by
    rw [Zh,Zg]; exact (congrArg (· * (J0_64+1)) (zaX64.property.trans (QG 96 zU_64 (by decide)))).trans (ZQ _ _ _ _)
  have h2:Nat.shiftLeft za0_64.val 1 = word (2^96) zU_64 (fun i => i*2) := by
    have hs:Nat.shiftLeft za0_64.val 1 = za0_64.val*2 := by rw [ZP,Nat.shiftLeft_eq]
    exact hs.trans ((congrArg (· * 2) zrH).trans (ZQ _ _ _ _))
  have h3:K8_64.val = word (2^96) zU_64 (fun i => 1*(J0_64+1) + i*2) := by
    rw [K8_64.property,Zg]; exact (congrArg₂ (· + ·) h1 h2).trans (Z2 _ _ _ _)
  exact h3.trans (zT fun i _ => by ring)
end NodeBase64

end
