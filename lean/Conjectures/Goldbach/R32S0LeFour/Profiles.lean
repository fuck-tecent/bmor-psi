import Conjectures.Goldbach.R32S0LeFour.Batch06
import Mathlib
import Conjectures.Goldbach.R32S0LeFour.Programs
import Conjectures.Goldbach.R32S0LeFour.Upper09

/- Adapted for version 4.36 and regrouped from elliotglazer/ternary-goldbach
   commit 3ca2fcf7e3dd1897ff242d8e482aa7f82abe263b, Apache License 2.0.
   Elliot Glazer and contributors, building on Charlie Reams,
   Copyright 2026 Charlie Reams, and the proof by Harald Helfgott. -/

-- TotientSquare
noncomputable section
namespace GoldbachEnergy

private theorem totient_square_aux (n : ℕ) : n ≤ 2*n.totient^2 ∧ (¬2∣n → n ≤ n.totient^2) := by
  induction n using induction_on_primes with
  | zero => simp
  | one => norm_num
  | prime_mul p n hp ih =>
    by_cases h : p=2
    · subst p
      constructor
      · rw [← timesPhi_eq Nat.prime_two,timesPhi]
        split
        · nlinarith only [ih.1,Nat.zero_le (n.totient^2)]
        · rename_i hd; simp only [Nat.reduceSub,one_mul]; omega
      · exact fun h => False.elim (h (dvd_mul_right _ _))
    · have hp3 : 3 ≤ p := by have := hp.two_le; omega
      have hpm : p ≤ (p-1)^2 := by
        have he : p=p-1+1 := by omega
        nlinarith only [he,Nat.mul_le_mul_right (p-1) (show 2≤p-1 by omega),hp3]
      have hT : (p-1)*n.totient ≤ (p*n).totient := by
        rw [← timesPhi_eq hp,timesPhi]; split
        · exact Nat.mul_le_mul_right _ (Nat.sub_le ..)
        · rfl
      have h₁ := Nat.mul_le_mul_right (n.totient^2) hpm
      have h₂ := Nat.pow_le_pow_left hT 2
      constructor
      · nlinarith only [Nat.mul_le_mul_left p ih.1,h₁,h₂]
      · intro hd
        have h' := ih.2 (fun hh => hd (dvd_mul_of_dvd_right hh _))
        nlinarith only [Nat.mul_le_mul_left p h',h₁,h₂]

theorem totient_square_bound (n : ℕ) : n ≤ 2*n.totient^2 := (totient_square_aux n).1

end GoldbachEnergy
end

-- BoundedGeometry
noncomputable section
open Real

namespace GoldbachEnergy

theorem major_scale {N : ℝ} (hn : 2*10^19 ≤ N) :
    (Real.log N)^2 ≤ 0.000000455*Real.sqrt N := by
  let L := Real.log N
  have hN : 0<N := lt_of_lt_of_le (by norm_num) hn
  have hl : 44 ≤ L := log_two_e19 hn
  have hroot : 4470000000 ≤ Real.sqrt N := Real.le_sqrt_of_sq_le (by linarith)
  by_cases h : L ≤ 45
  · change L^2 ≤ _
    have h2 := sq_le_sq' (by linarith : -(45:ℝ)≤L) h
    linarith only [h2,hroot]
  have h45 := le_of_not_ge h
  have hx := Real.log_le_sub_one_of_pos (show 0<L/45 by positivity)
  have hlog : Real.log ((L/45)^2) ≤ (L-45)/2 := by rw [Real.log_pow]; norm_num; linarith
  have hpow := Real.exp_le_exp.mpr hlog
  rw [Real.exp_log (pow_pos (by positivity) 2)] at hpow
  have hnum : (45:ℝ)^2 ≤ 0.000000455*Real.exp (45/2) := by
    rw [show (45:ℝ)/2=(22:ℕ)*(1:ℝ)+1/2 by norm_num,Real.exp_add,Real.exp_nat_mul]
    have he : (2.7:ℝ)≤Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hhalf := Real.add_one_le_exp (1/2)
    have hh := mul_le_mul (pow_le_pow_left₀ (by norm_num) he 22) hhalf (by norm_num) (by positivity)
    linarith only [hh]
  have h1 := mul_le_mul hpow hnum (by norm_num : (0:ℝ)≤45^2) (Real.exp_pos _).le
  have hs : Real.sqrt N = Real.exp (L/2) := by
    rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos hN]; congr 1; unfold L; ring
  rw [show Real.exp ((L-45)/2)*(0.000000455*Real.exp (45/2)) = 0.000000455*Real.exp (L/2) by
        rw [mul_left_comm,← Real.exp_add]; congr 2; ring] at h1
  rw [hs]; change L^2 ≤ _
  calc L^2 = (L/45)^2*(45:ℝ)^2 := by ring
       _ ≤ _ := h1

theorem major_geometry {N δ : ℝ} (hn : 2*10^19 ≤ N) (q : ℕ) (hq : 0<q)
    (hqmax : (q:ℝ) ≤ modulusCutoff N) (hd : |δ| ≤ 2*Real.log N/q.totient) :
    Real.sqrt q ≤ 1.05*Real.log N ∧
    Real.sqrt q*Real.sqrt ‖twistRate δ‖ ≤ 4.5*Real.log N := by
  let L := Real.log N
  let t := Real.sqrt q
  have hl : 44≤L := log_two_e19 hn
  have h0 : 0<L := by linarith
  have ht0 : 0≤t := Real.sqrt_nonneg _
  have ht2 : t^2=(q:ℝ) := Real.sq_sqrt (Nat.cast_nonneg q)
  have htφ : (0:ℝ)<q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hqL : (q:ℝ)≤1.1*L^2 := hqmax
  have ht : t≤1.05*L := by apply (Real.sqrt_le_left (by positivity)).mpr; nlinarith only [hqL,sq_nonneg L]
  have hφ : t≤1.42*(q.totient:ℝ) := by
    apply (Real.sqrt_le_left (by positivity)).mpr
    have h := (show (q:ℝ) ≤ 2*(q.totient:ℝ)^2 by exact_mod_cast totient_square_bound q)
    nlinarith only [h,sq_nonneg (q.totient:ℝ)]
  have hδ := (le_div_iff₀ htφ).mp hd
  have hqδ : (q:ℝ)*|δ| ≤ 2.982*L^2 := by
    have h1 := mul_le_mul_of_nonneg_right hφ (mul_nonneg ht0 (abs_nonneg δ))
    have h2 := mul_le_mul_of_nonneg_right hδ ht0
    have h3 := mul_le_mul_of_nonneg_right ht h0.le
    rw [← ht2]
    change |δ| * (q.totient:ℝ) ≤ 2*L at hδ
    change |δ| * (q.totient:ℝ)*t ≤ 2*L*t at h2
    nlinarith only [h1,h2,h3]
  refine ⟨ht,(sq_le_sq₀ (mul_nonneg ht0 (Real.sqrt_nonneg _)) (by positivity)).mp ?_⟩
  change (t*Real.sqrt ‖twistRate δ‖)^2 ≤ (4.5*L)^2
  rw [mul_pow,ht2,Real.sq_sqrt (norm_nonneg _)]
  have hz := mul_le_mul_of_nonneg_left (twist_norm_bounds δ).2 (Nat.cast_nonneg q : (0:ℝ)≤q)
  nlinarith only [hz,hqδ,hqL,sq_nonneg L]

end GoldbachEnergy
end

-- SmallWindow
noncomputable section
open Real Finset TernaryGoldbach.Explicit

namespace GoldbachEnergy

def boxBP (Q : ℕ) (Y : ℚ) : ℚ :=
  1400*Q^9*(Q+1)*(Y+22)*(5/4*(Y+11))^10/(355/1000)

theorem bp_box_upper {q Q : ℕ} [NeZero q] (hq : q≤Q) {y : ℝ} {Y : ℚ}
    (hy : |y| ≤ (Y:ℝ)) :
    BP q y/0.355 ≤ (boxBP Q Y:ℝ) := by
  unfold BP boxBP
  rw [show (10:ℝ)=(10:ℕ) by norm_num,Real.rpow_natCast]
  push_cast
  have hQ : (q:ℝ)≤Q := by exact_mod_cast hq
  have hp := abs_nonneg y
  have hY : (0:ℝ) ≤ Y := hp.trans hy
  norm_num only [show (5:ℝ)/4=1.25 by norm_num,show (355:ℝ)/1000=0.355 by norm_num]
  gcongr <;> positivity

theorem small_bp {q : ℕ} [NeZero q] (hq : q≤2200) {y : ℝ} (hy : |y| ≤ 10) :
    Real.log (BP q y/0.355) ≤ 123 := by
  have hc := upper_log_certificate 123 0 (boxBP 2200 10) (by norm_num [boxBP])
    (by norm_num) (by norm_num) (by norm_num [expPoly,boxBP])
  have h := bp_box_upper hq (Y:=10) (by norm_num; exact hy : |y| ≤ ((10:ℚ):ℝ))
  have hq0 : (0:ℝ)<q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  exact (Real.log_le_log (by unfold BP; positivity) h).trans (by simpa using hc)

def oneCell : ZeroTiling :=
  ⟨1,2,7,7,8,8,by decide,by norm_num,by norm_num,by norm_num,by norm_num⟩

theorem gamma_small_twist {q : ℕ} [NeZero q] (hq : q≤2200) (z : ℂ)
    (hz : 1≤‖z‖) (harg : |z.arg| ≤ 1/2) : gammaBudget q z oneCell ≤ 1400 := by
  have hs : Real.sqrt (2*π) ≤ 3 := (Real.sqrt_le_left (by norm_num)).mpr (by linarith [Real.pi_lt_four])
  have hz' : 1 ≤ Real.sqrt ‖z‖ := by simpa using Real.sqrt_le_sqrt hz
  have hf : Real.sqrt (2*π)/Real.sqrt ‖z‖ ≤ 3 := by rw [div_le_iff₀ (by linarith)]; linarith
  have hj := jensen_denominator (W:=7) (by constructor <;> norm_num)
  have hw : cellWeight z 0 2 ≤ 3 := by
    unfold cellWeight; apply (min_le_left _ _).trans; simpa using hf
  have hc : centerCount q 2 ≤ 123 := by
    unfold centerCount
    have hden : Real.sqrt (9/4+(2:ℝ)^2) = 5/2 := by
      exact (Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)).mpr (by norm_num)
    rw [hden,show (10:ℝ)/(5/2)=4 by norm_num]
    have hl : 1 ≤ Real.log 4 := (Real.le_log_iff_exp_le (by norm_num)).mpr (by linarith [Real.exp_one_lt_three])
    rw [div_le_iff₀ (by linarith)]
    linarith only [small_bp hq (y:=0) (by norm_num),hl]
  have hc0 : 0 ≤ centerCount q 2 := by
    unfold centerCount; apply div_nonneg (log_BP_pos q 0).le
    apply Real.log_nonneg; rw [one_le_div (by positivity)]
    apply (Real.sqrt_le_left (by norm_num)).mpr; norm_num
  have ray (dir : ℝ) (hd : 1 ≤ π/2-dir*z.arg) : rayBound q z dir 2 7 8 ≤ 500 := by
    let d := π/2-dir*z.arg
    have hs' := ray_simple (q:=q) z dir 2 7 8 (by linarith) (by norm_num) (by norm_num) (by norm_num) (by linarith)
    have hk : Real.sqrt (2*π)/Real.sqrt ‖z‖/Real.log (10/Real.sqrt (9/4+((7:ℝ)/2)^2)) ≤ 3.125 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have hl : Real.log (BP q 8/0.355)+11 ≤ 134 := by linarith only [small_bp hq (y:=8) (by norm_num)]
    have hd' : 1+1/((π/2-dir*z.arg)*7) ≤ 8/7 := by
      have hh := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<7) (show 7≤(π/2-dir*z.arg)*7 by linarith)
      linarith
    apply hs'.trans
    have hpos : 0 ≤ Real.log (BP q 8/0.355)+11 := by linarith [log_BP_pos q 8]
    have hb := mul_le_mul hk hl hpos (by norm_num)
    have hh := mul_le_mul hb hd' (by positivity : 0 ≤ 1+1/((π/2-dir*z.arg)*7)) (by norm_num)
    linarith only [hh]
  have hp := ray 1 (by linarith [(abs_le.mp harg).2,Real.pi_gt_three])
  have hm := ray (-1) (by linarith [(abs_le.mp harg).1,Real.pi_gt_three])
  have hcent := mul_le_mul (max_le hw (by norm_num : (0:ℝ)≤3)) hc hc0 (by norm_num)
  simpa [gammaBudget,oneCell,gridIncrement,clippedWeight] using
    (show max (cellWeight z 0 2) 0*centerCount q 2+rayBound q z 1 2 7 8+rayBound q z (-1) 2 7 8 ≤ 1400 by
      linarith only [hcent,hp,hm])

end GoldbachEnergy
end

-- BoundedMajor
noncomputable section
open Real Finset TernaryGoldbach.Explicit

namespace GoldbachEnergy

private theorem bounded_major_BP {d : ℕ} [NeZero d] (hd : d ≤ 3450) {y : ℝ} (hy : |y| ≤ 714) :
    Real.log (BP d y/0.355) ≤ 165 := by
  have hc := upper_log_certificate 165 0 (boxBP 3450 714) (by norm_num [boxBP])
    (by norm_num) (by norm_num) (by norm_num [expPoly,boxBP])
  have h := bp_box_upper hd (Y:=714) (by norm_num; exact hy : |y| ≤ ((714:ℚ):ℝ))
  have hq0 : (0:ℝ)<d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  exact (Real.log_le_log (by unfold BP; positivity) h).trans (by simpa using hc)

private theorem bounded_major_D {d : ℕ} [NeZero d] (hd : d ≤ 3450) : DN d ≤ 100 := by
  have hq0 : (0:ℝ)<d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  let v : ℚ := 512*3450^9*(3450+1)/(355/1000)
  have hc := upper_log_certificate 100 0 v (by norm_num [v]) (by norm_num) (by norm_num) (by norm_num [v,expPoly])
  have hq' : (d:ℝ) ≤ 3450 := by exact_mod_cast hd
  have he : 512*(d:ℝ)^9*((d:ℝ)+1)/0.355 ≤ (v:ℝ) := by dsimp [v]; push_cast; gcongr <;> norm_num
  apply (Real.log_le_log (by positivity : (0:ℝ)<512*(d:ℝ)^9*((d:ℝ)+1)/0.355) he).trans
  simpa using hc

private theorem bounded_major_character {d : ℕ} [NeZero d] (hd : d ≤ 3450) {D N δ : ℝ} (hD : D ≤ 100)
    (hn : 2*10^19 ≤ N) (hl : Real.log N ≤ 56) (hz : ‖twistRate δ‖ ≤ 706) :
    charBudget d D N δ (tailTiling (twistRate δ)) (tailTiling 1) ≤
      Real.sqrt N*(1568+68.8*Real.sqrt ‖twistRate δ‖)+20100000 := by
  let z := twistRate δ
  let L := Real.log N
  have h44 : 44 ≤ L := log_two_e19 hn
  have hL56 : L ≤ 56 := hl
  have hz0 : 1 ≤ ‖z‖ := (twist_norm_bounds δ).1
  have hz' : ‖z‖ ≤ 706 := hz
  have hb : Real.log (BP d (8+‖z‖)/0.355) ≤ 165 := bounded_major_BP hd
    (by rw [abs_of_nonneg (by positivity)]; linarith)
  have hu : Real.log (BP d (8+‖(1:ℂ)‖)/0.355) ≤ 165 := bounded_major_BP hd (by norm_num)
  have hg := gamma_of_log_bounds (q:=d) (L:=16) (by norm_num) z hz0 (inverse_norm_le_gap δ) (by linarith) (by linarith)
  have h1 := gamma_of_log_bounds (q:=d) (L:=16) (by norm_num) (1:ℂ) (by simp)
    (by simp; linarith [Real.pi_gt_three]) (by linarith) (by linarith)
  have hb0 := bounded_major_BP hd (y:=0) (by norm_num)
  have hg' : gammaBudget d z (tailTiling z) ≤ 1568+68.8*Real.sqrt ‖z‖ := by linarith only [hg]
  have hu' : gammaBudget d 1 (tailTiling 1) ≤ 1700 := by norm_num at h1; linarith
  have hh := character_envelope (d:=d) (δ:=δ) (by linarith : 1 ≤ N) (log_two_e19 hn)
    (by dsimp [L] at h44; linarith : D ≤ 11*Real.log N) (by linarith) (by dsimp [L] at h44; linarith)
    _ _ _ _ hg' hu'
  change _ ≤ Real.sqrt N*(1568+68.8*Real.sqrt ‖z‖)+33*L^2+1700+500*L*‖z‖+7 at hh
  have hL2 := sq_le_sq' (by linarith : -(56:ℝ) ≤ L) hL56
  have hprod := mul_le_mul hL56 hz' (norm_nonneg _) (by norm_num)
  change _ ≤ Real.sqrt N*(1568+68.8*Real.sqrt ‖z‖)+20100000
  linarith only [hh,hL2,hprod]

theorem major_budget_bounded {N : ℝ} (hn : 2*10^19 ≤ N) (h56 : Real.log N ≤ 56) : MajorBudgetAt N := by
  intro q hq hlim δ hd
  let z := twistRate δ
  let L := Real.log N
  let R := Real.sqrt N
  let t := Real.sqrt q
  have hl : 44 ≤ L := log_two_e19 hn
  have hl' : L ≤ 56 := h56
  have h0 : 0<L := by linarith
  have hR : 4000000000 ≤ R := Real.le_sqrt_of_sq_le (by linarith)
  have hR0 : 0<R := by linarith
  have hR2 : R^2 = N := Real.sq_sqrt (by linarith)
  have hsc : L^2 ≤ 0.000000455*R := major_scale hn
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have ht1 : 1 ≤ t := by simpa [t] using Real.sqrt_le_sqrt (show (1:ℝ) ≤ q by exact_mod_cast hq)
  obtain ⟨ht,htz⟩ := major_geometry hn q hq hlim hd
  change t ≤ 1.05*L at ht; change t*Real.sqrt ‖z‖ ≤ 4.5*L at htz
  have hqmax : q ≤ 3450 := by
    have hq' : (q:ℝ) ≤ 1.1*L^2 := hlim
    exact_mod_cast (show (q:ℝ) ≤ 3450 by nlinarith only [hq',sq_le_sq' (by linarith : -(56:ℝ) ≤ L) hl'])
  have hφ : (1:ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hδ : |δ| ≤ 112 := by
    apply hd.trans; rw [div_le_iff₀ (by linarith)]; linarith
  have hz : ‖z‖ ≤ 706 := by linarith only [(twist_norm_bounds δ).2,hδ]
  let C := R*(1568+68.8*Real.sqrt ‖z‖)+20100000
  have hC : conductorBudget q N δ (tailTiling z) (tailTiling 1) ≤ C := by
    unfold conductorBudget; apply max_le
    · exact bounded_major_character (by decide) (by norm_num) hn h56 hz
    · apply sup'_le; intro d hd'
      have hp : 0<d := by rcases mem_insert.mp hd' with h|h; omega; exact Nat.pos_of_mem_divisors h
      have hdq : d ≤ q := by rcases mem_insert.mp hd' with h|h; omega; exact Nat.le_of_dvd hq (Nat.mem_divisors.mp h).1
      letI : NeZero d := ⟨hp.ne'⟩
      exact bounded_major_character (hdq.trans hqmax) (bounded_major_D (hdq.trans hqmax)) hn h56 hz
  let D := Real.log q/Real.log 2*(1+L)
  have hh2 : 1/2 ≤ Real.log 2 := by
    have hh := lower_log_certificate 0 (1/2) 2 (by norm_num) (by norm_num) (by norm_num [expPoly]); simpa using hh
  have h9 : Real.log q ≤ 9 := by
    have h := upper_log_certificate 9 0 3450 (by norm_num) (by norm_num) (by norm_num) (by norm_num [expPoly])
    exact (Real.log_le_log (by exact_mod_cast hq) (show (q:ℝ) ≤ 3450 by exact_mod_cast hqmax)).trans (by simpa using h)
  have hD : D ≤ 1026 := by
    have h' : Real.log q/Real.log 2 ≤ 18 := by rw [div_le_iff₀ (by linarith)]; linarith
    dsimp [D]; nlinarith only [mul_le_mul h' (show 1+L ≤ 57 by linarith) (by linarith) (by norm_num)]
  have hw := mul_le_mul_of_nonneg_left (add_le_add hC hD) ht0
  have he : t*(1568+68.8*Real.sqrt ‖z‖) ≤ 1960*L := by linarith only [ht,htz,h0]
  have h2 : 1026+t*(C+1026) ≤ R*(1960*L)+21000000*t := by
    dsimp only [C]
    nlinarith only [mul_le_mul_of_nonneg_right he hR0.le,ht1]
  have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 21000000)) h0.le
  have hmain := mul_le_mul_of_nonneg_left hsc hR0.le
  have hextra := mul_le_mul_of_nonneg_right hR hR0.le
  refine ⟨tailTiling z,tailTiling 1,?_⟩
  change D+t*(conductorBudget q N δ (tailTiling z) (tailTiling 1)+D) ≤ 0.001*N/L
  apply ((add_le_add hD hw).trans h2).trans
  rw [le_div_iff₀ h0]; nlinarith only [h3,hmain,hsc,hextra,hR2,hR0]

end GoldbachEnergy
end

-- BoundedBands
noncomputable section
open Real TernaryGoldbach

namespace GoldbachEnergy

theorem log_floor_two_e19 {N : ℝ} (hn : 2*10^19 ≤ N) : 44.442 ≤ Real.log N := by
  have cert := lower_log_certificate 44 (442/1000) (2*10^19) (by norm_num) (by norm_num)
    (by norm_num [expPoly])
  apply le_trans _ (Real.log_le_log (by norm_num : (0:ℝ) < 2*10^19) hn)
  norm_num at cert ⊢
  linarith

theorem split_log_bounds : 46.051 ≤ Real.log (10^20:ℝ) ∧ Real.log (10^20:ℝ) ≤ 46.052 := by
  have lo := lower_log_certificate 46 (51/1000) (10^20) (by norm_num) (by norm_num)
    (by norm_num [expPoly])
  have hi := upper_log_certificate 46 (52/1000) (10^20) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [expPoly])
  norm_num at lo hi ⊢
  exact ⟨by linarith,by linarith⟩

theorem minor_of_major_geometry {N : ℝ} (hn : 2*10^19 ≤ N) (hl : Real.log N ≤ 56)
    (q : ℕ) (hq : 0 < q) (hq' : (q:ℝ) ≤ modulusCutoff N)
    {δ : ℝ} (hd : |δ| ≤ 2*Real.log N/q.totient) :
    ∃ g u : ZeroTiling, twistedBudget N q δ g u + minorPrincipalBudget N q δ ≤ 0.315*N/Real.log N := by
  obtain ⟨g,u,h⟩ := major_budget_bounded hn hl q hq hq' δ hd
  refine ⟨g,u,?_⟩
  have hL := log_two_e19 hn
  have h0 : 0 < N := by linarith
  have hL0 : 0 < Real.log N := by linarith
  have hp := min_le_left (minorConstant N*N/Real.log N) ((N/q.totient)/‖twistRate δ‖)
  have hc : minorConstant N ≤ 0.096 := by unfold minorConstant; split <;> norm_num
  change _ + min _ _ ≤ _
  apply (add_le_add h hp).trans
  rw [← add_div,le_div_iff₀ hL0]
  rw [div_mul_cancel₀ _ hL0.ne']
  nlinarith only [mul_le_mul_of_nonneg_right hc h0.le,h0]

end GoldbachEnergy
end

-- CellEnvelope
noncomputable section
open Real Complex Finset

namespace GoldbachEnergy

def scaledCell (a lo hi : ℝ) : ℝ :=
  min (Real.sqrt (2*π)*Real.exp (-((π/2-a)*lo)))
    (Real.sqrt (π/Real.cosh (π*lo))*Real.exp (a*hi))

theorem scaledCell_mono {a b lo hi : ℝ} (hab : a ≤ b) (hlo : 0 ≤ lo) (hhi : 0 ≤ hi) :
    scaledCell a lo hi ≤ scaledCell b lo hi := by
  unfold scaledCell
  apply min_le_min
  · apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_right hab hlo]
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hab hhi)) (Real.sqrt_nonneg _)

theorem cellWeight_eq_scaled (z : ℂ) (lo hi : ℝ) :
    cellWeight z lo hi = scaledCell |z.arg| lo hi / Real.sqrt ‖z‖ := by
  unfold cellWeight scaledCell
  rw [← min_div_div_right (Real.sqrt_nonneg _)]
  congr 1 <;> ring

def clippedScaled (m : ℕ) (a h : ℝ) (i : ℕ) : ℝ :=
  if i < m then scaledCell a (i*h) ((i+1:ℕ)*h) else 0

theorem grid_box {z : ℂ} {a b h : ℝ} {m i : ℕ} (ha : a ≤ |z.arg|) (hb : |z.arg| ≤ b) (hh : 0 ≤ h) :
    gridIncrement m z h i ≤ max (clippedScaled m b h i - clippedScaled m a h (i+1)) 0 / Real.sqrt ‖z‖ := by
  have eqn (j : ℕ) : clippedWeight m z h j = clippedScaled m |z.arg| h j/Real.sqrt ‖z‖ := by
    unfold clippedWeight clippedScaled; split
    · exact cellWeight_eq_scaled _ _ _
    · simp
  have mono (j : ℕ) {v w : ℝ} (hv : v ≤ w) : clippedScaled m v h j ≤ clippedScaled m w h j := by
    unfold clippedScaled; split
    · exact scaledCell_mono hv (by positivity) (by positivity)
    · rfl
  rw [gridIncrement,eqn,eqn,← sub_div]
  rw [← max_div_div_right (Real.sqrt_nonneg _)]
  simp only [zero_div]
  exact max_le_max (div_le_div_of_nonneg_right (sub_le_sub (mono i hb) (mono (i+1) ha)) (Real.sqrt_nonneg _)) le_rfl

end GoldbachEnergy
end

-- BoxGeometry
noncomputable section
open Real Complex

namespace GoldbachEnergy

theorem twist_angle_exact (δ : ℝ) : |(twistRate δ).arg| = Real.arctan (2*π*|δ|) := by
  let z := twistRate δ
  have hr : z.re=1 := by simp [z,twistRate]
  have hi : z.im= -(2*π*δ) := by simp [z,twistRate]
  have ha := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by rw [hr]; norm_num) : 0 < z.re ∨ _)
  have ht : Real.tan z.arg= -(2*π*δ) := by rw [Complex.tan_arg,hr,hi,div_one]
  have he := Real.arctan_eq_of_tan_eq ht (abs_lt.mp ha)
  change |z.arg| = _
  rw [← he,Real.arctan_neg,abs_neg]
  by_cases hd : 0 ≤ δ
  · rw [abs_of_nonneg hd,abs_of_nonneg (Real.arctan_nonneg.mpr (by positivity))]
  · have ht' : 2*π*δ = -(2*π*|δ|) := by rw [abs_of_neg (lt_of_not_ge hd)]; ring
    rw [ht',Real.arctan_neg,abs_neg,abs_of_nonneg (Real.arctan_nonneg.mpr (by positivity))]

theorem twist_norm_exact (δ : ℝ) : ‖twistRate δ‖ = Real.sqrt (1+(2*π*|δ|)^2) := by
  have h := Complex.sq_norm (twistRate δ)
  rw [Complex.normSq_apply] at h
  simp [twistRate] at h
  have e : (2*π*|δ|)^2=(2*π*δ)^2 := by simp only [mul_pow,sq_abs]
  rw [e,← Real.sqrt_sq (norm_nonneg (twistRate δ))]
  congr 1
  simp only [twistRate]
  convert h using 1 <;> push_cast <;> ring

theorem gap_exact {δ : ℝ} (hδ : δ ≠ 0) :
    gapAngle (twistRate δ) = Real.arctan (2*π*|δ|)⁻¹ := by
  rw [gapAngle,twist_angle_exact,Real.arctan_inv_of_pos (by positivity : 0 < 2*π*|δ|)]

end GoldbachEnergy
end

-- BoxRay
noncomputable section
open Real Complex Finset TernaryGoldbach.Explicit

namespace GoldbachEnergy

def invDisk (w : ℝ) : ℝ := (Real.log (10/Real.sqrt (9/4+w^2)))⁻¹

def rayCore (J d A W Y : ℝ) : ℝ :=
  let r := Real.exp (-(d*W))
  let u := (1-r)⁻¹
  Real.sqrt (2*π)*Real.exp (-(d*A))*invDisk (W/2)*u*(J+(11*W/Y)*r*u)

theorem ray_factored (q : ℕ) (z : ℂ) (dir A W Y : ℝ) :
    rayBound q z dir A W Y =
      rayCore (Real.log (BP q Y/0.355)) (π/2-dir*z.arg) A W Y / Real.sqrt ‖z‖ := by
  unfold rayBound rayCore invDisk
  simp only [div_eq_mul_inv, ← inv_pow]
  ring

theorem rayCore_box {j J d e A W Y : ℝ} (hj0 : 0 ≤ j) (hj : j ≤ J)
    (he : 0 < e) (hde : e ≤ d) (ha : 0 ≤ A) (hw : 0 < W) (hy : 0 < Y) (hK : 0 ≤ invDisk (W/2)) :
    rayCore j d A W Y ≤ rayCore J e A W Y := by
  let r := Real.exp (-(d*W))
  let R := Real.exp (-(e*W))
  have hA : Real.exp (-(d*A)) ≤ Real.exp (-(e*A)) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hde ha))
  have hrR : r ≤ R := Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hde hw.le))
  have hR : R < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos he hw))
  have hu : (1-r)⁻¹ ≤ (1-R)⁻¹ := inv_anti₀ (by linarith) (by linarith)
  have hur : 0 ≤ (1-r)⁻¹ := inv_nonneg.mpr (by linarith)
  have hr : 0 ≤ r := (Real.exp_pos _).le
  have hV : 0 ≤ 11*W/Y := by positivity
  have hS := add_le_add hj (mul_le_mul (mul_le_mul_of_nonneg_left hrR hV) hu hur
    (mul_nonneg hV (Real.exp_pos _).le))
  have hSj : 0 ≤ j+11*W/Y*r*(1-r)⁻¹ := by positivity
  have hE := mul_le_mul_of_nonneg_left hA (Real.sqrt_nonneg (2*π))
  have hC := mul_le_mul_of_nonneg_right hE hK
  have hC0 : 0 ≤ Real.sqrt (2*π)*Real.exp (-(e*A))*invDisk (W/2) := by positivity
  exact mul_le_mul (mul_le_mul hC hu hur hC0) hS hSj (mul_nonneg hC0 (inv_nonneg.mpr (by linarith)))

end GoldbachEnergy
end

-- CellSeries
noncomputable section
open Real Complex Finset

namespace GoldbachEnergy

theorem scaledCell_series (a h : ℝ) (j : ℕ) :
    scaledCell a (j*h) ((j+1:ℕ)*h) =
      min (Real.sqrt (2*π)*Real.exp (-((π/2-a)*h))^j)
        (Real.sqrt (π/Real.cosh (π*((j:ℝ)*h)))*Real.exp (a*h)^(j+1)) := by
  unfold scaledCell
  have hl : -((π/2-a)*((j:ℝ)*h))=(j:ℝ)*(-((π/2-a)*h)) := by ring
  have hr : a*((j+1:ℕ)*h)=((j+1:ℕ):ℝ)*(a*h) := by ring
  rw [hl,hr,Real.exp_nat_mul,Real.exp_nat_mul]

end GoldbachEnergy
end

-- BoxTiling
noncomputable section
open Real Complex Finset TernaryGoldbach.Explicit

namespace GoldbachEnergy

def signedTiling (z : ℂ) (m : ℕ) (h W ys yf : ℝ) (hm : 0 < m) (hh : 0 < h)
    (hmh : m*h ≤ 9) (hw : 0 < W ∧ W ≤ 18) (hs : m*h+W/2 ≤ ys) (hf : m*h+W/2 ≤ yf) :
    ZeroTiling where
  cells := m
  step := h
  wp := W
  wm := W
  yp := if 0 ≤ z.arg then ys else yf
  ym := if 0 ≤ z.arg then yf else ys
  cells_pos := hm
  step_pos := hh
  radius_le := hmh
  pos_tail := ⟨hw.1,hw.2,by split <;> assumption⟩
  neg_tail := ⟨hw.1,hw.2,by split <;> assumption⟩

def coreSum (q : ℕ) (m : ℕ) (h lo hi : ℝ) : ℝ :=
  ∑ j ∈ range m, max (clippedScaled m hi h j-clippedScaled m lo h (j+1)) 0 * centerCount q ((j+1:ℕ)*h)

theorem disk_nonneg {w : ℝ} (hw : 0 ≤ w) (h9 : w ≤ 9) : 0 ≤ invDisk w := by
  apply inv_nonneg.mpr
  apply le_of_lt
  apply log_ratio_pos (by positivity)
  apply (Real.sqrt_lt' (by norm_num)).mpr
  nlinarith only [sq_le_sq' (by linarith : -(9:ℝ) ≤ w) h9]

theorem box_center {q m : ℕ} [NeZero q] {h lo hi : ℝ} {z : ℂ} (hh : 0 ≤ h) (h9 : m*h ≤ 9)
    (ha : lo ≤ |z.arg|) (hb : |z.arg| ≤ hi) :
    (∑ j ∈ range m, gridIncrement m z h j * centerCount q ((j+1:ℕ)*h)) ≤
      coreSum q m h lo hi / Real.sqrt ‖z‖ := by
  rw [coreSum,Finset.sum_div]
  apply sum_le_sum
  intro j hj
  have hj' : ((j+1:ℕ):ℝ) ≤ m := by exact_mod_cast mem_range.mp hj
  have hw := (mul_le_mul_of_nonneg_right hj' hh).trans h9
  have hI := disk_nonneg (by positivity) hw
  have hJ : 0 ≤ Real.log (BP q 0/0.355) := Real.log_nonneg (by
    rw [le_div_iff₀ (by norm_num),one_mul]; exact (by norm_num : (0.355:ℝ) ≤ 1400).trans (one_le_BP (N:=q) 0))
  have hc : 0 ≤ centerCount q ((j+1:ℕ)*h) := by
    dsimp only [centerCount]; rw [div_eq_mul_inv]; exact mul_nonneg hJ hI
  apply (mul_le_mul_of_nonneg_right (grid_box (i:=j) (m:=m) ha hb hh) hc).trans
  apply le_of_eq; ring

end GoldbachEnergy
end

-- RectGamma
noncomputable section
open Real Complex Finset TernaryGoldbach.Explicit

namespace GoldbachEnergy

def logBP (q : ℕ) (y : ℝ) := Real.log (BP q y/0.355)

theorem logBP_nonneg (q : ℕ) [NeZero q] (y : ℝ) : 0 ≤ logBP q y :=
  Real.log_nonneg (by rw [le_div_iff₀ (by norm_num),one_mul]; exact (by norm_num : (0.355:ℝ) ≤ 1400).trans (one_le_BP (N:=q) y))

theorem logBP_order {d Q : ℕ} [NeZero d] (hd : d ≤ Q) (y : ℝ) : logBP d y ≤ logBP Q y := by
  have hpos : 0 < BP d y/0.355 := div_pos ((by norm_num : (0:ℝ) < 1400).trans_le (one_le_BP (N:=d) y)) (by norm_num)
  apply Real.log_le_log hpos
  unfold BP
  have h : (d:ℝ) ≤ Q := by exact_mod_cast hd
  gcongr

def boxGammaTop (Q m : ℕ) (h W a b ds df ys yf : ℝ) :=
  coreSum Q m h a b + rayCore (logBP Q ys) ds (m*h) W ys + rayCore (logBP Q yf) df (m*h) W yf

theorem core_order {d Q m : ℕ} [NeZero d] (hd : d ≤ Q) {h : ℝ} (hh : 0 ≤ h) (h9 : m*h ≤ 9) (a b : ℝ) :
    coreSum d m h a b ≤ coreSum Q m h a b := by
  apply sum_le_sum; intro j hj
  apply mul_le_mul_of_nonneg_left _ (le_max_right _ _)
  have hj' : ((j+1:ℕ):ℝ) ≤ m := by exact_mod_cast mem_range.mp hj
  have hw := (mul_le_mul_of_nonneg_right hj' hh).trans h9
  have hi := disk_nonneg (by positivity) hw
  unfold centerCount
  rw [div_eq_mul_inv,div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (logBP_order hd 0) hi

theorem gamma_on_box {d Q m : ℕ} [NeZero d] (hd : d ≤ Q) (z : ℂ) {h W a b ds df ys yf : ℝ}
    (hm : 0 < m) (hh : 0 < h) (hmh : m*h ≤ 9) (hw : 0 < W ∧ W ≤ 18)
    (hs : m*h+W/2 ≤ ys) (hf : m*h+W/2 ≤ yf) (ha : a ≤ |z.arg|) (hb : |z.arg| ≤ b)
    (hds : 0 < ds ∧ ds ≤ π/2-|z.arg|) (hdf : 0 < df ∧ df ≤ π/2+|z.arg|) :
    gammaBudget d z (signedTiling z m h W ys yf hm hh hmh hw hs hf) ≤
      boxGammaTop Q m h W a b ds df ys yf / Real.sqrt ‖z‖ := by
  have hA : 0 ≤ (m:ℝ)*h := by positivity
  have hK := disk_nonneg (by linarith : 0 ≤ W/2) (by linarith : W/2 ≤ 9)
  have hN := Real.sqrt_nonneg ‖z‖
  have sw (dir e y : ℝ) (he : 0 < e) (hc : e ≤ π/2-dir*z.arg) (hy : 0 < y) :
      rayBound d z dir (m*h) W y ≤ rayCore (logBP Q y) e (m*h) W y/Real.sqrt ‖z‖ := by
    rw [ray_factored]
    exact div_le_div_of_nonneg_right (rayCore_box (logBP_nonneg d y) (logBP_order hd y) he hc hA hw.1 hy hK) hN
  have hc := (box_center (q:=d) hh.le hmh ha hb).trans
    (div_le_div_of_nonneg_right (core_order hd hh.le hmh a b) hN)
  have hys : 0 < ys := by linarith [hw.1]
  have hyf : 0 < yf := by linarith [hw.1]
  by_cases harg : 0 ≤ z.arg
  · rw [abs_of_nonneg harg] at hds hdf
    have hp := sw 1 ds ys hds.1 (by linarith [hds.2]) hys
    have hn := sw (-1) df yf hdf.1 (by linarith [hdf.2]) hyf
    simpa only [gammaBudget,signedTiling,if_pos harg,boxGammaTop,add_div] using add_le_add (add_le_add hc hp) hn
  · rw [abs_of_neg (lt_of_not_ge harg)] at hds hdf
    have hp := sw 1 df yf hdf.1 (by linarith [hdf.2]) hyf
    have hn := sw (-1) ds ys hds.1 (by linarith [hds.2]) hys
    simp only [gammaBudget,signedTiling,if_neg harg,boxGammaTop,add_div]
    linarith only [hc,hp,hn]

end GoldbachEnergy
end

-- CellFormula
noncomputable section
open Real Complex Finset TernaryGoldbach.Explicit

namespace GoldbachEnergy

def meshAt (m i : ℕ) (h θ gap : ℝ) := if i < m then
  min (Real.sqrt (2*π)*(Real.exp (-(gap*h)))^i)
    (Real.sqrt (π/Real.cosh (π*(i*h)))*(Real.exp (θ*h))^(i+1)) else 0

theorem mesh_matches (m i : ℕ) (h θ : ℝ) :
    clippedScaled m θ h i = meshAt m i h θ (π/2-θ) := by
  unfold clippedScaled meshAt
  split
  · exact scaledCell_series _ _ _
  · rfl

def meshCoeff (m : ℕ) (h θ₀ θ₁ d₀ d₁ : ℝ) :=
  ∑ j ∈ range m, max (meshAt m j h θ₁ d₁-meshAt m (j+1) h θ₀ d₀) 0 * invDisk ((j+1:ℕ)*h)

theorem core_normalized (Q m : ℕ) (h θ₀ θ₁ : ℝ) :
    coreSum Q m h θ₀ θ₁ =
      meshCoeff m h θ₀ θ₁ (π/2-θ₀) (π/2-θ₁) * logBP Q 0 := by
  rw [coreSum,meshCoeff,Finset.sum_mul]
  apply sum_congr rfl
  intro j hj
  rw [mesh_matches,mesh_matches]
  unfold centerCount invDisk logBP
  ring

theorem logBP_arithmetic (Q : ℕ) (y : ℝ) (hy : 0 ≤ y) :
    logBP Q y = Real.log (1400*(Q:ℝ)^9*(Q+1)*(y+22)*(1.25*(y+11))^10/0.355) := by
  unfold logBP BP
  rw [abs_of_nonneg hy,show (10:ℝ)=(10:ℕ) by norm_num,Real.rpow_natCast]

end GoldbachEnergy
end

-- MeshCosh
noncomputable section
open Real
namespace GoldbachEnergy

theorem mesh_cosh_series (h : ℝ) (j : ℕ) :
    Real.cosh (π*((j:ℝ)*h)) =
      (Real.exp (π*h)^j + ((Real.exp (π*h))⁻¹)^j)/2 := by
  rw [Real.cosh_eq,show π*((j:ℝ)*h)=(j:ℝ)*(π*h) by ring,
    show -((j:ℝ)*(π*h))=(j:ℝ)*(-(π*h)) by ring,Real.exp_nat_mul,Real.exp_nat_mul,Real.exp_neg]

end GoldbachEnergy
end

-- RectProfile
noncomputable section
open Real Complex Finset TernaryGoldbach.Explicit

namespace GoldbachEnergy

def twistSize (t : ℝ) := Real.sqrt (1+(2*π*t)^2)
def twistAngle (t : ℝ) := Real.arctan (2*π*t)
def slowAngle (t : ℝ) := if t=0 then π/2 else Real.arctan (2*π*t)⁻¹

theorem slow_eq {t : ℝ} (ht : 0 ≤ t) : slowAngle t = π/2-twistAngle t := by
  unfold slowAngle twistAngle
  split
  · rename_i h; simp [h]
  · rename_i h; exact Real.arctan_inv_of_pos (mul_pos (by positivity) (lt_of_le_of_ne ht (Ne.symm h)))

theorem twistSize_pos (t : ℝ) : 0 < twistSize t := by unfold twistSize; positivity

theorem twistSize_mono {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : twistSize s ≤ twistSize t := by
  apply Real.sqrt_le_sqrt
  gcongr

theorem twistAngle_mono {s t : ℝ} (hst : s ≤ t) : twistAngle s ≤ twistAngle t :=
  Real.arctan_le_arctan_iff.mpr (mul_le_mul_of_nonneg_left hst (by positivity))

def anchorY (A W d : ℝ) := max (A+W/2) (1/d)
def boxTopAt (Q m : ℕ) (h W l r : ℝ) :=
  let ds := slowAngle r
  let df := π/2+twistAngle l
  boxGammaTop Q m h W (twistAngle l) (twistAngle r) ds df (anchorY (m*h) W ds) (anchorY (m*h) W df)
def boxProfile (Q m : ℕ) (h W l r : ℝ) := boxTopAt Q m h W l r / Real.sqrt (twistSize l)

theorem choose_box_tiling {Q m : ℕ} {z : ℂ} {h W l r : ℝ}
    (hm : 0 < m) (hh : 0 < h) (hmh : m*h ≤ 9) (hw : 0 < W ∧ W ≤ 18)
    (hl : 0 ≤ l) (hr : l ≤ r) (hlo : twistAngle l ≤ |z.arg|) (hhi : |z.arg| ≤ twistAngle r)
    (hz : twistSize l ≤ ‖z‖) (htop : 0 ≤ boxTopAt Q m h W l r) :
    ∃ g : ZeroTiling, ∀ (d : ℕ) [NeZero d], d ≤ Q → gammaBudget d z g ≤ boxProfile Q m h W l r := by
  let ds := slowAngle r
  let df := π/2+twistAngle l
  let ys := anchorY (m*h) W ds
  let yf := anchorY (m*h) W df
  have ys' : m*h+W/2 ≤ ys := le_max_left _ _
  have yf' : m*h+W/2 ≤ yf := le_max_left _ _
  have hds : 0 < ds ∧ ds ≤ π/2-|z.arg| := by
    dsimp [ds]; rw [slow_eq (hl.trans hr)]
    exact ⟨sub_pos.mpr (Real.arctan_lt_pi_div_two _),sub_le_sub_left hhi _⟩
  have hal : 0 ≤ twistAngle l := Real.arctan_nonneg.mpr (by positivity)
  have hdf : 0 < df ∧ df ≤ π/2+|z.arg| := by dsimp [df]; exact ⟨by linarith [Real.pi_pos],by linarith⟩
  refine ⟨signedTiling z m h W ys yf hm hh hmh hw ys' yf',?_⟩
  intro d hd0 hd
  have g := gamma_on_box hd z hm hh hmh hw ys' yf' hlo hhi hds hdf
  apply g.trans
  exact div_le_div₀ htop le_rfl (Real.sqrt_pos.mpr (twistSize_pos l)) (Real.sqrt_le_sqrt hz)

end GoldbachEnergy
end

-- FormulaMesh
noncomputable section
open Real Finset
namespace GoldbachEnergy
namespace MathExpr

def C (q : ℚ) := rational q
def plus := binary OpCode.add
def times := binary OpCode.mul
def minus (a b : MathExpr) := plus a (unary .neg b)
def divide (a b : MathExpr) := times a (unary .inv b)
def minimum := binary OpCode.min
def maximum := binary OpCode.max
def abs' (a : MathExpr) := maximum a (unary .neg a)

def power (a : MathExpr) (n : ℕ) : MathExpr :=
  if h : n < 2 then if n=0 then C 1 else a
  else
    let half := power a (n/2)
    let sq := times half half
    if n % 2=0 then sq else times sq a
termination_by n
decreasing_by omega

theorem real_power (v : ℕ → ℝ) (a : MathExpr) (n : ℕ) : (power a n).real v=(a.real v)^n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [power]; split
    · rename_i h
      have : n=0 ∨ n=1 := by omega
      rcases this with rfl|rfl <;> simp [C,real]
    · rename_i h
      have hr := ih (n/2) (by omega)
      split
      · rename_i he
        have hn : n=n/2+n/2 := by omega
        simp only [times,real,OpCode.value,hr]; conv_rhs => rw [hn,pow_add]
      · rename_i he
        have hn : n=n/2+n/2+1 := by omega
        simp only [times,real,OpCode.value,hr]; conv_rhs => rw [hn,pow_succ,pow_add]

def sqrt' := unary OpCode.sqrt
def exp' := unary OpCode.exp
def log' := unary OpCode.log
def atan' := unary OpCode.atan

def diskInvExpr (w : MathExpr) :=
  unary .inv (log' (divide (C 10) (sqrt' (plus (C (9/4)) (power w 2)))))

def cellExpr (st θ gap : MathExpr) (i : ℕ) :=
  let down := exp' (unary .neg (times gap st))
  let up := exp' (times θ st)
  let mesh := exp' (times pi st)
  let ch := divide (plus (power mesh i) (power (unary .inv mesh) i)) (C 2)
  minimum (times (sqrt' (times (C 2) pi)) (power down i))
    (times (sqrt' (divide pi ch)) (power up (i+1)))

theorem cellExpr_real (v : ℕ → ℝ) (st θ gap : MathExpr) {i m : ℕ} (hi : i < m) :
    (cellExpr st θ gap i).real v = meshAt m i (st.real v) (θ.real v) (gap.real v) := by
  simp only [cellExpr,real_power,real,C,minimum,times,divide,plus,sqrt',exp',OpCode.value,
    meshAt,if_pos hi,mesh_cosh_series]
  simp only [div_eq_mul_inv,Rat.cast_ofNat]

end MathExpr
end GoldbachEnergy
end

-- FormulaGamma
noncomputable section
open Real Finset TernaryGoldbach.Explicit
namespace GoldbachEnergy.MathExpr

def sumExpr (f : ℕ → MathExpr) : ℕ → MathExpr
  | 0 => C 0
  | n+1 => plus (sumExpr f n) (f n)

theorem real_sum (v : ℕ → ℝ) (f : ℕ → MathExpr) (n : ℕ) :
    (sumExpr f n).real v = ∑ j ∈ range n, (f j).real v := by
  induction n with
  | zero => simp [sumExpr,C,real]
  | succ n ih => simp [sumExpr,plus,real,OpCode.value,ih,sum_range_succ]

theorem real_diskInv (v : ℕ → ℝ) (w : MathExpr) : (diskInvExpr w).real v = invDisk (w.real v) := by
  simp [diskInvExpr,log',sqrt',divide,times,plus,C,real_power,real,OpCode.value,invDisk,div_eq_mul_inv]
  <;> norm_num

def clippedExpr (m i : ℕ) (st θ d : MathExpr) := if i < m then cellExpr st θ d i else C 0

theorem clippedExpr_real (v : ℕ → ℝ) (m i : ℕ) (st θ d : MathExpr) :
    (clippedExpr m i st θ d).real v = meshAt m i (st.real v) (θ.real v) (d.real v) := by
  unfold clippedExpr; split
  · exact cellExpr_real _ _ _ _ (by assumption)
  · rename_i h; simp [meshAt,h,C,real]

def coeffExpr (m : ℕ) (st θ₀ θ₁ d₀ d₁ : MathExpr) :=
  sumExpr (fun j => times
    (maximum (minus (clippedExpr m j st θ₁ d₁) (clippedExpr m (j+1) st θ₀ d₀)) (C 0))
    (diskInvExpr (times (C ((j+1:ℕ):ℚ)) st))) m

theorem coeff_real (v : ℕ → ℝ) (m : ℕ) (st θ₀ θ₁ d₀ d₁ : MathExpr) :
    (coeffExpr m st θ₀ θ₁ d₀ d₁).real v =
      meshCoeff m (st.real v) (θ₀.real v) (θ₁.real v) (d₀.real v) (d₁.real v) := by
  simp only [coeffExpr,real_sum,meshCoeff]
  apply sum_congr rfl
  intro j _
  simp [times,maximum,minus,plus,C,real,OpCode.value,real_diskInv,clippedExpr_real,sub_eq_add_neg]

def jExpr (Q Y : MathExpr) :=
  log' (divide (times (times (times (times (C 1400) (power Q 9)) (plus Q (C 1))) (plus Y (C 22)))
    (power (times (C (5/4)) (plus Y (C 11))) 10)) (C (355/1000)))

theorem jExpr_real (v : ℕ → ℝ) (q y : MathExpr) (Q : ℕ) (hq : q.real v = Q) (hy : 0 ≤ y.real v) :
    (jExpr q y).real v = logBP Q (y.real v) := by
  rw [logBP_arithmetic Q _ hy]
  simp [jExpr,log',divide,times,plus,C,real_power,real,OpCode.value,hq,div_eq_mul_inv]
  <;> norm_num

def rayExpr (q d A W Y : MathExpr) :=
  let r := exp' (unary .neg (times d W))
  let u := unary .inv (minus (C 1) r)
  let k := times (times (sqrt' (times (C 2) pi)) (exp' (unary .neg (times d A)))) (diskInvExpr (divide W (C 2)))
  times (times k u) (plus (jExpr q Y) (times (times (divide (times (C 11) W) Y) r) u))

theorem rayExpr_real (v : ℕ → ℝ) (q d A W Y : MathExpr) (Q : ℕ) (hq : q.real v=Q) (hy : 0≤Y.real v) :
    (rayExpr q d A W Y).real v = rayCore (logBP Q (Y.real v)) (d.real v) (A.real v) (W.real v) (Y.real v) := by
  simp [rayExpr,rayCore,real_diskInv,jExpr_real v q Y Q hq hy,exp',sqrt',divide,minus,plus,times,C,real,OpCode.value,
    sub_eq_add_neg,div_eq_mul_inv]

end GoldbachEnergy.MathExpr
end

-- FormulaProfile
noncomputable section
open Real GoldbachEnergy
namespace GoldbachEnergy.MathExpr

def sizeExpr (t : MathExpr) :=
  sqrt' (plus (C 1) (power (times (times (C 2) pi) t) 2))

def angleExpr (t : MathExpr) := atan' (times (times (C 2) pi) t)

def slowExpr (iszero : Bool) (t : MathExpr) :=
  if iszero then divide pi (C 2) else atan' (divide (C 1) (times (times (C 2) pi) t))

def anchorExpr (a w d : MathExpr) := maximum (plus a (divide w (C 2))) (divide (C 1) d)

theorem size_real (v : ℕ → ℝ) (t : MathExpr) : (sizeExpr t).real v = twistSize (t.real v) := by
  simp [sizeExpr,sqrt',plus,times,C,real,OpCode.value,twistSize,real_power]

theorem angle_real (v : ℕ → ℝ) (t : MathExpr) : (angleExpr t).real v = twistAngle (t.real v) := by
  simp [angleExpr,atan',times,C,real,OpCode.value,twistAngle]

theorem slow_real (v : ℕ → ℝ) (t : MathExpr) (iz : Bool) (hz : (iz=true) ↔ t.real v=0) :
    (slowExpr iz t).real v = slowAngle (t.real v) := by
  unfold slowExpr slowAngle
  by_cases ht : t.real v=0
  · simp [ht,hz.mpr ht,divide,times,C,real,OpCode.value,div_eq_mul_inv]
  · have h : iz=false := Bool.eq_false_iff.mpr (fun h => ht (hz.mp h))
    simp [ht,h,atan',divide,times,C,real,OpCode.value,div_eq_mul_inv]

theorem anchor_real (v : ℕ → ℝ) (a w d : MathExpr) :
    (anchorExpr a w d).real v = anchorY (a.real v) (w.real v) (d.real v) := by
  simp [anchorExpr,maximum,plus,divide,times,C,real,OpCode.value,anchorY,div_eq_mul_inv]

def profileExpr (m : ℕ) (q st w l r : MathExpr) (lzero rzero : Bool) :=
  let a := times (C (m:ℚ)) st
  let al := angleExpr l
  let ah := angleExpr r
  let gl := slowExpr lzero l
  let gs := slowExpr rzero r
  let gf := plus (divide pi (C 2)) al
  let ys := anchorExpr a w gs
  let yf := anchorExpr a w gf
  let center := times (coeffExpr m st al ah gl gs) (jExpr q (C 0))
  divide (plus (plus center (rayExpr q gs a w ys)) (rayExpr q gf a w yf)) (sqrt' (sizeExpr l))

theorem profileExpr_real (v : ℕ → ℝ) (m Q : ℕ) (q st w l r : MathExpr) (lzero rzero : Bool)
    (hq : q.real v=Q) (hl : 0 ≤ l.real v) (hr : 0 ≤ r.real v) (hstep : 0 ≤ st.real v) (hw : 0 ≤ w.real v)
    (hzl : lzero=true ↔ l.real v=0) (hzr : rzero=true ↔ r.real v=0) :
    (profileExpr m q st w l r lzero rzero).real v = boxProfile Q m (st.real v) (w.real v) (l.real v) (r.real v) := by
  let a := times (C (m:ℚ)) st
  have ha : a.real v = (m:ℝ)*st.real v := by simp [a,times,C,real,OpCode.value]
  have y0 (d : MathExpr) : 0 ≤ (anchorExpr a w d).real v := by
    rw [anchor_real,ha]
    exact (by positivity : 0 ≤ (m:ℝ)*st.real v+w.real v/2).trans (le_max_left _ _)
  have addEval (x y : MathExpr) : (plus x y).real v = x.real v+y.real v := rfl
  have mulEval (x y : MathExpr) : (times x y).real v = x.real v*y.real v := rfl
  have divEval (x y : MathExpr) : (divide x y).real v = x.real v/y.real v := by
    simp [divide,times,real,OpCode.value,div_eq_mul_inv]
  have sqrtEval (x : MathExpr) : (sqrt' x).real v = Real.sqrt (x.real v) := rfl
  have ray (d : MathExpr) :
      (rayExpr q d a w (anchorExpr a w d)).real v =
        rayCore (logBP Q (anchorY ((m:ℝ)*st.real v) (w.real v) (d.real v)))
          (d.real v) ((m:ℝ)*st.real v) (w.real v) (anchorY ((m:ℝ)*st.real v) (w.real v) (d.real v)) := by
    rw [rayExpr_real v q d a w _ Q hq (y0 d),anchor_real,ha]
  have hj : (jExpr q (C 0)).real v = logBP Q 0 := by
    simpa [C,real] using jExpr_real v q (C 0) Q hq (by simp [C,real])
  dsimp only [a] at ray
  unfold profileExpr boxProfile boxTopAt boxGammaTop
  rw [core_normalized]
  simp only [divEval,addEval,mulEval,sqrtEval,size_real,ray,coeff_real,hj,slow_real v l lzero hzl,
    slow_real v r rzero hzr,angle_real,slow_eq hl,slow_eq hr]
  <;> norm_num [C,real]

end GoldbachEnergy.MathExpr
end

-- ProfileEnvelope
noncomputable section
open Real Finset TernaryGoldbach.Explicit

namespace GoldbachEnergy.Profile
private theorem dn_le_bp0 (d : ℕ) [NeZero d] : DN d ≤ Real.log (BP d 0/0.355) := by
  have h0 : (0:ℝ)<d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  unfold DN
  apply Real.log_le_log (by positivity)
  unfold BP; rw [show (10:ℝ)=(10:ℕ) by norm_num,Real.rpow_natCast]
  norm_num only [abs_zero,zero_add]
  have hh : (512:ℝ) ≤ 1400*22*(1.25*11)^10 := by norm_num
  have hv := mul_le_mul_of_nonneg_right hh (show (0:ℝ) ≤ (d:ℝ)^9*(d+1) by positivity)
  apply div_le_div_of_nonneg_right _ (by norm_num); linarith only [hv]

def charBound (N δ G : ℝ) :=
  let L := Real.log N
  Real.sqrt N*G+33*L^2+205*L+500*L*‖twistRate δ‖+7

theorem character {q d : ℕ} [NeZero d] (hd : d≤q) {D N δ : ℝ}
    (hn : 1≤N) (hL : 44≤Real.log N) (hD : D≤11*Real.log N)
    (g : ZeroTiling) (G : ℝ) (hg : gammaBudget d (twistRate δ) g ≤ G)
    (hprod : 4*(q:ℝ)*(|8+‖twistRate δ‖|+22) ≤ N) :
    charBudget d D N δ g (tailTiling 1) ≤ charBound N δ G := by
  let L := Real.log N
  let z := twistRate δ
  have hl : 44≤L := hL
  have hl0 : 0<L := by linarith
  have hN : 0<N := lt_of_lt_of_le zero_lt_one hn
  have hz0 : 1≤‖z‖ := (twist_norm_bounds δ).1
  have hq0 : 0<q := lt_of_lt_of_le (Nat.pos_of_ne_zero (NeZero.ne d)) hd
  have hq : (1:ℝ)≤q := by exact_mod_cast hq0
  have hprod' : 4*(q:ℝ)*(8+‖z‖+22)≤N := by simpa [z,abs_of_nonneg (by positivity : 0≤8+‖twistRate δ‖)] using hprod
  have hzp : 0<‖z‖ := by linarith
  have hzN : ‖z‖≤N := by nlinarith only [hprod',mul_le_mul_of_nonneg_right hq hzp.le,hq,hzp]
  have hbp := product_log_BP hd hN hprod
  have hbp0 : Real.log (BP d 0/0.355) ≤ 11*L := (log_BP_mono d (c:=0) (c':=8+‖z‖) (by simp)).trans hbp
  have hbp1 : Real.log (BP d (8+‖(1:ℂ)‖)/0.355) ≤ 11*L := by
    apply (log_BP_mono d (c':=8+‖z‖) _).trans hbp
    rw [norm_one,abs_of_nonneg (by norm_num),abs_of_nonneg (by positivity)]; linarith
  apply character_envelope hn (by linarith) hD hzN hbp0
  · exact hg
  · have hh := gamma_of_log_bounds (q:=d) (L:=2*L) (by positivity) (1:ℂ) (by simp) (by simp; linarith [Real.pi_gt_three]) (by linarith only [hbp1,hl]) (by linarith only [hbp1,hl])
    simp only [norm_one,Real.sqrt_one,mul_one] at hh
    linarith only [hh,hL]

theorem conductor {N δ : ℝ} (hn : 1≤N) (hL : 44≤Real.log N) (q : ℕ) (hq : 0<q)
    (g : ZeroTiling) (G : ℝ) (hg : ∀ (d : ℕ) [NeZero d], d≤q → gammaBudget d (twistRate δ) g ≤ G)
    (hp : 4*(q:ℝ)*(|8+‖twistRate δ‖|+22) ≤ N) :
    conductorBudget q N δ g (tailTiling 1) ≤ charBound N δ G := by
  unfold conductorBudget; apply max_le
  · exact character (d:=1) hq hn hL (by linarith) g G (hg 1 hq) hp
  · apply sup'_le; intro d hd
    have hpos : 0<d := by rcases mem_insert.mp hd with h|h; omega; exact Nat.pos_of_mem_divisors h
    have he : d≤q := by rcases mem_insert.mp hd with h|h; omega; exact Nat.le_of_dvd hq (Nat.mem_divisors.mp h).1
    letI : NeZero d := ⟨hpos.ne'⟩
    apply character he hn hL _ g G (hg d he) hp
    apply (dn_le_bp0 d).trans
    exact (log_BP_mono d (c:=0) (c':=8+‖twistRate δ‖) (by simp)).trans (product_log_BP he (by linarith) hp)

theorem twist {N δ : ℝ} (hn : 1≤N) (hl : 44≤Real.log N) (q : ℕ) (hq : 0<q)
    (hp : 4*(q:ℝ)*(|8+‖twistRate δ‖|+22) ≤ N)
    (g : ZeroTiling) (G : ℝ) (hg : ∀ (d : ℕ) [NeZero d], d≤q → gammaBudget d (twistRate δ) g ≤ G) :
    twistedBudget N q δ g (tailTiling 1) ≤ Real.sqrt q*(Real.sqrt N*G+57*(Real.log N)^2+3150*(Real.log N)*|δ|) := by
  let L := Real.log N
  have hL : 44≤L := hl
  have h0 : 0<L := by linarith
  have hq1 : (1:ℝ)≤q := by exact_mod_cast hq
  have hq' : (0:ℝ)<q := by linarith
  have hqN : (q:ℝ)≤N := by nlinarith only [hp,mul_nonneg hq'.le (abs_nonneg (8+‖twistRate δ‖)),hq1]
  have hs : 1 ≤ Real.sqrt q := by simpa using Real.sqrt_le_sqrt hq1
  have hh2 : 1/2≤Real.log 2 := by
    have h := lower_log_certificate 0 (1/2) 2 (by norm_num) (by norm_num) (by norm_num [expPoly]); simpa using h
  let D := Real.log q/Real.log 2*(1+L)
  have hD : D ≤ 3*L^2 := by
    have hh : Real.log q/Real.log 2 ≤ 2*L := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith only [show Real.log q≤L from Real.log_le_log hq' hqN,mul_le_mul_of_nonneg_left hh2 h0.le]
    have hv := mul_le_mul_of_nonneg_right hh (by linarith : 0≤1+L)
    dsimp [D]; nlinarith only [hv,mul_le_mul_of_nonneg_right hL h0.le]
  have h1 := conductor hn hl q hq g G hg hp
  have hz := mul_le_mul_of_nonneg_left (twist_norm_bounds δ).2 h0.le
  let Y := Real.sqrt N*(G)+57*L^2+3150*L*|δ|
  have hc : charBound N δ G+2*(3*L^2) ≤ Y := by
    change Real.sqrt N*(G)+33*L^2+205*L+500*L*‖twistRate δ‖+7+2*(3*L^2) ≤ _
    dsimp only [Y]
    nlinarith only [hz,mul_le_mul_of_nonneg_right hL h0.le,hL,abs_nonneg δ,mul_nonneg h0.le (abs_nonneg δ)]
  have hsD := mul_le_mul_of_nonneg_right hs (show 0≤3*L^2 by positivity)
  have hsum := mul_le_mul_of_nonneg_left (add_le_add h1 hD) (Real.sqrt_nonneg q)
  have hh := mul_le_mul_of_nonneg_left hc (Real.sqrt_nonneg q)
  change D+Real.sqrt q*(conductorBudget q N δ g (tailTiling 1)+D) ≤ Real.sqrt q*Y
  linarith only [hD,hsD,hsum,hh]

end GoldbachEnergy.Profile
end

-- ProfileFormula
noncomputable section
open Real
namespace GoldbachEnergy
open MathExpr

noncomputable def profilePrice (a b c q₀ : ℝ) (Q m : ℕ) (h W l r : ℝ) :=
  let initial := min (c*a^3) (Real.sqrt Q*a)/Real.exp (a/2)
  let factor := if l=0 then initial else min initial (1/(c*a*Real.sqrt l))
  min 0.096 (b*Real.sqrt (2/q₀)/twistSize l)+0.003+factor*boxProfile Q m h W l r

def profilePriceExpr (m : Nat) (lz : Bool) : MathExpr :=
  let a := MathExpr.varRef 0
  let b := MathExpr.varRef 1
  let c := MathExpr.varRef 2
  let q₀ := MathExpr.varRef 3
  let q := MathExpr.varRef 4
  let l := MathExpr.varRef 7
  let k := divide (minimum (times c (times (times a a) a)) (times (sqrt' q) a)) (exp' (divide a (C 2)))
  let f := if lz then k else minimum k (divide (C 1) (times (times c a) (sqrt' l)))
  let p := minimum (C (96/1000)) (divide (times b (sqrt' (divide (C 2) q₀))) (sizeExpr l))
  plus (plus p (C (3/1000))) (times f (profileExpr m q (.varRef 5) (.varRef 6) l (.varRef 8) lz false))

theorem profilePriceExpr_real (v : ℕ → ℝ) (m Q : ℕ) (lz : Bool) (hq : v 4=Q)
    (hl : 0≤v 7) (hr : 0<v 8) (hh : 0≤ v 5) (hw : 0≤v 6) (hz : lz=true ↔ v 7=0) :
    (profilePriceExpr m lz).real v = profilePrice (v 0) (v 1) (v 2) (v 3) Q m (v 5) (v 6) (v 7) (v 8) := by
  have hp := profileExpr_real v m Q (.varRef 4) (.varRef 5) (.varRef 6) (.varRef 7) (.varRef 8)
    lz false hq hl hr.le hh hw hz (by simp [MathExpr.real,hr.ne'])
  have c96 : (96:ℝ)*1000⁻¹=0.096 := by norm_num
  have c3 : (3:ℝ)*1000⁻¹=0.003 := by norm_num
  cases lz
  · have hn : v 7 ≠ 0 := by simpa using hz.symm
    simp only [profilePriceExpr, profilePrice, Bool.false_eq_true, if_false, if_neg hn, plus, minimum,
      divide, times, sqrt', exp', size_real, hp, C, MathExpr.real, OpCode.value, hq, div_eq_mul_inv]
    <;> norm_num [pow_succ, div_eq_mul_inv, c96, c3]
  · have he : v 7 = 0 := hz.mp rfl
    simp only [profilePriceExpr, profilePrice, if_true, if_pos he, plus, minimum,
      divide, times, sqrt', exp', size_real, hp, C, MathExpr.real, OpCode.value, hq, div_eq_mul_inv]
    <;> norm_num [pow_succ, div_eq_mul_inv, c96, c3]

end GoldbachEnergy
end

-- ProfilePositive
noncomputable section
open Real Finset TernaryGoldbach.Explicit

namespace GoldbachEnergy

theorem top_nonneg_on_box (Q m : ℕ) [NeZero Q] {h W l r : ℝ} (hh : 0 ≤ h) (h9 : m*h ≤ 9)
    (hw : 0 < W ∧ W ≤ 18) (hl : 0 ≤ l) (hr : 0 ≤ r) : 0 ≤ boxTopAt Q m h W l r := by
  have hA : 0 ≤ (m:ℝ)*h := by positivity
  have hstep := disk_nonneg (by linarith : (0:ℝ) ≤ W/2) (by linarith only [hw.2] : W/2 ≤ 9)
  have hRay (d : ℝ) (hd : 0 < d) : 0 ≤ rayCore (logBP Q (anchorY (m*h) W d)) d (m*h) W (anchorY (m*h) W d) := by
    let y := anchorY (m*h) W d
    have hy : 0 ≤ y := (by linarith [hw.1] : 0 ≤ (m:ℝ)*h+W/2).trans (le_max_left _ _)
    have hj := logBP_nonneg Q y
    have he : 0 ≤ (1-Real.exp (-(d*W)))⁻¹ := inv_nonneg.mpr
      (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hd.le hw.1.le))))
    change 0 ≤ rayCore (logBP Q y) d (m*h) W y
    unfold rayCore
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le) hstep) he)
      (add_nonneg hj (mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg (by norm_num) hw.1.le) hy) (Real.exp_pos _).le) he))
  have hc : 0 ≤ coreSum Q m h (twistAngle l) (twistAngle r) := by
    apply sum_nonneg; intro j hj
    have hi : ((j+1:ℕ):ℝ) ≤ m := by exact_mod_cast mem_range.mp hj
    have hrad := (mul_le_mul_of_nonneg_right hi hh).trans h9
    have hd := disk_nonneg (by positivity) hrad
    apply mul_nonneg (le_max_right _ _)
    unfold centerCount; rw [div_eq_mul_inv]
    exact mul_nonneg (logBP_nonneg Q 0) hd
  have hs : 0 < slowAngle r := by rw [slow_eq hr]; exact sub_pos.mpr (Real.arctan_lt_pi_div_two _)
  have ha : 0 ≤ twistAngle l := Real.arctan_nonneg.mpr (by positivity)
  exact add_nonneg (add_nonneg hc (hRay _ hs)) (hRay _ (by linarith [Real.pi_pos] : 0 < π/2+twistAngle l))

end GoldbachEnergy
end

-- RectPrincipal
noncomputable section
open Real

namespace GoldbachEnergy

theorem inv_totient_box {q : ℕ} (hq : 0 < q) {q₀ : ℝ} (h₀ : 0 < q₀) (hq₀ : q₀ ≤ q) :
    (q.totient:ℝ)⁻¹ ≤ Real.sqrt (2/q₀) := by
  have hp : 0 < (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have hq' : (q:ℝ) ≤ 2*(q.totient:ℝ)^2 := by exact_mod_cast totient_square_bound q
  apply Real.le_sqrt_of_sq_le
  rw [inv_pow,inv_eq_one_div,div_le_div_iff₀ (by positivity) h₀]
  linarith

theorem principal_on_box {N δ B c U q₀ : ℝ} {q : ℕ} (hq : 0 < q)
    (hn : 1 < N) (hB : Real.log N ≤ B) (hc : minorConstant N ≤ c)
    (hU : 0 < U) (hu : U ≤ ‖twistRate δ‖) (h₀ : 0 < q₀) (hq₀ : q₀ ≤ q) :
    Real.log N / N * minorPrincipalBudget N q δ ≤ min c (B*Real.sqrt (2/q₀)/U) := by
  have hN : 0<N := by linarith
  have hL := Real.log_pos hn
  have hB0 := hL.le.trans hB
  have ht := inv_totient_box hq h₀ hq₀
  have hp : 0 < (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have hz := lt_of_lt_of_le hU hu
  have hk : 0 ≤ Real.log N/N := by positivity
  apply le_min
  · apply (mul_le_mul_of_nonneg_left (min_le_left _ _) hk).trans
    calc _ = minorConstant N := by field_simp
         _ ≤ _ := hc
  · apply (mul_le_mul_of_nonneg_left (min_le_right _ _) hk).trans
    calc _ = Real.log N*(q.totient:ℝ)⁻¹/‖twistRate δ‖ := by field_simp
         _ ≤ _ := by gcongr

end GoldbachEnergy
end

-- ProfileTail
noncomputable section
open Real TernaryGoldbach.Explicit

namespace GoldbachEnergy.Profile

theorem product_limit {N δ : ℝ} {q : ℕ} (hn : 2*10^19 ≤ N) (hl : 44 ≤ Real.log N)
    (hu : Real.log N ≤ 56) (hq : 0 < q) (ho : (q:ℝ) ≤ minorOrder N)
    (hd : |δ| ≤ N/(minorOrder N*q)) :
    4*(q:ℝ)*(|8+‖twistRate δ‖|+22) ≤ 3000000000000000 := by
  let L := Real.log N
  have hL : 44 ≤ L := hl
  have hN : 0 < N := by linarith
  have hh := Real.exp_le_exp.mpr hu
  rw [Real.exp_log hN,show (56:ℝ)=(56:ℕ)*(1:ℝ) by norm_num,Real.exp_nat_mul] at hh
  have hhigh : N ≤ 21*10^23 := hh.trans ((pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le 56).trans (by norm_num))
  have hq0 : (0:ℝ) < q := by exact_mod_cast hq
  have lo := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 44) hL 4
  have hi := pow_le_pow_left₀ (show 0 ≤ L by linarith) hu 4
  have hlog : 0 < Real.log N := by linarith only [hl]
  have ord0 : 0 < minorOrder N := by unfold minorOrder; split <;> positivity
  have hprod := (le_div_iff₀ (mul_pos ord0 hq0)).mp hd
  have pos := mul_nonneg hq0.le (abs_nonneg δ)
  have qmax : (q:ℝ) ≤ 50000000000 := by
    unfold minorOrder at ho; split at ho <;> dsimp [L] at hi <;> nlinarith only [hi,ho]
  have prod : (q:ℝ)* |δ| ≤ 116000000000000 := by
    unfold minorOrder at hprod
    split at hprod
    · rename_i hs
      dsimp [L] at lo
      nlinarith only [hs,hprod,mul_le_mul_of_nonneg_right lo pos]
    · dsimp [L] at lo
      nlinarith only [hhigh,hprod,mul_le_mul_of_nonneg_right lo pos]
  rw [abs_of_nonneg (by positivity : 0 ≤ 8+‖twistRate δ‖)]
  nlinarith only [qmax,prod,mul_le_mul_of_nonneg_left (twist_norm_bounds δ).2 hq0.le]

theorem tail_profile {N δ : ℝ} {d q : ℕ} [NeZero d] (hdq : d ≤ q)
    (hn : 2*10^19 ≤ N) (hl : 44 ≤ Real.log N) (hu : Real.log N ≤ 56)
    (hq : 0 < q) (ho : (q:ℝ) ≤ minorOrder N) (hd : |δ| ≤ N/(minorOrder N*q)) (hδ : 262144 ≤ |δ|) :
    gammaBudget d (twistRate δ) (tailTiling (twistRate δ)) ≤ 409*Real.sqrt |δ| := by
  have hp := product_limit hn hl hu hq ho hd
  have he : (2.7:ℝ)^36 ≤ Real.exp 36 := by
    rw [show (36:ℝ)=(36:ℕ)*(1:ℝ) by norm_num,Real.exp_nat_mul]
    apply pow_le_pow_left₀ (by norm_num); linarith only [Real.exp_one_gt_d9]
  have lb : Real.log (3000000000000000:ℝ) ≤ 36 := (Real.log_le_iff_le_exp (by norm_num)).mpr
    ((show (3000000000000000:ℝ) ≤ 2.7^36 by norm_num).trans he)
  have hb := product_log_BP hdq (by norm_num) hp
  have h := gamma_of_log_bounds (q:=d) (L:=37) (by norm_num) (twistRate δ) (twist_norm_bounds δ).1 (inverse_norm_le_gap δ)
    (by linarith only [hb,lb]) (by linarith only [hb,lb])
  have hs : 512 ≤ Real.sqrt |δ| := Real.le_sqrt_of_sq_le (by linarith only [hδ])
  linarith only [h,hs,sqrt_twist_bound δ]

end GoldbachEnergy.Profile
end

-- ProfileTransfer
noncomputable section
open Real

namespace GoldbachEnergy.Profile

theorem of_normalized {N δ c G P V : ℝ} {q : ℕ} (g : ZeroTiling)
    (hn : 2*10^19 ≤ N) (hl : 44 ≤ Real.log N) (hu : Real.log N ≤ 56)
    (hc : 30 ≤ c) (hc' : c ≤ 70) (order : minorOrder N=c^2*(Real.log N)^4)
    (hq : 0 < q) (ho : (q:ℝ) ≤ minorOrder N) (hd : |δ| ≤ N/(minorOrder N*q))
    (hg : ∀ (d : ℕ) [NeZero d], d ≤ q → gammaBudget d (twistRate δ) g ≤ G)
    (hp : Real.log N/N*minorPrincipalBudget N q δ ≤ P)
    (hV : (Real.sqrt q*Real.log N/Real.sqrt N)*G ≤ V) (total : P+0.003+V ≤ 0.315) :
    ∃ g u : ZeroTiling, twistedBudget N q δ g u+minorPrincipalBudget N q δ ≤ 0.315*N/Real.log N := by
  let L := Real.log N
  let R := Real.sqrt N
  let t := Real.sqrt q
  have hN : 0 < N := by linarith
  have hl' : 0 < L := by dsimp [L]; linarith
  have hr : 0 < R := Real.sqrt_pos.mpr hN
  have hs : R^2=N := Real.sq_sqrt hN.le
  have ht1 : 1 ≤ t := by simpa [t] using Real.sqrt_le_sqrt (show (1:ℝ) ≤ q by exact_mod_cast hq)
  have geo := geometry hN hl hc hc' order hq ho hd
  have hrem := remainder hn hl hu ht1 (abs_nonneg δ)
    (geo.1.trans (mul_le_mul_of_nonneg_right hc' (sq_nonneg _))) geo.2.2
  have hprod := (product_limit hn hl hu hq ho hd).trans (show (3000000000000000:ℝ) ≤ N by linarith only [hn])
  have twistB := twist (by linarith only [hn]) hl q hq hprod g G hg
  have hmain : t*R*G*L ≤ V*N := by
    calc _ = (t*L/R*G)*R^2 := by field_simp <;> ring
         _ ≤ V*R^2 := mul_le_mul_of_nonneg_right hV (sq_nonneg _)
         _ = _ := by rw [hs]
  have hprincipal : L*minorPrincipalBudget N q δ ≤ P*N := by
    apply (div_le_iff₀ hN).mp
    simpa only [div_mul_eq_mul_div] using hp
  refine ⟨g,tailTiling 1,?_⟩
  rw [le_div_iff₀ hl']
  nlinarith only [mul_le_mul_of_nonneg_right twistB hl'.le,hrem,hmain,hprincipal,mul_le_mul_of_nonneg_right total hN.le]

theorem on_interval {N δ a b c q₀ h W l r : ℝ} {q Q m : ℕ}
    (hn : 2*10^19 ≤ N) (hl : 44 ≤ Real.log N) (hu : Real.log N ≤ 56)
    (ha : 6 ≤ a) (haL : a ≤ Real.log N) (hb : Real.log N ≤ b)
    (hc : 30 ≤ c) (hc' : c ≤ 70) (order : minorOrder N=c^2*(Real.log N)^4)
    (hq : 0 < q) (ho : (q:ℝ) ≤ minorOrder N) (hd : |δ| ≤ N/(minorOrder N*q))
    (hq₀ : 0 < q₀ ∧ q₀ ≤ q) (hQ : q ≤ Q) (hδ : l ≤ |δ| ∧ |δ| ≤ r)
    (hlo : 0 ≤ l) (hm : 0 < m) (hh : 0 < h) (hmh : m*h ≤ 9) (hw : 0 < W ∧ W ≤ 18)
    (budget : profilePrice a b c q₀ Q m h W l r ≤ 0.315) :
    ∃ g u : ZeroTiling, twistedBudget N q δ g u+minorPrincipalBudget N q δ ≤ 0.315*N/Real.log N := by
  let z := twistRate δ
  let L := Real.log N
  let t := Real.sqrt q
  let G := boxProfile Q m h W l r
  have hN : 0 < N := by linarith
  have h0 : 0 < L := by dsimp [L]; linarith
  have hc0 : 0 < c := by linarith
  have ha0 : 0 < a := by linarith
  letI : NeZero Q := ⟨(hq.trans_le hQ).ne'⟩
  have hrl := hδ.1.trans hδ.2
  have top := top_nonneg_on_box Q m hh.le hmh hw hlo (hlo.trans hrl)
  have hG : 0 ≤ G := div_nonneg top (Real.sqrt_nonneg _)
  have hnz : ‖z‖=twistSize |δ| := twist_norm_exact δ
  have hθ : |z.arg|=twistAngle |δ| := twist_angle_exact δ
  have hz : twistSize l ≤ ‖z‖ := hnz ▸ twistSize_mono hlo hδ.1
  obtain ⟨g,hg⟩ := choose_box_tiling hm hh hmh hw hlo hrl
    (hθ ▸ twistAngle_mono hδ.1) (hθ ▸ twistAngle_mono hδ.2) hz top
  have pc : minorConstant N ≤ 0.096 := by unfold minorConstant; split <;> norm_num
  have hp := principal_on_box (q:=q) (δ:=δ) hq (by linarith only [hn]) hb pc (twistSize_pos l) hz hq₀.1 hq₀.2
  have geo := geometry hN hl hc hc' order hq ho hd
  let k := min (c*a^3) (Real.sqrt Q*a)/Real.exp (a/2)
  let f := if l=0 then k else min k (1/(c*a*Real.sqrt l))
  have hhead : t*L/Real.sqrt N ≤ k := head_factor hN rfl ha haL hc0 geo.1 (Real.sqrt_le_sqrt (by exact_mod_cast hQ))
  have hmult : t*L/Real.sqrt N ≤ f := by
    dsimp only [f]; split
    · exact hhead
    · rename_i he
      have hsmall := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hδ.1) (Real.sqrt_nonneg (q:ℝ))
      have rad := (mul_le_mul_of_nonneg_right hsmall (show 0 ≤ c*L^2 by positivity)).trans geo.2.1
      exact le_min hhead ((profile_multiplier hN rfl ha haL hc0 (Real.sqrt_nonneg _) (Real.sqrt_pos.mpr (lt_of_le_of_ne hlo (Ne.symm he))) geo.1 rad).trans (min_le_right _ _))
  exact of_normalized g hn hl hu hc hc' order hq ho hd (fun d _ h => hg d (h.trans hQ))
    hp (mul_le_mul_of_nonneg_right hmult hG) budget

end GoldbachEnergy.Profile
end

-- ProfileLargeTwist
noncomputable section
open Real

namespace GoldbachEnergy.Profile

theorem beyond_intervals {N δ c : ℝ} {q : ℕ}
    (hn : 2*10^19 ≤ N) (hl : 44 ≤ Real.log N) (hu : Real.log N ≤ 56)
    (hc : 30 ≤ c) (hc' : c ≤ 70) (order : minorOrder N=c^2*(Real.log N)^4)
    (hq : 0 < q) (ho : (q:ℝ) ≤ minorOrder N) (hd : |δ| ≤ N/(minorOrder N*q)) (hδ : 262144 ≤ |δ|) :
    ∃ g u : ZeroTiling, twistedBudget N q δ g u+minorPrincipalBudget N q δ ≤ 0.315*N/Real.log N := by
  let t := Real.sqrt q
  let s := Real.sqrt |δ|
  let L := Real.log N
  let R := Real.sqrt N
  have hN : 0 < N := by linarith
  have hr : 0 < R := Real.sqrt_pos.mpr hN
  have h0 : 0 < L := by dsimp [L]; linarith
  have hL : 44 ≤ L := hl
  have geo := geometry hN hl hc hc' order hq ho hd
  have hts : 0 ≤ t*s*L := mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) h0.le
  have coef := mul_le_mul hc hL (by norm_num : (0:ℝ) ≤ 44) (show 0 ≤ c by linarith)
  have coef' : 409 ≤ 0.31*(c*L) := by linarith only [coef]
  have hv : t*L/R*(409*s) ≤ 0.31 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hr]
    linarith only [mul_le_mul_of_nonneg_right coef' hts,mul_le_mul_of_nonneg_left geo.2.1 (by norm_num : (0:ℝ) ≤ 0.31)]
  have normlb : 100000 ≤ ‖twistRate δ‖ := by
    rw [twist_norm_exact]
    apply Real.le_sqrt_of_sq_le
    have hpi := mul_le_mul_of_nonneg_right Real.pi_gt_three.le (abs_nonneg δ)
    have h : (100000:ℝ) ≤ 2*π* |δ| := by linarith only [hpi,hδ]
    linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100000) h 2]
  have pc : minorConstant N ≤ 0.096 := by unfold minorConstant; split <;> norm_num
  have h1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  have pp := principal_on_box (q:=q) (δ:=δ) hq (by linarith only [hn]) hu pc
    (by norm_num : (0:ℝ) < 100000) normlb (by norm_num : (0:ℝ) < 1) h1
  have hp : L/N*minorPrincipalBudget N q δ ≤ 0.001 := by
    apply pp.trans ((min_le_right _ _).trans ?_)
    have hs : Real.sqrt (2/1:ℝ) ≤ 1.5 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
    linarith only [hs]
  exact of_normalized (tailTiling (twistRate δ)) hn hl hu hc hc' order hq ho hd
    (fun d _ h => tail_profile h hn hl hu hq ho hd hδ) hp hv (by norm_num)

end GoldbachEnergy.Profile
end

-- ProfileNumbers
noncomputable section
namespace GoldbachEnergy.Profile

def Piece.Price (a b c q₀ : ℝ) (Q : ℕ) (p : Piece) :=
  profilePrice a b c q₀ Q p.cells ((p.radius:ℝ)/p.cells) p.width (point p.low) (point p.high) ≤ 0.315

def PriceRows (a b c q₀ : ℝ) (Q : ℕ) (ps : List Piece) :=
  ∀ p ∈ ps, p.Price a b c q₀ Q

def Between (P : Piece → Prop) (ps : List Piece) (lo hi : Nat) : Prop :=
  ∀ i : Nat, lo ≤ i → i < hi → P ps[i]!

theorem Between.one {P : Piece → Prop} {ps : List Piece} {i : Nat} (h : P ps[i]!) :
    Between P ps i (i+1) := by
  intro j l u; have e : j=i := by omega
  subst j; exact h

theorem Between.join {P : Piece → Prop} {ps : List Piece} {a b c : Nat}
    (l : Between P ps a b) (r : Between P ps b c) : Between P ps a c := by
  intro i lo hi
  by_cases h : i < b
  · exact l i lo h
  · exact r i (Nat.le_of_not_lt h) hi

theorem Between.all {a b c q₀ : ℝ} {Q : Nat} {ps : List Piece} {n : Nat}
    (size : ps.length=n) (h : Between (Piece.Price a b c q₀ Q) ps 0 n) : PriceRows a b c q₀ Q ps := by
  intro p hp
  obtain ⟨i,hi,eq⟩ := List.getElem_of_mem hp
  have v := h i (Nat.zero_le _) (by omega)
  rwa [getElem!_pos ps i hi,eq] at v

end GoldbachEnergy.Profile
end

-- ProfileRoute
noncomputable section
open Real

namespace GoldbachEnergy.Profile

private theorem minor_in_band {N δ a b c q₀ : ℝ} {Q q : ℕ} {ps : List Piece}
    (hn : 2*10^19 ≤ N) (hl : 44 ≤ Real.log N) (hu : Real.log N ≤ 56)
    (ha : 6 ≤ a) (haL : a ≤ Real.log N) (hb : Real.log N ≤ b)
    (hc : 30 ≤ c) (hc' : c ≤ 70) (order : minorOrder N=c^2*(Real.log N)^4)
    (hq : 0 < q) (ho : (q:ℝ) ≤ minorOrder N) (hd : |δ| ≤ N/(minorOrder N*q))
    (hq₀ : 0 < q₀ ∧ q₀ ≤ q) (hQ : q ≤ Q) (ok : chain 1125899906842624 0 ps=true)
    (rows : PriceRows a b c q₀ Q ps) :
    ∃ g u : ZeroTiling, twistedBudget N q δ g u+minorPrincipalBudget N q δ ≤ 0.315*N/Real.log N := by
  by_cases outside : 262144 ≤ |δ|
  · exact beyond_intervals hn hl hu hc hc' order hq ho hd outside
  obtain ⟨p,hp,pl,pr,rad,rad9,w,w18,m⟩ := covered ok (by decide)
    (show point 0 ≤ |δ| by simpa [point] using abs_nonneg δ)
    (show |δ| ≤ point 1125899906842624 by norm_num [point]; exact le_of_not_ge outside)
  have hm : 0 < (p.cells:ℝ) := by exact_mod_cast m
  have hh : 0 < (p.radius:ℝ)/p.cells := div_pos (by exact_mod_cast rad) hm
  have h9 : (p.cells:ℝ)*((p.radius:ℝ)/p.cells) ≤ 9 := by
    rw [show (p.cells:ℝ)*((p.radius:ℝ)/p.cells)=(p.radius:ℝ) by field_simp]; exact_mod_cast rad9
  exact on_interval hn hl hu ha haL hb hc hc' order hq ho hd hq₀ hQ ⟨pl,pr⟩
    (by unfold point; positivity) m hh h9 ⟨by exact_mod_cast w,by exact_mod_cast w18⟩ (rows p hp)

theorem bounded_minor
    (v0 : PriceRows 44.44 46.052 30 1 100000000 pieces0)
    (v1 : PriceRows 44.44 46.052 30 100000000 4047962620 pieces1)
    (v2 : PriceRows 46.05 56 70 1 100000000 pieces2)
    (v3 : PriceRows 46.05 56 70 100000000 48189030400 pieces3)
    {N : ℝ} (hn : 2*10^19 ≤ N) (hu : Real.log N ≤ 56) : MinorBudgetAt N := by
  have hN : 0 < N := by linarith
  have hl := GoldbachEnergy.log_floor_two_e19 hn
  have h44 : 44 ≤ Real.log N := by linarith
  intro q hq ho δ hd
  have h1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  by_cases h : N < 10^20
  · have o : minorOrder N=30^2*(Real.log N)^4 := by
      rw [minorOrder, if_pos h] <;> norm_num
    have low : 44.44 ≤ Real.log N := by linarith
    have high := (Real.log_le_log hN h.le).trans GoldbachEnergy.split_log_bounds.2
    by_cases hq' : q ≤ 100000000
    · exact minor_in_band hn h44 hu (by norm_num) low high (by norm_num) (by norm_num) o hq ho hd
        ⟨by norm_num,h1⟩ hq' chained0 v0
    · have upper : q ≤ 4047962620 := by
        rw [o] at ho
        have h' := pow_le_pow_left₀ (show 0 ≤ Real.log N by linarith) high 4
        exact_mod_cast (show (q:ℝ) ≤ 4047962620 by linarith only [ho,h'])
      exact minor_in_band hn h44 hu (by norm_num) low high (by norm_num) (by norm_num) o hq ho hd
        ⟨by norm_num,by exact_mod_cast (Nat.le_of_not_ge hq')⟩ upper chained1 v1
  · have o : minorOrder N=70^2*(Real.log N)^4 := by
      rw [minorOrder, if_neg h] <;> norm_num
    have low' := GoldbachEnergy.split_log_bounds.1.trans (Real.log_le_log (by norm_num) (le_of_not_gt h))
    have low : 46.05 ≤ Real.log N := by linarith
    by_cases hq' : q ≤ 100000000
    · exact minor_in_band hn h44 hu (by norm_num) low hu (by norm_num) (by norm_num) o hq ho hd
        ⟨by norm_num,h1⟩ hq' chained2 v2
    · have upper : q ≤ 48189030400 := by
        rw [o] at ho
        have h' := pow_le_pow_left₀ (show 0 ≤ Real.log N by linarith) hu 4
        exact_mod_cast (show (q:ℝ) ≤ 48189030400 by linarith only [ho,h'])
      exact minor_in_band hn h44 hu (by norm_num) low hu (by norm_num) (by norm_num) o hq ho hd
        ⟨by norm_num,by exact_mod_cast (Nat.le_of_not_ge hq')⟩ upper chained3 v3

end GoldbachEnergy.Profile
end

-- ProfileTape1positiveFormula
noncomputable section
open ScaledGrid GoldbachEnergy
namespace ProfileTape1positive
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 65536 in
theorem formula : expression tape.fetch 184 = profilePriceExpr 1 false := by decide +kernel

end ProfileTape1positive
end

-- ProfileTape1touchingFormula
noncomputable section
open ScaledGrid GoldbachEnergy
namespace ProfileTape1touching
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 65536 in
theorem formula : expression tape.fetch 178 = profilePriceExpr 1 true := by decide +kernel

end ProfileTape1touching
end

-- ProfileTape2positiveFormula
noncomputable section
open ScaledGrid GoldbachEnergy
namespace ProfileTape2positive
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 65536 in
theorem formula : expression tape.fetch 224 = profilePriceExpr 2 false := by decide +kernel

end ProfileTape2positive
end

-- ProfileTape2touchingFormula
noncomputable section
open ScaledGrid GoldbachEnergy
namespace ProfileTape2touching
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 65536 in
theorem formula : expression tape.fetch 215 = profilePriceExpr 2 true := by decide +kernel

end ProfileTape2touching
end

-- ProfileTape4positiveFormula
noncomputable section
open ScaledGrid GoldbachEnergy
namespace ProfileTape4positive
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 65536 in
theorem formula : expression tape.fetch 286 = profilePriceExpr 4 false := by decide +kernel

end ProfileTape4positive
end

-- ProfileTape8positiveFormula
noncomputable section
open ScaledGrid GoldbachEnergy
namespace ProfileTape8positive
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 65536 in
theorem formula : expression tape.fetch 410 = profilePriceExpr 8 false := by decide +kernel

end ProfileTape8positive
end

namespace FourPrime.Raw
set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
theorem ckBatch06x13 : RangeOK 146872991750 147913179142 :=
  checked dataBatch06x13 (by decide +kernel) (by decide) (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
theorem ckBatch06x14 : RangeOK 147913179142 148953366534 :=
  checked dataBatch06x14 (by decide +kernel) (by decide) (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
theorem ckBatch06x15 : RangeOK 148953366534 149993553926 :=
  checked dataBatch06x15 (by decide +kernel) (by decide) (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
theorem ckBatch06x16 : RangeOK 149993553926 151033741318 :=
  checked dataBatch06x16 (by decide +kernel) (by decide) (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
theorem ckBatch06x17 : RangeOK 151033741318 152073928710 :=
  checked dataBatch06x17 (by decide +kernel) (by decide) (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
theorem ckBatch06x18 : RangeOK 152073928710 153016598534 :=
  checked dataBatch06x18 (by decide +kernel) (by decide) (by decide +kernel)
end FourPrime.Raw
