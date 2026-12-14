import Conjectures.Goldbach.Ogp04BoxesMain.Refinement

noncomputable section
namespace B2.Polar
open Finset Real B3 GaussianChen
open scoped Classical

lemma cushion {u : ℝ} (h : exp 1000000 ≤ u) :
    1000000000000*log u ≤ u^(0.03:ℝ) := by
  have hu := (exp_pos _).trans_le h
  have h1 : log u ≤ 100*u^(0.01:ℝ) := by
    have he := Real.log_le_rpow_div hu.le (by norm_num : (0:ℝ)<0.01)
    rw [div_eq_mul_inv] at he
    norm_num at he ⊢
    linarith
  have h2 : 100000000000000 ≤ u^(0.02:ℝ) := by
    have hs : 100 ≤ u^(0.002:ℝ) := by
      rw [rpow_def_of_pos hu]
      linarith [lgR h,add_one_le_exp (log u*0.002)]
    have hh := pow_le_pow_left₀ (by norm_num) hs 10
    rw [← rpow_mul_natCast hu.le,show (0.002:ℝ)*(↑(10:ℕ):ℝ) = 0.02 by norm_num] at hh
    exact (by norm_num : (100000000000000:ℝ) ≤ 100^10).trans hh
  have h4 := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ u^(0.01:ℝ))
  rw [← rpow_add hu,show (0.02:ℝ)+0.01 = 0.03 by norm_num] at h4
  linarith only [h1,h4]

lemma final_price {X P : ℝ} (hx : 0 < X) (h : exp 1000000 ≤ log X) (hp : 0 < P)
    (hl : (log X)^(0.92:ℝ) ≤ log P) :
    ∃ m : ℕ, X ≤ P^m ∧
      fee m * (((log X)^10)^m)^2 ≤ exp ((log X)^(0.11:ℝ)) := by
  let u := log X
  have hu : 0 < u := (exp_pos _).trans_le h
  have h1 : 1 ≤ u := by unfold u; linarith [large h]
  have hd : 1000000 ≤ log u := lgR h
  have hd0 : 0 ≤ log u := by linarith
  have hp0 : 0 < log P := (show 0 < u^(0.92:ℝ) by positivity).trans_le hl
  let m := ⌈u^(0.08:ℝ)⌉₊
  have hm : 1 ≤ (m:ℝ) := (one_le_rpow h1 (by norm_num : (0:ℝ) ≤ 0.08)).trans (Nat.le_ceil _)
  have hm' : (m:ℝ) ≤ 2*u^(0.08:ℝ) := by
    have h2 : (m:ℝ) ≤ u^(0.08:ℝ)+1 := (Nat.ceil_lt_add_one (by positivity)).le
    linarith [one_le_rpow h1 (by norm_num : (0:ℝ) ≤ 0.08)]
  refine ⟨m,?_,?_⟩
  · rw [← log_le_log_iff hx (by positivity),log_pow]
    have hh := mul_le_mul (Nat.le_ceil (u^(0.08:ℝ))) hl (by positivity) (Nat.cast_nonneg _)
    rw [← rpow_add hu,show (0.08:ℝ)+0.92 = 1 by norm_num,rpow_one] at hh
    exact hh
  have hcost : log (10000000*((m:ℝ)+1)) ≤ 3*log u := by
    have h3 : u^(0.08:ℝ) ≤ u := by
      simpa using rpow_le_rpow_of_exponent_le h1 (by norm_num : (0.08:ℝ) ≤ 1)
    have h4 : 30000000 ≤ u^2 := by nlinarith [log_le_self hu.le]
    have h5 : 10000000*((m:ℝ)+1) ≤ u^3 := by
      rw [pow_succ]
      exact le_trans (by linarith) (mul_le_mul_of_nonneg_right h4 hu.le)
    exact (log_le_log (by positivity) h5).trans_eq (by rw [log_pow]; norm_num)
  change fee m * ((u^10)^m)^2 ≤ exp (u^(0.11:ℝ))
  unfold fee
  rw [← log_le_iff_le_exp (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_pow,log_pow]
  push_cast
  refine (add_le_add_left (mul_le_mul_of_nonneg_left hcost (by positivity :
    0 ≤ 1+3*(m:ℝ))) _).trans ?_
  have h6 : 1000000000000*log u ≤ u^(0.03:ℝ) := cushion h
  have h7 := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ u^(0.08:ℝ))
  rw [← rpow_add hu,show (0.08:ℝ)+0.03 = 0.11 by norm_num] at h7
  linarith only [h7,mul_le_mul_of_nonneg_right hm' hd0,mul_le_mul_of_nonneg_right hm hd0,hd0]

theorem ultra_count {X P : ℝ} (hx : 0 < X) (h : exp 1000000 ≤ log X)
    (hp : 1 ≤ P) (hl : (log X)^(0.92:ℝ) ≤ log P)
    {S : Finset G} (hs : primeSet S) (hS : ∀ p ∈ S, P ≤ N p ∧ N p ≤ 2*P)
    {a : G → ℂ} (ha : ∀ p ∈ S, ‖a p‖ ≤ 1)
    {n : ℕ} (hn : 0 < n) (hn' : 32*(n:ℝ)^2 ≤ X)
    {t : Finset G} (ht : t ⊆ rect n) (ht' : ∀ k ∈ t, P/(log X)^10 < ‖poly2 S a k‖) :
    (t.card:ℝ) ≤ exp ((log X)^(0.11:ℝ)) := by
  have hp0 : 0 < P := by linarith
  have hu := (exp_pos _).trans_le h
  have hsub : S ⊆ B3.ball (√(2*P)) := by
    intro p hpi
    have hh := (hS p hpi).2
    rw [N,normG] at hh
    exact B3.mem_ball.mpr (le_sqrt_of_sq_le hh)
  have h1 := card_ball (one_le_sqrt.mpr (by linarith : 1 ≤ 2*P))
  rw [sq_sqrt (by positivity : 0 ≤ 2*P)] at h1
  have hrec : ∑ p ∈ S, 1/N p ≤ 128 := by
    refine (sum_le_sum (s:=S) (fun p hpi => one_div_le_one_div_of_le hp0 (hS p hpi).1)).trans ?_
    rw [sum_const,nsmul_eq_mul,mul_one_div,div_le_iff₀ hp0]
    exact ((Nat.cast_le.mpr (card_le_card hsub)).trans h1).trans (by linarith)
  have hw (w : G) (hw : w ∈ ({1}:Finset G)) : shell 1 w := by
    rw [mem_singleton] at hw
    norm_num [shell,hw]
  obtain ⟨m,hm,hprice⟩ := final_price hx h hp0 hl
  have he := amp_bound m le_rfl hp hS hw ha (b:=fun _ => 1) (by intro w _; norm_num)
    hs hrec hn (by rw [one_mul]; exact hn'.trans hm) ht
  have hph (k : G) : phase2 1 k = 1 := by simp [phase2,arch,N,Zsqrtd.norm_one]
  have hpoly (k : G) : poly2 {1} (fun _ => 1) k = 1 := by simp [poly2,hph]
  simp only [hpoly,mul_one,one_mul,norm_pow] at he
  have hb : (t.card:ℝ)*((P/(log X)^10)^m)^2 ≤ (P^m)^2 * fee m := by
    rw [← nsmul_eq_mul,← sum_const]
    exact (sum_le_sum fun k hk => pow_le_pow_left₀ (by positivity)
      (pow_le_pow_left₀ (by positivity) (ht' k hk).le m) 2).trans he
  refine le_trans ?_ hprice
  rw [div_pow,div_pow] at hb
  field_simp at hb
  exact hb.trans_eq (mul_comm _ _)

end B2.Polar
end

noncomputable section
namespace B2.Polar
open Finset Real B3 GaussianChen
open scoped Classical

lemma high_density {L M w z A : ℝ} (hl : 1000 ≤ L) (hm : 1 ≤ M) (hz : 1 ≤ z)
    (hw : 1 ≤ log w) (hwz : log w ≤ log z) (hZ : log z ≤ M) (hw' : log z/log w ≤ L^61)
    (hA : |A - log (log z/log w)| ≤ 1) :
    exp (-A) + (z^2/exp (M*L^2))^(1/M)*exp (z^(1/M)*A) ≤ 4*(log w/log z) := by
  have h1 : 0 < log w := by linarith
  have h2 : 0 < log z := by linarith
  have h3 := div_pos h2 h1
  have hL : 0 < L := by linarith
  have hM : 0 < M := by linarith
  have hz0 : 0 < z := by linarith
  have h4 := log_le_log h3 hw'
  rw [log_pow] at h4
  push_cast at h4
  have ha : A ≤ 62*L := by linarith [(abs_le.mp hA).2,log_le_self hL.le]
  have hb : exp (-A) ≤ 3*(log w/log z) := by
    refine (exp_le_exp.mpr (show -A≤1 + -log (log z/log w) by linarith [(abs_le.mp hA).1])).trans ?_
    rw [exp_add, exp_neg, exp_log h3, inv_div]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.exp_one_lt_d9]) (by positivity)
  have ht : z^(1/M) ≤ 3 := by
    rw [rpow_def_of_pos hz0,← mul_div_assoc,mul_one]
    exact (exp_le_exp.mpr ((div_le_one hM).mpr hZ)).trans (by linarith [exp_one_lt_d9])
  have he := (mul_le_mul_of_nonneg_left ha (by positivity:0≤z^(1/M))).trans
    (mul_le_mul_of_nonneg_right ht (by positivity))
  have hc : (z^2/exp (M*L^2))^(1/M)*exp (z^(1/M)*A) ≤ log w/log z := by
    rw [rpow_def_of_pos (by positivity:0<z^2/exp (M*L^2)), ← exp_add,
      log_div (by positivity) (by positivity), log_pow, log_exp, Nat.cast_ofNat,
      ← le_log_iff_exp_le (div_pos h1 h2),← inv_div (log z) (log w), log_inv]
    have hu : (2*log z - M*L^2)*(1/M) ≤ 2-L^2 := by
      rw [← mul_div_assoc,mul_one,div_le_iff₀ hM]; linarith
    nlinarith only [he,h4,hu,hl,log_le_self hL.le]
  linarith only [hb,hc]

lemma high_sift {X L K M:ℝ} (hx:3≤X) (hl:1000≤L) (hm:1≤M) (h:M*L^3 ≤ log X)
    (hk:1≤K) {w z:ℕ} (hw:1≤log w) (hz:1≤(z:ℝ))
    (hwz:log w≤log z) (hZ:log z≤M) (hw':log z/log w≤L^61)
    (hA:|(∑ p∈gPrimeAnnulus w z, (1:ℝ)/gnorm p) - log (log z/log w)|≤1) :
    ((B3.rough (gPrimeAnnulus w z) (K*√X)).card:ℝ) ≤
      (4*Real.pi*K^2 + 1000*(K+1))*X*(log w/log z):=by
  have hL:0<L:=by linarith
  have hK:0<K:=by linarith
  have hX:0<X:=by linarith
  have hM:0<M:=by linarith
  let T:=⌊(K*√X)^2⌋₊
  have ht:(T:ℝ)≤(K*√X)^2:=Nat.floor_le (by positivity)
  have h1:0<log (z:ℝ):=by linarith
  have h2:0<log (w:ℝ):=by linarith
  have hp (p) (hp:p∈gPrimeAnnulus w z):IsPrimaryPrime p ∧ (gnorm p:ℝ)≤z:=by
    have hs:=mem_gPrimaryPrimes.mp (mem_filter.mp hp).1
    exact ⟨hs.1, by exact_mod_cast (hs.2.trans (Nat.sub_le _ _))⟩
  have hsub:B3.rough (gPrimeAnnulus w z) (K*√X) ⊆
      (gBall T).filter (fun x => ∀ p∈gPrimeAnnulus w z, ¬ p ∣ x):=by
    intro x hx'
    obtain ⟨ha,hb⟩:=mem_filter.mp hx'
    refine mem_filter.mpr ⟨mem_gBall.mpr (Nat.le_floor ?_), fun p hpi hpx => ?_⟩
    · rw [← Int.cast_natCast, gnorm_coe_int, B3.normG]
      exact pow_le_pow_left₀ (norm_nonneg _) (B3.mem_ball.mp ha) _
    · have hmem:p∈B3.hits (gPrimeAnnulus w z) x:=mem_filter.mpr ⟨hpi,hpx⟩
      simp [hb] at hmem
  refine (Nat.cast_le.mpr (card_le_card hsub)).trans ?_
  refine (B2S.disk T _ z (exp (M*L^2)) (1/M) hz (one_lt_exp_iff.mpr (by positivity))
    (by positivity) hp).trans ?_
  have hmain:=high_density hl hm hz hw hwz hZ hw' hA
  have hR:√(T:ℝ) + 1≤(K+1)*√X:=by
    have hb:=sqrt_le_sqrt ht
    rw [Real.sqrt_sq (by positivity)] at hb
    linarith [Real.one_le_sqrt (x:=X) |>.mpr (by linarith)]
  have hd:exp (M*L^2)≤√X*(log w/log z):=by
    have he:1/L^61≤log w/log z:=by
      rw [div_le_div_iff₀ (by positivity) h1,one_mul,mul_comm]
      exact (div_le_iff₀ h2).mp hw'
    refine le_trans ?_ (mul_le_mul_of_nonneg_left he (sqrt_nonneg X))
    rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity : 0<L^61)]
    apply le_sqrt_of_sq_le
    rw [← log_le_log_iff (by positivity) hX,log_pow,log_mul (by positivity) (by positivity),
      log_exp,log_pow]
    push_cast
    have hh := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ M*L^2)
    have hv : log L ≤ M*L^2 := (log_le_self hL.le).trans
      ((le_self_pow₀ (by linarith : 1 ≤ L) (by norm_num : (2:ℕ) ≠ 0)).trans
        (le_mul_of_one_le_left (sq_nonneg _) hm))
    linarith only [h,hh,hv,show 0 ≤ M*L^2 by positivity]
  rw [add_mul, add_mul]
  refine add_le_add ?_ ?_
  · refine (mul_le_mul (mul_le_mul_of_nonneg_left ht Real.pi_pos.le) hmain (by positivity)
        (by positivity)).trans_eq ?_
    rw [mul_pow,Real.sq_sqrt hX.le]
    ring
  · refine (mul_le_mul (mul_le_mul_of_nonneg_left hd (by norm_num:(0:ℝ)≤1000)) hR
        (by positivity) (by positivity)).trans_eq ?_
    rw [show 1000*(√X*(log w/log z))*((K+1)*√X) =
      1000*(K+1)*(√X)^2*(log w/log z) by ring, Real.sq_sqrt hX.le]

end B2.Polar
end

noncomputable section
namespace B2.Polar
open Finset Real B3 GaussianChen
open scoped Classical

def Astar (X : ℝ) := (log X)^(0.92:ℝ)
def lastBand (X L : ℝ) :=
  gPrimeAnnulus ⌈exp (Astar X)⌉₊ ⌈exp (Astar X*L^60)⌉₊

lemma last_range {X L H : ℝ} (hs : Scales X L H) (hl : 1000 ≤ L) :
    L^1000 ≤ Astar X ∧ Astar X*L^64 ≤ log X := by
  have h1 : 1 ≤ L := by linarith
  have h0 : 0 < L := by linarith
  have h := (scale_limit hs.1 h0).mp hs.2.1
  have hu : 0 < log X := (by positivity : 0 < L^100000).trans_le h
  constructor
  · have h' := rpow_le_rpow (by positivity) h (by norm_num : (0:ℝ) ≤ 0.92)
    rw [← rpow_natCast_mul h0.le,show (↑(100000:ℕ):ℝ)*0.92 = (↑(92000:ℕ):ℝ) by norm_num,
      rpow_natCast] at h'
    exact (pow_le_pow_right₀ h1 (by norm_num : 1000 ≤ 92000)).trans h'
  · have h' := rpow_le_rpow (by positivity) h (by norm_num : (0:ℝ) ≤ 0.08)
    rw [← rpow_natCast_mul h0.le,show (↑(100000:ℕ):ℝ)*0.08 = (↑(8000:ℕ):ℝ) by norm_num,
      rpow_natCast] at h'
    refine (mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ h1 (by norm_num : 64 ≤ 8000)).trans h')
      (by positivity : 0 ≤ (log X)^(0.92:ℝ))).trans_eq ?_
    rw [← rpow_add hu,show (0.92:ℝ)+0.08 = 1 by norm_num,rpow_one]

lemma ceil_log {u : ℝ} (hu : 1 ≤ u) :
    u ≤ log (⌈exp u⌉₊:ℝ) ∧ log (⌈exp u⌉₊:ℝ) ≤ 2*u := by
  have h := Nat.le_ceil (exp u)
  have he := Nat.ceil_lt_add_one (exp_pos u).le
  have hm : (⌈exp u⌉₊:ℝ) ≤ exp u * exp u := by nlinarith [add_one_le_exp u]
  have hb := log_le_log ((exp_pos _).trans_le h) hm
  have hc := log_le_log (exp_pos _) h
  rw [log_mul (by positivity) (by positivity),log_exp] at hb
  rw [log_exp] at hc
  exact ⟨hc,by linarith⟩

lemma last_primes (X L : ℝ) : primeSet (lastBand X L) ∧
    ∀ p ∈ lastBand X L, Astar X ≤ log (N p) := by
  have hh (p : G) (hp : p ∈ lastBand X L) : IsPrimaryPrime p :=
    (mem_gPrimaryPrimes.mp (mem_filter.mp hp).1).1
  refine ⟨⟨fun p hp => (hh p hp).2,?_⟩,?_⟩
  · intro p hp q hq hd
    exact by_contra fun he => primaryPrime_not_dvd_of_ne (hh q hq) (hh p hp) he hd
  · intro p hp
    have hg : N p = (gnorm p:ℝ) := (normG p).trans (B2S.norm_g p).symm
    rw [hg]
    have ht := (Nat.le_ceil (exp (Astar X))).trans (Nat.cast_le.mpr (mem_filter.mp hp).2)
    exact (le_log_iff_exp_le ((exp_pos _).trans_le ht)).mpr ht

theorem last_sieve :
    ∃ L₀ : ℝ, 1000 ≤ L₀ ∧ ∀ {X L H K : ℝ}, Scales X L H → L₀ ≤ L → 1 ≤ K →
      ((rough (lastBand X L) (K*√X)).card:ℝ) ≤ B2S.cost K*X*(2/L^60) ∧
      ∑ p ∈ lastBand X L, 1/N p ≤ 62*L := by
  obtain ⟨C,_,he⟩ := gMertens_sum_inv_error
  refine ⟨max 1000 C,le_max_left _ _,?_⟩
  intro X L H K hs hL hk
  obtain ⟨hl,hcl⟩ := max_le_iff.mp hL
  have h1 : 1 ≤ L := by linarith
  have h0 : 0 < L := by linarith
  have hX : 0 < X := by linarith [hs.1]
  let A := Astar X
  let w := ⌈exp A⌉₊
  let z := ⌈exp (A*L^60)⌉₊
  have hA : L ≤ A := (le_self_pow₀ h1 (by norm_num : (1000:ℕ) ≠ 0)).trans (last_range hs hl).1
  have ha := h1.trans hA
  have ha0 : 0 < A := by linarith
  have h2 : 2 ≤ L^60 := (show 2 ≤ L by linarith).trans (le_self_pow₀ h1 (by norm_num))
  have h3 : 2*A ≤ A*L^60 := by rw [mul_comm]; gcongr
  have hw : A ≤ log w ∧ log w ≤ 2*A := ceil_log ha
  have hz : A*L^60 ≤ log z ∧ log z ≤ 2*(A*L^60) := ceil_log (by linarith)
  have hwz := hw.2.trans (h3.trans hz.1)
  have hw1 := ha.trans hw.1
  have hw0 : 0 < log w := ha0.trans_le hw.1
  have hz0 : 0 < log z := hw0.trans_le hwz
  have hw' : 2 ≤ w := by
    have hh : (2:ℝ) ≤ w := (by linarith [add_one_le_exp A] : 2 ≤ exp A).trans (Nat.le_ceil _)
    exact_mod_cast hh
  have hwz' : w ≤ z := Nat.ceil_mono (exp_le_exp.mpr (by linarith : A ≤ A*L^60))
  have hM : log z ≤ A*L^61 := by
    rw [pow_succ L 60,← mul_assoc]
    exact hz.2.trans (by rw [mul_comm 2]; exact mul_le_mul_of_nonneg_left (by linarith only [hl]) (by positivity))
  have hr : log z/log w ≤ L^61 :=
    (div_le_iff₀ hw0).mpr (hM.trans (by rw [mul_comm A]; exact mul_le_mul_of_nonneg_left hw.1 (by positivity)))
  have ht := (he w z hw' hwz').trans ((div_le_one hw0).mpr (hcl.trans (hA.trans hw.1)))
  constructor
  · have hd : A*L^61*L^3 ≤ log X := by
      rw [mul_assoc,← pow_add]
      exact (last_range hs hl).2
    have hu := high_sift hs.1 hl (one_le_mul_of_one_le_of_one_le ha (one_le_pow₀ h1))
      hd hk hw1 (by exact_mod_cast (show 1 ≤ z by omega)) hwz hM hr ht
    have hv : log w/log z ≤ 2/L^60 := by
      rw [div_le_div_iff₀ hz0 (by positivity)]
      exact (mul_le_mul_of_nonneg_right hw.2 (by positivity : 0 ≤ L^60)).trans
        (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hz.1 (by norm_num))
    exact hu.trans (mul_le_mul_of_nonneg_left hv (mul_nonneg (B2S.cost_pos hk).le hX.le))
  · have hlog := log_le_log (div_pos hz0 hw0) hr
    rw [log_pow] at hlog
    push_cast at hlog
    have hg (p : G) : N p = (gnorm p:ℝ) := (normG p).trans (B2S.norm_g p).symm
    simp_rw [hg]
    change ∑ p ∈ gPrimeAnnulus w z, (1:ℝ)/gnorm p ≤ _
    linarith only [(abs_le.mp ht).2,hlog,log_le_self h0.le,hl]

end B2.Polar
end

noncomputable section
namespace B2.Polar
open Finset Real B3 GaussianChen
open scoped Classical

def joinCoeff {q : G} (χ : GaussianChar q) (f : G → ℂ) (S : Finset G) (x : ℝ) (z : G) :=
  ∑ p ∈ hits S z, gCharEval χ z * (co S f (z/p)*f p) * phi bump x z

lemma join_bound {q : G} (hq : q ≠ 0) (χ : GaussianChar q) {f : G → ℂ} (hf : Mult f)
    {S : Finset G} (hs : primeSet S) (x : ℝ) (z : G) : ‖joinCoeff χ f S x z‖ ≤ 2 := by
  rcases (hits S z).eq_empty_or_nonempty with he|he
  · norm_num [joinCoeff,he]
  have hc : 0 < ((hits S z).card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr he)
  unfold joinCoeff
  refine (norm_sum_le_of_le _ (fun p hp => ?_) :
    _ ≤ ∑ _p ∈ hits S z, 2/((hits S z).card:ℝ)).trans_eq ?_
  · obtain ⟨hp,hd⟩ := mem_filter.mp hp
    have hm : (hits S z).card ≤ (hits S (z/p)).card+1 := by
      have ht := extend_hits hs hp (z/p)
      rw [mul_comm (z/p),EuclideanDomain.mul_div_cancel' (hs.1 _ hp).ne_zero hd] at ht
      exact ht
    rw [norm_mul,norm_mul,norm_mul]
    refine le_trans (mul_le_mul (mul_le_of_le_one_left (by positivity)
      (norm_gCharEval_le_one hq _ _)) (phi_norm _ _) (by positivity) (by positivity)) ?_
    have hu := mul_le_of_le_one_right (norm_nonneg (co S f (z/p))) (hf.2.1 p)
    refine (mul_le_mul_of_nonneg_right hu (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    have hcast : ((hits S (z/p)).card:ℂ)+1 = (↑((hits S (z/p)).card+1:ℕ):ℂ) := by push_cast; rfl
    rw [co,norm_div,hcast,Complex.norm_natCast,div_mul_eq_mul_div]
    exact div_le_div₀ (by norm_num) (by linarith [hf.2.1 (z/p)]) hc (Nat.cast_le.mpr hm)
  · rw [sum_const,nsmul_eq_mul,mul_div_cancel₀ _ hc.ne']

lemma join_eq {q : G} (χ : GaussianChar q) {f : G → ℂ} (hf : Mult f) {S : Finset G}
    (hs : primeSet S) {z : G} (hz : hits S z ≠ ∅) (hsq : ¬ ∃ p ∈ S, p^2 ∣ z) (x : ℝ) :
    joinCoeff χ f S x z = cf χ f bump x z := by
  have hc : 0 < (hits S z).card := card_pos.mpr (nonempty_iff_ne_empty.mpr hz)
  have he : cf χ f bump x z = ∑ _p ∈ hits S z, cf χ f bump x z / ((hits S z).card:ℂ) := by
    rw [sum_const,nsmul_eq_mul,mul_div_cancel₀ _ (by exact_mod_cast hc.ne' :
      ((hits S z).card:ℂ) ≠ 0)]
  rw [he,joinCoeff]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨hp,hd⟩ := mem_filter.mp hp
  have hdiv := EuclideanDomain.mul_div_cancel' (hs.1 _ hp).ne_zero hd
  have hn : ¬ p ∣ z/p := by
    intro h
    exact hsq ⟨p,hp,by rw [sq,← hdiv]; exact mul_dvd_mul_left _ h⟩
  rw [← share_mul hs hf hp hn,hdiv,cf,share]
  ring

def lastRest {q : G} (χ : GaussianChar q) (f : G → ℂ) (S : Finset G) (y : ℝ) (k : G) :=
  poly2 (ringSet y) (fun w => gCharEval χ w * co S f w * phi bump y w) k

def lastPoly {q : G} (χ : GaussianChar q) (f : G → ℂ) (S : Finset G) (x : ℝ) (k : G) :=
  ∑ p ∈ S, gCharEval χ p*f p*phase2 p k * lastRest χ f S (x/N p) k

lemma shell_mul {x : ℝ} {p : G} (hp : p ≠ 0) (w : G) :
    shell x (p*w) ↔ shell (x/N p) w := by
  have h := npos hp
  simp only [shell,map_mul,norm_mul,mul_pow,← normG]
  change (x/2 ≤ N p*N w ∧ N p*N w ≤ 2*x) ↔ (x/N p/2 ≤ N w ∧ N w ≤ 2*(x/N p))
  rw [div_right_comm x (N p) 2,← mul_div_assoc,div_le_iff₀ h,le_div_iff₀ h,mul_comm (N p)]

lemma phi_mul {x : ℝ} {p : G} (_hp : p ≠ 0) (w : G) :
    phi bump x (p*w) = phi bump (x/N p) w := by
  unfold phi
  rw [map_mul,norm_mul,mul_pow,← normG p]
  change bump (N p*‖g w‖^2/x) - bump (N p*‖g w‖^2/(x/2)) = _
  rw [div_right_comm x (N p) 2,div_div_eq_mul_div _ x (N p),div_div_eq_mul_div _ (x/2) (N p),mul_comm (N p)]

lemma join_poly {q : G} (χ : GaussianChar q) (f : G → ℂ) {x : ℝ} (hx : 0 < x)
    {S : Finset G} (hs : primeSet S) (k : G) :
    poly2 (ringSet x) (joinCoeff χ f S x) k = lastPoly χ f S x k := by
  simp only [poly2,joinCoeff,hits,sum_mul,sum_filter,lastPoly,ite_mul,zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro p hp
  have hp0 := (hs.1 _ hp).ne_zero
  have hy := div_pos hx (npos hp0)
  rw [← sum_filter,lastRest,poly2,mul_sum]
  symm
  apply sum_bij (fun w _ => p*w)
  · intro w hw
    exact mem_filter.mpr ⟨(ring_iff hx).mpr ((shell_mul hp0 w).mpr ((ring_iff hy).mp hw)),
      dvd_mul_right _ _⟩
  · exact fun _ _ _ _ he => mul_left_cancel₀ hp0 he
  · intro z hz
    obtain ⟨hz,hd⟩ := mem_filter.mp hz
    have hh := EuclideanDomain.mul_div_cancel' hp0 hd
    exact ⟨z/p,(ring_iff hy).mpr ((shell_mul hp0 _).mp (hh.symm ▸ (ring_iff hx).mp hz)),hh⟩
  · intro w hw
    have hw0 : w ≠ 0 := by
      have h := (shell_size hy ((ring_iff hy).mp hw)).1
      intro he; simp [he] at h
    have he : p*w/p = w := mul_left_cancel₀ hp0
      (EuclideanDomain.mul_div_cancel' hp0 (dvd_mul_right p w))
    rw [he,phi_mul hp0,phase2_mul hp0 hw0,gCharEval_mul]
    ring

end B2.Polar
end

noncomputable section
namespace B2.Polar
open Finset Real B3 GaussianChen
open scoped Classical

def missedLast (X L x : ℝ) := (ringSet x).filter (fun z => hits (lastBand X L) z = ∅)
def repLast (X L x : ℝ) := (ringSet x).filter (fun z => ∃ p ∈ lastBand X L, p^2 ∣ z)

lemma last_rep {X L H x : ℝ} (hs : Scales X L H) (hl : 1000 ≤ L) (hx : 0 < x)
    (hS : ∑ p ∈ lastBand X L, 1/N p ≤ 62*L) :
    ((repLast X L x).card:ℝ) ≤ 2000*x/L^60 := by
  have hh := last_primes X L
  have h1 : 1 ≤ L := by linarith
  have hL : 0 < L := by linarith
  let S := lastBand X L
  let U p := (ringSet x).filter (p^2 ∣ ·)
  have hu (p : G) (hp : p ∈ S) : ((U p).card:ℝ) ≤ (32*x/L^61)*(1/N p) := by
    have hp0 := (hh.1.1 _ hp).ne_zero
    have hp1 := npos hp0
    have hv : L^61 ≤ N p := ((pow_le_pow_right₀ h1 (by norm_num : 61 ≤ 1000)).trans
      (last_range hs hl).1).trans ((hh.2 _ hp).trans (log_le_self hp1.le))
    have hs' : U p ⊆ ((B3.ball (√(2*x))).erase 0).filter (p^2 ∣ ·) := by
      intro z hz
      obtain ⟨hz,hd⟩ := mem_filter.mp hz
      have hw := (ring_iff hx).mp hz
      refine mem_filter.mpr ⟨mem_erase.mpr ⟨?_,B3.mem_ball.mpr (le_sqrt_of_sq_le hw.2)⟩,hd⟩
      intro he
      have ht := hw.1
      rw [he,map_zero,norm_zero] at ht
      linarith
    refine ((Nat.cast_le.mpr (card_le_card hs')).trans
      (multiples (by positivity) (pow_ne_zero 2 hp0))).trans ?_
    rw [sq p,nmul]
    field_simp
    linarith only [hv]
  have hsub : repLast X L x ⊆ S.biUnion U := by
    intro z hz
    obtain ⟨hz,p,hp,hd⟩ := mem_filter.mp hz
    exact mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨hz,hd⟩⟩
  refine (Nat.cast_le.mpr ((card_le_card hsub).trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum]
  refine (sum_le_sum hu).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left hS (by positivity : 0 ≤ 32*x/L^61)).trans ?_
  field_simp
  norm_num

lemma last_miss {X B L x : ℝ} (hX : 3 ≤ X) (hB : 1 ≤ B) (hx : 0 < x)
    (hbx : x ≤ B^2*X)
    (hs : ((rough (lastBand X L) (2*B*√X)).card:ℝ) ≤ B2S.cost (2*B)*X*(2/L^60)) :
    ((missedLast X L x).card:ℝ) ≤ B2S.cost (2*B)*X*(2/L^60) := by
  have hB0 : 0 < B := by linarith
  have hX0 : 0 < X := by linarith
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) hs
  intro z hz
  obtain ⟨hz,he⟩ := mem_filter.mp hz
  refine mem_filter.mpr ⟨B3.mem_ball.mpr ?_,he⟩
  refine (shell_size hx ((ring_iff hx).mp hz)).2.2.trans ?_
  have hu := sqrt_le_sqrt hbx
  rw [sqrt_mul (sq_nonneg _),sqrt_sq hB0.le] at hu
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hu (by norm_num)

def finalCost (B : ℝ) := 1000000000 + 1000000*B2S.cost (2*B)

lemma last_error_arith {X B L x : ℝ} (hX : 3 ≤ X) (hB : 1 ≤ B) (hl : 2 ≤ L)
    (hx : X/L^26 < x) :
    24000*x*((B2S.cost (2*B)*X*(2/L^60)+2000*x/L^60)*4^2) ≤ finalCost B*x^2/L^26 := by
  have hL : 0 < L := by linarith
  have hX0 : 0 < X := by linarith
  have hx0 := (by positivity : 0 < X/L^26).trans hx
  have hC := B2S.cost_pos (by linarith : 1 ≤ 2*B)
  have hx1 := (div_lt_iff₀ (by positivity : 0 < L^26)).mp hx
  have h1 : 1 ≤ L := by linarith
  have hv := hx1.le.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ h1 (by norm_num : 26 ≤ 34)) hx0.le)
  have ht := le_mul_of_one_le_right hx0.le (one_le_pow₀ h1 (n:=34))
  unfold finalCost
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hv hC.le,ht,
    show 0 ≤ B2S.cost (2*B)*x*L^34 by positivity,hx0]

lemma last_error {q : G} (hq : q ≠ 0) (χ : GaussianChar q) {f : G → ℂ} (hf : Mult f)
    {X B L H x : ℝ} (hB : 1 ≤ B) (hs : Scales X L H)
    (hl : 1000 ≤ L) (hx : X/L^26 < x) (hbx : x ≤ B^2*X)
    (hsieve : ((rough (lastBand X L) (2*B*√X)).card:ℝ) ≤ B2S.cost (2*B)*X*(2/L^60) ∧
      ∑ p ∈ lastBand X L, 1/N p ≤ 62*L)
    {n : ℕ} (hn : 0 < n) (hn' : 32*(n:ℝ)^2 ≤ x) {t : Finset G} (ht : t ⊆ rect n) :
    ∑ k ∈ t, ‖poly2 (ringSet x) (cf χ f bump x) k - lastPoly χ f (lastBand X L) x k‖^2 ≤
      finalCost B*x^2/L^26 := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hx1 : 1 ≤ x := by nlinarith only [hn1,hn']
  have hx0 : 0 < x := by linarith
  let S := lastBand X L
  let s := missedLast X L x ∪ repLast X L x
  let E z := cf χ f bump x z - joinCoeff χ f S x z
  have hp := (last_primes X L).1
  have hE (z : G) (_ : z ∈ s) : ‖E z‖^2 ≤ 4^2 := by
    refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans ?_) _
    linarith only [cf_norm hq χ hf cutoff z (x:=x),join_bound hq χ hf hp x z]
  have hh : s ⊆ ringSet x := union_subset (filter_subset _ _) (filter_subset _ _)
  have heq (k : G) :
      poly2 (ringSet x) (cf χ f bump x) k - lastPoly χ f S x k = poly2 s E k := by
    rw [← join_poly χ f hx0 hp,poly2,poly2,← sum_sub_distrib]
    have h0 : ∀ z ∈ ringSet x, z ∉ s → E z*phase2 z k = 0 := by
      intro z hz hz'
      have hm : hits S z ≠ ∅ := fun h => hz' (mem_union_left _ (mem_filter.mpr ⟨hz,h⟩))
      have hr : ¬ ∃ p ∈ S, p^2 ∣ z := fun h => hz' (mem_union_right _ (mem_filter.mpr ⟨hz,h⟩))
      unfold E
      rw [join_eq χ hf hp hm hr,sub_self,zero_mul]
    rw [poly2,sum_subset hh h0]
    exact sum_congr rfl fun z _ => (sub_mul _ _ _).symm
  change ∑ k ∈ t, ‖poly2 (ringSet x) (cf χ f bump x) k - lastPoly χ f S x k‖^2 ≤ _
  simp_rw [heq]
  refine (hybrid_rect hx1 (fun z hz => (ring_iff hx0).mp (hh hz)) hn hn' ht E).trans ?_
  have hb := sum_le_card_nsmul s _ _ hE
  rw [nsmul_eq_mul] at hb
  have hc : (s.card:ℝ) ≤ B2S.cost (2*B)*X*(2/L^60)+2000*x/L^60 := by
    refine le_trans (Nat.cast_le.mpr (card_union_le _ _)) ?_
    rw [Nat.cast_add]
    exact add_le_add (last_miss hs.1 hB hx0 hbx hsieve.1) (last_rep hs hl hx0 hsieve.2)
  exact (mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_right hc
    (by norm_num : (0:ℝ) ≤ 4^2))) (by positivity)).trans (last_error_arith hs.1 hB (by linarith) hx)

end B2.Polar
end

noncomputable section
namespace B2.Polar
open Finset Real B3 GaussianChen
open scoped Classical

def LastBound : Prop :=
  ∀ B D : ℝ, 1 ≤ B → 0 < D →
    ∃ C L₀ : ℝ, 0 < C ∧ 2 ≤ L₀ ∧
    ∀ (X L H x : ℝ) (f : G → ℂ) (j : ℕ) (q : G) (χ : GaussianChar q) (n : ℕ),
    Scales X L H → Mult f → j < 4 → (∀ u, IsUnit u → f u = g u ^ j) →
    L₀ ≤ L → X/L^26 < x → x ≤ B^2*X → 1 ≤ N q → N q ≤ L^4 →
    0 < n → 4*(n:ℝ) ≤ radial X L H →
    ∀ t ⊆ rect n, (t.card:ℝ) ≤ X^(0.004:ℝ) →
    (∀ k ∈ t, admiss q χ j k) → (∀ k ∈ t, distant χ f X L D k) →
    ∑ k ∈ t, ‖lastPoly χ f (lastBand X L) x k -
      lastPoly χ (omitBand L f) (lastBand X L) x k‖^2 ≤ (C*x/L^13)^2

lemma ring_recover {q : G} (χ : GaussianChar q) (f : G → ℂ)
    {x : ℝ} (hx : 0 < x) (L : ℝ) (k : G) :
    poly2 (support x L) (cf χ f bump x) k =
    poly2 (ringSet x) (cf χ f bump x) k -
    poly2 (ringSet x) (cf χ (omitBand L f) bump x) k := by
  have he : support x L = (ringSet x).filter (fun z => hits (band L) z ≠ ∅) := by
    ext z
    simp only [support_iff hx,mem_filter,ring_iff hx]
  rw [he,poly2,poly2,poly2,sum_filter,← sum_sub_distrib]
  apply sum_congr rfl
  intro z _
  by_cases h : hits (band L) z = ∅ <;> simp [h,cf,omitBand]

lemma final_arith {C B : ℝ} (hC : 0 < C) (hB : 1 ≤ B) (x L : ℝ) :
    4*(finalCost B*x^2/L^26+finalCost B*x^2/L^26+(C*x/L^13)^2) ≤
      ((2*C+4*finalCost B+1)*x/L^13)^2 := by
  have h := B2S.cost_pos (by linarith : 1 ≤ 2*B)
  have hc : 0 < finalCost B := by unfold finalCost; positivity
  have hu : 4*(finalCost B+finalCost B+C^2) ≤ (2*C+4*finalCost B+1)^2 := by
    nlinarith only [hC,mul_pos hc hC,sq_nonneg (finalCost B)]
  convert mul_le_mul_of_nonneg_right hu (sq_nonneg (x/L^13)) using 1 <;> ring

theorem sparse_of_last (h : LastBound) : Sparse := by
  intro B D hB hD
  obtain ⟨C,T,hC,hT,he⟩ := h B D hB hD
  obtain ⟨U,hU,hu⟩ := last_sieve
  have hc := B2S.cost_pos (by linarith : 1 ≤ 2*B)
  have hc' : 0 < finalCost B := by unfold finalCost; positivity
  refine ⟨2*C+4*finalCost B+1,max T (max U (exp 1000000)),by positivity,
    hT.trans (le_max_left _ _),?_⟩
  intro X L H x f j q χ n hs hf hj hju hL hx hbx hq hq' hn hn' t ht hcard had hd
  obtain ⟨h1,h2⟩ := max_le_iff.mp hL
  obtain ⟨h3,h4⟩ := max_le_iff.mp h2
  have hqn : q ≠ 0 := nzN (by linarith only [hq])
  have hv := hu hs h3 (by linarith only [hB] : 1 ≤ 2*B)
  have hcut : 1 ≤ (cut L 0.96 : ℝ) := by
    exact_mod_cast (Nat.ceil_pos.mpr (exp_pos (L^(0.96:ℝ))))
  have hn1 := cofactor_size hs h4 hx hn' zero_lt_one hcut
  rw [div_one] at hn1
  have hx0 : 0 < x := by nlinarith only [hn1,show (1:ℝ) ≤ n by exact_mod_cast hn]
  have ha := last_error hqn χ hf hB hs (hU.trans h3) hx hbx hv hn hn1 ht
  have hb := last_error hqn χ (omit_mult hf L) hB hs (hU.trans h3) hx hbx hv hn hn1 ht
  have hlast := he X L H x f j q χ n hs hf hj hju h1 hx hbx hq hq' hn hn' t ht hcard had hd
  let F a := poly2 (ringSet x) (cf χ a bump x)
  let G' a := lastPoly χ a (lastBand X L) x
  let b := omitBand L f
  have hstep (k : G) : wt2 χ f x L k ≤
      4*(‖F f k - G' f k‖^2 + ‖F b k - G' b k‖^2 + ‖G' f k - G' b k‖^2) := by
    rw [wt2,ring_recover χ f hx0]
    change ‖F f k - F b k‖^2 ≤ _
    rw [show F f k - F b k = F f k - G' f k - (F b k - G' b k) + (G' f k - G' b k) by ring]
    exact sum3 _ _ _
  refine (sum_le_sum (s:=t) fun k _ => hstep k).trans ?_
  rw [← mul_sum,sum_add_distrib,sum_add_distrib]
  exact (mul_le_mul_of_nonneg_left (add_le_add (add_le_add ha hb) hlast)
    (by norm_num : (0:ℝ) ≤ 4)).trans (final_arith hC hB x L)

theorem exceptional_of_last (h : LastBound) : Exceptional :=
  exceptional_of_sparse (sparse_of_last h)

end B2.Polar
end

noncomputable section
namespace B2.Polar
open Finset Real B3 GaussianChen
open scoped Classical

def UltraPrime (X P C : ℝ) (t S : Finset G) (a : G → ℂ) :=
  ∀ u ⊆ t, (u.card:ℝ) ≤ exp ((log X)^(0.11:ℝ)) →
    ∑ k ∈ u, ‖poly2 S a k‖^2 ≤ (C*P/log P)^2

def SmallRest (L Y : ℝ) (t : Finset G) (d : G → ℂ) :=
  (∑ k ∈ t, ‖d k‖^2 ≤ Y^2) ∧ (∀ k ∈ t, ‖d k‖ ≤ Y/L^19)

lemma product_low {P X L Y : ℝ} (hP : 1 ≤ P) (hx : exp 1000000 ≤ log X)
    (hL : 1 ≤ L) (hXL : L^100000 ≤ log X) (hu : log P ≤ log X)
    {t : Finset G} {S : Finset G} {a d : G → ℂ} (hd : SmallRest L Y t d)
    (hl : 0 < log P) {u : Finset G} (hs : u ⊆ t)
    (hh : ∀ k ∈ u, ‖poly2 S a k‖ ≤ P/(log X)^10) :
    ∑ k ∈ u, ‖poly2 S a k * d k‖^2 ≤ (P*Y/(log P*L^19))^2 := by
  have h := (exp_pos _).trans_le hx
  have h1 : 1 ≤ log X := by linarith only [large hx]
  have hp0 : 0 < P := by linarith
  have h0 : 0 < L := by linarith
  have hg : log P*L^19 ≤ (log X)^10 := by
    refine le_trans (mul_le_mul hu ((pow_le_pow_right₀ hL
      (by norm_num : 19 ≤ 100000)).trans hXL) (by positivity) h.le) ?_
    rw [← sq]
    exact pow_le_pow_right₀ h1 (by norm_num)
  have hr : P/(log X)^10 ≤ P/(log P*L^19) :=
    div_le_div_of_nonneg_left hp0.le (by positivity) hg
  have hv := (sum_le_sum_of_subset_of_nonneg hs (fun k _ _ => sq_nonneg ‖d k‖)).trans hd.1
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hv (sq_nonneg (P/(log P*L^19)))).trans_eq ?_)
  · rw [mul_sum]
    refine sum_le_sum fun k hk => ?_
    rw [norm_mul,mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ((hh k hk).trans hr) _)
      (sq_nonneg _)
  · ring

theorem final_product {X L H P C Y : ℝ} (hs : Scales X L H) (hL : exp 1000000 ≤ L)
    (hp : 1 ≤ P) (hl : Astar X ≤ log P) (hu : log P ≤ log X)
    {S : Finset G} (hS : primeSet S) (hblock : ∀ p ∈ S, P ≤ N p ∧ N p ≤ 2*P)
    {a : G → ℂ} (ha : ∀ p ∈ S, ‖a p‖ ≤ 1)
    {n : ℕ} (hn : 0 < n) (hn' : 32*(n:ℝ)^2 ≤ X)
    {t : Finset G} (ht : t ⊆ rect n) (hsparse : UltraPrime X P C t S a)
    {d : G → ℂ} (hd : SmallRest L Y t d) :
    ∑ k ∈ t, ‖poly2 S a k*d k‖^2 ≤ (1+C^2)*(P*Y/(log P*L^19))^2 := by
  have hx0 : 0 < X := by linarith only [hs.1]
  have h0 := (exp_pos _).trans_le hL
  have h1 : 1 ≤ L := by linarith only [large hL]
  have hXL := (scale_limit hs.1 h0).mp hs.2.1
  have hx := hL.trans ((le_self_pow₀ h1 (by norm_num : (100000:ℕ) ≠ 0)).trans hXL)
  have hlg := (exp_pos _).trans_le hx
  have hl0 : 0 < log P := (show 0 < (log X)^(0.92:ℝ) by positivity).trans_le hl
  let r (k : G) := P/(log X)^10 < ‖poly2 S a k‖
  let u := t.filter r
  let v := t.filter (fun k => ¬ r k)
  have hu' : u ⊆ t := filter_subset _ _
  have hm := ultra_count hx0 hx hp hl hS hblock ha hn hn' (hu'.trans ht) (fun _ hk =>
    (mem_filter.mp hk).2)
  have hpri := hsparse u hu' hm
  have hlow := product_low hp hx h1 hXL hu hd hl0 (show v ⊆ t from filter_subset _ _)
    (S:=S) (a:=a) (fun k hk => le_of_not_gt (mem_filter.mp hk).2)
  have hhi : ∑ k ∈ u, ‖poly2 S a k*d k‖^2 ≤ C^2*(P*Y/(log P*L^19))^2 := by
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left hpri (sq_nonneg (Y/L^19))).trans_eq ?_)
    · rw [mul_sum]
      refine sum_le_sum fun k hk => ?_
      rw [norm_mul,mul_comm,mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hd.2 _ (hu' hk)) _)
        (sq_nonneg _)
    · ring
  rw [← sum_filter_add_sum_filter_not t r,add_mul,one_mul,add_comm ((P*Y/(log P*L^19))^2)]
  exact add_le_add hhi hlow

end B2.Polar
end

noncomputable section
namespace B2.Polar
open Finset Real B3 GaussianChen
open scoped Classical

lemma add_energy {t : Finset G} {a b : G → ℂ} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : ∑ k ∈ t, ‖a k‖^2 ≤ A^2) (hb : ∑ k ∈ t, ‖b k‖^2 ≤ B^2) :
    ∑ k ∈ t, ‖a k+b k‖^2 ≤ (A+B)^2 := by
  have hc := Real.sum_mul_le_sqrt_mul_sqrt t (fun k => ‖a k‖) (fun k => ‖b k‖)
  have h1 := (sqrt_le_sqrt ha).trans_eq (sqrt_sq hA)
  have h2 := (sqrt_le_sqrt hb).trans_eq (sqrt_sq hB)
  have h3 := hc.trans (mul_le_mul h1 h2 (sqrt_nonneg _) hA)
  have h (k : G) : ‖a k+b k‖^2 ≤ ‖a k‖^2 + ‖b k‖^2 + 2*(‖a k‖*‖b k‖) :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans_eq (by ring)
  refine (sum_le_sum (s:=t) fun k _ => h k).trans ?_
  rw [sum_add_distrib,sum_add_distrib,← mul_sum]
  linarith only [ha,hb,h3]

lemma abel_energy {t S : Finset G} {D : ℝ → G → ℂ} {a : G → ℂ} {P C : ℝ}
    (hc : 0 ≤ C) (hs : ∀ p ∈ S, N p ≤ 2*P)
    (hd : ∀ U ⊆ S, ∀ p ∈ U, ∀ v : ℝ, (v = 0 ∨ P ≤ v) → v ≤ N p →
      ∑ k ∈ t, ‖poly2 U a k*(D (N p) k - D v k)‖^2 ≤ (C*(N p-v))^2)
    (hp : ∀ p ∈ S, P ≤ N p) (U : Finset G) (hu : U ⊆ S) (v : ℝ)
    (hv : v = 0 ∨ P ≤ v) (hvu : ∀ p ∈ U, v ≤ N p) :
    ∑ k ∈ t, ‖∑ p ∈ U, a p*phase2 p k*(D (N p) k - D v k)‖^2 ≤ (C*(2*P-v))^2 := by
  induction U using Finset.strongInductionOn generalizing v with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with he|he
    · simp [he,sq_nonneg]
    obtain ⟨p,hpu,hmin⟩ := exists_min_image U N he
    have hps := hu hpu
    have hi := ih (U.erase p) (erase_ssubset hpu) ((erase_subset _ _).trans hu)
      (N p) (Or.inr (hp p hps)) (fun q hq => hmin q (mem_of_mem_erase hq))
    let A (k : G) := ∑ z ∈ U.erase p, a z*phase2 z k*(D (N z) k-D (N p) k)
    let B (k : G) := poly2 U a k*(D (N p) k-D v k)
    have heq (k : G) : (∑ z ∈ U, a z*phase2 z k*(D (N z) k-D v k)) = A k + B k := by
      have hae : A k = ∑ z ∈ U, a z*phase2 z k*(D (N z) k-D (N p) k) := by
        unfold A
        simpa only [sub_self,mul_zero,add_zero] using (sum_erase_add (f:=fun z =>
          a z*phase2 z k*(D (N z) k-D (N p) k)) _ hpu)
      unfold B
      rw [hae,poly2,sum_mul,← sum_add_distrib]
      exact sum_congr rfl fun z _ => by ring
    simp_rw [heq]
    refine (add_energy (a:=A) (b:=B) (mul_nonneg hc (sub_nonneg.mpr (hs p hps)))
      (mul_nonneg hc (sub_nonneg.mpr (hvu p hpu))) hi (hd U hu p hpu v hv (hvu p hpu))).trans_eq ?_
    ring

theorem abel_product {X L H P C Y : ℝ} (hs : Scales X L H) (hL : exp 1000000 ≤ L)
    (hp : 1 ≤ P) (hl : Astar X ≤ log P) (hu : log P ≤ log X)
    {S : Finset G} (hS : primeSet S) (hblock : ∀ p ∈ S, P ≤ N p ∧ N p ≤ 2*P)
    {a : G → ℂ} (ha : ∀ p ∈ S, ‖a p‖ ≤ 1)
    {n : ℕ} (hn : 0 < n) (hn' : 32*(n:ℝ)^2 ≤ X)
    {t : Finset G} (ht : t ⊆ rect n) (hsparse : ∀ U ⊆ S, UltraPrime X P C t U a)
    {D : ℝ → G → ℂ} (hzero : ∀ k, D 0 k = 0) (hy : 0 ≤ Y)
    (hd : ∀ p ∈ S, ∀ v : ℝ, (v = 0 ∨ P ≤ v) → v ≤ N p →
      SmallRest L (Y*(N p-v)) t (fun k => D (N p) k - D v k)) :
    ∑ k ∈ t, ‖∑ p ∈ S, a p*phase2 p k*D (N p) k‖^2 ≤
      (√(1+C^2)*2*P^2*Y/(log P*L^19))^2 := by
  have hp0 : 0 < P := by linarith
  have hl0 := log_nonneg hp
  have h0 := (exp_pos _).trans_le hL
  let M := √(1+C^2)*P*Y/(log P*L^19)
  have hm : 0 ≤ M := by unfold M; positivity
  have step (U : Finset G) (hu' : U ⊆ S) (p : G) (hpu : p ∈ U) (v : ℝ)
      (hv : v = 0 ∨ P ≤ v) (hv' : v ≤ N p) :
      ∑ k ∈ t, ‖poly2 U a k*(D (N p) k - D v k)‖^2 ≤ (M*(N p-v))^2 := by
    have huS : primeSet U := ⟨fun _ h => hS.1 _ (hu' h),
      fun z hz w hw => hS.2 z (hu' hz) w (hu' hw)⟩
    refine (final_product hs hL hp hl hu huS (fun z hz => hblock z (hu' hz))
      (fun z hz => ha z (hu' hz)) hn hn' ht (hsparse U hu') (hd p (hu' hpu) v hv hv')).trans_eq ?_
    unfold M
    rw [mul_pow (_ / _) (N p-v),div_pow,div_pow,mul_pow (_ * P) Y,mul_pow (√(1+C^2)),
      sq_sqrt (by positivity : 0 ≤ 1+C^2)]
    ring
  have h := abel_energy hm (fun p h => (hblock p h).2) step
    (fun p h => (hblock p h).1) S Subset.rfl 0 (.inl rfl)
    (fun p h => hp0.le.trans (hblock p h).1)
  simp only [hzero,sub_zero] at h
  exact h.trans_eq (by unfold M; ring)

end B2.Polar
end

theorem boxes_of_last (h : B2.Polar.LastBound) : (by
  classical
  exact
    let N := fun z : GaussianInt => (Zsqrtd.norm z : ℝ)
    let ι := GaussianInt.toComplex
    let B := fun f : GaussianInt → ℂ => f 0 = 0 ∧ (∀ z, ‖f z‖ ≤ 1) ∧
      ∀ x y, x ≠ 0 → y ≠ 0 → IsCoprime x y → f (x*y) = f x*f y
    let J := fun (f : GaussianInt → ℂ) (j : ℕ) => (f = 0 ∧ j = 0) ∨ (j < 4 ∧ ∀ u, IsUnit u → f u = ι u ^ j)
    let D := fun (X Q M T : ℝ) (f : GaussianInt → ℂ) (j : ℕ) =>
     sInf {s : ℝ | ∃ (q : GaussianInt) (χ : GaussianInt → ℂ) (m : ℤ) (t : ℝ),
      1 ≤ N q ∧ N q ≤ Q ∧ (|m| : ℝ) ≤ M ∧ |t| ≤ T ∧
      (∀ a b, q ∣ a-b → χ a = χ b) ∧ (∀ a b, χ (a*b) = χ a * χ b) ∧
      (∀ a, ¬ IsCoprime a q → χ a = 0) ∧ (∀ u, IsUnit u → χ u * ι u ^ m = 1) ∧
      s = (∑' z : GaussianInt, if Prime z ∧ N z ≤ X then
       (1-(f z * star (χ z) * Complex.exp (-Complex.I * (((j : ℝ)+m)*Complex.arg (ι z) + t*Real.log (N z)))).re)/N z else 0)/4}
    ∀ U : Set ℂ, Bornology.IsBounded U → MeasurableSet U → MeasureTheory.volume U = 1 →
    (∃ s : Finset (ℝ → ℂ), (∀ f ∈ s, ∃ k, LipschitzWith k f) ∧ frontier U ⊆ ⋃ f ∈ s, f '' Set.Icc 0 1) →
    ∃ C L₀ : ℝ, 0 < C ∧ 2 ≤ L₀ ∧ ∀ (X L H : ℝ) (f : GaussianInt → ℂ) (j : ℕ) (γ : ℂ),
    3 ≤ X → B f → J f j → L₀ ≤ L → L ≤ Real.log X ^ (1/100000 : ℝ) → Real.exp (L^(0.995 : ℝ)) ≤ H → H ≤ X →
    let Y := Real.sqrt H
    let R := Real.sqrt X
    let M := 2*L^30*R/Y+10*Real.log X
    40*Real.log L ≤ D X (if γ = 0 then 1 else L^4) M M f j →
    let A := fun v : ℂ => (∑' z : GaussianInt, if (ι z-v)/(Y : ℂ) ∈ U then f z * Complex.exp (2*Real.pi*Complex.I*(γ*ι z).re) else 0)/H
    (∫ v in Metric.closedBall (0 : ℂ) R, ‖A v‖) ≤ Real.pi * X * C * L^(-0.91 : ℝ)) := by
  exact boxes_of_exceptional (B2.Polar.exceptional_of_last h)
