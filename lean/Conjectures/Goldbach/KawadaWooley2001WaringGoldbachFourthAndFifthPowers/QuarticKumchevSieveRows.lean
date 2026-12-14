import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticKumchevMixedRows
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticTypeIError
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticKumchevBlocks
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticDyadicWindows
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticKumchevBilinear
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.DyadicAbel
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticKumchevGlobalTails
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticSieveAssembly
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticKumchevFarSize

section
namespace KawadaWooley.QuarticKumchev
open Finset Filter QuarticShift QuarticWeight
open AnalyticNumberTheory.ExponentialSums
noncomputable section

theorem center_power {P r ε : ℝ} (hp : 1≤P) (hr : 0≤r) (h : r≤P^4) (hε : 0≤ε) :
    r^ε≤P^(4*ε) := by
  apply (Real.rpow_le_rpow hr h hε).trans_eq
  rw [←Real.rpow_natCast_mul (zero_le_one.trans hp)];norm_num

set_option maxRecDepth 6000 in
/-- Kumchev (3.22) for the actual sum over n and the final integer variable.
Only one rational center remains after summing all the n rows. -/
theorem mixed_inner {ε : ℝ} (hε : 0<ε) :
    ∃ D : ℝ,0<D ∧ ∀ {P V θ : ℝ} {N : ℕ} (v : ℕ → ℂ) (A L : ℕ → ℕ),
      1≤P → 0≤θ → V≤P → 2≤N → P^(1/3:ℝ)≤V/N →
      (N:ℝ)^4*(P^(1/6:ℝ))^2≤(V/N)^4 →
      (∀ n ∈ Icc 1 N, ‖v n‖≤1) →
      (∀ n ∈ Icc 1 N,V/n≤(A n:ℝ)+1 ∧ ((A n+L n:ℕ):ℝ)≤2*(V/n)) →
      ∃ b r : ℕ,0<r ∧ b.Coprime r ∧ (r:ℝ)≤P^4 ∧
        ‖∑ n ∈ Icc 1 N,v n*∑ z ∈ Ioc (A n) (A n+L n),e ((n:ℝ)^4*θ*(z:ℝ)^4)‖ ≤
          D*V*(1+Real.log N)*P^(4*ε)*(P^(-(1/24):ℝ)+arcFactor V θ b r) := by
  obtain ⟨C,hC,hrow⟩ := mixed_integer_row hε
  obtain ⟨B,hB,havg⟩ := average_rows hε
  let D := C+B*C
  have hD : 0<D := by dsimp [D];positivity
  refine ⟨D,hD,?_⟩
  intro P V θ N v A L hp hθ hV hN hxN hwidth hv hlim
  have hp0 := zero_lt_one.trans_le hp
  have hN₁ : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have hN₀ := zero_lt_one.trans_le hN₁
  let U := P^(1/6:ℝ)
  let J := (V/N)^4/U
  have hU : 0<U := Real.rpow_pos_of_pos hp0 _
  have hU₁ : 1≤U := Real.one_le_rpow hp (by norm_num)
  have hXN : 0<V/(N:ℝ) := (Real.rpow_pos_of_pos hp0 _).trans_le hxN
  have hV₀ : 0<V := (div_pos_iff_of_pos_right hN₀).mp hXN
  have hmax : (N:ℝ)^4*U≤J := (le_div_iff₀ hU).mpr (by convert hwidth using 1 <;> ring)
  have hJ₁ : 1≤J := (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hN₁) hU₁).trans hmax
  obtain ⟨b,r,hr,hb,hrJ,he⟩ := approximant hθ hJ₁
  have hVN : V/(N:ℝ)≤P := (div_le_self hV₀.le hN₁).trans hV
  have hR : (r:ℝ)≤P^4 := hrJ.trans ((div_le_self (pow_nonneg hXN.le 4) hU₁).trans
    (pow_le_pow_left₀ hXN.le hVN _))
  refine ⟨b,r,hr,hb,hR,?_⟩
  let F := fun n : ℕ => v n*∑ z ∈ Ioc (A n) (A n+L n),e ((n:ℝ)^4*θ*(z:ℝ)^4)
  let X := fun n : ℕ => V/(n:ℝ)
  let Z := P^(-(1/24):ℝ)
  have hZ : 0≤Z := Real.rpow_nonneg hp0.le _
  have hf (n : ℕ) (hn : n ∈ Icc 1 N) : ‖F n‖≤(V/n)*(C*(P^ε*Z)+C*reducedFactor V θ b r n) := by
    have hn₁ : 1≤(n:ℝ) := by exact_mod_cast (mem_Icc.mp hn).1
    have hn₀ := zero_lt_one.trans_le hn₁
    have hnN : (n:ℝ)≤N := Nat.cast_le.mpr (mem_Icc.mp hn).2
    have hX : V/(N:ℝ)≤X n := div_le_div_of_nonneg_left hV₀.le hn₀ hnN
    have hXP : X n≤P := (div_le_self hV₀.le hn₁).trans hV
    have hed : (n:ℝ)^4*|(r:ℝ)*θ-b|≤1/U := by
      apply (mul_le_mul_of_nonneg_left he (pow_nonneg hn₀.le _)).trans
      rw [mul_one_div,div_le_div_iff₀ (zero_lt_one.trans_le hJ₁) hU,one_mul]
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hn₀.le hnN _) hU.le).trans hmax
    have hcut : (r:ℝ)*U≤(X n)^4 := by
      calc _ ≤ J*U := mul_le_mul_of_nonneg_right hrJ hU.le
           _ = (V/N)^4 := div_mul_cancel₀ _ hU.ne'
           _ ≤ _ := pow_le_pow_left₀ hXN.le hX _
    have hmul : (n:ℝ)*X n=V := by dsimp [X];field_simp
    have hh := hrow hp (hxN.trans hX) hXP hθ hmul hr hb hed hcut (hlim n hn).1 (hlim n hn).2
    calc ‖F n‖ ≤ ‖∑ z ∈ Ioc (A n) (A n+L n),e ((n:ℝ)^4*θ*(z:ℝ)^4)‖ := by
           dsimp [F];rw [norm_mul];exact mul_le_of_le_one_left (norm_nonneg _) (hv n hn)
         _ ≤ _ := hh
         _ = _ := by dsimp [X,Z];ring
  have hh := havg F hr hN hV₀.le (mul_nonneg hC.le (mul_nonneg (Real.rpow_nonneg hp0.le _) hZ)) hC.le hf
  have hεP := Real.rpow_le_rpow_of_exponent_le hp (by linarith : ε≤4*ε)
  have hrε := center_power hp (Nat.cast_nonneg r) hR hε.le
  let W := arcFactor V θ b r
  have hW : 0≤W := arcFactor_nonneg ..
  have hL : 0≤1+Real.log N := by linarith only [Real.log_nonneg hN₁]
  have hcoef : C*(P^ε*Z)+B*C*(r:ℝ)^ε*W≤D*P^(4*ε)*(Z+W) := by
    have h₁ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hεP hZ) hC.le
    have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrε (mul_nonneg hB.le hC.le)) hW
    have hextra := mul_nonneg (Real.rpow_nonneg hp0.le (4*ε)) (add_nonneg (mul_nonneg hC.le hW) (mul_nonneg (mul_nonneg hB.le hC.le) hZ))
    dsimp only [D]
    nlinarith only [h₁,h₂,hextra]
  apply hh.trans
  convert mul_le_mul_of_nonneg_left hcoef (mul_nonneg hV₀.le hL) using 1 <;> ring

end
end KawadaWooley.QuarticKumchev
end

section
namespace KawadaWooley.QuarticKumchev
open Finset Filter QuarticShift QuarticWeight
open AnalyticNumberTheory.ExponentialSums
noncomputable section

theorem mixed_row_ranges {P m n : ℝ} (hp : 0<P) (hm : 0 < m) (hn : 0 < n)
    (hprod : m*n≤P^(2/3:ℝ)) (hprod₂ : m*n^2≤P^(11/12:ℝ)) :
    P^(1/3:ℝ)≤P/m/n ∧ n^4*(P^(1/6:ℝ))^2≤(P/m/n)^4 := by
  have h₁ := mul_le_mul_of_nonneg_right hprod (Real.rpow_nonneg hp.le (1/3:ℝ))
  have heq : P^(2/3:ℝ)*P^(1/3:ℝ)=P := by rw [←Real.rpow_add hp];norm_num
  rw [heq] at h₁
  have h₂ := mul_le_mul_of_nonneg_right hprod₂ (Real.rpow_nonneg hp.le (1/12:ℝ))
  have heq' : P^(11/12:ℝ)*P^(1/12:ℝ)=P := by rw [←Real.rpow_add hp];norm_num
  rw [heq'] at h₂
  have hh : n*P^(1/12:ℝ)≤P/m/n := by
    rw [le_div_iff₀ hn,le_div_iff₀ hm]
    linarith only [h₂]
  constructor
  · rw [le_div_iff₀ hn,le_div_iff₀ hm];linarith only [h₁]
  · have h := pow_le_pow_left₀ (mul_nonneg hn.le (Real.rpow_nonneg hp.le _)) hh 4
    rwa [mul_pow,←Real.rpow_mul_natCast hp.le,
      show (1/12:ℝ)*((4:ℕ):ℝ)=(1/6:ℝ)*((2:ℕ):ℝ) by norm_num,Real.rpow_mul_natCast hp.le] at h

private theorem global_lock_ranges {P m q : ℝ} (hp : 0<P) (hm : 0 < m) (hq : 0≤q)
    (hM : m≤P^(29/56:ℝ)) (hcase : q*m^4≤P^(23/6:ℝ)) :
    m^4/P^(47/21:ℝ)≤1/P^(1/6:ℝ) ∧ q*P^(1/6:ℝ)≤(P/m)^4 := by
  have h := pow_le_pow_left₀ hm.le hM 4
  rw [←Real.rpow_mul_natCast hp.le,show (29/56:ℝ)*((4:ℕ):ℝ)=29/14 by norm_num] at h
  constructor
  · rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hp _) (Real.rpow_pos_of_pos hp _),one_mul]
    apply (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hp.le _)).trans_eq
    rw [←Real.rpow_add hp];norm_num
  · rw [div_pow,le_div_iff₀ (pow_pos hm 4)]
    have h' := mul_le_mul_of_nonneg_right hcase (Real.rpow_nonneg hp.le (1/6:ℝ))
    rw [←Real.rpow_add hp,show (23/6:ℝ)+1/6=4 by norm_num,Real.rpow_ofNat] at h'
    linarith only [h']

set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
/-- Kumchev (3.25) for actual mixed trilinear sums. It holds throughout his
Case 1, including all admissible denominators if M≤P^(67/168). -/
theorem mixed_case_one {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ,0<C ∧ ∀ {P α : ℝ} {q a M N : ℕ} (u v : ℕ → ℂ) (A L : ℕ → ℕ → ℕ),
      2≤P → 0≤α → 0<q → a.Coprime q → (q:ℝ)≤P^(47/21:ℝ) →
      |(q:ℝ)*α-a|≤1/P^(47/21:ℝ) → 2≤M → 2≤N →
      (M:ℝ)*(N:ℝ)≤P^(2/3:ℝ) → (M:ℝ)*(N:ℝ)^2≤P^(11/12:ℝ) →
      (M:ℝ)≤P^(29/56:ℝ) → (q:ℝ)*(M:ℝ)^4≤P^(23/6:ℝ) →
      (∀ m ∈ Icc 1 M,‖u m‖≤1) → (∀ n ∈ Icc 1 N,‖v n‖≤1) →
      (∀ m ∈ Icc 1 M,∀ n ∈ Icc 1 N,P/m/n≤(A m n:ℝ)+1 ∧
        ((A m n+L m n:ℕ):ℝ)≤2*(P/m/n)) →
      ‖∑ m ∈ Icc 1 M,u m * ∑ n ∈ Icc 1 N,v n *
        ∑ z ∈ Ioc (A m n) (A m n+L m n),e (α*((m:ℝ)*n*z)^4)‖ ≤
        C*P^(1+ε)*(P^(-(1/24):ℝ)+arcFactor P α a q) := by
  let δ := ε/16
  have hδ : 0<δ := by dsimp [δ];positivity
  obtain ⟨C,hC,hinner⟩ := mixed_inner hδ
  obtain ⟨B,hB,havg⟩ := average_rows hδ
  obtain ⟨L₀,hL₀,hlog⟩ := Vaughan.typeI_log_absorb (by positivity : 0<ε/2)
  let K := C*(1+4^256+B)*L₀
  have hK : 0<K := by dsimp [K];positivity
  refine ⟨K,hK,?_⟩
  intro P α q a M N u v A L hp hα hq hcop hqP herr hM hN hMN hMN₂ hMhi hcase hu hv hlim
  have hp₁ : 1≤P := by linarith
  have hp₀ := zero_lt_one.trans_le hp₁
  have hM₁ : 1≤(M:ℝ) := by exact_mod_cast (show 1≤M by omega)
  have hN₁ : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have hMN' : (M:ℝ)*(N:ℝ)≤P := hMN.trans (by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hp₁ (by norm_num : (2/3:ℝ)≤1))
  have hNP : (N:ℝ)≤P := (le_mul_of_one_le_left (Nat.cast_nonneg _) hM₁).trans hMN'
  have hMP : (M:ℝ)≤P := (le_mul_of_one_le_right (Nat.cast_nonneg _) hN₁).trans hMN'
  let Z := P^(-(1/24):ℝ)
  let T := 1+Real.log (2*P)
  let D := C*T*P^(4*δ)
  have hZ : 0≤Z := Real.rpow_nonneg hp₀.le _
  have hT : 1≤T := le_add_of_nonneg_right (Real.log_nonneg (by linarith))
  have hD : 0<D := mul_pos (mul_pos hC (zero_lt_one.trans_le hT)) (Real.rpow_pos_of_pos hp₀ _)
  have hL (k : ℕ) (hk : 1≤(k:ℝ)) (hkP : (k:ℝ)≤P) : 0≤1+Real.log k ∧ 1+Real.log k≤T :=
    ⟨le_trans zero_le_one (le_add_of_nonneg_right (Real.log_nonneg hk)),
      by exact add_le_add le_rfl (Real.log_le_log (zero_lt_one.trans_le hk) (by linarith))⟩
  let f (m : ℕ) := u m * ∑ n ∈ Icc 1 N,v n *
    ∑ z ∈ Ioc (A m n) (A m n+L m n),e (α*((m:ℝ)*n*z)^4)
  have hf (m : ℕ) (hm : m∈Icc 1 M) :
      ‖f m‖≤(P/m)*(D*((1+4^256)*Z)+D*reducedFactor P α a q m) := by
    have hm₁ : 1≤(m:ℝ) := by exact_mod_cast (mem_Icc.mp hm).1
    have hm₀ := zero_lt_one.trans_le hm₁
    have hmM := Nat.cast_le (α := ℝ).mpr (mem_Icc.mp hm).2
    have hsize := mixed_row_ranges hp₀ hm₀ (zero_lt_one.trans_le hN₁)
      ((mul_le_mul_of_nonneg_right hmM (Nat.cast_nonneg N)).trans hMN)
      ((mul_le_mul_of_nonneg_right hmM (sq_nonneg (N:ℝ))).trans hMN₂)
    have hlock := global_lock_ranges hp₀ hm₀ (Nat.cast_nonneg q) (hmM.trans hMhi)
      ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm₀.le hmM 4) (Nat.cast_nonneg q)).trans hcase)
    obtain ⟨b,r,hr,hb,_,hs⟩ := hinner v (A m) (L m) hp₁ (show 0≤(m:ℝ)^4*α by positivity)
      (div_le_self hp₀.le hm₁) hN hsize.1 hsize.2 hv (hlim m hm)
    have hmV : (m:ℝ)*(P/m)=P := by field_simp
    have hh := dilated_factor hq hr hcop hb (div_pos hp₀ hm₀) (Real.rpow_pos_of_pos hp₀ (1/6:ℝ)) hmV
      ((mul_le_mul_of_nonneg_left herr (pow_nonneg hm₀.le _)).trans (by simpa only [mul_one_div] using hlock.1)) hlock.2
    rw [←Real.rpow_mul hp₀.le,show (1/6:ℝ)*(-(1/4)) = -(1/24) by norm_num] at hh
    have hphase (n z : ℕ) : α*((m:ℝ)*n*z)^4=(n:ℝ)^4*((m:ℝ)^4*α)*(z:ℝ)^4 := by ring
    have hsub : ‖f m‖≤C*(P/m)*(1+Real.log N)*P^(4*δ)*(Z+arcFactor (P/m) ((m:ℝ)^4*α) b r) := by
      dsimp only [f];rw [norm_mul];simp_rw [hphase]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hu m hm)).trans hs
    apply hsub.trans
    have hV₀ := div_pos hp₀ hm₀
    have hcoeff := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hL N hN₁ hNP).2 (mul_nonneg hC.le hV₀.le))
      (Real.rpow_nonneg hp₀.le (4*δ))
    have hside := add_le_add (le_refl Z) hh
    have hbound := mul_le_mul hcoeff hside (add_nonneg hZ (arcFactor_nonneg ..))
      (mul_nonneg (mul_nonneg (mul_nonneg hC.le hV₀.le) (zero_le_one.trans hT)) (Real.rpow_nonneg hp₀.le _))
    convert hbound using 1 <;> dsimp [D,Z] <;> ring
  have hh := havg f hq hM hp₀.le (mul_nonneg hD.le (mul_nonneg (by positivity) hZ)) hD.le hf
  have hQ4 : (q:ℝ)≤P^4 := hqP.trans (by rw [←Real.rpow_natCast];apply Real.rpow_le_rpow_of_exponent_le hp₁;norm_num)
  have hqδ := center_power hp₁ (Nat.cast_nonneg q) hQ4 hδ.le
  have hPδ : 1≤P^(4*δ) := Real.one_le_rpow hp₁ (by linarith)
  let W := arcFactor P α a q
  have hW : 0≤W := arcFactor_nonneg ..
  have hcoef : D*((1+4^256)*Z)+B*D*(q:ℝ)^δ*W ≤ D*((1+4^256+B)*P^(4*δ)*(Z+W)) := by
    have h₁ := mul_le_mul_of_nonneg_right hPδ (mul_nonneg (by positivity : (0:ℝ)≤1+4^256) hZ)
    have h₂ := mul_le_mul_of_nonneg_right hqδ (mul_nonneg hB.le hW)
    have h₃ := mul_nonneg (Real.rpow_nonneg hp₀.le (4*δ)) (add_nonneg (mul_nonneg hB.le hZ)
      (mul_nonneg (by positivity : (0:ℝ)≤1+4^256) hW))
    have hnum : (1+4^256)*Z+B*(q:ℝ)^δ*W ≤ (1+4^256+B)*P^(4*δ)*(Z+W) := by nlinarith only [h₁,h₂,h₃]
    convert mul_le_mul_of_nonneg_left hnum hD.le using 1 <;> ring
  have hd := mul_le_mul (mul_le_mul_of_nonneg_left (hL M hM₁ hMP).2 hp₀.le) hcoef
    (add_nonneg (mul_nonneg hD.le (mul_nonneg (by positivity) hZ)) (mul_nonneg
      (mul_nonneg (mul_nonneg hB.le hD.le) (Real.rpow_nonneg (Nat.cast_nonneg q) _)) hW))
    (mul_nonneg hp₀.le (zero_le_one.trans hT))
  have hlogs : T^2≤L₀*P^(ε/2) := (pow_le_pow_right₀ hT (by decide : 2≤4)).trans (hlog P hp)
  have heq : P*P^(4*δ)*P^(4*δ)*P^(ε/2)=P^(1+ε) := by
    conv_lhs => enter [1,1,1];rw [←Real.rpow_one P]
    rw [←Real.rpow_add hp₀,←Real.rpow_add hp₀,←Real.rpow_add hp₀]
    congr 1;dsimp [δ];ring
  apply hh.trans (hd.trans _)
  have hsf := mul_le_mul_of_nonneg_left hlogs (by positivity [add_nonneg hZ hW] :
    0≤C*(1+4^256+B)*P*P^(4*δ)*P^(4*δ)*(Z+W))
  rw [←heq]
  convert hsf using 1 <;> dsimp [D,K,Z,W] <;> ring

/-- All Kumchev denominators satisfy Case 1 when the first weighted variable
is at most P^(67/168). -/
theorem case_one_for_all_centers {P M q : ℝ} (hp : 0<P) (hm : 0≤M)
    (hM : M≤P^(67/168:ℝ)) (hQ : q≤P^(47/21:ℝ)) :
    q*M^4≤P^(23/6:ℝ) := by
  have h := mul_le_mul hQ (pow_le_pow_left₀ hm hM 4) (pow_nonneg hm _) (Real.rpow_nonneg hp.le _)
  rw [←Real.rpow_mul_natCast hp.le,←Real.rpow_add hp] at h
  convert h using 1 <;> norm_num

/-- The kernel left by the mixed sum saves P^(-1/12) on the far prime arcs. -/
theorem mixed_minor_absorb {P α ε : ℝ} {a q : ℕ} (hp : 1≤P) (hq : 0<q)
    (hh : P^(1/3:ℝ)≤(q:ℝ)*(1+|α-(a:ℝ)/q| *P^4)) :
    P^(1+ε)*(P^(-(1/24):ℝ)+arcFactor P α a q)≤(1+4^256)*P^(23/24+ε) := by
  have hp₀ := zero_lt_one.trans_le hp
  have h := far_factor hq (Real.rpow_pos_of_pos hp₀ _) hh
  rw [←Real.rpow_mul hp₀.le,show (1/3:ℝ)*(-(1/4))= -(1/12) by norm_num] at h
  have h' := h.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hp (by norm_num : (-(1/12):ℝ)≤ -(1/24))) (by positivity))
  have heq : P^(1+ε)*P^(-(1/24):ℝ) = P^(23/24+ε) := by rw [←Real.rpow_add hp₀];congr 1;ring
  rw [←heq]
  convert mul_le_mul_of_nonneg_left (add_le_add (le_refl (P^(-(1/24):ℝ))) h')
    (Real.rpow_nonneg hp₀.le (1+ε)) using 1 <;> ring

end
end KawadaWooley.QuarticKumchev
end

section
namespace KawadaWooley.QuarticKumchev
open Finset QuarticWeight
open scoped Classical
noncomputable section

private theorem log_factors {P : ℝ} (hp : 2≤P) :
    ((Nat.log 2 ⌊P^(1/6:ℝ)⌋₊+1:ℕ):ℝ)≤2*(1+Real.log (2*P)) ∧
    Real.log (2*P+1)≤2*(1+Real.log (2*P)) := by
  let U := P^(1/6:ℝ)
  have hp₁ : 1≤P := by linarith
  have hU : 1≤U := Real.one_le_rpow hp₁ (by norm_num)
  have hU' : U≤P := by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hp₁ (by norm_num : (1/6:ℝ)≤1)
  have hF := Nat.floor_pos.mpr hU
  have hlog := Real.natLog_le_logb ⌊U⌋₊ 2
  simp only [Nat.cast_ofNat,Real.logb] at hlog
  have hn := (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mp hlog
  have hF' := (Nat.floor_le (zero_le_one.trans hU)).trans hU'
  have h₁ := Real.log_le_log (Nat.cast_pos.mpr hF) (hF'.trans (by linarith : P≤2*P))
  have h₂ := Real.log_le_log (by linarith : 0<2*P+1) (by nlinarith : 2*P+1≤(2*P)^2)
  rw [Real.log_pow] at h₂
  norm_num only [Nat.cast_ofNat] at h₂
  constructor
  · change ((Nat.log 2 ⌊U⌋₊+1:ℕ):ℝ)≤_
    push_cast
    have hN : 0≤(Nat.log 2 ⌊U⌋₊:ℝ) := by positivity
    nlinarith only [hn,h₁,mul_nonneg hN (sub_nonneg.mpr (by linarith only [Real.log_two_gt_d9] : (1/2:ℝ)≤Real.log 2))]
  · linarith only [h₂]

/-- Above the Case 1 transition both q≥M and q≥P^(1/6) follow with room. -/
theorem case_two_modulus {P H q : ℝ} (hp : 1≤P) (hH : 0<H)
    (hH' : H≤P^(29/56:ℝ)) (hcase : P^(23/6:ℝ)≤q*H^4) :
    H≤q ∧ P^(1/6:ℝ)≤q := by
  have hp₀ := zero_lt_one.trans_le hp
  have h₁ := pow_le_pow_left₀ hH.le hH' 4
  have h₂ := pow_le_pow_left₀ hH.le hH' 5
  have h₃ : H^5≤P^(23/6:ℝ) := h₂.trans (by
    rw [←Real.rpow_mul_natCast hp₀.le]
    apply Real.rpow_le_rpow_of_exponent_le hp;norm_num)
  have h₄ : P^(1/6:ℝ)*H^4≤P^(23/6:ℝ) :=
    (mul_le_mul_of_nonneg_left h₁ (Real.rpow_nonneg hp₀.le _)).trans (by
      rw [←Real.rpow_mul_natCast hp₀.le,←Real.rpow_add hp₀]
      apply Real.rpow_le_rpow_of_exponent_le hp;norm_num)
  constructor
  · apply (mul_le_mul_iff_of_pos_right (pow_pos hH 4)).mp
    convert h₃.trans hcase using 1 <;> ring
  · exact (mul_le_mul_iff_of_pos_right (pow_pos hH 4)).mp (h₄.trans hcase)

private theorem near_coefficient {P A : ℝ} {q : ℕ} (hp : 2≤P) (hq : 0<q)
    (hA : 0≤A) (hq' : (q:ℝ)≤P^4) :
    ((Nat.log 2 ⌊P^(1/6:ℝ)⌋₊+1:ℕ):ℝ)^2*((q:ℝ)^A*Real.log (2*P+1))^(1/4:ℝ) ≤
      8*(1+Real.log (2*P))^3*P^(4*A) := by
  let T := 1+Real.log (2*P)
  have hp₁ : 1≤P := by linarith
  have hT : 1≤T := le_add_of_nonneg_right (Real.log_nonneg (by linarith))
  have hq₁ : 1≤(q:ℝ) := by exact_mod_cast hq
  have hqA := center_power hp₁ (Nat.cast_nonneg q) hq' hA
  have hQ := Real.one_le_rpow hp₁ (show 0≤4*A by positivity)
  have hL := log_factors hp
  have hc := mul_le_mul hqA hL.2 (Real.log_nonneg (by linarith)) (Real.rpow_nonneg (zero_le_one.trans hp₁) _)
  have hbase : 1≤P^(4*A)*(2*T) := one_le_mul_of_one_le_of_one_le hQ (by linarith)
  have hf := (Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hq₁) _) (Real.log_nonneg (by linarith))) hc
    (by norm_num : (0:ℝ)≤1/4)).trans (by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hbase (by norm_num : (1/4:ℝ)≤1))
  convert mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hL.1 2) hf
    (Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.log_nonneg (by linarith))) _) (sq_nonneg (2*T)) using 1 <;> (try dsimp [T]) <;> ring

set_option maxRecDepth 6000 in
/-- The sum of all local arc weights in (3.22) saves a full P^(-1/24)
in Case 2. This includes the far, degenerate and regular denominator classes. -/
theorem case_two_centers {ε : ℝ} (hε : 0<ε) :
    ∃ K : ℝ,0<K ∧ ∀ {P α : ℝ} {q a H : ℕ} (T : Finset ℕ) (r b : ℕ → ℕ),
      2≤P → 0<H → (H:ℝ)≤P^(29/56:ℝ) →
      0<q → a.Coprime q → (q:ℝ)≤P^(47/21:ℝ) → |(q:ℝ)*α-a|≤1/P^(47/21:ℝ) →
      P^(23/6:ℝ)≤(q:ℝ)*(H:ℝ)^4 → T⊆Icc 1 H → (∀ m ∈ T,0<r m) →
      (∑ m ∈ T,arcFactor (P/m) ((m:ℝ)^4*α) (b m) (r m)) ≤ K*(H:ℝ)*P^(ε-1/24) := by
  let δ := ε/8
  have hδ : 0<δ := by dsimp [δ];positivity
  obtain ⟨C,hC,hnear⟩ := near_nondegenerate hδ
  obtain ⟨B,hB,hdiv⟩ := AnalyticNumberTheory.ExponentialSums.card_divisors_le_rpow hδ
  obtain ⟨L,hL,hlog⟩ := Vaughan.typeI_log_absorb (half_pos hε)
  let K := (4^256+4^256*B+8*C)*L
  refine ⟨K,by dsimp [K];positivity,?_⟩
  intro P α q a H T r b hp hH hH' hq hc hqP he hcase hT hr
  have hp₁ : 1≤P := by linarith
  have hp₀ := zero_lt_one.trans_le hp₁
  have hH₀ := Nat.cast_pos (α := ℝ).mpr hH
  have hq₀ := Nat.cast_pos (α := ℝ).mpr hq
  have hlim := case_two_modulus hp₁ hH₀ hH' hcase
  have hq4 : (q:ℝ)≤P^4 := hqP.trans (by
    rw [←Real.rpow_natCast];apply Real.rpow_le_rpow_of_exponent_le hp₁;norm_num)
  have hqδ := center_power hp₁ hq₀.le hq4 hδ.le
  let f (m : ℕ) := arcFactor (P/m) ((m:ℝ)^4*α) (b m) (r m)
  let D (m : ℕ) := 1+|(m:ℝ)^4*α-(b m:ℝ)/(r m)| *(P/m)^4
  let U := P^(1/6:ℝ)
  let F (m : ℕ) := U≤(r m:ℝ)*D m
  let G (m : ℕ) := q∣(r m)*(m.gcd q)^4
  let A := T.filter (fun m => ¬F m)
  let V := A.filter (fun m => ¬G m)
  let Y := 1+Real.log (2*P)
  let Z := P^(-(1/24):ℝ)
  let X := (H:ℝ)*Z
  let W := Y^4*P^(4*δ)*X
  have hU : 0<U := Real.rpow_pos_of_pos hp₀ _
  have hY : 1≤Y := le_add_of_nonneg_right (Real.log_nonneg (by linarith))
  have hPow : 1≤P^(4*δ) := Real.one_le_rpow hp₁ (by positivity)
  have hZ : 0≤Z := Real.rpow_nonneg hp₀.le _
  have hX : 0≤X := mul_nonneg hH₀.le hZ
  have hw : X≤W := le_mul_of_one_le_left hX (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hY) hPow)
  have hX2 : Y*P^(4*δ)*X≤W := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_self_pow₀ hY (by decide : 4≠0)) (zero_le_one.trans hPow)) hX
  have hX3 : Y^3*P^(4*δ)*X≤W := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hY (by decide : 3≤4)) (zero_le_one.trans hPow)) hX
  have hsubA : A⊆T := filter_subset ..
  have hsubV : V⊆A := filter_subset ..
  have hcast : U^(-(1/4):ℝ)=Z := by
    dsimp [U,Z];rw [←Real.rpow_mul hp₀.le];congr 1;norm_num
  have hfar : (∑ m ∈ T.filter F,f m)≤4^256*W := by
    have hbound (m : ℕ) (hm : m∈T.filter F) : f m≤4^256*Z := by
      simpa only [hcast] using far_factor (hr m (mem_filter.mp hm).1) hU (mem_filter.mp hm).2
    have hcard : ((T.filter F).card:ℝ)≤H := by
      exact_mod_cast (card_le_card ((filter_subset F T).trans hT)).trans_eq (by simp)
    calc _ ≤ ∑ _ ∈ T.filter F,4^256*Z := sum_le_sum hbound
         _ ≤ 4^256*X := by
           rw [sum_const,nsmul_eq_mul]
           convert mul_le_mul_of_nonneg_right hcard (show 0≤4^256*Z by positivity) using 1 <;> (try dsimp [X]) <;> ring
         _ ≤ _ := mul_le_mul_of_nonneg_left hw (by positivity)
  have hdeg : (∑ m ∈ A.filter G,f m)≤4^256*B*W := by
    let S := A.filter G
    have hS : S⊆T := (filter_subset ..).trans hsubA
    have hsum := degenerate_sum hq (hS.trans hT) (fun m hm => ⟨hr m (hS hm),(mem_filter.mp hm).2⟩)
    have h0 : (∑ m ∈ S,f m)≤(H:ℝ)*∑ m ∈ S,w4 (r m)/(m:ℝ) := by
      rw [mul_sum]
      apply sum_le_sum
      intro m hm
      have hmH := mem_Icc.mp (hT (hS hm))
      have hm₀ := Nat.cast_pos (α := ℝ).mpr hmH.1
      have hD : 1≤D m := le_add_of_nonneg_right (by positivity)
      have h₁ : f m≤w4 (r m) := div_le_self (w4_nonneg _) hD
      apply h₁.trans
      rw [←mul_div_assoc,le_div_iff₀ hm₀,mul_comm]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hmH.2) (w4_nonneg _)
    have hqZ : (q:ℝ)^(-(1/4):ℝ)≤Z := (Real.rpow_le_rpow_of_nonpos hU hlim.2 (by norm_num)).trans_eq hcast
    have hHP : (H:ℝ)≤P := hH'.trans (by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hp₁ (by norm_num : (29/56:ℝ)≤1))
    have hhlog : 1+Real.log H≤Y := by exact add_le_add le_rfl (Real.log_le_log hH₀ (by linarith))
    have hτ := (hdiv q hq).trans (mul_le_mul_of_nonneg_left hqδ hB.le)
    have hbig := mul_le_mul (mul_le_mul hqZ hτ (Nat.cast_nonneg _) hZ) hhlog
      (by linarith only [Real.log_natCast_nonneg H]) (by positivity)
    apply (h0.trans (mul_le_mul_of_nonneg_left hsum hH₀.le)).trans
    calc _ ≤ 4^256*B*(Y*P^(4*δ)*X) := by
                convert mul_le_mul_of_nonneg_left hbig (show 0≤4^256*(H:ℝ) by positivity) using 1 <;> (try dsimp [X]) <;> ring
         _ ≤ _ := mul_le_mul_of_nonneg_left hX2 (by positivity)
  have hreg : (∑ m ∈ V,f m)≤8*C*W := by
    have h := hnear V r b hp₁ hH hH' hq hc (Nat.cast_le.mp hlim.1) hqP he
      (hsubV.trans (hsubA.trans hT)) (fun m hm => ⟨hr m (hsubA (hsubV hm)),(mem_filter.mp hm).2⟩)
      (fun m hm => le_of_lt (lt_of_not_ge (mem_filter.mp (hsubV hm)).2))
    have hcoef := near_coefficient hp hq hδ.le hq4
    apply h.trans
    calc _ ≤ 8*C*(Y^3*P^(4*δ)*X) := by
                convert mul_le_mul_of_nonneg_right hcoef (mul_nonneg hC.le hX) using 1 <;> (try dsimp [X,Y,Z]) <;> ring
         _ ≤ _ := mul_le_mul_of_nonneg_left hX3 (by positivity)
  have hsum : (∑ m ∈ T,f m)≤(4^256+4^256*B+8*C)*W := by
    rw [←sum_filter_add_sum_filter_not T F f,←show A=T.filter (fun m => ¬F m) from rfl,
      ←sum_filter_add_sum_filter_not A G f]
    linarith only [hfar,hdeg,hreg]
  apply hsum.trans
  have ex : P^(ε/2)*P^(4*δ)*Z=P^(ε-1/24) := by
    dsimp [Z];rw [←Real.rpow_add hp₀,←Real.rpow_add hp₀];congr 1;dsimp [δ];ring
  have hl := mul_le_mul_of_nonneg_right (hlog P hp)
    (show 0≤(4^256+4^256*B+8*C)*P^(4*δ)*X by positivity)
  rw [←ex]
  convert hl using 1 <;> (try dsimp [K,W,X,Y]) <;> ring

end
end KawadaWooley.QuarticKumchev
end

section
namespace KawadaWooley.QuarticKumchev
open Finset QuarticWeight
open scoped Classical
open AnalyticNumberTheory.ExponentialSums
noncomputable section

set_option maxRecDepth 6000 in
/-- Kumchev (2006), Lemma 3.2, Case 2: the genuine trilinear sum on a
dyadic first variable saves P^(1/24) uniformly over the rational approximants. -/
theorem mixed_case_two {ε : ℝ} (hε : 0<ε) :
    ∃ K : ℝ,0<K ∧ ∀ {P α : ℝ} {q a M N : ℕ} (u v : ℕ → ℂ) (A L : ℕ → ℕ → ℕ),
      2≤P → 0≤α → 0<q → a.Coprime q → (q:ℝ)≤P^(47/21:ℝ) →
      |(q:ℝ)*α-a|≤1/P^(47/21:ℝ) → 2≤M → 2≤N →
      (M:ℝ)*(N:ℝ)≤P^(2/3:ℝ) → (M:ℝ)*(N:ℝ)^2≤P^(11/12:ℝ) →
      (M:ℝ)≤P^(29/56:ℝ) → P^(23/6:ℝ)≤(q:ℝ)*(M:ℝ)^4 →
      (∀ m ∈ Icc 1 M,‖u m‖≤1) → (∀ n ∈ Icc 1 N,‖v n‖≤1) →
      (∀ m ∈ Icc 1 M,2*m<M → u m=0) →
      (∀ m ∈ Icc 1 M,∀ n ∈ Icc 1 N,P/m/n≤(A m n:ℝ)+1 ∧
        ((A m n+L m n:ℕ):ℝ)≤2*(P/m/n)) →
      ‖∑ m ∈ Icc 1 M,u m * ∑ n ∈ Icc 1 N,v n *
        ∑ z ∈ Ioc (A m n) (A m n+L m n),e (α*((m:ℝ)*n*z)^4)‖ ≤
        K*P^(23/24+ε) := by
  let δ := ε/16
  have hδ : 0<δ := by dsimp [δ];positivity
  obtain ⟨C,hC,hinner⟩ := mixed_inner hδ
  obtain ⟨B,hB,hcenter⟩ := case_two_centers (by positivity : 0<ε/4)
  obtain ⟨J,hJ,hlog⟩ := Vaughan.typeI_log_absorb (half_pos hε)
  let K := 2*C*J*(1+B)
  refine ⟨K,by dsimp [K];positivity,?_⟩
  intro P α q a M N u v A L hp hα hq hc hqP he hM hN hMN hMN₂ hM' hcase hu hv hsmall hlim
  have hp₁ : 1≤P := by linarith
  have hp₀ := zero_lt_one.trans_le hp₁
  have hM₀ := Nat.cast_pos (α := ℝ).mpr (show 0<M by omega)
  have hN₀ := Nat.cast_pos (α := ℝ).mpr (show 0<N by omega)
  let T := (Icc 1 M).filter (fun m => M≤2*m)
  let Z := P^(-(1/24):ℝ)
  let X := P^(ε/4-1/24)
  let Y := 1+Real.log (2*P)
  let W := C*(2*P/M)*Y*P^(4*δ)
  have hZ : 0≤Z := Real.rpow_nonneg hp₀.le _
  have hX : 0≤X := Real.rpow_nonneg hp₀.le _
  have hY : 1≤Y := le_add_of_nonneg_right (Real.log_nonneg (by linarith))
  have hW : 0≤W := by dsimp [W];positivity
  let f (m : ℕ) := u m * ∑ n ∈ Icc 1 N,v n *
    ∑ z ∈ Ioc (A m n) (A m n+L m n),e (α*((m:ℝ)*n*z)^4)
  have hT : T⊆Icc 1 M := filter_subset ..
  have hrow (m : ℕ) (hm : m∈T) : ∃ b r : ℕ,0<r ∧
      ‖f m‖ ≤ W*(Z+arcFactor (P/m) ((m:ℝ)^4*α) b r) := by
    have hmM := mem_Icc.mp (hT hm)
    have hm₁ : 1≤(m:ℝ) := by exact_mod_cast hmM.1
    have hm₀ := zero_lt_one.trans_le hm₁
    have hm' := Nat.cast_le (α := ℝ).mpr hmM.2
    have hs := mixed_row_ranges hp₀ hm₀ hN₀
      ((mul_le_mul_of_nonneg_right hm' hN₀.le).trans hMN)
      ((mul_le_mul_of_nonneg_right hm' (sq_nonneg (N:ℝ))).trans hMN₂)
    obtain ⟨b,r,hr,_,_,hh⟩ := hinner v (A m) (L m) hp₁ (show 0≤(m:ℝ)^4*α by positivity)
      (div_le_self hp₀.le hm₁) hN hs.1 hs.2 hv (hlim m (hT hm))
    refine ⟨b,r,hr,?_⟩
    have hphase (n z : ℕ) : α*((m:ℝ)*n*z)^4=(n:ℝ)^4*((m:ℝ)^4*α)*(z:ℝ)^4 := by ring
    have hV : P/(m:ℝ)≤2*P/M := by
      apply (div_le_div_iff₀ hm₀ hM₀).mpr
      have h := Nat.cast_le (α := ℝ).mpr (mem_filter.mp hm).2
      push_cast at h
      linarith only [mul_le_mul_of_nonneg_left h hp₀.le]
    have hNP : (N:ℝ)≤P := by
      apply (le_mul_of_one_le_left hN₀.le (by exact_mod_cast (show 1≤M by omega))).trans (hMN.trans _)
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hp₁ (by norm_num : (2/3:ℝ)≤1)
    have hL : 1+Real.log N≤Y := by exact add_le_add le_rfl (Real.log_le_log hN₀ (by linarith))
    have hcoeff := mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_left hV hC.le) hL (by linarith only [Real.log_natCast_nonneg N]) (by positivity))
      (Real.rpow_nonneg hp₀.le (4*δ))
    dsimp only [f];rw [norm_mul];simp_rw [hphase]
    apply (mul_le_of_le_one_left (norm_nonneg _) (hu m (hT hm))).trans (hh.trans _)
    exact mul_le_mul_of_nonneg_right hcoeff (add_nonneg hZ (arcFactor_nonneg ..))
  choose! b r hr hb using hrow
  let g (m : ℕ) := arcFactor (P/m) ((m:ℝ)^4*α) (b m) (r m)
  have hmass := hcenter T r b hp (by omega : 0<M) hM' hq hc hqP he hcase hT hr
  have hcard : (T.card:ℝ)≤M := by exact_mod_cast (card_le_card hT).trans_eq (by simp)
  have hZX : Z≤X := Real.rpow_le_rpow_of_exponent_le hp₁ (by linarith)
  have hsT : (∑ m ∈ T,(Z+g m))≤(1+B)*(M:ℝ)*X := by
    rw [sum_add_distrib,sum_const,nsmul_eq_mul]
    have h := add_le_add (mul_le_mul hcard hZX hZ hM₀.le) hmass
    convert h using 1 <;> (try dsimp [g,X]) <;> ring
  have heq : P*P^(4*δ)*P^(ε/2)*X=P^(23/24+ε) := by
    dsimp [X];conv_lhs => enter [1,1,1];rw [←Real.rpow_one P]
    rw [←Real.rpow_add hp₀,←Real.rpow_add hp₀,←Real.rpow_add hp₀];congr 1;dsimp [δ];ring
  have hf : (∑ m ∈ Icc 1 M,f m)=∑ m ∈ T,f m := (sum_subset hT (fun m hm hnot => by
    have hlt : 2*m<M := by
      by_contra! h
      exact hnot (mem_filter.mpr ⟨hm,h⟩)
    simp [f,hsmall m hm hlt])).symm
  change ‖∑ m ∈ Icc 1 M,f m‖≤_
  rw [hf]
  have hsum := (norm_sum_le T f).trans (sum_le_sum hb)
  rw [←mul_sum] at hsum
  have hbound := hsum.trans (mul_le_mul_of_nonneg_left hsT hW)
  have hl : Y≤J*P^(ε/2) := (le_self_pow₀ hY (by decide : 4≠0)).trans (hlog P hp)
  apply hbound.trans
  rw [←heq]
  have h := mul_le_mul_of_nonneg_left hl (show 0≤2*C*(1+B)*P*P^(4*δ)*X by positivity)
  convert h using 1 <;> (try dsimp [W,K]) <;> field_simp <;> ring

/-- The mixed trilinear estimate of Lemma 3.2 for k=4 and ρ=1/24,
uniform with respect to the rational denominator throughout (3.18). -/
theorem mixed_trilinear {ε : ℝ} (hε : 0<ε) :
    ∃ K : ℝ,0<K ∧ ∀ {P α : ℝ} {q a M N : ℕ} (u v : ℕ → ℂ) (A L : ℕ → ℕ → ℕ),
      2≤P → 0≤α → 0<q → a.Coprime q → (q:ℝ)≤P^(47/21:ℝ) →
      |(q:ℝ)*α-a|≤1/P^(47/21:ℝ) → 2≤M → 2≤N →
      (M:ℝ)*(N:ℝ)≤P^(2/3:ℝ) → (M:ℝ)*(N:ℝ)^2≤P^(11/12:ℝ) →
      (M:ℝ)≤P^(29/56:ℝ) → (∀ m ∈ Icc 1 M,‖u m‖≤1) → (∀ n ∈ Icc 1 N,‖v n‖≤1) →
      (∀ m ∈ Icc 1 M,2*m<M → u m=0) →
      (∀ m ∈ Icc 1 M,∀ n ∈ Icc 1 N,P/m/n≤(A m n:ℝ)+1 ∧ ((A m n+L m n:ℕ):ℝ)≤2*(P/m/n)) →
      ‖∑ m ∈ Icc 1 M,u m * ∑ n ∈ Icc 1 N,v n *
        ∑ z ∈ Ioc (A m n) (A m n+L m n),e (α*((m:ℝ)*n*z)^4)‖ ≤
        K*P^(1+ε)*(P^(-(1/24):ℝ)+arcFactor P α a q) := by
  obtain ⟨B,hB,h₁⟩ := mixed_case_one hε
  obtain ⟨C,hC,h₂⟩ := mixed_case_two hε
  refine ⟨max B C,hB.trans_le (le_max_left ..),?_⟩
  intro P α q a M N u v A L hp hα hq hc hqP he hM hN hMN hMN₂ hMhi hu hv hs hlim
  have hp₀ : 0<P := by linarith
  have hZ := Real.rpow_nonneg hp₀.le (-(1/24):ℝ)
  have hW := arcFactor_nonneg P α a q
  by_cases h : (q:ℝ)*(M:ℝ)^4≤P^(23/6:ℝ)
  · exact (h₁ u v A L hp hα hq hc hqP he hM hN hMN hMN₂ hMhi h hu hv hlim).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left B C) (Real.rpow_nonneg hp₀.le _)) (add_nonneg hZ hW))
  · apply (h₂ u v A L hp hα hq hc hqP he hM hN hMN hMN₂ hMhi (le_of_not_ge h) hu hv hs hlim).trans
    have hex : P^(23/24+ε)=P^(1+ε)*P^(-(1/24):ℝ) := by rw [←Real.rpow_add hp₀];congr 1;ring
    rw [hex,←mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right B C) (Real.rpow_nonneg hp₀.le _))
      (le_add_of_nonneg_right hW) hZ (mul_nonneg (hC.trans_le (le_max_right ..)).le (Real.rpow_nonneg hp₀.le _))

end
end KawadaWooley.QuarticKumchev
end

section
namespace KawadaWooley.QuarticKumchev
open Finset
open AnalyticNumberTheory.ExponentialSums
noncomputable section

private def lower (x : ℝ) (A : ℕ) := min ⌊2*x⌋₊ (max A ⌊x⌋₊)
private def length (x : ℝ) (A B : ℕ) := min B ⌊2*x⌋₊-lower x A

private theorem endpoints {x : ℝ} (hx : 0≤x) (A B : ℕ) :
    x≤(lower x A:ℝ)+1 ∧ ((lower x A+length x A B:ℕ):ℝ)≤2*x := by
  have hle := Nat.floor_mono (by linarith : x≤2*x)
  have hlo : ⌊x⌋₊≤lower x A := le_min hle (le_max_right ..)
  have h₁ := Nat.lt_floor_add_one x
  have htop : lower x A+length x A B≤⌊2*x⌋₊ := by
    dsimp [length,lower]
    omega
  exact ⟨by linarith only [h₁,Nat.cast_le (α := ℝ).mpr hlo],
    (Nat.cast_le.mpr htop).trans (Nat.floor_le (by positivity))⟩

/-- Intersect the integer range with the exact product window P<mnx≤2P.
The expression also handles an empty intersection. -/
theorem product_window {P : ℝ} {m n : ℕ} (hp : 0≤P) (hm : 0 < m) (hn : 0 < n) (A B : ℕ) :
    Ioc (lower (P/m/n) A) (lower (P/m/n) A+length (P/m/n) A B) =
      (Ioc A B).filter (fun z : ℕ => P<(m:ℝ)*n*z ∧ (m:ℝ)*n*z≤2*P) := by
  let X := P/m/n
  have hm₀ := Nat.cast_pos (α := ℝ).mpr hm
  have hn₀ := Nat.cast_pos (α := ℝ).mpr hn
  have hX : 0≤X := div_nonneg (div_nonneg hp hm₀.le) hn₀.le
  ext z
  have hz : (⌊X⌋₊<z) ↔ P<(m:ℝ)*n*z := by
    rw [Nat.floor_lt hX]
    dsimp only [X]
    rw [div_lt_iff₀ hn₀,div_lt_iff₀ hm₀]
    ring_nf
  have hz' : z≤⌊2*X⌋₊ ↔ (m:ℝ)*n*z≤2*P := by
    rw [Nat.le_floor_iff (mul_nonneg (by norm_num) hX)]
    have he : 2*X=(2*P)/m/n := by dsimp [X];ring
    rw [he,le_div_iff₀ hn₀,le_div_iff₀ hm₀];ring_nf
  change z∈Ioc (lower X A) (lower X A+length X A B) ↔ _
  simp only [mem_filter,mem_Ioc]
  dsimp [length,lower]
  constructor
  · rintro ⟨h₁,h₂⟩
    have ha : A<z := by omega
    exact ⟨⟨ha,by omega⟩,hz.mp (by omega),hz'.mp (by omega)⟩
  · rintro ⟨⟨ha,hb⟩,h₁,h₂⟩
    have := hz.mpr h₁
    have := hz'.mpr h₂
    omega

/-- Quartic mixed estimate on the actual integer product window of Lemma 3.2.
The third variable may lie in any additional interval (A(m,n),B(m,n)]. -/
theorem mixed_product_window {ε : ℝ} (hε : 0<ε) :
    ∃ K : ℝ,0<K ∧ ∀ {P α : ℝ} {q a M N : ℕ} (u v : ℕ → ℂ) (A B : ℕ → ℕ → ℕ),
      2≤P → 0≤α → 0<q → a.Coprime q → (q:ℝ)≤P^(47/21:ℝ) →
      |(q:ℝ)*α-a|≤1/P^(47/21:ℝ) → 2≤M → 2≤N →
      (M:ℝ)*(N:ℝ)≤P^(2/3:ℝ) → (M:ℝ)*(N:ℝ)^2≤P^(11/12:ℝ) →
      (M:ℝ)≤P^(29/56:ℝ) → (∀ m ∈ Icc 1 M,‖u m‖≤1) → (∀ n ∈ Icc 1 N,‖v n‖≤1) →
      (∀ m ∈ Icc 1 M,2*m<M → u m=0) →
      ‖∑ m ∈ Icc 1 M,u m * ∑ n ∈ Icc 1 N,v n *
        ∑ z ∈ (Ioc (A m n) (B m n)).filter (fun z : ℕ => P<(m:ℝ)*n*z ∧ (m:ℝ)*n*z≤2*P),e (α*((m:ℝ)*n*z)^4)‖ ≤
        K*P^(1+ε)*(P^(-(1/24):ℝ)+arcFactor P α a q) := by
  obtain ⟨K,hK,h⟩ := mixed_trilinear hε
  refine ⟨K,hK,?_⟩
  intro P α q a M N u v A B hp hα hq hc hqP he hM hN hMN hMN₂ hMhi hu hv hs
  let X (m n : ℕ) := P/m/n
  have hh := h u v (fun m n => lower (X m n) (A m n)) (fun m n => length (X m n) (A m n) (B m n))
    hp hα hq hc hqP he hM hN hMN hMN₂ hMhi hu hv hs
    (fun m _ n _ => endpoints (div_nonneg (div_nonneg (by linarith : 0≤P) (Nat.cast_nonneg m)) (Nat.cast_nonneg n)) (A m n) (B m n))
  convert hh using 1
  congr 1
  apply sum_congr rfl
  intro m hm
  congr 1
  apply sum_congr rfl
  intro n hn
  congr 1
  rw [←product_window (P := P) (by linarith) (mem_Icc.mp hm).1 (mem_Icc.mp hn).1 (A m n) (B m n)]

end
end KawadaWooley.QuarticKumchev
end

section
namespace KawadaWooley.QuarticKumchev
open Finset ArithmeticFunction
open AnalyticNumberTheory.ExponentialSums
noncomputable section

/-- The contribution of divisors d≤P^(1/12) in the proof of Kumchev's
Lemma 3.3, with its actual Möbius coefficient, a freely chosen primorial and
the two quotient endpoints that enforce L<dx≤U. -/
theorem small_sieve_windows {ε : ℝ} (hε : 0<ε) :
    ∃ K : ℝ,0<K ∧ ∀ {P α : ℝ} {q a M D : ℕ} (u : ℕ → ℂ) (s : ℕ) (A B : ℕ→ℕ→ℕ),
      2≤P → 0≤α → 0<q → a.Coprime q → (q:ℝ)≤P^(47/21:ℝ) →
      |(q:ℝ)*α-a|≤1/P^(47/21:ℝ) → 2≤M → 2≤D →
      (M:ℝ)≤P^(29/56:ℝ) → (D:ℝ)≤P^(1/12:ℝ) →
      (∀ m ∈ Icc 1 M,‖u m‖≤1) → (∀ m ∈ Icc 1 M,2*m<M → u m=0) →
      ‖∑ m ∈ Icc 1 M,u m * ∑ d ∈ (Icc 1 D).filter (fun d => d∣s),(moebius d:ℂ) *
        ∑ z ∈ (Ioc (A m d) (B m d)).filter (fun z : ℕ => P<(m:ℝ)*d*z ∧ (m:ℝ)*d*z≤2*P),e (α*((m:ℝ)*d*z)^4)‖ ≤
        K*P^(1+ε)*(P^(-(1/24):ℝ)+arcFactor P α a q) := by
  obtain ⟨K,hK,h⟩ := mixed_product_window hε
  refine ⟨K,hK,?_⟩
  intro P α q a M D u s A B hp hα hq hc hqP he hM hD hMhi hDhi hu hs
  have hp₁ : 1≤P := by linarith
  have hp₀ := zero_lt_one.trans_le hp₁
  have h₁ := mul_le_mul hMhi hDhi (Nat.cast_nonneg D) (Real.rpow_nonneg hp₀.le _)
  rw [←Real.rpow_add hp₀] at h₁
  have h₂ := mul_le_mul hMhi (pow_le_pow_left₀ (Nat.cast_nonneg D) hDhi 2) (sq_nonneg _) (Real.rpow_nonneg hp₀.le _)
  rw [←Real.rpow_mul_natCast hp₀.le,←Real.rpow_add hp₀] at h₂
  let v (d : ℕ) : ℂ := if d∣s then (moebius d:ℂ) else 0
  have hv (d : ℕ) (_ : d∈Icc 1 D) : ‖v d‖≤1 := by
    dsimp only [v]
    split_ifs
    · rw [Complex.norm_intCast,←Int.cast_abs];exact_mod_cast (abs_moebius_le_one (n := d))
    · simp
  have hh := h u v A B hp hα hq hc hqP he hM hD
    (h₁.trans (Real.rpow_le_rpow_of_exponent_le hp₁ (by norm_num))) (h₂.trans (Real.rpow_le_rpow_of_exponent_le hp₁ (by norm_num)))
    hMhi hu hv hs
  convert hh using 1
  congr 1
  apply sum_congr rfl
  intro m _
  congr 1
  simp only [sum_filter,v,ite_mul,zero_mul]

theorem small_sieve_divisors {ε : ℝ} (hε : 0<ε) :
    ∃ K : ℝ,0<K ∧ ∀ {P α : ℝ} {q a M D : ℕ} (u : ℕ → ℂ) (s L U : ℕ),
      2≤P → 0≤α → 0<q → a.Coprime q → (q:ℝ)≤P^(47/21:ℝ) →
      |(q:ℝ)*α-a|≤1/P^(47/21:ℝ) → 2≤M → 2≤D →
      (M:ℝ)≤P^(29/56:ℝ) → (D:ℝ)≤P^(1/12:ℝ) →
      (∀ m ∈ Icc 1 M,‖u m‖≤1) → (∀ m ∈ Icc 1 M,2*m<M → u m=0) →
      ‖∑ m ∈ Icc 1 M,u m * ∑ d ∈ (Icc 1 D).filter (fun d => d∣s),(moebius d:ℂ) *
        ∑ z ∈ (Ioc (L/d) (U/d)).filter (fun z : ℕ => P<(m:ℝ)*d*z ∧ (m:ℝ)*d*z≤2*P),e (α*((m:ℝ)*d*z)^4)‖ ≤
        K*P^(1+ε)*(P^(-(1/24):ℝ)+arcFactor P α a q) := by
  obtain ⟨K,hK,h⟩ := small_sieve_windows hε
  exact ⟨K,hK,fun u s L U => h u s (fun _ d => L/d) (fun _ d => U/d)⟩

end
end KawadaWooley.QuarticKumchev
end

section
namespace KawadaWooley.QuarticKumchev
open Finset ArithmeticFunction Vaughan QuarticShift AnalyticNumberTheory.ExponentialSums
open scoped Classical
noncomputable section

def smallRow (P α : ℝ) (s D : ℕ) (A B : ℕ→ℕ→ℕ) (m : ℕ) :=
  ∑ d ∈ (Icc 1 D).filter (fun d => d∣s),(moebius d:ℂ) *
    ∑ z ∈ (Ioc (A m d) (B m d)).filter (fun z : ℕ => P<(m:ℝ)*d*z ∧ (m:ℝ)*d*z≤2*P),
      e (α*((m:ℝ)*d*z)^4)

/-- On the high arcs the small sieve divisors allow row-dependent cutoffs,
including the Buchstab restriction p≤dj. Summation here includes every
dyadic row block, the singleton m=1 and a truncated final block. -/
theorem small_divisor_global {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ,0<C ∧ ∀ {P α : ℝ} {q a D Y : ℕ} (S : Finset ℕ) (u : ℕ→ℂ) (s : ℕ) (A B : ℕ→ℕ→ℕ),
      4096≤P → 0≤α → 0<q → a.Coprime q → (q:ℝ)≤P^(47/21:ℝ) → |(q:ℝ)*α-a|<1/P^(47/21:ℝ) →
      P^(1/3:ℝ)≤height P α a q → 2≤D → (D:ℝ)≤P^(1/12:ℝ) → 2≤Y → (Y:ℝ)≤P^(29/56:ℝ) →
      S⊆Icc 1 Y → (∀ m∈S,‖u m‖≤1) →
      ‖∑ m∈S,u m*smallRow P α s D A B m‖ ≤ ((Nat.log 2 Y+2:ℕ):ℝ)*(C*P^(23/24+ε)) := by
  obtain ⟨K,hK,h⟩ := small_sieve_windows hε
  let C := K*(1+4^256)
  refine ⟨C,by dsimp only [C];positivity,?_⟩
  intro P α q a D Y S u s A B hp hα hq hc hQ he hH hD hDP hY hYP hS hu
  have hp₁ : 1≤P := by linarith
  have hp₀ := zero_lt_one.trans_le hp₁
  have hW : arcFactor P α a q≤4^256*P^(-(1/24):ℝ) := by
    have heq : arcFactor P α a q=typeIIRationalWeight P α a q := by unfold arcFactor typeIIRationalWeight;rw [mul_comm (P^4)]
    rw [heq]
    exact (minor_weight hp₀ hq hH).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hp₁ (show (-(1/12):ℝ)≤-(1/24) by norm_num)) (pow_nonneg (by norm_num : (0:ℝ)≤4) _))
  have herr : K*P^(1+ε)*(P^(-(1/24):ℝ)+arcFactor P α a q)≤C*P^(23/24+ε) := by
    calc _≤K*P^(1+ε)*(P^(-(1/24):ℝ)+4^256*P^(-(1/24):ℝ)) := by gcongr
         _=C*(P^(1+ε)*P^(-(1/24):ℝ)) := by dsimp only [C];ring
         _=_ := by rw [←Real.rpow_add hp₀];congr 2;ring
  let f (n : ℕ) := if n∈S then u n*smallRow P α s D A B n else 0
  let E := C*P^(23/24+ε)
  have hE : 0≤E := by dsimp only [E,C];positivity
  have sep (V : Finset ℕ) (k : ℕ) (hk : 2≤k) (hkY : k≤Y) (hV : V⊆Icc 1 k) (hcut : ∀ n∈V,k≤2*n) :
      ‖∑ n∈V,f n‖≤E := by
    let w (n : ℕ) := if n∈V ∧ n∈S then u n else 0
    have hb := h w s A B (by linarith) hα hq hc hQ he.le hk hD ((Nat.cast_le.mpr hkY).trans hYP) hDP
      (by intro n _;by_cases hh : n∈V ∧ n∈S <;> simp [w,hh,hu n]) (by
        intro n _ hn
        have hnv : n∉V := fun hh => (not_lt_of_ge (hcut n hh)) hn
        simp [w,hnv])
    apply le_trans _ (hb.trans herr)
    apply le_of_eq;congr 1
    calc (∑ n∈V,f n) = ∑ n∈V,w n*smallRow P α s D A B n := by
           apply sum_congr rfl
           intro n hn
           by_cases hs : n∈S <;> simp [f,w,hn,hs]
         _ = ∑ n∈Icc 1 k,w n*smallRow P α s D A B n := by
           apply sum_subset hV
           intro n _ hn
           simp [w,hn]
  have h_one : ‖f 1‖≤E := by
    simpa only [sum_singleton] using sep {1} 2 (by decide) hY (by decide) (by simp)
  have hh := dyadic_window_bound f hE (X:=1) (Y:=Y) (by decide) (by
    intro m b hm hmb hbh
    exact sep (Ioc m b) b (by omega) (hbh.trans (min_le_left ..))
      (fun n hn => mem_Icc.mpr ⟨hm.trans (mem_Ioc.mp hn).1.le,(mem_Ioc.mp hn).2⟩)
      (fun n hn => by have hh := mem_Ioc.mp hn;have hb := hbh.trans (min_le_right ..);omega))
  have heq : ∑ n∈S,u n*smallRow P α s D A B n=∑ n∈Icc 1 Y,f n := by
    have hv : (Icc 1 Y).filter (fun n => n∈S)=S := by ext n;simp only [mem_filter];exact and_iff_right_of_imp (fun h => hS h)
    rw [←hv,sum_filter]
  rw [heq,←insert_left_Ioc (by omega : 1≤Y),sum_insert (by simp)]
  apply (norm_add_le ..).trans ((add_le_add h_one hh).trans_eq _)
  push_cast;dsimp only [E];ring

end
end KawadaWooley.QuarticKumchev
end

section
namespace KawadaWooley.Comparison
open Finset
open scoped Classical
noncomputable section
variable {ι κ : Type*}

private theorem coordinate_variation (S : Finset ι) (f : ι → ℝ) {B : ℝ}
    (h : ∀ A⊆S, |∑ i ∈ A,f i|≤B) : ∑ i ∈ S,|f i|≤2*B := by
  classical
  let A := S.filter fun i => 0≤f i
  let T := S.filter fun i => ¬0≤f i
  have h₁ := (le_abs_self _).trans (h A (filter_subset ..))
  have h₂ := (neg_le_abs _).trans (h T (filter_subset ..))
  have hsum : ∑ i ∈ S,|f i|=(∑ i ∈ A,f i)-(∑ i ∈ T,f i) := by
    rw [←sum_filter_add_sum_filter_not S (fun i => 0≤f i) (fun i => |f i|),sub_eq_add_neg,←sum_neg_distrib]
    congr 1
    · apply sum_congr rfl
      intro i hi
      exact abs_of_nonneg (mem_filter.mp hi).2
    · apply sum_congr rfl
      intro i hi
      exact abs_of_neg (lt_of_not_ge (mem_filter.mp hi).2)
  rw [hsum]
  linarith

private theorem multiply_subset (S : Finset ι) (f u : ι→ℂ) {B : ℝ}
    (h : ∀ A⊆S, ‖∑ i ∈ A,f i‖≤B) (hu : ∀ i∈S,‖u i‖≤1) :
    ‖∑ i∈S,u i*f i‖≤4*B := by
  have hr := coordinate_variation S (fun i => (f i).re) (B:=B) (by
    intro A hA;rw [←Complex.re_sum];exact (Complex.abs_re_le_norm _).trans (h A hA))
  have hi := coordinate_variation S (fun i => (f i).im) (B:=B) (by
    intro A hA;rw [←Complex.im_sum];exact (Complex.abs_im_le_norm _).trans (h A hA))
  calc _ ≤ ∑ i∈S,‖u i*f i‖ := norm_sum_le ..
       _ ≤ ∑ i∈S,‖f i‖ := sum_le_sum fun i hs => by rw [norm_mul];exact mul_le_of_le_one_left (norm_nonneg _) (hu i hs)
       _ ≤ ∑ i∈S,(|(f i).re|+|(f i).im|) := sum_le_sum fun i _ => Complex.norm_le_abs_re_add_abs_im _
       _ ≤ _ := by rw [sum_add_distrib];linarith

/-- Uniform cancellation on arbitrary subrectangles allows insertion of
arbitrary bounded complex coefficients on both axes. -/
theorem bounded_of_rectangles {S : Finset ι} {T : Finset κ} {F : ι→κ→ℂ} {B : ℝ}
    (h : ∀ A⊆S, ∀ V⊆T, ‖∑ i∈A,∑ j∈V,F i j‖≤B) : bounded S T F (16*B) := by
  intro u v hu hv
  have h₁ (V : Finset κ) (hV : V⊆T) : ‖∑ j∈V,∑ i∈S,u i*F i j‖≤4*B := by
    rw [sum_comm]
    simpa only [mul_sum] using multiply_subset S (fun i => ∑ j∈V,F i j) u (fun A hA => h A hA V hV) hu
  have hh := multiply_subset T (fun j => ∑ i∈S,u i*F i j) v h₁ hv
  simp only [mul_sum] at hh
  rw [sum_comm] at hh
  apply le_trans _ ((by ring : 4*(4*B)=16*B).le)
  convert hh using 1
  unfold box
  congr 1
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

/-- A moving lower cutoff B(i)<z(i)*v costs one binary logarithm, even if the
underlying sieve theorem accepts only arbitrary subsets of the two supports. -/
theorem rectangle_product_cut {S : Finset ι} {T : Finset ℕ} {F : ι→ℕ→ℂ} {B : ℝ}
    (h : ∀ A⊆S, ∀ V⊆T, ‖∑ i∈A,∑ j∈V,F i j‖≤B) (f z : ι→ℕ) (X : ℕ)
    (hz : ∀ i∈S,0<z i) (hf : ∀ i∈S,f i≤X) (hv : ∀ v∈T,v≤X) :
    ‖∑ i∈S,∑ v∈T,if f i<z i*v then F i v else 0‖≤((Nat.log 2 X+1:ℕ):ℝ)*(16*B) := by
  let l := Nat.log 2 X+1
  have hx : X<2^l := Nat.lt_pow_succ_log_self (by decide) _
  have hh := lt_mask (bounded_of_rectangles h) l (fun i => f i/z i) id
    (fun i hi => ((Nat.div_le_self ..).trans (hf i hi)).trans_lt hx) (fun v ht => (hv v ht).trans_lt hx)
  have hb := hh (fun _ => 1) (fun _ => 1) (fun _ _ => by simp) (fun _ _ => by simp)
  simp only [box,one_mul,restrict,id_eq] at hb
  apply le_trans _ hb
  apply le_of_eq
  congr 1
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro v _
  have he : f i/z i<v ↔ f i<z i*v := by rw [Nat.div_lt_iff_lt_mul (hz i hi),Nat.mul_comm v]
  by_cases hp : f i<z i*v <;> simp only [he,hp,if_true,if_false]

end
end KawadaWooley.Comparison
end

section
namespace KawadaWooley.QuarticKumchev
open Finset Bilinear
open scoped Classical
noncomputable section

/-- The moving lower endpoint in the Buchstab large-prime sum, inserted after
all medium-divisor blocks are combined. -/
theorem medium_sieve_global_ordered {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ,0<C ∧ ∀ {P α : ℝ} {q a L U s : ℕ} (T : Finset ℕ) (S : Finset (ℕ×ℕ)) (u : ℕ → ℂ) (X : ℕ),
      4096≤P → 0≤α → 0<q → a.Coprime q → (q:ℝ)≤P^(47/21:ℝ) → |(q:ℝ)*α-a|<1/P^(47/21:ℝ) →
      P^(1/3:ℝ)≤height P α a q → (∀ v ∈ T,P^(1/12:ℝ)≤v ∧ (v:ℝ)≤P^(1/3:ℝ)) →
      (∀ t ∈ S,‖u t.1‖≤1) → L≤U → (∀ t∈S,0<t.2 ∧ t.1≤X) → (∀ v∈T,v≤X) →
      ‖∑ t ∈ S,∑ v ∈ T.filter (fun v => v∣s),if t.1-1<(t.2)*v then mediumTerm L U u P α t v else 0‖ ≤
        ((Nat.log 2 X+1:ℕ):ℝ)*(16*(((Nat.log 2 ⌊P⌋₊+1:ℕ):ℝ)*(((Nat.log 2 (max (2*⌊P⌋₊) U)+2:ℕ):ℝ)^2*C*(2*P)^ε*P^(23/24+ε)*(1+Real.log (2*P))))) := by
  obtain ⟨C,hC,h⟩ := medium_sieve_global hε
  refine ⟨C,hC,?_⟩
  intro P α q a L U s T S u X hp hα hq hc hQ he hH hT hu hLU hS hV
  apply Comparison.rectangle_product_cut (F:=fun t v => mediumTerm L U u P α t v) (f:=fun t => t.1-1) (z:=fun t => t.2) (X:=X)
  · intro A hA V hV'
    have hh := h (s:=s) V A u hp hα hq hc hQ he hH
      (fun v hv => hT v (mem_filter.mp (hV' hv)).1) (fun t ht => hu t (hA ht)) hLU
    rwa [filter_eq_self.mpr (fun v hv => (mem_filter.mp (hV' hv)).2)] at hh
  · exact fun t ht => (hS t ht).1
  · exact fun t ht => (Nat.sub_le ..).trans (hS t ht).2
  · exact fun v hv => hV v (mem_filter.mp hv).1

/-- The moving lower endpoint in the Buchstab large-prime sum, inserted after
all large-divisor blocks are combined. -/
theorem large_sieve_global_ordered {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ,0<C ∧ ∀ {P α : ℝ} {q a B L U s : ℕ} (T : Finset ℕ) (S : Finset triple) (u : ℕ → ℂ) (X : ℕ),
      4096≤P → 0≤α → 0<q → a.Coprime q → (q:ℝ)≤P^(47/21:ℝ) → |(q:ℝ)*α-a|<1/P^(47/21:ℝ) →
      P^(1/3:ℝ)≤height P α a q → (∀ v ∈ T,P^(1/12:ℝ)≤v ∧ (v:ℝ)≤P^(1/3:ℝ)) →
      (∀ t ∈ S,‖u t.1‖≤1) → L≤U → (∀ t∈S,0<t.2.1*t.2.2 ∧ t.1≤X) → (∀ v∈T,v≤X) →
      ‖∑ t ∈ S,∑ v ∈ T.filter (fun v => v∣s),if t.1-1<(t.2.1*t.2.2)*v then largeTerm B L U u P α t v else 0‖ ≤
        ((Nat.log 2 X+1:ℕ):ℝ)*(16*(((Nat.log 2 ⌊P⌋₊+1:ℕ):ℝ)*(((Nat.log 2 (4*⌊P⌋₊+U+B)+2:ℕ):ℝ)^4*C*(2*P)^(2*ε)*P^(23/24+ε)*(1+Real.log (2*P))))) := by
  obtain ⟨C,hC,h⟩ := large_sieve_global hε
  refine ⟨C,hC,?_⟩
  intro P α q a B L U s T S u X hp hα hq hc hQ he hH hT hu hLU hS hV
  apply Comparison.rectangle_product_cut (F:=fun t v => largeTerm B L U u P α t v) (f:=fun t => t.1-1) (z:=fun t => t.2.1*t.2.2) (X:=X)
  · intro A hA V hV'
    have hh := h (s:=s) (B:=B) V A u hp hα hq hc hQ he hH
      (fun v hv => hT v (mem_filter.mp (hV' hv)).1) (fun t ht => hu t (hA ht)) hLU
    rwa [filter_eq_self.mpr (fun v hv => (mem_filter.mp (hV' hv)).2)] at hh
  · exact fun t ht => (hS t ht).1
  · exact fun t ht => (Nat.sub_le ..).trans (hS t ht).2
  · exact fun v hv => hV v (mem_filter.mp hv).1

end
end KawadaWooley.QuarticKumchev
end

section
noncomputable section
namespace KawadaWooley.QuarticKumchev
open Finset ArithmeticFunction
open scoped Classical

/-- In the short-divisor range, absorb the original order into the moving
lower endpoint accepted by the small-row Type I estimate. -/
theorem smallRows_ordered (M : Finset ℕ) (s D L U : ℕ) (u : ℕ→ℂ) (P α : ℝ)
    (hM : ∀ m∈M,0< m) :
    smallRows M s D L U u (fun m j => m ≤ j) P α=
      ∑ m∈M,u m*smallRow P α s D (fun m d => max (L/d) ((m-1)/d)) (fun _ d => U/d) m := by
  apply sum_congr rfl
  intro m hm
  apply congrArg (fun x : ℂ => u m*x)
  apply sum_congr rfl
  intro d hd
  apply congrArg (fun x : ℂ => (moebius d:ℂ)*x)
  have hd₀ := (mem_Icc.mp (mem_filter.mp hd).1).1
  have hm₀ := hM m hm
  let S := (Ioc (L/d) (U/d)).filter (fun k : ℕ => P<(m:ℝ)*d*k ∧ (m:ℝ)*d*k ≤ 2*P)
  trans ∑ k∈S.filter (fun k => m ≤ d*k),quarticPhaseValue α (m*(d*k))
  · conv_rhs => rw [sum_filter]
    apply sum_congr rfl
    intro k _
    by_cases hh : m ≤ d*k <;> simp [hh]
  apply sum_congr _ (fun k _ => ?_)
  · ext k
    simp only [S,mem_filter,mem_Ioc,max_lt_iff]
    have he : (m-1)/d<k ↔ m ≤ d*k := by
      rw [Nat.div_lt_iff_lt_mul hd₀,Nat.mul_comm k d]
      omega
    rw [he]
    tauto
  · unfold quarticPhaseValue
    push_cast
    rw [mul_assoc (m:ℝ) d k]
    rfl

end KawadaWooley.QuarticKumchev
end
end

section
namespace KawadaWooley.QuarticKumchev
open Filter Finset
noncomputable section

/-- The complete fixed-primorial sum on every set of outer factors through
the square-root endpoint, with the original Buchstab ordering intact. -/
theorem ordered_sieve_rows {ε : ℝ} (hε : 0<ε) :
    ∃ K : ℝ,0<K ∧ ∀ᶠ P : ℝ in atTop,∀ (x : ℝ) (a q : ℕ) (M : Finset ℕ),
      0≤x → 0<q → a.Coprime q → (q:ℝ)≤P^(47/21:ℝ) → |(q:ℝ)*x-a|<1/P^(47/21:ℝ) →
      P^(1/3:ℝ)≤height P x a q → M⊆Icc 1 ⌊Real.sqrt (2*P)⌋₊ →
      ‖analyticRows M (fun p j => p ≤ j) P x‖≤ sieveEnvelope ε K P := by
  obtain ⟨Cs,hCs,hS⟩ := small_divisor_global hε
  obtain ⟨Cm,hCm,hM⟩ := medium_sieve_global_ordered hε
  obtain ⟨Cl,hCl,hL⟩ := large_sieve_global_ordered hε
  let K := 8^6*Cs+8^6*(16*Cm)+8^6*(16*Cl)
  refine ⟨K,by dsimp only [K];positivity,?_⟩
  filter_upwards [far_cutoff_scales] with P hp x a q M hx hq hc hQ he hH hset
  let X := ⌊2*P⌋₊
  let D := factorLower P
  let B := factorUpper P
  let Y := ⌊Real.sqrt (2*P)⌋₊
  let Z := 1+Real.log (2*P)
  let s := roughPrimorial (buchstabLower P)
  let u (m : ℕ) := (1:ℂ)
  let θ (m j : ℕ) := m ≤ j
  obtain ⟨hp,hD,hY,hYP⟩ := hp
  have hp₁ : 1≤P := by linarith
  have hp₀ := zero_lt_one.trans_le hp₁
  have hZ : 1≤Z := le_add_of_nonneg_right (Real.log_nonneg (by linarith))
  have hDP : (D:ℝ)≤P^(1/12:ℝ) := Nat.floor_le (Real.rpow_nonneg hp₀.le _)
  have hB : (B:ℝ)≤P := (Nat.floor_le (Real.rpow_nonneg hp₀.le _)).trans (by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hp₁ (show (1/3:ℝ)≤1 by norm_num))
  have hX : (X:ℝ)≤2*P := Nat.floor_le (by linarith)
  have hY' : Y≤X := Nat.floor_le_floor (Real.sqrt_le_self_iff.mpr (Or.inr (by linarith)))
  have hBX : B≤X := (Nat.le_floor_iff (by linarith : 0≤2*P)).mpr (by linarith)
  have hMX (m : ℕ) (hm : m∈M) := (mem_Icc.mp (hset hm)).2.trans hY'
  have hm₀ (m : ℕ) (hm : m∈M) := (mem_Icc.mp (hset hm)).1
  have hu (m : ℕ) (_ : m∈M) : ‖u m‖≤1 := by simp [u]
  have hT (v : ℕ) (hv : v∈Ioc D B) := mediumDivisors_bounds hp₀.le hv
  have htX (v : ℕ) (hv : v∈Ioc D B) := (mem_Ioc.mp hv).2.trans hBX
  let V := selectedDivisors s B (P^(1/12:ℝ))
  have hV (v : ℕ) (hv : v∈V) := selectedDivisors_bounds hp₀.le s hv
  have hvX (v : ℕ) (hv : v∈V) := (mem_filter.mp hv).2.2.2.trans hBX
  have lc (n : ℕ) (hn : (n:ℝ)≤8*P) := sieve_binary_count hp₁ hn
  have lc' (n : ℕ) (hn : (n:ℝ)≤8*P) : ((Nat.log 2 n+1:ℕ):ℝ)≤8*Z := by
    exact (show ((Nat.log 2 n+1:ℕ):ℝ)≤(Nat.log 2 n+2:ℕ) by exact_mod_cast (by omega : Nat.log 2 n+1≤Nat.log 2 n+2)).trans (lc n hn)
  have hlX := lc' X (by linarith)
  have hlP := lc' ⌊P⌋₊ ((Nat.floor_le hp₀.le).trans (by linarith))
  have hsmall : ‖smallRows M s D 0 X u θ P x‖≤ sieveEnvelope ε (8^6*Cs) P := by
    change ‖smallRows M s D 0 X u (fun m j => m ≤ j) P x‖≤_
    rw [smallRows_ordered M s D 0 X u P x hm₀]
    have hh := hS M u s (fun m d => max (0/d) ((m-1)/d)) (fun _ d => X/d) hp hx hq hc hQ he hH
      hD hDP hY hYP hset hu
    apply hh.trans
    have hsize := sieve_product_le (x:=((Nat.log 2 Y+2:ℕ):ℝ)) (y:=1) (z:=1) (k:=0) (ε:=ε) (θ:=0)
      hp₁ hCs.le (by linarith) (by decide) (Nat.cast_nonneg _) zero_le_one zero_le_one
      (lc Y ((Nat.cast_le.mpr hY').trans (hX.trans (by linarith)))) (by linarith) (by linarith)
    apply le_trans _ hsize
    simp only [one_pow,Real.rpow_zero,mul_one]
    calc _ = ((Nat.log 2 Y+2:ℕ):ℝ)*Cs*P^(23/24+ε) := by ring
         _ ≤ _ := le_mul_of_one_le_right (by positivity) hZ
  have hmed : ‖mediumRows M s D B 0 X u θ P x‖≤ sieveEnvelope ε (8^6*(16*Cm)) P := by
    rw [show θ=(fun m j : ℕ => m≤j) by rfl,mediumRows_ordered M s D B 0 X u P x hm₀]
    have hh := hM (s:=s) (L:=0) (U:=X) (Ioc D B) (M ×ˢ Icc 1 X) u X hp hx hq hc hQ he hH hT
      (fun t ht => hu t.1 (mem_product.mp ht).1) (Nat.zero_le _) (fun t ht =>
        ⟨(mem_Icc.mp (mem_product.mp ht).2).1,hMX t.1 (mem_product.mp ht).1⟩) htX
    apply hh.trans
    have hZ' : ((max (2*⌊P⌋₊) X:ℕ):ℝ)≤8*P := by
      rw [Nat.cast_max,Nat.cast_mul,Nat.cast_ofNat,max_le_iff]
      exact ⟨by linarith only [Nat.floor_le hp₀.le,hp₀],by linarith⟩
    have hsize := sieve_product_le (K:=16*Cm) (k:=2) (θ:=ε) (ε:=ε) hp₁ (by positivity) (by linarith)
      (by decide) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) hlX hlP (lc _ hZ')
    convert hsize using 1 <;> ring
  have hlarge : ‖largeRows M s B 0 X (P^(1/12:ℝ)) u θ P x‖≤ sieveEnvelope ε (8^6*(16*Cl)) P := by
    rw [show θ=(fun m j : ℕ => m≤j) by rfl,largeRows_ordered M s B 0 X (P^(1/12:ℝ)) u P x hm₀]
    have hh := hL (s:=s) (B:=B) (L:=0) (U:=X) V (M ×ˢ (Icc 1 X ×ˢ residualDivisors s)) u X hp hx hq hc hQ he hH hV
      (fun t ht => hu t.1 (mem_product.mp ht).1) (Nat.zero_le _) (by
        intro t ht
        obtain ⟨hm,hp'⟩ := mem_product.mp ht
        obtain ⟨hk,hb⟩ := mem_product.mp hp'
        exact ⟨Nat.mul_pos (mem_Icc.mp hk).1 (Nat.zero_lt_one.trans (mem_filter.mp hb).2),hMX t.1 hm⟩) hvX
    apply hh.trans
    have hZ' : ((4*⌊P⌋₊+X+B:ℕ):ℝ)≤8*P := by push_cast;linarith only [Nat.floor_le hp₀.le,hX,hB,hp₀]
    have hsize := sieve_product_le (K:=16*Cl) (k:=4) (θ:=2*ε) (ε:=ε) hp₁ (by positivity) le_rfl
      le_rfl (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) hlX hlP (lc _ hZ')
    convert hsize using 1 <;> ring
  let S := smallRows M s D 0 X u θ P x
  let T := mediumRows M s D B 0 X u θ P x
  let U := largeRows M s B 0 X (P^(1/12:ℝ)) u θ P x
  change ‖S+T+U‖≤ sieveEnvelope ε K P
  calc
    _ ≤ (‖S‖+‖T‖)+‖U‖ := by linarith only [norm_add_le (S+T) U,norm_add_le S T]
    _ ≤ (sieveEnvelope ε (8^6*Cs) P + sieveEnvelope ε (8^6*(16*Cm)) P) +
        sieveEnvelope ε (8^6*(16*Cl)) P := add_le_add (add_le_add hsmall hmed) hlarge
    _ = _ := by unfold sieveEnvelope K;ring

end
end KawadaWooley.QuarticKumchev
end
