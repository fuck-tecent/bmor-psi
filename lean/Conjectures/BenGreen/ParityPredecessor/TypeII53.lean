import Conjectures.BenGreen.ParityPredecessor.TIIRect53

noncomputable section
open Finset Filter
open scoped Classical
namespace BG53.TII

lemma numerical (h l k ε : ℝ) (hh : 0 ≤ h) (hl : 1 ≤ l) (hlk : l ≤ k)
    (hkl : k ≤ 3*l) (he : 1135 ≤ ε*l) :
    k*(k^3*(2*(2*k+1)*(h/l^20))+h*l/k^3) ≤ ε*h := by
  have hp : 0 < l := by linarith
  have hk : 0 < k := by linarith
  have hs : k^4*(2*(2*k+1)) ≤ 1134*l^19 := by
    calc
      _ ≤ (3*l)^4*(14*l) :=
        mul_le_mul (pow_le_pow_left₀ hk.le hkl 4) (by linarith) (by positivity) (by positivity)
      _ = 1134*l^5 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl (by decide : 5 ≤ 19)) (by norm_num)
  have h1 : k*(k^3*(2*(2*k+1)*(h/l^20))) ≤ 1134*h/l := by
    calc
      _ = (k^4*(2*(2*k+1)))*(h/l^20) := by ring
      _ ≤ (1134*l^19)*(h/l^20) := mul_le_mul_of_nonneg_right hs (by positivity)
      _ = _ := by field_simp
  have h2 : k*(h*l/k^3) ≤ h/l := by
    calc
      _ = h*l/k^2 := by field_simp
      _ ≤ h*l/l^2 := div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ hp.le hlk 2)
      _ = _ := by field_simp
  rw [mul_add]
  refine (add_le_add h1 h2).trans ?_
  rw [← add_div, div_le_iff₀ hp]
  linarith only [mul_le_mul_of_nonneg_right he hh]

lemma chooseK (H : ℕ) (hh : 0 < H) (hl : 1 ≤ Real.log (H:ℝ)) :
    ∃ k : ℕ, H ≤ 2^k ∧ Real.log (H:ℝ) ≤ k ∧ (k:ℝ) ≤ 3*Real.log (H:ℝ) := by
  let l := Real.log (H:ℝ)
  let k := ⌊2*l⌋₊+1
  change 1 ≤ l at hl
  have a : (k:ℝ) ≤ 3*l := by
    dsimp only [k]
    push_cast
    linarith only [hl, Nat.floor_le (show 0 ≤ 2*l by linarith)]
  have b : 2*l < (k:ℝ) := by
    dsimp only [k]
    push_cast
    exact Nat.lt_floor_add_one _
  refine ⟨k, ?_, show l ≤ (k:ℝ) by linarith, a⟩
  have hle : Real.log (H:ℝ) ≤ Real.log ((2:ℝ)^k) := by
    rw [Real.log_pow]
    change l ≤ _
    have hhalf : (1:ℝ)/2 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
    linarith only [b, mul_le_mul_of_nonneg_left hhalf (Nat.cast_nonneg (α := ℝ) k)]
  have := (Real.log_le_log_iff (by positivity) (by positivity)).mp hle
  exact_mod_cast this

lemma logSave :
    ∀ᶠ H : ℕ in atTop,
      (2*(H:ℝ)^((1:ℝ)/50)+1) * Real.log (H:ℝ)^21 ≤ (H:ℝ)^((1:ℝ)/40) := by
  have hsmall := (isLittleO_log_rpow_rpow_atTop ((21:ℕ):ℝ)
    (by norm_num : (0:ℝ) < 1/200)).bound (by norm_num : (0:ℝ) < 1/3)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hsmall,
    eventually_ge_atTop 1] with H hx hH
  have hh : 1 ≤ (H : ℝ) := by exact_mod_cast hH
  have hp : 0 < (H : ℝ) := by linarith
  have hL := Real.log_nonneg hh
  have ht := Real.one_le_rpow hh (by norm_num : (0:ℝ) ≤ 1/50)
  simp only [Real.norm_eq_abs, Real.rpow_natCast,
    abs_of_nonneg (pow_nonneg hL 21), abs_of_nonneg (Real.rpow_nonneg hp.le ((1:ℝ)/200))] at hx
  calc
    _ ≤ (3*(H:ℝ)^((1:ℝ)/50)) * (1/3 * (H:ℝ)^((1:ℝ)/200)) :=
      mul_le_mul (by linarith only [ht]) hx (by positivity) (by positivity)
    _ = (H:ℝ)^((1:ℝ)/50) * (H:ℝ)^((1:ℝ)/200) := by ring
    _ = _ := by rw [← Real.rpow_add hp]; norm_num

lemma smallPrefix (H W : ℕ) (L T : ℝ) (hl : 0 < L)
    (hs : (2*T+1)*L^21 ≤ W) :
    ∀ N : ℕ, W*N ≤ H → (2*T+1)*(N*L) ≤ H/L^20 := by
  intro N hN
  rw [le_div_iff₀ (by positivity : 0 < L^20)]
  calc
    _ = (2*T+1)*L^21*N := by ring
    _ ≤ (W:ℝ)*N := mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg _)
    _ ≤ _ := by exact_mod_cast hN

end BG53.TII

namespace BG53

theorem typeII53 (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ H : ℕ in atTop, let L := Real.log (H:ℝ); ∀ (W : ℕ) (a b g : ℕ → ℝ), (H:ℝ)^((1:ℝ)/40) ≤ W →
        (∀ n, |a n| ≤ 1) → (∀ n ∈ Ioc W H, |b n| ≤ L) → (∀ n, |g n| ≤ 1) →
        (∀ M N : ℕ, (H:ℝ)^((1:ℝ)/50) ≤ M → (H:ℝ)^((1:ℝ)/50) ≤ N → M*N ≤ H →
          ∀ b' : ℕ → ℝ, (∀ n ∈ Ioc N (2*N), |b' n| ≤ L) →
          (∀ m ∈ Ioc M (2*M), ∀ n ∈ Ioc N (2*N), b' n ≠ 0 → m*n < H) →
          |∑ m ∈ Ioc M (2*M), ∑ n ∈ Ioc N (2*N), a m * b' n * g (m*n)| ≤ (H:ℝ)/L^20) →
        |bil H W a b g| ≤ ε*H := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog := Real.tendsto_log_atTop.comp ht
  have hpow := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/40)).comp ht
  filter_upwards [eventually_ge_atTop 1, hlog.eventually (eventually_ge_atTop 1),
    hlog.eventually (eventually_ge_atTop (1135/ε)), hpow.eventually (eventually_ge_atTop 2),
    TII.logSave] with H hH hl he' hp hs
  let L := Real.log (H:ℝ)
  change 1 ≤ L at hl
  change 1135/ε ≤ L at he'
  change 2 ≤ (H:ℝ)^((1:ℝ)/40) at hp
  have hLp : 0 < L := by linarith
  have hh : 1 ≤ (H:ℝ) := by exact_mod_cast hH
  obtain ⟨k,hk,hk1,hk2⟩ := TII.chooseK H hH hl
  have hkp : 0 < k := by
    have : 0 < (k:ℝ) := lt_of_lt_of_le hLp hk1
    exact_mod_cast this
  dsimp only
  intro W a b g hW ha hb hg h
  have hw2 : 2 ≤ W := by exact_mod_cast hp.trans hW
  have htW := (Real.rpow_le_rpow_of_exponent_le hh (by norm_num : (1:ℝ)/50 ≤ 1/40)).trans hW
  have half := TII.smallPrefix H W L _ hLp (hs.trans hW)
  refine (TII.total H W k (k^3) a b g L ((H:ℝ)^((1:ℝ)/50)) ((H:ℝ)/L^20)
    hH hw2 htW hk (by positivity) hLp.le (by positivity) (by positivity)
    half ha hb hg h).trans ?_
  rw [Nat.cast_pow]
  exact TII.numerical _ L _ ε (Nat.cast_nonneg _) hl hk1 hk2
    (by rw [mul_comm]; exact (div_le_iff₀ he).mp he')

end BG53
