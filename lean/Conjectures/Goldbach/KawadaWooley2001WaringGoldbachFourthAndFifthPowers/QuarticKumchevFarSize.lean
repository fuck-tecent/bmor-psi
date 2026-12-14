import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticKumchevNarrowNormalize

namespace KawadaWooley.QuarticKumchev
open Filter
noncomputable section

/-- A common logarithm for every dyadic rank and row index in the sieve. -/
theorem sieve_binary_count {P : ℝ} {X : ℕ} (hp : 1≤P) (hX : (X:ℝ)≤8*P) :
    ((Nat.log 2 X+2:ℕ):ℝ)≤8*(1+Real.log (2*P)) := by
  have hh := binary_count_le (show 1≤4*P by linarith) (show (X:ℝ)≤2*(4*P) by linarith)
  rw [show 2*(4*P)=4*(2*P) by ring,Real.log_mul (by norm_num) (by positivity)] at hh
  linarith only [hh,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4),Real.log_nonneg (by linarith : 1≤2*P)]

/-- The outer large prime and the Möbius cutoff lie within the mixed
trilinear ranges, including their integer endpoints. -/
theorem far_cutoff_scales : ∀ᶠ P : ℝ in atTop,
    4096≤P ∧ 2≤⌊P^(1/12:ℝ)⌋₊ ∧ 2≤⌊Real.sqrt (2*P)⌋₊ ∧
    ((⌊Real.sqrt (2*P)⌋₊:ℕ):ℝ)≤P^(29/56:ℝ) := by
  have ht : Tendsto (fun P : ℝ => P^(1/56:ℝ)) atTop atTop := tendsto_rpow_atTop (by norm_num)
  have hd : Tendsto (fun P : ℝ => P^(1/12:ℝ)) atTop atTop := tendsto_rpow_atTop (by norm_num)
  filter_upwards [ht.eventually_ge_atTop 2,hd.eventually_ge_atTop 2,eventually_ge_atTop (4096:ℝ)] with P ht hd hp
  have hp₀ : 0<P := by linarith
  have hsqrt : (2:ℝ)≤Real.sqrt (2*P) := by apply (Real.le_sqrt (by norm_num) (by positivity)).mpr;linarith
  refine ⟨hp,(Nat.le_floor_iff (by positivity)).mpr hd,(Nat.le_floor_iff (Real.sqrt_nonneg _)).mpr hsqrt,?_⟩
  apply (Nat.floor_le (Real.sqrt_nonneg _)).trans
  rw [Real.sqrt_mul (by norm_num),Real.sqrt_eq_rpow P]
  calc _ ≤ P^(1/56:ℝ)*P^(1/2:ℝ) := mul_le_mul_of_nonneg_right
             ((show Real.sqrt 2≤2 by linarith only [Real.sqrt_two_lt_three_halves]).trans ht) (by positivity)
       _ = _ := by rw [←Real.rpow_add hp₀];norm_num

/-- Dyadic dissection, rank comparisons, divisor multiplicities and the
small rational correction all fit this common bound on the far arcs. -/
def sieveEnvelope (ε K P : ℝ) :=
  K*(2*P)^(2*ε)*(1+Real.log (2*P))^7*P^(23/24+ε)

/-- The three binary counts cover the outer mask, dyadic decomposition and
the successive comparisons on a row block. -/
theorem sieve_product_le {P ε θ K x y z : ℝ} {k : ℕ} (hp : 1≤P) (hK : 0≤K) (hθ : θ≤2*ε)
    (hk : k≤4) (hx : 0≤x) (hy : 0≤y) (hz : 0≤z)
    (hx' : x≤8*(1+Real.log (2*P))) (hy' : y≤8*(1+Real.log (2*P))) (hz' : z≤8*(1+Real.log (2*P))) :
    x*y*z^k*K*(2*P)^θ*P^(23/24+ε)*(1+Real.log (2*P)) ≤ sieveEnvelope ε (8^6*K) P := by
  let L := 1+Real.log (2*P)
  have hp₀ := zero_lt_one.trans_le hp
  have hL : 1≤L := le_add_of_nonneg_right (Real.log_nonneg (by linarith))
  have hg := pow_le_pow_left₀ hz hz' k
  have hh := mul_le_mul (mul_le_mul hx' hy' hy (by dsimp only [L] at hL;linarith)) hg (pow_nonneg hz k)
    (mul_nonneg (show 0≤8*L by linarith) (by linarith))
  have hc : x*y*z^k≤(8*L)^6 := by
    apply hh.trans
    calc _=(8*L)^(2+k) := by rw [pow_add,pow_two]
         _≤_ := pow_le_pow_right₀ (by linarith) (by omega)
  have hpow := Real.rpow_le_rpow_of_exponent_le (show 1≤2*P by linarith) hθ
  calc _≤(8*L)^6*K*(2*P)^(2*ε)*P^(23/24+ε)*L := by gcongr
       _=_ := by unfold sieveEnvelope;change _=8^6*K*(2*P)^(2*ε)*L^7*P^(23/24+ε);ring

theorem sieve_envelope_absorb {δ K : ℝ} (hδ : 0<δ) (hK : 0≤K) :
    ∀ᶠ P : ℝ in atTop,sieveEnvelope (δ/4) K P ≤ (K*2^(δ/2:ℝ)*3^7)*P^(23/24+δ) := by
  have ho := (isLittleO_log_rpow_rpow_atTop (7:ℝ) (show 0<δ/4 by linarith)).bound zero_lt_one
  filter_upwards [ho,eventually_gt_atTop (1:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop 1] with P h hp hlog
  have hp₀ := zero_lt_one.trans hp
  have hpow : (Real.log P)^7≤P^(δ/4) := by
    simpa only [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hp₀.le _),one_mul,
      show (7:ℝ)=(7:ℕ) by norm_num,Real.rpow_natCast,abs_of_nonneg (pow_nonneg (zero_le_one.trans hlog) 7)] using h
  have hlog' : (1+Real.log (2*P))^7≤3^7*P^(δ/4) := by
    calc _ ≤ (3*Real.log P)^7 := by
               apply pow_le_pow_left₀ (add_nonneg (by norm_num : (0:ℝ)≤1) (Real.log_nonneg (by linarith)))
               rw [Real.log_mul (by norm_num) hp₀.ne']
               linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),hlog]
         _ ≤ _ := by rw [mul_pow];gcongr
  unfold sieveEnvelope
  rw [show 2*(δ/4)=δ/2 by ring,Real.mul_rpow (by norm_num : (0:ℝ)≤2) hp₀.le]
  calc _ ≤ K*(2^(δ/2)*P^(δ/2))*(3^7*P^(δ/4))*P^(23/24+δ/4) := by gcongr
       _ = (K*2^(δ/2)*3^7)*(P^(δ/2)*P^(δ/4)*P^(23/24+δ/4)) := by ring
       _ = _ := by rw [←Real.rpow_add hp₀,←Real.rpow_add hp₀];congr 2;ring

end
end KawadaWooley.QuarticKumchev
