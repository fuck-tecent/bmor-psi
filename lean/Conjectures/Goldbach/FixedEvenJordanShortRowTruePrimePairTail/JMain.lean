import Conjectures.Goldbach.FixedEvenJordanShortRowTruePrimePairTail.JLocal
import Conjectures.Goldbach.FixedEvenJordanShortRowTruePrimePairTail.JRows
open Real Finset RootPrime JHarmonic
open scoped Classical
noncomputable section
namespace JT
variable {x k n : ℕ} {s : ℝ} {p : Fin k → ℕ}

def cM : ℝ := 64*8192^3*exp 4
def band (x : ℕ) (p : Fin k → ℕ) := pool (scale x) \ (univ.image p)

lemma band_sub (x : ℕ) (p : Fin k → ℕ) : band x p ⊆ pool (scale x) := sdiff_subset
lemma valid_band (x : ℕ) (p : Fin k → ℕ) : V (band x p) := (valid _).mono (band_sub _ _)

lemma plain_total (hx : 16≤(x:ℝ)) (hs : 1 ≤ s) (hk' : k≤2) :
    (∏ l∈pool (scale x),plain x s k l) ≤ 8192^3*exp 4*s/(log x)^(k+1) := by
  have hy := scale_pos hx
  have hs0 : 0 < s := by linarith
  have h0 := log_pos (show 1<(x:ℝ) by linarith)
  have hp : 0≤ ∏ l∈pool (scale x),base l :=
    prod_nonneg fun l hl => (by norm_num : (0:ℝ)≤1/2).trans (lower (valid _ l hl).1)
  have hd : 0≤ ∏ l∈pool (scale x),damp x s l := prod_nonneg fun l hl =>
    (by norm_num : (0:ℝ)≤1/2).trans ((lower (valid _ l hl).1).trans (damp_lb hx hs l))
  unfold plain
  rw [prod_mul_distrib,prod_pow]
  apply le_trans (mul_le_mul (pow_le_pow_left₀ hp (base_pool hy) k) (damp_bound hx hs) hd (by positivity))
  rw [show 32 / scale x = 8192/log x by unfold scale;ring]
  have hh : (8192:ℝ)^(k+1) ≤ 8192^3 := pow_le_pow_right₀ (by norm_num) (by omega)
  apply le_trans _ (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh (exp_pos _).le) hs0.le) (by positivity))
  rw [div_pow,pow_succ,pow_succ]
  exact le_of_eq (by ring)

lemma plain_price (hx : 16≤(x:ℝ)) (hs : 1 ≤ s) (hk' : k≤2) (p : Fin k → ℕ) :
    (∏ l∈band x p,plain x s k l) ≤ cM*s/(log x)^(k+1) := by
  let T := pool (scale x)
  let U := T ∩ univ.image p
  have hc : U.card ≤ 2 := (card_le_card inter_subset_right).trans
    (card_image_le.trans (by simpa using hk'))
  have hu : (1/64:ℝ) ≤ ∏ l∈U,plain x s k l := by
    have he : (1/64:ℝ) ≤ (1/8:ℝ)^U.card :=
      le_trans (by norm_num : (1/64:ℝ)≤(1/8:ℝ)^2)
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) hc)
    apply he.trans
    rw [←prod_const]
    exact prod_le_prod₀ (fun _ _ => by norm_num) fun l hl =>
      basic hx hs hk' (valid _ l (mem_inter.mp hl).1).1
  have hq : 0 ≤ ∏ l∈band x p,plain x s k l :=
    prod_nonneg fun l hl => (by norm_num : (0:ℝ)≤1/8).trans (basic hx hs hk' (valid_band x p l hl).1)
  have hb := mul_le_mul_of_nonneg_left hu hq
  have he : band x p=T \ U := by ext i; simp [band,U,T]
  have ham : (∏ l∈band x p,plain x s k l) * (∏ l∈U,plain x s k l) = ∏ l∈T,plain x s k l := by
    rw [he]
    exact prod_sdiff inter_subset_left
  unfold cM
  have hz := (hb.trans_eq ham).trans (plain_total hx hs hk')
  rw [←div_eq_mul_one_div,div_le_iff₀ (by norm_num : (0:ℝ)<64)] at hz
  apply hz.trans_eq
  ring

lemma main_price (hx : 16≤(x:ℝ)) (hs : 1 ≤ s) (hk : 1≤k) (hk' : k≤2) (hn : diffs p n) :
    main (band x p) (rate (JordanPeel.N x) p (alpha x s)) ≤
    cM*s/(log x)^(k+1) * (JordanPeel.S x)^k * H n := by
  have hv := valid_band x p
  have hr := rate_good (JordanPeel.N x) p hk hk' hv (fun l _ => alpha_ok hx hs l)
  apply le_trans (prod_le_prod₀ (fun l hl => sub_nonneg.mpr (hr.nn l hl).2)
    (fun l hl => bound hx hs hk hk' hn (hv _ hl).1 (hv _ hl).2))
  rw [prod_mul_distrib,prod_mul_distrib,prod_pow]
  have hp : 0 ≤ ∏ l∈band x p,bonus x l := prod_nonneg fun _ _ => zero_le_one.trans (bon _ _)
  have he : 0 ≤ ∏ l∈band x p,extra n l := prod_nonneg fun _ _ => zero_le_one.trans (ex _ _)
  have hs0 : 0 < s := by linarith
  have hm : 0 ≤ cM*s/(log x)^(k+1) := by unfold cM; positivity
  have ha := zero_le_one.trans (JordanPeel.series x)
  exact mul_le_mul (mul_le_mul (plain_price hx hs hk' p)
    (pow_le_pow_left₀ hp (singular_price x _) k) (by positivity) hm)
    (extra_price n _) he (mul_nonneg hm (by positivity))

end JT
