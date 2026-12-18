import Conjectures.Goldbach.AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture.WindowFinish

/- Adapted from @zhengjieji, Seven, Parts 022, 024 and 031 (108bb05fa).
   Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
   Quantitative cutoff with an arbitrary positive margin in conductor twenty. -/

open Seven Filter Real Finset NumberField CMGold
open scoped Matrix.Norms.L2Operator Classical BigOperators

namespace Twenty
noncomputable section
namespace WedgeGrid
open Twenty.WedgeWalk Twenty.ConeSelection

structure Margin where
  u : ℝ
  pos : 0 < u
  small : u ≤ 1/1000

namespace Margin

variable (r : Margin)
variable {m k N n A D M Y h : ℕ} {t γ C₀ θ : ℝ} {z : O} {ε δ c C : ℝ} {S : Finset ℕ}

/-- Use a divisor exponent just below a quarter of the logarithmic level. -/
def level (a t : ℝ) := ⌊exp (a * selLog t * (1/4 - 2*r.u))⌋₊
def drawSize (t : ℝ) := ⌊exp ((1 - r.u)*t^100)⌋₊
def box (t : ℝ) := ⌊exp ((1 - 2*r.u)*t^100)⌋₊
def cover (t : ℝ) := ⌊exp ((1 - 1.5*r.u)*t^100)⌋₊
def count := ⌈30/r.u⌉₊

lemma up : 0 < 1/4 - 2*r.u := by linarith [r.small]
lemma down : 0 < 1/4 - 3*r.u := by linarith [r.small]

theorem log_bound :
    ∀ᶠ t : ℝ in atTop, selLog t ≤ (8 + r.u)*t^100 := by
  filter_upwards [scaleT_log,
    ((tendsto_pow_atTop (by decide : 100 ≠ 0)).const_mul_atTop r.pos).eventually
      (eventually_ge_atTop (8 * log 8))] with t ht h
  have hp : 0 < (scaleT t:ℝ) := Nat.cast_pos.mpr ht.1
  have he : selLog t = 8 * (log 8 + log (scaleT t:ℝ)) := by
    simp only [selLog,shellX,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat,log_pow,
      log_mul (by norm_num : (8:ℝ) ≠ 0) hp.ne']
  change 8 * log 8 ≤ r.u * t^100 at h
  linarith only [ht.2.2,he,h]

theorem div_bounds {a : ℝ} (ha : 0 < a) :
    ∀ᶠ t : ℝ in atTop, 1 ≤ r.level a t ∧
      a * selLog t * (1/4 - 3*r.u) ≤ log (r.level a t:ℝ) := by
  filter_upwards [((selLog_atTop.const_mul_atTop ha).atTop_mul_const r.pos).eventually
    (eventually_ge_atTop 1),selLog_atTop.eventually (eventually_ge_atTop 0)]
    with t ht hp
  change 1 ≤ a * selLog t * r.u at ht
  have h₀ := mul_nonneg (mul_nonneg ha.le hp) r.down.le
  have hl : exp (a * selLog t * (1/4 - 3*r.u)) ≤ (r.level a t:ℝ) :=
    slide_floor (by linarith only [ht]) h₀
  have hu := (one_le_exp h₀).trans hl
  exact ⟨by exact_mod_cast hu,(le_log_iff_exp_le (by linarith)).mpr hl⟩

lemma div_numeric : 1 ≤ (4+60*r.u) * (1-r.u) * (1/4-3*r.u) := by
  have h := mul_nonneg r.pos.le (sub_nonneg.mpr r.small)
  linarith only [h,r.pos,mul_nonneg r.pos.le (sq_nonneg r.u)]

theorem gate_bounds (D : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ t : ℝ in atTop, ∀ i, 1 ≤ r.level (gateLevel D i) t ∧
      κ * (gateLevel D i * selLog t) ≤
        (4+60*r.u) * (((1-r.u)*κ)* log (r.level (gateLevel D i) t:ℝ)) := by
  refine eventually_all.mpr fun i => ?_
  filter_upwards [r.div_bounds (gateLevel_pos i),
    selLog_atTop.eventually (eventually_ge_atTop 0)] with t h ht
  refine ⟨h.1,?_⟩
  have hu := r.pos
  have hu' : 0 < 1-r.u := by linarith [r.small]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h.2 (by positivity)) (by positivity))
  linarith only [mul_le_mul_of_nonneg_left r.div_numeric
    (mul_nonneg hκ.le (mul_nonneg (gateLevel_pos i).le ht))]

include r in
lemma diag_rescale {c₀ : ℝ} (hc : 0 < c₀) (hc' : c₀ < dedekindZeta_residue K) :
    ∀ᶠ D : ℕ in atTop, ∀ A S : Finset (Ideal O), (∀ P ∈ A,Prime P) → (∀ P ∈ S,Prime P) →
      Disjoint S A → (∀ P : Ideal O,Prime P → Ideal.absNorm P ≤ D → P ∈ S ∨ P ∈ A) →
      ∀ a L : ℝ, 0 ≤ a → 0 < L →
      dedekindZeta_residue K * (a * L) ≤ (4+60*r.u) * (c₀ * Real.log D) →
      a^2 * selCov A D D ≤ ((4+60*r.u) / (dedekindZeta_residue K * L * primeDensity S)) * a := by
  filter_upwards [selCov_bound hc hc',eventually_ge_atTop 1] with D hb hD
  intro A S hp hs hd hfull a L ha hL h
  have hv : 0 ≤ selCov A D D := by
    rw [selCov_self hp hD]
    exact div_nonneg zero_le_one (zero_le_one.trans (selG_ge_one hp hD))
  have h₁ := primeDensity_pos hs
  have h₂ := dedekindZeta_residue_pos K
  have h₃ := hb A S hp hs hd hfull
  have h₄ := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ primeDensity S * selCov A D D)
  rw [sq,mul_assoc]
  apply le_trans _ (mul_comm _ _).le
  apply mul_le_mul_of_nonneg_left _ ha
  rw [le_div_iff₀ (by positivity)]
  have hu := r.pos
  linarith only [mul_le_mul_of_nonneg_left h₃ (show 0 ≤ 4+60*r.u by positivity),h₄]

theorem level_atTop {a : ℝ} (ha : 0 < a) :
    Tendsto (r.level a) atTop atTop :=
  tendsto_nat_floor_atTop.comp (tendsto_exp_atTop.comp
    ((selLog_atTop.const_mul_atTop ha).atTop_mul_const r.up))

def divisors (M : ℕ) (t : ℝ) := selUpper M (r.level 1 t)
def levels (D : ℕ) (t : ℝ) (i : Fin D) := r.level (gateLevel D i) t
def matrix (M D : ℕ) (t : ℝ) (i j : Fin D) :=
  selCov (r.divisors M t) (r.levels D t i) (r.levels D t j)

def rate (M : ℕ) (t : ℝ) :=
  (4+60*r.u) / (dedekindZeta_residue K * selLog t * primeDensity (selPrimes M))

theorem diag (D : ℕ) :
    ∀ᶠ t : ℝ in atTop, ∀ i, 1 ≤ r.levels D t i ∧ ∀ M : ℕ,
      (gateLevel D i)^2 * r.matrix M D t i i ≤ r.rate M t * gateLevel D i := by
  have hκ := dedekindZeta_residue_pos K
  have hm : 0 < (1-r.u) := by linarith [r.small]
  refine eventually_all.mpr fun i => ?_
  filter_upwards [r.gate_bounds D hκ,
    (r.level_atTop (gateLevel_pos i)).eventually
      (r.diag_rescale (mul_pos hm hκ) (by linarith [mul_pos hκ r.pos])),
    selLog_atTop.eventually (eventually_gt_atTop 0)] with t h hc ht
  have hi : r.levels D t i ≤ r.level 1 t := by
    refine Nat.floor_mono (exp_le_exp.mpr ?_)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (gateLevel_le i) ht.le) r.up.le
  refine ⟨(h i).1,fun M => ?_⟩
  exact hc _ _ (selUpper_prime M (r.level 1 t)) (selPrimes_prime M)
    (selUpper_disjoint _ _) (selUpper_cover M hi)
    _ _ (gateLevel_pos i).le ht (h i).2

lemma rate_nonneg (M : ℕ) (t : ℝ) : 0 ≤ r.rate M t := by
  have hκ := dedekindZeta_residue_pos K
  have h₀ := primeDensity_pos (selPrimes_prime M)
  have h₁ : 0 ≤ selLog t := log_natCast_nonneg _
  have h := r.pos
  unfold rate
  positivity

theorem good_density :
    ∀ᶠ Y : ℕ in atTop, ∀ {z : O} {ε δ c C : ℝ} {T h : ℕ} {S : Finset ℕ}
      (q : ConeSelection (freezeStep Y) z ε δ c C T h S) (M : ℕ),
      primeDensity (q.selGood M) ≤ (1+r.u) * primeDensity (q.selSmall M) := by
  filter_upwards [goodSelPrime_discard (half_pos r.pos)] with Y hy z ε δ c C T h S q M
  let A := q.selSmall M
  have hd : Disjoint A (frozenFactors (freezeStep Y)) :=
    disjoint_left.mpr fun P hP hf => (mem_sdiff.mp hP).2 (mem_union_left _ hf)
  have hp : ∀ P ∈ A, Prime P := fun _ hP => (q.selSmall_mem hP).1
  let W := A.filter fun P => ¬goodSelPrime Y P
  have h₁ : 1-r.u/2 ≤ primeDensity W := by
    apply le_trans _ (primeDensity_union_bound (fun P h => hp P (mem_filter.mp h).1))
    linarith [hy A hp hd]
  have h₂ : primeDensity A = primeDensity (q.selGood M) * primeDensity W :=
    (prod_filter_mul_prod_filter_not A (goodSelPrime Y) _).symm
  rw [show q.selSmall M = A from rfl,h₂,mul_left_comm]
  apply le_mul_of_one_le_right (primeDensity_pos fun P h => hp P (mem_filter.mp h).1).le
  have hu := r.pos
  nlinarith only [hu,mul_nonneg hu.le (sub_nonneg.mpr r.small),
    mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 1+r.u by positivity)]

theorem small_main (q : ConeSelection m z ε δ c C (scaleT t) h S)
    (hW : (frozenLevel m).absNorm ≤ M) (hS : ∀ p ∈ S,p ≤ M)
    {Z : ℝ} (hZ : Z ≤ (1+r.u) * primeDensity (q.selSmall M)) :
    Z * r.rate M t ≤ (4+65*r.u) * q.density := by
  have h₁ := dedekindZeta_residue_pos K
  have h₂ := primeDensity_pos (selPrimes_prime M)
  have h₃ := Real.log_natCast_nonneg (shellX (scaleT t))
  have h₄ := primeDensity_pos (A := q.selSmall M) (fun _ hP => (q.selSmall_mem hP).1)
  apply (mul_le_mul_of_nonneg_right hZ (r.rate_nonneg M t)).trans
  rw [← q.selSmall_normalization hW hS,rate,selLog,← mul_div_assoc,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith only [mul_le_mul_of_nonneg_right (show (1+r.u)*(4+60*r.u) ≤ (4+65*r.u)
    by nlinarith [r.pos,r.small]) h₄.le]

theorem cover_crt (t : ℝ) (h : 100 ≤ r.u*t^100)
    (hK : geoConst K ≤ exp (r.u/10*t^100)) :
    0 < inner t ∧ 0 < r.drawSize t ∧ geoConst K * (r.box t:ℝ) ≤ r.cover t ∧
      (32*(r.cover t:ℝ)/(r.drawSize t:ℝ))^r.count * (r.box t:ℝ)^8 ≤ exp (-t^100) := by
  have ht : r.u*t^100 ≤ (1/1000)*t^100 :=
    mul_le_mul_of_nonneg_right r.small (by positivity)
  have hi : exp 0 ≤ (inner t:ℝ) := slide_floor (by linarith)
  have hl : exp ((1-1.1*r.u)*t^100) ≤ (r.drawSize t:ℝ) := slide_floor (by linarith) (by linarith)
  have hB : (r.cover t:ℝ) ≤ exp ((1-1.5*r.u)*t^100) := Nat.floor_le (exp_pos _).le
  have hH : (r.box t:ℝ) ≤ exp ((1-2*r.u)*t^100) := Nat.floor_le (exp_pos _).le
  have hl' := (exp_pos _).trans_le hl
  refine ⟨Nat.cast_pos.mp ((exp_pos _).trans_le hi),Nat.cast_pos.mp hl',?_,?_⟩
  · refine (mul_le_mul hK hH (by positivity) (exp_pos _).le).trans ?_
    rw [← exp_add]
    exact slide_floor (by linarith) (by linarith)
  have h₂ : 32*(r.cover t:ℝ)/(r.drawSize t:ℝ) ≤ exp (-0.3*r.u*t^100) := by
    rw [div_le_iff₀ hl']
    have h₂₄ : 32 ≤ exp (0.1*r.u*t^100) := by
      have hh : 2^5 ≤ exp 5 := by
        rw [show (5:ℝ) = (5:ℕ)*1 by norm_num,exp_nat_mul]
        exact pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp 1]) _
      exact (le_trans (by norm_num : (32:ℝ) ≤ 2^5) hh).trans (exp_le_exp.mpr (by linarith))
    refine (mul_le_mul h₂₄ hB (by positivity) (exp_pos _).le).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (exp_pos _).le)
    rw [← exp_add,← exp_add]
    exact exp_le_exp.mpr (by linarith)
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) h₂ r.count)
    (pow_le_pow_left₀ (by positivity) hH 8) (by positivity) (by positivity)).trans ?_
  rw [← exp_nat_mul,← exp_nat_mul,← exp_add,exp_le_exp]
  push_cast
  have hd : 30 ≤ (r.count:ℝ)*r.u := (div_le_iff₀ r.pos).mp (Nat.le_ceil _)
  linarith only [mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ t^100),h]

lemma cover_eventually :
    ∀ᶠ t : ℝ in atTop, 0 < inner t ∧ 0 < r.drawSize t ∧ geoConst K * (r.box t:ℝ) ≤ r.cover t ∧
      (32*(r.cover t:ℝ)/(r.drawSize t:ℝ))^r.count * (r.box t:ℝ)^8 ≤ exp (-t^100) := by
  have h := r.pos
  filter_upwards [((tendsto_pow_atTop (by decide : 100 ≠ 0)).const_mul_atTop r.pos).eventually
      (eventually_ge_atTop 100),
    (tendsto_exp_atTop.comp ((tendsto_pow_atTop (by decide : 100 ≠ 0)).const_mul_atTop
      (by positivity : 0 < r.u/10))).eventually (eventually_ge_atTop (geoConst K))]
    with t ht hK
  exact r.cover_crt t ht hK

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem product_crt {a b R : ℝ} {j : ℕ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hdim : 2*(j:ℝ)*(a+b) ≤ 4)
    (hL : selLog t ≤ (8+r.u)*t^100) (ht : 100 ≤ r.u*t^100)
    (hR₀ : 0 ≤ R) (hR : R ≤ exp (2*r.u*t^100)) :
    (((r.level a t:ℝ)*r.level b t)^2)^j * R < (r.box t:ℝ)^8 := by
  have he (x : ℝ) : (r.level x t:ℝ) ≤ exp (x * selLog t * (1/4-2*r.u)) :=
    Nat.floor_le (exp_pos _).le
  have ht' : r.u*t^100 ≤ (1/1000)*t^100 :=
    mul_le_mul_of_nonneg_right r.small (by positivity)
  have hf : exp ((1-3*r.u)*t^100) ≤ (r.box t:ℝ) := slide_floor (by linarith) (by linarith)
  refine lt_of_le_of_lt (mul_le_mul
      (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity)
        (mul_le_mul (he a) (he b) (by positivity) (by positivity)) 2) j)
      hR hR₀ (by positivity)) ?_
  refine lt_of_lt_of_le ?_ (pow_le_pow_left₀ (exp_pos _).le hf 8)
  rw [← exp_add,← exp_nat_mul,← exp_nat_mul,← exp_add,← exp_nat_mul,exp_lt_exp]
  push_cast
  have hu := r.pos
  have hh : 2*(j:ℝ)*(a+b)*selLog t ≤ 4*((8+r.u)*t^100) :=
    (mul_le_mul_of_nonneg_left hL (by positivity)).trans
      (mul_le_mul_of_nonneg_right hdim (by positivity))
  linarith only [mul_le_mul_of_nonneg_right hh r.up.le,ht,
    mul_nonneg (sq_nonneg r.u) (by positivity : 0 ≤ t^100)]

theorem powers (A : ℕ) :
    ∀ᶠ t : ℝ in atTop, (t^A)^⌊t⌋₊ ≤ exp (r.u*t^100) := by
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop ((A:ℝ)/r.u)]
    with t ht ha
  have ht₁ : 0 < t := by linarith
  have h₂ : t^3 ≤ t^100 := pow_le_pow_right₀ ht (by decide)
  have h₃ : (A:ℝ)*t^2 ≤ r.u*t^100 := by
    linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ r.pos).mp ha)
      (sq_nonneg t),mul_le_mul_of_nonneg_left h₂ r.pos.le]
  have hl := (log_le_sub_one_of_pos ht₁).trans (by linarith : t-1 ≤ t)
  rw [← log_le_iff_le_exp (by positivity),log_pow,log_pow]
  refine (mul_le_mul (Nat.floor_le ht₁.le)
    (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) A))
    (mul_nonneg (by positivity) (log_nonneg ht)) ht₁.le).trans ?_
  linarith only [h₃]

theorem shell_bound :
    ∀ᶠ t : ℝ in atTop, shellBudget (scaleT t) ≤ exp (r.u * t^100) := by
  filter_upwards [scaleT_shell_logs,scaleT_log,
    (tendsto_pow_atTop (by decide : 100 ≠ 0)).eventually
      (eventually_ge_atTop (12/r.u^2)),eventually_ge_atTop (2:ℝ)] with t hlog ht hA ht'
  let L := log (shellY (scaleT t):ℝ)
  have hL : L ≤ 12*t^100 := by
    have h₀ : shellY (scaleT t) ≤ shellX (scaleT t) :=
      Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by norm_num : 7 ≤ 8)) _
    have h₁ : 0 < shellY (scaleT t) := by have := ht.1; unfold shellY; positivity
    exact (log_le_log (by positivity) (Nat.cast_le.mpr h₀)).trans hlog.2.1
  have h₁ : 1 ≤ L := by
    have ha : 1 ≤ Real.log (scaleT t:ℝ) := by
      linarith only [ht.2.1,ht',le_self_pow₀ (n:=100) (by linarith : 1 ≤ t) (by decide)]
    have he : scaleT t ≤ shellY (scaleT t) := by
      unfold shellY
      exact le_trans (by omega : scaleT t ≤ 7 * scaleT t)
        (Nat.le_self_pow (by decide : 8 ≠ 0) _)
    exact ha.trans (log_le_log (Nat.cast_pos.mpr ht.1) (Nat.cast_le.mpr he))
  rw [shellBudget,exp_le_exp]
  change L ^ (1/120:ℝ) ≤ r.u * t^100
  refine (Real.rpow_le_rpow_of_exponent_le h₁ (by norm_num : (1:ℝ)/120 ≤ 1/2)).trans ?_
  rw [← Real.sqrt_eq_rpow]
  have hu := r.pos
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  linarith only [hL,mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mp hA)
    (by positivity : 0 ≤ t^100)]

theorem crt (A D m : ℕ) :
    ∀ᶠ t : ℝ in atTop, ∀ {h z ε δ c C S}
      (q : ConeSelection m z ε δ c C (scaleT t) h S) (i j : Fin D) (n : ℕ),
      2*(n:ℝ)*(gateLevel D i + gateLevel D j) ≤ 4 →
      ((r.level (gateLevel D i) t*r.level (gateLevel D j) t)^2)^n *
        (cutoff D A t)^⌊t⌋₊ * splitB q.D * q.lattice.index < (r.box t)^8 := by
  filter_upwards [r.powers (power D A),r.shell_bound,r.log_bound,
    eventually_ge_atTop (0:ℝ),
    ((tendsto_pow_atTop (by decide : 100 ≠ 0)).const_mul_atTop r.pos).eventually
      (eventually_ge_atTop 100)] with t h₁ h₂ h₃ h₄ h₅ h z ε δ c C S q i j n hn
  apply Nat.cast_lt (α := ℝ) |>.mp
  push_cast
  rw [mul_assoc, mul_assoc]
  refine r.product_crt (gateLevel_pos i).le (gateLevel_pos j).le hn h₃ h₅
    (by positivity) ?_
  have hpow : (cutoff D A t:ℝ)^⌊t⌋₊ ≤ exp (r.u*t^100) :=
    (pow_le_pow_left₀ (by positivity) (Nat.floor_le (by positivity)) _).trans h₁
  refine (mul_le_mul hpow ((fixed_level q).trans h₂) (by positivity) (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp]
  exact le_of_eq (by ring)

theorem volume {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t : ℝ in atTop, ∀ {n : ℕ}, (gridSide δ (scaleT t):ℝ) ≤ n →
      (gridSide δ (scaleT t):ℝ) + 2*((inner t:ℝ)+r.count*(r.drawSize t:ℝ)) ≤ 11/10*(n:ℝ) := by
  have h := (tendsto_pow_atTop (by decide : 100 ≠ 0)).const_mul_atTop (half_pos r.pos)
  filter_upwards [scaleT_atTop.eventually (gridSide_bounds hδ),
    (tendsto_exp_atTop.comp h).eventually
      (eventually_ge_atTop ((20*(1+(r.count:ℝ)))/(4*δ))),
    h.eventually (eventually_ge_atTop 1)] with t hg hh ht n hn
  change 1 ≤ r.u / 2 * t^100 at ht
  have ht' : r.u*t^100 ≤ (1/1000)*t^100 :=
    mul_le_mul_of_nonneg_right r.small (by positivity)
  have hi : (inner t:ℝ) ≤ exp ((1-r.u)*t^100) :=
    (Nat.floor_le (exp_pos _).le).trans (exp_le_exp.mpr (by linarith))
  have hs : (r.drawSize t:ℝ) ≤ exp ((1-r.u)*t^100) := Nat.floor_le (exp_pos _).le
  have h₁ : 20*(1+(r.count:ℝ)) ≤ 4*δ*exp (r.u/2*t^100) :=
    (div_le_iff₀' (by positivity)).mp hh
  have h₂ := mul_le_mul_of_nonneg_right h₁ (exp_pos ((1-r.u)*t^100)).le
  rw [mul_assoc (4*δ),← exp_add] at h₂
  have h₃ : exp (r.u/2*t^100+(1-r.u)*t^100) ≤ (scaleT t:ℝ) :=
    slide_floor (by linarith) (by linarith)
  have h₄ := h₂.trans (mul_le_mul_of_nonneg_left h₃ (by positivity))
  linarith only [hg.2.1,h₄,hi,mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg r.count),hn]

theorem range_bounds (A D m : ℕ) (z : O) (ha : 102 ≤ A) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ t : ℝ in atTop, cutoff D A t ≤ r.level 1 t ∧
      (r.level 1 t:ℝ) ≤ exp (selLog t) ∧ (r.level 1 t:ℝ) < (c*(8*(scaleT t:ℝ)))^8 := by
  filter_upwards [slot_level A D m z ha,selLog_bounds,scaleT_log,
    (tendsto_exp_atTop.comp (tendsto_pow_atTop (by decide : 100 ≠ 0))).eventually
      (eventually_gt_atTop (1/c^8)),eventually_gt_atTop (0:ℝ)] with t hf hl hs hh ht
  have hp : 0 < (scaleT t:ℝ) := Nat.cast_pos.mpr hs.1
  have h₁ : 1 < c^8 * exp (t^100) := (div_lt_iff₀' (by positivity)).mp hh
  have h₀ : 0 ≤ selLog t := log_natCast_nonneg _
  have h₂ : (r.level 1 t:ℝ) ≤ exp (3*t^100) := by
    refine (Nat.floor_le (exp_pos _).le).trans (exp_le_exp.mpr ?_)
    linarith only [hl.2.1,mul_nonneg h₀ r.pos.le,show 0 ≤ t^100 by positivity]
  refine ⟨hf.2.2.1.trans (Nat.floor_mono (exp_le_exp.mpr ?_)),
    h₂.trans (exp_le_exp.mpr (by linarith [hl.1,show 0 ≤ t^100 by positivity])),?_⟩
  · linarith only [mul_le_mul_of_nonneg_left
      (show (100:ℝ)/482 ≤ 1/4-2*r.u by linarith [r.small]) h₀]
  refine h₂.trans_lt ((lt_mul_of_one_lt_left (exp_pos _) h₁).trans_le ?_)
  rw [mul_pow,mul_assoc,← exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine le_trans ?_ (pow_le_pow_left₀ hp.le (by linarith : (scaleT t:ℝ) ≤ 8*scaleT t) 8)
  rw [← le_log_iff_exp_le (by positivity),log_pow]
  push_cast
  linarith [hs.2.1]

/-- The exponent selected in the moment schedule also absorbs the fixed constants
arising from an arbitrarily fine choice of margin. -/
structure Control (D : ℕ) (γ n p V M : ℝ) : Prop extends SizePack D γ n where
  fee : 2*D ≤ r.u*p*n^γ
  price : 25*(D:ℝ)^2*V ≤ r.u*M*n^γ

theorem control {P : ℕ → ℕ} (ha : LongEnough D γ P A) (hγ : 0 < γ) :
    ∀ᶠ t : ℝ in atTop, ∀ n p M V : ℝ, t^A ≤ n → 0 ≤ p → 0 ≤ M →
      1 ≤ p*t^101 → V ≤ M*t^101 → r.Control D γ n p V M := by
  filter_upwards [ha.size hγ,eventually_ge_atTop (2*(D:ℝ)/r.u),
    eventually_ge_atTop (25*(D:ℝ)^2/r.u),eventually_ge_atTop (0:ℝ)]
    with t ht h₁ h₂ h₀ n p M V hn hp hM hp' hV
  obtain ⟨hs,h₃⟩ := ht n hn
  have hu := r.pos
  refine ⟨hs, ?_, ?_⟩
  · refine (((div_le_iff₀ hu).mp h₁).trans ?_).trans
      (mul_le_mul_of_nonneg_left h₃ (by positivity))
    linarith only [mul_le_mul_of_nonneg_left hp' (show 0 ≤ t*r.u by positivity)]
  refine (mul_le_mul_of_nonneg_left hV (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_right ((div_le_iff₀ hu).mp h₂) (by positivity)).trans ?_
  exact le_trans (le_of_eq (by ring : t*r.u*(M*t^101) = r.u*M*t^102))
    (mul_le_mul_of_nonneg_left h₃ (by positivity))

variable {V : ℝ}

lemma budget {b p B K L : ℝ} (hb : r.Control D γ b p V B)
    (hn : 1 ≤ b) (hγ : 0 < γ) (h : K*L ≤ (4+65*r.u)*p) :
    K*L + (b^(-γ) + b^(-4*γ)*b^(2*γ))*D ≤ (4+66*r.u)*p := by
  have hn' := lt_of_lt_of_le zero_lt_one hn
  have he : b^(-4*γ)*b^(2*γ) ≤ b^(-γ) := by
    rw [← Real.rpow_add hn']
    exact Real.rpow_le_rpow_of_exponent_le hn (by linarith)
  have hh : 2*D*b^(-γ) ≤ r.u*p := by
    rw [Real.rpow_neg hn'.le,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
    exact hb.fee
  linarith only [h,hh,mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α := ℝ) D)]

lemma error {b p e B : ℝ} (hb : r.Control D γ b p V B)
    (hn : 0 < b) (hM : 0 ≤ B) (he : e ≤ r.u*p^2*B) :
    e + ((4+66*r.u)*p)^2/b^(-γ)*(D:ℝ)^2*(V*b^(-2*γ)) ≤ ((4+66*r.u)*p)*(r.u*p*B) := by
  have hu : 25*(D:ℝ)^2*V*b^(-γ) ≤ r.u*B := by
    rw [Real.rpow_neg hn.le,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
    exact hb.price
  have hv : b^(-2*γ) = (b^(-γ))^2 := by
    rw [← Real.rpow_mul_natCast hn.le]
    congr 1
    push_cast
    ring
  rw [hv,div_mul_eq_mul_div,div_mul_eq_mul_div,mul_div_assoc,
     mul_div_assoc V, pow_two (b^(-γ)), mul_div_cancel_right₀ _ (by positivity : b^(-γ) ≠ 0)]
  have hr : (4+66*r.u)^2 ≤ 25*(3+66*r.u) := by nlinarith [r.pos,r.small]
  have h := r.pos
  linarith only [he,mul_le_mul_of_nonneg_left hu (sq_nonneg ((4+66*r.u)*p)),
    mul_le_mul_of_nonneg_right hr (show 0 ≤ r.u*B*p^2 by positivity)]

section
variable {Γ Ω ι : Type*} [AddCommGroup Γ] [Fintype Γ] [Fintype ι] [NeZero k] [NeZero N]
  (G : WedgeGrid m k N γ C)

theorem finish_high (π₀ : O →+ Γ) (z : O) (T : ℕ) (hm : 0 < m) (hc : 1 ≤ C)
    (F : Fin 4 → Γ → ℝ) (hF : ∀ i x, F i x = 0 ∨ F i x = 1)
    (a : ι → ℝ) (φ : (ℤ × ℤ) → AddChar Γ ℂ → ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hp : ∀ g ∈ unitSquare m T, ∀ ξ i, 0 ≤ φ g ξ i)
    {θ ω p : ℝ} (hpos : 0 ≤ p)
    (hshift : ω + 40 * (C*N) / (unitRadius m T + (1:ℝ)) ≤ (2*r.u) * θ)
    (hgain : ∀ g ∈ unitSquare m T, ∀ i, gain (F i) a (φ g) ≤
      ((4+66*r.u)*p) * (∑ x, F i x ^ 2) + r.u*p*totalMass F)
    (hcost : ∀ g ∈ unitSquare m T, ∀ ξ,
      θ < cost6 (edgeSymbol π₀ z (positions realPeriod) (unitPool m T) ξ) →
      G.localCost π₀ z g ξ ≤ localValue a (φ g ξ) + ω) :
    (𝔼 ξ, highLoss π₀ z (positions realPeriod) (unitPool m T) F θ ξ) ≤
      (4+100*r.u) * p * totalMass F := by
  have hu := r.pos
  have hmain := G.high_aggregate π₀ z T hm hc F hF a φ ha hp (by positivity)
    hshift hgain hcost
  have hmass : 0 ≤ totalMass F := sum_nonneg fun i _ => sum_nonneg fun x _ => by
    rcases hF i x with h|h <;> simp [h]
  apply le_of_mul_le_mul_left _ (show 0 < 1-2*r.u by linarith [r.small])
  have hh : (4+66*r.u)+4*r.u ≤ (1-2*r.u)*(4+100*r.u) := by nlinarith [r.small]
  exact hmain.trans (by linarith only [mul_le_mul_of_nonneg_right hh (mul_nonneg hpos hmass)])

variable [NeZero D]

theorem gain_estimate (π₀ : O →+ Γ) (z : O) (g : ℤ × ℤ)
    (ho : OrderPack D γ) (hk : 36/γ^2 ≤ (k:ℝ)^γ)
    {φ : AddChar Γ ℂ → Fin D → ℝ}
    (hφ : ∀ ξ i, 0 ≤ φ ξ i) (hφ' : ∀ ξ, ∑ i, φ ξ i ≤ 1)
    (hf : ∀ ξ i, φ ξ i ≠ 0 → gateLevel D i ≤ G.localCost π₀ z g ξ)
    (P w : Γ → ℝ) (hw : ∀ x, 0 ≤ w x) (hp : ∀ x, (P x)^2 ≤ 1)
    (u : Γ → G.V → Fin D → ℝ) (b : Fin D → Fin D → ℝ) (hb : RealGram b)
    (hs : ∀ i j, b i j = b j i)
    (S : Finset Γ) (hS : ∀ x ∉ S, ∀ v, P (x + G.axis π₀ z g v) = 0)
    (hU : ∀ x ∈ S, ∀ v, P (x + G.axis π₀ z g v) ≠ 0 →
      w (x + G.axis π₀ z g v) = 1 ∧ ∀ i, u x v i = 1)
    {L K p M e : ℝ} (hL : 0 ≤ L) (hK : 0 ≤ K) (hp' : 0 < p) (hM : 0 ≤ M)
    (hV : 0 < V) (hloss : r.Control D γ G.V.card p V M)
    (hdiag : ∀ i, (gateLevel D i)^2 * b i i ≤ L * gateLevel D i)
    (hsmall : ∑ x, w x * gramValue b (fun i => layerTest P (gateLevel D) φ i x) ≤
      K * (∑ x, gramValue b (fun i => layerTest P (gateLevel D) φ i x)) + e)
    (hmain : K*L ≤ (4+65*r.u)*p) (herr : e ≤ r.u*p^2*M)
    (T : Finset Ω) (β : Ω → ℝ)
    (hβ : ∀ x ∈ T, 0 ≤ β x)
    (X Y : Fin D → Fin D → Ω → G.V → ℝ)
    (hc' : ∀ i j, CenterDom S T β (G.diffWeight π₀ z g w u b i j) (X i j) V)
    (hY : ∀ i j, gateLevel D i ≤ gateLevel D j →
      ∀ x ∈ T, ∀ v, |Y i j x v| ≤ (G.V.card:ℝ)^γ)
    (hm : ∀ i j, gateLevel D i ≤ gateLevel D j →
      ∀ (d : Bool) (n : ℕ), 0 < n → n ≤ 4*D →
      2*(n:ℝ)*(gateLevel D i + gateLevel D j) ≤ 4 →
      ∀ f : Slot n → G.V, models d T β (X i j) (Y i j) f ≤
        ModelBound D γ G.V.card d f) :
    gain P (gateLevel D) φ ≤ (4+66*r.u)*p * (∑ x, P x^2) + r.u*p*M := by
  have hu := r.pos
  have hγ : γ ≤ 1 := by linarith [ho.small 0,gateLevel_le (D := D) 0]
  have hn : 1 ≤ (G.V.card:ℝ) := Nat.one_le_cast.mpr G.rows_pos
  have hn' := lt_of_lt_of_le zero_lt_one hn
  refine G.gain_bound π₀ z g ho.pos hγ hk (fun i => (gateLevel_pos i).le) gateLevel_le
    hφ hφ' hf P w hw hp u b hb hs S hS hU (δ := G.cold) (by unfold cold; positivity)
    (B := V*(G.V.card:ℝ)^(-2*γ)) (by positivity)
    (fun i j hij => G.pair_count ho hloss.toSizePack i j hij hV S T β _ (X i j) (Y i j) hβ (hc' i j)
      (hY i j hij) (hm i j hij)) hL hK (by positivity)
    (r := (G.V.card:ℝ)^(-γ)) (by positivity) hdiag hsmall ?_ ?_
  · rw [Fintype.card_fin]
    exact r.budget hloss hn ho.pos hmain
  rw [Fintype.card_fin]
  exact r.error hloss hn' hM herr

end

section

structure Model (D M : ℕ) (t : ℝ)
    (q : ConeSelection m z ε δ c C (scaleT t) h S) [NeZero k]
    (G : WedgeGrid m k N γ C₀) : Prop where
  pos : 0 < scaleT t
  box : 0 < inner t
  draw : 0 < r.drawSize t
  one : ∀ i, 1 ≤ r.levels D t i
  diag : ∀ i, (gateLevel D i)^2 * r.matrix M D t i i ≤ r.rate M t * gateLevel D i
  sized : ∀ P ∈ r.divisors M t ∪ q.selSmall M, Prime P ∧ (P.absNorm:ℝ) < (c*(8*scaleT t))^8
  diagY : ∀ (j : Fin 4) (g : ℤ × ℤ) (i l : Fin D) (x : O × CubeDraw (r.drawSize t) r.count)
    (v : G.V), |q.selY (q.selSmall M) (r.divisors M t) (r.levels D t i) (r.levels D t l) j G g x v|
      ≤ (G.V.card:ℝ)^γ
  bound : ∀ (j : Fin 4) (g : ℤ × ℤ) (i l : Fin D) (b : Bool) (j₀ : ℕ),
    0 < j₀ → j₀ ≤ 4*D → 2*(j₀:ℝ)*(gateLevel D i + gateLevel D l) ≤ 4 →
    ∀ f : Slot j₀ → G.V,
      models b (q.selSamples (inner t) (r.drawSize t) r.count) (q.selPay (inner t))
      (q.selX (q.selSmall M) (r.divisors M t) (r.levels D t i) (r.levels D t l) j G g)
      (q.selY (q.selSmall M) (r.divisors M t) (r.levels D t i) (r.levels D t l) j G g) f ≤
        ModelBound D γ G.V.card b f

theorem fit [NeZero D] (p : Plan m D selWalkPower) (hz : z ≠ 0) (hc : 0 < c) :
    ∀ᶠ t : ℝ in atTop, ∀ {h ε δ C}
      (q : ConeSelection m z ε δ c C (scaleT t) h (shellSplit m z (scaleT t)))
      {N : ℕ} (G : WedgeGrid m p.k N p.γ p.C),
      t^p.A ≤ (G.V.card:ℝ) → (G.V.card:ℝ) ≤ t^(p.A+1) →
      r.Model D (cutoff D p.A t) t q G := by
  filter_upwards [scaleT_log,selLog_bounds,selLog_atTop.eventually selScale_eventually,
    r.diag D,slot_level p.A D m z p.long_int,r.range_bounds p.A D m z p.long_int hc,r.crt p.A D m,
    gap_small D p.A,r.cover_eventually,
    (cutoff_atTop D p.A).eventually (eventually_gt_atTop 0),
    eventually_ge_atTop (nrm z:ℝ), eventually_ge_atTop (2:ℝ)]
    with t hT hl hs hd hf hu hcrt hg hbox hM hZ ht' h ε δ C q N G hn hn'
  let M := cutoff D p.A t
  have hL : 1 ≤ selLog t := by linarith only [hs.1]
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hbox
  obtain ⟨hp,hdis,hA,hJ⟩ := q.sel_sets hf.1 hf.2.1 hu.1
  have hp' : ∀ P ∈ r.divisors M t ∪ q.selSmall M, Prime P ∧ (P.absNorm:ℝ) ≤ exp (selLog t) :=
    fun P hP => ⟨(hp P hP).1, (Nat.cast_le.mpr (hp P hP).2).trans hu.2.1⟩
  have hE (i : Fin D) : 1 ≤ r.levels D t i := (hd i).1
  refine ⟨hT.1,h₁,h₂,hE,fun i => (hd i).2 M,fun P hP => ⟨(hp P hP).1,
    (Nat.cast_le.mpr (hp P hP).2).trans_lt hu.2.2⟩,?_,?_⟩
  · intro j g i l x v
    exact (q.selY_bound hs (selUpper_prime M (r.level 1 t))
      (fun P hP => (hp' P (mem_union_left _ hP)).2) (hE i) (hE l)
      (q.selSmall M) j G g x v).trans
        (p.small_Y ht' ⟨zero_le_one.trans hL,hL,hl.2.2⟩ hn)
  intro j g i l b r _ hr hdim f
  refine (q.selModels hs hp' hdis hA hJ h₁ h₂ h₃ h₄ (hE i) (hE l) hM
    (hcrt q i l r hdim) j G g hz (cutoff_sep D z ht' hZ G p.long.gamma hn') b f).trans ?_
  exact p.long.model p.order.pos ht' hn hn' (zero_le_one.trans hL) hl.2.2 hr (hg r hr) b f

variable (q : ConeSelection m z ε δ c C (scaleT t) h S)
variable [NeZero k] [NeZero N] (G : WedgeGrid m k N γ C₀)

/-- Remaining small-prime inequality for a test function. -/
def Screened (q : ConeSelection m z ε δ c C (scaleT t) h S)
    (M n : ℕ) [Fintype (Γ n)] (j : Fin 4)
    (φ : AddChar (Γ n) ℂ → Fin D → ℝ) (Z : ℝ) : Prop :=
  let tests := fun x => gramValue (r.matrix M D t)
    (fun i => layerTest (q.F n j) (gateLevel D) φ i x)
  ∑ x, q.selMask n (inner t) (q.selSmall M) j x * tests x ≤
    Z * (∑ x, tests x) + r.u * q.density^2 * totalMass (q.F n)

set_option maxHeartbeats 800000 in
theorem estimate [NeZero D] [Fintype (Γ n)]
    (hs : r.Model D M t q G) (ho : OrderPack D γ) (hk : 36/γ^2 ≤ (k:ℝ)^γ)
    (hc : 0 ≤ c) (hn : h + 4*inner t < n)
    (hi : Set.InjOn (gridMap n) (↑q.cell : Set O)) (j : Fin 4) (g : ℤ × ℤ)
    (haxis : ∀ v : G.V, ht (z*(unitScale m g:O)*(v:O)) ≤ inner t)
    {φ : AddChar (Γ n) ℂ → Fin D → ℝ}
    (hφ : ∀ ξ i, 0 ≤ φ ξ i) (hφ' : ∀ ξ, ∑ i, φ ξ i ≤ 1)
    (hf : ∀ ξ i, φ ξ i ≠ 0 → gateLevel D i ≤ G.localCost (gridMap n) z g ξ)
    (hloss : r.Control D γ G.V.card q.density
      (q.selPrice (inner t) (r.drawSize t) r.count) (totalMass (q.F n)))
    {Z : ℝ} (hZ : 0 ≤ Z) (hmain : Z*r.rate M t ≤ (4+65*r.u)*q.density)
    (hsmall : r.Screened q M n j φ Z) :
    WedgeGrid.gain (q.F n j) (gateLevel D) φ ≤ (4+66*r.u)*q.density * (∑ x, q.F n j x^2) +
      r.u*q.density*totalMass (q.F n) := by
  have hp : ∀ P ∈ r.divisors M t ∪ q.selSmall M, Prime P := fun P hP => (hs.sized P hP).1
  have hP := q.F_indicator hi
  have hm : 0 ≤ totalMass (q.F n) :=
    sum_nonneg fun i _ => sum_nonneg fun x _ => by rcases hP i x with h|h <;> simp [h]
  refine r.gain_estimate G (gridMap n) z g ho hk hφ hφ' hf (q.F n j)
    (q.selMask n (inner t) (q.selSmall M) j) (q.selMask_nonneg _ _ _ _)
    (fun x => by rcases hP j x with h|h <;> simp [h])
    (q.selU n (inner t) (r.divisors M t) j (r.levels D t) G g) (r.matrix M D t)
    (selCov_gram (selUpper_prime _ _) _) (fun i l => selCov_symm _ _ _)
    (q.selCenters (inner t) n)
    (fun x hx => q.sel_wedge_outside G g j x hx haxis)
    (fun x _ => q.selPrime_one hn hc hs.sized j G g hs.one x)
    (r.rate_nonneg M t) hZ (q.density_pos hs.pos) hm (q.selPrice_pos hs.box)
    hloss hs.diag hsmall hmain le_rfl
    (q.selSamples (inner t) (r.drawSize t) r.count) (q.selPay (inner t))
    (fun x _ => q.selPay_nonneg _ _)
    (fun i l => q.selX (q.selSmall M) (r.divisors M t) (r.levels D t i) (r.levels D t l) j G g)
    (fun i l => q.selY (q.selSmall M) (r.divisors M t) (r.levels D t i) (r.levels D t l) j G g) ?_
    (fun i l _ x _ => hs.diagY j g i l x) (fun i l _ => hs.bound j g i l)
  intro i l
  refine q.sel_dom _ _ (fun x _ hx _ => q.selDiff_eq hn hp j G g (r.levels D t) i l haxis hx)
    (by omega) hs.draw hs.box

end

def Task [NeZero D] (p : Plan m D selWalkPower)
    (q : FiberShell m z ε δ c C t) (a : UnitGridChoice q) [Fintype (Γ a.n)]
    (θ : ℝ) : Prop :=
  ∀ {N : ℕ} [NeZero N] (G : WedgeGrid m p.k N p.γ p.C),
    t^p.A ≤ (G.V.card:ℝ) → (G.V.card:ℝ) ≤ t^(p.A+1) →
    ∃ φ, GateSystem (D := D) G (gridMap a.n) z (scaleT t) θ φ ∧
    ∃ Z : ℝ, 0 ≤ Z ∧ Z ≤ (1+r.u) * primeDensity (q.selSmall (cutoff D p.A t)) ∧
      ∀ g ∈ unitSquare m (scaleT t), ∀ j, r.Screened q (cutoff D p.A t) a.n j (φ g) Z

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem main_bound [NeZero D] (p : Plan m D selWalkPower)
    (hm : 0 < m) (hz : z ≠ 0) (hθ : 0 < θ) (hD : 2*(D:ℝ)⁻¹ ≤ r.u*θ)
    (he : 0 < ε) (he' : ε ≤ 1/1000) (hδ : 0 < δ) (hc : 0 < c) (C : ℝ) :
    ∀ᶠ t : ℝ in atTop, ∀ (q : FiberShell m z ε δ c C t) (a : UnitGridChoice q)
      [Fintype (Γ a.n)], r.Task p q a θ →
      (𝔼 ξ, highLoss (gridMap a.n) z (positions realPeriod) (unitPool m (scaleT t))
        (q.F a.n) θ ξ) ≤ (4+100*r.u) * q.density * totalMass (q.F a.n) := by
  have hpos := r.pos
  filter_upwards [p.schedule hm (by positivity : 0 < 1000*r.u*θ),r.fit p hz hc,axis_small p.A z hm,
    r.volume hδ,scaleT_log,density_floor m hz,slot_level p.A D m z p.long_int,
    (tendsto_pow_atTop (by decide : 100 ≠ 0)).eventually (eventually_ge_atTop (100000:ℝ)),
    r.control p.long p.order.pos, eventually_gt_atTop (0:ℝ)] with t hsch hfit hax hvol hT hd hf htl hct ht q a inst htask
  obtain ⟨N,hN,hshift,G,hl,hu,_⟩ := hsch
  let : NeZero N := ⟨hN.ne'⟩
  obtain ⟨φ,hφ,Z,hZ,hZ',hsm⟩ := htask G hl hu
  have hs := hfit q G hl hu
  have hi := q.cell_injective a.inj
  have hP := q.F_indicator hi
  have hM : 0 ≤ totalMass (q.F a.n) :=
    sum_nonneg fun j _ => sum_nonneg fun x _ => by rcases hP j x with h|h <;> simp [h]
  have hmain : Z * r.rate (cutoff D p.A t) t ≤ (4+65*r.u) * q.density := by
    exact r.small_main q hf.1 hf.2.1 hZ'
  have hv := hvol (n := a.n) (by linarith only [a.lo,sq_nonneg (unitRoom (scaleT t))])
  have hp := q.density_pos hT.1
  have hp' := hd q
  have hls := hct _ _ _ _ hl hp.le hM hp'
    (q.selPrice_mass hT.1 he he' a.level a.size hv ht hp')
  have hn := inner_size htl hT.2.1 a.lo
  refine r.finish_high G (gridMap a.n) z (scaleT t) hm p.one (q.F a.n) hP
    (gateLevel D) φ (fun i => (gateLevel_pos i).le) hφ.pos hp.le
    (ω := 2*(D:ℝ)⁻¹) (by linarith only [hD,hshift]) ?_ hφ.cover
  intro g hg j
  exact r.estimate q G hs p.order p.large hc.le hn hi j g
    (hax G p.long.gamma hu g hg) (hφ.pos g hg) (hφ.mass g hg) (hφ.support g hg)
    hls hZ hmain (hsm g hg j)

open Twenty.Window

def gapBound (D : ℕ) := r.u/(5*(D:ℝ)^3)

lemma gapBound_pos (D : ℕ) [NeZero D] : 0 < r.gapBound D := by
  have hd := Nat.cast_pos (α:=ℝ) |>.mpr (Nat.pos_of_ne_zero (NeZero.ne D))
  have hu := r.pos
  unfold gapBound
  positivity

lemma transfer [NeZero D] {p ρ P B : ℝ}
    (hp : 0 ≤ p) (hM : 0 ≤ B) (hρ : ρ*P ≤ (4+65*r.u)*p) :
    (D:ℝ)^2 * ((D:ℝ)*P) * (r.gapBound D * ρ * B * p) ≤ r.u * p^2*B := by
  have hd : 0 < (D:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne D))
  have hu := r.pos
  have h₁ : ρ*P ≤ 5*p := hρ.trans (mul_le_mul_of_nonneg_right (by linarith [r.small]) hp)
  calc
    _ = (ρ*P)*r.u*B*p/5 := by unfold gapBound; field_simp
    _ ≤ (5*p)*r.u*B*p/5 := by gcongr
    _ = r.u*p^2*B := by ring

lemma screen [NeZero D] (q : ConeSelection (freezeStep Y) z ε δ c C (scaleT t) h S)
    [Fintype (Γ n)] (j : Fin 4) (φ : AddChar (Γ n) ℂ → Fin D → ℝ)
    (hf : ∀ i, (gateLevel D i)^2 * r.matrix M D t i i ≤ r.rate M t * gateLevel D i)
    (hn : h + 4 * inner t < n) (hp : 0 ≤ q.density) (hm : 0 ≤ totalMass (q.F n))
    (hρ : primeDensity (q.selGood M) * r.rate M t ≤ (4+65*r.u) * q.density)
    (h : let f := layerTest (q.F n j) (gateLevel D) φ
      ∀ i l, |(∑ x, q.selMask n (inner t) (q.selGood M) j x * (star (f i x)*f l x).re) -
        primeDensity (q.selGood M) * (∑ x, q.selMask n (inner t) ∅ j x *
          (star (f i x)*f l x).re)| ≤ r.gapBound D * primeDensity (q.selGood M) *
            totalMass (q.F n) * q.density) :
    r.Screened q M n j φ (primeDensity (q.selGood M)) := by
  have hb : RealGram (r.matrix M D t) := selCov_gram (selUpper_prime _ _) _
  have hs : ∀ i l, r.matrix M D t i l = r.matrix M D t l i := fun _ _ => selCov_symm _ _ _
  have hp' := r.rate_nonneg M t
  have hz : 0 < primeDensity (q.selGood M) :=
    primeDensity_pos fun P hP => (q.selGood_properties hP).1
  have h₀ (x) : q.selMask n (inner t) ∅ j x ≤ 1 := by
    rcases q.selMask_binary j hn ∅ x with h|h <;> simp [h]
  exact (gram_transfer hb _ (mask_compare q n (inner t) j
    (I:=q.selGood M) (J:=q.selSmall M) (filter_subset ..)) h₀ hz.le
    (mul_nonneg (Nat.cast_nonneg D) hp')
    (mul_nonneg (mul_nonneg (mul_nonneg (r.gapBound_pos D).le hz.le) hm) hp)
    (gram_entry hb hs hp' hf) h).trans (add_le_add le_rfl (r.transfer hp hm hρ))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem screens (D : ℕ) [NeZero D] (hz : z ≠ 0) (hθ : 0 < θ) :
    ∀ᶠ Y : ℕ in atTop, ∀ (p : Plan (freezeStep Y) D selWalkPower) {ε δ c C : ℝ},
      0 < ε → ε ≤ 1/1000 → 0 < δ → 0 < c → ∀ᶠ t : ℝ in atTop,
      ∀ (q : FiberShell (freezeStep Y) z ε δ c C t) (a : UnitGridChoice q)
        [Fintype (Γ a.n)], r.Task p q a θ := by
  obtain ⟨R,hR,hdiag⟩ := diagWave_bounds hz
  have ht : 0 < θ/120 := by positivity
  have ht' := (testPrice_bounds hR θ).1
  filter_upwards [hdiag,screen_polar hz ht ht' (r.gapBound_pos D) (startRadius D θ),
    r.good_density] with Y hs hpol hd p ε δ c C he he' hδ hc
  have hy := freezeStep_pos Y
  filter_upwards [hs (C:=C) he he' hδ hc,hpol D p.A he he' hδ c C,base_band hy z,
    local_band p.A hy z,r.diag D,support_budget,slot_level p.A D _ z p.long_int,
    scaleT_log,(tendsto_pow_atTop (by decide : 100 ≠ 0)).eventually
      (eventually_ge_atTop (100000:ℝ))]
    with t hE hP hb hl hcov hr hh hT htl q a inst N inst' W _ hW
  let M := cutoff D p.A t
  have hp := q.density_pos hT.1
  have hM : 0 ≤ totalMass (q.F a.n) :=
    le_trans (by positivity) (q.F_mass_lower hT.1 he he' a.level a.size)
  have h₁ : 0 < primeDensity (q.selGood M) :=
    primeDensity_pos fun P hP => (q.selGood_properties hP).1
  have h₂ : 0 < primeDensity (q.selSmall M) :=
    primeDensity_pos fun P hP => (q.selSmall_mem hP).1
  have hρ : primeDensity (q.selGood M) * r.rate M t ≤ (4+65*r.u) * q.density := by
    exact r.small_main q hh.1 hh.2.1 (hd q M)
  have hn := inner_size htl hT.2.1 a.lo
  refine ⟨packet W (gridMap a.n) z (scaleT t) D θ,packet_system _ _ _ _ hθ,
    primeDensity (q.selGood M),h₁.le,hd q M,?_⟩
  intro g hg j
  refine r.screen q j _ (fun i => (hcov i).2 M) hn hp.le hM hρ ?_
  intro f i l
  have hxy (b : ℝ) : OnEdges a.n (freezeStep Y) (scaleT t) z (θ/120)
      (paired (f i) (f l) b) :=
    packet_edges W z (scaleT t) hθ g (q.F a.n j) i l b
  have htst (b : ℝ) (hb' : |b| ≤ 1) (r : ℕ) (h₀ : startRadius D θ ≤ r)
      (hrt : (r:ℝ)^2400 ≤ t) :
      Prepared q a.n t r (testPrice θ R) (paired (f i) (f l) b) := by
    have hF := hE q a j
    exact packet_prepared q W g j i l hb' hθ hR hM hp.le h₀ (hr h₀ hrt)
      (hb q (gridMap a.n)) (hl q W p.long.gamma hW g hg (gridMap a.n)) hF.1 hF.2
  refine hP q a le_rfl j (f i) (f l) ?_ ?_ ?_ ?_
  · rw [← paired_plus]
    exact hxy _
  · rw [← paired_minus]
    exact hxy _
  · rw [← paired_plus]
    exact htst _ (by norm_num)
  · rw [← paired_minus]
    exact htst _ (by norm_num)

theorem high_component (hz : z ≠ 0) (hθ : 0 < θ) :
    ∀ᶠ Y : ℕ in atTop, ∀ {ε δ c C : ℝ}, 0 < ε → ε ≤ 1/1000 → 0 < δ → 0 < c →
      ∀ᶠ t : ℝ in atTop, ∀ (q : FiberShell (freezeStep Y) z ε δ c C t)
        (a : UnitGridChoice q) [Fintype (Γ a.n)],
      (𝔼 ξ,highLoss (gridMap a.n) z (positions realPeriod) (unitPool (freezeStep Y) (scaleT t))
        (q.F a.n) θ ξ) ≤ (4+100*r.u) * q.density * totalMass (q.F a.n) := by
  have hpos := r.pos
  obtain ⟨D,hD⟩ := exists_nat_gt (2/(r.u*θ))
  have h₀ : 0 < (D:ℝ) := lt_trans (by positivity) hD
  let : NeZero D := ⟨(Nat.cast_pos.mp h₀).ne'⟩
  have hD' : 2*(D:ℝ)⁻¹ ≤ r.u*θ := by
    rw [← div_eq_mul_inv,div_le_iff₀ h₀]
    linarith only [(div_lt_iff₀ (by positivity : 0 < r.u*θ)).mp hD]
  filter_upwards [r.screens D hz hθ] with Y hs ε δ c C he he' hδ hc
  obtain ⟨p⟩ := choose_plan (freezeStep_pos Y) D selWalkPower
  filter_upwards [hs p (C:=C) he he' hδ hc,
    r.main_bound p (freezeStep_pos Y) hz hθ hD' he he' hδ hc C] with t hh hp q a inst
  exact hp q a (hh q a)


end Margin
end WedgeGrid
end
end Twenty

namespace Twenty.Window
open Twenty.WedgeGrid Twenty.ConeSelection

/-- The high contribution can be bounded with any prescribed coefficient above four. -/
theorem high_component_sharp {z : O} {θ : ℝ} (hz : z ≠ 0) (hθ : 0 < θ)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ Y : ℕ in atTop, ∀ {ε δ c C : ℝ}, 0 < ε → ε ≤ 1/1000 → 0 < δ → 0 < c →
      ∀ᶠ t : ℝ in atTop, ∀ (q : FiberShell (freezeStep Y) z ε δ c C t)
        (a : UnitGridChoice q) [Fintype (Γ a.n)],
      (𝔼 ξ,highLoss (gridMap a.n) z (positions realPeriod) (unitPool (freezeStep Y) (scaleT t))
        (q.F a.n) θ ξ) ≤ (4+η) * q.density * totalMass (q.F a.n) := by
  let r : Margin := ⟨min (1/1000) (η/100),by positivity,min_le_left _ _⟩
  filter_upwards [r.high_component hz hθ] with Y hy ε δ c C he he' hδ hc
  filter_upwards [hy (C:=C) he he' hδ hc,scaleT_log] with t ht hT q a inst
  have hp := q.density_pos hT.1
  have hm : 0 ≤ totalMass (q.F a.n) :=
    le_trans (by positivity) (q.F_mass_lower hT.1 he he' a.level a.size)
  have hu : r.u ≤ η/100 := min_le_right _ _
  exact (ht q a).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith) hp.le) hm)

end Twenty.Window
