import Conjectures.Goldbach.AgocHighdegZzetaSevenAllspaceUniversalConjecture.Part013
import Conjectures.Goldbach.AgocHighdegZzetaSevenAllspaceUniversalConjecture.Part006
import Conjectures.Goldbach.AgocHighdegZzetaSevenAllspaceUniversalConjecture.Part012
import Conjectures.Goldbach.AgocHighdegZzetaSevenAllspaceUniversalConjecture.Part004

-- HighTail
section
open scoped Classical BigOperators
open Finset Real
namespace Seven
noncomputable section

variable {Γ : Type*} [AddCommGroup Γ] [Fintype Γ] {t C A v : ℝ}
    {r : ℚ} {m : ℕ} {z : O} {s : Finset (ℤ × ℤ)}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
theorem unit_high_moment (q : O →+ Γ)
    (hr : |logBeta / logAlpha - (r : ℝ)| < 1 / (r.den : ℝ)^2)
    (h : HighScale t C A) (ht : scaleLength r.den = t^100)
    (hm : 0 < m) (hz : z ≠ 0)
    (hC : 1 ≤ C) (hx : ∀ u ∈ s, cubicHeight (unitScale m u) ≤ exp (C*t^100))
    (hq : Set.InjOn q (sparseDifferences s (unitFrequency m z)))
    (hv : t^5 ≤ v) (hl : v*(highWidth t)^40 ≤ t^100)
    (hp : Set.InjOn q (shortWindow s (unitFrequency m z) (2*highOrder t v+2)))
    (a : ℤ × ℤ → ℂ) (hA : 1 ≤ A) (ha : ∀ u ∈ s, ‖a u‖ ≤ A)
    (hV : (∑ u ∈ s, ‖a u‖^2) ≤ highWidth t * (t^100)^2) :
    (𝔼 ξ, sparseRe s (unitQ q m z) a ξ ^ (2*highOrder t v)) ≤
      (17 * (t^100*v/highWidth t)^2)^highOrder t v := by
  let w := highWidth t
  let L := t^100
  let k := highOrder t v
  let N := ⌊3 * (C*L)⌋₊ + 1
  let G := h.moments hv hl
  have ht0 := h.pos
  have h1 := h.small.one
  have h₁ : 1 ≤ w := h.one
  have h₂ : 0 < C := zero_lt_one.trans_le hC
  have hk : 0 < k := Nat.cast_pos.mp G.lower
  have hGH : w ≤ 3 * (C*L) := by
    have hr' : t ≤ L := le_self_pow₀ h1 (show 100 ≠ 0 by decide)
    exact h.width_le.trans (hr'.trans (by nlinarith only [hC,G.lpos]))
  have hN : (N:ℝ) ≤ w*L := by
    have h₀ : (N:ℝ) ≤ 3*(C*L)+1 := by
      rw [show N = ⌊3*(C*L)⌋₊+1 from rfl, Nat.cast_add,Nat.cast_one]
      exact add_le_add_left (Nat.floor_le (by unfold L; positivity)) _
    refine h₀.trans ?_
    have hl' : 1 ≤ L := G.scale
    have hh : 3*C+1 ≤ w := h.count
    nlinarith only [hl',mul_le_mul_of_nonneg_right hh (zero_le_one.trans hl')]
  have hnG : 3*(C*L) < (N:ℝ)*w := by
    have hh : 3*(C*L) < (N:ℝ) := by simpa [N] using Nat.lt_floor_add_one (3*(C*L))
    exact hh.trans_le (le_mul_of_one_le_right (by positivity) h₁)
  have hw : 1 / L^3 ≤ 1 := (div_le_one (by unfold L; positivity)).mpr (one_le_pow₀ G.scale)
  have hF : 144 * k * unitLayerC^2 * w^2 * (C*L) * A^4 ≤ (w^2 * sqrt (k*L))^2 := by
    have hl' : 0 < L := G.lpos
    rw [mul_pow,sq_sqrt (by positivity)]
    calc
      _ = 144 * unitLayerC^2 * C * A^4 * ((k:ℝ) * w^2 * L) := by ring
      _ ≤ w^2 * ((k:ℝ) * w^2 * L) := mul_le_mul_of_nonneg_right h.layer (by positivity)
      _ = _ := by ring
  have hd : 0 < L*v/w := div_pos (mul_pos G.lpos G.vpos) G.wpos
  have hf : 0 < w^2 * sqrt (k*L) := by
    have := G.wpos
    have := G.lpos
    unfold w L
    positivity
  have hh := unit_moment q hm hz s hq hk (show 0 < N from Nat.succ_pos _) hp h₁ hGH
    hnG hw (h.separate G.bound) hx a hA ha hd hf G.small (G.big (Nat.cast_nonneg _) hN) hF
  have hQ := h.ratio (moment_ratio_bound hr h.small ht hm s hC hx) hv
  exact hh.trans (pow_le_pow_left₀ (by positivity) (G.error hN (Nat.cast_nonneg _) hQ hV) _)

set_option maxRecDepth 4096 in
theorem unit_high_complex (q : O →+ Γ)
    (hr : |logBeta / logAlpha - (r : ℝ)| < 1 / (r.den : ℝ)^2)
    (h : HighScale t C A) (ht : scaleLength r.den = t^100)
    (hm : 0 < m) (hz : z ≠ 0)
    (hC : 1 ≤ C) (hx : ∀ u ∈ s, cubicHeight (unitScale m u) ≤ exp (C*t^100))
    (hq : Set.InjOn q (sparseDifferences s (unitFrequency m z)))
    (hv : t^5 ≤ v) (hl : v*(highWidth t)^40 ≤ t^100)
    (hp : Set.InjOn q (shortWindow s (unitFrequency m z) (2*highOrder t v+2)))
    (a : ℤ × ℤ → ℂ) (hA : 1 ≤ A) (ha : ∀ u ∈ s, ‖a u‖ ≤ A)
    (hV : (∑ u ∈ s, ‖a u‖^2) ≤ highWidth t * (t^100)^2) :
    (𝔼 ξ : AddChar Γ ℂ, ‖∑ i ∈ s, a i * ξ (unitQ q m z i)‖^(2*highOrder t v)) ≤
      (8 * (17 * (t^100*v/highWidth t)^2))^highOrder t v := by
  have hk : 0 < highOrder t v := Nat.cast_pos.mp (h.moments hv hl).lower
  apply complex_moment _ hk (by positivity)
  · simp only [Complex.re_sum]
    exact unit_high_moment q hr h ht hm hz hC hx hq hv hl hp a hA ha hV
  let a' (i : ℤ × ℤ) := -Complex.I * a i
  have hh (i) : ‖a' i‖ = ‖a i‖ := by simp [a']
  have hi := unit_high_moment q hr h ht hm hz hC hx hq hv hl hp a' hA
    (fun u hu => (hh u).trans_le (ha u hu)) (by simpa only [hh] using hV)
  have he (i) (ξ : AddChar Γ ℂ) :
      (a' i * ξ (unitQ q m z i)).re = (a i * ξ (unitQ q m z i)).im := by
    unfold a'
    rw [mul_assoc]
    simp
  simp only [sparseRe,he] at hi
  simpa only [Complex.im_sum] using hi

lemma high_order_payment (h : HighScale t C A) (hv : t^5 ≤ v) {Y : ℝ}
    (hy : Y ≤ log (t^100)) :
    Y * (1/4:ℝ)^(highOrder t v) ≤ exp (-(v*highWidth t)/2) := by
  have h₁ : 1 ≤ v := (one_le_pow₀ h.small.one (n:=5)).trans hv
  have h₂ : Y ≤ v := by
    have ht := h.pos
    rw [Real.log_pow] at hy
    have hl : log t ≤ t := (log_le_sub_one_of_pos ht).trans (by linarith)
    have ht' : 100 ≤ t^4 := by
      have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 32) h.small.large 4
      norm_num at hp
      linarith
    exact hy.trans ((mul_le_mul_of_nonneg_left hl (by positivity)).trans
      ((mul_le_mul_of_nonneg_right ((by norm_num : (↑(100:ℕ):ℝ) ≤ 100).trans ht') ht.le).trans
        ((pow_succ t 4).symm.le.trans hv)))
  have hk : highWidth t * v < (highOrder t v:ℝ) + 1 := Nat.lt_floor_add_one _
  have he : (1/4:ℝ) ≤ exp (-1) := by
    rw [exp_neg,inv_eq_one_div]
    exact one_div_le_one_div_of_le (exp_pos _) (exp_one_lt_three.le.trans (by norm_num))
  refine (mul_le_mul (h₂.trans (by linarith [add_one_le_exp v] : v ≤ exp v))
    (pow_le_pow_left₀ (by norm_num) he (highOrder t v)) (by positivity) (exp_pos _).le).trans ?_
  rw [← exp_nat_mul,← exp_add,exp_le_exp]
  nlinarith only [h₁,hk,mul_le_mul_of_nonneg_right h.large (zero_le_one.trans h₁)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem signal_high_tail {n : ℕ} [Fintype (GridGroup n)]
    (hr : |logBeta / logAlpha - (r : ℝ)| < 1 / (r.den : ℝ)^2)
    (h : HighScale t C A) (ht : scaleLength r.den = t^100)
    (hm : 0 < m) (hz : z ≠ 0)
    (hC : 1 ≤ C) (hx : ∀ u ∈ s, cubicHeight (unitScale m u) ≤ exp (C*t^100))
    (hq : Set.InjOn (gridMap n) (sparseDifferences s (unitFrequency m z)))
    (hv : t^5 ≤ v) (hl : v*(highWidth t)^40 ≤ t^100)
    (hp : Set.InjOn (gridMap n) (shortWindow s (unitFrequency m z) (2*highOrder t v+2)))
    {α : Type} {S : Finset α} {u : α → ℤ × ℤ → ℂ} {τ : ℝ}
    (hA : 1 ≤ A) (hu : ∀ d ∈ S, ∀ i ∈ s, ‖u d i‖ ≤ A)
    (hV : ∀ d ∈ S, (∑ i ∈ s, ‖u d i‖^2) ≤ highWidth t * (t^100)^2)
    (hS : (S.card:ℝ) ≤ log (t^100)) (hτ : 100 * t^100 * v / highWidth t ≤ τ) :
    chance (fun ξ : AddChar (GridGroup n) ℂ => 1/4 ≤ tableSignal s m z S u τ ξ) ≤
      exp (-(v*highWidth t)/2) := by
  have hw := (h.moments hv hl).wpos
  have hv' := (h.moments hv hl).vpos
  have ht' := h.pos
  have hp' : 0 < τ := lt_of_lt_of_le (by positivity) hτ
  refine le_trans (signal_chance hp' ?_) (high_order_payment h hv hS)
  intro d hd
  refine moment_chance
    (unit_high_complex (gridMap n) hr h ht hm hz hC hx hq hv hl hp (u d) hA (hu d hd) (hV d hd))
    (by positivity) (by positivity) ?_
  apply le_trans _ (pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_right hτ (by norm_num : (0:ℝ) ≤ 4)) 2)
  rw [show 100 * t^100 * v / highWidth t / 4 = 25 * (t^100 * v / highWidth t) by ring,
    mul_pow 25]
  linarith only [sq_nonneg (t^100 * v / highWidth t)]

end
end Seven
end

-- RampCertificate
section
open scoped Classical
open Finset
open Real (exp exp_pos exp_add exp_le_exp exp_neg)

namespace Seven
noncomputable section

structure SectorConditions (b W e : ℝ) (H k : ℕ) : Prop where
  positive : 0 < b
  weight : 0 ≤ W
  order : 0 < k
  nonneg : 0 ≤ e
  unit : e ≤ 1
  small : (k+1:ℝ)^2 * (b+1)^k * e ≤ 1
  size : 2*b ≤ k+1
  rare : 6*(k+1:ℝ)*((H+k:ℝ)*W)*exp b ≤ 1

structure GramConditions (b c A R₀ R₁ ε t D : ℝ) (H : ℕ) : Prop where
  rank : A ≤ H
  start : 1 ≤ R₀
  scale : 800 ≤ A
  room : R₁ ≤ 0.01*A
  nonneg : 0 ≤ R₁
  size : b ≤ 0.005*A
  coeff : c ≤ exp (0.005*A)
  eps : 0 ≤ ε
  large : 1 ≤ ε^2 * exp (0.1*R₀)
  small : c * H * ε ≤ 1/4
  time : 0 < t
  time' : 12 * H * t ≤ 1
  bound : 0 ≤ D
  diff : H * D ≤ t^3/4
  cost : c^4 ≤ D * exp R₀

variable {P Γ : Type*} [AddCommGroup Γ] (F : P → Type*) [∀ p, AddCommGroup (F p)]
    (π : ∀ p, Γ →+ F p) [Fintype P] [∀ p, Fintype (F p)] [∀ p, Nontrivial (F p)]

variable {A R₀ R₁ W e ε t D : ℝ} {H k : ℕ} {f : AddChar Γ ℂ → ℝ}

abbrev gainRate := sieveSaving (sieveB F)
abbrev penaltyRate (k : ℕ) := sievePenalty (sieveB F) k

omit [∀ p, Nontrivial (F p)] [∀ p, AddCommGroup (F p)] in
lemma gainRate_pos : 0 < gainRate F := by unfold gainRate sieveSaving; positivity

omit [∀ p, Nontrivial (F p)] [∀ p, AddCommGroup (F p)] in
lemma penaltyRate_pos (hb : 0 < sieveB F) (k : ℕ) : 0 < penaltyRate F k := by
  unfold penaltyRate sievePenalty
  positivity

set_option maxHeartbeats 900000 in
lemma ramp_setup (u : SectorConditions (sieveB F) W e H k)
    (v : GramConditions (sieveB F) (penaltyRate F k) A R₀ R₁ ε t D H)
    (hl : ∀ p, R₀ ≤ charge F p) (hw : ∀ p, sieveW F p ≤ W)
    (hf : ∀ β, SectorEstimate F π (fun x => 1 ≤ f x) β H k e)
    {l : ℝ} (hs : l ≤ 0) :
    RowSetup F π (chargeSet F A) (fun x => rampDiag f (gainRate F) x - l)
      (penaltyRate F k) (rampMask F π k f) (rampScreen F π k f) (gramBias F) H ε t D := by
  have hA := v.scale
  refine ⟨(mem_chargeSet F _ _).mpr (by simp [bill]; linarith),?_,
    charge_limit F v.rank (fun p => v.start.trans (hl p)),(penaltyRate_pos F u.positive k).le,
    ramp_fixed F π k f,(fun _ _ => ramp_bound _),ramp_agree F π k f,(fun _ => ramp_bound _),
    (fun _ => (exp_pos _).le),?_,v.eps,?_,?_,v.small,v.time,v.time',v.bound,v.diff,?_,?_⟩
  · intro I hI p _
    exact (mem_chargeSet F _ _).mpr ((bill_mono F (erase_subset _ _)).trans
      ((mem_chargeSet F _ _).mp hI))
  · intro p
    rw [gramBias,Real.exp_le_one_iff]
    linarith only [charge_nonneg F p]
  · intro p
    rw [mul_assoc,bias_mass]
    exact v.large.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (hl p) (by norm_num))) (sq_nonneg _))
  · intro p
    rw [bias_mass]
    exact Real.one_le_exp (mul_nonneg (by norm_num) (charge_nonneg F _))
  · intro p
    rw [← charge_eq F p]
    exact v.cost.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (hl p)) v.bound)
  intro β
  have h := row_lower_sieve F π β (fun x => 1 ≤ f x) (fun x => maskRamp (f x))
    (rampMask F π k f) u.positive u.weight hw (fun _ => ramp_bound _)
    (fun _ hx => (ramp_support hx).le) (ramp_covers F π k f) (ramp_fixed F π k f)
    (hf β) u.order u.nonneg u.unit u.small u.size u.rare hs
  have hd : profile F π (fun x => rampDiag f (gainRate F) x - l) β =
      rowSymbol F π β (fun x => maskRamp (f x)) l (gainRate F) := by
    funext y
    rw [profile,rampDiag,rowSymbol,sub_right_comm]
  rw [hd]
  exact h


lemma price_scale {α : Type*} [Fintype α] {n : ℕ} (hn : 0 < (n:ℝ))
    (A R c r L : ℝ) :
    2 * (A * ((n:ℝ)/R)^2) *
      variationCost P α c (2*r*(L/n)) (4*(L/n)) (4*(L/n)) =
    2 * A / R^2 * variationCost P α c (2*r*L) (4*L) (4*L) := by
  unfold variationCost
  simp only [div_eq_mul_inv,mul_pow,← inv_pow]
  field_simp

section Grid
variable {n : ℕ} [NeZero n] [Fintype (GridGroup n)]
    (γ : ∀ p, GridGroup n →+ F p)
    {g : AddChar (GridGroup n) ℂ → ℝ}

set_option maxHeartbeats 1100000 in
theorem ramp_certificate (u : SectorConditions (sieveB F) W e H k)
    (v : GramConditions (sieveB F) (penaltyRate F k) A R₀ R₁ ε t D H)
    (hl : ∀ p, R₀ ≤ charge F p) (hu : ∀ p, charge F p ≤ R₁)
    (hw : ∀ p, sieveW F p ≤ W)
    (hf : ∀ β, SectorEstimate F γ (fun x => 1 ≤ g x) β H k e)
    (J : P → Ideal O) (hcop : ∀ p q, p ≠ q → IsCoprime (J p) (J q))
    (hsize : ∀ p, 2 ≤ (J p).absNorm)
    (hπ : ∀ p y, γ p (gridMap n y) = 0 → y ∈ J p)
    {R : ℝ} (hr : 0 < R) {N : ℕ} (hn : (CMGold.geoConst K * R)^6 ≤ (2:ℝ)^N)
    {L : ℝ} (hL : 0 ≤ L) (hd : ∀ i x, |g x - g (x+gridStep n i)| ≤ L / n)
    {μ ν : ℝ} (hμ : 0 ≤ μ) (hν : 0 ≤ ν)
    (hrare : chance (fun x => 1/4 ≤ g x) ≤ ν)
    (hsh : ((Fintype.card (SieveLabel F):ℝ)+1)^(k+1) * ν ≤ μ)
    (ht : 2*(lowPrice (penaltyRate F k) R₀ N + grossPrice F (penaltyRate F k) R₁ * μ) +
      holePrice F (penaltyRate F k) R₀ ≤ t^3/4/2)
    (hv : 2 * grossPrice F (penaltyRate F k) R₁ / R^2 *
      variationCost P (CMGold.Idx K) (penaltyRate F k) (2*gainRate F*L) (4*L) (4*L) ≤
        t^3/4/2 * exp (-(3.6*A + sieveB F))) {l : ℝ} (hs : l ≤ 0) :
    ∃ U, RowCertificate F γ (chargeSet F (A+R₁)) (fun x => rampDiag g (gainRate F) x - l)
      (penaltyRate F k) (rampMask F γ k g) (exp (-0.1*A)^2) U := by
  have he : exp (-0.1*A)^2 = exp (-0.2*A) := by rw [sq,← exp_add]; congr 1; ring
  rw [he]
  have h₁ := ramp_setup F γ u v hl hw hf hs
  have h₂ := ramp_control F γ k g (gainRate_pos F).le l (gridStep n)
    (div_nonneg hL (Nat.cast_nonneg _)) hd
  have h₃ := grid_dispersion F γ J hcop hsize hπ hr hn (penaltyRate F k) hl hu hμ
    (ramp_rare F γ k g hrare hν hsh) ht
  apply charged_certificate F γ v.scale v.room v.nonneg v.size hu v.coeff h₁ h₂ h₃
  rw [price_scale (by exact_mod_cast NeZero.pos n : 0 < (n:ℝ))]
  exact hv
end Grid

end
end Seven
end

-- LabelBudget
section
open scoped Classical
open Finset
open Real (exp exp_pos exp_le_exp exp_add)

namespace Seven
noncomputable section

variable {P : Type*} (F : P → Type*) [∀ p, AddCommGroup (F p)] [Fintype P] [∀ p, Fintype (F p)]

lemma union_volume {A R : ℝ} (ha : 0 ≤ A) (hr : R ≤ 0.01*A)
    {I J : Finset P} (hi : I ∈ chargeSet F (A+R)) (hj : J ∈ chargeSet F (A+R)) :
    ((∏ p ∈ I ∪ J, Fintype.card (F p) : ℕ):ℝ) ≤ exp (3*A) := by
  rw [Nat.cast_prod]
  change rowVolume F (I ∪ J) ≤ _
  rw [volume_bill,exp_le_exp]
  have he : bill F (I ∪ J) + bill F (I ∩ J) = bill F I + bill F J :=
    sum_union_inter
  have hn : 0 ≤ bill F (I ∩ J) := sum_nonneg fun p _ => charge_nonneg F p
  linarith only [he,hn,(mem_chargeSet F _ _).mp hi,(mem_chargeSet F _ _).mp hj,ha,hr]

variable [∀ p, Nontrivial (F p)]

lemma labels_bound {A R : ℝ} (ha : 0 ≤ A) (hr : R ≤ 0.01*A) (hb : sieveB F ≤ 0.005*A) :
    ((univ.filter (fun y : SieveRow F => rowActive F y ∈ chargeSet F (A+R))).card:ℝ) ≤
      exp (3*A) := by
  exact (row_label_count F _).trans (exp_le_exp.mpr (by linarith))

lemma single_labels {R : ℝ} (hr : ∀ p, charge F p ≤ R) :
    (Fintype.card (SieveLabel F):ℝ) ≤ exp (2*R) * sieveB F := by
  have he (p : P) :
      (Fintype.card {χ : AddChar (F p) ℂ // χ ≠ 0}:ℝ) ≤ exp R := by
    rw [sieve_card,← charge_eq F p]
    exact (sub_le_self _ zero_le_one).trans (exp_le_exp.mpr (hr p))
  unfold SieveLabel
  rw [Fintype.card_sigma,Nat.cast_sum]
  apply (sum_le_sum fun p _ => he p).trans
  rw [sum_const,card_univ,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right (moduli_count F hr) (exp_pos _).le).trans_eq
  rw [two_mul,exp_add]
  ring

lemma single_shift_bound {R : ℝ} (hr : ∀ p, charge F p ≤ R) (hr0 : 0 ≤ R)
    (hb : sieveB F ≤ R) (k : ℕ) :
    ((Fintype.card (SieveLabel F):ℝ)+1)^k ≤ exp (3*k*R) := by
  rw [show 3*(k:ℝ)*R = k*(3*R) by ring,Real.exp_nat_mul]
  apply pow_le_pow_left₀ (by positivity)
  have h1 := Real.one_le_exp (by linarith : 0 ≤ 2*R)
  have h2 := hb.trans (by linarith only [Real.add_one_le_exp R] : R ≤ exp R - 1)
  have h3 := (single_labels F hr).trans (mul_le_mul_of_nonneg_left h2 (exp_pos _).le)
  rw [mul_sub,mul_one,← Real.exp_add,show 2*R + R = 3*R by ring] at h3
  linarith only [h1,h3]

end
end Seven
end

-- ChargeScale
section
open scoped Classical
open Finset Real
namespace Seven
noncomputable section

namespace Aux

structure Level (L b c R S : ℝ) : Prop where
  size : 800000 ≤ L
  large : 8 ≤ log L
  thin : log L ≤ L/1000000
  mass : 0 < b
  mass_le : b ≤ log L
  coeff : 0 ≤ c
  coeff_le : c ≤ L^3
  first : 2000 * log L ≤ R
  order : R ≤ S
  last : S ≤ L/100000

variable {L b c R S : ℝ}
variable (s : Level L b c R S)

def feeRank (L : ℝ) := ⌈L/1000⌉₊

lemma feeRank_le (h : 2 ≤ L) : (feeRank L:ℝ) ≤ L :=
  (Nat.ceil_lt_add_one (by linarith : 0 ≤ L/1000)).le.trans (by linarith)

lemma exp_bound {m : ℕ} (h : 0 < L) {a : ℝ} (ha : m * log L ≤ a) : L^m ≤ exp a := by
  rw [← exp_log h] at ha ⊢
  rw [log_exp] at ha
  rwa [← Real.exp_nat_mul,exp_le_exp]

lemma inv_exp_bound {m : ℕ} (h : 0 < L) {a : ℝ} (ha : a ≤ -(m:ℝ) * log L) :
    exp a ≤ 1 / L^m := by
  rw [← neg_neg a,exp_neg,← one_div]
  exact one_div_le_one_div_of_le (pow_pos h m) (exp_bound h (by linarith))

include s

lemma Level.pos : 0 < L := by linarith only [s.size]
lemma Level.one : 1 ≤ L := by linarith only [s.size]
lemma Level.rank : (feeRank L:ℝ) ≤ L := feeRank_le (by linarith only [s.size])
lemma Level.low : 1 ≤ R := by linarith only [s.first,s.large]
lemma Level.upper : 0 ≤ S := by linarith only [s.order,s.low]

set_option maxHeartbeats 500000 in
theorem Level.conditions :
    GramConditions b c (L/1000) R S (1/L^5) (1/L^2) (1/L^12) (feeRank L) := by
  have hp := s.pos
  have h1 := s.one
  have hn := s.rank
  have h2 := s.size
  have hc := s.coeff
  have hc' := s.coeff_le
  have he := s.first
  have hd := s.large
  refine ⟨Nat.le_ceil _,s.low,by linarith,by linarith only [s.last],s.upper,
    by linarith only [s.mass_le,s.thin,s.pos],?_,by positivity,?_,?_,by positivity,?_,
    by positivity,?_,?_⟩
  · exact hc'.trans (exp_bound hp (by norm_num; linarith only [s.thin,s.pos]))
  · have ht : L^10 ≤ exp (0.1*R) := exp_bound hp (by norm_num; linarith)
    apply le_trans _ (mul_le_mul_of_nonneg_left ht (sq_nonneg _))
    field_simp
    norm_num
  · apply (mul_le_mul_of_nonneg_right
      (mul_le_mul hc' hn (Nat.cast_nonneg _) (by positivity)) (by positivity : 0 ≤ 1/L^5)).trans
    field_simp
    linarith only [h2]
  · field_simp
    exact (mul_le_mul_of_nonneg_left hn (by norm_num : (0:ℝ) ≤ 12)).trans
      (by nlinarith only [hp,h2])
  · apply (mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ 1/L^12)).trans
    field_simp
    exact (show (4:ℝ) ≤ L by linarith).trans (le_self_pow₀ h1 (by decide))
  have ht : L^24 ≤ exp R := exp_bound hp (by norm_num; linarith)
  apply (pow_le_pow_left₀ hc hc' 4).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 1/L^12))
  field_simp
  norm_num


lemma Level.ele : exp b ≤ L := (exp_le_exp.mpr s.mass_le).trans_eq (exp_log s.pos)

lemma Level.ble : b ≤ L := by linarith only [s.thin,s.mass_le,s.pos]

lemma Level.sector_rare {k : ℕ} (hk : (k:ℝ)+1 ≤ L) :
    6 * (k+1:ℝ) * (((feeRank L:ℝ)+k) * (2*exp (-R))) * exp b ≤ 1 := by
  have h1 := s.one
  have hp := s.pos
  have h2 := s.size
  have hR : exp (-R) ≤ 1/L^4 :=
    inv_exp_bound hp (by norm_num; linarith only [s.first,s.large])
  have hk' : (feeRank L:ℝ) + k ≤ 2 * L := by linarith only [hk,s.rank]
  apply le_trans (b := 6*L * ((2*L) * (2*(1/L^4))) * L)
  · have hb := s.ele
    gcongr
  field_simp
  linarith

lemma Level.sector_small {k : ℕ} (hk : 0 < k) (hs : (k:ℝ)+1 ≤ 8 * log L)
    (hb : b + 1 ≤ 2*log L) :
    (k+1:ℝ)^2 * (b+1)^k * (log L ^ (10*k))⁻¹ ≤ 1 := by
  have h1 := s.large
  have hl := s.mass
  have hp : 0 < log L := by linarith
  rw [← div_eq_mul_inv,div_le_iff₀ (by positivity),one_mul]
  have h2 : (k:ℝ)+1 ≤ log L ^ 2 := hs.trans (by nlinarith only [hp,h1])
  have h3 : b+1 ≤ log L ^ 2 := hb.trans (by nlinarith only [hp,h1])
  apply le_trans (b := (log L ^ 2)^2 * (log L ^ 2)^k)
  · gcongr
  rw [← pow_mul,← pow_mul,← pow_add]
  exact pow_le_pow_right₀ (by linarith only [h1]) (by omega)

theorem Level.sector {k : ℕ} (hk : 0 < k) (hs : (k:ℝ)+1 ≤ 8 * log L)
    (hb : b + 1 ≤ 2*log L) (hm : 2*b ≤ k+1) :
    SectorConditions b (2*exp (-R)) ((log L ^ (10*k))⁻¹) (feeRank L) k := by
  have h1 := s.large
  have hp : 0 < log L := by linarith
  exact ⟨s.mass,by positivity,hk,by positivity,
    inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith only [h1])),s.sector_small hk hs hb,hm,
    s.sector_rare (hs.trans (by linarith only [s.thin,s.pos]))⟩


omit s in
lemma price_decay {x a : ℝ} (hL : 800000 ≤ L) (hx' : x ≤ 16 * L^14)
    (ha : a ≤ -28 * log L) :
    x * exp a ≤ (1/L^2)^3/64 := by
  have hp : 0 < L := by linarith
  have h1 : 1 ≤ L := by linarith
  have he : exp a ≤ 1 / L^28 := inv_exp_bound hp (by norm_num; linarith)
  apply (mul_le_mul hx' he (exp_pos _).le (by positivity)).trans
  field_simp
  have hh : (1024:ℝ) ≤ L^8 := (show (1024:ℝ) ≤ L by linarith).trans (le_self_pow₀ h1 (by decide))
  linarith only [hh]

lemma Level.low_price {N : ℕ} (hn : (N:ℝ) ≤ L^2) :
    lowPrice c R N ≤ (1/L^2)^3/64 := by
  have hp := s.pos
  have hc := s.coeff
  have hc' := s.coeff_le
  rw [lowPrice,← mul_assoc]
  apply price_decay s.size _ (by linarith only [s.first,s.large])
  apply le_trans (b := L^2 * (2 * (L^3)^4))
  · gcongr
  linarith only [show 0 ≤ L^14 by positivity]

lemma Level.big_price (a : ℝ) (ha : a ≤ -28 * log L) :
    16*c^4*exp a*b ≤ (1/L^2)^3/64 := by
  have hp := s.pos
  have hc := s.coeff
  have hc' := s.coeff_le
  have hb := s.mass
  have hb' := s.ble
  rw [mul_right_comm]
  apply price_decay s.size _ ha
  have hL : L ≤ L^2 := le_self_pow₀ s.one (by decide)
  apply le_trans (b := 16 * (L^3)^4 * L^2)
  · gcongr
    exact hb'.trans hL
  exact le_of_eq (by ring)

variable {P : Type*} (F : P → Type*) [∀ p, Fintype (F p)] [Fintype P]

theorem Level.price {N : ℕ} (hn : (N:ℝ) ≤ L^2) (hb : b = sieveB F) :
    2*(lowPrice c R N + grossPrice F c S * exp (-4*S)) + holePrice F c R ≤
      (1/L^2)^3/4/2 := by
  have h₁ := s.low_price hn
  have h₂ : holePrice F c R ≤ (1/L^2)^3/64 := by
    rw [holePrice,← hb]
    exact s.big_price _ (by linarith only [s.first,s.large])
  have h₃ : grossPrice F c S * exp (-4*S) ≤ (1/L^2)^3/64 := by
    rw [grossPrice,← hb,mul_right_comm _ b,mul_assoc (2*c^4),← exp_add]
    apply le_trans _ (s.big_price (0.7*S + -4*S) (by linarith only [s.first,s.order,s.large]))
    have := s.mass
    gcongr
    norm_num
  have h₄ : 0 ≤ (1/L^2)^3 := by positivity
  linarith only [h₁,h₂,h₃,h₄]


lemma Level.rate : L ≤ exp L := by linarith only [s.size,Real.add_one_le_exp L]

lemma Level.exp_cap : 800000 ≤ exp L := s.size.trans s.rate

lemma Level.paid : exp S ≤ exp L := exp_le_exp.mpr (by linarith only [s.last,s.pos])

lemma Level.gross (hb : b = sieveB F) : 2 * grossPrice F c S ≤ exp L ^ 7 := by
  rw [grossPrice,← hb]
  have h1 : c ≤ exp L := s.coeff_le.trans (exp_bound s.pos (by norm_num; linarith only [s.thin,s.pos]))
  have h2 : exp (0.7*S) ≤ exp L := exp_le_exp.mpr (by linarith only [s.pos,s.last])
  have h3 := s.ble.trans s.rate
  have h4 := s.coeff
  have h5 := s.mass
  apply le_trans (b := 2*(2*exp L^4 * exp L * exp L))
  · gcongr
  rw [show 2*(2*exp L^4 * exp L * exp L) = 4*exp L^6 by ring,pow_succ _ 6,mul_comm _ (exp L)]
  exact mul_le_mul_of_nonneg_right (by linarith only [s.exp_cap]) (by positivity)

omit s in
lemma variation_cap {Y : Type*} [Fintype Y] (hy : Fintype.card Y = 6)
    {X d r : ℝ} (hx : 800000 ≤ X) (hc : 0 ≤ c) (hc' : c ≤ X)
    (hr : 0 ≤ r) (hr' : r ≤ X) (hd : 0 ≤ d) (hd' : d ≤ X)
    (hp : (Fintype.card P:ℝ) ≤ X^2) :
    variationCost P Y c (2*r*d) (4*d) (4*d) ≤ X^11 := by
  have h1 : 1 ≤ X := by linarith
  have hx' : 0 < X := by linarith
  have h₂ : 2*r*d + c*Fintype.card P*(4*d) ≤ X^5 := by
    apply le_trans (b := 2*X*X + X*X^2*(4*X))
    · gcongr
    have h3 : X^2 ≤ X^4 := pow_le_pow_right₀ h1 (by decide)
    have h4 := mul_le_mul_of_nonneg_right (show 6 ≤ X by linarith) (pow_nonneg hx'.le 4)
    linarith only [h3,h4]
  have h₃ : 4*d ≤ 4*X := by gcongr
  unfold variationCost
  rw [hy,Nat.cast_ofNat]
  apply le_trans (b := 6 * (32*(16*(X^5)^2) + 32*(4*X)^2))
  · gcongr
  have h5 : X^2 ≤ X^10 := pow_le_pow_right₀ h1 (by decide)
  have h6 := mul_le_mul_of_nonneg_right hx (pow_nonneg hx'.le 10)
  linarith only [h5,h6,pow_pos hx' 10]


omit s in
lemma exp_pay {X M T : ℝ} (hx : 800000 ≤ X) (hl : 0 < L) (hl' : L ≤ X)
    (ht : T ≤ L) (hm : M ≤ X^18) (he : X = exp L) :
    M / exp (16*L)^2 ≤ (1/L^2)^3/4/2 * exp (-T) := by
  have hp : 0 < X := by linarith
  have h1 : 1 ≤ X := by linarith
  have hh : exp (16*L)^2 = X^32 := by
    rw [he,← Real.exp_nat_mul,← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hh,exp_neg]
  apply le_trans (b := X^18 / X^32)
  · exact div_le_div_of_nonneg_right hm (by positivity)
  have h2 : exp T ≤ X := (exp_le_exp.mpr ht).trans_eq he.symm
  have h3 : 8 * L^6 * exp T ≤ X^14 := by
    apply le_trans (b := X * X^6 * X)
    · have h8 : 8 ≤ X := by linarith
      gcongr
    rw [show X * X^6 * X = X^8 by ring]
    exact pow_le_pow_right₀ h1 (by decide)
  field_simp
  linarith only [h3]

variable [∀ p, AddCommGroup (F p)] [∀ p, Nontrivial (F p)]

set_option maxHeartbeats 500000 in
theorem Level.variation (hb : b = sieveB F) (hS : ∀ p, charge F p ≤ S) :
    2 * grossPrice F c S / exp (16*L)^2 *
      variationCost P (CMGold.Idx K) c (2*gainRate F*exp L) (4*exp L) (4*exp L) ≤
        (1/L^2)^3/4/2 * exp (-(3.6*(L/1000)+sieveB F)) := by
  have hy : Fintype.card (CMGold.Idx K) = 6 := by
    let : IsCyclotomicExtension {7} ℚ K := CyclotomicField.isCyclotomicExtension 7 ℚ
    let : Fact (Nat.Prime 7) := ⟨by decide⟩
    change CMGold.deg K = 6
    rw [CMGold.deg_eq, IsCyclotomicExtension.Rat.finrank 7 K]
    decide
  have hp : (Fintype.card P:ℝ) ≤ exp L^2 := by
    rw [sq]
    apply (moduli_count F hS).trans
    rw [← hb]
    exact mul_le_mul s.paid (s.ble.trans s.rate) s.mass.le (exp_pos _).le
  have hc : c ≤ exp L := s.coeff_le.trans
    (exp_bound s.pos (by norm_num; linarith only [s.thin,s.pos]))
  have hr : gainRate F ≤ exp L := by
    rw [gainRate,sieveSaving,← hb]
    exact (div_le_self (exp_pos b).le (by norm_num)).trans (s.ele.trans s.rate)
  have hv := variation_cap hy s.exp_cap s.coeff hc (gainRate_pos F).le hr (exp_pos L).le le_rfl hp
  rw [div_mul_eq_mul_div]
  apply exp_pay s.exp_cap s.pos s.rate (by linarith only [s.thin,s.mass_le,s.pos,hb]) _ rfl
  have hv' : 0 ≤ variationCost P (CMGold.Idx K) c (2*gainRate F*exp L) (4*exp L) (4*exp L) := by
    unfold variationCost
    positivity
  exact (mul_le_mul (s.gross F hb) hv hv' (by positivity)).trans_eq (by ring)

end Aux
end
end Seven
end

-- PrimeBand
section
open NumberField CMGold Finset Filter
open scoped Classical
open Real (exp log exp_pos exp_le_exp exp_add exp_neg)
namespace Seven
noncomputable section
namespace Aux

abbrev Index (R S : ℝ) := ↥(oneDegreeBand K R S)
abbrev ideal {R S : ℝ} (p : Index R S) : Ideal O := p.val
abbrev residue {R S : ℝ} (p : Index R S) := O ⧸ ideal p

variable {R S : ℝ}

theorem data (p : Index R S) :
    (ideal p).absNorm.Prime ∧ exp R < (ideal p).absNorm ∧
      ((ideal p).absNorm:ℝ) ≤ exp S := (mem_oneDegreeBand K).mp p.property

theorem prime (p : Index R S) : Prime (ideal p) :=
  prime_of_prime_norm K (data p).1

theorem norm_lower (p : Index R S) : 2 ≤ (ideal p).absNorm := (data p).1.two_le

theorem nontop (p : Index R S) : ideal p ≠ ⊤ := (Ideal.isPrime_of_prime (prime p)).ne_top

theorem coprime {p q : Index R S} (hp : p ≠ q) : IsCoprime (ideal p) (ideal q) := by
  let _ := (Ideal.isPrime_of_prime (prime p)).isMaximal (prime p).ne_zero
  let _ := (Ideal.isPrime_of_prime (prime q)).isMaximal (prime q).ne_zero
  exact Ideal.isCoprime_of_isMaximal (Subtype.val_injective.ne hp)

abbrev finiteType (p : Index R S) : Fintype (residue p) :=
  @Fintype.ofFinite _ ((Ideal.absNorm_ne_zero_iff (ideal p)).mp (data p).1.ne_zero)

theorem card [∀ p : Index R S, Fintype (residue p)] (p : Index R S) :
    Fintype.card (residue p) = (ideal p).absNorm := by
  rw [Ideal.absNorm_apply,Submodule.cardQuot_apply,Nat.card_eq_fintype_card]

theorem nontrivial (p : Index R S) : Nontrivial (residue p) := by
  let _ : ∀ p : Index R S, Fintype (residue p) := finiteType
  exact Fintype.one_lt_card_iff_nontrivial.mp ((card p).symm ▸ (data p).1.one_lt)

variable [∀ p : Index R S, Fintype (residue p)]

lemma charge_range (p : Index R S) :
    R ≤ charge residue p ∧ charge residue p ≤ S := by
  rw [charge,card]
  have hq : 0 < ((ideal p).absNorm:ℝ) := by exact_mod_cast (data p).1.pos
  exact ⟨(Real.le_log_iff_exp_le hq).mpr (data p).2.1.le,
    (Real.log_le_iff_le_exp hq).mpr (data p).2.2⟩

lemma weight_range (p : Index R S) :
    1 / ((ideal p).absNorm:ℝ) ≤ sieveW residue p ∧
      sieveW residue p ≤ 2 / (ideal p).absNorm := by
  have hq : 2 ≤ ((ideal p).absNorm:ℝ) := by exact_mod_cast norm_lower p
  have hq1 : 0 < ((ideal p).absNorm:ℝ)-1 := by linarith
  have hq0 : 0 < ((ideal p).absNorm:ℝ) := by linarith
  rw [sieveW,card,← one_div]
  exact ⟨one_div_le_one_div_of_le hq1 (sub_le_self _ zero_le_one),
    (div_le_div_iff₀ hq1 hq0).mpr (by linarith)⟩

lemma tiny (p : Index R S) : sieveW residue p ≤ 2*exp (-R) := by
  rw [exp_neg,← div_eq_mul_inv]
  exact (weight_range p).2.trans (div_le_div_of_nonneg_left (by norm_num)
    (exp_pos R) (data p).2.1.le)

def bandSum (R S : ℝ) := ∑ I ∈ oneDegreeBand K R S, 1 / (I.absNorm:ℝ)

lemma mass :
    bandSum R S ≤ sieveB (residue (R := R) (S := S)) ∧
      sieveB (residue (R := R) (S := S)) ≤ 2 * bandSum R S := by
  unfold sieveB bandSum
  rw [← sum_attach (oneDegreeBand K R S) (fun I => 1 / (I.absNorm:ℝ)),mul_sum]
  exact ⟨sum_le_sum fun p _ => (weight_range p).1, sum_le_sum fun p _ =>
    (weight_range p).2.trans_eq (by rw [mul_one_div])⟩

end Aux

namespace Aux

def bandTop (R v : ℝ) := R * (v * Real.sqrt v)

lemma bandTop_ge {R v : ℝ} (hr : 0 ≤ R) (hv : 1 ≤ v) : R ≤ bandTop R v :=
  le_mul_of_one_le_right hr (one_le_mul_of_one_le_of_one_le hv
    (Real.one_le_sqrt.mpr hv))

lemma bandTop_log {R v : ℝ} (hr : 0 < R) (hv : 0 < v) :
    log (bandTop R v / R) = 1.5*log v := by
  rw [bandTop,mul_div_cancel_left₀ _ hr.ne',Real.log_mul hv.ne'
    (Real.sqrt_pos.mpr hv).ne',Real.log_sqrt hv.le]
  ring

theorem band_uniform :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ R : ℝ in atTop,
      ∀ v, 1 ≤ v → |bandSum R (bandTop R v) - 1.5 * log v| ≤ C := by
  obtain ⟨C,hC,hh⟩ := mertens_oneDegreeBand K
  refine ⟨C+1,by linarith,?_⟩
  filter_upwards [hh,eventually_gt_atTop 0] with R hR hr
  intro v hv
  rw [← bandTop_log hr (zero_lt_one.trans_le hv)]
  exact (hR _ (bandTop_ge hr.le hv)).trans (by linarith)

variable {R v C : ℝ} [∀ p : Index R (bandTop R v), Fintype (residue p)]

lemma band_gain (hm : |bandSum R (bandTop R v) - 1.5 * log v| ≤ C)
    (hv : 0 < v) (hr : 0 < R) :
    exp (-C) / 64 * (v * Real.sqrt v) ≤
      gainRate (residue (R := R) (S := bandTop R v)) := by
  have he := (mass (R := R) (S := bandTop R v)).1
  have h1 : exp (1.5 * log v) = v * Real.sqrt v := by
    rw [← bandTop_log hr hv, Real.exp_log (by unfold bandTop; positivity),
      bandTop,mul_div_cancel_left₀ _ hr.ne']
  rw [← h1,div_mul_eq_mul_div,← exp_add,gainRate,sieveSaving]
  exact div_le_div_of_nonneg_right (exp_le_exp.mpr (by linarith only [he,(abs_le.mp hm).1]))
    (by norm_num)

lemma band_mass (hm : |bandSum R (bandTop R v) - 1.5 * log v| ≤ C)
    (hv : 2*C ≤ log v) :
    log v ≤ sieveB (residue (R := R) (S := bandTop R v)) ∧
    sieveB (residue (R := R) (S := bandTop R v)) ≤ 4*log v := by
  obtain ⟨h1,h2⟩ := mass (R := R) (S := bandTop R v)
  exact ⟨by linarith only [hv,h1,(abs_le.mp hm).1], by linarith only [hv,h2,(abs_le.mp hm).2]⟩

end Aux

end
end Seven
end

-- ChargeApply
section
open scoped Classical
open Finset Real
namespace Seven
noncomputable section
namespace Aux

variable {L b c R S : ℝ}
def divisorCap (L : ℝ) := ⌊L^2⌋₊
lemma divisor_upper (L : ℝ) : (divisorCap L:ℝ) ≤ L^2 := Nat.floor_le (sq_nonneg L)

lemma divisor_cover (hl : 800000 ≤ L) : exp (102*L) ≤ 2^(divisorCap L) := by
  have ht : 0 ≤ L - 204 := by linarith
  have hn : L^2 < (divisorCap L:ℝ) + 1 := Nat.lt_floor_add_one _
  have h₂ : exp (1/2) ≤ 2 := by
    have he : exp (1/2)^2 ≤ 4 := by
      rw [sq,← exp_add,show (1:ℝ)/2+1/2 = 1 by norm_num]
      exact Real.exp_one_lt_d9.le.trans (by norm_num)
    nlinarith
  apply le_trans _ (pow_le_pow_left₀ (exp_pos _).le h₂ (divisorCap L))
  rw [← exp_nat_mul,exp_le_exp]
  nlinarith only [mul_nonneg ht (show 0 ≤ L-1 by linarith),hn,hl]

lemma grid_cover (hl : 800000 ≤ L) (hg : CMGold.geoConst K ≤ exp L) :
    (CMGold.geoConst K * exp (16*L))^6 ≤ 2^(divisorCap L) := by
  have hp := CMGold.geoConst_pos K
  apply le_trans _ (divisor_cover hl)
  apply (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hg (exp_pos _).le) 6).trans
  rw [← exp_add,← exp_nat_mul,exp_le_exp]
  push_cast
  linarith

variable {P : Type*} (F : P → Type*) [∀ p, AddCommGroup (F p)] [∀ p, Fintype (F p)]
    [Fintype P] [∀ p, Nontrivial (F p)]
    {n k : ℕ} [NeZero n] [Fintype (GridGroup n)]
    (γ : ∀ p, GridGroup n →+ F p)
    {g : AddChar (GridGroup n) ℂ → ℝ}

set_option maxHeartbeats 900000 in
theorem Level.certificate (s : Level L (sieveB F) (penaltyRate F k) R S)
    (hk : 0 < k) (hs : (k:ℝ)+1 ≤ 8*log L) (hm : 2*sieveB F ≤ k+1)
    (hl : ∀ p, R ≤ charge F p) (hu : ∀ p, charge F p ≤ S)
    (hw : ∀ p, sieveW F p ≤ 2*exp (-R))
    (hf : ∀ β, SectorEstimate F γ (fun x => 1 ≤ g x) β (feeRank L) k (log L ^ (10*k))⁻¹)
    (J : P → Ideal O) (hcop : ∀ p q, p ≠ q → IsCoprime (J p) (J q))
    (hsize : ∀ p, 2 ≤ (J p).absNorm)
    (hπ : ∀ p y, γ p (gridMap n y) = 0 → y ∈ J p)
    (hg : CMGold.geoConst K ≤ exp L)
    (hd : ∀ i x, |g x - g (x+gridStep n i)| ≤ exp L / n)
    (hrare : chance (fun x => 1/4 ≤ g x) ≤ exp (-10*(k+1:ℝ)*S))
    {l : ℝ} (hy : l ≤ 0) :
    ∃ U, RowCertificate F γ (chargeSet F (L/1000+S)) (fun x => rampDiag g (gainRate F) x - l)
      (penaltyRate F k) (rampMask F γ k g) (exp (-0.1*(L/1000))^2) U := by
  have ha := s.sector hk hs (by linarith only [s.mass_le,s.large]) hm
  refine ramp_certificate F γ ha s.conditions hl hu hw hf J hcop hsize hπ (exp_pos _)
    (grid_cover s.size hg) (exp_pos _).le hd (exp_pos (-4*S)).le (exp_pos _).le hrare ?_
    (s.price F (divisor_upper L) rfl) (s.variation F rfl hu) hy
  have hb : sieveB F ≤ S := by linarith only [s.mass_le,s.first,s.order,s.large]
  apply (mul_le_mul_of_nonneg_right (single_shift_bound F hu s.upper hb (k+1))
    (exp_pos _).le).trans
  rw [← exp_add,exp_le_exp]
  push_cast
  linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) s.upper,s.upper]

end Aux
end
end Seven
end

-- SignalRegion
section
open scoped Classical
open Finset Real Filter
namespace Seven
noncomputable section
namespace Aux

def sampleOrder (L : ℝ) (k : ℕ) := ⌈100*k*log L⌉₊
def angleOrder (L : ℝ) := ⌈100*log L⌉₊
def angleGap (R : ℝ) := exp (-R/2)
def angleRad (R : ℝ) := exp (-R/4)

structure Region (L b R S : ℝ) (k : ℕ) : Prop where
  large : 2000 ≤ log L
  room : log L ^ 30 ≤ L
  many : 1 ≤ b
  few : b ≤ log L
  index : 0 < k
  lower : 2*b ≤ k+1
  upper : (k:ℝ)+1 ≤ 8 * log L
  start : 1000000*k*log L ≤ R
  order : R ≤ S
  last : S ≤ L/100000

variable {L b R S : ℝ} {k : ℕ} (s : Region L b R S k)
include s

lemma Region.logs : 1 ≤ log L := by linarith only [s.large]
lemma Region.kpos : 1 ≤ (k:ℝ) := by exact_mod_cast s.index
lemma Region.big : 1000000 ≤ L := by
  have hp := s.large
  exact le_trans (by nlinarith only [hp] : (1000000:ℝ) ≤ log L ^ 2)
    ((pow_le_pow_right₀ s.logs (by decide : 2 ≤ 30)).trans s.room)

lemma Region.positive : 0 < L := by linarith only [s.big]

lemma Region.small : log L ≤ L/1000000 := by
  have hl : 1000000 ≤ log L ^ 2 := by nlinarith only [s.large]
  have h := (pow_le_pow_right₀ s.logs (by decide : 3 ≤ 30)).trans s.room
  linarith only [mul_le_mul_of_nonneg_right hl (zero_le_one.trans s.logs),h]

lemma Region.first : 1000000 * log L ≤ R := by
  linarith only [s.start,mul_le_mul_of_nonneg_right s.kpos (zero_le_one.trans s.logs)]

lemma Region.rpos : 0 < R := by linarith only [s.first,s.large]

lemma Region.rate_bound : sievePenalty b k ≤ L^3 := by
  have hp := s.positive
  have he : exp (2*b) ≤ L^2 := by
    rw [two_mul,exp_add,sq]
    have h : exp b ≤ L := (exp_le_exp.mpr s.few).trans_eq (exp_log hp)
    gcongr
  have hl := s.large
  have h0 := s.many
  have hk := s.upper
  have hb : 1+b ≤ 2*log L := by linarith only [s.few,hl]
  unfold sievePenalty
  apply le_trans (b := 10 * (8*log L)^2 * L^2 * (2*log L))
  · gcongr
  rw [show 10 * (8*log L)^2 * L^2 * (2*log L) = 1280 * (log L)^3 * L^2 by ring,
    show L^3 = L*L^2 by ring]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have he' : 1280 ≤ log L ^ 2 := by nlinarith only [hl]
  apply (mul_le_mul_of_nonneg_right he' (pow_nonneg (zero_le_one.trans s.logs) 3)).trans
  rw [← pow_add]
  exact (pow_le_pow_right₀ s.logs (by decide)).trans s.room

theorem Region.level : Level L b (sievePenalty b k) R S := by
  have hb := s.many
  exact ⟨by linarith only [s.big], by linarith only [s.large],s.small,by linarith,s.few,
    by unfold sievePenalty; have : 0 < b := (by linarith); positivity,
    s.rate_bound,by linarith only [s.first,s.large],s.order,s.last⟩

lemma Region.sample_lo : 100*k*log L ≤ (sampleOrder L k:ℝ) := Nat.le_ceil _

lemma Region.sample_hi : (sampleOrder L k:ℝ) ≤ 101*k*log L := by
  have h := s.logs
  have hk := s.kpos
  have hh : 1 ≤ (k:ℝ)*log L := one_le_mul_of_one_le_of_one_le hk h
  apply (Nat.ceil_lt_add_one (show 0 ≤ 100*k*log L by nlinarith)).le.trans
  linarith only [hh]

lemma Region.sample : 100*k ≤ sampleOrder L k := by
  have hh := mul_le_mul_of_nonneg_left s.logs (by positivity : 0 ≤ 100*(k:ℝ))
  rw [mul_one] at hh
  exact_mod_cast hh.trans s.sample_lo

lemma Region.angles : (angleOrder L:ℝ) ≤ (log L)^2 := by
  have hl := s.large
  apply (Nat.ceil_lt_add_one (show 0 ≤ 100*log L by linarith)).le.trans
  nlinarith only [hl]

lemma Region.sample_small : (2*(sampleOrder L k:ℝ)) ≤ (log L)^3 := by
  have hl := s.large
  have he := mul_le_mul_of_nonneg_right (show (k:ℝ) ≤ 8*log L by linarith only [s.upper])
    (zero_le_one.trans s.logs)
  linarith only [he,s.sample_hi,mul_le_mul_of_nonneg_right hl (sq_nonneg (log L))]

lemma Region.radius_small : 2 * (feeRank L:ℝ) * angleRad R ≤ 1 := by
  have hp := s.positive
  have hh : angleRad R ≤ 1/L^2 := inv_exp_bound hp
    (by norm_num; linarith only [s.large,s.first])
  apply (mul_le_mul (mul_le_mul_of_nonneg_left s.level.rank (by norm_num : (0:ℝ) ≤ 2))
    hh (exp_pos _).le (by positivity)).trans
  field_simp
  linarith only [s.big]

lemma Region.gap_small : angleGap R ≤ 1/2 := by
  have hh : angleGap R ≤ 1/L^1 := inv_exp_bound s.positive
    (by norm_num; linarith only [s.large,s.first])
  rw [pow_one] at hh
  exact hh.trans (one_div_le_one_div_of_le (by norm_num) (by linarith only [s.big]))

lemma Region.gap_price :
    ((divisorCap L:ℝ) * (2*exp (-R)) + (2*exp (-R))*b) / b ≤ angleGap R := by
  have hb := s.many
  have hb' : 0 < b := by linarith
  have hp := s.positive
  have hh : 2 * (L^2 + b) ≤ exp (R/2) := by
    have h := mul_le_mul_of_nonneg_right s.big (sq_nonneg L)
    apply le_trans _ (exp_bound (m := 3) hp (by norm_num; linarith only [s.first,s.large]))
    linarith only [h,s.level.ble,sq_nonneg L,le_self_pow₀ s.level.one (by decide : 2 ≠ 0)]
  rw [div_le_iff₀ hb']
  apply le_trans _ (le_mul_of_one_le_right (exp_pos _).le hb)
  rw [show (divisorCap L:ℝ) * (2*exp (-R)) + 2*exp (-R)*b =
    2*((divisorCap L:ℝ)+b)*exp (-R) by ring]
  apply (mul_le_mul_of_nonneg_right (le_trans (by gcongr; exact divisor_upper L) hh)
    (exp_pos _).le).trans
  rw [← exp_add,exp_le_exp]
  linarith

lemma Region.moment_room {t : ℝ} (ht : L = t^100) :
    ((2*sampleOrder L k:ℕ):ℝ) ≤ t^20 := by
  push_cast
  refine s.sample_small.trans ?_
  apply le_of_pow_le_pow_left₀ (by decide : 5 ≠ 0) (by positivity)
  rw [← pow_mul,← pow_mul,show 20*5 = 100 by decide,← ht]
  exact (pow_le_pow_right₀ s.logs (by decide)).trans s.room

lemma Region.moment_cover :
    (4 * (sampleOrder L k:ℝ) * exp L)^6 ≤ 2^(divisorCap L) := by
  have hp := s.positive
  have ht := s.sample_small.trans ((pow_le_pow_right₀ s.logs (by decide : 3 ≤ 30)).trans s.room)
  have hh : 4*(sampleOrder L k:ℝ) ≤ exp (2*L) := by linarith only [ht,add_one_le_exp (2*L)]
  refine le_trans ?_ (divisor_cover s.level.size)
  apply (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hh (exp_pos L).le) 6).trans
  rw [← exp_add,← exp_nat_mul,exp_le_exp]
  norm_num
  linarith

lemma Region.mass_decay {J h : ℕ} (hj : (J:ℝ) ≤ L^3) (hh : h ≤ feeRank L) :
    (1+(h:ℝ))*angleGap R*(J:ℝ)^(2*(100*k)) ≤ 1 := by
  have hp := s.positive
  have h1 : 1+(h:ℝ) ≤ L^2 := by
    have hm := (Nat.cast_le.mpr hh : (h:ℝ) ≤ feeRank L).trans s.level.rank
    nlinarith only [hm,s.big]
  rw [mul_right_comm]
  have he : (1+(h:ℝ)) * (J:ℝ)^(2*(100*k)) ≤ exp (R/2) := by
    apply (mul_le_mul h1 (pow_le_pow_left₀ (Nat.cast_nonneg J) hj _) (by positivity)
      (sq_nonneg L)).trans
    rw [← pow_mul,← pow_add]
    apply exp_bound hp
    push_cast
    linarith only [s.first,s.start,s.large]
  apply (mul_le_mul_of_nonneg_right he (exp_pos _).le).trans_eq
  rw [← exp_add,show R/2 + -R/2 = 0 by ring,exp_zero]

lemma Region.angle_price {J : ℕ} (hj : (J:ℝ) ≤ L^3) :
    3*((J:ℝ)^(2*(100*k))+(J:ℝ)^(2*sampleOrder L k)+1)*angleRad R^angleOrder L ≤
      angleGap R := by
  let M := sampleOrder L k
  have hp := s.positive
  have hL : 1 ≤ L^3 := one_le_pow₀ s.level.one
  have hJ : (J:ℝ)^(2*(100*k)) ≤ (L^3)^(2*M) :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hj _).trans
      (pow_le_pow_right₀ hL (Nat.mul_le_mul_left 2 s.sample))
  have hh : 3*((J:ℝ)^(2*(100*k))+(J:ℝ)^(2*M)+1) ≤ L^1 * (L^3)^(2*M) := by
    rw [pow_one]
    have h₁ := one_le_pow₀ (n := 2*M) hL
    have h₂ := pow_le_pow_left₀ (Nat.cast_nonneg J) hj (2*M)
    linarith only [h₁,h₂,hJ,mul_le_mul_of_nonneg_right s.big (pow_nonneg (pow_nonneg hp.le 3) (2*M))]
  have he : L^1 * (L^3)^(2*M) ≤ exp (R*log L) := by
    rw [← pow_mul,← pow_add]
    apply exp_bound hp
    push_cast
    apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans s.logs)
    unfold M
    linarith only [s.first,s.large,s.start,s.sample_hi]
  apply (mul_le_mul_of_nonneg_right (hh.trans he)
    (pow_nonneg (exp_pos _).le (angleOrder L))).trans
  rw [angleGap,← exp_nat_mul,← exp_add,exp_le_exp]
  have hj' : 100*log L ≤ (angleOrder L:ℝ) := Nat.le_ceil _
  linarith only [mul_le_mul_of_nonneg_right hj' s.rpos.le,
    mul_le_mul_of_nonneg_right s.logs s.rpos.le,s.rpos]

end Aux
end
end Seven
end

-- HighBand
section
open scoped Classical
open Filter Real Finset
namespace Seven
noncomputable section
namespace Aux

def highK (t : ℝ) := ⌈4 * log (t^100)⌉₊
def highStart (t : ℝ) := 1000000 * highK t * log (t^100)
def highEnd (t v : ℝ) := highStart t * (v * (log t)^3)

lemma band_mass_sharp {R S : ℝ} [∀ p : Index R S, Fintype (residue p)]
    (h : 2 * bandSum R S ≤ R) :
    sieveB (residue (R := R) (S := S)) ≤ bandSum R S + 1 := by
  have hw (p : Index R S) : sieveW residue p =
      1 / ((ideal p).absNorm:ℝ) + sieveW residue p * (1 / (ideal p).absNorm) := by
    have hp : 2 ≤ ((ideal p).absNorm:ℝ) := by exact_mod_cast norm_lower p
    have h₀ : ((ideal p).absNorm:ℝ) ≠ 0 := by linarith
    have h₁ : ((ideal p).absNorm:ℝ)-1 ≠ 0 := by linarith
    rw [sieveW,card]
    field_simp
    ring
  have hh : sieveB (residue (R := R) (S := S)) ≤
      bandSum R S + 2 * exp (-R) * bandSum R S := by
    rw [sieveB,bandSum,← sum_attach (oneDegreeBand K R S) (fun I => 1/(I.absNorm:ℝ)),
      mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun p _ => ?_
    exact (hw p).trans_le (add_le_add le_rfl (mul_le_mul_of_nonneg_right (tiny p) (by positivity)))
  refine hh.trans (add_le_add le_rfl ?_)
  rw [exp_neg,← div_eq_mul_inv,div_mul_eq_mul_div, div_le_one (exp_pos _)]
  exact h.trans (by linarith [add_one_le_exp R])

lemma high_log (t : ℝ) : log (t^100) = 100*log t := by
  rw [log_pow,Nat.cast_ofNat]

lemma highK_bounds {t : ℝ} (ht : 1 ≤ log t) :
    1 ≤ (highK t:ℝ) ∧ 4*log (t^100) ≤ (highK t:ℝ) ∧ (highK t:ℝ)+1 ≤ 8*log (t^100) := by
  have h := high_log t
  have hl : 4*log (t^100) ≤ (highK t:ℝ) := Nat.le_ceil _
  have hu : (highK t:ℝ) < 4*log (t^100)+1 :=
    Nat.ceil_lt_add_one (by linarith : 0 ≤ 4*log (t^100))
  exact ⟨by linarith,hl,by linarith⟩

lemma highStart_bounds {t : ℝ} (ht : 1 ≤ log t) :
    1000000 * log (t^100) ≤ highStart t ∧
      highStart t ≤ 80000000000 * (log t)^2 := by
  obtain ⟨h₁,_,h₂⟩ := highK_bounds ht
  have hh := high_log t
  have hp : 0 ≤ log (t^100) := by linarith
  unfold highStart
  constructor
  · exact mul_le_mul_of_nonneg_right (by linarith) hp
  · refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by linarith : (highK t:ℝ) ≤ 8*log (t^100)) (by norm_num : (0:ℝ) ≤ 1000000)) hp).trans_eq ?_
    rw [high_log]
    ring

lemma highStart_top : Tendsto highStart atTop atTop := by
  refine tendsto_atTop_mono' (f₁:=fun t : ℝ => 100000000 * log t) _ ?_
    (tendsto_log_atTop.const_mul_atTop (by norm_num))
  filter_upwards [tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with t ht
  linarith only [high_log t,(highStart_bounds ht).1]

variable {t v C : ℝ}

structure HighBand (t v C : ℝ) : Prop where
  pos : 0 < t
  large : 1000000 ≤ log t
  thin : log (t^100)^30 ≤ t^100
  cost : 1 ≤ C
  floor : C+2 ≤ log (log t)
  first : t^5 ≤ v
  last : v * highWidth t ^ 40 ≤ t^100
  primes : |bandSum (highStart t) (highEnd t v) - log (v*(log t)^3)| ≤ C

namespace HighBand
variable (a : HighBand t v C)
include a

lemma log_one : 1 ≤ log t := by linarith [a.large]
lemma log_pos : 0 < log t := zero_lt_one.trans_le a.log_one
lemma vpos : 0 < v := (pow_pos a.pos _).trans_le a.first
lemma start_pos : 0 < highStart t := by
  linarith only [a.large,high_log t,(highStart_bounds a.log_one).1]

lemma tail : 10*((highK t:ℝ)+1) * highEnd t v ≤ v*highWidth t/2 := by
  have hx := a.log_pos
  have hv := a.vpos
  have hh : (highK t:ℝ)+1 ≤ 800 * log t := by
    linarith only [(highK_bounds a.log_one).2.2, high_log t]
  unfold highEnd highWidth
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 10))
    (mul_le_mul_of_nonneg_right (highStart_bounds a.log_one).2 (by positivity :
      0 ≤ v*(log t)^3)) (mul_nonneg a.start_pos.le (by positivity)) (by positivity)).trans ?_
  have h₀ : (1280000000000000:ℝ) ≤ log t ^ 4 :=
    le_trans (by norm_num : (1280000000000000:ℝ) ≤ 1000000^4)
      (pow_le_pow_left₀ (by norm_num) a.large 4)
  linarith only [mul_le_mul_of_nonneg_right h₀ (show 0 ≤ v*(log t)^6 by positivity)]

lemma end_upper : highEnd t v ≤ t^100/100000 := by
  have hx := a.log_pos
  have hv := a.vpos
  refine (mul_le_mul_of_nonneg_right (highStart_bounds a.log_one).2
    (by positivity : 0 ≤ v*(log t)^3)).trans ?_
  have h₀ : (8000000000000000:ℝ) ≤ (log t)^395 := by
    refine le_trans ?_ (pow_le_pow_right₀ a.log_one (by decide : 3 ≤ 395))
    exact le_trans (by norm_num : (8000000000000000:ℝ) ≤ 1000000^3)
      (pow_le_pow_left₀ (by norm_num) a.large 3)
  have hh := a.last
  rw [highWidth, ← pow_mul,show 10*40=400 by decide] at hh
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 100000)]
  refine le_trans ?_ hh
  calc
    _ = 8000000000000000 * (v*(log t)^5) := by ring
    _ ≤ (log t)^395 * (v*(log t)^5) := mul_le_mul_of_nonneg_right h₀ (by positivity)
    _ = _ := by ring

lemma v_one : 1 ≤ v := (one_le_pow₀ (by linarith only [a.log_one,log_le_sub_one_of_pos a.pos] : 1 ≤ t)
    (n:=5)).trans a.first

lemma order : highStart t ≤ highEnd t v :=
  le_mul_of_one_le_right a.start_pos.le
    (one_le_mul_of_one_le_of_one_le a.v_one (one_le_pow₀ a.log_one))

lemma band_bounds :
    1 ≤ bandSum (highStart t) (highEnd t v) ∧
    bandSum (highStart t) (highEnd t v) + 1 ≤ log (t^100) := by
  have hl := log_le_log (pow_pos a.pos 5) a.first
  have hu := log_le_log (mul_pos a.vpos (pow_pos (pow_pos a.log_pos 10) 40)) a.last
  rw [log_pow,Nat.cast_ofNat] at hl
  rw [log_mul a.vpos.ne' (pow_pos (pow_pos a.log_pos 10) 40).ne',log_pow,log_pow] at hu
  norm_num at hu
  have hp := abs_le.mp a.primes
  rw [log_mul a.vpos.ne' (pow_pos a.log_pos 3).ne',log_pow,Nat.cast_ofNat] at hp
  constructor <;> linarith only [hp.1,hp.2,hl,hu,a.large,a.cost,a.floor,high_log t]

variable [∀ p : Index (highStart t) (highEnd t v), Fintype (residue p)]

lemma region :
    Region (t^100) (sieveB (residue (R:=highStart t) (S:=highEnd t v)))
      (highStart t) (highEnd t v) (highK t) := by
  have hl : 2000 ≤ log (t^100) := by linarith only [a.large,high_log t]
  have hc : 2 * bandSum (highStart t) (highEnd t v) ≤ highStart t := by
    linarith only [hl,(highStart_bounds a.log_one).1,a.band_bounds.2]
  have h₁ := a.band_bounds.1.trans (mass (R:=highStart t) (S:=highEnd t v)).1
  have h₂ := (band_mass_sharp hc).trans a.band_bounds.2
  obtain ⟨hk,hk',hk''⟩ := highK_bounds a.log_one
  refine ⟨hl,a.thin,h₁,h₂,?_,?_,hk'',le_rfl,a.order,a.end_upper⟩
  · exact Nat.cast_pos.mp (zero_lt_one.trans_le hk)
  · linarith only [h₂,hk',hl]

lemma gain :
    exp (-C)/64*(log t)^3/sqrt v * v * sqrt v ≤
      gainRate (residue (R:=highStart t) (S:=highEnd t v)) := by
  have hm := (mass (R:=highStart t) (S:=highEnd t v)).1
  have hv := sqrt_pos.mpr a.vpos
  have hlog := (abs_le.mp a.primes).1
  have hp := mul_pos a.vpos (pow_pos a.log_pos 3)
  rw [gainRate,sieveSaving,show exp (-C)/64*(log t)^3/sqrt v * v * sqrt v =
    exp (-C) * (v*(log t)^3) / 64 by field_simp]
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  rw [← exp_log hp,← exp_add,exp_le_exp]
  linarith only [hlog,hm]

end HighBand

set_option maxRecDepth 4096 in
theorem highBand_eventually :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ t : ℝ in atTop, ∀ v, t^5 ≤ v →
      v*highWidth t^40 ≤ t^100 → HighBand t v C := by
  obtain ⟨C,hC,h⟩ := mertens_oneDegreeBand K
  have ht := (tendsto_pow_atTop (by decide : 100 ≠ 0) : Tendsto (fun t : ℝ => t^100) atTop atTop)
  have hlt := tendsto_log_atTop.comp ht
  refine ⟨C+1,by linarith,?_⟩
  filter_upwards [eventually_gt_atTop 0,tendsto_log_atTop.eventually (eventually_ge_atTop 1000000),
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually (eventually_ge_atTop (C+1+2)),
    ((tendsto_exp_div_pow_atTop 30).comp hlt).eventually (eventually_ge_atTop 1),
    highStart_top.eventually h] with t h₀ hx hy hl hh v hv hu
  have hp : 0 < log (t^100) := by linarith only [hx,high_log t]
  change 1 ≤ exp (log (t^100)) / log (t^100)^30 at hl
  rw [exp_log (pow_pos h₀ 100),one_le_div (pow_pos hp _)] at hl
  refine ⟨h₀,hx,hl,by linarith,hy,hv,hu,?_⟩
  have hs : 1 ≤ log t := by linarith
  have hv' := (one_le_pow₀ (by linarith only [hs,log_le_sub_one_of_pos h₀] : 1 ≤ t)
    (n:=5)).trans hv
  have hR := (mul_pos (by norm_num : (0:ℝ) < 1000000) hp).trans_le (highStart_bounds hs).1
  have hS : highStart t ≤ highEnd t v := le_mul_of_one_le_right hR.le
    (one_le_mul_of_one_le_of_one_le hv' (one_le_pow₀ hs))
  have he := hh _ hS
  rw [highEnd,mul_div_cancel_left₀ _ hR.ne'] at he
  exact he.trans (le_add_of_nonneg_right zero_le_one)

end Aux
end
end Seven
end

-- ChargeSeries
section
open Filter Finset
namespace Seven
noncomputable section

variable {P : Type*} [Fintype P]
    {B D X : ℝ} {k : ℕ} {w c : P → ℝ}

lemma poisson_three (hB : 0 ≤ B) (hk : 4 * B ≤ k+1) :
    3 / 4 * Real.exp B ≤ poissonSum B (k+1) := by
  have hlim : HasSum (poissonTerm B) (Real.exp B) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp B
  have he := le_of_tendsto ((tendsto_const_nhds (x := (k+1:ℝ))).mul
    hlim.tendsto_sum_nat) (Eventually.of_forall fun n => poisson_truncate hB k n)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (k+1:ℝ))
  linarith only [he, mul_le_mul_of_nonneg_right hk (Real.exp_pos B).le]

set_option maxHeartbeats 600000 in
/-- Creation paths consume an additive charge. The first moment of the
charge bounds the loss in the recurrence, regardless of the largest path. -/
lemma charge_recur (hB : 0 < B) (hD : 0 ≤ D) (hX : 0 ≤ X)
    (hw : ∀ p, 0 ≤ w p) (hb : ∑ p, w p = B) (hc : ∀ p, 0 ≤ c p)
    (ht : ∑ p, w p * c p ≤ 1/4)
    {x : ℕ → ℝ → ℝ}
    (hzero : ∀ s, 0 ≤ s → (1-s)*X ≤ x 0 s)
    (h : ∀ i < k, ∀ s, 0 ≤ s →
      (∑ p, w p * x i (s + c p)) ≤ (i+1:ℝ) * x (i+1) s + D)
    (j : ℕ) (hj : j ≤ k) (s : ℝ) (hs : 0 ≤ s) :
    (B*(1-s) - j/4) * poissonTerm B j * X ≤
      B * (x j s + D * poissonSum B j) := by
  induction j generalizing s with
  | zero =>
    simp only [Nat.cast_zero, zero_div, sub_zero, poisson_zero, mul_one, poissonSum,
      range_zero, sum_empty, mul_zero, add_zero, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hzero _ hs) hB.le
  | succ j ih =>
    have h1 := sum_le_sum (s := (univ : Finset P)) fun p _ =>
      mul_le_mul_of_nonneg_left (ih (by omega) (s + c p) (add_nonneg hs (hc p))) (hw p)
    have h2 : (∑ p, w p * ((B * (1 - (s + c p)) - j / 4) * poissonTerm B j * X))
        = (B * (B*(1-s) - j/4) - B * ∑ p, w p * c p) * poissonTerm B j * X := by
      calc
        _ = ∑ p, (w p * (B * (1-s) - j/4) - B * (w p * c p)) * poissonTerm B j * X :=
          sum_congr rfl fun p _ => by ring
        _ = _ := by rw [← sum_mul, ← sum_mul, sum_sub_distrib, ← sum_mul, hb, ← mul_sum]
    have h3 : (∑ p, w p * (B * (x j (s + c p) + D * poissonSum B j))) =
        B * ((∑ p, w p * x j (s + c p)) + B * (D * poissonSum B j)) := by
      calc
        _ = ∑ p, B * (w p * x j (s + c p) + w p * (D * poissonSum B j)) :=
          sum_congr rfl fun p _ => by ring
        _ = _ := by rw [← mul_sum, sum_add_distrib, ← sum_mul, hb]
    rw [h2,h3] at h1
    have h4 := mul_le_mul_of_nonneg_left (h j (by omega) s hs) hB.le
    have h5 := mul_le_mul_of_nonneg_left (poisson_step hB.le j) (mul_nonneg hB.le hD)
    have h6 := mul_le_mul_of_nonneg_left ht
      (mul_nonneg (mul_nonneg hB.le (poisson_pos hB.le j)) hX)
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (j+1:ℝ))
    rw [Nat.cast_succ, ← mul_assoc, mul_left_comm (j+1:ℝ), poisson_next]
    linarith only [h1,h4,h5,h6]


lemma charge_sieve (hB : 0 < B) (hD : 0 ≤ D) (hX : 0 ≤ X) (hk : 4*B ≤ k+1)
    (hw : ∀ p, 0 ≤ w p) (hb : ∑ p, w p = B) (hc : ∀ p, 0 ≤ c p)
    (ht : ∑ p, w p * c p ≤ 1/4)
    {x : ℕ → ℝ → ℝ}
    (hzero : ∀ s, 0 ≤ s → (1-s)*X ≤ x 0 s)
    (h : ∀ i < k, ∀ s, 0 ≤ s →
      (∑ p, w p * x i (s + c p)) ≤ (i+1:ℝ) * x (i+1) s + D) :
    Real.exp B / 2 * X ≤ (∑ i ∈ range (k+1), x i 0) + (k+1:ℝ) * D * Real.exp B := by
  have hh := sum_le_sum (s := range (k+1)) fun i hi =>
    (charge_recur hB hD hX hw hb hc ht hzero h i (Nat.le_of_lt_succ (mem_range.mp hi)) 0 le_rfl).trans (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left (poisson_up hB.le i) hD)) hB.le)
  simp only [sub_zero, mul_one, sub_mul, sum_sub_distrib] at hh
  simp_rw [div_mul_eq_mul_div] at hh
  rw [← sum_mul, ← mul_sum, ← sum_div, ← sum_mul, ← mul_sum, sum_add_distrib,
    sum_const, card_range, nsmul_eq_mul, Nat.cast_succ] at hh
  apply le_of_mul_le_mul_left _ hB
  have h1 := mul_le_mul_of_nonneg_right (poisson_first hB.le (k+1)) hX
  have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (poisson_three hB.le hk) hB.le) hX
  unfold poissonSum at h2
  linarith only [h1,h2,hh]


set_option maxHeartbeats 600000 in
theorem charge_coercive {F U A V : ℝ} (hB : 0 < B) (hk : 4*B ≤ k+1)
    (hF : 0 ≤ F) (hU : 0 ≤ U) (hA : 0 ≤ A) (hV : 0 ≤ V)
    (hs : 6 * (k+1:ℝ) * A * Real.exp B ≤ 1)
    (hw : ∀ p, 0 ≤ w p) (hb : ∑ p, w p = B) (hc : ∀ p, 0 ≤ c p)
    (ht : ∑ p, w p * c p ≤ 1/4)
    {x : ℕ → ℝ → ℝ}
    (hzero : ∀ s, 0 ≤ s → (1-s)*F^2 ≤ x 0 s)
    (h : ∀ i < k, ∀ s, 0 ≤ s →
      (∑ p, w p * x i (s + c p)) ≤ (i+1:ℝ) * x (i+1) s +
        3 * Real.sqrt (Real.exp B) * F * (A * U + 2 * Real.sqrt B * V))
    (hsum : (∑ i ∈ range (k+1), x i 0) ≤ 3/2 * Real.sqrt (Real.exp B) * F * U) :
    U^2 / 2 ≤ U^2 + 10 * (k+1:ℝ)^2 * Real.exp (2*B) * (1+B) * V^2 -
      Real.exp B / 64 * F^2 := by
  have hn : Real.sqrt (Real.exp B) * F ≤ 4 * U +
      12 * (k+1:ℝ) * Real.exp B * Real.sqrt B * V := by
    rcases hF.eq_or_lt with hz | hp
    · rw [← hz, mul_zero]
      positivity
    have he := charge_sieve hB (by positivity) (sq_nonneg _) hk hw hb hc ht hzero h
    have hs' := mul_le_mul_of_nonneg_right hs
      (by positivity : 0 ≤ Real.sqrt (Real.exp B) * F * U)
    apply le_of_mul_le_mul_left _ (by positivity : 0 < Real.sqrt (Real.exp B) * F)
    rw [← sq, mul_pow, Real.sq_sqrt (Real.exp_pos B).le]
    linarith only [he, hs', hsum]
  have h1 := pow_le_pow_left₀ (by positivity) hn 2
  have h2 := sq_nonneg (4 * U - 12 * (k+1:ℝ) * Real.exp B * Real.sqrt B * V)
  have h3 : Real.exp B * F^2 ≤
      32 * U^2 + 288 * (k+1:ℝ)^2 * Real.exp B ^ 2 * B * V^2 := by
    rw [mul_pow, Real.sq_sqrt (Real.exp_pos B).le] at h1
    have he := add_le_add h1 h2
    ring_nf at he
    rw [Real.sq_sqrt hB.le] at he
    linarith only [he]
  rw [two_mul B, Real.exp_add]
  linarith only [h3, show 0 ≤ (k+1:ℝ)^2 * Real.exp B ^ 2 * B * V^2 by positivity,
    show 0 ≤ (k+1:ℝ)^2 * Real.exp B ^ 2 * V^2 by positivity]

end
end Seven
end

-- ChargeWord
section
open scoped Classical InnerProductSpace
open Finset Function
namespace Seven
noncomputable section

variable {P : Type*} (F : P → Type*) [∀ p, AddCommGroup (F p)] [Fintype P]

def rowSign (x : SieveRow F) : ℂ := (-1:ℂ) ^ (rowActive F x).card

lemma row_sign_norm (x : SieveRow F) : ‖rowSign F x‖ = 1 := by simp [rowSign]

lemma row_sign_step (x : SieveRow F) (p : P) (hp : p ∈ rowActive F x) :
    rowSign F x = -rowSign F (update x p 0) := by
  have hs : rowActive F (update x p 0) = (rowActive F x).erase p := by
    ext r
    by_cases hr : r = p
    · simp [hr, mem_active]
    simp [mem_active, hr]
  unfold rowSign
  rw [hs, ← card_erase_add_one hp, pow_succ]
  ring

def rowPositive (f : SieveSpace F) : SieveSpace F :=
  WithLp.toLp 2 fun x => rowSign F x * (‖f x‖ : ℂ)

lemma rowPositive_apply (f : SieveSpace F) (x : SieveRow F) :
    rowPositive F f x = rowSign F x * (‖f x‖ : ℂ) := rfl

lemma rowPositive_norm (f : SieveSpace F) (x : SieveRow F) :
    ‖rowPositive F f x‖ = ‖f x‖ := by
  rw [rowPositive_apply, norm_mul, row_sign_norm, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _)]

variable [∀ p, Fintype (F p)]

lemma rowPositive_isometry (f : SieveSpace F) :
    ‖rowPositive F f‖ = ‖f‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq f]
  simp_rw [rowPositive_norm]

def rowMajorant (f : SieveSpace F) : ℕ → SieveRow F → ℝ
  | 0, x => ‖f x‖
  | j+1, x =>
    (j+1:ℝ)⁻¹ * ∑ p ∈ rowActive F x, sieveW F p * rowMajorant f j (update x p 0)

def rowBound (f : SieveSpace F) (j : ℕ) : SieveSpace F :=
  WithLp.toLp 2 fun x => (rowMajorant F f j x : ℂ)

def chargedWord (c : P → ℝ) (f : SieveSpace F) : ℕ → ℝ → SieveSpace F
  | 0, s => max (1-s) 0 • f
  | j+1, s => WithLp.toLp 2 fun x =>
    (j+1:ℝ)⁻¹ • ∑ p ∈ rowActive F x, -(sieveW F p : ℂ) *
      chargedWord c f j (s+c p) (update x p 0)

lemma charged_step (c : P → ℝ) (f : SieveSpace F) (j : ℕ) (s : ℝ) (x : SieveRow F) :
    chargedWord F c f (j+1) s x =
      (j+1:ℝ)⁻¹ • ∑ p ∈ rowActive F x, -(sieveW F p : ℂ) *
        chargedWord F c f j (s+c p) (update x p 0) := rfl

lemma rowMajorant_eq (f : SieveSpace F) (j : ℕ) (x : SieveRow F) :
    rowExpansion F (rowPositive F f) j x = rowSign F x * rowMajorant F f j x := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih =>
    rw [row_step, rowMajorant, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_sum,
      mul_left_comm (rowSign F x)]
    congr 1
    rw [mul_sum]
    refine sum_congr rfl fun p hp => ?_
    rw [ih, Complex.ofReal_mul, row_sign_step F x p hp]
    ring

variable [∀ p, Nontrivial (F p)]

lemma rowMajorant_nonneg (f : SieveSpace F) (j : ℕ) (x : SieveRow F) :
    0 ≤ rowMajorant F f j x := by
  induction j generalizing x with
  | zero => exact norm_nonneg _
  | succ j ih =>
    rw [rowMajorant]
    exact mul_nonneg (by positivity) (sum_nonneg fun p _ =>
      mul_nonneg (sieve_w_pos F p).le (ih _))

lemma rowBound_apply (f : SieveSpace F) (j : ℕ) (x : SieveRow F) :
    ‖rowBound F f j x‖ = rowMajorant F f j x := by
  change ‖(rowMajorant F f j x : ℂ)‖ = _
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (rowMajorant_nonneg F _ _ _)]

lemma charged_dominated {c : P → ℝ} (hc : ∀ p, 0 ≤ c p)
    (f : SieveSpace F) (j : ℕ) {s : ℝ} (hs : 0 ≤ s) (x : SieveRow F) :
    ‖chargedWord F c f j s x‖ ≤ rowMajorant F f j x := by
  induction j generalizing s x with
  | zero =>
    rw [chargedWord, PiLp.smul_apply, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (le_max_right _ _), rowMajorant]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (max_le (sub_le_self _ hs) zero_le_one)
  | succ j ih =>
    rw [charged_step, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), rowMajorant]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply (norm_sum_le _ _).trans
    refine sum_le_sum fun p _ => ?_
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sieve_w_pos F p)]
    exact mul_le_mul_of_nonneg_left (ih (add_nonneg hs (hc p)) _) (sieve_w_pos F p).le


lemma charged_majorant_sum (f : SieveSpace F) (k : ℕ) (x : SieveRow F) :
    ‖(∑ j ∈ range (k+1), rowExpansion F (rowPositive F f) j) x‖ =
      ∑ j ∈ range (k+1), rowMajorant F f j x := by
  simp only [WithLp.ofLp_sum, Finset.sum_apply, rowMajorant_eq, ← mul_sum, ← Complex.ofReal_sum]
  rw [norm_mul, row_sign_norm, one_mul, Complex.norm_real, Real.norm_eq_abs]
  exact abs_of_nonneg (sum_nonneg fun _ _ => rowMajorant_nonneg F _ _ _)

lemma charged_norm_le (f g : SieveSpace F) (k : ℕ)
    (hb : ∀ x, ‖g x‖ ≤ ∑ j ∈ range (k+1), rowMajorant F f j x) :
    ‖g‖ ≤ ‖∑ j ∈ range (k+1), rowExpansion F (rowPositive F f) j‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  refine sum_le_sum fun x _ => ?_
  rw [charged_majorant_sum]
  exact pow_le_pow_left₀ (norm_nonneg _) (hb x) _

lemma charged_sum_le {c : P → ℝ} (hc : ∀ p, 0 ≤ c p)
    (f : SieveSpace F) (k : ℕ) :
    ‖∑ j ∈ range (k+1), chargedWord F c f j 0‖ ≤
      ‖∑ j ∈ range (k+1), rowExpansion F (rowPositive F f) j‖ := by
  apply charged_norm_le
  intro x
  simp only [WithLp.ofLp_sum, Finset.sum_apply]
  exact (norm_sum_le _ _).trans (sum_le_sum fun j _ => charged_dominated F hc f j le_rfl x)

lemma rowBound_le (f : SieveSpace F) {k j : ℕ} (hj : j ≤ k) :
    ‖rowBound F f j‖ ≤ ‖∑ i ∈ range (k+1), rowExpansion F (rowPositive F f) i‖ := by
  apply charged_norm_le
  intro x
  rw [rowBound_apply]
  exact single_le_sum (fun i _ => rowMajorant_nonneg F f i x) (mem_range.mpr (by omega))

omit [∀ p, Nontrivial (F p)] in
lemma rowBound_active {W : ℝ} (hw : 0 ≤ W) (hW : ∀ p, sieveW F p ≤ W)
    {H k : ℕ} (f : SieveSpace F)
    (hf : ∀ x, f x ≠ 0 → (rowActive F x).card ≤ H)
    (j : ℕ) (hj : j ≤ k) (x : SieveRow F) (hx : rowBound F f j x ≠ 0) :
    usedMass F x ≤ (H+k:ℝ) * W := by
  have hy : ∀ y, rowPositive F f y ≠ 0 → (rowActive F y).card ≤ H := by
    intro y h
    refine hf y fun hz => h (norm_eq_zero.mp ?_)
    rw [rowPositive_norm, hz, norm_zero]
  apply row_active_cost F hw hW _ hy j hj
  rw [rowMajorant_eq]
  exact mul_ne_zero (norm_ne_zero_iff.mp (by rw [row_sign_norm]; norm_num)) hx

end
end Seven
end

-- ChargeDefect
section
open scoped Classical InnerProductSpace
open Finset Function
namespace Seven
noncomputable section

variable {P : Type*} (F : P → Type*) [∀ p, AddCommGroup (F p)] [Fintype P]
    [∀ p, Fintype (F p)]

def chargedHit (g : P → SieveSpace F) : SieveSpace F :=
  WithLp.toLp 2 fun x => ∑ p ∈ rowActive F x, sieveW F p • (g p x)

lemma chargedHit_apply (g : P → SieveSpace F) (x : SieveRow F) :
    chargedHit F g x = ∑ p ∈ rowActive F x, sieveW F p • (g p x) := rfl

lemma charged_defect (c : P → ℝ) (f : SieveSpace F) (j : ℕ) (s : ℝ) :
    ∑ p, sieveW F p • chargedWord F c f j (s+c p) =
      (j+1:ℝ) • chargedWord F c f (j+1) s + chargedHit F (fun p => chargedWord F c f j (s+c p)) +
        ∑ p, sieveW F p • rowBase F p (chargedWord F c f j (s+c p)) := by
  apply PiLp.ext
  intro x
  let g (p : P) := chargedWord F c f j (s+c p)
  have hw : (∑ p, sieveW F p • (g p (update x p 0))) =
      (∑ p ∈ rowActive F x, sieveW F p • (g p (update x p 0))) +
        ∑ p ∈ (rowActive F x)ᶜ, sieveW F p • (g p x) := by
    rw [← sum_add_sum_compl (rowActive F x)]
    congr 1
    refine sum_congr rfl fun p hp => ?_
    have hz : x p = 0 := by simpa [mem_active] using hp
    rw [← hz, update_eq_self]
  dsimp only [g] at hw
  simp only [PiLp.smul_apply, PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply, rowBase_apply,
    chargedHit_apply, charged_step]
  rw [smul_inv_smul₀ (by positivity : (j+1:ℝ) ≠ 0), hw, ← sum_add_sum_compl (rowActive F x)]
  simp only [neg_mul, sum_neg_distrib, Complex.real_smul]
  abel

variable [∀ p, Nontrivial (F p)]

lemma charged_hit_le {c : P → ℝ} (hc : ∀ p, 0 ≤ c p)
    (f : SieveSpace F) (j : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    ‖chargedHit F (fun p => chargedWord F c f j (s+c p))‖ ≤
      ‖rowCut F (usedMass F) (rowBound F f j)‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  refine sum_le_sum fun x _ => pow_le_pow_left₀ (norm_nonneg _) ?_ _
  have hn : 0 ≤ usedMass F x := sum_nonneg fun p _ => (sieve_w_pos F p).le
  rw [chargedHit_apply, rowCut_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hn,
    usedMass, sum_mul, rowBound_apply]
  apply (norm_sum_le _ _).trans
  refine sum_le_sum fun p _ => ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (sieve_w_pos F p)]
  exact mul_le_mul_of_nonneg_left (charged_dominated F hc f j (add_nonneg hs (hc p)) x)
    (sieve_w_pos F p).le

lemma charged_word_le {c : P → ℝ} (hc : ∀ p, 0 ≤ c p)
    (f : SieveSpace F) (j : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    ‖chargedWord F c f j s‖ ≤ ‖rowBound F f j‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  refine sum_le_sum fun x _ => pow_le_pow_left₀ (norm_nonneg _) ?_ _
  rw [rowBound_apply]
  exact charged_dominated F hc f j hs x

lemma charged_penalty (u : SieveSpace F) (g : P → SieveSpace F) (φ : P → SieveRow F → ℝ)
    {M : ℝ} (hM : 0 ≤ M) (hg : ∀ p, ‖g p‖ ≤ M)
    (hφ : ∀ p x, g p (update x p 0) ≠ 0 → φ p x = 1) :
    ⟪∑ p, sieveW F p • rowBase F p (g p), u⟫_ℝ ≤
      M * (2 * Real.sqrt (sieveB F) *
        Real.sqrt (∑ p, ‖rowCut F (φ p) (rowMean F p u)‖^2)) := by
  let X (p : P) := sieveW F p * ‖rowBase F p (g p)‖
  let Y (p : P) := ‖rowCut F (φ p) (rowMean F p u)‖
  have hb : 0 ≤ sieveB F := sum_nonneg fun p _ => (sieve_w_pos F p).le
  have hx : ∑ p, X p ^ 2 ≤ 4 * sieveB F * M^2 := by
    rw [sieveB, mul_sum, sum_mul]
    refine sum_le_sum fun p _ => ?_
    dsimp only [X]
    rw [mul_pow]
    have hc := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hg p) 2)
      (by positivity : (0:ℝ) ≤ Fintype.card (F p))
    apply (mul_le_mul_of_nonneg_left ((row_base_sq F p (g p)).trans hc)
      (sq_nonneg (sieveW F p))).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((row_weight_sq F p).trans
      (by linarith [sieve_w_pos F p])) (sq_nonneg _)
  rw [sum_inner]
  calc
    _ ≤ ∑ p, X p * Y p := by
      refine sum_le_sum fun p _ => ?_
      rw [row_smul_inner, row_base_cut F p (g p) u _ (hφ p)]
      unfold X Y
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) (sieve_w_pos F p).le
    _ ≤ _ := by
      apply le_of_sq_le_sq _ (by positivity)
      apply le_trans (sum_mul_sq_le_sq_mul_sq univ X Y)
      apply le_trans (mul_le_mul_of_nonneg_right hx (sum_nonneg fun _ _ => sq_nonneg _))
      change _ ≤ (M * (2 * Real.sqrt (sieveB F) * Real.sqrt (∑ p, Y p^2)))^2
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hb, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
      exact le_of_eq (by ring)


lemma charged_row_recur {c : P → ℝ} (hc : ∀ p, 0 ≤ c p)
    (f u : SieveSpace F) (φ : P → SieveRow F → ℝ) (j : ℕ) {s : ℝ} (hs : 0 ≤ s)
    (hφ : ∀ p x, chargedWord F c f j (s+c p) (update x p 0) ≠ 0 → φ p x = 1)
    {A : ℝ} (hA : 0 ≤ A) (ha : ∀ x, rowBound F f j x ≠ 0 → usedMass F x ≤ A) :
    (∑ p, sieveW F p * ⟪chargedWord F c f j (s+c p),u⟫_ℝ) ≤
      (j+1:ℝ) * ⟪chargedWord F c f (j+1) s,u⟫_ℝ +
      ‖rowBound F f j‖ * (A * ‖u‖ + 2 * Real.sqrt (sieveB F) *
        Real.sqrt (∑ p, ‖rowCut F (φ p) (rowMean F p u)‖^2)) := by
  simp_rw [← row_smul_inner]
  rw [← sum_inner, charged_defect, inner_add_left, inner_add_left, add_assoc, mul_add ‖rowBound F f j‖]
  apply add_le_add le_rfl
  apply add_le_add _ (charged_penalty F u _ φ (norm_nonneg _) (fun p =>
    charged_word_le F hc f j (add_nonneg hs (hc p))) hφ)
  apply le_trans (real_inner_le_norm _ _)
  rw [mul_left_comm, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((charged_hit_le F hc _ _ hs).trans
    (used_cut F _ hA ha)) (norm_nonneg _)

set_option maxHeartbeats 600000 in
theorem charged_row_coercive {c : P → ℝ} (hc : ∀ p, 0 ≤ c p)
    (ht : ∑ p, sieveW F p * c p ≤ 1/4) (f u : SieveSpace F)
    (φ : P → SieveRow F → ℝ) {H k : ℕ} {ε W : ℝ}
    (hB : 0 < sieveB F) (hw : 0 ≤ W) (hW : ∀ p, sieveW F p ≤ W)
    (hf : ∀ x, f x ≠ 0 → (rowActive F x).card ≤ H)
    (hx : ⟪f,u⟫_ℝ = ‖f‖^2)
    (hφ : ∀ j < k, ∀ s, 0 ≤ s → ∀ p x,
      chargedWord F c f j (s+c p) (update x p 0) ≠ 0 → φ p x = 1)
    (hs : Fock.Saving (sieveAmplitude F) (-Real.sqrt (sieveB F)) k ε
      (encode (rowPack F) (rowPositive F f)))
    (hk : 0 < k) (he : 0 ≤ ε) (he' : ε ≤ 1)
    (hsmall : (k+1:ℝ)^2 * (sieveB F + 1)^k * ε ≤ 1)
    (hsize : 4 * sieveB F ≤ k+1)
    (hrare : 6 * (k+1:ℝ) * ((H+k:ℝ) * W) * Real.exp (sieveB F) ≤ 1) :
    ‖u‖^2 / 2 ≤ ‖u‖^2 +
      sievePenalty (sieveB F) k *
        (∑ p, ‖rowCut F (φ p) (rowMean F p u)‖^2) -
      sieveSaving (sieveB F) * ‖f‖^2 := by
  have hpos : 0 ≤ ∑ p, ‖rowCut F (φ p) (rowMean F p u)‖^2 :=
    sum_nonneg fun p _ => sq_nonneg _
  have hm :
      ‖∑ i ∈ range (k+1), rowExpansion F (rowPositive F f) i‖ ≤
        3/2 * Real.sqrt (Real.exp (sieveB F)) * ‖f‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    refine (row_norm F _ hB hs hk he he' hsmall k le_rfl).trans ?_
    rw [rowPositive_isometry, mul_pow, mul_pow, Real.sq_sqrt (Real.exp_pos _).le]
    gcongr
    norm_num
  have h := charge_coercive (w := sieveW F) (x := fun i s => ⟪chargedWord F c f i s,u⟫_ℝ)
    hB hsize (norm_nonneg f) (norm_nonneg u) (by positivity) (Real.sqrt_nonneg _)
    hrare (fun p => (sieve_w_pos F p).le) rfl hc ht (by
      intro s _
      change _ ≤ ⟪max (1-s) 0 • f,u⟫_ℝ
      rw [row_smul_inner,hx]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
    (fun i hi s hs₀ =>
      (charged_row_recur F hc f u φ i hs₀ (hφ i hi s hs₀)
        (by positivity) (rowBound_active F hw hW f hf i hi.le)).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_right
          ((rowBound_le F f hi.le).trans (hm.trans (by gcongr; norm_num))) (by positivity))))
    (by
      rw [← sum_inner]
      exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
        ((charged_sum_le F hc f k).trans hm) (norm_nonneg _)))
  rw [Real.sq_sqrt hpos] at h
  exact h

end
end Seven
end

-- ChargeShift
section
open scoped Classical InnerProductSpace
open Finset Function
namespace Seven
noncomputable section

variable {P Γ : Type*} [AddCommGroup Γ]
    (F : P → Type*) [∀ p, AddCommGroup (F p)] (π : ∀ p, Γ →+ F p)
    [Fintype P] [∀ p, Fintype (F p)]

def chargeBall (D : ℝ) : Finset (AddChar Γ ℂ) :=
  (univ.filter fun y : SieveRow F => rowActive F y ∈ chargeSet F D).image (rowShift F π)

lemma chargeBall_mem (D : ℝ) (d : AddChar Γ ℂ) :
    d ∈ chargeBall F π D ↔ ∃ y, bill F (rowActive F y) ≤ D ∧ rowShift F π y = d := by
  simp [chargeBall, mem_chargeSet]

lemma chargeBall_size [∀ p, Nontrivial (F p)] (D : ℝ) :
    ((chargeBall F π D).card:ℝ) ≤ Real.exp (2*D + sieveB F) :=
  (Nat.cast_le.mpr card_image_le).trans (row_label_count F D)

lemma charge_shift_step (y : SieveRow F) (p : P) (v : AddChar (F p) ℂ) :
    ∃ z, bill F (rowActive F z) ≤ bill F (rowActive F y) + charge F p ∧
      rowShift F π z = rowShift F π y + v.compAddMonoidHom (π p) := by
  refine ⟨update y p (y p + v),?_,?_⟩
  · apply le_trans _ (bill_insert F p _)
    apply bill_mono
    intro r hr
    by_cases he : r = p
    · exact mem_insert.mpr (Or.inl he)
    rw [mem_active, update_of_ne he] at hr
    exact mem_insert.mpr (Or.inr ((mem_active F y r).mpr hr))
  have hh := rowShift_change F π y p (y p)
  rw [update_eq_self] at hh
  rw [rowShift_change, hh, add_assoc]
  rfl

lemma chargeBall_add {D E : ℝ} {d : AddChar Γ ℂ} (hd : d ∈ chargeBall F π D)
    (p : P) (hp : charge F p ≤ E) (v : AddChar (F p) ℂ) :
    d + v.compAddMonoidHom (π p) ∈ chargeBall F π (D+E) := by
  obtain ⟨y,hy,rfl⟩ := (chargeBall_mem F π _ _).mp hd
  obtain ⟨z,hz,he⟩ := charge_shift_step F π y p v
  exact (chargeBall_mem F π _ _).mpr ⟨z,hz.trans (add_le_add hy hp),he⟩

def chargeFraction (D : ℝ) (p : P) := charge F p / D

omit [∀ p, AddCommGroup (F p)] [Fintype P] in
lemma chargeFraction_apply (D : ℝ) (p : P) : chargeFraction F D p = charge F p / D := rfl

omit [Fintype P] in
lemma chargeFraction_nonneg {D : ℝ} (hD : 0 < D) (p : P) :
    0 ≤ chargeFraction F D p :=
  div_nonneg (charge_nonneg F _) hD.le

set_option maxHeartbeats 500000 in
lemma charged_near {D : ℝ} (hD : 0 < D)
    {f : SieveSpace F} {Ω : AddChar Γ ℂ → Prop} {κ : AddChar Γ ℂ}
    (ha : ∀ x, f x ≠ 0 → Ω (κ + rowShift F π x))
    (j : ℕ) (s : ℝ) (x : SieveRow F)
    (hx : chargedWord F (chargeFraction F D) f j s x ≠ 0) :
    ∃ ξ, Ω ξ ∧ ∃ y, s + bill F (rowActive F y) / D ≤ 1 ∧
      κ + rowShift F π x = ξ + rowShift F π y := by
  induction j generalizing x s with
  | zero =>
    rw [chargedWord, PiLp.smul_apply] at hx
    have hs : s ≤ 1 := by
      by_contra! h
      exact hx (by rw [max_eq_right (by linarith : 1-s ≤ 0), zero_smul])
    refine ⟨_,ha x (fun h => hx (by rw [h,smul_zero])),0,?_,?_⟩
    · have he : rowActive F (0 : SieveRow F) = ∅ := by ext; simp [mem_active]
      simpa [he,bill] using hs
    rw [rowShift_zero, add_zero]
  | succ j ih =>
    have hex : ∃ p, chargedWord F (chargeFraction F D) f j (s + chargeFraction F D p)
        (update x p 0) ≠ 0 := by
      by_contra! hh
      exact hx (by rw [charged_step, sum_eq_zero (fun p _ => by rw [hh, mul_zero]), smul_zero])
    obtain ⟨p,hp⟩ := hex
    obtain ⟨ξ,hξ,y,hy,he⟩ := ih _ _ hp
    obtain ⟨z,hz,hz'⟩ := charge_shift_step F π y p (x p)
    refine ⟨ξ,hξ,z,?_,?_⟩
    · apply le_trans (add_le_add le_rfl (div_le_div_of_nonneg_right hz hD.le))
      rw [add_div]
      rw [chargeFraction] at hy
      linarith only [hy]
    have hh := rowShift_change F π x p (x p)
    rw [update_eq_self] at hh
    rw [hh, ← add_assoc, he, add_assoc, hz']

def ChargeWindow (Ω : AddChar Γ ℂ → Prop) (φ : P → AddChar Γ ℂ → ℝ) (D : ℝ) :=
  ∀ p ξ, Ω ξ → ∀ d ∈ chargeBall F π D, φ p (ξ+d) = 1

lemma charged_window {D : ℝ} (hD : 0 < D)
    {f : SieveSpace F} {Ω : AddChar Γ ℂ → Prop} {κ : AddChar Γ ℂ}
    {φ : P → AddChar Γ ℂ → ℝ} (hw : ChargeWindow F π Ω φ D)
    (ha : ∀ x, f x ≠ 0 → Ω (κ + rowShift F π x))
    (j : ℕ) (s : ℝ) (hs : 0 ≤ s) (p : P) (x : SieveRow F)
    (hx : chargedWord F (chargeFraction F D) f j (s+chargeFraction F D p) (update x p 0) ≠ 0) :
    φ p (κ + rowShift F π x) = 1 := by
  obtain ⟨ξ,hξ,y,hy,he⟩ := charged_near F π hD ha _ _ _ hx
  obtain ⟨z,hz,hz'⟩ := charge_shift_step F π y p (x p)
  have hh := rowShift_change F π x p (x p)
  rw [update_eq_self] at hh
  rw [hh, ← add_assoc, he, add_assoc, ← hz']
  apply hw p ξ hξ
  refine (chargeBall_mem F π _ _).mpr ⟨z,hz.trans ?_,rfl⟩
  rw [← div_le_one hD, add_div]
  rw [chargeFraction] at hy
  linarith only [hy,hs]


variable [∀ p, Nontrivial (F p)]

set_option maxHeartbeats 600000 in
theorem charged_form_lower {D : ℝ} (hD : 0 < D)
    (ht : 4 * (∑ p, sieveW F p * charge F p) ≤ D) (u : SieveSpace F) (κ : AddChar Γ ℂ)
    (Ω : AddChar Γ ℂ → Prop) (Ψ : AddChar Γ ℂ → ℝ) (φ : P → AddChar Γ ℂ → ℝ)
    {H k : ℕ} {W ε : ℝ} (hB : 0 < sieveB F)
    (hw : 0 ≤ W) (hW : ∀ p, sieveW F p ≤ W)
    (hu : ∀ x, u x ≠ 0 → (rowActive F x).card ≤ H)
    (hΨ : ∀ ξ, |Ψ ξ| ≤ 1) (hs : ∀ ξ, Ψ ξ ≠ 0 → Ω ξ)
    (hφ : ChargeWindow F π Ω φ D)
    (h : SectorEstimate F π Ω κ H k ε)
    (hk : 0 < k) (he : 0 ≤ ε) (he' : ε ≤ 1)
    (hsmall : (k+1:ℝ)^2 * (sieveB F + 1)^k * ε ≤ 1)
    (hsize : 4 * sieveB F ≤ k+1)
    (hrare : 6 * (k+1:ℝ) * ((H+k:ℝ) * W) * Real.exp (sieveB F) ≤ 1) :
    ‖u‖^2 / 2 ≤ ‖u‖^2 + sievePenalty (sieveB F) k *
      (∑ p, ‖rowCut F (fun x => φ p (κ + rowShift F π x)) (rowMean F p u)‖^2) -
      sieveSaving (sieveB F) * ‖rowCut F (fun x => Ψ (κ + rowShift F π x)) u‖^2 := by
  let f := rowIndicator F π Ω κ u
  have ha (x : SieveRow F) (hx : f x ≠ 0) : Ω (κ + rowShift F π x) := by
    by_contra hn
    exact hx (ite_eq_right hn)
  have hf (x : SieveRow F) (hx : f x ≠ 0) : (rowActive F x).card ≤ H :=
    hu x (by simpa only [f, rowIndicator_apply, ite_eq_left (ha x hx)] using hx)
  have hpos (x : SieveRow F) (hx : rowPositive F f x ≠ 0) : f x ≠ 0 := by
    intro hz
    exact hx (norm_eq_zero.mp (by rw [rowPositive_norm, hz, norm_zero]))
  have ht' : (∑ p, sieveW F p * chargeFraction F D p) ≤ 1/4 := by
    simp_rw [chargeFraction, ← mul_div_assoc]
    rw [← sum_div,div_le_iff₀ hD]
    linarith only [ht]
  have hr := charged_row_coercive F (chargeFraction_nonneg F hD) ht' f u
    (fun p x => φ p (κ + rowShift F π x))
    hB hw hW hf (rowIndicator_inner F π Ω κ u)
    (fun j _ => charged_window F π hD hφ ha j)
    (row_saving F π h hB _ (fun x hx => hf x (hpos _ hx)) (fun x hx => ha x (hpos _ hx)))
    hk he he' hsmall hsize hrare
  exact hr.trans (sub_le_sub_left (mul_le_mul_of_nonneg_left
    (rowIndicator_bound F π Ω κ u Ψ hΨ hs) (by unfold sieveSaving; positivity :
      0 ≤ sieveSaving (sieveB F))) _)

theorem row_lower_charged {D : ℝ} (hD : 0 < D)
    (ht : 4 * (∑ p, sieveW F p * charge F p) ≤ D) (κ : AddChar Γ ℂ)
    (Ω : AddChar Γ ℂ → Prop) (Ψ : AddChar Γ ℂ → ℝ) (φ : P → AddChar Γ ℂ → ℝ)
    {H k : ℕ} {W ε : ℝ} (hB : 0 < sieveB F)
    (hw : 0 ≤ W) (hW : ∀ p, sieveW F p ≤ W)
    (hΨ : ∀ ξ, |Ψ ξ| ≤ 1) (hs : ∀ ξ, Ψ ξ ≠ 0 → Ω ξ)
    (hφ : ChargeWindow F π Ω φ D) (hfix : FibreConstant F π φ)
    (h : SectorEstimate F π Ω κ H k ε)
    (hk : 0 < k) (he : 0 ≤ ε) (he' : ε ≤ 1)
    (hsmall : (k+1:ℝ)^2 * (sieveB F + 1)^k * ε ≤ 1)
    (hsize : 4 * sieveB F ≤ k+1)
    (hrare : 6 * (k+1:ℝ) * ((H+k:ℝ) * W) * Real.exp (sieveB F) ≤ 1)
    {s : ℝ} (hneg : s ≤ 0) :
    rowLower F H (rowSymbol F π κ Ψ s (sieveSaving (sieveB F)))
      (sievePenalty (sieveB F) k) (rowMask F π κ φ) := by
  intro g hg
  have hu : ∀ x, rowVector F g x ≠ 0 → (rowActive F x).card ≤ H := by
    intro x hx
    exact hg _ (fun he => hx (by simp [rowVector,he]))
  exact real_row_lower F g (rowMask F π κ φ) (mask_fixed F π κ hfix)
    (fun y => Ψ (κ + rowShift F π y)) _ _ hneg
    (charged_form_lower F π hD ht (rowVector F g) κ Ω Ψ φ hB hw hW hu hΨ hs hφ h hk he he'
      hsmall hsize hrare)

end
end Seven
end

