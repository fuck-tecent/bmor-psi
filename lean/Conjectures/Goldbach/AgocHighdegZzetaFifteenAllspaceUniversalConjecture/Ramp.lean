import Conjectures.Goldbach.AgocHighdegZzetaFifteenAllspaceUniversalConjecture.Charge

/- Adapted from @zhengjieji, Seven, 15 (108bb05fa).
   Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
   Modified for conductor 15, degree eight and five positions. -/
open Seven

-- ChargeRamp
section
open scoped Classical
open Finset
open Real (exp exp_pos exp_add exp_le_exp exp_neg)

namespace Fifteen
noncomputable section

variable {P Γ ι : Type*} [AddCommGroup Γ]
    (F : P → Type*) [∀ p, AddCommGroup (F p)] (π : ∀ p, Γ →+ F p)
    [Fintype P] [∀ p, Fintype (F p)]

def chargeShadow (T : ℝ) (p : P) :=
  (chargeBall F π T ×ˢ (univ : Finset (AddChar (F p) ℂ))).image
    (fun u => u.1 + u.2.compAddMonoidHom (π p))

lemma chargeShadow_small (T : ℝ) (p : P) : chargeBall F π T ⊆ chargeShadow F π T p := by
  intro x hx
  refine mem_image.mpr ⟨(x,0),mem_product.mpr ⟨hx,mem_univ _⟩,?_⟩
  change x + (0 : AddChar (F p) ℂ).compAddMonoidHom (π p) = x
  rw [show (0 : AddChar (F p) ℂ).compAddMonoidHom (π p) = 0 by ext; rfl,add_zero]

lemma chargeShadow_large (T : ℝ) {S : ℝ} (hu : ∀ p, charge F p ≤ S) (p : P) : chargeShadow F π T p ⊆ chargeBall F π (T+S) := by
  intro x hx
  obtain ⟨⟨d,v⟩,hd,rfl⟩ := mem_image.mp hx
  exact chargeBall_add F π (mem_product.mp hd).1 p (hu p) v

lemma chargeShadow_stable (T : ℝ) (p : P) (v : AddChar (F p) ℂ)
    {x : AddChar Γ ℂ} (hx : x ∈ chargeShadow F π T p) :
    x + v.compAddMonoidHom (π p) ∈ chargeShadow F π T p := by
  obtain ⟨⟨d,w⟩,hd,rfl⟩ := mem_image.mp hx
  refine mem_image.mpr ⟨(d,w+v),mem_product.mpr ⟨(mem_product.mp hd).1,mem_univ _⟩,?_⟩
  change d + (w+v).compAddMonoidHom (π p) =
    d + w.compAddMonoidHom (π p) + v.compAddMonoidHom (π p)
  rw [add_assoc]
  rfl

def chargedMask (T : ℝ) (f : AddChar Γ ℂ → ℝ) (p : P) (x : AddChar Γ ℂ) :=
  maskRamp (2 * peakSignal (chargeShadow F π T p) f x)

def chargedScreen (T S : ℝ) (f : AddChar Γ ℂ → ℝ) (x : AddChar Γ ℂ) :=
  maskRamp (4 * peakSignal (chargeBall F π (T+S)) f x)

lemma charged_fixed (T : ℝ) (f : AddChar Γ ℂ → ℝ) :
    FibreConstant F π (chargedMask F π T f) := by
  intro p x v
  unfold chargedMask
  congr 2
  apply le_antisymm
  · refine upper_le (upper_nonneg _ _) fun d hd => ?_
    have hm := chargeShadow_stable F π T p (-v) hd
    apply le_trans _ (upper_ge (fun z => f (x-z)) hm)
    rw [show (-v).compAddMonoidHom (π p) = -(v.compAddMonoidHom (π p)) by
      ext a
      simp only [AddChar.compAddMonoidHom_apply,AddChar.neg_apply,map_neg]]
    exact le_of_eq (congrArg f (by abel))
  refine upper_le (upper_nonneg _ _) fun d hd => ?_
  apply le_trans _ (upper_ge (fun z => f (x + v.compAddMonoidHom (π p) - z))
    (chargeShadow_stable F π T p v hd))
  exact le_of_eq (congrArg f (by abel))

lemma charged_covers (T : ℝ) (f : AddChar Γ ℂ → ℝ) :
    ChargeWindow F π (fun x => 1 ≤ f x) (chargedMask F π T f) T := by
  intro p x hx d hd
  exact ramp_eq_one (by linarith only [hx.trans (peak_at f x (chargeShadow_small F π T p hd))])

set_option maxHeartbeats 800000 in
lemma charged_agree (T : ℝ) {S : ℝ} (hu : ∀ p, charge F p ≤ S) (f : AddChar Γ ℂ → ℝ) (p : P) (x : AddChar Γ ℂ)
    (h : chargedMask F π T f p x ≠ 0) : chargedScreen F π T S f x = 1 := by
  have he := ramp_support h
  have ht : peakSignal (chargeShadow F π T p) f x ≤ peakSignal (chargeBall F π (T+S)) f x :=
    upper_le (upper_nonneg _ _) fun d hd => upper_ge _ (chargeShadow_large F π T hu p hd)
  have hh (a b : ℝ) (h1 : 1 < 2*a) (h2 : a ≤ b) : 2 ≤ 4*b := by linarith
  exact ramp_eq_one (hh _ _ he ht)

theorem charged_control (T S : ℝ) (f : AddChar Γ ℂ → ℝ) {r : ℝ} (hr : 0 ≤ r)
    (l : ℝ) (δ : ι → AddChar Γ ℂ) {L : ℝ} (hl : 0 ≤ L)
    (hf : ∀ i x, |f x - f (x + δ i)| ≤ L) :
    ShiftControl (fun x => rampDiag f r x - l) (chargedScreen F π T S f) (chargedMask F π T f)
      δ (2*r*L) (4*L) (4*L) := by
  refine ⟨by positivity,by positivity,?_,?_,?_⟩
  · intro i x
    rw [rampDiag,rampDiag,sub_sub_sub_cancel_right,sub_sub_sub_cancel_left,
      ← mul_sub,abs_mul,abs_of_nonneg hr]
    apply (mul_le_mul_of_nonneg_left (ramp_sq_lip _ _) hr).trans
    rw [abs_sub_comm,mul_left_comm,← mul_assoc]
    exact mul_le_mul_of_nonneg_left (hf i x) (by positivity)
  · intro i p x
    apply (ramp_sq_lip _ _).trans
    rw [← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),← mul_assoc]
    exact (mul_le_mul_of_nonneg_left (peak_step _ f _ hl (hf i) x) (by norm_num :
      (0:ℝ) ≤ 2*2)).trans_eq (by ring)
  intro i x
  apply (ramp_lip _ _).trans
  rw [← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]
  exact mul_le_mul_of_nonneg_left (peak_step _ f _ hl (hf i) x) (by norm_num)

variable [∀ p, Nontrivial (F p)]

section Rare
variable [Fintype Γ]

set_option maxHeartbeats 700000 in
theorem charged_rare (T R₁ : ℝ) (f : AddChar Γ ℂ → ℝ) {u μ : ℝ}
    (hf : chance (fun x => 1/4 ≤ f x) ≤ u) (hu : 0 ≤ u)
    (hm : exp (2*(T+R₁) + sieveB F) * u ≤ μ) :
    ∃ S : Finset (AddChar Γ ℂ), (∀ x ∉ S, chargedScreen F π T R₁ f x = 0) ∧
      (S.card:ℝ) ≤ μ * Fintype.card Γ := by
  let E (x) := chargedScreen F π T R₁ f x ≠ 0
  let s := chargeBall F π (T+R₁)
  have hs : (s.card:ℝ) ≤ exp (2*(T+R₁) + sieveB F) := by
    exact chargeBall_size F π _
  have hh (x) (h : E x) : ∃ d ∈ s, 1/4 ≤ f (x-d) := by
    have he : 1 < 4 * peakSignal s f x := ramp_support h
    have hp : 0 < peakSignal s f x := by linarith
    obtain ⟨d,hd,heq⟩ := upper_some hp
    refine ⟨d,hd,?_⟩
    rw [← heq]
    unfold peakSignal at he
    linarith
  have hc := chance_cover E s (fun d x => 1/4 ≤ f (x-d)) hh
    (fun d _ => (chance_shift (fun x => 1/4 ≤ f x) d).trans_le hf)
  have hu' (A : AddChar Γ ℂ → Prop) (hv : chance A ≤ μ) :
      ∃ S : Finset (AddChar Γ ℂ), (∀ x ∉ S, ¬ A x) ∧ (S.card:ℝ) ≤ μ * Fintype.card Γ := by
    refine ⟨univ.filter A,fun x hx ha => hx (mem_filter.mpr ⟨mem_univ _,ha⟩),?_⟩
    rw [chance_set A]
    exact mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg _)
  obtain ⟨S,hS,hS'⟩ := hu' E (hc.trans ((mul_le_mul_of_nonneg_right hs hu).trans hm))
  exact ⟨S,fun x hx => not_ne_iff.mp (hS _ hx),hS'⟩
end Rare


variable {A R₀ R₁ W e ε t D : ℝ} {H k : ℕ} {f : AddChar Γ ℂ → ℝ}

set_option maxHeartbeats 900000 in
lemma charged_setup {T : ℝ} (hT : 0 < T) (hT' : 4 * (∑ p, sieveW F p * charge F p) ≤ T)
    (hsize : 4 * sieveB F ≤ k + 1) (hu : ∀ p, charge F p ≤ R₁)
    (u : SectorConditions (sieveB F) W e H k)
    (v : GramConditions (sieveB F) (penaltyRate F k) A R₀ R₁ ε t D H)
    (hl : ∀ p, R₀ ≤ charge F p) (hw : ∀ p, sieveW F p ≤ W)
    (hf : ∀ β, SectorEstimate F π (fun x => 1 ≤ f x) β H k e)
    {l : ℝ} (hs : l ≤ 0) :
    RowSetup F π (chargeSet F A) (fun x => rampDiag f (gainRate F) x - l)
      (penaltyRate F k) (chargedMask F π T f) (chargedScreen F π T R₁ f) (gramBias F) H ε t D := by
  have hA := v.scale
  refine ⟨(mem_chargeSet F _ _).mpr (by simp [bill]; linarith),?_,
    charge_limit F v.rank (fun p => v.start.trans (hl p)),(penaltyRate_pos F u.positive k).le,
    charged_fixed F π T f,(fun _ _ => ramp_bound _),charged_agree F π T hu f,(fun _ => ramp_bound _),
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
  have h := row_lower_charged F π hT hT' β (fun x => 1 ≤ f x) (fun x => maskRamp (f x))
    (chargedMask F π T f) u.positive u.weight hw (fun _ => ramp_bound _)
    (fun _ hx => (ramp_support hx).le) (charged_covers F π T f) (charged_fixed F π T f)
    (hf β) u.order u.nonneg u.unit u.small hsize u.rare hs
  have hd : profile F π (fun x => rampDiag f (gainRate F) x - l) β =
      rowSymbol F π β (fun x => maskRamp (f x)) l (gainRate F) := by
    funext y
    rw [profile,rampDiag,rowSymbol,sub_right_comm]
  rw [hd]
  exact h

section Grid
variable {n : ℕ} [NeZero n] [Fintype (GridGroup n)]
    (γ : ∀ p, GridGroup n →+ F p)
    {g : AddChar (GridGroup n) ℂ → ℝ}

set_option maxHeartbeats 1100000 in
theorem charged_ramp_certificate {T : ℝ} (hT : 0 < T)
    (hT' : 4 * (∑ p, sieveW F p * charge F p) ≤ T) (hk : 4 * sieveB F ≤ k + 1)
    (u : SectorConditions (sieveB F) W e H k)
    (v : GramConditions (sieveB F) (penaltyRate F k) A R₀ R₁ ε t D H)
    (hl : ∀ p, R₀ ≤ charge F p) (hu : ∀ p, charge F p ≤ R₁)
    (hw : ∀ p, sieveW F p ≤ W)
    (hf : ∀ β, SectorEstimate F γ (fun x => 1 ≤ g x) β H k e)
    (J : P → Ideal O) (hcop : ∀ p q, p ≠ q → IsCoprime (J p) (J q))
    (hsize : ∀ p, 2 ≤ (J p).absNorm)
    (hπ : ∀ p y, γ p (gridMap n y) = 0 → y ∈ J p)
    {R : ℝ} (hr : 0 < R) {N : ℕ} (hn : (CMGold.geoConst K * R)^8 ≤ (2:ℝ)^N)
    {L : ℝ} (hL : 0 ≤ L) (hd : ∀ i x, |g x - g (x+gridStep n i)| ≤ L / n)
    {μ ν : ℝ} (hμ : 0 ≤ μ) (hν : 0 ≤ ν)
    (hrare : chance (fun x => 1/4 ≤ g x) ≤ ν)
    (hsh : exp (2*(T+R₁) + sieveB F) * ν ≤ μ)
    (ht : 2*(lowPrice (penaltyRate F k) R₀ N + grossPrice F (penaltyRate F k) R₁ * μ) +
      holePrice F (penaltyRate F k) R₀ ≤ t^3/4/2)
    (hv : 2 * grossPrice F (penaltyRate F k) R₁ / R^2 *
      variationCost P (CMGold.Idx K) (penaltyRate F k) (2*gainRate F*L) (4*L) (4*L) ≤
        t^3/4/2 * exp (-(3.6*A + sieveB F))) {l : ℝ} (hs : l ≤ 0) :
    ∃ U, RowCertificate F γ (chargeSet F (A+R₁)) (fun x => rampDiag g (gainRate F) x - l)
      (penaltyRate F k) (chargedMask F γ T g) (exp (-0.1*A)^2) U := by
  have he : exp (-0.1*A)^2 = exp (-0.2*A) := by rw [sq,← exp_add]; congr 1; ring
  rw [he]
  have h₁ := charged_setup F γ hT hT' hk hu u v hl hw hf hs
  have h₂ := charged_control F γ T R₁ g (gainRate_pos F).le l (gridStep n)
    (div_nonneg hL (Nat.cast_nonneg _)) hd
  have h₃ := grid_dispersion F γ J hcop hsize hπ hr hn (penaltyRate F k) hl hu hμ
    (charged_rare F γ T R₁ g hrare hν hsh) ht
  apply charged_certificate F γ v.scale v.room v.nonneg v.size hu v.coeff h₁ h₂ h₃
  rw [price_scale (by exact_mod_cast NeZero.pos n : 0 < (n:ℝ))]
  exact hv
end Grid

end
end Fifteen
end

-- ChargePrimes
section
open NumberField CMGold Finset Filter Real
open scoped Classical
namespace Fifteen
noncomputable section
namespace Aux

def chargeLog (I : Ideal O) := log (I.absNorm:ℝ) * (1 / (I.absNorm:ℝ))

lemma chargeLog_nonneg (I : Ideal O) : 0 ≤ chargeLog I := by
  by_cases h : I.absNorm = 0
  · simp [chargeLog,h]
  exact mul_nonneg (log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h)) (by positivity)

def BandAverage (C R : ℝ) := ∀ r, R ≤ r → ∀ s, r ≤ s →
  |bandSum r s - log (s/r)| ≤ C

variable {C R S : ℝ}

lemma BandAverage.short (a : BandAverage C R) (hr : 0 < R) {r s : ℝ}
    (hr₀ : R ≤ r) (hr₁ : r ≤ s) (hr₂ : s ≤ 2*r) :
    ∑ I ∈ oneDegreeBand K r s, chargeLog I ≤ (C+1) * s := by
  have hp := hr.trans_le hr₀
  have hs := hp.trans_le hr₁
  have hb : bandSum r s ≤ C+1 := by
    have hd := log_le_sub_one_of_pos (div_pos hs hp)
    have he := (abs_le.mp (a _ hr₀ _ hr₁)).2
    linarith only [he,hd,(div_le_iff₀ hp).mpr hr₂]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hb hs.le)
  rw [bandSum, sum_mul]
  refine sum_le_sum fun I hi => ?_
  obtain ⟨hI,_,hu⟩ := (mem_oneDegreeBand K).mp hi
  rw [chargeLog,mul_comm]
  exact mul_le_mul_of_nonneg_left
    ((log_le_iff_le_exp (by exact_mod_cast hI.pos : (0:ℝ) < I.absNorm)).mpr hu)
    (by positivity)

theorem BandAverage.logarithmic (a : BandAverage C R) (hC : 0 ≤ C)
    (hr : 0 < R) (hs : R ≤ S) :
    ∑ I ∈ oneDegreeBand K R S, chargeLog I ≤ 2*(C+1)*S := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (S/R) (by norm_num : (1:ℝ) < 2)
  have hd := (div_lt_iff₀ hr).mp hn
  clear hn
  induction n generalizing S with
  | zero => rw [pow_zero,one_mul] at hd; exact False.elim ((not_lt.mpr hs) hd)
  | succ n ih =>
    rcases le_or_gt S (2*R) with h | h
    · exact (a.short hr le_rfl hs h).trans
        (mul_le_mul_of_nonneg_right (by linarith) (hr.trans_le hs).le)
    have hmid : R ≤ S/2 := by linarith
    have hmid' : S/2 ≤ S := by linarith
    have hu : oneDegreeBand K R S ⊆ oneDegreeBand K R (S/2) ∪ oneDegreeBand K (S/2) S := by
      intro I hi
      obtain ⟨hp,h₁,h₂⟩ := (mem_oneDegreeBand K).mp hi
      rcases le_or_gt (I.absNorm:ℝ) (exp (S/2)) with hl|hl
      · exact mem_union_left _ ((mem_oneDegreeBand K).mpr ⟨hp,h₁,hl⟩)
      exact mem_union_right _ ((mem_oneDegreeBand K).mpr ⟨hp,hl,h₂⟩)
    rw [pow_succ] at hd
    have hl := ih hmid (by linarith only [hd])
    have hh := a.short hr hmid hmid' (by linarith)
    have hi : (∑ I ∈ oneDegreeBand K R (S/2) ∪ oneDegreeBand K (S/2) S, chargeLog I) +
        (∑ I ∈ oneDegreeBand K R (S/2) ∩ oneDegreeBand K (S/2) S, chargeLog I) =
        (∑ I ∈ oneDegreeBand K R (S/2), chargeLog I) +
        (∑ I ∈ oneDegreeBand K (S/2) S, chargeLog I) := sum_union_inter
    have hx := sum_nonneg (s := oneDegreeBand K R (S/2) ∩ oneDegreeBand K (S/2) S)
      fun I _ => chargeLog_nonneg I
    refine (sum_le_sum_of_subset_of_nonneg hu (fun I _ _ => chargeLog_nonneg I)).trans ?_
    linarith only [hl,hh,hi,hx]

theorem BandAverage.bill [∀ p : Index R S, Fintype (residue p)]
    (a : BandAverage C R) (hC : 0 ≤ C) (hr : 0 < R) (hs : R ≤ S) :
    4 * (∑ p : Index R S, sieveW residue p * charge residue p) ≤ 16*(C+1)*S := by
  have hd := a.logarithmic hC hr hs
  rw [← sum_attach] at hd
  have h : (∑ p : Index R S, sieveW residue p * charge residue p) ≤
      2 * ∑ p : Index R S, chargeLog (ideal p) := by
    rw [mul_sum]
    refine sum_le_sum fun p _ => ?_
    apply (mul_le_mul_of_nonneg_right (weight_range p).2 (charge_nonneg _ p)).trans_eq
    rw [charge,card,chargeLog]
    ring
  change (∑ p : Index R S, chargeLog (ideal p)) ≤ 2*(C+1)*S at hd
  linarith only [h,hd]

theorem band_average_top :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ t in atTop, BandAverage C (highStart t) := by
  obtain ⟨C,hC,h⟩ := mertens_oneDegreeBand K
  obtain ⟨R,hR⟩ := eventually_atTop.mp h
  refine ⟨C+1,by linarith,?_⟩
  filter_upwards [highStart_top.eventually (eventually_ge_atTop R)] with t ht r hr s hs
  exact (hR _ (ht.trans hr) _ hs).trans (le_add_of_nonneg_right zero_le_one)

end Aux
end
end Fifteen
end

-- SignalPrice
section
open scoped Classical
open Finset Real Filter
namespace Fifteen
noncomputable section
namespace Aux

def lowCost (L : ℝ) (k : ℕ) := 2000000*k*L^2
def topCost (L : ℝ) (k : ℕ) := 20000*(sampleOrder L k:ℝ)*L^2
def Paid (L τ : ℝ) (k : ℕ) := 10000000*k*log L*L^2 ≤ τ^2

variable {L b R S τ : ℝ} {J k : ℕ} (s : Region L b R S k)
include s

lemma Region.low_paid (h : Paid L τ k) : lowCost L k ^ 2 * log L ≤ τ^4 := by
  have hl := s.logs
  have ht : 0 < log L := by linarith
  have hc : 0 ≤ lowCost L k := by unfold lowCost; positivity
  have he : lowCost L k * log L ≤ τ^2 := by
    apply le_trans _ h
    unfold lowCost
    linarith only [mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) k) ht.le) (sq_nonneg L)]
  apply le_trans _ ((pow_le_pow_left₀ (mul_nonneg hc ht.le) he 2).trans_eq
    (show (τ^2)^2 = τ^4 by ring))
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (le_self_pow₀ hl (by decide)) (sq_nonneg _)

lemma Region.top_paid (h : Paid L τ k) : 2 * topCost L k ≤ τ^2 := by
  have ht := mul_le_mul_of_nonneg_right s.sample_hi (sq_nonneg L)
  have hl := mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (zero_le_one.trans s.logs))
    (sq_nonneg L)
  apply le_trans _ h
  unfold topCost
  linarith only [ht,hl]

lemma Region.units (hj : (J:ℝ) ≤ 16*L^2) : (J:ℝ) ≤ L^3 := by
  exact hj.trans ((mul_le_mul_of_nonneg_right (show (16:ℝ) ≤ L by linarith only [s.big])
    (sq_nonneg L)).trans_eq (by ring))

set_option maxHeartbeats 500000 in
theorem Region.scale (hj : (J:ℝ) ≤ 16*L^2) (hρ : L ≤ log L * sqrt J)
    (hp : 0 < τ) (h : Paid L τ k) (i : ℕ) (hi : i ≤ feeRank L) :
    SectorScale L (log L) b (angleGap R) (sqrt J) (lowCost L k) (topCost L k)
      τ k J i (angleOrder L) (sampleOrder L k) (feeRank L + 1) := by
  have hm := (Nat.cast_le.mpr hi : (i:ℝ) ≤ feeRank L).trans s.level.rank
  have ht := s.positive
  have hb := s.many
  have hl := s.large
  have hlog : 0 < log L := by linarith
  refine ⟨by linarith,by linarith only [s.big],s.room,(exp_log ht).symm.le,s.index,
    by linarith,s.few,?_,hm,?_,?_,?_,hm.trans hρ,(exp_pos _).le,s.mass_decay (s.units hj) hi,hp,
    ?_,s.low_paid h,by unfold topCost; positivity,s.top_paid h⟩
  · exact (mul_le_mul s.few s.angles (Nat.cast_nonneg _) hlog.le).trans_eq (by ring)
  · push_cast
    linarith only [s.level.rank,s.big]
  · exact le_trans (by linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) hlog.le])
      s.sample_lo
  · exact pos_of_mul_pos_right (ht.trans_le hρ) hlog.le
  unfold lowCost
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num)
    s.kpos) (one_le_pow₀ s.level.one)

omit s in
lemma low_price_paid (hj : (J:ℝ) ≤ 16*L^2) :
    8 * (48 * ((2*(100*k):ℕ):ℝ) * (L^2 + J)) ≤ lowCost L k := by
  unfold lowCost
  push_cast
  linarith only [mul_le_mul_of_nonneg_left hj (Nat.cast_nonneg (α := ℝ) k),
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (sq_nonneg L)]

omit s in
lemma top_price_paid (hj : (J:ℝ) ≤ 16*L^2) :
    8 * (48 * ((2*sampleOrder L k:ℕ):ℝ) * (L^2 + 3*J/2)) ≤ topCost L k := by
  unfold topCost
  push_cast
  have hp := Nat.cast_nonneg (α := ℝ) (sampleOrder L k)
  linarith only [mul_le_mul_of_nonneg_left hj hp,mul_nonneg hp (sq_nonneg L)]

omit s in
theorem compatible_grid {n : ℕ} (hn : 0 < n) (R S : ℝ) {D : Set O}
    (hD : D.Finite) : ∃ N : ℕ, n ≤ N ∧ principalGrid N ≤ principalGrid n ∧
      (∀ p : Index R S, principalGrid N ≤ ideal p) ∧ Finite (GridGroup N) ∧
      Set.InjOn (gridMap N) D := by
  let Q := ∏ p : Index R S, ideal p
  let I := principalGrid n * Q
  have hI : 0 < I.absNorm := by
    rw [show I = principalGrid n * Q from rfl,map_mul,principal_grid_norm]
    exact Nat.mul_pos (pow_pos hn _) (CMGold.absNorm_pos
      (prod_ne_zero_iff.mpr fun p _ => (prime p).ne_zero))
  obtain ⟨B,hB⟩ := ((hD.prod hD).image (fun x => CMGold.ht (x.1-x.2))).bddAbove
  obtain ⟨N,hN,_,hi,hf⟩ := principal_grid_choose I hI
    (le_max_of_le_left (Nat.cast_nonneg n) : (0:ℝ) ≤ max (n:ℝ) B)
  refine ⟨N,Nat.cast_le.mp ((le_max_left _ B).trans hN.le),hi.trans Ideal.mul_le_left,
    ?_,hf,?_⟩
  · intro p
    apply (hi.trans Ideal.mul_le_right).trans
    unfold Q
    rw [← prod_erase_mul _ _ (mem_univ p)]
    exact Ideal.mul_le_right
  intro x hx y hy he
  have h : CMGold.ht (x-y) ≤ B := hB ⟨(x,y),⟨hx,hy⟩,rfl⟩
  exact gridMap_eq_of_ht ((le_max_of_le_right h).trans_lt hN) he

end Aux
end
end Fifteen
end
