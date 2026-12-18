import Conjectures.Goldbach.AgocHighdegZzetaSevenAllspaceUniversalConjecture.Part014
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Conjectures.Goldbach.AgocHighdegZzetaSevenAllspaceUniversalConjecture.Part001
import Conjectures.Goldbach.AgocHighdegZzetaSevenAllspaceUniversalConjecture.Part005
import Conjectures.Goldbach.AgocHighdegZzetaSevenAllspaceUniversalConjecture.Part006

-- ChargeRamp
section
open scoped Classical
open Finset
open Real (exp exp_pos exp_add exp_le_exp exp_neg)

namespace Seven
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
    {R : ℝ} (hr : 0 < R) {N : ℕ} (hn : (CMGold.geoConst K * R)^6 ≤ (2:ℝ)^N)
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
end Seven
end

-- ChargePrimes
section
open NumberField CMGold Finset Filter Real
open scoped Classical
namespace Seven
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
end Seven
end

-- SignalPrice
section
open scoped Classical
open Finset Real Filter
namespace Seven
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
end Seven
end

-- RealTransfer
section
open scoped InnerProductSpace ComplexConjugate BigOperators
open Finset
namespace Seven
noncomputable section

/-- A real mesh, counted from zero towards the left. -/
def realMesh (r Δ : ℝ) := range (⌊r / Δ⌋₊ + 1)
def realNode (Δ : ℝ) (j : ℕ) := -((j:ℝ) * Δ)

lemma realNode_mem {r Δ : ℝ} (hr : 0 ≤ r) (hΔ : 0 < Δ) {j : ℕ}
    (hj : j ∈ realMesh r Δ) : realNode Δ j ∈ Set.Icc (-r) 0 := by
  have hh : (j:ℝ) ≤ r / Δ := (Nat.cast_le.mpr
    (Nat.le_of_lt_succ (mem_range.mp hj))).trans (Nat.floor_le (div_nonneg hr hΔ.le))
  exact ⟨neg_le_neg ((le_div_iff₀ hΔ).mp hh), neg_nonpos.mpr (by positivity)⟩

lemma realMesh_near {r Δ μ : ℝ} (hΔ : 0 < Δ) (hm : -r ≤ μ) (hm' : μ < 0) :
    ∃ j ∈ realMesh r Δ, |μ - realNode Δ j| ≤ Δ := by
  let j := ⌊-μ/Δ⌋₊
  have h₀ : 0 ≤ -μ/Δ := div_nonneg (neg_nonneg.mpr hm'.le) hΔ.le
  have h₁ : (j:ℝ) * Δ ≤ -μ := (le_div_iff₀ hΔ).mp (Nat.floor_le h₀)
  have h₂ : -μ < (j + 1 : ℝ) * Δ := (div_lt_iff₀ hΔ).mp (Nat.lt_floor_add_one _)
  refine ⟨j,mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono
    (div_le_div_of_nonneg_right (by linarith : -μ ≤ r) hΔ.le))), ?_⟩
  rw [realNode, abs_le]
  constructor <;> linarith

section Scalar

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {A : E →ₗ[ℂ] E}

lemma realTransfer_eigen {b : E} {μ : ℝ} (hA : A.IsSymmetric)
    (hb : A b = (μ:ℂ) • b) (v : E) :
    ⟪b,A v⟫_ℂ = μ * ⟪b,v⟫_ℂ := by
  rw [← hA b v, hb, inner_smul_left, Complex.conj_ofReal]

lemma realTransfer_component {b : E} {μ : ℝ} (hA : A.IsSymmetric)
    (hb : A b = (μ:ℂ) • b) (v : E) :
    (⟪v,b⟫_ℂ * ⟪b,A v⟫_ℂ).re = μ * ‖⟪b,v⟫_ℂ‖^2 := by
  rw [realTransfer_eigen hA hb, mul_left_comm, ← inner_conj_symm v b, mul_comm (conj _),
    Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.re_ofReal_mul, Complex.ofReal_re]

lemma realTransfer_floor {b : E} {μ r : ℝ}
    (hb : A b = (μ:ℂ) • b) (hb' : ‖b‖ = 1)
    (hA : ∀ v, -r * ‖v‖^2 ≤ (⟪v,A v⟫_ℂ).re) : -r ≤ μ := by
  have h := hA b
  have he : (⟪b,b⟫_ℂ).re = ‖b‖^2 := (norm_sq_eq_re_inner (𝕜:=ℂ) b).symm
  rw [hb, inner_smul_right, Complex.re_ofReal_mul, he, hb'] at h
  simpa using h

lemma realTransfer_column {b v u e : E} {μ r Δ : ℝ} (hA : A.IsSymmetric)
    (hb : A b = (μ:ℂ) • b) (hnear : |μ-r| ≤ Δ)
    (he : A u - (r:ℂ) • u = v + e) :
    ‖⟪b,v⟫_ℂ‖^2 ≤ 2 * (Δ^2 * ‖⟪b,u⟫_ℂ‖^2 + ‖⟪b,e⟫_ℂ‖^2) := by
  have h : ⟪b,v⟫_ℂ = ((μ-r:ℝ):ℂ) * ⟪b,u⟫_ℂ - ⟪b,e⟫_ℂ := by
    rw [eq_sub_iff_add_eq, ← inner_add_right, ← he, inner_sub_right, inner_smul_right,
      realTransfer_eigen hA hb, Complex.ofReal_sub, sub_mul]
  rw [h]
  apply le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  apply le_trans (pow_le_pow_left₀ (by positivity)
    (add_le_add (mul_le_mul_of_nonneg_right hnear (norm_nonneg _)) le_rfl) 2)
  nlinarith only [sq_nonneg (Δ * ‖⟪b,u⟫_ℂ‖ - ‖⟪b,e⟫_ℂ‖)]

lemma realTransfer_window (D : Finset ι) (v : ι → E) (a : ι → ℂ) (b : E) :
    ‖⟪b,∑ i ∈ D, a i • v i⟫_ℂ‖^2 ≤
      (∑ i ∈ D, ‖a i‖^2) * ∑ i ∈ D, ‖⟪b,v i⟫_ℂ‖^2 := by
  rw [inner_sum]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp only [inner_smul_right, norm_mul]
  exact sum_mul_sq_le_sq_mul_sq _ _ _

lemma realTransfer_scalar {b : E} {μ r Δ B : ℝ} (hA : A.IsSymmetric)
    (hb : A b = (μ:ℂ) • b) (hr : 0 ≤ r) (hm : -r ≤ μ) (hΔ : 0 < Δ)
    (D : Finset ι) (v : ι → E) (a : ι → ℂ) {f : E} (hf : f = ∑ i ∈ D, a i • v i)
    (ha : (∑ i ∈ D, ‖a i‖^2) ≤ B) (u e : ℝ → ι → E)
    (he : ∀ l ∈ Set.Icc (-r) 0, ∀ i ∈ D, A (u l i) - (l:ℂ) • u l i = v i + e l i) :
    -(⟪f,b⟫_ℂ * ⟪b,A f⟫_ℂ).re ≤ (2*r*B) * ∑ j ∈ realMesh r Δ, ∑ i ∈ D,
      (Δ^2 * ‖⟪b,u (realNode Δ j) i⟫_ℂ‖^2 + ‖⟪b,e (realNode Δ j) i⟫_ℂ‖^2) := by
  have hB : 0 ≤ B := le_trans (sum_nonneg fun _ _ => sq_nonneg _) ha
  rw [realTransfer_component hA hb, ← neg_mul]
  by_cases hμ : μ < 0
  case neg =>
    refine le_trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (not_lt.mp hμ))
      (sq_nonneg _)) ?_
    positivity
  obtain ⟨j,hj,hnear⟩ := realMesh_near hΔ hm hμ
  have h := realTransfer_window D v a b
  rw [← hf] at h
  refine (mul_le_mul (neg_le.mp hm) h (sq_nonneg _) hr).trans ?_
  let Z (k : ℕ) (i : ι) := Δ^2 * ‖⟪b,u (realNode Δ k) i⟫_ℂ‖^2 +
    ‖⟪b,e (realNode Δ k) i⟫_ℂ‖^2
  have hs : (∑ i ∈ D, ‖⟪b,v i⟫_ℂ‖^2) ≤ 2 * ∑ k ∈ realMesh r Δ, ∑ i ∈ D, Z k i := by
    refine (sum_le_sum (fun i hi => realTransfer_column hA hb hnear
      (he _ (realNode_mem hr hΔ hj) i hi))).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (single_le_sum (f := fun k => ∑ i ∈ D, Z k i)
      (fun _ _ => by unfold Z; positivity) hj) zero_le_two
  exact (mul_le_mul_of_nonneg_left (mul_le_mul ha hs (by positivity) hB) hr).trans_eq
    (by unfold Z; ring)

end Scalar

section Average

variable {ι X E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E]

/-- Each negative eigenvalue is tested at a mesh point within Δ of it.
All columns at a given mesh point are then bounded by Parseval once. -/
theorem realTransfer_pointwise {A : E →ₗ[ℂ] E} (hA : A.IsSymmetric)
    {r Δ B : ℝ} (hr : 0 ≤ r) (hΔ : 0 < Δ) (hlo : ∀ y, -r * ‖y‖^2 ≤ (⟪y,A y⟫_ℂ).re)
    (D : Finset ι) (v : ι → E) (a : ι → ℂ) {f : E} (hf : f = ∑ i ∈ D, a i • v i)
    (ha : (∑ i ∈ D, ‖a i‖^2) ≤ B) (u e : ℝ → ι → E)
    (he : ∀ l ∈ Set.Icc (-r) 0, ∀ i ∈ D, A (u l i) - (l:ℂ) • u l i = v i + e l i) :
    -(⟪f,A f⟫_ℂ).re ≤ (2*r*B) * ∑ j ∈ realMesh r Δ, ∑ i ∈ D,
      (Δ^2 * ‖u (realNode Δ j) i‖^2 + ‖e (realNode Δ j) i‖^2) := by
  let b := hA.eigenvectorBasis rfl
  have h (k) := realTransfer_scalar hA (hA.apply_eigenvectorBasis rfl k) hr
    (realTransfer_floor (hA.apply_eigenvectorBasis rfl k) (b.orthonormal.norm_eq_one k) hlo)
    hΔ D v a hf ha u e he
  rw [← b.sum_inner_mul_inner f (A f),Complex.re_sum,← sum_neg_distrib]
  refine (sum_le_sum (fun k _ => h k)).trans_eq ?_
  rw [← mul_sum,sum_comm]
  apply congrArg ((2*r*B) * ·)
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_add_distrib,← mul_sum,OrthonormalBasis.sum_sq_norm_inner_right,
    OrthonormalBasis.sum_sq_norm_inner_right]

/-- The columns have fixed weighted second moments. The coefficients
of the test vector may be chosen separately at every center. -/
theorem realTransfer_average (S : Finset X) (w : X → ℝ) (hw : ∀ x ∈ S, 0 ≤ w x)
    (A : X → E →ₗ[ℂ] E) (hA : ∀ x ∈ S, (A x).IsSymmetric)
    {r Δ B U V : ℝ} (hr : 0 ≤ r) (hΔ : 0 < Δ) (hB : 0 ≤ B)
    (hlo : ∀ x ∈ S, ∀ y, -r * ‖y‖^2 ≤ (⟪y,A x y⟫_ℂ).re)
    (D : Finset ι) (v : ι → E) (a : X → ι → ℂ) (f : X → E)
    (hf : ∀ x ∈ S, f x = ∑ i ∈ D, a x i • v i)
    (ha : ∀ x ∈ S, (∑ i ∈ D, ‖a x i‖^2) ≤ B) (u e : X → ℝ → ι → E)
    (he : ∀ x ∈ S, ∀ l ∈ Set.Icc (-r) 0, ∀ i ∈ D,
      A x (u x l i) - (l:ℂ) • u x l i = v i + e x l i)
    (hU : ∀ l ∈ Set.Icc (-r) 0, ∀ i ∈ D, ∑ x ∈ S, w x * ‖u x l i‖^2 ≤ U)
    (hV : ∀ l ∈ Set.Icc (-r) 0, ∀ i ∈ D, ∑ x ∈ S, w x * ‖e x l i‖^2 ≤ V) :
    -(2*r*B * D.card * (⌊r/Δ⌋₊ + 1 : ℝ) * (Δ^2 * U + V)) ≤
      ∑ x ∈ S, w x * (⟪f x,A x (f x)⟫_ℂ).re := by
  let c (x : X) (j : ℕ) (i : ι) := Δ^2 * ‖u x (realNode Δ j) i‖^2 + ‖e x (realNode Δ j) i‖^2
  have haux (j) (hj : j ∈ realMesh r Δ) (i) (hi : i ∈ D) :
      (∑ x ∈ S, w x * c x j i) ≤ Δ^2 * U + V := by
    have hl := realNode_mem hr hΔ hj
    simp only [c, mul_add, mul_left_comm (w _) (Δ^2), sum_add_distrib, ← mul_sum]
    exact add_le_add (mul_le_mul_of_nonneg_left (hU _ hl i hi) (sq_nonneg _)) (hV _ hl i hi)
  rw [neg_le, ← sum_neg_distrib]
  have h (x) (hx : x ∈ S) :
      -(w x * (⟪f x, A x (f x)⟫_ℂ).re) ≤
      2*r*B * ∑ j ∈ realMesh r Δ, ∑ i ∈ D, w x * c x j i := by
    rw [← mul_neg]
    simp only [← mul_sum]
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (realTransfer_pointwise (hA x hx) hr hΔ (hlo x hx)
      D v (a x) (hf x hx) (ha x hx) (u x) (e x) (he x hx)) (hw x hx)
  refine (sum_le_sum h).trans ?_
  rw [← mul_sum, sum_comm]
  have hZ (j) (hj : j ∈ realMesh r Δ) :
      (∑ x ∈ S, ∑ i ∈ D, w x * c x j i) ≤ ∑ _i ∈ D, (Δ^2 * U + V) := by
    rw [sum_comm]
    exact sum_le_sum (haux j hj)
  apply (mul_le_mul_of_nonneg_left (sum_le_sum hZ) (by positivity : 0 ≤ 2*r*B)).trans_eq
  simp only [sum_const,nsmul_eq_mul,realMesh,card_range,Nat.cast_add,Nat.cast_one]
  ring

end Average


lemma realTransfer_small {r B X Δ U V : ℝ} (hr : 0 ≤ r) (hB : 0 ≤ B)
    (hX : 0 ≤ X) (hΔ : 0 < Δ) (hΔ' : Δ ≤ 1) (hU : 0 ≤ U) (hV : 0 ≤ V) :
    2*r*B*X * (⌊r/Δ⌋₊ + 1 : ℝ) * (Δ^2 * U + Δ^2 * V) ≤
      2*r*B*X * (r+1) * Δ * (U + V) := by
  have h : (⌊r/Δ⌋₊ + 1 : ℝ) * Δ ≤ r + 1 := by
    rw [add_mul,one_mul]
    exact add_le_add ((le_div_iff₀ hΔ).mp (Nat.floor_le (div_nonneg hr hΔ.le))) hΔ'
  calc
    _ = 2*r*B*X * ((⌊r/Δ⌋₊ + 1 : ℝ) * Δ) * Δ * (U + V) := by ring
    _ ≤ _ := by gcongr

end
end Seven
end

-- RealColumns
section
open Finset
open scoped Classical InnerProductSpace ComplexConjugate BigOperators
namespace Seven
noncomputable section

abbrev FourierSpace (Γ : Type*) [AddCommGroup Γ] := EuclideanSpace ℂ (AddChar Γ ℂ)

variable {Γ : Type*} [AddCommGroup Γ] [Fintype Γ]

def fourierPoint (v : Γ) : FourierSpace Γ :=
  WithLp.toLp 2 fun ξ => ξ v / (Real.sqrt (Fintype.card Γ) : ℂ)

lemma fourierPoint_apply (v : Γ) (ξ : AddChar Γ ℂ) :
    fourierPoint v ξ = ξ v / (Real.sqrt (Fintype.card Γ) : ℂ) := rfl

lemma fourierPoint_sq (v : Γ) (ξ : AddChar Γ ℂ) :
    ‖fourierPoint v ξ‖^2 = (Fintype.card Γ : ℝ)⁻¹ := by
  rw [fourierPoint_apply,norm_div,AddChar.norm_apply,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),one_div,inv_pow,Real.sq_sqrt (Nat.cast_nonneg _)]

lemma fourierPoint_inner [DecidableEq Γ] (v w : Γ) :
    ⟪fourierPoint v, fourierPoint w⟫_ℂ = if v = w then 1 else 0 := by
  have h (ξ : AddChar Γ ℂ) :
      ⟪fourierPoint v ξ, fourierPoint w ξ⟫_ℂ = ξ (w-v) / Fintype.card Γ := by
    rw [RCLike.inner_apply,fourierPoint_apply,fourierPoint_apply,map_div₀,Complex.conj_ofReal,
      div_mul_div_comm,← sq, ← Complex.ofReal_pow,Real.sq_sqrt (Nat.cast_nonneg _),
      Complex.ofReal_natCast,AddChar.map_sub_eq_div,div_eq_mul_inv (ξ w),AddChar.inv_apply_eq_conj]
  rw [PiLp.inner_apply,sum_congr rfl (fun ξ _ => h ξ), ← sum_div,
    ← AddChar.card_eq, ← Fintype.expect_eq_sum_div_card, AddChar.expect_apply_eq_ite]
  simp only [sub_eq_zero,eq_comm (a:=w)]

lemma fourierPoint_ortho : Orthonormal ℂ (fourierPoint (Γ:=Γ)) :=
  orthonormal_iff_ite.mpr fourierPoint_inner

def fourierBasis (Γ : Type*) [AddCommGroup Γ] [Fintype Γ] :
    OrthonormalBasis Γ ℂ (FourierSpace Γ) :=
  OrthonormalBasis.mk fourierPoint_ortho
    (fourierPoint_ortho.linearIndependent.span_eq_top_of_card_eq_finrank
      (by simp [FourierSpace])).ge

lemma fourierBasis_apply (i : Γ) : fourierBasis Γ i = fourierPoint i := by
  rw [fourierBasis,OrthonormalBasis.coe_mk]

omit [Fintype Γ] in
lemma fourierSum_apply {ι : Type*} (S : Finset ι) (x : ι → FourierSpace Γ) (ξ : AddChar Γ ℂ) :
    (∑ i ∈ S, x i) ξ = ∑ i ∈ S, x i ξ := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha,sum_insert ha,PiLp.add_apply,ih]

def fourierVector (f : Γ → ℂ) : FourierSpace Γ := ∑ i, f i • fourierPoint i

lemma fourierVector_apply (f : Γ → ℂ) (ξ : AddChar Γ ℂ) :
    fourierVector f ξ = fiberFourier f ξ / (Real.sqrt (Fintype.card Γ) : ℂ) := by
  rw [fourierVector,fourierSum_apply,fiberFourier,sum_div]
  refine sum_congr rfl fun i _ => ?_
  change f i * (ξ i / (Real.sqrt (Fintype.card Γ) : ℂ)) = _
  rw [mul_div_assoc]

lemma fourierVector_repr (f : FourierSpace Γ) :
    fourierVector (fun i => ⟪fourierPoint i, f⟫_ℂ) = f := by
  simpa only [fourierBasis_apply,fourierVector] using (fourierBasis Γ).sum_repr' f

lemma fourier_smul_right (x y : FourierSpace Γ) (r : ℂ) :
    ⟪x, r • y⟫_ℂ = r * ⟪x,y⟫_ℂ := inner_smul_right x y r

lemma fourier_smul_left (x y : FourierSpace Γ) (r : ℂ) :
    ⟪r • x,y⟫_ℂ = conj r * ⟪x,y⟫_ℂ := inner_smul_left x y r

lemma fourierVector_inner (f : Γ → ℂ) (i : Γ) :
    ⟪fourierPoint i, fourierVector f⟫_ℂ = f i := by
  rw [fourierVector,inner_sum]
  have h (j : Γ) : ⟪fourierPoint i, f j • fourierPoint j⟫_ℂ =
      f j * if i = j then 1 else 0 := by rw [fourier_smul_right,fourierPoint_inner]
  simp [h]

lemma fourierVector_norm (f : Γ → ℂ) :
    ‖fourierVector f‖^2 = ∑ i, ‖f i‖^2 := by
  rw [← (fourierBasis Γ).sum_sq_norm_inner_right (fourierVector f)]
  simp only [fourierBasis_apply,fourierVector_inner]

lemma fourierVector_window (f : Γ → ℂ) (D : Finset Γ) (hf : ∀ i, i ∉ D → f i = 0) :
    fourierVector f = ∑ i ∈ D, f i • fourierPoint i := by
  exact (sum_subset (subset_univ D) (fun i _ hi => by rw [hf i hi,zero_smul])).symm

variable {F : Type*} [AddCommGroup F] [Fintype F]

def realHit (π : Γ →+ F) (a : F) : FourierSpace Γ →ₗ[ℂ] FourierSpace Γ where
  toFun f := WithLp.toLp 2 fun ξ =>
    𝔼 χ : AddChar F ℂ, conj (χ a) * f (ξ + χ.compAddMonoidHom π)
  map_add' f g := by
    apply PiLp.ext
    intro ξ
    simp only [PiLp.add_apply,mul_add,expect_add_distrib]
  map_smul' z f := by
    apply PiLp.ext
    intro ξ
    simp only [PiLp.smul_apply,smul_eq_mul,RingHom.id_apply,
      mul_left_comm (conj _) z, ← mul_expect]

omit [Fintype Γ] in
lemma realHit_apply (π : Γ →+ F) (a : F) (f : FourierSpace Γ) (ξ : AddChar Γ ℂ) :
    realHit π a f ξ =
      𝔼 χ : AddChar F ℂ, conj (χ a) * f (ξ + χ.compAddMonoidHom π) := rfl

lemma realHit_point [DecidableEq F] (π : Γ →+ F) (a : F) (v : Γ) :
    realHit π a (fourierPoint v) = if π v = a then fourierPoint v else 0 := by
  apply PiLp.ext
  intro ξ
  have he (χ : AddChar F ℂ) :
      conj (χ a) * fourierPoint v (ξ + χ.compAddMonoidHom π) =
      χ (π v - a) * fourierPoint v ξ := by
    rw [fourierPoint_apply,fourierPoint_apply,AddChar.add_apply,AddChar.compAddMonoidHom_apply,
      AddChar.map_sub_eq_div,div_eq_mul_inv (χ (π v)),AddChar.inv_apply_eq_conj]
    ring
  rw [realHit_apply,expect_congr rfl (fun χ _ => he χ), ← expect_mul,AddChar.expect_apply_eq_ite]
  by_cases h : π v = a
  · simp [h]
  · rw [ite_eq_right h,ite_eq_right (sub_ne_zero.mpr h),zero_mul]
    rfl

lemma realHit_vector [DecidableEq F] (π : Γ →+ F) (a : F) (f : Γ → ℂ) :
    realHit π a (fourierVector f) = fourierVector (fun v => if π v = a then f v else 0) := by
  simp only [fourierVector,map_sum,map_smul,realHit_point]
  refine sum_congr rfl fun v _ => ?_
  split <;> simp

lemma realHit_repr [DecidableEq F] (π : Γ →+ F) (a : F) (f : FourierSpace Γ) :
    realHit π a f = fourierVector (fun v => if π v = a then ⟪fourierPoint v,f⟫_ℂ else 0) := by
  rw [← realHit_vector,fourierVector_repr]

lemma realHit_square (π : Γ →+ F) (a : F) (f : FourierSpace Γ) :
    realHit π a (realHit π a f) = realHit π a f := by
  rw [realHit_repr,realHit_repr]
  apply congrArg fourierVector
  funext v
  by_cases h : π v = a <;> simp [fourierVector_inner,h]

lemma realHit_symm (π : Γ →+ F) (a : F) : (realHit π a).IsSymmetric := by
  intro f g
  rw [realHit_repr,realHit_repr]
  simp only [fourierVector,sum_inner,inner_sum]
  refine sum_congr rfl fun v _ => ?_
  split
  · rw [fourier_smul_left,fourier_smul_right,mul_comm]
    exact congrArg (fun w : ℂ => ⟪fourierPoint v, g⟫_ℂ * w)
      (inner_conj_symm (𝕜:=ℂ) f (fourierPoint v))
  · simp

lemma realHit_form (π : Γ →+ F) (a : F) (f : FourierSpace Γ) :
    (⟪f, realHit π a f⟫_ℂ).re = ‖realHit π a f‖^2 := by
  have hh := realHit_symm π a f (realHit π a f)
  rw [realHit_square] at hh
  rw [← hh]
  exact (norm_sq_eq_re_inner (𝕜:=ℂ) _).symm

end
end Seven
end

-- RealOperator
section
open Finset
open scoped Classical InnerProductSpace ComplexConjugate BigOperators
namespace Seven
noncomputable section

variable {Γ : Type*} [AddCommGroup Γ]

def realSymbol (d : AddChar Γ ℂ → ℝ) : FourierSpace Γ →ₗ[ℂ] FourierSpace Γ where
  toFun f := WithLp.toLp 2 fun ξ => d ξ * f ξ
  map_add' _ _ := PiLp.ext fun _ => mul_add _ _ _
  map_smul' _ _ := PiLp.ext fun _ => mul_left_comm _ _ _

lemma realSymbol_apply (d : AddChar Γ ℂ → ℝ) (f : FourierSpace Γ) (ξ : AddChar Γ ℂ) :
    realSymbol d f ξ = d ξ * f ξ := rfl

lemma realSymbol_symm [Fintype Γ] (d : AddChar Γ ℂ → ℝ) : (realSymbol d).IsSymmetric := by
  intro f g
  rw [PiLp.inner_apply,PiLp.inner_apply]
  refine sum_congr rfl fun ξ _ => ?_
  rw [RCLike.inner_apply,RCLike.inner_apply,realSymbol_apply,realSymbol_apply,
    map_mul,Complex.conj_ofReal]
  ring

lemma realSymbol_form [Fintype Γ] (d : AddChar Γ ℂ → ℝ) (f : FourierSpace Γ) :
    (⟪f, realSymbol d f⟫_ℂ).re = ∑ ξ, d ξ * ‖f ξ‖^2 := by
  rw [PiLp.inner_apply,Complex.re_sum]
  refine sum_congr rfl fun ξ _ => ?_
  rw [RCLike.inner_apply,realSymbol_apply,mul_assoc,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,Complex.re_ofReal_mul,Complex.ofReal_re]

variable {P : Type*} (F : P → Type*) [∀ p, AddCommGroup (F p)] (π : ∀ p, Γ →+ F p)
    [Fintype P] [∀ p, Fintype (F p)] (d : AddChar Γ ℂ → ℝ) (c : ℝ)
    (φ : P → AddChar Γ ℂ → ℝ) (a : ∀ p, F p)

def realOperator : FourierSpace Γ →ₗ[ℂ] FourierSpace Γ :=
  realSymbol d + (c:ℂ) • ∑ p,
    (realSymbol (φ p)).comp ((realHit (π p) (a p)).comp (realSymbol (φ p)))

lemma realOperator_eval (f : FourierSpace Γ) :
    realOperator F π d c φ a f = realSymbol d f + (c:ℂ) • ∑ p,
      realSymbol (φ p) (realHit (π p) (a p) (realSymbol (φ p) f)) := by
  simp only [realOperator,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.sum_apply,
    LinearMap.comp_apply]

lemma realOperator_apply (hφ : FibreConstant F π φ) (f : FourierSpace Γ)
    (ξ : AddChar Γ ℂ) :
    realOperator F π d c φ a f ξ = d ξ * f ξ +
      (c:ℂ) * ∑ p, (φ p ξ:ℂ)^2 * realHit (π p) (a p) f ξ := by
  rw [realOperator_eval,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,fourierSum_apply,
    realSymbol_apply]
  refine congrArg (d ξ * f ξ + (c:ℂ) * ·) (sum_congr rfl fun p _ => ?_)
  rw [realSymbol_apply,realHit_apply,realHit_apply]
  simp only [realSymbol_apply,hφ p, mul_left_comm (conj _) (↑(φ p ξ):ℂ), ← mul_expect,
    sq,mul_assoc]

variable [Fintype Γ]

lemma realOperator_symm : (realOperator F π d c φ a).IsSymmetric := by
  refine (realSymbol_symm d).add (LinearMap.IsSymmetric.smul (Complex.conj_ofReal c) ?_)
  intro f g
  simp only [LinearMap.sum_apply,LinearMap.comp_apply,sum_inner,inner_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [realSymbol_symm (φ p),realHit_symm (π p) (a p),realSymbol_symm (φ p)]

theorem realOperator_form (f : FourierSpace Γ) :
    (⟪f, realOperator F π d c φ a f⟫_ℂ).re =
      (∑ ξ, d ξ * ‖f ξ‖^2) +
        c * ∑ p, ‖realHit (π p) (a p) (realSymbol (φ p) f)‖^2 := by
  rw [realOperator_eval,inner_add_right,Complex.add_re,realSymbol_form,fourier_smul_right,
    Complex.re_ofReal_mul,inner_sum,Complex.re_sum]
  refine congrArg ((∑ ξ, d ξ * ‖f ξ‖^2) + c * ·) (sum_congr rfl fun p _ => ?_)
  rw [← realSymbol_symm (φ p),realHit_form]

lemma realOperator_floor {r : ℝ} (hc : 0 ≤ c) (hd : ∀ ξ, -r ≤ d ξ) (f : FourierSpace Γ) :
    -r * ‖f‖^2 ≤ (⟪f, realOperator F π d c φ a f⟫_ℂ).re := by
  rw [realOperator_form, EuclideanSpace.norm_sq_eq, mul_sum]
  exact le_add_of_le_of_nonneg (sum_le_sum fun ξ _ => mul_le_mul_of_nonneg_right
    (hd ξ) (sq_nonneg _)) (by positivity)

omit [Fintype Γ] in
lemma realOperator_shift (l : ℝ) (f : FourierSpace Γ) :
    realOperator F π d c φ a f - (l:ℂ) • f =
      realOperator F π (fun ξ => d ξ - l) c φ a f := by
  rw [realOperator_eval,realOperator_eval,add_sub_right_comm]
  apply congrArg (· + _)
  apply PiLp.ext
  intro ξ
  change (d ξ:ℂ) * f ξ - l * f ξ = ((d ξ - l:ℝ):ℂ) * f ξ
  rw [Complex.ofReal_sub,sub_mul]

end
end Seven
end

-- RealRows
section
open Finset Function
open scoped Classical InnerProductSpace ComplexConjugate BigOperators
namespace Seven
noncomputable section

variable {P Γ : Type*} [AddCommGroup Γ] (F : P → Type*) [∀ p, AddCommGroup (F p)]
    (π : ∀ p, Γ →+ F p) [Fintype P] (a : ∀ p, F p)

def realPhase (y : SieveRow F) := ∏ p, y p (a p)

lemma realPhase_zero : realPhase F a 0 = 1 := by
  simp [realPhase]

lemma realPhase_add (y z : SieveRow F) :
    realPhase F a (y+z) = realPhase F a y * realPhase F a z := by
  simp only [realPhase,Pi.add_apply,AddChar.add_apply,prod_mul_distrib]

variable [∀ p, Fintype (F p)]

lemma realPhase_norm (y : SieveRow F) : ‖realPhase F a y‖ = 1 := by
  simp [realPhase,norm_prod,AddChar.norm_apply]

lemma realPhase_sub (y z : SieveRow F) :
    realPhase F a (y-z) = realPhase F a y * conj (realPhase F a z) := by
  simp only [realPhase,Pi.sub_apply,AddChar.sub_apply,map_prod,← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [AddChar.map_neg_eq_inv,AddChar.inv_apply_eq_conj]

def singleRow (p : P) (χ : AddChar (F p) ℂ) := rowWrite F p 0 χ

omit [∀ p, Fintype (F p)] in
lemma realPhase_single (p : P) (χ : AddChar (F p) ℂ) :
    realPhase F a (singleRow F p χ) = χ (a p) := by
  rw [realPhase,prod_eq_single p]
  · simp [singleRow,rowWrite]
  · intro i _ hi
    simp [singleRow,rowWrite,hi]
  · simp

omit [∀ p, Fintype (F p)] in
lemma rowShift_single (p : P) (χ : AddChar (F p) ℂ) (y : SieveRow F) :
    rowShift F π (y + singleRow F p χ) = rowShift F π y + χ.compAddMonoidHom (π p) := by
  have hh := rowShift_sub F π (singleRow F p χ) (y + singleRow F p χ)
  rw [add_sub_cancel_right] at hh
  rw [← sub_eq_iff_eq_add]
  conv_rhs => rw [hh]
  simp [singleRow,rowWrite,rowShift_change,rowShift_zero]

omit [Fintype P] in
lemma rowAverage_single (p : P) (V : SieveRow F → ℝ) (y : SieveRow F) :
    (𝔼 χ : AddChar (F p) ℂ, (V (y + singleRow F p χ) : ℂ)) =
      rowAverage F p V y := by
  rw [Fintype.expect_eq_sum_div_card,rowAverage,Coordinate.mean,Complex.ofReal_mul,
    Complex.ofReal_inv,Complex.ofReal_natCast,Complex.ofReal_sum,div_eq_mul_inv,mul_comm]
  congr 1
  refine Fintype.sum_equiv (Equiv.addLeft (y p)) _ _ fun χ => ?_
  have h : y + singleRow F p χ = rowWrite F p y (y p + χ) := by
    funext i
    by_cases hi : i = p
    · subst i; simp [singleRow,rowWrite]
    · simp [singleRow,rowWrite,hi]
  rw [h]
  rfl

variable [Fintype Γ] (v : Γ) (U : AddChar Γ ℂ → SieveRow F → ℝ)

def realKernel (ξ : AddChar Γ ℂ) (y : SieveRow F) :=
  realPhase F a y * fourierPoint v (ξ - rowShift F π y)

def realColumn : FourierSpace Γ := WithLp.toLp 2 fun ξ =>
  ∑ y, realKernel F π a v ξ y * U (ξ - rowShift F π y) y

lemma realColumn_apply (ξ : AddChar Γ ℂ) :
    realColumn F π a v U ξ =
      ∑ y, realKernel F π a v ξ y * U (ξ - rowShift F π y) y := rfl

lemma realColumn_change (ξ : AddChar Γ ℂ) (p : P) (χ : AddChar (F p) ℂ) :
    conj (χ (a p)) * realColumn F π a v U (ξ + χ.compAddMonoidHom (π p)) =
      ∑ y, realKernel F π a v ξ y * U (ξ - rowShift F π y) (y + singleRow F p χ) := by
  symm
  rw [realColumn_apply,mul_sum]
  refine Fintype.sum_equiv (Equiv.addRight (singleRow F p χ)) _ _ fun y => ?_
  rw [Equiv.coe_addRight,realKernel,realKernel,rowShift_single,add_sub_add_right_eq_sub,
    realPhase_add,realPhase_single]
  have hh : χ (a p) * conj (χ (a p)) = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,AddChar.norm_apply]
    simp
  conv_lhs => rw [← one_mul (realPhase F a y), ← hh]
  ring

lemma realColumn_hit (ξ : AddChar Γ ℂ) (p : P) :
    realHit (π p) (a p) (realColumn F π a v U) ξ =
      ∑ y, realKernel F π a v ξ y * rowAverage F p (U (ξ - rowShift F π y)) y := by
  rw [realHit_apply]
  simp_rw [realColumn_change]
  rw [expect_sum_comm]
  simp_rw [← mul_expect,rowAverage_single]

variable (d : AddChar Γ ℂ → ℝ) (c : ℝ) (φ : P → AddChar Γ ℂ → ℝ)

theorem realColumn_system (hφ : FibreConstant F π φ) :
    realOperator F π d c φ a (realColumn F π a v U) =
      realColumn F π a v (fun β => rowSystem F π d c φ β (U β)) := by
  apply PiLp.ext
  intro ξ
  rw [realOperator_apply F π d c φ a hφ, realColumn_apply, realColumn_apply]
  simp only [realColumn_hit,rowSystem,rowOp,profile,rowMask,sub_add_cancel,Complex.ofReal_add,
    Complex.ofReal_mul,Complex.ofReal_sum,Complex.ofReal_pow]
  simp only [mul_add, mul_sum, sum_add_distrib]
  congr 1
  · exact sum_congr rfl fun y _ => by ring
  · rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem realColumn_exit (hφ : FibreConstant F π φ) :
    realOperator F π d c φ a (realColumn F π a v U) =
      fourierPoint v + realColumn F π a v (exitVec F π d c φ U) := by
  rw [realColumn_system F π a v U d c φ hφ]
  apply PiLp.ext
  intro ξ
  rw [PiLp.add_apply,realColumn_apply,realColumn_apply]
  simp only [exitVec,Complex.ofReal_sub,apply_ite Complex.ofReal,Complex.ofReal_one,Complex.ofReal_zero,
    mul_sub,sum_sub_distrib,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true]
  simp [realKernel,realPhase_zero,rowShift_zero]

theorem realColumn_inverse (hφ : FibreConstant F π φ) (l : ℝ) :
    realOperator F π d c φ a (realColumn F π a v U) - (l:ℂ) • realColumn F π a v U =
      fourierPoint v +
        realColumn F π a v (exitVec F π (fun ξ => d ξ - l) c φ U) := by
  rw [realOperator_shift]
  exact realColumn_exit F π a v U _ c φ hφ

end
end Seven
end

-- RealCRT
section
open Finset
open scoped Classical InnerProductSpace ComplexConjugate BigOperators
namespace Seven
noncomputable section

variable {P Γ X : Type*} [AddCommGroup Γ] (F : P → Type*) [∀ p, AddCommGroup (F p)]
    [Fintype P] [∀ p, Fintype (F p)]

def realLabels (𝒲 : Finset (Finset P)) : Finset (SieveRow F) :=
  univ.filter fun y => rowActive F y ∈ 𝒲

def rowCorrelation (S : Finset X) (w : X → ℝ) (a : X → ∀ p, F p)
    (𝒲 : Finset (Finset P)) (η : ℝ) : Prop :=
  ∀ y ∈ realLabels F 𝒲, ∀ z ∈ realLabels F 𝒲, y ≠ z →
    ‖∑ x ∈ S, (w x : ℂ) * realPhase F (a x) (y-z)‖ ≤ η

omit [∀ p, Fintype (F p)] in
lemma realPairSum (S : Finset X) (w : X → ℝ) (a : X → ∀ p, F p)
    (y z : SieveRow F) (b : SieveRow F → ℂ) :
    (∑ x ∈ S, (w x:ℂ) * ((realPhase F (a x) y * b y) * conj (realPhase F (a x) z * b z))) =
    (∑ x ∈ S, (w x : ℂ) * (realPhase F (a x) y * conj (realPhase F (a x) z))) *
      (b y * conj (b z)) := by
  rw [sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [map_mul]
  ring

lemma realCRT_pair (S : Finset X) (w : X → ℝ) (a : X → ∀ p, F p)
    {𝒲 : Finset (Finset P)} {η : ℝ} (hη : 0 ≤ η) (h : rowCorrelation F S w a 𝒲 η)
    (b : SieveRow F → ℂ) (y : SieveRow F) (hy : y ∈ realLabels F 𝒲)
    (z : SieveRow F) (hz : z ∈ realLabels F 𝒲) :
    (∑ x ∈ S, (w x:ℂ) * ((realPhase F (a x) y * b y) * conj (realPhase F (a x) z * b z))).re ≤
      (if z = y then (∑ x ∈ S, w x) * ‖b y‖^2 else 0) + η * (‖b y‖ * ‖b z‖) := by
  rw [realPairSum]
  simp_rw [← realPhase_sub]
  by_cases he : z = y
  · subst z
    simp only [sub_self,realPhase_zero,mul_one,← Complex.ofReal_sum,Complex.mul_conj,
      Complex.normSq_eq_norm_sq,Complex.re_ofReal_mul,Complex.ofReal_re,ite_true]
    exact le_add_of_nonneg_right (by positivity)
  rw [ite_eq_right he,zero_add]
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_mul,norm_mul,Complex.norm_conj]
  exact mul_le_mul_of_nonneg_right (h y hy z hz (Ne.symm he)) (by positivity)

lemma realCRT_scalar (S : Finset X) (w : X → ℝ) (a : X → ∀ p, F p)
    {𝒲 : Finset (Finset P)} {η : ℝ} (hη : 0 ≤ η) (h : rowCorrelation F S w a 𝒲 η)
    (b : SieveRow F → ℂ) (hb : ∀ y, b y ≠ 0 → rowActive F y ∈ 𝒲) :
    (∑ x ∈ S, w x * ‖∑ y, realPhase F (a x) y * b y‖^2) ≤
      ((∑ x ∈ S, w x) + (realLabels F 𝒲).card * η) * ∑ y, ‖b y‖^2 := by
  let D := realLabels F 𝒲
  let hxy (x : X) (y : SieveRow F) := realPhase F (a x) y * b y
  have h₁ (x) : (∑ y, hxy x y) = ∑ y ∈ D, hxy x y := by
    refine (sum_subset (subset_univ D) (fun y _ hy => ?_)).symm
    have hzero : b y = 0 := by
      by_contra hn
      exact hy (mem_filter.mpr ⟨mem_univ _,hb _ hn⟩)
    simp [hxy,hzero]
  have h₂ : (∑ y, ‖b y‖^2) = ∑ y ∈ D, ‖b y‖^2 := by
    refine (sum_subset (subset_univ D) (fun y _ hy => ?_)).symm
    have hzero : b y = 0 := by
      by_contra hn
      exact hy (mem_filter.mpr ⟨mem_univ _,hb _ hn⟩)
    simp [hzero]
  have h₃ (x : X) : w x * ‖∑ y, hxy x y‖^2 =
      ∑ y ∈ D, ∑ z ∈ D, ((w x:ℂ) * (hxy x y * conj (hxy x z))).re := by
    rw [h₁]
    simp only [← Complex.re_sum,← mul_sum,← sum_mul,← map_sum]
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.re_ofReal_mul,Complex.ofReal_re]
  have h₄ : (∑ y ∈ D, ‖b y‖)^2 ≤ D.card * ∑ y ∈ D, ‖b y‖^2 := by
    simpa using sum_mul_sq_le_sq_mul_sq D (fun _ => (1:ℝ)) (fun y => ‖b y‖)
  change (∑ x ∈ S, w x * ‖∑ y, hxy x y‖^2) ≤ _
  simp_rw [h₃]
  rw [sum_comm,h₂]
  have hrow (y : SieveRow F) (hy : y ∈ D) :
      (∑ x ∈ S, ∑ z ∈ D, ((w x:ℂ) * (hxy x y * conj (hxy x z))).re) ≤
      (∑ x ∈ S, w x) * ‖b y‖^2 + η * (‖b y‖ * ∑ z ∈ D, ‖b z‖) := by
    rw [sum_comm]
    have hp (z : SieveRow F) (hz : z ∈ D) := realCRT_pair F S w a hη h b y hy z hz
    simp_rw [Complex.re_sum] at hp
    apply (sum_le_sum (s:=D) hp).trans_eq
    rw [sum_add_distrib, sum_ite_eq', ite_eq_left hy, ← mul_sum, ← mul_sum]
  refine (sum_le_sum hrow).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_mul, ← sq, add_mul]
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left h₄ hη).trans_eq (by unfold D; ring))

variable (π : ∀ p, Γ →+ F p) [Fintype Γ]

def realCoeff (v : Γ) (U : AddChar Γ ℂ → SieveRow F → ℝ)
    (ξ : AddChar Γ ℂ) (y : SieveRow F) :=
  fourierPoint v (ξ - rowShift F π y) * U (ξ - rowShift F π y) y

theorem realCoeff_energy (v : Γ) (U : AddChar Γ ℂ → SieveRow F → ℝ)
    {Z : ℝ} (hZ : (∑ β, ∑ y, U β y ^ 2) ≤ Z * Fintype.card Γ) :
    (∑ ξ, ∑ y, ‖realCoeff F π v U ξ y‖^2) ≤ Z := by
  have h (y : SieveRow F) : (∑ ξ, ‖realCoeff F π v U ξ y‖^2) =
      (Fintype.card Γ : ℝ)⁻¹ * ∑ β, U β y ^ 2 := by
    rw [mul_sum]
    refine Fintype.sum_equiv (Equiv.subRight (rowShift F π y)) _ _ fun ξ => ?_
    rw [realCoeff,norm_mul,mul_pow,fourierPoint_sq,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    rfl
  rw [sum_comm]
  simp_rw [h]
  rw [← mul_sum,sum_comm, inv_mul_le_iff₀ (by positivity)]
  exact hZ.trans_eq (mul_comm _ _)

theorem realCRT_column (S : Finset X) (w : X → ℝ) (a : X → ∀ p, F p)
    {𝒲 : Finset (Finset P)} {η : ℝ} (hη : 0 ≤ η) (h : rowCorrelation F S w a 𝒲 η)
    (hw : ∀ x ∈ S, 0 ≤ w x) (v : Γ) (U : AddChar Γ ℂ → SieveRow F → ℝ)
    (hs : ∀ β y, U β y ≠ 0 → rowActive F y ∈ 𝒲)
    {Z : ℝ} (hZ : (∑ β, ∑ y, U β y ^ 2) ≤ Z * Fintype.card Γ) :
    (∑ x ∈ S, w x * ‖realColumn F π (a x) v U‖^2) ≤
      ((∑ x ∈ S, w x) + (realLabels F 𝒲).card * η) * Z := by
  have hw' := sum_nonneg hw
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (realCoeff_energy F π v U hZ) (by positivity))
  simp only [EuclideanSpace.norm_sq_eq,mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun ξ _ => ?_
  have hb (y) (hn : realCoeff F π v U ξ y ≠ 0) := hs (ξ-rowShift F π y) y (by
    intro h0
    exact hn (by simp [realCoeff,h0]))
  simpa only [realColumn_apply,realKernel,realCoeff,mul_assoc,mul_sum] using
    realCRT_scalar F S w a hη h (realCoeff F π v U ξ) hb

end
end Seven
end

-- RealEndpoint
section
open Finset
open scoped Classical InnerProductSpace ComplexConjugate BigOperators
namespace Seven
noncomputable section

variable {P Γ X : Type*} [AddCommGroup Γ] [Fintype Γ] (F : P → Type*)
    [∀ p, AddCommGroup (F p)] [Fintype P] [∀ p, Fintype (F p)]
    (π : ∀ p, Γ →+ F p) (d : AddChar Γ ℂ → ℝ) (c : ℝ) (φ : P → AddChar Γ ℂ → ℝ)
    (S : Finset X) (w : X → ℝ) (a : X → ∀ p, F p)

def realInflation (𝒲 : Finset (Finset P)) (η : ℝ) :=
  (∑ x ∈ S, w x) + (realLabels F 𝒲).card * η

lemma row_energy_four (U : AddChar Γ ℂ → SieveRow F → ℝ)
    (h : ∀ β, ∑ y, U β y ^ 2 ≤ 4) :
    (∑ β, ∑ y, U β y ^ 2) ≤ 4 * Fintype.card Γ := by
  refine (sum_le_sum (fun β _ => h β)).trans_eq ?_
  rw [sum_const,card_univ,AddChar.card_eq,nsmul_eq_mul,mul_comm]

/-- The only input from the inverse is its finite certificate at each real
parameter. The forbidden classes may be entirely deterministic. -/
theorem realOperator_lower (hw : ∀ x ∈ S, 0 ≤ w x)
    {𝒲 : Finset (Finset P)} {r B η Δ Z : ℝ}
    (hr : 0 ≤ r) (hB : 0 ≤ B) (hη : 0 ≤ η) (hΔ : 0 < Δ)
    (hcrt : rowCorrelation F S w a 𝒲 η)
    (hd : ∀ ξ, -r ≤ d ξ) (hc : 0 ≤ c) (hφ : FibreConstant F π φ)
    (hcert : ∀ l ∈ Set.Icc (-r) 0, ∃ U,
      RowCertificate F π 𝒲 (fun ξ => d ξ - l) c φ Z U)
    (D : Finset Γ) (b : X → Γ → ℂ)
    (hs : ∀ x ∈ S, ∀ v, v ∉ D → b x v = 0)
    (hb : ∀ x ∈ S, (∑ v ∈ D, ‖b x v‖^2) ≤ B) :
    -(2*r*B*D.card * (⌊r/Δ⌋₊ + 1 : ℝ) *
       (Δ^2 * (realInflation F S w 𝒲 η * 4) + realInflation F S w 𝒲 η * Z)) ≤
      ∑ x ∈ S, w x * (⟪fourierVector (b x),
        realOperator F π d c φ (a x) (fourierVector (b x))⟫_ℂ).re := by
  choose! U hU using hcert
  let u (x : X) (l : ℝ) (v : Γ) := realColumn F π (a x) v (U l)
  let e (x : X) (l : ℝ) (v : Γ) :=
    realColumn F π (a x) v (exitVec F π (fun ξ => d ξ - l) c φ (U l))
  refine realTransfer_average S w hw (fun x => realOperator F π d c φ (a x))
    (fun x _ => realOperator_symm F π d c φ (a x)) hr hΔ hB
    (fun x _ => realOperator_floor F π d c φ (a x) hc hd)
    D fourierPoint b (fun x => fourierVector (b x))
    (fun x hx => fourierVector_window (b x) D (hs x hx)) hb u e ?_ ?_ ?_
  · exact fun x _ l _ v _ => realColumn_inverse F π (a x) v (U l) d c φ hφ l
  · exact fun l hl v _ => realCRT_column F π S w a hη hcrt hw v (U l)
      (hU l hl).support (row_energy_four F _ (hU l hl).bounded)
  · exact fun l hl v _ => realCRT_column F π S w a hη hcrt hw v _
      (hU l hl).residual (hU l hl).energy

def actualForm (b : X → Γ → ℂ) (x : X) :=
  (∑ ξ, d ξ * ‖fourierVector (b x) ξ‖^2) +
    c * ∑ p, ‖realHit (π p) (a x p) (realSymbol (φ p) (fourierVector (b x)))‖^2

/-- A boundary mean square of Δ² costs a single power of Δ after
partitioning the potential negative spectrum of the operator. -/
theorem actualForm_lower (hw : ∀ x ∈ S, 0 ≤ w x)
    {𝒲 : Finset (Finset P)} {r B η Δ : ℝ}
    (hr : 0 ≤ r) (hB : 0 ≤ B) (hη : 0 ≤ η) (hΔ : 0 < Δ) (hΔ' : Δ ≤ 1)
    (hcrt : rowCorrelation F S w a 𝒲 η)
    (hd : ∀ ξ, -r ≤ d ξ) (hc : 0 ≤ c) (hφ : FibreConstant F π φ)
    (hcert : ∀ l ∈ Set.Icc (-r) 0, ∃ U,
      RowCertificate F π 𝒲 (fun ξ => d ξ - l) c φ (Δ^2) U)
    (D : Finset Γ) (b : X → Γ → ℂ)
    (hs : ∀ x ∈ S, ∀ v, v ∉ D → b x v = 0)
    (hb : ∀ x ∈ S, (∑ v ∈ D, ‖b x v‖^2) ≤ B) :
    -(10*r*B*D.card * (r+1) * Δ * realInflation F S w 𝒲 η) ≤
      ∑ x ∈ S, w x * actualForm F π d c φ a b x := by
  have h := realOperator_lower F π d c φ S w a hw hr hB hη hΔ hcrt hd hc hφ hcert D b hs hb
  simp_rw [realOperator_form] at h
  refine le_trans (neg_le_neg ?_) h
  have h₀ : 0 ≤ realInflation F S w 𝒲 η := add_nonneg (sum_nonneg hw)
    (mul_nonneg (Nat.cast_nonneg _) hη)
  rw [mul_comm (realInflation F S w 𝒲 η) (Δ^2)]
  exact (realTransfer_small hr hB (Nat.cast_nonneg D.card) hΔ hΔ'
    (mul_nonneg h₀ (by norm_num)) h₀).trans_eq (by ring)

end
end Seven
end

