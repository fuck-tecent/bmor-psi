import Conjectures.Goldbach.PortWangSieveS2SecondCutoffBaseLower.Weights
import Conjectures.Goldbach.PortWangSieveS2SecondCutoffBaseLower.Products
import Conjectures.Goldbach.PortWangSieveS2SecondCutoffBaseLower.Volumes
import Conjectures.Goldbach.PortWangSieveS2SecondCutoffBaseLower.Spectral
import Conjectures.Goldbach.PortWangSieveS2SecondCutoffBaseLower.Parity

section

/-! The total tariff for the exceptional prefixes. The number and
lengths of the rows are arbitrary. A proof for each high row and the
automatic low-row proof can be mixed without enlarging the price. -/
noncomputable section
namespace WangS2.Repair
open Finset Filter WangSieve Goldbach.Dyadic2k.HighModulus
open WangS7 (Shape SquareTest Stable)
open FIGold (upperSum)
open scoped Topology

variable {ι : Type*} [Fintype ι] {R : ι → Row} {X : ι → Scale} {M : ι → ℝ}
  {B : ℕ → Bins.Bad} {sh : Shape} {d cost : ℝ}

theorem small_cost {δ : ℝ} (hδ : 0 < δ)
    (hc : (∑ i, 4 / (3*(X i).u) * M i) ≤ cost) :
    ∃ e : ℝ, 0 < e ∧ (∑ i, (rate (X i) (M i) e + e)) ≤ cost + δ := by
  let f := fun e : ℝ => ∑ i, (rate (X i) (M i) e + e)
  have hf : Continuous f := by unfold f rate; fun_prop
  have h0 : f 0 < cost + δ := by
    simp only [f,rate_zero,add_zero]
    exact hc.trans_lt (lt_add_of_pos_right _ hδ)
  have ha : ∀ᶠ e : ℝ in 𝓝[>] (0:ℝ), f e < cost + δ :=
    (hf.continuousAt.eventually (gt_mem_nhds h0)).filter_mono nhdsWithin_le_nhds
  have hb : ∀ᶠ e : ℝ in 𝓝[>] (0:ℝ), 0 < e := self_mem_nhdsWithin
  obtain ⟨e,he,ht⟩ := (hb.and ha).exists
  exact ⟨e,he,ht.le⟩

theorem common_cut (X : ι → Scale) : ∃ x : ℝ, 0 < x ∧ ∀ i, x < (X i).u := by
  have ha : ∀ᶠ x : ℝ in 𝓝[>] (0:ℝ), ∀ i, x < (X i).u :=
    eventually_all.mpr fun i => (gt_mem_nhds (X i).hu).filter_mono nhdsWithin_le_nhds
  have hb : ∀ᶠ x : ℝ in 𝓝[>] (0:ℝ), 0 < x := self_mem_nhdsWithin
  exact (hb.and ha).exists

theorem paid (hd : z < d) (ho : ∀ k i s, B k i s → Odd s.card) (hcov : Covers B R)
    (hf : ∀ i, Fit (R i) (X i) (M i)) (hpr : Progressions sh)
    (hsp : ∀ i, Split sh (R i) (X i))
    (hc : (∑ i, 4 / (3*(X i).u) * M i) ≤ cost) : Bins.Paid d cost B := by
  intro δ hδ
  obtain ⟨e,he,he'⟩ := small_cost hδ hc
  obtain ⟨x,hx,hx'⟩ := common_cut X
  refine ⟨e,x,he,hx,?_⟩
  intro η hη hl hη'
  have hp := eventually_all.mpr fun i =>
    eventual_payment he hη (hl.trans (hx' i)) hη' hpr (hf i) (hsp i)
  have hu := eventually_all.mpr fun i => eventual_short (X i)
  filter_upwards [hp,hcov,eventually_on_block hu,eventually_on_block (eventual_cut hd),
    eventually_on_block (eventually_gt_atTop 1)]
    with k hp' hc' hu' hd' hn N hev hL hU seed hs
  have hN := hn N hL
  refine ⟨defect R X k N η,fun _ hm => corrected hN.le (ho k) hc'
    (fun i => (hp' i N hev hL hU).1) ((hd' N hL).2 η)
    (fun i => hu' N hL i η) hm,?_⟩
  rw [charge_eq hN.le hs.seed]
  exact (sum_le_sum fun i _ => (hp' i N hev hL hU).2 seed hs).trans (by
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right he' (base_pos universal_half hN).le)

theorem complete_5824 {G : Bins.Gate} {S : Bins.Policy}
    (hgrh : DirichletGRH) (ht : SquareTest sh) (hs : Stable sh)
    (ho : ∀ k i s, B k i s → Odd s.card)
    (hmatch : ∀ᶠ k : ℕ in atTop, Bins.Matches k (B k) S)
    (hg : Bins.SafeGeometry (5824/10000) G S)
    (hsh : ∀ᶠ k : ℕ in atTop, Bins.Realizes sh G k)
    (hcov : Covers B R) (hf : ∀ i, Fit (R i) (X i) (M i))
    (hsp : ∀ i, Split sh (R i) (X i))
    (hc : (∑ i, 4 / (3*(X i).u) * M i) ≤ 144016/10000000) : SiftedLower :=
  Bins.finish_5824 hgrh ht hs le_rfl ho hmatch hg hsh
    (paid (by norm_num [z]) ho hcov hf (WangS7.uniform_lower_of_square hgrh ht hs) hsp hc)

end WangS2.Repair
end

end

section

/-! Lower sieve adaptation of WangS3.Geometry (bgeo.Basic, bgeo.Repair).
Write Q,W,T,U for the four masses. With m=0, ordinary Packed asks for
  Q ≤ ν − .000135, U+T/2 ≤ .08305, W+T/2 ≤ max(0,.49997−ν).
The greedy step succeeds for previous mass p and new digit x whenever
p + 2.5x ≤ .582885. Only the other cases at odd lengths need attention.
The S3 lemma repair_with_slack takes an ordinary packing of that previous
initial segment, p+2x ≤ .5825, x ≤ .0786 and a bundle of mass b satisfying
  b ≤ .0019 + 6(.5825−p−2x), p+x+2.5b ≤ .582885.
It packs the whole row with a possible extension of the U+T/2 cap to
.12400 if W+T+U ≤ .582635−ν and U+T/2+2(p+x+b)−1+1.5(ν−Q) ≤ .24882.
The following comparison reserves .00001 for the small-prime weight. -/
noncomputable section
namespace WangS2.Repair
open WangS3.Geometry
open WangS1.Split (acc term term_eq term_fin term_out acc_succ acc_zero
  mass_append mass_cons mass_nil)
open Goldbach.Dyadic2k.HighModulus (hbSplit)

variable {ι : Type*} {α : ι → ℕ} {A : ∀ i, (Fin (α i) → ℝ) → Prop}
    {r n : ℕ} {d ν : ℝ}

def Resolves (d : ℝ) (A : ∀ i, (Fin (α i) → ℝ) → Prop) : Prop :=
  ∀ {i : ℕ}, 2 ≤ i → Even i → ∀ (v : Fin (i+1) → ℝ) (ν : ℝ),
    333/1000 ≤ ν → ν ≤ 1/2 →
    Bins.Profile (d+1/100000) v (List.finRange (i+1)) → safe A v →
    Obstruction v (List.finRange (i+1)) 0 i →
    Packed v ((List.finRange (i+1)).take i) 0 ν → Packed v (List.finRange (i+1)) 0 ν

theorem flexible_wide {β : Type*} {v : β → ℝ} {xs : List β}
    (hv : ∀ j, 0 ≤ v j) (hν : ν ≤ 1/2)
    (hs : WangS1.Split.mass v xs ≤ 58249/100000)
    (hf : Flexible v xs 0 ν) : Bins.Packed Bins.wideGate v xs ν := by
  obtain ⟨q,w,t,u,hp,hq,hc,hu⟩ := hf
  have hsum : WangS1.Split.mass v xs = WangS1.Split.mass v q +
      (WangS1.Split.mass v w + (WangS1.Split.mass v t + WangS1.Split.mass v u)) := by
    have h : WangS1.Split.mass v xs = WangS1.Split.mass v (q ++ (w ++ (t ++ u))) :=
      (hp.map v).sum_eq
    simpa only [mass_append] using h
  have hspan : 58305/100000 - ν ≤ WangS7.span ν := by
    unfold WangS7.span WangS7.limit hbSplit
    split <;> linarith
  have hpos (l : List β) : 0 ≤ WangS1.Split.mass v l := by
    induction l with
    | nil => simp
    | cons j l ih => rw [mass_cons]; exact add_nonneg (hv j) ih
  refine ⟨q,w,t,u,by simpa only [List.append_assoc] using hp,?_,?_,?_,?_,?_⟩
  · unfold hbSplit
    split <;> linarith only [hq]
  · rcases hu with h | ⟨_,h,_⟩
    · rcases le_max_iff.mp hc with hc | hc <;> linarith only [h,hν,hc,hspan]
    linarith only [h,hspan]
  · rcases le_max_iff.mp hc with hc | hc
    · exact Or.inr ⟨by linarith only [hc,hpos t,hpos w],by linarith only [hc,hpos t,hpos w]⟩
    exact Or.inl (by linarith only [hc])
  · rcases hu with h | ⟨h,_,he⟩
    · exact Or.inl h
    exact Or.inr ⟨h,by linarith only [he,hsum]⟩
  linarith only [hs,hsum]

theorem profile_total {β : Type*} {v : β → ℝ} {xs : List β}
    (h : Bins.Profile d v xs) : WangS1.Split.mass v xs ≤ d := by
  have hf := h.square xs.length
  rw [acc,List.take_length,WangS1.Split.term_nil le_rfl] at hf
  linarith only [hf]

theorem profile_nonneg {v : Fin r → ℝ}
    (h : Bins.Profile d v (List.finRange r)) (j : Fin r) : 0 ≤ v j := by
  simpa only [term_fin j.isLt] using h.pos j.val

theorem odd_only {β : Type*} {v : β → ℝ} {xs : List β} {i : ℕ}
    (hd : d ≤ 58249/100000) (hp : Bins.Profile d v xs)
    (h : Obstruction v xs 0 i) : 2 ≤ i ∧ Even i ∧ 79/100000 < term v xs i := by
  unfold Obstruction at h
  have he : Even i := by
    rw [← Nat.not_odd_iff_even]
    intro ho
    linarith only [h,hd,hp.cube i ho,hp.pos i]
  refine ⟨?_,he,by linarith only [h,hd,hp.square i]⟩
  obtain ⟨u,rfl⟩ := he
  by_contra! hbad
  have hu : u = 0 := by omega
  subst u
  have hz := hp.cap 0
  rw [z] at hz
  simp only [zero_add,acc_zero] at h
  linarith only [h,hz]

end WangS2.Repair
end

end

section

/-! From the ordered polytope integral to the harmonic cost and
support of an actual family of prime products. -/
noncomputable section
namespace WangS2.Repair
open Finset Filter WangSieve
open WangS7.Poly (Fee Vec density)
open WangS7.Poly.Transfer (Regular)
open WangS2.Bins (bin bin_covers bin_log)
open scoped ENNReal

variable {r k N : ℕ} {η M κ : ℝ} {A : Vec r → Prop} {X : Scale} {P : Set (Vec r)}

def pool (k N : ℕ) (η : ℝ) := (Q η N).filter fun p => 1/1000 ≤ bin k p

theorem row_integral (F : Fee r) (rate : Vec r → ℝ)
    (hr : Regular (pool k N η) (bin k) phiWeight (1/10000000))
    (hl : ∀ v, A v → ∀ j, 1/1000 ≤ v j)
    (hn : ∀ v, A v → 0 ≤ rate v)
    (hp : ∀ v, A v → ∀ y : Vec r,
      (∀ j, v j - 1/10000000 ≤ y j ∧ y j ≤ v j) → Antitone y →
      y ∈ P ∧ rate v / (∏ j, v j) ≤ F.cost y) :
    ∃ x : Finset ℕ → Fin r → ℕ,
      (∀ s ∈ sets (row A) k N η,
        StrictAnti (x s) ∧ s = univ.image (x s) ∧ A (fun j => bin k (x s j))) ∧
      ENNReal.ofReal (∑ s ∈ sets (row A) k N η,
        rate (fun j => bin k (x s j)) * ∏ p ∈ s, phiWeight p) ≤ F.content P := by
  let J := sets (row A) k N η
  have h (s : Finset ℕ) (hs : s ∈ J) : ∃ x : Fin r → ℕ, StrictAnti x ∧
      s = univ.image x ∧ A (fun i => bin k (x i)) := (mem_badSets.mp hs).2
  choose! x hx using h
  refine ⟨x,hx,?_⟩
  have hi : Set.InjOn x (↑J) := by
    intro s hs t ht he
    rw [(hx s hs).2.1,(hx t ht).2.1,he]
  have hh (s : Finset ℕ) (hs : s ∈ J) (j : Fin r) : x s j ∈ pool k N η := by
    refine mem_filter.mpr ⟨(mem_badSets.mp hs).1 ?_,hl _ (hx s hs).2.2 j⟩
    have hm : x s j ∈ univ.image (x s) := mem_image_of_mem _ (mem_univ _)
    rwa [← (hx s hs).2.1] at hm
  have hi' := WangS7.Poly.Transfer.plain F P J x
    (fun s => rate (fun j => bin k (x s j))) hr hi (fun s hs => (hx s hs).1)
    hh (fun s hs => hn _ (hx s hs).2.2) (fun s hs => hp _ (hx s hs).2.2)
  refine le_trans (le_of_eq (congrArg ENNReal.ofReal (sum_congr rfl ?_))) hi'
  intro s hs
  apply congrArg (fun t : ℝ => rate (fun j => bin k (x s j)) * t)
  calc
    _ = ∏ p ∈ univ.image (x s), phiWeight p :=
       congrArg (fun t => ∏ p ∈ t, phiWeight p) (hx s hs).2.1
    _ = _ := prod_image (hx s hs).1.injective.injOn

def Inside (A : Vec r → Prop) (P : Set (Vec r)) : Prop :=
  ∀ v, A v → ∀ y : Vec r,
    (∀ j, v j - 1/10000000 ≤ y j ∧ y j ≤ v j) → Antitone y → y ∈ P

theorem plain_mass
    (hr : Regular (pool k N η) (bin k) phiWeight (1/10000000))
    (hl : ∀ v, A v → ∀ j, 1/1000 ≤ v j) (hp : Inside A P) (hm : 0 ≤ M)
    (hc : (Fee.plain r).content P ≤ ENNReal.ofReal M) :
    mass (row A) k N η ≤ M := by
  have h₁ (v : Vec r) (hv : A v) (y : Vec r)
      (hy : ∀ j, v j - 1/10000000 ≤ y j ∧ y j ≤ v j) (ha : Antitone y) :
      y ∈ P ∧ 1 / (∏ j, v j) ≤ (Fee.plain r).cost y := by
    have hpos (j) : 0 < y j := by linarith only [(hy j).1,hl v hv j]
    refine ⟨hp v hv y hy ha,?_⟩
    change 1 / (∏ j,v j) ≤ (∏ j,y j)⁻¹
    rw [← one_div]
    exact one_div_le_one_div_of_le (prod_pos fun j _ => hpos j)
      (prod_le_prod₀ (fun j _ => (hpos j).le) (fun j _ => (hy j).2))
  obtain ⟨_,_,hb⟩ := row_integral (Fee.plain r) (fun _ => 1) hr hl
    (fun _ _ => zero_le_one) h₁
  simp only [one_mul] at hb
  exact (ENNReal.ofReal_le_ofReal_iff hm).mp (hb.trans hc)

theorem large_prime (hk : 0 < k) (hgap : 1 < κ * k)
    (hu : N ≤ 2^k) {p : ℕ} (hp : 0 < p) (hb : X.u+κ ≤ bin k p) :
    (N:ℝ)^X.u < p := by
  have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have h₁ := bin_log hk hp
  rw [Real.log_pow] at h₁
  have h₂ := mul_lt_mul_of_pos_right hgap h2
  have h₃ := mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ (k:ℝ)*Real.log 2)
  refine lt_of_le_of_lt (Real.rpow_le_rpow (Nat.cast_nonneg _)
    (by exact_mod_cast hu : (N:ℝ) ≤ (2^k:ℝ)) X.hu.le) ?_
  apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_rpow (by positivity),Real.log_pow]
  linarith only [h₁,h₂,h₃]

theorem row_legal (hk : 0 < k) (hgap : 1 < κ * k) (hu : N ≤ 2^k)
    (hc : ∀ v, A v → ∀ i, X.u+κ ≤ v i) (ht : ∀ v, A v → (∑ i, v i) ≤ X.t) :
    Legal (row A) X k N η := by
  intro s hs
  have hsub := (mem_badSets.mp hs).1
  obtain ⟨x,hx,rfl,ha⟩ := (show row A k s from (mem_badSets.mp hs).2)
  have hm (j) : x j ∈ Q η N := hsub (mem_image_of_mem _ (mem_univ j))
  constructor
  · have hh (i : Fin r) : (x i : ℝ) ≤ (2^k:ℝ)^bin k (x i) :=
      bin_covers hk ((band_mem.mp (hm i)).2.2.2.2.trans
        (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hu) (by norm_num [z])))
    rw [prod_image hx.injective.injOn,Nat.cast_prod,Nat.cast_pow,Nat.cast_ofNat]
    refine (prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) (fun i _ => hh i)).trans ?_
    rw [← Real.rpow_sum_of_pos (by positivity)]
    exact Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) (ht _ ha)
  intro p hp
  obtain ⟨i,_,rfl⟩ := mem_image.mp hp
  exact large_prime hk hgap hu (band_info (hm i)).1.pos (hc _ ha i)

theorem fit_of_plain (hκ : 0 < κ)
    (hl : ∀ v, A v → ∀ j, 1/1000 ≤ v j)
    (hc : ∀ v, A v → ∀ j, X.u+κ ≤ v j) (ht : ∀ v, A v → (∑ i, v i) ≤ X.t)
    (hp : Inside A P) (hm : 0 ≤ M)
    (hprice : (Fee.plain r).content P ≤ ENNReal.ofReal M) : Fit (row A) X M := by
  filter_upwards [regular,eventually_gt_atTop 0,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_gt_atTop (1/κ))]
    with k hr hk he N _ hu η
  have hgap : 1 < κ * k := by
    rw [mul_comm]
    exact (div_lt_iff₀ hκ).mp he
  exact ⟨row_legal hk hgap hu hc ht,plain_mass (hr N hu η) hl hp hm hprice⟩

end WangS2.Repair
end

end

section

/-! Restricting a descending vector to its first coordinates preserves
the lower profile and all safety tests. Thus the exceptional geometry
only needs vectors ending exactly at an obstruction. -/
noncomputable section
namespace WangS2.Repair
open WangS3.Geometry
open WangS1.Split (acc term term_eq term_fin term_out acc_succ acc_zero
  mass_append mass_cons mass_nil)

variable {ι : Type*} {α : ι → ℕ} {A : ∀ i, (Fin (α i) → ℝ) → Prop}
    {r n : ℕ} {d ν : ℝ}

def cut (v : Fin (r+1) → ℝ) : Fin r → ℝ := fun j => v j.castSucc

theorem take_succ_fin (r : ℕ) :
    (List.finRange (r+1)).take r = (List.finRange r).map Fin.castSucc := by
  apply List.ext_getElem
  · simp
  intro i hi hj
  rw [List.getElem_take,List.getElem_finRange,List.getElem_map,List.getElem_finRange]
  rfl

theorem fin_last (r : ℕ) :
    List.finRange (r+1) = ((List.finRange (r+1)).take r) ++ [Fin.last r] := by
  have h := List.take_succ_eq_append_getElem
    (l := List.finRange (r+1)) (i := r) (by simp)
  rw [List.getElem_finRange,List.take_of_length_le (by simp)] at h
  exact h

theorem mass_push {β γ : Type*} (f : β → γ) (v : γ → ℝ) (xs : List β) :
    WangS1.Split.mass v (xs.map f) = WangS1.Split.mass (fun j => v (f j)) xs := by
  simp [WangS1.Split.mass,Function.comp_def]

theorem packed_push {β γ : Type*} (f : β → γ) (v : γ → ℝ) {xs : List β}
    (h : Packed (fun j => v (f j)) xs 0 ν) :
    Packed v (xs.map f) 0 ν := by
  obtain ⟨q,w,t,u,hp,hq,hu,hw⟩ := h
  exact ⟨q.map f,w.map f,t.map f,u.map f,by simpa only [List.map_append] using hp.map f,
    by rwa [mass_push],by rwa [mass_push,mass_push],by rwa [mass_push,mass_push]⟩

section
variable {v : Fin (r+1) → ℝ}

theorem cut_term (v : Fin (r+1) → ℝ) {i : ℕ} (hi : i < r) :
    term (cut v) (List.finRange r) i = term v (List.finRange (r+1)) i := by
  rw [term_fin hi,term_fin (hi.trans (Nat.lt_succ_self r))]
  rfl

theorem cut_acc (v : Fin (r+1) → ℝ) (i : ℕ) :
    acc (cut v) (List.finRange r) i = acc v (List.finRange (r+1)) (min i r) := by
  rw [acc,acc,← List.take_take, take_succ_fin, ← List.map_take,mass_push]
  rfl

theorem cut_profile (h : Bins.Profile d v (List.finRange (r+1))) :
    Bins.Profile d (cut v) (List.finRange r) := by
  have hpos (i : ℕ) : 0 ≤ term (cut v) (List.finRange r) i := by
    rcases lt_or_ge i r with hi | hi
    · rw [cut_term v hi]
      exact h.pos i
    rw [term_out hi]
  have hout (i : ℕ) (hi : r ≤ i) :
      acc (cut v) (List.finRange r) i ≤ d := by
    rw [cut_acc,min_eq_right hi]
    linarith only [h.square r,h.pos r]
  refine ⟨hpos,?_,?_,?_,?_⟩
  · intro i
    rcases lt_or_ge i r with hi | hi
    · rw [cut_term v hi]
      exact h.cap i
    rw [term_out hi]
    norm_num [z]
  · intro i j hij
    rcases lt_or_ge j r with hj | hj
    · rw [cut_term v hj,cut_term v (hij.trans_lt hj)]
      exact h.mono hij
    rw [term_out hj]
    exact hpos i
  · intro i
    rcases lt_or_ge i r with hi | hi
    · rw [cut_acc,min_eq_left hi.le,cut_term v hi]
      exact h.square i
    rw [term_out hi,mul_zero,add_zero]
    exact hout i hi
  intro i ho
  rcases lt_or_ge i r with hi | hi
  · rw [cut_acc,min_eq_left hi.le,cut_term v hi]
    exact h.cube i ho
  rw [term_out hi,mul_zero,add_zero]
  exact hout i hi

theorem cut_safe (h : safe A v) : safe A (cut v) := by
  intro i hi
  have he : (fun j : Fin (α i) => term (cut v) (List.finRange r) j.val) =
      (fun j : Fin (α i) => term v (List.finRange (r+1)) j.val) :=
    funext fun j => cut_term v (j.isLt.trans_le hi)
  rw [he]
  exact h i (hi.trans (Nat.le_succ _))

theorem cut_packed (h : Packed (cut v) (List.finRange r) 0 ν) :
    Packed v ((List.finRange (r+1)).take r) 0 ν := by
  rw [take_succ_fin]
  exact packed_push Fin.castSucc v h

end

theorem Resolves.packed (h : Resolves d A) (hd : d+1/100000 ≤ 58249/100000)
    (hν : 333/1000 ≤ ν) (hν' : ν ≤ 1/2) {v : Fin r → ℝ}
    (hp : Bins.Profile (d+1/100000) v (List.finRange r))
    (hs : safe A v) : Packed v (List.finRange r) 0 ν := by
  induction r with
  | zero =>
    rw [List.finRange_zero]
    exact ⟨[],[],[],[],List.Perm.nil,by rw [mass_nil]; linarith only [hν],
      by rw [mass_nil]; norm_num,by simp⟩
  | succ r ih =>
    have hb := cut_packed (ih (cut_profile hp) (cut_safe hs))
    by_cases hz : Obstruction v (List.finRange (r+1)) 0 r
    · obtain ⟨hr,he,_⟩ := odd_only hd hp hz
      exact h hr he v ν hν hν' hp hs hz hb
    have hn := le_of_not_gt (show ¬ (582885/1000000:ℝ) <
      0 + acc v (List.finRange (r+1)) r + 5/2*term v (List.finRange (r+1)) r from hz)
    rw [term_fin (Nat.lt_succ_self r)] at hn
    rw [fin_last r]
    exact hb.step hn

theorem Resolves.geometry (h : Resolves d A) (hd : d+1/100000 ≤ 58249/100000) :
    Bins.SafeGeometry d Bins.wideGate (safe A) := by
  intro r v ν hν hν' hp hs _
  exact flexible_wide (profile_nonneg hp) hν' ((profile_total hp).trans hd)
    (h.packed hd hν hν' hp hs).flexible

end WangS2.Repair
end

end

section

/-! Common entry point. The finite list of rows, the geometry of
the remaining profiles, and the price are the only numerical inputs. -/
noncomputable section
namespace WangS2.Repair
open Finset Goldbach.Dyadic2k.HighModulus
open WangS2.Bins (SafeGeometry wideGate eventual_wide)
open WangS7 (hybridShape hybrid_stable hybrid_square)

variable {ι : Type*} [Fintype ι] {α : ι → ℕ}
    {A : ∀ i, (Fin (α i) → ℝ) → Prop} {X : ι → Scale} {M : ι → ℝ}

theorem split_row {r : ℕ} {a : (Fin r → ℝ) → Prop} {x : Scale} {m : ℝ}
    (hf : Fit (row a) x m) (hp : Low x ∨ Pack wideGate x a) :
    Split hybridShape (row a) x :=
  hp.elim (low_split hf) (fun h => split_high (row_fixed a) (row_tagged a) h eventual_wide hf)

theorem assemble {d : ℝ} (hgrh : DirichletGRH) (hd : 49/100 ≤ d)
    (hd' : 1/100000+d ≤ WangS7.limit) (ho : ∀ i, Odd (α i))
    (hg : SafeGeometry d wideGate (safe A))
    (hf : ∀ i, Fit (row (A i)) (X i) (M i))
    (hp : ∀ i, Low (X i) ∨ Pack wideGate (X i) (A i))
    (hc : goal + (∑ i, 4 / (3*(X i).u) * M i) ≤ WangS2.rate d) :
    SiftedLower := by
  have hsp := fun i => split_row (hf i) (hp i)
  exact Bins.finish hd hd' hc (bad_odd A ho) (bad_matches_eventually A ho) hg
    eventual_wide (Bins.uniform hgrh hybrid_square hybrid_stable)
    (paid ((by norm_num [z] : z < 49/100).trans_le hd) (bad_odd A ho) (bad_covers A)
      hf (WangS7.hybrid_lower hgrh) hsp le_rfl)

theorem assemble_5824 (hgrh : DirichletGRH) (ho : ∀ i, Odd (α i))
    (hg : SafeGeometry (5824/10000) wideGate (safe A))
    (hf : ∀ i, Fit (row (A i)) (X i) (M i))
    (hp : ∀ i, Low (X i) ∨ Pack wideGate (X i) (A i))
    (hc : (∑ i, 4 / (3*(X i).u) * M i) ≤ 144016/10000000) :
    SiftedLower :=
  assemble hgrh (by norm_num) (by norm_num [WangS7.limit]) ho hg hf hp
    ((add_le_add le_rfl hc).trans margin_5824)

end WangS2.Repair
end

end

section

/-! Adapted from WangS3.Geometry.repair_with_slack, bgeo.Repair.
Relax x ≤ .0786 to p + 2.5x ≤ .621825 using the actual total p.
All other coefficients are those of the original repair argument. -/
noncomputable section
namespace WangS2.Extended
open WangS1.Split WangS3.Geometry

variable {α : Type*} {v : α → ℝ} {xs ys : List α} {m ν : ℝ} {x : α}

theorem repair_slack (hp : Packed v xs m ν)
    (hs : m + mass v xs + 2*v x ≤ 5825/10000)
    (hx : m + mass v xs + 5/2*v x ≤ 621825/1000000)
    (ha : mass v ys ≤ 19/10000 + 6 * (5825/10000 - (m + mass v xs + 2*v x)))
    (hy : m + mass v xs + v x + 5/2*mass v ys ≤ 582885/1000000) :
    Flexible v ((xs ++ [x]) ++ ys) m ν := by
  by_cases h : Packed v (xs ++ [x]) m ν
  · apply Packed.flexible
    apply h.bundle
    rw [mass_append,mass_cons,mass_nil]
    linarith only [hs,hy]
  obtain ⟨q,w,t,u,hp,hq,hg,hc⟩ := hp
  have hsum : mass v xs = mass v q + (mass v w + (mass v t + mass v u)) := by
    have he : mass v xs = mass v (q ++ (w ++ (t ++ u))) := (hp.map v).sum_eq
    simpa only [mass_append] using he
  have hp' : (xs ++ [x]).Perm (x :: (q ++ (w ++ (t ++ u)))) :=
    List.perm_append_comm.trans (hp.append_left [x])
  have hb := le_max_right 0 (49997/100000 - ν)
  have hA : ν - 135/1000000 < m + mass v q + v x := by
    by_contra! hh
    exact h ⟨x::q,w,t,u,hp',by rw [mass_cons]; linarith only [hh],hg,hc⟩
  have hG : 8305/100000 < mass v u + mass v t/2 + v x := by
    by_contra! hh
    refine h ⟨q,w,t,x::u,?_,hq,by rw [mass_cons]; linarith only [hh],hc⟩
    apply hp'.trans
    simpa only [List.append_assoc] using
      (List.perm_middle (a:=x) (l₁:=q++w++t) (l₂:=u)).symm
  have hC : max 0 (49997/100000 - ν) < mass v w + mass v t/2 + v x := by
    by_contra! hh
    exact h ⟨q,x::w,t,u,hp'.trans List.perm_middle.symm,hq,hg,
      by rw [mass_cons]; linarith only [hh]⟩
  have join (b c : List α) (he : (xs ++ [x]).Perm (q ++ (w ++ (b ++ c)))) :
      ((xs ++ [x]) ++ ys).Perm ((q++ys) ++ (w ++ (b ++ c))) := by
    apply (he.append_right ys).trans
    simpa only [List.append_assoc] using
      (List.perm_append_comm (l₁:=w ++ (b ++ c)) (l₂:=ys)).append_left q
  by_cases hT : mass v w + mass v t/2 + v x/2 ≤ max 0 (49997/100000 - ν)
  · have ht : (xs ++ [x]).Perm (q ++ (w ++ ((x::t) ++ u))) := by
      apply hp'.trans
      simpa only [List.append_assoc,List.cons_append] using
        (List.perm_middle (a:=x) (l₁:=q++w) (l₂:=t++u)).symm
    have hB : 8305/100000 < mass v u + mass v t/2 + v x/2 := by
      by_contra! hh
      exact h ⟨q,w,x::t,u,ht,hq,by rw [mass_cons]; linarith only [hh],
        by rw [mass_cons]; linarith only [hT]⟩
    refine ⟨q++ys,w,x::t,u,join _ _ ht,?_,by rw [mass_cons]; linarith only [hT],
      Or.inr ⟨?_,?_,?_⟩⟩
    · rw [mass_append]
      linarith only [hs,hy,hsum,hB,hC,hb,hg]
    · rw [mass_cons]
      linarith only [hs,hsum,hA,hC,hb,hx]
    · rw [mass_cons]
      linarith only [hs,hsum,hA]
    simp only [mass_append,mass_cons,mass_nil]
    linarith only [hs,hsum,hA,hC,hb,ha]
  have ht : (xs ++ [x]).Perm (q ++ (w ++ (t ++ (x::u)))) := by
    apply hp'.trans
    simpa only [List.append_assoc] using
      (List.perm_middle (a:=x) (l₁:=q++w++t) (l₂:=u)).symm
  refine ⟨q++ys,w,t,x::u,join _ _ ht,?_,hc,Or.inr ⟨?_,?_,?_⟩⟩
  · rw [mass_append]
    linarith only [hs,hy,hsum,hG,hT,hb,hg]
  · rw [mass_cons]
    linarith only [hs,hsum,hA,hT,hb,hx]
  · rw [mass_cons]
    linarith only [hs,hsum,hA]
  simp only [mass_append,mass_cons,mass_nil]
  linarith only [hs,hsum,hA,hT,hb,ha]
end WangS2.Extended

namespace WangS2.Repair
open WangS3.Geometry
open WangS1.Split (acc term term_fin mass_append mass_cons mass_nil)

variable {r n : ℕ} {d ν b : ℝ} {X : Scale}

def Bundle (v : Fin n → ℝ) (b : ℝ) : Prop :=
  let T := ∑ i, v i
  let x := term v (List.finRange n) (n-1)
  T + 3/2*x ≤ 621825/1000000 ∧
  b ≤ 19/10000 + 6*(5825/10000 - (T+x)) ∧
  T + 5/2*b ≤ 582885/1000000 ∧ T+b ≤ 58249/100000

theorem row_mass (v : Fin r → ℝ) :
    WangS1.Split.mass v (List.finRange r) = ∑ i, v i := by
  have h := WangS1.Split.acc_fin (v := v) (i := r) le_rfl
  rw [acc,List.take_of_length_le (by simp)] at h
  simpa [WangS1.Split.initial] using h

def Explicit (v : Fin n → ℝ) (b : ℝ) : Prop :=
  (∑ i, v i) + b ≤ 58249/100000 ∧
  ∀ ν : ℝ, 333/1000 ≤ ν → ν ≤ 1/2 →
    Flexible (Fin.snoc (α := fun _ => ℝ) v b) (List.finRange (n+1)) 0 ν

theorem snoc_mass (v : Fin n → ℝ) (b : ℝ) :
    WangS1.Split.mass (Fin.snoc (α := fun _ => ℝ) v b) (List.finRange (n+1)) =
      (∑ i, v i) + b := by
  rw [fin_last n,take_succ_fin,mass_append,mass_cons,mass_nil,add_zero,Fin.snoc_last,
    mass_push,← row_mass]
  simp only [Fin.snoc_castSucc]

theorem explicit_wide {v : Fin n → ℝ} (hv : ∀ j, 0 ≤ v j)
    (hν : 333/1000 ≤ ν) (hν' : ν ≤ 1/2) (he : Explicit v X.b) :
    Bins.Packed Bins.wideGate (Fin.snoc (α := fun _ => ℝ) v X.b)
      (List.finRange (n+1)) ν := by
  apply flexible_wide _ hν' _ (he.2 ν hν hν')
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Fin.snoc_last]
      linarith only [X.hu,X.hg]
    rw [Fin.snoc_castSucc]
    exact hv j
  rw [snoc_mass]
  exact he.1

theorem pack_of_explicit {A : (Fin n → ℝ) → Prop}
    (hp : ∀ v, A v → ∀ j, 0 ≤ v j) (he : ∀ v, A v → Explicit v X.b) :
    Pack Bins.wideGate X A := by
  intro v h ν hν hν' _
  exact explicit_wide (hp v h) hν hν' (he v h)

theorem bundle_pack {v : Fin (r+1) → ℝ} (hd : d ≤ 58249/100000)
    (h : Bins.Profile d v (List.finRange (r+1))) (hν : ν ≤ 1/2)
    (hb : Bundle v X.b)
    (hp : Packed v ((List.finRange (r+1)).take r) 0 ν) :
    Bins.Packed Bins.wideGate (Fin.snoc (α := fun _ => ℝ) v X.b)
      (List.finRange (r+1+1)) ν := by
  let y := Fin.snoc (α := fun _ => ℝ) v X.b
  let l := (List.finRange (r+1)).take r
  let j := Fin.last r
  have hl : l ++ [j] = List.finRange (r+1) := (fin_last r).symm
  have hs : WangS1.Split.mass v l + v j = ∑ i, v i := by
    rw [← row_mass,← hl,mass_append,mass_cons,mass_nil,add_zero]
  obtain ⟨hx,ha,hy,ht⟩ := hb
  have heq : term v (List.finRange (r+1)) (r+1-1) = v j := term_fin (Nat.lt_succ_self r)
  rw [heq] at hx ha
  have hb0 : 0 < X.b := by linarith only [X.hg,X.hu]
  have he : WangS1.Split.mass v l + 2*v j ≤ 5825/10000 := by
    have hn := h.square r
    rw [term_fin (Nat.lt_succ_self r)] at hn
    exact hn.trans (hd.trans (by norm_num))
  have hfir : (fun i : Fin (r+1) => y i.castSucc) = v := by
    funext i
    unfold y
    rw [Fin.snoc_castSucc]
  have hlast : y (Fin.last (r+1)) = X.b := by unfold y; rw [Fin.snoc_last]
  have hmap : WangS1.Split.mass y (l.map Fin.castSucc) = WangS1.Split.mass v l := by
    rw [mass_push,hfir]
  have hcast : y j.castSucc = v j := congrFun hfir j
  have htot : List.finRange (r+1+1) =
      ((l.map Fin.castSucc) ++ [j.castSucc]) ++ [Fin.last (r+1)] := by
    rw [fin_last (r+1),take_succ_fin,← hl,List.map_append,List.map_singleton]
  have hpos (i : Fin (r+1+1)) : 0 ≤ y i := by
    refine Fin.lastCases (by rw [hlast]; exact hb0.le) (fun t => ?_) i
    rw [show y t.castSucc = v t from congrFun hfir t]
    exact profile_nonneg h t
  refine flexible_wide (v := y) hpos hν (by rw [show y = Fin.snoc (α := fun _ => ℝ) v X.b from rfl, snoc_mass]; exact ht) ?_
  rw [htot]
  have hpush : Packed y (l.map Fin.castSucc) 0 ν :=
    packed_push Fin.castSucc y (by rw [hfir]; exact hp)
  refine Extended.repair_slack hpush ?_ ?_ ?_ ?_
  · rw [hmap,hcast,zero_add]
    exact he
  · rw [hmap,hcast]
    change (∑ i, v i) + 3/2*v j ≤ _ at hx
    linarith only [hx,hs]
  · rw [hmap,hcast,mass_cons,mass_nil,hlast]
    change X.b ≤ 19/10000 + 6*(5825/10000 - ((∑ i, v i)+v j)) at ha
    linarith only [ha,hs]
  rw [hmap,hcast,mass_cons,mass_nil,hlast]
  linarith only [hy,hs]

end WangS2.Repair
end

end

section

/-! Retain just the first exceptional length of each profile. This
makes the shorter initial segment available for the ordinary packing proof.
All tariff bounds for the original rows still apply. -/
noncomputable section
namespace WangS2.Repair
open WangS3.Geometry Finset Filter WangSieve
open WangS1.Split (term term_fin)
open Goldbach.Dyadic2k.HighModulus

variable {ι : Type*} {α : ι → ℕ} {A : ∀ i, (Fin (α i) → ℝ) → Prop}
    {X : ι → Scale} {M : ι → ℝ} {n r : ℕ} {d : ℝ}

def Earlier (A : ∀ i, (Fin (α i) → ℝ) → Prop) (v : Fin r → ℝ) : Prop :=
  ∀ j, α j < r → ¬ A j (fun i => term v (List.finRange r) i.val)

def trim (d : ℝ) (A : ∀ i, (Fin (α i) → ℝ) → Prop)
    (i : ι) (v : Fin (α i) → ℝ) : Prop :=
  A i v ∧ Bins.Profile (d+1/100000) v (List.finRange (α i)) ∧ Earlier A v

theorem earlier_cut {v : Fin (r+1) → ℝ} :
    Earlier A v ↔ safe A (cut v) := by
  have he (j : ι) (hj : α j ≤ r) :
      (fun i : Fin (α j) => term (cut v) (List.finRange r) i.val) =
      (fun i : Fin (α j) => term v (List.finRange (r+1)) i.val) :=
    funext fun i => cut_term v (i.isLt.trans_le hj)
  constructor
  · intro h j hj
    rw [he j hj]
    exact h j (Nat.lt_succ_of_le hj)
  intro h j hj
  rw [← he j (Nat.le_of_lt_succ hj)]
  exact h j (Nat.le_of_lt_succ hj)

theorem safe_by_length {v : Fin r → ℝ}
    (h : safe (trim d A) v) (hp : Bins.Profile (d+1/100000) v (List.finRange r))
    (he : Earlier A v) : safe A v := by
  intro i hi
  rcases hi.eq_or_lt with hi | hi
  · subst r
    intro hh
    apply h i le_rfl
    have hh' : (fun j : Fin (α i) => term v (List.finRange (α i)) j.val) = v :=
      funext fun j => term_fin j.isLt
    rw [hh'] at hh ⊢
    exact ⟨hh,hp,he⟩
  exact he i hi

theorem safe_trim {v : Fin r → ℝ} (h : safe (trim d A) v)
    (hp : Bins.Profile (d+1/100000) v (List.finRange r)) : safe A v := by
  induction r with
  | zero => exact safe_by_length h hp (fun _ hj => False.elim (Nat.not_lt_zero _ hj))
  | succ r ih =>
    exact safe_by_length h hp (earlier_cut.mpr (ih (cut_safe h) (cut_profile hp)))

theorem Resolves.trimmed (h : Resolves d A) : Resolves d (trim d A) := by
  intro i hi he v ν hν hν' hp hs
  exact h hi he v ν hν hν' hp (safe_trim hs hp)

theorem Fit.subset {R R' : Row} {x : Scale} {m : ℝ}
    (hf : Fit R x m) (hsub : ∀ k s, R' k s → R k s) : Fit R' x m := by
  filter_upwards [hf] with k hk N hlo hup η
  obtain ⟨hl,hu⟩ := hk N hlo hup η
  have hs : sets R' k N η ⊆ sets R k N η := by
    intro s h
    exact mem_badSets.mpr ⟨(mem_badSets.mp h).1,hsub k s (mem_badSets.mp h).2⟩
  refine ⟨fun s h => hl s (hs h),le_trans ?_ hu⟩
  apply sum_le_sum_of_subset_of_nonneg hs
  intro s hs _
  exact prod_nonneg fun p hp => (phiWeight_bounds (band_gt ((mem_badSets.mp hs).1 hp)).2).1

theorem fit_trim {i : ι} {x : Scale} {m : ℝ} (hf : Fit (row (A i)) x m) :
    Fit (row (trim d A i)) x m := by
  apply hf.subset
  rintro k s ⟨y,hy,hs,h⟩
  exact ⟨y,hy,hs,h.1⟩

theorem Resolves.pack_row (h : Resolves d A) (hd : d+1/100000 ≤ 58249/100000)
    {v : Fin n → ℝ} {x : Scale} (hn : 0 < n)
    (hp : Bins.Profile (d+1/100000) v (List.finRange n)) (he : Earlier A v)
    (hb : Bundle v x.b ∨ Explicit v x.b) {ν : ℝ} (hν : 333/1000 ≤ ν) (hν' : ν ≤ 1/2) :
    Bins.Packed Bins.wideGate (Fin.snoc (α := fun _ => ℝ) v x.b) (List.finRange (n+1)) ν := by
  rcases hb with hb | hb
  · cases n with
    | zero => exact False.elim (Nat.lt_irrefl _ hn)
    | succ n =>
      apply bundle_pack hd hp hν' hb
      exact cut_packed (h.packed hd hν hν' (cut_profile hp) (earlier_cut.mp he))
  exact explicit_wide (profile_nonneg hp) hν hν' hb

def Priced (d : ℝ) (A : ∀ i, (Fin (α i) → ℝ) → Prop) (X : ι → Scale) (i : ι) :=
  Low (X i) ∨ ∀ v, trim d A i v → Bundle v (X i).b ∨ Explicit v (X i).b

theorem Resolves.price (h : Resolves d A) (hd : d+1/100000 ≤ 58249/100000)
    (ho : ∀ i, Odd (α i)) (hp : ∀ i, Priced d A X i) (i : ι) :
    Low (X i) ∨ Pack Bins.wideGate (X i) (trim d A i) := by
  rcases hp i with hl | hb
  · exact Or.inl hl
  right
  intro v hv ν hν hν' _
  exact h.pack_row hd (ho i).pos hv.2.1 hv.2.2 (hb v hv) hν hν'

theorem assemble_trimmed [Fintype ι] (hgrh : DirichletGRH) (ho : ∀ i, Odd (α i))
    (hg : Resolves (5824/10000) A)
    (hf : ∀ i, Fit (row (A i)) (X i) (M i))
    (hp : ∀ i, Priced (5824/10000) A X i)
    (hc : (∑ i, 4 / (3*(X i).u) * M i) ≤ 144016/10000000) :
    SiftedLower :=
  assemble_5824 hgrh ho (Resolves.geometry (Resolves.trimmed hg) (by norm_num)) (fun i => fit_trim (hf i))
    (hg.price (by norm_num) ho hp) hc

end WangS2.Repair
end

end

section

/-! Reclaim a density product on the first deleted odd initial segment.
Adapted to the lower sieve from Wang S7 esieve.Avoid, Reserve and
SavingMass, which refine WangSieve.weight_nonneg (Apache-2.0). -/
noncomputable section
namespace WangS2.Save
open Finset WangSieve Dyadic2k.RI Filter
open scoped Classical
variable {Q L S : Finset ℕ} {p q D : ℕ}

def avg (Q : Finset ℕ) (g : ℕ → ℝ) (f : Finset ℕ → ℝ) :=
  ∑ S ∈ Q.powerset, f S * ∏ p ∈ S, g p

theorem avg_insert (hp : p ∉ Q) (g : ℕ → ℝ) (f : Finset ℕ → ℝ) :
    avg (insert p Q) g f =
      (1-g p)*avg Q g f + g p*avg Q g (fun S => f S + f (insert p S)) := by
  unfold avg
  rw [sum_powerset_insert hp,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun S hS => ?_
  rw [prod_insert (show p ∉ S from fun h => hp (mem_powerset.mp hS h))]
  ring

theorem avoid (g : ℕ → ℝ) (f u : Finset ℕ → ℝ)
    (hl : L ⊆ Q) (hg : ∀ p ∈ Q, 0 ≤ g p ∧ g p ≤ 1)
    (hf : ∀ S ⊆ Q, 0 ≤ ∑ s ∈ S.powerset, f s)
    (hdis : ∀ S ⊆ Q, Disjoint S L → (∑ s ∈ S.powerset, u s) ≤ ∑ s ∈ S.powerset, f s)
    (hu : ∀ s ⊆ Q, u s ≠ 0 → Disjoint s L) :
    (∏ p ∈ L, (1-g p)) * avg Q g u ≤ avg Q g f := by
  induction L using Finset.induction_on generalizing Q with
  | empty =>
    have h := weight_nonneg Q g hg (fun s => f s - u s) (fun S hs => by
      rw [sum_sub_distrib]
      exact sub_nonneg.mpr (hdis S hs (disjoint_empty_right _)))
    simpa only [prod_empty,one_mul,avg,sub_mul,sum_sub_distrib,sub_nonneg] using h
  | @insert p L hp ih =>
    have hpQ := hl (mem_insert_self _ _)
    have hs : L ⊆ Q.erase p := by
      intro q hq
      exact mem_erase.mpr ⟨fun h => hp (h ▸ hq),hl (mem_insert_of_mem hq)⟩
    have he := erase_subset p Q
    have hg' := fun q hq => hg q (he hq)
    have h₁ := ih hs hg' (fun S hS => hf S (hS.trans he)) (by
      intro S hS hd
      exact hdis S (hS.trans he) (disjoint_insert_right.mpr
        ⟨fun h => notMem_erase _ _ (hS h),hd⟩))
      (fun S hS h => (hu S (hS.trans he) h).mono_right (subset_insert _ _))
    have h₂ : 0 ≤ avg (Q.erase p) g (fun S => f S + f (insert p S)) := by
      refine weight_nonneg _ _ hg' _ ?_
      intro S hS
      have h := hf (insert p S) (insert_subset hpQ (hS.trans he))
      rwa [sum_powerset_insert (show p ∉ S from fun h => notMem_erase _ _ (hS h)),
        ← sum_add_distrib] at h
    have h₃ : avg Q g u = avg (Q.erase p) g u := by
      unfold avg
      conv => lhs; rw [← insert_erase hpQ,sum_powerset_insert (notMem_erase p Q)]
      rw [add_eq_left]
      refine sum_eq_zero fun S hS => ?_
      have hz : u (insert p S) = 0 := by
        by_contra h
        have hbad := hu _ (insert_subset hpQ ((mem_powerset.mp hS).trans he)) h
        exact disjoint_left.mp hbad (mem_insert_self _ _) (mem_insert_self _ _)
      rw [hz,zero_mul]
    rw [h₃,prod_insert hp,mul_assoc]
    conv => rhs; rw [← insert_erase hpQ,avg_insert (notMem_erase p Q)]
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr (hg p hpQ).2))
      (mul_nonneg (hg p hpQ).1 h₂)

variable {B : Fin 4 → Finset ℕ → Prop} {A : Finset (Finset ℕ)}

structure Reserve (Q L : Finset ℕ) (D : ℕ) (B : Fin 4 → Finset ℕ → Prop)
    (A : Finset (Finset ℕ)) : Prop where
  low : L ⊆ Q
  depth : ∀ i s, B i s → s.Nonempty
  sub : ∀ s ∈ A, s ⊆ Q
  omitSmall : ∀ s ∈ A, Disjoint s L
  size : ∀ s ∈ A, Odd s.card
  first : ∀ s ∈ A, ∀ p ∈ s, ∀ i, B i (s.filter (fun z => p ≤ z)) → s.filter (fun z => p ≤ z) = s
  deleted : ∀ s ∈ A, ∃ i, B i s
  live : ∀ s ∈ A, lowerRosserSetWeight D s = -1
  stop : ∀ s ∈ A, ∀ p ∈ Q, p ∉ L → D ≤ (s.prod id) * p^3

def diff (B : Fin 4 → Finset ℕ → Prop) (D : ℕ) (s : Finset ℕ) :=
  mask B (lowerRosserSetWeight D) s - lowerRosserSetWeight D s

def grant (A : Finset (Finset ℕ)) (s : Finset ℕ) : ℝ :=
  if s ∈ A then 1 else 0

theorem Reserve.ne (h : Reserve Q L D B A) (hs : S ∈ A) : S.Nonempty := by
  obtain ⟨i,hi⟩ := h.deleted _ hs
  exact h.depth i S hi

theorem Reserve.covered (h : Reserve Q L D B A) (hs : S ∈ A) : Covered B S := by
  obtain ⟨i,hi⟩ := h.deleted _ hs
  have hn := h.ne hs
  refine ⟨S.min' hn,S.min'_mem hn,i,?_⟩
  rwa [filter_eq_self.mpr (fun p hp => S.min'_le p hp)]

theorem Reserve.no_early (h : Reserve Q L D B A) (hs : insert p S ∈ A)
    (hmin : ∀ q ∈ S, p < q) : ¬ Covered B S := by
  rintro ⟨q,hq,i,hb⟩
  have ht := hmin q hq
  have he : (insert p S).filter (fun z => q ≤ z) = S.filter (fun z => q ≤ z) := by
    rw [filter_insert, ite_eq_right ht.not_ge]
  rw [← he] at hb
  have hm : p ∈ (insert p S).filter (fun z => q ≤ z) := by
    rw [h.first _ hs q (mem_insert_of_mem hq) i hb]
    exact mem_insert_self _ _
  exact ht.not_ge (mem_filter.mp hm).2

theorem Reserve.unit (h : Reserve Q L D B A) (hs : S ∈ A) :
    diff B D S = 1 := by
  simp [diff,mask,h.covered hs,h.live S hs]

theorem Reserve.no_next (h : Reserve Q L D B A) (hs : S ∈ A)
    (hp : p ∈ Q) (hL : p ∉ L) (hmin : ∀ q ∈ S, p < q) :
    lowerRosserSetWeight D (insert p S) = 0 := by
  have hpn : p ∉ S := fun t => (hmin p t).false
  have he : (insert p S).filter (fun q => p ≤ q) = insert p S := by
    refine filter_eq_self.mpr fun q hq => ?_
    rcases mem_insert.mp hq with rfl|hm
    · exact le_rfl
    · exact (hmin _ hm).le
  have hn : ¬LowerRosserAdmissibleSet D (insert p S) := by
    intro hc
    have hh := hc p (mem_insert_self _ _) (by rw [he,card_insert_of_notMem hpn]; exact (h.size S hs).add_one)
    rw [he,prod_insert hpn,id,show p * S.prod id * p^2 = S.prod id * p^3 by ring] at hh
    exact hh.not_ge (h.stop S hs p hp hL)
  simp [lowerRosserSetWeight,hn]

theorem Reserve.pair (h : Reserve Q L D B A)
    (hd : MaskData B Q (lowerRosserSetWeight D)) (hs : S ⊆ Q)
    (hp : p ∈ Q) (hL : p ∉ L) (hmin : ∀ q ∈ S, p < q) :
    grant A S + grant A (insert p S) ≤ diff B D S + diff B D (insert p S) := by
  by_cases ha : S ∈ A
  · have hb : insert p S ∉ A := by
      intro hb
      exact h.no_early hb hmin (h.covered ha)
    have h₀ := h.no_next ha hp hL hmin
    rw [h.unit ha]
    simp [diff,mask,grant,ha,hb,h₀]
  by_cases hb : insert p S ∈ A
  · have h₀ := h.no_early hb hmin
    rw [h.unit hb]
    simp [grant,ha,hb,diff,mask,h₀]
  simp only [grant,ite_eq_right ha,ite_eq_right hb,diff]
  linarith only [hd.before_le_mask hp hs hmin]

theorem Reserve.gain (h : Reserve Q L D B A)
    (hd : MaskData B Q (lowerRosserSetWeight D)) (hs : S ⊆ Q)
    (hl : Disjoint S L) :
    (∑ s ∈ S.powerset, grant A s) ≤ ∑ s ∈ S.powerset, diff B D s := by
  rcases S.eq_empty_or_nonempty with rfl|hne
  · have h₀ : ∅ ∉ A := fun h' => not_nonempty_empty (h.ne h')
    simp [diff,mask,grant,h₀,Covered]
  let p := S.min' hne
  have hp : p ∈ S := S.min'_mem hne
  rw [← insert_erase hp,sum_powerset_insert (notMem_erase p S),
    sum_powerset_insert (notMem_erase p S),← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun s hs' => h.pair hd
    ((mem_powerset.mp hs').trans ((erase_subset p S).trans hs))
    (hs hp) (disjoint_left.mp hl hp) ?_
  intro q hq
  obtain ⟨hqp,hqS⟩ := mem_erase.mp (mem_powerset.mp hs' hq)
  exact lt_of_le_of_ne (S.min'_le _ hqS) hqp.symm

theorem Reserve.average (h : Reserve Q L D B A)
    (hd : MaskData B Q (lowerRosserSetWeight D))
    (hg : ∀ p ∈ Q, 0 ≤ phiWeight p ∧ phiWeight p ≤ 1) :
    rosserDensityProduct L * (∑ S ∈ A, ∏ p ∈ S, phiWeight p) ≤ avg Q phiWeight (diff B D) := by
  have hh : (Q.powerset.filter (· ∈ A)) = A := by
    ext s
    exact ⟨fun ht => (mem_filter.mp ht).2,fun ha =>
      mem_filter.mpr ⟨mem_powerset.mpr (h.sub s ha),ha⟩⟩
  have he : avg Q phiWeight (grant A) = ∑ s ∈ A, ∏ p ∈ s, phiWeight p := by
    simp only [avg,grant,ite_mul,one_mul,zero_mul,← sum_filter,hh]
  rw [← he]
  refine avoid phiWeight (diff B D) (grant A) h.low hg ?_
    (fun _ hs hl => h.gain hd hs hl) ?_
  · intro S hs
    simp only [diff,sum_sub_distrib]
    exact sub_nonneg.mpr (hd.before_sum_le_mask hs)
  · intro s _ hs
    exact h.omitSmall s (by by_contra ha; exact hs (ite_eq_right ha))

end WangS2.Save
end

end

section

/-! Sum the gains for a family of disjoint, first deleted odd rows.
Adapted from Wang S7 esieve.Many and MultiGain, Apache-2.0. -/
noncomputable section
namespace WangS2.Save
open Finset WangSieve Dyadic2k.RI Filter
open scoped Classical
variable {Q L S : Finset ℕ} {p q D : ℕ}

variable {ι : Type*} [Fintype ι] {B : Fin 4 → Finset ℕ → Prop}
    {A : ι → Finset (Finset ℕ)} {C : ι → Finset ℕ}

def fee (A : Finset (Finset ℕ)) (_ : Fin 4) (S : Finset ℕ) : Prop := S ∈ A

structure Many (Q : Finset ℕ) (D : ℕ) (B : Fin 4 → Finset ℕ → Prop)
    (A : ι → Finset (Finset ℕ)) (C : ι → Finset ℕ) : Prop where
  rows : ∀ i, Reserve Q (C i) D B (A i)
  separate : ∀ i j s, s ∈ A i → s ∈ A j → i = j

theorem Many.row (h : Many Q D B A C) (i : ι) :
    Reserve Q (C i) D (fee (A i)) (A i) := by
  have r := h.rows i
  refine ⟨r.low,fun _ _ hs => r.ne hs,r.sub,r.omitSmall,r.size,?_,fun _ hs => ⟨0,hs⟩,
    r.live,r.stop⟩
  intro s hs p hp _ hb
  obtain ⟨i,hi⟩ := r.deleted _ hb
  exact r.first s hs p hp i hi

theorem Many.mem (h : Many Q D B A C) {i : ι} (hi : Covered (fee (A i)) S) :
    Covered B S := by
  obtain ⟨p,hp,_,ha⟩ := hi
  obtain ⟨j,hj⟩ := (h.rows i).deleted _ ha
  exact ⟨p,hp,j,hj⟩

theorem Many.compare (h : Many Q D B A C) {i j : ι} (hq : q ∈ S) (hpq : p ≤ q)
    (ha : S.filter (fun z => p ≤ z) ∈ A i) (hb : S.filter (fun z => q ≤ z) ∈ A j) :
    S.filter (fun z => q ≤ z) = S.filter (fun z => p ≤ z) := by
  have he : (S.filter (fun z => p ≤ z)).filter (fun z => q ≤ z) =
      S.filter (fun z => q ≤ z) := by
    ext z
    simp only [mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,hpq.trans h.2⟩,h.2⟩⟩
  obtain ⟨l,hl⟩ := (h.rows j).deleted _ hb
  rw [← he] at hl ⊢
  exact (h.rows i).first _ ha _ (mem_filter.mpr ⟨hq,hpq⟩) _ hl

theorem Many.unique (h : Many Q D B A C) {i j : ι}
    (hi : Covered (fee (A i)) S) (hj : Covered (fee (A j)) S) : i = j := by
  obtain ⟨p,hp,_,ha⟩ := hi
  obtain ⟨q,hq,_,hb⟩ := hj
  have he : S.filter (fun z => p ≤ z) = S.filter (fun z => q ≤ z) := by
    rcases le_total p q with hpq|hqp
    · exact (h.compare hq hpq ha hb).symm
    · exact h.compare hp hqp hb ha
  exact h.separate i j _ ha (he.symm ▸ show _ ∈ A j from hb)

def residual (B : Fin 4 → Finset ℕ → Prop) (D : ℕ) (A : ι → Finset (Finset ℕ)) (s : Finset ℕ) :=
  diff B D s - ∑ i, diff (fee (A i)) D s

theorem Many.zero (h : Many Q D B A C) {i : ι} (hi : Covered (fee (A i)) S) :
    residual B D A S = 0 := by
  unfold residual
  rw [sum_eq_single i]
  · simp [diff,mask,hi,h.mem hi]
  · intro j _ hji
    have hn : ¬Covered (fee (A j)) S := fun hj => hji (h.unique hj hi)
    simp [diff,mask,hn]
  simp

theorem residual_eq (hn : ¬∃ i, Covered (fee (A i)) S) :
    residual B D A S = diff B D S := by
  have hh (i : ι) : ¬ Covered (fee (A i)) S := fun h => hn ⟨i,h⟩
  unfold residual
  rw [sum_eq_zero (fun i _ => show diff (fee (A i)) D S = 0 by simp [diff,mask,hh i]),
    sub_zero]

theorem Many.pair (h : Many Q D B A C)
    (hd : MaskData B Q (lowerRosserSetWeight D)) (hs : S ⊆ Q)
    (hp : p ∈ Q) (hmin : ∀ q ∈ S, p < q) :
    0 ≤ residual B D A S + residual B D A (insert p S) := by
  by_cases hi : ∃ i, Covered (fee (A i)) S
  · obtain ⟨i,hi⟩ := hi
    rw [h.zero hi,h.zero ((covered_insert hmin).mpr (Or.inl hi)),zero_add]
  rw [residual_eq hi]
  by_cases hj : ∃ i, Covered (fee (A i)) (insert p S)
  · obtain ⟨i,hj⟩ := hj
    rw [h.zero hj,add_zero]
    obtain ⟨_,ha⟩ := ((covered_insert hmin).mp hj).resolve_left (fun hh => hi ⟨i,hh⟩)
    have h₀ := (h.rows i).no_early ha hmin
    simp [diff,mask,h₀]
  rw [residual_eq hj]
  unfold diff
  linarith only [hd.before_le_mask hp hs hmin]

theorem Many.nonnegative (h : Many Q D B A C)
    (hd : MaskData B Q (lowerRosserSetWeight D)) (hs : S ⊆ Q) :
    0 ≤ ∑ s ∈ S.powerset, residual B D A s := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp [residual,diff,mask,Covered]
  let p := S.min' hne
  have hp : p ∈ S := S.min'_mem hne
  rw [← insert_erase hp,sum_powerset_insert (notMem_erase p S),← sum_add_distrib]
  refine sum_nonneg fun s hS => h.pair hd
    ((mem_powerset.mp hS).trans ((erase_subset p S).trans hs)) (hs hp) ?_
  intro q hq
  obtain ⟨hqp,hqS⟩ := mem_erase.mp (mem_powerset.mp hS hq)
  exact lt_of_le_of_ne (S.min'_le _ hqS) hqp.symm

theorem Many.average (h : Many Q D B A C) (hp : ∀ p ∈ Q, p.Prime)
    (hd : ∀ p ∈ Q, p < D) (hb : ∀ i s, B i s → Odd s.card)
    (hg : ∀ p ∈ Q, 0 ≤ phiWeight p ∧ phiWeight p ≤ 1) :
    (∑ i, rosserDensityProduct (C i) * (∑ S ∈ A i, ∏ p ∈ S, phiWeight p)) ≤
        avg Q phiWeight (diff B D) := by
  have hf (i : ι) (j) (s) (ha : fee (A i) j s) : Odd s.card := by
    exact (h.rows i).size _ ha
  refine (sum_le_sum (fun i _ => (h.row i).average (lower_mask_data hp hd (hf i)) hg)).trans ?_
  have hh := weight_nonneg Q phiWeight hg (residual B D A)
    (fun _ hs => h.nonnegative (lower_mask_data hp hd hb) hs)
  simp only [residual,sub_mul,sum_sub_distrib,sum_mul,sub_nonneg] at hh
  unfold avg
  rw [sum_comm]
  exact hh

theorem Many.mass (h : Many Q D B A C) (hQ : ∀ p ∈ Q, p.Prime ∧ Odd p)
    (hD : ∀ p ∈ Q, p < D) (hb : ∀ i s, B i s → Odd s.card) :
    oddTotientMass D (rosserArithmeticWeight Q D false) +
      (∑ i, rosserDensityProduct (C i) * (∑ S ∈ A i, ∏ p ∈ S, phiWeight p)) ≤
        oddTotientMass D (goodLower B Q D) := by
  have hp (p) (hq : p ∈ Q) := (hQ p hq).1
  have hg (p) (hq : p ∈ Q) : 0 ≤ phiWeight p ∧ phiWeight p ≤ 1 := by
    have h2 : 2 < p := lt_of_le_of_ne (hp p hq).two_le (by
      rintro rfl
      exact (by decide : ¬Odd (2:ℕ)) (hQ 2 hq).2)
    exact phiWeight_bounds h2
  have hs (n) (hn : rosserArithmeticWeight Q D false n ≠ 0) :
      n ∈ (Q.prod id).divisors ∧ Odd n ∧ n ≤ D := by
    obtain ⟨hd,ho,hl,_⟩ := rosserArithmeticWeight_support _ _ _ hQ hn
    exact ⟨hd,ho,hl.le⟩
  rw [oddMass_on_sets hp _ hs, oddMass_on_sets hp _ (fun n hn => hs n (goodLower_ne_zero hn)), add_comm,← le_sub_iff_add_le,← sum_sub_distrib]
  refine (h.average hp hD hb hg).trans_eq (sum_congr rfl ?_)
  intro s hs'
  have hw := mem_powerset.mp hs'
  rw [diff,good_on_prod hp hw,lower_on_prod hp hw,sub_mul]

end WangS2.Save
end

end

section

/-! Choose one label among the overlapping rows at the first
exceptional length. This choice depends only on the logarithmic bins.
The exact lower Rosser cutoff is imposed separately. -/
noncomputable section
namespace WangS2.Save
open Finset Filter WangSieve Dyadic2k.RI WangS2.Repair
open WangS1.Split (term term_fin topSet top_eq_filter top_card)
open scoped Classical

variable {ι : Type*} [Fintype ι] {α : ι → ℕ}
    {A : ∀ i, (Fin (α i) → ℝ) → Prop} {d : ℝ} {k n r D : ℕ}
    {s : Finset ℕ} {i j : ι} {R : Row}

def chosen (d : ℝ) (A : ∀ i, (Fin (α i) → ℝ) → Prop) (i : ι)
    (v : Fin (α i) → ℝ) : Prop :=
  trim d A i v ∧ ∀ j, α j = α i → Fintype.equivFin ι j < Fintype.equivFin ι i →
    ¬ trim d A j (fun x => term v (List.finRange (α i)) x.val)

def live (D : ℕ) (R : Row) : Row :=
  fun k s => R k s ∧ s.prod id < D ∧ LowerRosserAdmissibleSet D s

theorem live_sub (D : ℕ) (R : Row) : ∀ k s, live D R k s → R k s :=
  fun _ _ h => h.1

theorem chosen_sub (h : row (chosen d A i) k s) : row (trim d A i) k s := by
  obtain ⟨x,hx,hs,h⟩ := h
  exact ⟨x,hx,hs,h.1⟩

theorem chosen_fit {x : Scale} {m : ℝ} (hf : Fit (row (A i)) x m) :
    Fit (row (chosen d A i)) x m :=
  (fit_trim hf).subset (fun _ _ h => chosen_sub h)

theorem chosen_pack {x : Scale} (hp : Pack Bins.wideGate x (trim d A i)) :
    Pack Bins.wideGate x (chosen d A i) := fun v h => hp v h.1

theorem top_all {x : Fin r → ℕ} (_hx : StrictAnti x) : topSet x r = univ.image x := by
  ext p
  simp only [WangS1.Split.mem_top,mem_image]
  exact ⟨fun ⟨j,_,hj⟩ => ⟨j,mem_univ _,hj⟩,fun ⟨j,_,hj⟩ => ⟨j,j.isLt,hj⟩⟩

theorem same_row {x : Fin r → ℕ} (hx : StrictAnti x) (hi : n = r)
    (B : (Fin n → ℝ) → Prop) :
    row B k (univ.image x) ↔
      B (fun j => term (fun t => Bins.bin k (x t)) (List.finRange r) j.val) := by
  subst n
  exact (top_all hx) ▸ (row_initial B k hx le_rfl)

theorem chosen_min (hi : row (chosen d A i) k s)
    (hj : row (trim d A j) k s) : Fintype.equivFin ι i ≤ Fintype.equivFin ι j := by
  have he := (row_fixed _ _ _ hj).symm.trans (row_fixed _ _ _ hi)
  obtain ⟨x,hx,rfl,hi⟩ := hi
  exact le_of_not_gt (fun h => hi.2 j he h ((same_row hx he _).mp hj))

theorem chosen_unique (hi : row (chosen d A i) k s) (hj : row (chosen d A j) k s) :
    i = j :=
  (Fintype.equivFin ι).injective (le_antisymm (chosen_min hi (chosen_sub hj))
    (chosen_min hj (chosen_sub hi)))

theorem chosen_exists (h : ∃ i, row (trim d A i) k s) : ∃ i, row (chosen d A i) k s := by
  let J := univ.filter fun i => row (trim d A i) k s
  have hn : J.Nonempty := by
    obtain ⟨i,hi⟩ := h
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  obtain ⟨i,hi,hm⟩ := exists_min_image J (Fintype.equivFin ι) hn
  obtain ⟨x,hx,hs,ha⟩ := (mem_filter.mp hi).2
  refine ⟨i,x,hx,hs,ha,?_⟩
  intro j hj hlt hh
  have hr := (same_row (k := k) hx hj (trim d A j)).mpr hh
  rw [← hs] at hr
  exact hlt.not_ge (hm j (mem_filter.mpr ⟨mem_univ _,hr⟩))

theorem chosen_first (h : row (chosen d A i) k s) (p : ℕ) (hp : p ∈ s) (l : Fin 4)
    (hh : bad (trim d A) k l (s.filter (fun z => p ≤ z))) :
    s.filter (fun z => p ≤ z) = s := by
  obtain ⟨x,hx,rfl,hv⟩ := h
  obtain ⟨a,_,rfl⟩ := mem_image.mp hp
  rw [← top_eq_filter hx a.isLt] at hh ⊢
  obtain ⟨_,j,hj⟩ := hh
  have he : a.val + 1 = α j := (top_card hx a.isLt).symm.trans (row_fixed _ _ _ hj)
  rcases (show a.val + 1 ≤ α i from a.isLt).eq_or_lt with ha | ha
  · rw [ha,top_all hx]
  rw [he] at hj
  exact False.elim (hv.1.2.2 j (he ▸ ha)
    (((row_initial (trim d A j) k hx (he ▸ ha.le)).mp hj).1))

theorem live_cover (i : Fin 4) (h : bad (trim d A) k i s)
    (hf : lowerRosserSetWeight D s < 0) :
    ∃ j, live D (row (chosen d A j)) k s := by
  obtain ⟨j,hj⟩ := chosen_exists h.2
  refine ⟨j,hj,?_⟩
  by_contra hn
  rw [lowerRosserSetWeight,ite_eq_right hn] at hf
  exact lt_irrefl _ hf

end WangS2.Save
end

/-! A deleted branch enters the correction only when the lower Rosser
weight at its first deleted initial segment is strictly negative. -/
noncomputable section
namespace WangS2.Save
open Finset Filter WangSieve Dyadic2k.RI WangS2.Repair
open scoped Classical
variable {ι : Type*} [Fintype ι]
theorem mask_neg {bad : Bins.Bad} {Q S : Finset ℕ} {f : Finset ℕ → ℝ}
    (h : MaskData bad Q f) (hS : S ⊆ Q) (A : ι → Finset ℕ → Prop) (C : ι → ℝ) (hC : ∀ i, 0 ≤ C i)
    (hcover : ∀ q ∈ S, (∀ p ∈ S, q ≤ p) →
      ∀ i s, s ⊆ S → bad i s → f s < 0 → q ∈ s → ∃ j, A j s ∧ 1 ≤ C j) :
    ∑ s ∈ S.powerset, mask bad f s ≤ (if S = ∅ then (1:ℝ) else 0) +
      ∑ i, ((badSets (fun _ => A i) 0 S).card : ℝ) * C i := by
  let loss := fun s : Finset ℕ => ∑ i, if A i s then C i else 0
  have hl (s : Finset ℕ) : 0 ≤ loss s := by
    apply sum_nonneg
    intro i _
    split
    · exact hC i
    · exact le_rfl
  have heq : ∑ s ∈ S.powerset, loss s =
      ∑ i, ((badSets (fun _ => A i) 0 S).card : ℝ) * C i := by
    unfold loss
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    rfl
  rw [← heq, ← sub_le_iff_le_add, ← sum_sub_distrib]
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp only [powerset_empty, sum_singleton, ite_true]
    have h0 := h.le_one ∅ (empty_subset _)
    have h1 := hl ∅
    rw [mask, ite_eq_right (by simp [Covered])]
    linarith
  rw [ite_eq_right hne.ne_empty]
  let q := S.min' hne
  have hq : q ∈ S := S.min'_mem hne
  have hqmin : ∀ p ∈ S, q ≤ p := fun p hp => S.min'_le p hp
  rw [← insert_erase hq, sum_powerset_insert (notMem_erase q S), ← sum_add_distrib]
  apply sum_nonpos
  intro s hs
  have hs' := mem_powerset.mp hs
  have hsS := hs'.trans (erase_subset q S)
  have hsQ := hsS.trans hS
  have hmin : ∀ p ∈ s, q < p := by
    intro p hp
    obtain ⟨hnep,hpS⟩ := mem_erase.mp (hs' hp)
    exact lt_of_le_of_ne (hqmin p hpS) hnep.symm
  have ha := hl s
  have hb := hl (insert q s)
  by_cases h₁ : Covered bad s
  · have h₂ := (covered_insert hmin).mpr (Or.inl h₁)
    simp only [mask, ite_eq_left h₁, ite_eq_left h₂]
    linarith only [ha, hb]
  · by_cases h₂ : Covered bad (insert q s)
    · obtain ⟨i,hi⟩ := ((covered_insert hmin).mp h₂).resolve_left h₁
      by_cases hf : f (insert q s) < 0
      case neg =>
        simp only [mask,ite_eq_right h₁,ite_eq_left h₂]
        linarith only [ha,hb,h.pair q (hS hq) s hsQ hmin,hf]
      obtain ⟨j,hj,hi1⟩ := hcover q hq hqmin i _ (insert_subset hq hsS) hi hf (mem_insert_self _ _)
      have hi2 : C j ≤ loss (insert q s) := by
        have ht : 0 ≤ (fun i => if A i (insert q s) then C i else 0) := by
          intro i
          simp only [Pi.zero_apply]
          split
          · exact hC i
          · exact le_rfl
        simpa only [ite_eq_left hj] using single_le_sum
          (f := fun i => if A i (insert q s) then C i else 0) (fun i _ => ht i) (mem_univ j)
      simp only [mask, ite_eq_right h₁, ite_eq_left h₂]
      linarith only [ha, hi1, hi2, h.le_one s hsQ]
    · simp only [mask, ite_eq_right h₁, ite_eq_right h₂]
      linarith only [ha, hb, h.pair q (hS hq) s hsQ hmin]


variable {B : Bins.Bad} {R : ι → Row} {X : ι → Scale} {k N m : ℕ} {d η : ℝ}
theorem pay_live (hN : 1 ≤ N) (ho : ∀ i s, B i s → Odd s.card)
    (hc : ∀ i s, B i s → lowerRosserSetWeight (level d N) s < 0 → ∃ j, R j k s)
    (hleg : ∀ i, Legal (R i) (X i) k N η)
    (hcut : ∀ p ∈ Q η N, p < level d N)
    (hup : ∀ i m, m ≠ 0 → sieveSetIndicator (band η (X i).u N) m ≤
      divisorSum (short (X i) N η) m) (hm : m ≠ 0) :
    divisorSum (goodLower B (Q η N) (level d N)) m ≤ sieveSetIndicator (Q η N) m +
      WangS2.Repair.defect R X k N η m := by
  let S := Q η N ∩ m.primeFactors
  have hS : S ⊆ Q η N := inter_subset_left
  have hEmpty : S = ∅ ↔ ∀ p ∈ Q η N, ¬p ∣ m := by
    constructor
    · intro he p hp hd
      have h : p ∈ S := mem_inter.mpr
        ⟨hp, Nat.mem_primeFactors.mpr ⟨(band_info hp).1,hd,hm⟩⟩
      rw [he] at h
      exact notMem_empty _ h
    · intro he
      exact eq_empty_iff_forall_notMem.mpr fun p hp =>
        he p (mem_inter.mp hp).1 (Nat.dvd_of_mem_primeFactors (mem_inter.mp hp).2)
  have hI : sieveSetIndicator (Q η N) m = if S = ∅ then 1 else 0 := by
    rw [sieveSetIndicator]
    exact if_congr hEmpty.symm rfl rfl
  have hzero (i : ι) : 0 ≤ divisorSum (short (X i) N η) m := by
    refine le_trans ?_ (hup i m hm)
    unfold sieveSetIndicator
    split <;> norm_num
  have hd := lower_mask_data (fun _ hp => (band_info hp).1) hcut ho
  rw [good_on_divisors (Q := Q η N) (fun _ hp => band_info hp) hm, hI, WangS2.Repair.defect]
  simp_rw [fun i => rest_sum (hleg i) hm]
  refine mask_neg hd hS (fun i => R i k) (fun i => divisorSum (short (X i) N η) m) hzero ?_
  intro q _ hmin i s hs hb hf hq
  obtain ⟨j,hj⟩ := hc i s hb hf
  refine ⟨j,hj,?_⟩
  have hz := (hleg j s (mem_badSets.mpr ⟨hs.trans hS,hj⟩)).2 q hq
  have hm' : ∀ p ∈ band η (X j).u N, ¬p ∣ m := by
    intro p hp hpm
    have hpS : p ∈ S := mem_inter.mpr
      ⟨short_sub hN hp,Nat.mem_primeFactors.mpr ⟨(band_info hp).1,hpm,hm⟩⟩
    exact ((band_mem.mp hp).2.2.2.2.trans_lt hz).not_ge (Nat.cast_le.mpr (hmin _ hpS))
  have h := hup j m hm
  rwa [sieveSetIndicator,ite_eq_left hm'] at h


end WangS2.Save
end

end

section

/-! A row earns a credit when the next even Rosser test would
require a prime below N^c. The elementary gamma estimate is from
Wang S7 esieve.Gamma, Apache-2.0. -/
noncomputable section
namespace WangS2.Save
open Finset Filter WangSieve Dyadic2k.RI WangS2.Repair
open WangS2.Bins (bin bin_log)
open scoped Classical

structure Credit where
  c : ℝ
  g : ℝ
  hc : 0 < c
  hc' : c ≤ z
  hg : 0 ≤ g
  hgc : g*c ≤ 112/100

def Credit.none : Credit := ⟨z,0,z_pos,le_rfl,le_rfl,by norm_num⟩

def Valid {n : ℕ} (d : ℝ) (A : (Fin n → ℝ) → Prop) (X : Scale) (C : Credit) :=
  C.g ≤ 4/(3*X.u) ∧ (0 < C.g → ∀ v, A v →
    d+1/10000000 ≤ (∑ i,v i)+3*C.c ∧ ∀ i, C.c+1/10000000 ≤ v i)

theorem valid_none {n : ℕ} (d : ℝ) (A : (Fin n → ℝ) → Prop) (X : Scale) :
    Valid d A X Credit.none := by
  have hu := X.hu
  refine ⟨show (0:ℝ) ≤ _ from by positivity,fun h => False.elim (lt_irrefl _ h)⟩

set_option maxRecDepth 4096 in
theorem gamma_upper : Real.eulerMascheroniConstant < 5792/10000 := by
  have hh : harmonic 256 ≤ (612435:ℚ)/100000 := by decide +kernel
  have hl := (Rat.cast_le (K:=ℝ)).mpr hh
  push_cast at hl
  have hlog : Real.log 256 = 8*Real.log 2 := by
    rw [show (256:ℝ) = 2^8 by norm_num, Real.log_pow]
    norm_num
  have hm := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' 256
  norm_num only [Real.eulerMascheroniSeq', Nat.cast_ofNat, if_false] at hm
  linarith only [hlog,hl,hm,Real.log_two_gt_d9]

theorem exp_lower : 112/100 < 2 * Real.exp (-Real.eulerMascheroniConstant) := by
  rw [Real.exp_neg,← div_eq_mul_inv,lt_div_iff₀ (Real.exp_pos _)]
  have h := (Real.exp_lt_exp.mpr gamma_upper).trans_le
    (Real.exp_bound' (show (0:ℝ) ≤ 5792/10000 by norm_num) (by norm_num) (show 0 < 7 by decide))
  norm_num [sum_range_succ,Nat.factorial] at h
  linarith only [h]

theorem Credit.bound (C : Credit) : C.g < densityLimit C.c := by
  unfold densityLimit
  exact (lt_div_iff₀ C.hc).mpr (C.hgc.trans_lt exp_lower)

theorem Credit.eventual (C : Credit) : ∀ᶠ N : ℕ in atTop, C.g ≤ densityRatio C.c N := by
  filter_upwards [densityRatio_bounds C.hc (C.hc'.trans (by norm_num [z]))
    (sub_pos.mpr C.bound)] with N h
  linarith only [h.1]

variable {k r N p : ℕ} {η d : ℝ} {x : Fin r → ℕ} {C : Credit}

theorem below_bin (hk : 10000000 < k) (hu : N ≤ 2^k)
    (hp : 0 < p) (hb : C.c+1/10000000 ≤ bin k p) : (N:ℝ)^C.c < p := by
  have hk' : 0 < k := by omega
  have hgap : (1:ℝ) < 1/10000000 * k := by
    have ht : (10000000:ℝ) < k := by exact_mod_cast hk
    linarith only [ht]
  have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have h₁ := bin_log hk' hp
  rw [Real.log_pow] at h₁
  have h₂ := mul_lt_mul_of_pos_right hgap h2
  have h₃ := mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ (k:ℝ)*Real.log 2)
  refine lt_of_le_of_lt (Real.rpow_le_rpow (Nat.cast_nonneg _)
    (by exact_mod_cast hu : (N:ℝ) ≤ (2^k:ℝ)) C.hc.le) ?_
  apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_rpow (by positivity),Real.log_pow]
  linarith only [h₁,h₂,h₃]

theorem prod_lower (hk : (r+1)*10000000 ≤ k) (hu : N ≤ 2^k)
    (hd : 49/100 ≤ d) (hp : ∀ i, 0 < x i)
    (hv : d+1/10000000 ≤ (∑ i,bin k (x i))+3*C.c) :
    (N:ℝ)^(d-3*C.c) ≤ (∏ i,x i : ℕ) := by
  have hδ : 0 ≤ d-3*C.c := by have := C.hc'; unfold z at this; linarith
  have hk0 : 0 < k := by omega
  have hlog : 0 < Real.log (2^k:ℝ) := by
    rw [Real.log_pow]
    exact mul_pos (by positivity) (Real.log_pos (by norm_num))
  have he : (r:ℝ)*Real.log 2 ≤ (1/10000000:ℝ) * Real.log (2^k:ℝ) := by
    have h' : ((r:ℝ)+1)*10000000 ≤ (k:ℝ) := by exact_mod_cast hk
    rw [Real.log_pow,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [h']) (Real.log_pos (by norm_num)).le
  have hh := sum_le_sum (fun i (_ : i ∈ (univ : Finset (Fin r))) => bin_log hk0 (hp i))
  rw [← sum_mul,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at hh
  refine (Real.rpow_le_rpow (Nat.cast_nonneg _)
    (by exact_mod_cast hu : (N:ℝ) ≤ (2^k:ℝ)) hδ).trans ?_
  rw [Nat.cast_prod]
  have ht (i : Fin r) : 0 < (x i : ℝ) := by exact_mod_cast hp i
  apply (Real.log_le_log_iff (by positivity) (prod_pos fun i _ => ht i)).mp
  rw [Real.log_prod (fun i _ => (ht i).ne'),Real.log_rpow (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hv hlog.le,he,hh]

theorem no_next (hN : 1 ≤ N) (hp : p ∈ Q η N)
    (hl : p ∉ band η C.c N) {s : Finset ℕ} (hb : (N:ℝ)^(d-3*C.c) ≤ (s.prod id:ℕ)) :
    level d N ≤ s.prod id * p^3 := by
  have ht := band_mem.mp hp
  have he : (N:ℝ)^C.c ≤ p := by
    by_contra! hn
    exact hl (band_mem.mpr ⟨ht.1,ht.2.1,ht.2.2.1,ht.2.2.2.1,hn.le⟩)
  apply Nat.floor_le_of_le
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  rw [Nat.cast_mul,Nat.cast_pow]
  refine le_trans ?_ (mul_le_mul hb (pow_le_pow_left₀ (by positivity) he 3)
    (by positivity) (by positivity))
  rw [← Real.rpow_mul_natCast hn.le,← Real.rpow_add hn]
  push_cast
  exact le_of_eq (congrArg (fun t : ℝ => (N:ℝ)^t) (by ring))

section Families
variable {ι : Type*} [Fintype ι] {α : ι → ℕ}
    {A : ∀ i, (Fin (α i) → ℝ) → Prop} {i : ι} {X : Scale}
    {U : ι → Credit} {T : ι → Scale}

def used (d : ℝ) (A : ∀ i, (Fin (α i) → ℝ) → Prop) (N : ℕ) (i : ι) : Row :=
  live (level d N) (row (chosen d A i))

def saved (d : ℝ) (A : ∀ i, (Fin (α i) → ℝ) → Prop) (k N : ℕ) (η : ℝ) (i : ι)
    (C : Credit) : Finset (Finset ℕ) :=
  if 0 < C.g then sets (used d A N i) k N η else ∅

theorem mem_saved {s : Finset ℕ} (hs : s ∈ saved d A k N η i C) :
    0 < C.g ∧ s ⊆ Q η N ∧ live (level d N) (row (chosen d A i)) k s := by
  unfold saved at hs
  split at hs
  · exact ⟨by assumption,mem_badSets.mp hs⟩
  simp at hs

theorem reserve (hd : 49/100 ≤ d) (hN : 1 ≤ N) (hu : N ≤ 2^k)
    (hk : (α i+1)*10000000 ≤ k)
    (ho : ∀ i, Odd (α i)) (hc : Valid d (A i) X C) :
    Reserve (Q η N) (band η C.c N) (level d N) (bad (trim d A) k) (saved d A k N η i C) := by
  have hbad := bad_odd (trim d A) ho k
  have hl {s} (hs : s ∈ saved d A k N η i C) :
      bad (trim d A) k 0 s := ⟨rfl,i,chosen_sub (mem_saved hs).2.2.1⟩
  have hp (s) (hs : s ∈ saved d A k N η i C) :
      Disjoint s (band η C.c N) ∧ (N:ℝ)^(d-3*C.c) ≤ (s.prod id:ℕ) := by
    obtain ⟨hg,hsub,⟨x,hx,rfl,ha⟩,_⟩ := mem_saved hs
    obtain ⟨hm,hj⟩ := hc.2 hg _ ha.1.1
    have hn (j : Fin (α i)) : 0 < x j :=
      (band_info (hsub (mem_image_of_mem _ (mem_univ j)))).1.pos
    constructor
    · apply disjoint_left.mpr
      intro p hq hr
      obtain ⟨j,_,rfl⟩ := mem_image.mp hq
      have hi := (ho i).pos
      exact (below_bin (C := C) (by omega : 10000000 < k) hu (hn j) (hj j)).not_ge
        (band_mem.mp hr).2.2.2.2
    rw [prod_image hx.injective.injOn]
    exact prod_lower hk hu hd hn hm
  refine ⟨sdiff_subset_sdiff (primeSet_mono hN C.hc') (Subset.refl _),
    fun l s hs => card_pos.mp (hbad l s hs).pos,fun s hs => (mem_saved hs).2.1,
    fun s hs => (hp s hs).1,fun s hs => hbad _ _ (hl hs),?_,
    fun s hs => ⟨0,hl hs⟩,?_,?_⟩
  · intro s hs
    exact chosen_first (mem_saved hs).2.2.1
  · intro s hs
    rw [lowerRosserSetWeight,ite_eq_left (mem_saved hs).2.2.2,
      ite_eq_right (Nat.not_even_iff_odd.mpr (hbad _ _ (hl hs)))]
  intro s hs p hq hL
  exact no_next hN hq hL (hp s hs).2

theorem reserves (hd : 49/100 ≤ d) (hN : 1 ≤ N) (hu : N ≤ 2^k)
    (hk : ∀ i, (α i+1)*10000000 ≤ k)
    (ho : ∀ i, Odd (α i)) (hc : ∀ i, Valid d (A i) (T i) (U i)) :
    Many (Q η N) (level d N) (bad (trim d A) k)
      (fun i => saved d A k N η i (U i)) (fun i => band η (U i).c N) := by
  refine ⟨fun i => reserve hd hN hu (hk i) ho (hc i),?_⟩
  exact fun i j _ hi hj => chosen_unique (mem_saved hi).2.2.1 (mem_saved hj).2.2.1

end Families

end WangS2.Save
end

end

section

/-! Keep the true lower Rosser Fourier cut for a deleted row. Thus the
upper payment and the regained mass count exactly the same products. -/
noncomputable section
namespace WangS2.Save
open Finset Filter WangSieve Dyadic2k.RI WangS2.Repair
open WangS4.Pack (Series Grid boxes_real)
open WangS7 (FlexSplit FourChoice Shape)
open Goldbach.Dyadic2k.HighModulus (r3Primes)
open scoped Classical

variable {R : Row} {k N n r D : ℕ} {η : ℝ} {A : (Fin r → ℝ) → Prop}

theorem mark_value (f : Bins.Frame k D (Q η N))
    (hr : Fixed R r) (n : ℕ) :
    marks (live D R) k N η n = if R k n.primeFactors then
      (rosserDegreeCount (Q η N) r D false n).re else 0 := by
  by_cases hh : R k n.primeFactors
  · rw [ite_eq_left hh]
    have hcnt := rosser_degree_eq_count (Q η N) D r n false f.prime
    have hcard := hr _ _ hh
    rw [ite_eq_left hcard,rosser_signed_indicator,hcard] at hcnt
    apply mul_left_cancel₀ (pow_ne_zero _ (by norm_num) : (-1:ℝ)^r ≠ 0)
    rw [← hcnt]
    by_cases hc : rosserPermitted (Q η N) D false n
    · obtain ⟨hd,hne⟩ := Nat.mem_divisors.mp hc.1
      have he := Nat.primeFactors_prod f.prime
      have hp : n.primeFactors ⊆ Q η N := by
        have := Nat.primeFactors_mono hd hne
        rwa [he] at this
      have hs : Squarefree (∏ p ∈ Q η N,p) := by
        have hsq := Nat.squarefree_prod_primeFactors (∏ p ∈ Q η N,p)
        rwa [he] at hsq
      have hl : live D R k n.primeFactors := by
        have heq : n.primeFactors.prod id = n := Nat.prod_primeFactors_of_squarefree
          (hs.squarefree_of_dvd hd)
        exact ⟨hh,by rw [heq]; exact hc.2.1,hc.2.2⟩
      have hm : marks (live D R) k N η n = 1 := by
        have heq : n.primeFactors.prod id = n := Nat.prod_primeFactors_of_squarefree
          (hs.squarefree_of_dvd hd)
        unfold marks
        rw [← heq,marked_prod f.prime hp,ite_eq_left hl]
      rw [hm,mul_one,ite_eq_left hc]
    have hz : marks (live D R) k N η n = 0 := by
      by_contra hne
      have hm := marked_nonzero (fun _ hp => band_info hp) hne
      have hn := hm.2.2.2.1
      have hs : Squarefree (∏ p ∈ Q η N,p) := by
        have hsq := Nat.squarefree_prod_primeFactors (∏ p ∈ Q η N,p)
        rwa [Nat.primeFactors_prod f.prime] at hsq
      have heq : n.primeFactors.prod id = n := Nat.prod_primeFactors_of_squarefree
        (hs.squarefree_of_dvd (Nat.mem_divisors.mp hm.1).1)
      exact hc ⟨hm.1,heq.symm.trans_lt hn.2.1,hn.2.2⟩
    rw [hz,mul_zero,ite_eq_right hc]
  rw [ite_eq_right hh]
  by_contra hne
  exact hh (marked_nonzero (fun _ hp => band_info hp) hne).2.2.2.1.1

def boxes (D : ℕ) (A : (Fin r → ℝ) → Prop) (k : ℕ) (P : Finset ℕ) :=
  (boxProfiles P (2^k) r D false).filter (fun j => A (fun i => Bins.tag k (j i)))

theorem box_tag (f : Bins.Frame k D (Q η N)) (hb : Tagged R A)
    {j : Fin r → ℕ} (hne : rosserBoxCount (Q η N) j D false n ≠ 0) :
    R k n.primeFactors ↔ A (fun i => Bins.tag k (j i)) := by
  unfold rosserBoxCount at hne
  obtain ⟨x,hx,hn⟩ := exists_ne_zero_of_sum_ne_zero hne
  have ht : tupleRosserCut D false x ∧ (∏ t,x t) = n := by
    by_contra h
    exact hn (ite_eq_right h)
  have hm (i : Fin r) : x i ∈ Q η N := (mem_filter.mp (Fintype.mem_piFinset.mp hx i)).1
  have hs := (tuple_primes_facts ht.1.1 (fun i => f.prime _ (hm i))).1
  rw [ht.2] at hs
  rw [hs,← Bins.weight_eq hx]
  exact hb _ x ht.1.1

theorem marked_boxes (f : Bins.Frame k D (Q η N))
    (hr : Fixed R r) (hb : Tagged R A) (n : ℕ) :
    (marks (live D R) k N η n : ℂ) =
      ∑ j ∈ boxes D A k (Q η N), rosserBoxCount (Q η N) j D false n := by
  apply Complex.ext
  · rw [Complex.ofReal_re,mark_value f hr n,rosserDegreeCount,
      rosser_group_by_bins (Q η N) (2^k) r D n false f.cap',
      boxes,sum_filter, Complex.re_sum,Complex.re_sum]
    by_cases hc : R k n.primeFactors
    · rw [ite_eq_left hc]
      refine sum_congr rfl fun j _ => ?_
      by_cases hz : rosserBoxCount (Q η N) j D false n = 0
      · simp [hz]
      rw [ite_eq_left ((box_tag f hb hz).mp hc)]
    rw [ite_eq_right hc]
    symm
    apply sum_eq_zero
    intro j _
    by_cases hz : rosserBoxCount (Q η N) j D false n = 0
    · simp [hz]
    rw [ite_eq_right (mt (box_tag f hb hz).mpr hc),Complex.zero_re]
  rw [Complex.ofReal_im,boxes_real]

theorem marks_series (f : Bins.Frame k D (Q η N))
    (hr : Fixed R r) (hb : Tagged R A) (hk : 0 < k)
    (hrp : ∀ p ∈ Q η N, p ∉ r3Primes (2^k)) :
    Series k r A (fun n => (marks (live D R) k N η n : ℂ)) := by
  have h₁ := Bins.tagged_series (A := A) f hk f.level₂ f.level_cap hrp
    (show boxes D A k (Q η N) ⊆ boxProfiles (Q η N) (2^k) r D false from
      filter_subset _ _) (fun _ hj => (mem_filter.mp hj).2)
  rwa [show (fun n => (marks (live D R) k N η n : ℂ)) =
    (fun n => ∑ j ∈ boxes D A k (Q η N), rosserBoxCount (Q η N) j D false n)
    from funext (marked_boxes f hr hb)]


end WangS2.Save
end

end

section

/-! An odd initial segment turns the remaining lower weight into an
upper weight. We only need the axioms used by the parity comparison;
the integer level never needs to be divided or rounded. -/
noncomputable section
namespace WangS2.Save
open Finset WangSieve Dyadic2k.RI WangS2.Repair
open WangS3.Parity (Stock)
open scoped Classical

variable {L S T P : Finset ℕ} {D p : ℕ} {A : Finset (Finset ℕ)}

def tailWeight (D : ℕ) (S T : Finset ℕ) : ℝ :=
  -lowerRosserSetWeight D (S ∪ T)

def Below (L S : Finset ℕ) : Prop := ∀ p ∈ L, ∀ q ∈ S, p < q

theorem tail_pos (h : Reserve P L D (fee A) A)
    (hd : MaskData (fee A) P (lowerRosserSetWeight D))
    (hs : S ∈ A) (hb : Below L S) (ht : T ⊆ L) :
    0 ≤ ∑ t ∈ T.powerset, tailWeight D S t := by
  rcases T.eq_empty_or_nonempty with rfl | hn
  · simp [tailWeight,h.live _ hs]
  let p := T.min' hn
  have hp : p ∈ T := T.min'_mem hn
  rw [← insert_erase hp,sum_powerset_insert (notMem_erase p T),← sum_add_distrib]
  apply sum_nonneg
  intro t htt
  have ht' := mem_powerset.mp htt
  have htL : t ⊆ L := ht'.trans ((erase_subset p T).trans ht)
  have hgt : ∀ q ∈ S ∪ t, p < q := by
    intro q hq
    rcases mem_union.mp hq with hq|hq
    · exact hb p (ht hp) q hq
    obtain ⟨hne,hq'⟩ := mem_erase.mp (ht' hq)
    exact lt_of_le_of_ne (T.min'_le _ hq') hne.symm
  have hh := hd.pair p (h.low (ht hp)) (S ∪ t) (union_subset (h.sub _ hs) (htL.trans h.low)) hgt
  have he : S ∪ insert p t = insert p (S ∪ t) := by ext; simp
  rw [tailWeight,tailWeight,he,← neg_add]
  exact neg_nonneg.mpr hh

theorem tail_stock {X : ℝ} (h : Reserve P L D (fee A) A)
    (hd : MaskData (fee A) P (lowerRosserSetWeight D))
    (hp : ∀ p ∈ P, p.Prime)
    (hs : S ∈ A) (hb : Below L S)
    (hl : (D:ℝ) ≤ (S.prod id:ℕ) * X) : Stock L X (tailWeight D S) := by
  refine ⟨fun _ ht => tail_pos h hd hs hb ht,by simp [tailWeight,h.live S hs],?_,?_⟩
  · intro t _
    unfold tailWeight lowerRosserSetWeight
    split_ifs <;> norm_num
  intro t ht hn
  have h₁ : (S ∪ t).prod id < D := by
    by_contra he
    exact hn (by rw [tailWeight,lowerRosserSetWeight,if_neg (fun h => he h.1),neg_zero])
  rw [prod_union (Disjoint.mono_right ht (h.omitSmall S hs))] at h₁
  have hp' : 0 < S.prod id := prod_pos fun p hm => (hp p (h.sub S hs hm)).pos
  have h₂ := Nat.cast_le (α := ℝ) |>.mpr h₁.le
  rw [Nat.cast_mul] at h₂
  exact le_of_mul_le_mul_left (h₂.trans hl) (by exact_mod_cast hp')

theorem branch_cover (h : Reserve P L D (fee A) A) (hs : S ∈ A)
    (hb : Below L S) (ht : T ⊆ L) : Covered (fee A) (S ∪ T) := by
  have he := h.ne hs
  let p := S.min' he
  have hp : p ∈ S := S.min'_mem he
  have hm : (S ∪ T).filter (fun q => p ≤ q) = S := by
    ext q
    rw [mem_filter,mem_union]
    refine ⟨fun hq => hq.1.resolve_right (fun hr => (hb q (ht hr) p hp).not_ge hq.2),
      fun hq => ⟨Or.inl hq,S.min'_le _ hq⟩⟩
  exact ⟨p,mem_union_left _ hp,0,by unfold fee; rwa [hm]⟩

theorem branch_split (h : Reserve P L D (fee A) A)
    (hT : T ⊆ P) (hh : diff (fee A) D T ≠ 0) :
    ∃ S ∈ A, ∃ t ⊆ L, S ∪ t = T := by
  have hc : Covered (fee A) T := by
    by_contra hn
    exact hh (by simp [diff,mask,hn])
  have hd : LowerRosserAdmissibleSet D T := by
    by_contra hn
    exact hh (by simp [diff,mask,hc,lowerRosserSetWeight,hn])
  obtain ⟨p,hp,i,hs⟩ := hc
  let S := T.filter (fun q => p ≤ q)
  have hs' : S ∈ A := hs
  have ht : S ⊆ T := filter_subset _ _
  refine ⟨S,hs',T \ S,?_,union_sdiff_of_subset ht⟩
  intro z hz
  have hn : (T \ S).Nonempty := ⟨z,hz⟩
  let q := (T \ S).max' hn
  have hq : q ∈ T \ S := max'_mem _ hn
  obtain ⟨hqT,hqS⟩ := mem_sdiff.mp hq
  have hqp : q < p := lt_of_not_ge (fun ht => hqS (mem_filter.mpr ⟨hqT,ht⟩))
  have he : T.filter (fun y => q ≤ y) = insert q S := by
    ext y
    rw [mem_filter,mem_insert]
    constructor
    · rintro ⟨hy,hqy⟩
      by_cases hys : y ∈ S
      · exact Or.inr hys
      exact Or.inl (le_antisymm ((T \ S).le_max' y (mem_sdiff.mpr ⟨hy,hys⟩)) hqy)
    rintro (rfl | hy)
    · exact ⟨hqT,le_rfl⟩
    exact ⟨ht hy,hqp.le.trans (mem_filter.mp hy).2⟩
  have hh' := hd q hqT (by rw [he,card_insert_of_notMem hqS]; exact (h.size S hs').add_one)
  rw [he,prod_insert hqS,id,show q * S.prod id * q^2 = S.prod id * q^3 by ring] at hh'
  by_contra hzL
  have hg := h.stop S hs' z (hT (mem_sdiff.mp hz).1) hzL
  exact hh'.not_ge (hg.trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left ((T \ S).le_max' z hz) _)))

theorem branch_inj (h : Reserve P L D (fee A) A) :
    Set.InjOn (fun x : Finset ℕ × Finset ℕ => x.1 ∪ x.2) (↑(A ×ˢ L.powerset)) := by
  rintro ⟨s,t⟩ hi ⟨u,v⟩ hj he
  obtain ⟨hs,ht⟩ := mem_product.mp hi
  obtain ⟨hu,hv⟩ := mem_product.mp hj
  have he' : s ∪ t = u ∪ v := he
  have h₀ (s t : Finset ℕ) (hs : s ∈ A) (ht : t ∈ L.powerset) :
      (s ∪ t) \ L = s ∧ (s ∪ t) ∩ L = t := by
    have htl := mem_powerset.mp ht
    have hd := disjoint_left.mp (h.omitSmall s hs)
    constructor <;> ext p <;> simp only [mem_sdiff,mem_union,mem_inter] <;> grind
  have h₁ := h₀ s t hs ht
  rw [he'] at h₁
  exact Prod.ext (h₁.1.symm.trans (h₀ u v hu hv).1) (h₁.2.symm.trans (h₀ u v hu hv).2)

theorem branch_average (h : Reserve P L D (fee A) A)
    (hb : ∀ S ∈ A, Below L S) :
    (∑ S ∈ A, avg L phiWeight (tailWeight D S) * ∏ p ∈ S, phiWeight p) =
      avg P phiWeight (diff (fee A) D) := by
  let f (x : Finset ℕ × Finset ℕ) := x.1 ∪ x.2
  have hu : (A ×ˢ L.powerset).image f ⊆ P.powerset := by
    intro T hT
    obtain ⟨⟨s,t⟩,hst,rfl⟩ := mem_image.mp hT
    obtain ⟨hs,ht⟩ := mem_product.mp hst
    exact mem_powerset.mpr (union_subset (h.sub s hs) ((mem_powerset.mp ht).trans h.low))
  unfold avg
  refine Eq.trans ?_ (sum_subset hu ?_)
  · rw [sum_image (branch_inj h),sum_product]
    apply sum_congr rfl
    intro s hs
    rw [sum_mul]
    apply sum_congr rfl
    intro t ht
    have htl := mem_powerset.mp ht
    have hc := branch_cover h hs (hb s hs) htl
    simp only [diff,mask,ite_eq_left hc,zero_sub,tailWeight,
      prod_union (Disjoint.mono_right htl (h.omitSmall s hs))]
    ring
  intro t ht hn
  by_cases h₀ : diff (fee A) D t = 0
  · rw [h₀,zero_mul]
  obtain ⟨s,hs,u,hu,he⟩ := branch_split h (mem_powerset.mp ht) h₀
  exact (hn (mem_image.mpr ⟨(s,u),mem_product.mpr ⟨hs,mem_powerset.mpr hu⟩,he⟩)).elim

end WangS2.Save
end

end

section

/-! Both low and high modulus estimates for the actual rows.
Unlike the unrestricted version, the Rosser cut here depends on N. -/
noncomputable section
namespace WangS2.Save
open Finset Filter WangSieve Dyadic2k.RI WangS2.Repair
open WangS7 (Shape FourChoice FlexSplit)
open WangS4.Pack (expansion_nonneg block_half rough_cut)
open WangS2.Bins (Gate Realizes)
open Goldbach.Dyadic2k.HighModulus
open FIGold (upperSum)

variable {R : Row} {X : Scale} {k N J r D : ℕ} {η ν M d e : ℝ}
    {A : (Fin r → ℝ) → Prop} {G : Gate} {sh : Shape}

def Dynamic (d : ℝ) (sh : Shape) (R : Row) (X : Scale) : Prop :=
  ∀ η : ℝ, 0 < η → η < X.u → η < 1/100000 →
    ∃ J : ℕ, ∀ᶠ k : ℕ in atTop, ∀ N : ℕ, Even N → 2^k ≤ 2*N → N ≤ 2^k →
    ∀ seed, Seed η N seed →
      FlexSplit (FourChoice sh) J k (↑(full (live (level d N) R) X k N η seed) : ℕ → ℝ)

theorem live_bounds (D : ℕ) (hl : Legal R X k N η) (hm : mass R k N η ≤ M) :
    Legal (live D R) X k N η ∧ mass (live D R) k N η ≤ M := by
  have hsub : sets (live D R) k N η ⊆ sets R k N η := by
    intro s hs
    exact mem_badSets.mpr ⟨(mem_badSets.mp hs).1,(mem_badSets.mp hs).2.1⟩
  refine ⟨fun s h => hl s (hsub h),le_trans ?_ hm⟩
  apply sum_le_sum_of_subset_of_nonneg hsub
  intro s hs _
  exact prod_nonneg fun p hp => (phiWeight_bounds (band_gt ((mem_badSets.mp hs).1 hp)).2).1

theorem low (h : Fit R X M) (hlow : Low X) : Dynamic d sh R X := by
  intro η _ _ _
  refine ⟨0,?_⟩
  filter_upwards [h] with k hh N _ hl hu s hs ν _ _
  have hr := live_bounds (level d N) (hh N hl hu η).1 (hh N hl hu η).2
  have hsupp := oddSupport_convolution (budget hu hlow) hs.support (rest_support hr.1)
  refine ⟨0,fun _ => 0,fun _ _ => 0,fun _ _ => 0,?_,fun i => Fin.elim0 i,?_⟩
  · simp only [abs_zero,sum_const_zero]
    positivity
  intro n hn
  have hlt := (mem_Ioc.mp (mem_filter.mp hn).1).1
  simpa [full] using hsupp n (fun hr => hlt.not_ge hr.2)

set_option maxHeartbeats 900000 in
theorem high (hd : z < d) (hu₁ : d ≤ 1) (hr : Fixed R r) (hb : Tagged R A) (hg : Pack G X A)
    (hh : ∀ᶠ k : ℕ in atTop, Realizes sh G k) : Dynamic d sh R X := by
  intro η hη _ _
  obtain ⟨J,hJ,hc⟩ := Bins.fee_le (r+1)
  refine ⟨J,?_⟩
  filter_upwards [eventually_on_block (eventual_cut hd),hh,hc,rough_cut (half_pos hη),
    eventually_on_block (eventually_ge_atTop 2),eventually_gt_atTop 0]
    with k hd' hh' hc' hp hn hk N _ hl hu seed hs ν hν hν'
  have h2 := hn N hl
  have hN : 1 ≤ N := by omega
  have hrp (p : ℕ) (h₁ : p ∈ Q η N) (h₂ : p ∈ r3Primes (2^k)) : False :=
    (hp.trans_lt ((block_half h2 hl hη.le).trans_lt (band_mem.mp h₁).2.2.2.1)).not_ge
      (Nat.cast_le.mpr (Nat.mem_primesLE.mp h₂).1)
  have hser := marks_series (Bins.frame h2 hu hu₁ (hd' N hl).1) hr hb hk hrp
  obtain ⟨n,b,α,β,hb',hα,he⟩ := marked_expansion hN hu hrp hh' hs hser hg hν hν' hJ
  have hle : 16 * rosserExpansionCost (2^k) r ≤ Bins.fee (r+1) k := by
    let t : Fin (r+1+1) := ⟨r,by omega⟩
    have ht := single_le_sum (f := fun i : Fin (r+1+1) => 16 * rosserExpansionCost (2^k) i.val)
      (fun i _ => mul_nonneg (by norm_num) (expansion_nonneg k i.val))
      (mem_univ t)
    exact ht
  exact ⟨n,b,α,β,hb'.trans (hle.trans hc'),hα,he⟩

theorem dynamic (hd : z < d) (hu : d ≤ 1) (hf : Fit (row A) X M)
    (h : Low X ∨ Pack Bins.wideGate X A) : Dynamic d WangS7.hybridShape (row A) X :=
  h.elim (low hf) (fun hp => high hd hu (row_fixed A) (row_tagged A) hp Bins.eventual_wide)

theorem charge_row (he : 0 < e) (hη : 0 < η)
    (hη' : η < X.u) (hη₀ : η < 1/100000) (h : Progressions sh)
    (hfit : Fit R X M) (hsplit : Dynamic d sh R X) :
    ∀ᶠ k : ℕ in atTop, ∀ N : ℕ, Even N → 2^k ≤ 2*N → N ≤ 2^k →
      let R' := live (level d N) R
      Legal R' X k N η ∧ mass R' k N η ≤ M ∧ ∀ seed, CapSeed η e N seed →
        upperSum N (full R' X k N η seed) ≤
          (WangS2.Repair.rate X (mass R' k N η) e + e)*base N := by
  obtain ⟨J,hJ⟩ := hsplit η hη hη' hη₀
  filter_upwards [h J e he,hfit,hJ,eventually_on_block (upper_ratio X he),
    eventually_on_block (eventually_gt_atTop 1)]
    with k hp hf hj hr hn N heven hl hu
  obtain ⟨hleg,hm⟩ := live_bounds (level d N) (hf N hl hu η).1 (hf N hl hu η).2
  refine ⟨hleg,hm,?_⟩
  intro a ha
  have hN := hn N hl
  have hmain := full_main hη'.le hu hN ha he hleg le_rfl (hr N hl η)
  have hap := upper_at hp heven hl hu hN.le (hη'.le.trans X.hz)
    ha.seed hleg (hj N heven hl hu _ ha.seed)
  rw [add_mul]
  exact hap.trans (add_le_add hmain le_rfl)

end WangS2.Save
end

end

section

/-! Charge and grant refer to the same actual family. The tariff
therefore applies to their difference, before upper bounding mass. -/
noncomputable section
namespace WangS2.Save
open Finset Filter WangSieve Dyadic2k.RI WangS2.Repair
open WangS7 (hbMax)
open FIGold (upperSum)

variable {ι : Type*} [Fintype ι] {α : ι → ℕ} {A : ∀ i, (Fin (α i) → ℝ) → Prop}
    {k N : ℕ} {η d e M m G δ : ℝ} {X : Scale} {C : Credit}
    {seed : ArithmeticFunction ℝ} {i : ι} {U : ι → Credit}

theorem rate_mono (he : 0 ≤ e) (hm : m ≤ M) (hg : G ≤ 4/(3*X.u)) :
    WangS2.Repair.rate X m e - G*m ≤ WangS2.Repair.rate X M e - G*M := by
  have hu := X.hu
  have hc : 0 < densityLimit X.u := by unfold densityLimit; positivity
  have h₀ : WangS2.Repair.rate X (M-m) 0 ≤ WangS2.Repair.rate X (M-m) e := by
    have hx := sub_nonneg.mpr hm
    have ht := upperThree_pos
    unfold WangS2.Repair.rate
    exact mul_le_mul (by linarith only [he])
      (mul_le_mul (Real.exp_le_exp.mpr he)
        (mul_le_mul_of_nonneg_left (by linarith only [he]) hx)
        (by positivity) (by positivity)) (by positivity) (by positivity)
  rw [rate_zero] at h₀
  have ht := (mul_le_mul_of_nonneg_right hg (sub_nonneg.mpr hm)).trans h₀
  unfold WangS2.Repair.rate at ht ⊢
  linarith only [ht]

theorem small_net (T : ι → Scale) (U : ι → Credit) (M : ι → ℝ) (hδ : 0 < δ) :
    ∃ e : ℝ, 0 < e ∧
      (∑ i, (WangS2.Repair.rate (T i) (M i) e + e - (U i).g * M i)) ≤
        (∑ i, (4/(3*(T i).u) - (U i).g) * M i) + δ := by
  obtain ⟨e,he,h⟩ := small_cost (X := T) (M := M) hδ le_rfl
  refine ⟨e,he,?_⟩
  simp only [sub_mul,sum_sub_distrib]
  linarith only [h]

theorem row_grant (hN : 1 < N) (hη : η ≤ C.c) (hr : C.g ≤ densityRatio C.c N)
    (hs : rosserDensityProduct (primeSet η N) ≤ oddTotientMass (smallLevel N) seed) :
    C.g * mass (used d A N i) k N η * base N ≤
      ((N:ℝ) * oddTotientMass (smallLevel N) seed) *
      (rosserDensityProduct (band η C.c N) *
        ∑ s ∈ saved d A k N η i C, ∏ p ∈ s, phiWeight p) := by
  by_cases hg : 0 < C.g
  · rw [saved,ite_eq_left hg]
    have h := density_band_nonneg η C.c N
    have hl := (mul_le_mul_of_nonneg_right hr (base_pos universal_half hN).le).trans_eq
      (densityRatio_eq hN)
    rw [← density_split hN.le hη] at hl
    have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs h) (Nat.cast_nonneg N)
    rw [mul_right_comm C.g]
    refine (mul_le_mul_of_nonneg_right (hl.trans hh) (mass_nonneg _ _ _ _)).trans_eq ?_
    unfold WangS2.Repair.mass
    ring
  have hz := le_antisymm (le_of_not_gt hg) C.hg
  simp [hz,saved]

def basic (d : ℝ) (A : ∀ i, (Fin (α i) → ℝ) → Prop) (k N : ℕ) (η : ℝ) :=
  goodLower (bad (trim d A) k) (Q η N) (level d N)

theorem refund (hN : 1 < N) (hη : ∀ i, η ≤ (U i).c)
    (hr : ∀ i, (U i).g ≤ densityRatio (U i).c N)
    (hs : rosserDensityProduct (primeSet η N) ≤ oddTotientMass (smallLevel N) seed)
    (hD : ∀ p ∈ Q η N, p < level d N) (ho : ∀ i, Odd (α i))
    (hm : Many (Q η N) (level d N) (bad (trim d A) k)
      (fun i => saved d A k N η i (U i)) (fun i => band η (U i).c N)) :
    (∑ i,(U i).g * mass (used d A N i) k N η) * base N ≤
      ((N:ℝ)*oddTotientMass (smallLevel N) seed) *
      (oddTotientMass (level d N) (basic d A k N η) -
        oddTotientMass (level d N) (lo d η N)) := by
  have hg := hm.mass (fun _ hp => band_info hp) hD (bad_odd _ ho k)
  rw [add_comm,← le_sub_iff_add_le] at hg
  have hpos := mul_nonneg (Nat.cast_nonneg N) ((density_nonneg _ _).trans hs)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hg hpos)
  rw [sum_mul,mul_sum]
  exact sum_le_sum fun i _ => row_grant hN (hη i) (hr i) hs

theorem net_row (he : 0 ≤ e) (hN : 1 < N)
    (hm : m ≤ M) (hg : G ≤ 4/(3*X.u)) {w : ArithmeticFunction ℝ}
    (ha : upperSum N w ≤ (WangS2.Repair.rate X m e + e)*base N) :
    upperSum N w - G*m*base N ≤
      (WangS2.Repair.rate X M e + e - G*M) * base N := by
  have h := rate_mono he hm hg
  refine (sub_le_sub ha (le_refl _)).trans ?_
  rw [← sub_mul]
  exact mul_le_mul_of_nonneg_right (by linarith only [h]) (base_pos universal_half hN).le

end WangS2.Save
end

end

section

/-! Net payment for S2. We use the lower Rosser coefficient on
the prescribed level for both the charge and the credit. -/
noncomputable section
namespace WangS2.Save
open Finset Filter WangSieve Dyadic2k.RI WangS2.Repair
open WangS7 (hbMax hybridShape)
open FIGold (upperSum)
open scoped Topology

variable {ι : Type*} [Fintype ι] {α : ι → ℕ} {A : ∀ i, (Fin (α i) → ℝ) → Prop}
    {X : ι → Scale} {M : ι → ℝ} {U : ι → Credit}
    {d cost e η : ℝ} {k N : ℕ} {seed : ArithmeticFunction ℝ}

def net (X : ι → Scale) (U : ι → Credit) (M : ι → ℝ) :=
  ∑ i, (4/(3*(X i).u) - (U i).g) * M i

def Paid (d cost : ℝ) (A : ∀ i, (Fin (α i) → ℝ) → Prop) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ e η₀ : ℝ, 0 < e ∧ 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η < η₀ → η < 1/100000 →
    ∀ᶠ k : ℕ in atTop, ∀ N : ℕ, Even N → 2^k ≤ 2*N → N ≤ 2^k →
    ∀ seed, CapSeed η e N seed →
    rosserDensityProduct (primeSet η N) ≤ oddTotientMass (smallLevel N) seed →
      ∃ E : ℕ → ℝ,
        (∀ m ≠ 0, divisorSum (basic d A k N η) m ≤ sieveSetIndicator (Q η N) m + E m) ∧
        charge N seed E ≤ (cost + δ)*base N +
          ((N:ℝ)*oddTotientMass (smallLevel N) seed) *
          (oddTotientMass (level d N) (basic d A k N η) -
            oddTotientMass (level d N) (lo d η N))

theorem common (U : ι → Credit) : ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ i, η₀ < (U i).c := by
  have h : ∀ᶠ x : ℝ in 𝓝[>] (0:ℝ), ∀ i, x < (U i).c :=
    eventually_all.mpr fun i => (gt_mem_nhds (U i).hc).filter_mono nhdsWithin_le_nhds
  have h₀ : ∀ᶠ x : ℝ in 𝓝[>] (0:ℝ), 0 < x := self_mem_nhdsWithin
  obtain ⟨x,hx,ht⟩ := (h₀.and h).exists
  exact ⟨x,hx,ht⟩

theorem net_sum (he : 0 < e) (hN : 1 < N) (hs : CapSeed η e N seed)
    (hm : ∀ i, mass (used d A N i) k N η ≤ M i)
    (hg : ∀ i, (U i).g ≤ 4 / (3*(X i).u))
    (ha : ∀ i, upperSum N (full (used d A N i) (X i) k N η seed) ≤
      (WangS2.Repair.rate (X i) (mass (used d A N i) k N η) e + e)*base N) :
    charge N seed (WangS2.Repair.defect (used d A N) X k N η) -
      (∑ i, (U i).g * mass (used d A N i) k N η) * base N ≤
      (∑ i, (WangS2.Repair.rate (X i) (M i) e + e - (U i).g * M i)) * base N := by
  rw [charge_eq hN.le hs.seed,sum_mul,sum_mul,← sum_sub_distrib]
  exact sum_le_sum fun i _ => net_row he.le hN (hm i) (hg i) (ha i)

theorem paid (hd : 49/100 ≤ d) (hd' : d ≤ 1)
    (ho : ∀ i, Odd (α i)) (hf : ∀ i, Fit (row (A i)) (X i) (M i))
    (hp : ∀ i, Low (X i) ∨ Pack Bins.wideGate (X i) (trim d A i))
    (hv : ∀ i, Valid d (A i) (X i) (U i)) (hpr : Progressions hybridShape) :
    Paid d (net X U M) A := by
  intro δ hδ
  obtain ⟨e,he,he'⟩ := small_net X U M hδ
  obtain ⟨x,hx,hx'⟩ := common_cut X
  obtain ⟨y,hy,hy'⟩ := common U
  refine ⟨e,min x y,he,lt_min hx hy,?_⟩
  intro η hη hl hη'
  have hu (i) := ((lt_min_iff.mp hl).1.trans (hx' i))
  have hc (i) := ((lt_min_iff.mp hl).2.trans (hy' i)).le
  have hd₀ : z < d := (by norm_num [z] : z < 49/100).trans_le hd
  have hfit (i) : Fit (row (chosen d A i)) (X i) (M i) := chosen_fit (hf i)
  have hsp (i) : Dynamic d hybridShape (row (chosen d A i)) (X i) :=
    dynamic hd₀ hd' (hfit i) ((hp i).imp_right chosen_pack)
  have hpay := eventually_all.mpr fun i =>
    charge_row he hη (hu i) hη' hpr (hfit i) (hsp i)
  have hshort := eventually_all.mpr fun i => eventual_short (X i)
  have hlarge := eventually_all.mpr fun i => eventually_ge_atTop ((α i+1)*10000000)
  have hrate := eventually_all.mpr fun i => (U i).eventual
  filter_upwards [hpay,hlarge,eventually_on_block hshort,eventually_on_block hrate,
    eventually_on_block (eventual_cut hd₀),eventually_on_block (eventually_gt_atTop 1)]
    with k hp' hk hu' hr hcut hn N hev hL hU a hs hma
  have hN := hn N hL
  have hlv (i) := hp' i N hev hL hU
  have hD := (hcut N hL).2 η
  refine ⟨WangS2.Repair.defect (used d A N) X k N η,
    fun _ hm => pay_live hN.le (bad_odd (trim d A) ho k) (fun i _ => live_cover i)
      (fun i => (hlv i).1) hD (fun i => hu' N hL i η) hm,?_⟩
  have hg := refund hN hc (hr N hL) hma hD ho (reserves hd hN.le hU hk ho hv)
  have hj := net_sum (X := X) (M := M) (A := A) (d := d) (k := k) (U := U) he hN hs
    (fun i => (hlv i).2.1) (fun i => (hv i).1) (fun i => (hlv i).2.2 _ hs)
  have hb := hj.trans (mul_le_mul_of_nonneg_right he' (base_pos universal_half hN).le)
  unfold net
  linarith only [hb,hg]

end WangS2.Save
end

end

section

/-! Lower the totient mass of each retained tail by comparison with
the parity model. The initial product is the same one used in the
charge and in the admissibility check. -/
noncomputable section
namespace WangS2.Save
open Finset Filter WangSieve Dyadic2k.RI WangS2.Repair
open WangS3.Parity (Stock K)
open scoped Classical

def Strong (η c : ℝ) (N : ℕ) : Prop :=
  ∀ f : Finset ℕ → ℝ, Stock (band η c N) ((N:ℝ)^(3*c)) f →
    K * rosserDensityProduct (band η c N) ≤ avg (band η c N) phiWeight f

theorem strong :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η < η₀ →
      ∀ c : ℝ, 1/100000 ≤ c → c ≤ 9/100 → ∀ᶠ N : ℕ in atTop, Strong η c N :=
  WangS3.Parity.lower

section
variable {Q : Finset ℕ} {D : ℕ}
    {ι : Type*} [Fintype ι] {B : Fin 4 → Finset ℕ → Prop}
    {A : ι → Finset (Finset ℕ)} {C : ι → Finset ℕ}

theorem Many.extra_average (h : Many Q D B A C)
    (Z : ι → ℝ)
    (hg₀ : ∀ i, Z i ≤ avg Q phiWeight (diff (fee (A i)) D)) (hp : ∀ p ∈ Q, p.Prime)
    (hd : ∀ p ∈ Q, p < D) (hb : ∀ i s, B i s → Odd s.card)
    (hg : ∀ p ∈ Q, 0 ≤ phiWeight p ∧ phiWeight p ≤ 1) :
    (∑ i, Z i) ≤
        avg Q phiWeight (diff B D) := by
  refine (sum_le_sum (fun i _ => hg₀ i)).trans ?_
  have hh := weight_nonneg Q phiWeight hg (residual B D A)
    (fun _ hs => h.nonnegative (lower_mask_data hp hd hb) hs)
  simp only [residual,sub_mul,sum_sub_distrib,sum_mul,sub_nonneg] at hh
  unfold avg
  rw [sum_comm]
  exact hh

theorem Many.extra_mass (h : Many Q D B A C)
    (Z : ι → ℝ)
    (hg₀ : ∀ i, Z i ≤ avg Q phiWeight (diff (fee (A i)) D)) (hQ : ∀ p ∈ Q, p.Prime ∧ Odd p)
    (hD : ∀ p ∈ Q, p < D) (hb : ∀ i s, B i s → Odd s.card) :
    oddTotientMass D (rosserArithmeticWeight Q D false) +
      (∑ i, Z i) ≤
        oddTotientMass D (goodLower B Q D) := by
  have hp (p) (hq : p ∈ Q) := (hQ p hq).1
  have hg (p) (hq : p ∈ Q) : 0 ≤ phiWeight p ∧ phiWeight p ≤ 1 := by
    have h2 : 2 < p := lt_of_le_of_ne (hp p hq).two_le (by
      rintro rfl
      exact (by decide : ¬Odd (2:ℕ)) (hQ 2 hq).2)
    exact phiWeight_bounds h2
  have hs (n) (hn : rosserArithmeticWeight Q D false n ≠ 0) :
      n ∈ (Q.prod id).divisors ∧ Odd n ∧ n ≤ D := by
    obtain ⟨hd,ho,hl,_⟩ := rosserArithmeticWeight_support _ _ _ hQ hn
    exact ⟨hd,ho,hl.le⟩
  rw [oddMass_on_sets hp _ hs, oddMass_on_sets hp _ (fun n hn => hs n (goodLower_ne_zero hn)), add_comm,← le_sub_iff_add_le,← sum_sub_distrib]
  refine (h.extra_average Z hg₀ hp hD hb hg).trans_eq (sum_congr rfl ?_)
  intro s hs'
  have hw := mem_powerset.mp hs'
  rw [diff,good_on_prod hp hw,lower_on_prod hp hw,sub_mul]

end

variable {ι : Type*} [Fintype ι] {α : ι → ℕ} {A : ∀ i, (Fin (α i) → ℝ) → Prop}
    {k N : ℕ} {η d G a : ℝ} {X : Scale} {C : Credit}
    {seed : ArithmeticFunction ℝ} {i : ι} {S : Finset ℕ}

theorem saved_facts (hd : 49/100 ≤ d) (hN : 1 ≤ N) (hu : N ≤ 2^k)
    (hk : (α i+1)*10000000 ≤ k) (ho : Odd (α i))
    (hc : Valid d (A i) X C) (hs : S ∈ saved d A k N η i C) :
    Below (band η C.c N) S ∧
      (level d N:ℝ) ≤ (S.prod id:ℕ) * (N:ℝ)^(3*C.c) := by
  obtain ⟨hg,hsub,⟨x,hx,rfl,ha⟩,_⟩ := mem_saved hs
  obtain ⟨hm,hj⟩ := hc.2 hg _ ha.1.1
  have hn (j : Fin (α i)) : 0 < x j :=
    (band_info (hsub (mem_image_of_mem _ (mem_univ j)))).1.pos
  constructor
  · intro p hp q hq
    obtain ⟨j,_,rfl⟩ := mem_image.mp hq
    have hi := ho.pos
    have he := (band_mem.mp hp).2.2.2.2.trans_lt
      (below_bin (C := C) (by omega : 10000000 < k) hu (hn j) (hj j))
    exact_mod_cast he
  have hpos : 0 < (N:ℝ) := by exact_mod_cast hN
  rw [prod_image hx.injective.injOn]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (prod_lower hk hu hd hn hm) (by positivity))
  rw [← Real.rpow_add hpos,sub_add_cancel]
  exact Nat.floor_le (by positivity)

theorem reclaim (hd : 49/100 ≤ d) (hN : 1 ≤ N) (hu : N ≤ 2^k)
    (hk : (α i+1)*10000000 ≤ k) (ho : Odd (α i))
    (hc : Valid d (A i) X C)
    (h : Reserve (Q η N) (band η C.c N) (level d N)
      (fee (saved d A k N η i C)) (saved d A k N η i C))
    (hD : ∀ p ∈ Q η N, p < level d N)
    (ha : a = 1 ∨ a = K ∧ Strong η C.c N) :
    a * rosserDensityProduct (band η C.c N) *
        (∑ s ∈ saved d A k N η i C, ∏ p ∈ s, phiWeight p) ≤
      avg (Q η N) phiWeight (diff (fee (saved d A k N η i C)) (level d N)) := by
  have hm : MaskData (fee (saved d A k N η i C)) (Q η N)
      (lowerRosserSetWeight (level d N)) :=
    lower_mask_data (fun _ hp => (band_info hp).1) hD (fun _ s hs => h.size s hs)
  rcases ha with rfl|⟨rfl,ha⟩
  · rw [one_mul]
    exact h.average hm (fun _ hp => phiWeight_bounds (band_gt hp).2)
  have hf := fun s (hs : s ∈ saved d A k N η i C) => saved_facts hd hN hu hk ho hc hs
  rw [← branch_average h (fun s hs => (hf s hs).1),mul_sum]
  apply sum_le_sum
  intro s hs
  apply mul_le_mul_of_nonneg_right
  · exact ha _ (tail_stock h hm (fun _ hp => (band_info hp).1) hs (hf s hs).1 (hf s hs).2)
  exact prod_nonneg fun p hp => (phiWeight_bounds (band_gt (h.sub s hs hp)).2).1

theorem boost_grant (hN : 1 < N) (hη : η ≤ C.c)
    (ha : 0 ≤ a) (hr : G ≤ a * densityRatio C.c N)
    (hz : ¬0 < C.g → G = 0)
    (hs : rosserDensityProduct (primeSet η N) ≤ oddTotientMass (smallLevel N) seed) :
    G * mass (used d A N i) k N η * base N ≤
      ((N:ℝ) * oddTotientMass (smallLevel N) seed) *
      (a * rosserDensityProduct (band η C.c N) *
        ∑ s ∈ saved d A k N η i C, ∏ p ∈ s, phiWeight p) := by
  by_cases hg : 0 < C.g
  · rw [saved,ite_eq_left hg]
    have h := density_band_nonneg η C.c N
    have hl := mul_le_mul_of_nonneg_right hr (base_pos universal_half hN).le
    rw [mul_assoc a,densityRatio_eq hN,← density_split hN.le hη] at hl
    have hh := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs h) (Nat.cast_nonneg N)) ha
    rw [mul_right_comm G]
    refine (mul_le_mul_of_nonneg_right (hl.trans hh) (mass_nonneg _ _ _ _)).trans_eq ?_
    unfold WangS2.Repair.mass
    ring
  simp [hz hg,saved,hg]

end WangS2.Save
end

end

section

/-! Final conditional S2 reduction to the finite price and geometry
certificates. The grant cancels the increase of the main term exactly. -/
noncomputable section
namespace WangS2.Save
open Finset Filter WangSieve WangS2.Repair
open Dyadic2k.RI hiding DirichletGRH
open Goldbach.Dyadic2k.HighModulus
open WangS7 (hbMax limit hybridShape hybrid_square hybrid_stable)
open FIGold (upperSum)

variable {ι : Type*} [Fintype ι] {α : ι → ℕ} {A : ∀ i, (Fin (α i) → ℝ) → Prop}
    {X : ι → Scale} {M : ι → ℝ} {U : ι → Credit} {d cost e η : ℝ}
    {k N D : ℕ} {aL aU L : ArithmeticFunction ℝ}

theorem grant_eq (hd : 49/100 ≤ d) (hN : 1 ≤ N) (hs : SeedPair η e N aL aU)
    (hp : HasPrimeSupport (Q η N) L) (hr : Supported (level d N) L)
    (hD : smallLevel N * level d N ≤ D) :
    ((N:ℝ)*oddTotientMass (smallLevel N) aU) *
      (oddTotientMass (level d N) L - oddTotientMass (level d N) (lo d η N)) =
    (N:ℝ)*oddTotientMass D (weight η N aL aU L) -
      (N:ℝ)*oddTotientMass D (weight η N aL aU (lo d η N)) := by
  have hiS : Supported (level d N) (hi η N) :=
    rosser_support (fun _ h => band_info h) (hi_le hN hd)
  have h₁ := presievedRosser_totient_mass (band_disjoint η z N) aL aU L (hi η N)
    hs.lower.prime hs.upper.prime hp hi_prime hD
    hs.lower.support hs.upper.support hr hiS
  have h₂ := presievedRosser_totient_mass (band_disjoint η z N) aL aU (lo d η N) (hi η N)
    hs.lower.prime hs.upper.prime lo_prime hi_prime hD
    hs.lower.support hs.upper.support lo_support hiS
  rw [weight,weight,h₁.1,h₂.1]
  ring

set_option maxHeartbeats 800000 in
theorem finish (hd : 49/100 ≤ d) (hd' : d+1/100000 ≤ 58249/100000)
    (hcost : goal + cost ≤ WangS2.rate d)
    (hg : Bins.SafeGeometry d Bins.wideGate (safe (trim d A)))
    (ho : ∀ i, Odd (α i)) (hu : Bins.Uniform hybridShape) (hp : Paid d cost A) :
    SiftedLower := by
  have hd₀ : 0 ≤ d := by linarith only [hd]
  have hd₁ : d < 4*z := by unfold z; linarith only [hd']
  have hd₂ : 1/100000+d ≤ limit := by unfold limit; linarith only [hd']
  have hsp := Bins.splittable (by unfold z; linarith only [hd] : 2*z ≤ d)
    (by linarith only [hd']) (bad_matches_eventually (trim d A) ho) hg Bins.eventual_wide
  intro ε he
  have hδ : 0 < ε/3 := by positivity
  obtain ⟨e,hep,hmass⟩ := main_mass hd hd₁ hδ
  obtain ⟨f,η₀,hf,hη₀,hpay⟩ := hp _ hδ
  have hef := lt_min hep hf
  obtain ⟨η,hη,hlow,hη',hseed⟩ := small_seed hef hη₀
  obtain ⟨J,hJ⟩ := hsp η hη
  have hηz : η ≤ z := hη'.le.trans (by norm_num [z])
  apply eventually_of_block
  filter_upwards [hpay η hη hlow hη',hJ,hu J (ε/3/3) (by positivity),eventually_on_block hmass,
    eventually_on_block hseed,eventually_on_block eventual_hi,
    eventually_on_block (eventually_gt_atTop 1)] with k hwork hj hpr hmain hsmall hh hnum N hl hr heven
  have hN : 1 < N := hnum N hl
  obtain ⟨aL,aU,hs⟩ := hsmall N hl
  obtain ⟨E,hpoint,hfee⟩ := hwork N heven hl hr aU (upper_seed hs (min_le_right _ _)) hs.massV
  let L := basic d A k N η
  have hprime : HasPrimeSupport (Q η N) L :=
    fun _ h => lo_prime (d := d) _ (goodLower_ne_zero h)
  have hsup : Supported (level d N) L := by
    intro n hf
    by_contra hne
    exact goodLower_ne_zero hne (lo_support (η := η) n hf)
  have hD : smallLevel N * level d N ≤ hbMax k := AP.budget hr hd₀ hd₂
  have hAP := AP.assemble (δ := ε/3) hd₀ hd₂ hr hN.le hηz hs.lower hs.upper hprime hsup
    (goodLower_abs_le_one _ _ _) (hpr N heven hl hr) (hj N hl hr aU hs.upper)
  have hm := hmain N hl η hηz aL aU (seed_mono hs hef.le (min_le_left _ _))
    (lo d η N) lo_prime lo_support le_rfl (hbMax k) hD
  have hweight := weight_sum hN.le hηz hs hprime (hh N hl η) hpoint
  have hc := mul_le_mul_of_nonneg_right hcost (base_pos universal_half hN).le
  rw [grant_eq hd hN.le hs hprime hsup hD] at hfee
  unfold charge at hfee
  linarith only [hm,hAP,hweight,hfee,hc]

theorem assemble (hgrh : DirichletGRH) (hd : 49/100 ≤ d)
    (hd' : d+1/100000 ≤ 58249/100000)
    (ho : ∀ i, Odd (α i)) (hg : Resolves d A)
    (hf : ∀ i, Fit (row (A i)) (X i) (M i)) (hp : ∀ i, Priced d A X i)
    (hv : ∀ i, Valid d (A i) (X i) (U i))
    (hc : goal + net X U M ≤ WangS2.rate d) : SiftedLower :=
  finish hd hd' hc (Resolves.geometry (Resolves.trimmed hg) hd') ho
    (Bins.uniform hgrh hybrid_square hybrid_stable)
    (paid hd (by linarith only [hd']) ho hf (hg.price hd' ho hp) hv (WangS7.hybrid_lower hgrh))

theorem assemble_5824 (hgrh : DirichletGRH) (ho : ∀ i, Odd (α i))
    (hg : Resolves (5824/10000) A)
    (hf : ∀ i, Fit (row (A i)) (X i) (M i))
    (hp : ∀ i, Priced (5824/10000) A X i)
    (hv : ∀ i, Valid (5824/10000) (A i) (X i) (U i))
    (hc : net X U M ≤ 144016/10000000) : SiftedLower :=
  assemble hgrh (by norm_num) (by norm_num) ho hg hf hp hv
    ((add_le_add le_rfl hc).trans margin_5824)

end WangS2.Save
end

end
