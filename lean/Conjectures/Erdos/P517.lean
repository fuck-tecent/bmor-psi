import Conjectures.Erdos.P517.Part002

/-
Erdős 517. Fabry gaps and finite fibres.

Mathematical source
Liam Price and Jordan Rippon
Fabry gaps and finite fibres of entire functions
A proof of the Fejer-Polya conjecture
https://github.com/Leeham06972452/erdos-517/blob/0f85f4c7a2e4fd0d85021a32701c092fc392c7ad/proof.tex

The authors also made a formalization available, recorded at
https://conjectures.io/results/aadf8628-bd7f-4665-b75b-91f841128c5c

This development follows the descent via residue projections and Fourier rank.
The implementation here uses integer windows, explicit barrier estimates,
pairwise angle reflections and a finite iteration of the local logarithm.
The split rank bound uses three lines directly in the quotient space.
The normalized determinants use derivatives of the original rotations.
-/

-- Spacing of radii, frequency centers and logarithmic lift parameters on the mesh.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real
namespace Grid
variable {g : ℂ → ℂ} {L u Z t : ℝ} {K : Finset ℕ} {k : ℝ → ℝ} {i j : ℕ}
  (p : Grid L u Z K)
include p

lemma step_small : argStep L u * Z ≤ 1 := by
  apply (exp_mul_le le_rfl p.high p.pos.le).trans
  exact exp_le_one_iff.mpr (by linarith only [p.b.wide])

lemma xgap : Spaced K (indexAt L) (argStep L u) := by
  intro i hi j hj he
  rw [indexAt,indexAt,sub_sub_sub_cancel_right]
  have ht := sub_nonneg.mpr (Nat.cast_le (α := ℝ) |>.mpr he)
  apply log_spacing (p.index_pos hi) (p.index_pos hj) (mul_nonneg ht (argStep_pos _ _).le)
    _ (p.index_le hj)
  rw [mul_assoc]
  exact mul_le_of_le_one_right ht p.step_small

lemma ordered (hi : i ∈ K) (hj : j ∈ K) (he : i ≤ j) : indexAt L i ≤ indexAt L j :=
  sub_le_sub (log_le_log (p.index_pos hi) (Nat.cast_le.mpr he)) le_rfl

lemma k_gap (l : Law g t L u k) (hi : i ∈ K) (hj : j ∈ K) (he : i ≤ j) :
    ((j:ℝ)-i)*(floorRate u*exp (7*L/10)) ≤ k (indexAt L j)-k (indexAt L i) := by
  have h := l.sep _ _ (admitted.small (p.okay hi)) (admitted.small (p.okay hj))
    (p.ordered hi hj he)
  rw [p.radial hi,p.radial hj] at h
  linarith only [h]

lemma ngap (l : Law g t L u k) : Spaced K (centers L u k) (floorRate u * pitch L u) := by
  intro i hi j hj he
  have h := mul_le_mul_of_nonneg_left (p.k_gap l hi hj he) (freq_pos u).le
  have eq : pitch L u = exp (7*L/10)*freq u := by rw [pitch,exp_add,freq]
  rw [eq,centers,centers]
  linarith only [h]

lemma vgap (l : Law g t L u k) : Spaced K (logsAt L k) (argStep L u) := by
  intro i hi j hj he
  have xi := p.okay hi
  have xj := p.okay hj
  have ht := sub_nonneg.mpr (Nat.cast_le (α := ℝ) |>.mpr he)
  rw [logsAt,logsAt,argument,argument,sub_sub_sub_cancel_right]
  apply log_spacing (l.positive xi) (l.positive xj) (mul_nonneg ht (argStep_pos _ _).le)
    _ (l.up_log xj)
  rw [mul_assoc]
  apply le_trans _ (p.k_gap l hi hj he)
  apply mul_le_mul_of_nonneg_left _ ht
  rw [argStep,←exp_add]
  have hh : exp (-(3*L/10+40*u)+(L+indexAt L j+1)) ≤ exp (7*L/10) / 2 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2),mul_comm]
    exact exp_mul_to (exp_lift (by norm_num) le_rfl) le_rfl (exp_pos _).le
      (by linarith only [xj.2,p.b.wide])
  exact hh.trans (by linarith only [mul_le_mul_of_nonneg_right p.b.floor (exp_pos (7*L/10)).le])
end Grid

end FabryGap
end

-- Keep every test window strictly inside the counted half-open interval.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real
open scoped Classical
variable {L u Z t : ℝ} {K : Finset ℕ} {i : ℕ} {g : ℂ → ℂ} {k : ℝ → ℝ}

lemma Scale.window_margin (b : Scale L u) :
    roofRate u*(1-exp (-(8*u))) + exp (-(9*u)) < 1 := by
  have e : exp (-(20*u)) + exp (-(9*u)) < exp (-(8*u)) :=
    merge_lt (by linarith only [b.wide]) (by linarith only [b.wide])
  unfold roofRate
  linarith only [e,mul_pos (exp_pos (-(20*u))) (exp_pos (-(8*u)))]

lemma Grid.stay (p : Grid L u Z K) (l : Law g t L u k) (hi : i ∈ K) :
    centers L u k i + window L < pitch L u * Z := by
  have hpos := mul_pos (pitch_pos L u) p.pos
  have hn : centers L u k i ≤ roofRate u * (1-exp (-(8*u))) * (pitch L u*Z) := by
    have h := l.hi _ (p.okay hi).small
    rw [p.radial hi] at h
    have hn : 0 ≤ roofRate u := by unfold roofRate; positivity
    have he : pitch L u = exp (7*L/10)*freq u := by rw [pitch,exp_add,freq]
    rw [centers,he]
    have bound := mul_le_mul_of_nonneg_left h (freq_pos u).le
    have im := mul_le_mul_of_nonneg_right (p.points _ hi).2
      (mul_nonneg (mul_nonneg (freq_pos u).le hn) (exp_pos (7*L/10)).le)
    linarith only [bound,im]
  have hw : window L ≤ exp (-(9*u)) * (pitch L u * Z) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left p.low (pitch_pos _ _).le) (exp_pos _).le)
    rw [window,pitch,←exp_add,←exp_add,exp_le_exp]
    linarith only [p.b.base.large,p.b.wide]
  linarith only [hn,hw,mul_lt_mul_of_pos_right p.b.window_margin hpos]

lemma Grid.cluster_error {C : Finset ℝ} (p : Grid L u Z K) (l : Law g t L u k) (c : Cover g t L u C) :
    ((K.filter fun i => ¬ Stable g C t L u (logsAt L k i)).card:ℝ) ≤ allowance L u :=
  c.unstable p.b (p.vgap l) (fun _ hi => l.arg_bound (p.okay hi))

end FabryGap
end

-- Rounding the trimmed interval still leaves enough integer mesh points.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real
variable {L u Z : ℝ}

lemma interval_size (a b : ℝ) (ha : 0 ≤ a) :
    b-(a+1) ≤ ((Finset.Icc ⌈a⌉₊ ⌊b⌋₊).card:ℝ) := by
  have hc : ⌊b⌋₊+1 ≤ ⌈a⌉₊ + (Finset.Icc ⌈a⌉₊ ⌊b⌋₊).card := by
    rw [Nat.card_Icc]
    omega
  have h := Nat.cast_le (α := ℝ) |>.mpr hc
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_one] at h
  linarith only [h,Nat.lt_floor_add_one b,Nat.ceil_lt_add_one ha]

theorem make_grid (b : Scale L u) (h₁ : exp (3*L/10+9*u) ≤ Z)
    (h₂ : Z ≤ exp (3*L/10+10*u)) : ∃ K, Grid L u Z K := by
  let r := (1-exp (-(8*u)))*Z
  let K := Finset.Icc ⌈mesh L⌉₊ ⌊r⌋₊
  have hp := (exp_pos _).trans_le h₁
  have hr : 0 ≤ r := mul_nonneg (sub_nonneg.mpr
    (exp_le_one_iff.mpr (by linarith only [b.wide]))) hp.le
  refine ⟨K,b,h₁,h₂,?_,?_⟩
  · intro i hi
    obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hi
    exact ⟨(Nat.le_ceil _).trans (Nat.cast_le.mpr hl),
      (Nat.cast_le.mpr hu).trans (Nat.floor_le hr)⟩
  refine le_trans ?_ (interval_size (mesh L) r (mesh_pos L).le)
  have h₃ : allowance L u ≤ mesh L := exp_le_exp.mpr (by linarith only [b.wide])
  have h₄ : 1 ≤ mesh L := one_le_exp_iff.mpr (by linarith only [b.base.large])
  have h₅ : 5 * mesh L ≤ exp (-(8*u))*Z := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h₁ (exp_pos _).le)
    rw [←exp_add]
    exact exp_mul_to (exp_lift (by norm_num) le_rfl) le_rfl (mesh_pos L).le
      (by linarith only [b.wide])
  have h₆ : exp (-(8*u))+exp (-(8*u)) ≤ exp (-(6*u)) := exp_chop (by linarith only [b.wide])
  unfold r
  linarith only [h₃,h₄,h₅,mul_le_mul_of_nonneg_right h₆ hp.le]

end FabryGap
end

-- Set the length of the candidate grid using the half-open endpoint from the old count.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real Polynomial
variable {P : ℂ[X]} {g : ℂ → ℂ} {t L u a X S δ : ℝ} {M : ℕ}

lemma Scene.endpoint (p : Scene P g t L u a X S) (hm : (M:ℝ) ≤ L)
    (hs : sparseUpTo (pe P g) (exp a) X δ M) :
    ∃ (j : ℕ) (Z : ℝ) (K : Finset ℕ), Grid L u Z K ∧ pitch L u * Z = j ∧
      (((Finset.range j).filter (· ∈ marked (pe P g) (exp a) X)).card:ℝ) ≤ δ*j := by
  have b := p.growth.sz
  let Y := exp (L+110*u)
  have hy : M ≤ ⌊Y⌋₊ := Nat.le_floor (by
    unfold Y
    linarith only [hm,b.wide,add_one_le_exp (L+110*u)])
  have hu : Y ≤ X := (exp_le_exp.mpr (show L+110*u ≤ L+1000*u by
    linarith only [b.wide])).trans p.stock
  have hf := Nat.floor_le (show 0 ≤ Y from (exp_pos _).le)
  obtain ⟨j,hj,hj',cnt⟩ := hs _ hy (hf.trans hu)
  let Z := (j:ℝ)/pitch L u
  have hp := pitch_pos L u
  have hh : (j:ℝ) ≤ Y := (Nat.cast_le.mpr hj').trans hf
  have low : exp (L+109*u) ≤ (j:ℝ) := by
    have h₁ := Nat.cast_le (α := ℝ) |>.mpr hj
    push_cast at h₁
    have h₂ : exp (L+109*u) + exp (L+109*u) + 1 ≤ Y :=
      exp_sum_one (exp_chop (a := L+109*u) (b := L+109*u+1) le_rfl)
        (by linarith only [b.wide]) (by linarith only [b.wide,b.base.large])
    linarith only [h₁,h₂,Nat.lt_floor_add_one Y]
  have h₁ : exp (3*L/10+9*u) ≤ Z := by
    rw [show Z = (j:ℝ)/pitch L u from rfl,le_div_iff₀ hp,pitch,←exp_add]
    exact (exp_le_exp.mpr (by linarith)).trans low
  have h₂ : Z ≤ exp (3*L/10+10*u) := by
    rw [show Z = (j:ℝ)/pitch L u from rfl,div_le_iff₀ hp,pitch,←exp_add]
    unfold Y at hh
    exact hh.trans (exp_le_exp.mpr (by linarith))
  obtain ⟨K,hK⟩ := make_grid b h₁ h₂
  exact ⟨j,Z,K,hK,mul_div_cancel₀ _ hp.ne',cnt⟩

end FabryGap
end

-- Large disjoint increments consume the total variation. Small increments yield a local upper tangent.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real
variable {t L u x y R B : ℝ} {g : ℂ → ℂ} {k : ℝ → ℝ}

lemma Law.nonneg (h : Law g t L u k) (hx : |x| ≤ 100*u) : 0 ≤ k x :=
  (mul_nonneg (by linarith only [h.data.sz.floor]) (exp_pos _).le).trans (h.lo x hx)

lemma Law.total (h : Law g t L u k) (T : Finset ℕ) (f : ℕ → ℝ) (hr : 0 ≤ R) (hu : R ≤ 1)
    (hin : ∀ i ∈ T, admitted u (f i))
    (jump : ∀ i ∈ T, B ≤ k (f i + R)-k (f i-R))
    (sep : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → 2*R ≤ |f i-f j|)
    (hy : |y| ≤ 100*u) (after : ∀ i ∈ T, f i + R ≤ y) :
    (T.card:ℝ)*B ≤ k y := by
  induction T using Finset.induction_on_max_value f generalizing y with
  | empty => simpa using h.nonneg hy
  | insert a S ha hm ih =>
    have keep {i} (hi : i ∈ S) : i ∈ insert a S := Finset.mem_insert_of_mem hi
    have here := Finset.mem_insert_self a S
    have h₀ := hin a here
    have low : |f a-R| ≤ 100*u := by
      rw [sub_eq_add_neg]
      apply h.data.sz.adjacent h₀
      rwa [abs_neg,abs_of_nonneg hr]
    have high := h.data.sz.adjacent h₀ (show |R| ≤ 1 by rwa [abs_of_nonneg hr])
    have e (i) (hi : i ∈ S) : f i+R ≤ f a-R := by
      have hs := sep _ here _ (keep hi) (fun he => ha (he.symm ▸ hi))
      rw [abs_of_nonneg (sub_nonneg.mpr (hm i hi))] at hs
      linarith only [hs]
    have c := ih (fun i hi => hin i (keep hi)) (fun i hi => jump i (keep hi))
      (fun i hi j hj => sep i (keep hi) j (keep hj)) low e
    rw [Finset.card_insert_of_notMem ha,Nat.cast_succ]
    linarith only [c,jump a here,h.mono high hy (after _ here)]

lemma Law.tight (h : Law g t L u k) (hx : admitted u x)
    (hr : 0 ≤ R) (hu : R ≤ 1) (hb : 0 ≤ B)
    (hj : k (x+R)-k (x-R) ≤ B) :
    Tight g t u x (k x) R (B*R) := by
  intro y hy
  obtain ⟨lo,hi⟩ := abs_le.mp hy
  have hxy := h.data.sz.adjacent hx (hy.trans hu)
  have hm : |x-R| ≤ 100*u := by
    rw [sub_eq_add_neg]
    exact h.data.sz.adjacent hx (by rwa [abs_neg,abs_of_nonneg hr])
  have hp := h.data.sz.adjacent hx (show |R| ≤ 1 by rwa [abs_of_nonneg hr])
  have hk : |k (x+y)-k x| ≤ B := by
    apply abs_le.mpr
    constructor
    · linarith only [hj,h.mono hm hxy (by linarith only [lo]),h.mono hx.small hp (by linarith)]
    linarith only [hj,h.mono hxy hp (by linarith only [hi]),h.mono hm hx.small (by linarith)]
  have hc := (le_abs_self ((k (x+y)-k x)*y)).trans
    ((abs_mul _ _).le.trans (mul_le_mul hk hy (abs_nonneg _) hb))
  linarith only [h.line _ _ hxy hx.small,hc]

end FabryGap
end

-- The same separation argument controls variation at both radial offsets.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real
def thick (L A : ℝ) := ⌈exp (A-L/50)⌉₊
def rise (L A : ℝ) := exp (103*L/100-A)

namespace Scale
variable {L u A : ℝ} (b : Scale L u)
include b

lemma variation_budget (hlo : L/20 ≤ A) (hhi : A ≤ L/4) :
    (thick L A:ℝ)*(1+2*(2*exp (-A))/argStep L u) ≤ allowance L u := by
  have hl := b.base.large
  have h₁ : (thick L A:ℝ) ≤ exp (A-L/50+1) := ceil_exp (by linarith)
  have h₂ : 2*(2*exp (-A))/argStep L u ≤ exp (3*L/10-A+40*u+4) := by
    rw [div_le_iff₀ (argStep_pos _ _),argStep,←exp_add,←mul_assoc]
    exact exp_mul_to (exp_lift (by norm_num) le_rfl) le_rfl (exp_pos _).le
      (by linarith)
  have h₃ : 1+2*(2*exp (-A))/argStep L u ≤ exp (3*L/10-A+40*u+5) := by
    rw [add_comm]
    exact exp_sum_one h₂ (by linarith) (by linarith only [b.wide,hhi,hl])
  have hp := argStep_pos L u
  exact exp_mul_to h₁ h₃ (by positivity) (by linarith only [b.pay,hl,b.wide])

lemma variation_cap (A : ℝ) :
    roofRate u * exp (L+100*u) < (thick L A:ℝ) * rise L A := by
  have hr : roofRate u ≤ exp 1 := by
    unfold roofRate
    linarith only [b.fee (by norm_num : (0:ℝ) < 20) (by norm_num), add_one_le_exp 1]
  refine lt_of_lt_of_le (lt_of_le_of_lt (exp_mul_le hr le_rfl (exp_pos _).le) ?_)
    (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (exp_pos _).le)
  rw [rise,←exp_add,exp_lt_exp]
  linarith only [b.pay,b.base.large,b.wide]
end Scale

end FabryGap
end

-- A sparse exceptional set suffices for each required tangent inequality.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real
open scoped Classical

def jumps (K : Finset ℕ) (k : ℝ → ℝ) (L A : ℝ) :=
  K.filter fun i => rise L A < k (indexAt L i + exp (-A)) - k (indexAt L i - exp (-A))

variable {g : ℂ → ℂ} {t L u A x Z : ℝ} {K : Finset ℕ} {k : ℝ → ℝ} {i : ℕ}

lemma Grid.jump_count (p : Grid L u Z K) (l : Law g t L u k)
    (hlo : L/20 ≤ A) (hhi : A ≤ L/4) :
    ((jumps K k L A).card:ℝ) ≤ allowance L u := by
  by_contra! bad
  have sub : jumps K k L A ⊆ K := Finset.filter_subset _ _
  obtain ⟨T,ht,hn,hsep⟩ := (p.xgap.mono sub).choose (argStep_pos _ _) (r := 2*exp (-A))
    (by positivity) (thick L A) ((p.b.variation_budget hlo hhi).trans_lt bad)
  have hb := p.b.wide
  have hp : |100*u| ≤ 100*u := (abs_of_nonneg (by linarith)).le
  have hu : exp (-A) ≤ 1 := exp_le_one_iff.mpr (by linarith only [hlo,p.b.base.large])
  have hs (i) (hi : i ∈ T) : admitted u (indexAt L i) := p.okay (sub (ht hi))
  have jump (i) (hi : i ∈ T) : rise L A ≤
      k (indexAt L i + exp (-A))-k (indexAt L i - exp (-A)) :=
    (Finset.mem_filter.mp (ht hi)).2.le
  have after (i) (hi : i ∈ T) : indexAt L i + exp (-A) ≤ 100*u :=
    by linarith only [(hs i hi).2,hb,hu]
  have total := l.total T (indexAt L) (exp_pos _).le hu hs jump hsep hp after
  rw [hn] at total
  exact (p.b.variation_cap A).not_ge (total.trans (l.hi _ hp))

lemma Law.off_jumps (l : Law g t L u k) (hi : i ∈ K) (hx : admitted u (indexAt L i))
    (ha : 0 ≤ A) (hj : i ∉ jumps K k L A) :
    Tight g t u (indexAt L i) (k (indexAt L i)) (exp (-A)) (exp (103*L/100-A-A)) := by
  have hv : k (indexAt L i + exp (-A))-k (indexAt L i - exp (-A)) ≤ rise L A :=
    le_of_not_gt fun h => hj (Finset.mem_filter.mpr ⟨hi,h⟩)
  have ht := l.tight hx (exp_pos _).le (exp_le_one_iff.mpr (neg_nonpos.mpr ha))
    (exp_pos _).le hv
  rwa [←exp_add,←sub_eq_add_neg] at ht

lemma Law.fit (l : Law g t L u k) (hi : i ∈ K) (hx : admitted u (indexAt L i))
    (hj : i ∉ jumps K k L (L/4)) (hh : i ∉ jumps K k L (L/20)) :
    Fits g t L u (indexAt L i) (k (indexAt L i)) := by
  have hp := l.data.sz.base.large
  rw [Fits,show 53*L/100 = 103*L/100-L/4-L/4 by ring,
    show 93*L/100 = 103*L/100-L/20-L/20 by ring]
  exact ⟨l.off_jumps hi hx (by linarith) hj,l.off_jumps hi hx (by linarith) hh⟩

end FabryGap
end

-- A common set of samples survives both variation tests and the angular exclusions.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real
open scoped Classical

lemma cut_three (K A B C : Finset ℕ) {Y E : ℝ} (hc : Y+3*E ≤ K.card)
    (ha : (A.card:ℝ) ≤ E) (hb : (B.card:ℝ) ≤ E) (hd : (C.card:ℝ) ≤ E) :
    Y ≤ ((K \ (A ∪ B ∪ C)).card:ℝ) := by
  have hu : K.card ≤ (K \ (A ∪ B ∪ C)).card + (A.card+B.card+C.card) := by
    rw [←Finset.card_sdiff_add_card_inter K (A ∪ B ∪ C)]
    exact Nat.add_le_add_left
      ((Finset.card_le_card Finset.inter_subset_right).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))) _
  have hv := Nat.cast_le (α := ℝ) |>.mpr hu
  push_cast at hv
  linarith only [ha,hb,hd,hc,hv]

theorem Grid.eligible {g : ℂ → ℂ} {k : ℝ → ℝ} {K : Finset ℕ} {t L u Z : ℝ}
    (p : Grid L u Z K) (l : Law g t L u k) :
    ∃ T ⊆ K, (1-exp (-(6*u)))*Z ≤ T.card ∧ ∀ i ∈ T,
      Fits g t L u (indexAt L i) (k (indexAt L i)) ∧ ∃ h, Aligned g t L u (indexAt L i) h := by
  obtain ⟨C,c⟩ := l.data.cover
  let A := jumps K k L (L/4)
  let B := jumps K k L (L/20)
  let D := K.filter fun i => ¬ Stable g C t L u (logsAt L k i)
  have hl : L/20 ≤ L/4 := by linarith only [p.b.base.large]
  have ha := p.jump_count l hl le_rfl
  have hb := p.jump_count l le_rfl hl
  have hd := p.cluster_error l c
  refine ⟨K \ (A ∪ B ∪ D),Finset.sdiff_subset,cut_three K A B D p.count ha hb hd,fun i hi => ?_⟩
  obtain ⟨hin,hnot⟩ := Finset.mem_sdiff.mp hi
  simp only [Finset.mem_union,not_or] at hnot
  have hf := l.fit hin (p.okay hin) hnot.1.1 hnot.1.2
  refine ⟨hf,align_sample c l (p.okay hin) hf ?_⟩
  exact Classical.byContradiction fun h => hnot.2 (Finset.mem_filter.mpr ⟨hin,h⟩)

end FabryGap
end

-- Count incidences with all eligible windows in the opposite order.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real
open scoped Classical
variable {W d : ℝ} {T : Finset ℕ} {v : ℕ → ℝ}

lemma sum_counts (T A : Finset ℕ) (v : ℕ → ℝ) (W : ℝ) :
    (∑ i ∈ T, ((within (v i) W A).card:ℝ)) =
    ∑ j ∈ A, (((T.filter fun i => |v i-j| ≤ W).card):ℝ) := by
  have eq (i : ℕ) : ((within (v i) W A).card:ℝ) =
      ∑ j ∈ A, if |v i-j| ≤ W then (1:ℝ) else 0 := by
    rw [Finset.sum_boole]
    unfold within
    congr 2
    apply Finset.filter_congr
    intro j _
    rw [abs_sub_comm]
  simp_rw [eq]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_boole _ _

lemma double_count (h : Spaced T v d) (hd : 0 < d) (hw : 0 ≤ W)
    (A : Finset ℕ) {k : ℕ} (hk : ∀ i ∈ T, v i + W < k) :
    (∑ i ∈ T, ((within (v i) W A).card:ℝ)) ≤
      (((Finset.range k).filter (· ∈ A)).card:ℝ) * (1+2*W/d) := by
  let B := (Finset.range k).filter (· ∈ A)
  have eq (i) (hi : i ∈ T) : within (v i) W A = within (v i) W B := by
    ext j
    simp only [within,B,Finset.mem_filter,Finset.mem_range]
    constructor
    · rintro ⟨ha,hb⟩
      have hj : (j:ℝ) < k := by linarith only [hk i hi,(abs_le.mp hb).2]
      exact ⟨⟨Nat.cast_lt.mp hj,ha⟩,hb⟩
    exact fun h => ⟨h.1.2,h.2⟩
  have hsum : (∑ i ∈ T, ((within (v i) W A).card:ℝ)) =
      ∑ i ∈ T, ((within (v i) W B).card:ℝ) := Finset.sum_congr rfl fun i hi => by rw [eq i hi]
  rw [hsum,sum_counts]
  simpa only [nsmul_eq_mul] using Finset.sum_le_card_nsmul B
    (fun j : ℕ => (((T.filter fun i => |v i-j| ≤ W).card):ℝ)) _
    (fun j _ => h.cluster hd hw j)

end FabryGap
end

-- The endpoint rounding and all discarded centers fit in the relative density budget.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real
namespace Scale
variable {L u : ℝ} (b : Scale L u)
include b

lemma floor_pos : 0 < floorRate u := by linarith only [b.floor]

lemma loss_room : 1+exp (-(6*u)) ≤ (1-exp (-(6*u)))*(1+exp (-(3*u))) := by
  have he : 3*exp (-(6*u)) ≤ exp (-(3*u)) :=
    exp_mul_to (exp_lift (by norm_num) le_rfl) le_rfl (exp_pos _).le
      (by linarith only [b.wide])
  have h := b.fee (by norm_num : (0:ℝ) < 3) (by norm_num)
  linarith only [he,mul_le_mul_of_nonneg_left h (exp_pos (-(6*u))).le,exp_pos (-(6*u))]

lemma repetition :
    pitch L u * (1+2*window L/(floorRate u*pitch L u)) ≤ 2*window L*(1+exp (-(6*u))) := by
  have f := b.floor_pos
  have p := pitch_pos L u
  have w : 0 < window L := exp_pos _
  have e : 4*exp (-(20*u)) ≤ exp (-(6*u)) :=
    exp_mul_to (exp_lift (by norm_num) le_rfl) le_rfl (exp_pos _).le
      (by linarith only [b.wide])
  have h : 1 ≤ (1+exp (-(6*u))/2)*floorRate u := by
    have he := mul_le_mul_of_nonneg_left b.floor (exp_pos (-(6*u))).le
    unfold floorRate at *
    linarith only [he,e]
  have hh : 2*window L/floorRate u ≤ 2*window L*(1+exp (-(6*u))/2) := by
    rw [div_le_iff₀ f,mul_assoc]
    exact le_mul_of_one_le_right (by positivity) h
  have hp : pitch L u ≤ window L * exp (-(6*u)) := by
    rw [window,←exp_add,pitch,exp_le_exp]
    linarith only [b.pay,b.wide]
  have id : pitch L u * (1+2*window L/(floorRate u*pitch L u)) =
      pitch L u+2*window L/floorRate u := by field_simp
  linarith only [hp,hh,id]

lemma bill {Z δ : ℝ} {m : ℕ} (hz : 0 < Z) (hd : 0 < δ)
    (hm : (1-exp (-(6*u)))*Z ≤ m) :
    δ*(pitch L u*Z)*(1+2*window L/(floorRate u*pitch L u)) ≤
      (m:ℝ)*(2*window L*δ*(1+exp (-(3*u)))) := by
  have hw : 0 < window L := exp_pos _
  calc
    _ = δ*Z*(pitch L u*(1+2*window L/(floorRate u*pitch L u))) := by ring
    _ ≤ δ*Z*(2*window L*(1+exp (-(6*u)))) :=
      mul_le_mul_of_nonneg_left b.repetition (by positivity)
    _ ≤ δ*Z*(2*window L*((1-exp (-(6*u)))*(1+exp (-(3*u))))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b.loss_room
        (by positivity)) (by positivity)
    _ = ((1-exp (-(6*u)))*Z)*(2*window L*δ*(1+exp (-(3*u)))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hm (by positivity)
end Scale

end FabryGap
end

-- Average over the eligible samples, keeping the counting loss multiplicative.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real Polynomial

theorem harvest : Harvest := by
  intro P g t L u a X S δ M k p law hm hd hs
  obtain ⟨j,Z,K,grid,he,hc⟩ := p.endpoint hm hs
  obtain ⟨T,hT,cnt,ok⟩ := grid.eligible law
  have b := grid.b
  have hp : 0 < 1-exp (-(6*u)) :=
    sub_pos.mpr (exp_lt_one_iff.mpr (by linarith only [b.wide]))
  have hn : T.Nonempty := Finset.card_pos.mp
    (Nat.cast_pos (α := ℝ) |>.mp ((mul_pos hp grid.pos).trans_le cnt))
  let A := marked (pe P g) (exp a) X
  have stay (i) (hi : i ∈ T) : centers L u k i + window L < j :=
    (grid.stay law (hT hi)).trans_eq he
  have hf := mul_pos b.floor_pos (pitch_pos L u)
  have hw : 0 < window L := exp_pos _
  have tot := double_count ((grid.ngap law).mono hT) hf hw.le A stay
  let v := 2*window L*δ*(1+exp (-(3*u)))
  have good : (∑ i ∈ T, ((within (centers L u k i) (window L) A).card:ℝ)) ≤ ∑ _ ∈ T, v := by
    rw [Finset.sum_const,nsmul_eq_mul]
    refine tot.trans ((mul_le_mul_of_nonneg_right hc (by positivity)).trans ?_)
    rw [←he]
    exact b.bill grid.pos hd cnt
  obtain ⟨i,hi,hc'⟩ := Finset.exists_le_of_sum_le hn good
  obtain ⟨ht,h,hα⟩ := ok _ hi
  exact ⟨indexAt L i,h,grid.okay (hT hi),ht,hα,hc'⟩

theorem transfer : Transfer := transfer_of_harvest harvest

end FabryGap
end

theorem Conjectures.Erdos.P517 :
(
(
open scoped Classical in
letI := Classical.propDecidable;
open Filter in
open Set Filter Topology in
∀ {f : ℂ → ℂ} {n : ℕ → ℕ} (hn : StrictMono n ∧ Tendsto (fun k : ℕ => (n k : ℝ) / (k + 1)) atTop atTop)
    {a : ℕ → ℂ} (ha : ∀ k, a k ≠ 0) (hf : ∀ z, HasSum (fun k => a k * z ^ n k) (f z)) (z : ℂ),
    {x : ℂ | f x = z}.Infinite
)
) := by
  classical
  exact FabryGap.fibres_of_transfer FabryGap.transfer

