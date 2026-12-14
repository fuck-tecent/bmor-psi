import Conjectures.Tfc.Tf075.Base
open TF075Prior TF075Prior.TfcTf000 TF075Prior.Scout072 MeasureTheory Filter Set
open scoped Topology ENNReal
noncomputable section
namespace Near75
variable {a p q : ℕ → ℝ} {v : ℕ → X → ℝ} {m : X → ℝ}

def Target (a p q : ℝ) : Prop :=
  ∀ u : X → ℝ, HardCap.frozenGround 3 a p q u → ∃ z : X,
    centered (fun x => u (x+z)) ∧
    ∀ W : X → ℝ, Continuous W → (∃ C : ℝ, ∀ x, |W x| ≤ C) →
    (∀ x y : X, ‖x‖=‖y‖ → W x=W y) →
    (∀ x, W x=∫ y : X, rieszKernel 3 a (x-y) * coef p q (fun x => u (x+z)) y * W y) →
    ∀ x, W x=0

def Claim := ∃ d Q : ℝ, 0 < d ∧ ∀ α p q : ℝ, |α-1| < d → |p-3/2| < d → 0 < α →
    α < 3 → 1+α/3 < p → 6*p/(3+α) < q → Q ≤ q → Target α p q

/- Normalization follows the supremum argument of Tf072.CompactLimit by kamyururi. -/
lemma normalize_bad {a p q : ℝ} {v w W : X → ℝ} (hw : v =ᵐ[volume] w)
    (hc : Continuous W) (hb : ∃ B : ℝ, ∀ x, |W x| ≤ B)
    (hr : ∀ x y, ‖x‖ = ‖y‖ → W x = W y)
    (he : ∀ x, W x = ∫ y, rieszKernel 3 a (x-y) * coef p q w y * W y)
    (hn : ∃ x, W x ≠ 0) : ∃ Z, Bad a p q v Z := by
  let f := fun x => |W x|
  let d := sSup (range f)
  obtain ⟨b,hb⟩ := hb
  have hB : BddAbove (range f) := by
    refine ⟨b,?_⟩
    rintro _ ⟨x,rfl⟩
    exact hb x
  have hle (x : X) : |W x| ≤ d := le_csSup hB (mem_range_self x)
  obtain ⟨x,hx⟩ := hn
  have hd := (abs_pos.mpr hx).trans_le (hle x)
  refine ⟨fun x => W x / d, hc.div_const d, ?_, ?_, ?_, ?_⟩
  · intro y
    rw [abs_div, abs_of_pos hd, div_le_iff₀ hd, one_mul]
    exact hle y
  · exact fun y z h => congrArg (· / d) (hr y z h)
  · intro y
    rw [he y, ← integral_div]
    apply integral_congr_ae
    filter_upwards [hw] with t ht
    unfold coef
    rw [ht,mul_assoc, mul_div_assoc, mul_div_assoc]
  · have hl : 3/4*d < sSup (range f) := show 3/4*d < d by linarith
    obtain ⟨_,⟨t,rfl⟩,ht⟩ := exists_lt_of_lt_csSup (range_nonempty f) hl
    refine ⟨t, ?_⟩
    rw [abs_div, abs_of_pos hd, lt_div_iff₀ hd]
    exact ht

lemma centered_bad {a p q : ℝ} (ha : 0 < a) (ha' : a ≤ 1.01)
    (hp : 1+a/3 < p) (hp' : p ≤ 1.51) (hq : 6*p/(3+a) < q) (h : ¬ Target a p q) :
    ∃ v W, IsGroundState (cfg75 a p q) v ∧ Continuous v ∧ (∀ x, 0 < v x) ∧
      centered v ∧ (∀ᵐ x ∂volume, v x ≤ v 0) ∧ Bad a p q v W := by
  unfold Target at h
  push Not at h
  obtain ⟨g,hg,hn⟩ := h
  have gs : IsGroundState (cfg75 a p q) g :=
    HardCap.from_frozen (by decide) ha (by norm_num; linarith only [ha'])
      (by simpa using hp) (by norm_num; exact hq) hg
  obtain ⟨z,v,hv,hc,hr,hg',hpv,hm⟩ :=
    HardCap.centered_ground gs (by change p < 2; linarith)
  have hz : centered (fun x => g (x+z)) := by
    obtain ⟨f,hf,he⟩ := hr
    exact ⟨f,hf,hv.symm.trans he⟩
  obtain ⟨W,hW,hb,hs,he,hn⟩ := hn z hz
  obtain ⟨Z,hZ⟩ := normalize_bad hv hW hb hs he hn
  exact ⟨v,Z,hg',hc,hpv,hr,hm,hZ⟩
lemma extract (h : ¬ Claim) : ∃ (a p q : ℕ → ℝ) (v W : ℕ → X → ℝ), Profiles a p q v ∧
    ∀ n, Bad (a n) (p n) (q n) (v n) (W n) := by
  unfold Claim at h
  push Not at h
  let d (n : ℕ) := (100 + (n:ℝ))⁻¹
  have hd (n : ℕ) : 0 < d n := by unfold d; positivity
  have hu (n : ℕ) : d n ≤ 0.01 := by
    unfold d
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hd0 : Tendsto d atTop (𝓝 0) :=
    (tendsto_atTop_add_const_left atTop (100:ℝ) tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  choose a p q ha hp ha' _ hp' hq hq' ht using fun n => h (d n) (10+n) (hd n)
  have ab (n : ℕ) : 0.99 ≤ a n ∧ a n ≤ 1.01 := by
    constructor <;> linarith [(abs_lt.mp (ha n)).1,(abs_lt.mp (ha n)).2,hu n]
  have pb (n : ℕ) : 1.49 ≤ p n ∧ p n ≤ 1.51 := by
    constructor <;> linarith [(abs_lt.mp (hp n)).1,(abs_lt.mp (hp n)).2,hu n]
  have lim {f : ℕ → ℝ} {b : ℝ} (hf : ∀ n, |f n - b| < d n) : Tendsto f atTop (𝓝 b) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [hd0.eventually_lt_const hε] with n hn
    rw [Real.dist_eq]
    exact (hf n).trans hn
  have hqq : Tendsto q atTop atTop := tendsto_atTop_mono hq'
    (tendsto_atTop_add_const_left atTop (10:ℝ) tendsto_natCast_atTop_atTop)
  choose v W hg hc hv hr hm hW using fun n =>
    centered_bad (ha' n) (ab n).2 (hp' n) (pb n).2 (hq n) (ht n)
  exact ⟨a,p,q,v,W,⟨⟨ab,pb,fun n => by linarith [hq' n,Nat.cast_nonneg (α:=ℝ) n],
    lim ha,lim hp,hqq⟩,hg,hc,hv,hr,hm⟩,hW⟩
end Near75
