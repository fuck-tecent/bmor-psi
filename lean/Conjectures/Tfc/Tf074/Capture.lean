import Conjectures.Tfc.Tf074.Energy
import Conjectures.Tfc.Tf074.Decay
import Conjectures.Tfc.Tf074.Kernel
import Conjectures.Tfc.Tf074.Scalar
import Conjectures.Tfc.Tf074.Peak

/- Adapted from the archived TF075 compactness and extraction arguments.
We retain the limiting potential and apply the argument twice. -/
open TF075Prior TF075Prior.TfcTf000 TF075Prior.Scout072 MeasureTheory Filter Set Near75
open scoped Topology ENNReal
noncomputable section
namespace Pair74

variable {a p q : ℕ → ℝ} {v w : ℕ → X → ℝ} {m : X → ℝ}
lemma compact_ground (hp : Profiles a p q v) (hm : BoundedMom p q v)
    (hen : Envelope p q v m) {V : X → ℝ} (hV : Continuous V)
    (hconv : ∀ x, Tendsto (fun n => conv (a n) (absPow (p n) (v n)) x) atTop (𝓝 (V x))) :
    ∃ u, cap u ∧ Continuous u ∧ V = pot u := by
  let u (x : X) := min ((V x)^2) 1
  have hu : Continuous u := (hV.pow 2).min continuous_const
  have hv (x : X) : Tendsto (fun n => v n x) atTop (𝓝 (u x)) := hp.recover (hconv x)
  have hb (x : X) : u x ∈ Icc 0 1 :=
    ⟨le_min (sq_nonneg _) zero_le_one, min_le_right _ _⟩
  have hne : ¬u =ᵐ[volume] (fun _ => 0) := by
    intro hz
    have hz' := (Continuous.ae_eq_iff_eq volume hu continuous_const).mp hz
    have hn : 1/2 ≤ u 0 :=
      ge_of_tendsto (hv 0) (Eventually.of_forall fun n => (hp.pos_peak n).le)
    rw [hz'] at hn
    norm_num at hn
  have hc : capMin u := optimal hp hm hen hv hu
    (fun x => by rw [abs_of_nonneg (hb x).1]; exact (hb x).2) hne
  have hcenter : centered u := HardCap.center_limit (N:=3) (v:=v) (u:=u) hp.cen
    (ae_of_all _ hv) hb
  have huV : V = pot u := by
    funext x
    have hd : ∀ᵐ y ∂volume, Tendsto (fun n => absPow (p n) (v n) y) atTop
        (𝓝 (absPow (N:=3) (3/2) u y)) := by
      exact ae_of_all _ fun y => (hv y).abs.rpow hp.pl (Or.inr (by norm_num))
    exact tendsto_nhds_unique (hconv x) (conv_tendsto hp.al hen.guard hen.density hd x)
  have hclip : clipped u := ae_of_all _ fun x => by rw [← huV]
  have hcap : cap u := ⟨hc, ae_of_all _ fun x => (hb x).1, hcenter, hclip⟩
  exact ⟨u,hcap,hu,huV⟩


def potential (a p : ℝ) (v : X → ℝ) := conv a (absPow p v)

structure Captured (a p q : ℕ → ℝ) (v : ℕ → X → ℝ) (u : X → ℝ) : Prop where
  prof : Profiles a p q v
  hard : cap u
  cont : Continuous u
  lim : ∀ x, Tendsto (fun n => potential (a n) (p n) (v n) x) atTop (𝓝 (pot u x))

lemma Captured.subseq {u : X → ℝ} (h : Captured a p q v u) {i : ℕ → ℕ} (hi : StrictMono i) :
    Captured (a ∘ i) (p ∘ i) (q ∘ i) (v ∘ i) u :=
  ⟨h.prof.subseq hi, h.hard, h.cont, fun x => (h.lim x).comp hi.tendsto_atTop⟩

lemma capture (hp : Profiles a p q v) :
    ∃ i : ℕ → ℕ, StrictMono i ∧ ∃ u, Captured (a ∘ i) (p ∘ i) (q ∘ i) (v ∘ i) u := by
  obtain ⟨m,hen⟩ := envelope hp (moment_bound hp)
  obtain ⟨i,hi,V,hV,hvi,_⟩ := conv_compact hp.al hen.guard hen.density
  obtain ⟨u,hu,hc,rfl⟩ := compact_ground (hp.subseq hi) (moment_bound (hp.subseq hi))
    (hen.subseq i) hV hvi
  exact ⟨i, hi, u, hp.subseq hi, hu, hc, hvi⟩

def Claim : Prop := ∃ d Q : ℝ, 0 < d ∧ ∀ α p q : ℝ, |α-1| < d → |p-3/2| < d → 0 < α →
    α < 3 → 1+α/3 < p → 6*p/(3+α) < q → Q ≤ q →
    ∀ u v : X → ℝ, HardCap.frozenGround 3 α p q u → HardCap.frozenGround 3 α p q v →
      ∃ z : X, ∀ᵐ x ∂volume, u x = v (x-z)

lemma centeredSequence (hw : Window a p q) (ha : ∀ n, 0 < a n) (hp : ∀ n, 1+a n/3 < p n)
    (hq : ∀ n, 6*p n/(3+a n) < q n) (g : ℕ → X → ℝ)
    (hg : ∀ n, HardCap.frozenGround 3 (a n) (p n) (q n) (g n)) :
    ∃ z : ℕ → X, ∃ v : ℕ → X → ℝ, Profiles a p q v ∧
      ∀ n, ∀ᵐ x ∂volume, v n x = g n (x+z n) := by
  have gs (n : ℕ) : IsGroundState (cfg75 (a n) (p n) (q n)) (g n) :=
    HardCap.from_frozen (by decide) (ha n) (by norm_num; linarith only [(hw.ab n).2])
      (by simpa using hp n) (by norm_num; exact hq n) (hg n)
  choose z v he hc hr hs hpos hpeak using fun n =>
    HardCap.centered_ground (gs n) (by change p n < 2; linarith [(hw.pb n).2])
  exact ⟨z,v,⟨hw,hs,hc,hpos,hr,hpeak⟩,he⟩

lemma two_profiles (h : ¬ Claim) :
    ∃ (a p q : ℕ → ℝ) (v w : ℕ → X → ℝ), Profiles a p q v ∧
      Profiles a p q w ∧ ∀ n, v n ≠ w n := by
  classical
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
  choose a p q ha hp ha' _ hp' hq hq' g k hg hk hne using fun n => h (d n) (10+n) (hd n)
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

  have hw : Window a p q :=
    ⟨ab,pb,fun n => by linarith [hq' n,Nat.cast_nonneg (α:=ℝ) n],lim ha,lim hp,hqq⟩
  obtain ⟨z,v,hv,hg'⟩ := centeredSequence hw ha' hp' hq g hg
  obtain ⟨y,w,hw',hk'⟩ := centeredSequence hw ha' hp' hq k hk
  refine ⟨a,p,q,v,w,hv,hw',?_⟩
  intro n he
  obtain ⟨u,hu⟩ := recenter_eq (hg' n) (hk' n) he
  exact hne n u (hu.mono fun _ hx hn => hn hx)

lemma common_limit (h : ¬ Claim) (hb : RowGoal) :
    ∃ (a p q : ℕ → ℝ) (v w : ℕ → X → ℝ) (u : X → ℝ), Captured a p q v u ∧
      Captured a p q w u ∧ ∀ n, v n ≠ w n := by
  obtain ⟨a,p,q,v,w,hv,hw,hne⟩ := two_profiles h
  obtain ⟨i,hi,u,hu⟩ := capture hv
  obtain ⟨j,hj,r,hr⟩ := capture (hw.subseq hi)
  have hur : u = r := (Continuous.ae_eq_iff_eq volume hu.cont hr.cont).mp
    (pair_from_row hb hu.hard hr.hard)
  subst r
  exact ⟨(a ∘ i) ∘ j,(p ∘ i) ∘ j,(q ∘ i) ∘ j,(v ∘ i) ∘ j,(w ∘ i) ∘ j,u,
    hu.subseq hj,hr,fun n => hne (i (j n))⟩

end Pair74
