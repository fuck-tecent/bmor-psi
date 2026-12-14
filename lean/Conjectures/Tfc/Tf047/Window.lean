import Conjectures.Tfc.Tf047.PeakLimit
open TfcTf000 TfcTf000.AlphaZero MeasureTheory Filter Topology Set
noncomputable section
namespace TF47

variable {N : ℕ} {s : Family N (4/3) 4} {C : ℕ → ℝ}

def Family.subseq (s : Family N (4/3) 4) (φ : ℕ → ℕ) (h : StrictMono φ) :
    Family N (4/3) 4 :=
  ⟨s.hN,s.hp,s.hp',s.hq,s.α ∘ φ,s.q ∘ φ,fun i => s.ha (φ i),
    fun i => s.hq' (φ i),fun i => s.adm (φ i),s.ta.comp h.tendsto_atTop⟩

def State.subseq (a : State s C) (φ : ℕ → ℕ) (h : StrictMono φ) :
    State (s.subseq φ h) (C ∘ φ) :=
  ⟨a.v ∘ φ,fun i => a.ground (φ i),a.ρ ∘ φ,fun i => a.norm (φ i),
    fun i => a.sharp (φ i),fun i => a.pos (φ i),fun i => a.cont (φ i),
    fun i => a.anti (φ i),fun i => a.l1 (φ i),fun i => a.mone (φ i),
    fun i => a.none (φ i),fun i => a.row (φ i),fun i => a.eq (φ i)⟩

def SmallBall (a : State s C) (x : ℕ → Space N) (b : ℕ → ℝ) (y : ℝ) : Prop :=
  ∀ ε : ℝ, 0<ε → ∀ᶠ i in atTop, ∀ z ∈ Metric.ball (x i) (b i/4), |a.ρ i z-y| ≤ ε

theorem centerLimit {a : State s C} {x : ℕ → Space N} {b : ℕ → ℝ} {y : ℝ}
    (hb : ∀ i,0<b i) (h : SmallBall a x b y) :
    Tendsto (fun i => a.ρ i (x i)) atTop (𝓝 y) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [h (ε/2) (half_pos he)] with i hi
  rw [Real.dist_eq]
  exact (hi _ (Metric.mem_ball_self (by have := hb i; positivity))).trans_lt (half_lt_self he)

theorem window (a : State s C) (F : ℕ → ℝ → ℝ) (hf : ∀ i x, F i ‖x‖ = a.ρ i x)
    (hf' : ∀ i, AntitoneOn (F i) (Ici 0)) (e : Space N) (he : ‖e‖=1)
    (L U D b : ℕ → ℝ) (y : ℝ)
    (hl : Tendsto (fun i => F i (max (L i) 0)) atTop (𝓝 y))
    (hu : Tendsto (fun i => F i (max (U i) 0)) atTop (𝓝 y))
    (hg : ∀ᶠ i in atTop, 0 ≤ D i ∧ L i ≤ D i - b i/4 ∧ D i + b i/4 ≤ U i) :
    SmallBall a (fun i => D i • e) b y := by
  intro ε hε
  filter_upwards [hg,hl.eventually (gt_mem_nhds (show y < y+ε by linarith)),
    hu.eventually (lt_mem_nhds (show y-ε < y by linarith))] with i hi h1 h2
  intro z hz
  have hn := abs_norm_sub_norm_le z (D i • e)
  rw [norm_smul,Real.norm_of_nonneg hi.1,he,mul_one] at hn
  rw [Metric.mem_ball,dist_eq_norm] at hz
  have hh := abs_lt.mp (hn.trans_lt hz)
  have h3 := hf' i (show max (L i) 0 ∈ Ici (0:ℝ) from le_max_right (L i) 0)
    (show ‖z‖ ∈ Ici (0:ℝ) from norm_nonneg z)
    (max_le (by linarith [hi.2.1]) (norm_nonneg z))
  have h4 := hf' i (show ‖z‖ ∈ Ici (0:ℝ) from norm_nonneg z)
    (show max (U i) 0 ∈ Ici (0:ℝ) from le_max_right (U i) 0)
    (le_trans (by linarith [hi.2.2]) (le_max_left (U i) 0))
  rw [← hf]
  exact abs_le.mpr ⟨by linarith,by linarith⟩
end TF47
