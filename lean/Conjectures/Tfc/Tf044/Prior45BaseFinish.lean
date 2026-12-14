import Conjectures.Tfc.Tf044.Prior45BaseChart
import Conjectures.Tfc.Tf044.Prior45BaseCore
import Conjectures.Tfc.Tf044.Prior45BaseEdge
import Conjectures.Tfc.Tf044.Prior45BaseIndex
import Conjectures.Tfc.Tf044.Prior45BaseRegular
import Conjectures.Tfc.Tf044.Prior45BaseSpectral

-- Adapted from Goldbach Proofs Tf045.BaseFinish (Apache-2.0).
section Prior45BaseFinish
section PartChartGood
namespace TF45Base
open Filter Topology Set TfcTf000 N11 MeasureTheory
open TfcTf000.Sub45NearNewtonSpace
noncomputable section
variable {N : ℕ} {α σ p q : ℝ}
    {P Q : ℕ → ℝ} {U : ℕ → WeightedRadial N σ} {V : WeightedRadial N σ}

private theorem actNeg {u v : ℝ → ℝ} {W : Profile N} {T : Op N}
    (d : Domain N α p q) (h : Slide015.Full ⟨N,α,p,q⟩ u v)
    (hv : ∀ x, W x = v ‖x‖) (ht : Acts α (wt p q u) T) :
    Good N α p q W ↔ N11.Neg T := by
  refine ⟨?_, fun hn => ⟨u,v,T,h,hv,ht,hn⟩⟩
  rintro ⟨u',v',S,h',hv',ht',hn⟩
  have he (x : Space N) : wt p q u' ‖x‖ = wt p q u ‖x‖ :=
    (coeff_eq d h' hv' x).symm.trans (coeff_eq d h hv x)
  have hS : Acts α (wt p q u) S := by
    refine ⟨ht'.sym,ht'.cp,fun f => ?_⟩
    simpa only [he] using ht'.act f
  rwa [acts_unique ht hS]

private theorem meas_weight {w : ℝ → ℝ} (h : Wt N α w) :
    Measurable (fun x : Space N => w ‖x‖) :=
  (h.cont.comp_continuous continuous_norm (fun x => norm_nonneg x)).measurable

set_option maxHeartbeats 600000 in
theorem weightLimit (hd : ∀ j, Domain N α (P j) (Q j)) (h : Domain N α p q)
    (hs : 0<σ) (hsl : (N:ℝ)*(2-p)/p<σ)
    (hp : Tendsto P atTop (𝓝 p)) (hq : Tendsto Q atTop (𝓝 q))
    (hu : Tendsto U atTop (𝓝 V))
    {u v : ℕ → ℝ → ℝ} {a b : ℝ → ℝ}
    (hr : ∀ j, Slide015.Full ⟨N,α,P j,Q j⟩ (u j) (v j))
    (hr' : ∀ j x, physical σ (U j) x = v j ‖x‖)
    (hv : Slide015.Full ⟨N,α,p,q⟩ a b)
    (hv' : ∀ x, physical σ V x = b ‖x‖)
    (T : ℕ → Op N) (ht : ∀ j, Acts α (wt (P j) (Q j) (u j)) (T j)) :
    ∃ L : Op N, Acts α (wt p q a) L ∧ Tendsto T atTop (𝓝 L) := by
  obtain ⟨hl,γ,C,hγ,hC,hb,_⟩ := coeffLimit hd h hs hsl hp hq hu
  obtain ⟨j,hj⟩ := eventually_atTop.1 hb
  let w (i : ℕ) := wt (P i) (Q i) (u i)
  have he (i : ℕ) (x : Space N) : coeff N α (P i) (Q i) (physical σ (U i)) x =
      w i ‖x‖ := coeff_eq (hd i) (hr i) (hr' i) x
  have hm (i : ℕ) : Measurable (fun x : Space N => w i ‖x‖) :=
    meas_weight (N11.weight (hd i).adm (hd i).hp (hd i).hq (hd i).low (hr i))
  have hm' := meas_weight (N11.weight h.adm h.hp h.hq h.low hv)
  have hb' (i : ℕ) : ∀ᵐ x : Space N ∂volume, 0 ≤ w (i+j) ‖x‖ ∧
      w (i+j) ‖x‖ ≤ C * (1+‖x‖)^(-γ) := by
    exact Eventually.of_forall fun x => by
      rw [← he]
      exact hj _ (Nat.le_add_left j i) x
  have hl' : ∀ᵐ x : Space N ∂volume,
      Tendsto (fun i => w (i+j) ‖x‖) atTop (𝓝 (wt p q a ‖x‖)) := by
    apply Eventually.of_forall
    intro x
    apply (tendsto_add_atTop_iff_nat (f := fun i => w i ‖x‖) j).mpr
    simpa only [he,coeff_eq h hv hv'] using hl x
  obtain ⟨L,hL,htL⟩ := normLimit h.adm.1 h.adm.2.1 h.low hγ hC
    (fun i => w (i+j)) (wt p q a) (fun i => T (i+j)) (fun i => ht (i+j))
    (fun i => hm (i+j)) hm' hb' hl'
  exact ⟨L,hL,(tendsto_add_atTop_iff_nat j).mp htL⟩

set_option maxHeartbeats 600000 in
theorem goodLimit (hd : ∀ j, Domain N α (P j) (Q j)) (h : Domain N α p q)
    (hs : 0<σ) (hsl : (N:ℝ)*(2-p)/p<σ)
    (hp : Tendsto P atTop (𝓝 p)) (hq : Tendsto Q atTop (𝓝 q))
    (hu : Tendsto U atTop (𝓝 V))
    (hr : ∀ j, Regular N α (P j) (Q j) (physical σ (U j)))
    (hv : Regular N α p q (physical σ V)) :
    (Good N α p q (physical σ V) → ∀ᶠ j in atTop, Good N α (P j) (Q j) (physical σ (U j))) ∧
    ((∀ᶠ j in atTop, Good N α (P j) (Q j) (physical σ (U j))) → Good N α p q (physical σ V)) := by
  choose u v hu' hv' using hr
  obtain ⟨a,b,ha,hb⟩ := hv
  choose T ht _ using fun j =>
    C11.construct (N11.weight (hd j).adm (hd j).hp (hd j).hq (hd j).low (hu' j))
  obtain ⟨L,hL,htL⟩ := weightLimit hd h hs hsl hp hq hu hu' hv' ha hb T ht
  have he := actNeg h ha hb hL
  have he' (j : ℕ) := actNeg (hd j) (hu' j) (hv' j) (ht j)
  constructor
  · intro hg
    have hn := he.mp hg
    have hn0 : ¬ ∃ f : H N, L f = f ∧ f ≠ 0 := by
      rintro ⟨f,hf,hf'⟩
      exact hf' (kernel (P:=⟨N,α,p,q⟩) (T:=L) h.adm h.hp h.hq h.low ha hL hn f hf)
    filter_upwards [htL.eventually (negOpen hL.sym hL.cp hn hn0)] with j hj
    exact (he' j).mpr (hj (ht j).sym)
  · intro hg
    exact he.mpr (negClosed (Eventually.of_forall fun j => (ht j).sym) htL
      (hg.mono fun j hj => (he' j).mp hj) (kernelNegative h ha hL))
end
end TF45Base
end PartChartGood

section PartFamily
noncomputable section
namespace TF45Base
open MeasureTheory Filter Topology Set TfcTf000
open TfcTf000.Sub45NearNewtonSpace TfcTf000.Sub45NearNewtonScalar
variable {N : ℕ} {α p q σ : ℝ}


theorem goodNe {U : WeightedRadial N σ} (hg : Good N α p q (physical σ U)) : U≠0 := by
  intro he
  obtain ⟨u,v,h,hv⟩ := hg.regular
  have hvp := h.vpos _ (norm_nonneg (0 : Space N))
  rw [← hv, he, physical_zero] at hvp
  exact lt_irrefl _ hvp

set_option maxHeartbeats 900000 in
theorem familyCompact {A : Type} [MetricSpace A] [CompactSpace A] [ConnectedSpace A]
    (p q : A → ℝ) (cp : Continuous p) (cq : Continuous q)
    (hd : ∀ a, Domain N α (p a) (q a)) (hs : 0 < σ) (hs' : σ+α<N)
    (hsl : ∀ a, (N:ℝ)*(2-p a)/p a<σ)
    : IsCompact (familySet N α σ p q) := by
  apply isCompact_iff_isSeqCompact.mpr
  intro z hz
  obtain ⟨a,φ,hφ,ta⟩ := CompactSpace.tendsto_subseq (fun j => (z j).1)
  let b j := (z (φ j)).1
  let U j := (z (φ j)).2
  have tb : Tendsto b atTop (𝓝 a) := ta
  have hg j : Good N α (p (b j)) (q (b j)) (physical σ (U j)) := hz _
  have tp := (cp.tendsto a).comp tb
  have tq := (cq.tendsto a).comp tb
  obtain ⟨ψ,hψ,W,tw⟩ := goodCompact (P:=p ∘ b) (Q:=q ∘ b) (fun j => hd (b j))
    (zero_lt_one.trans (hd a).adm.p_gt_one) (hd a).critical.1 (hd a).critical.2 tp tq hs' U hg
  refine ⟨(a,W),?_,φ ∘ ψ,hφ.comp hψ,(tb.comp hψ.tendsto_atTop).prodMk_nhds tw⟩
  obtain ⟨hf,hn⟩ := fixedLimit p q cp cq hd hs hs' hsl a (b ∘ ψ) (tb.comp hψ.tendsto_atTop)
    (U ∘ ψ) W tw (fun j => (hg (ψ j)).regular.fixed (hd _)) (fun j => goodNe (hg (ψ j)))
  have hr := regularFixed (hd a) hs (hsl a) W hf hn
  exact (goodLimit (P:=p ∘ b ∘ ψ) (Q:=q ∘ b ∘ ψ) (fun j => hd (b (ψ j))) (hd a) hs (hsl a)
    (tp.comp hψ.tendsto_atTop) (tq.comp hψ.tendsto_atTop) tw (fun j => (hg (ψ j)).regular)
    hr).2 (.of_forall fun j => hg (ψ j))

theorem familyOpen {A : Type} [MetricSpace A]
    (p q : A → ℝ) (cp : Continuous p) (cq : Continuous q)
    (hd : ∀ a, Domain N α (p a) (q a)) (hs : 0 < σ)
    (hsl : ∀ a, (N:ℝ)*(2-p a)/p a<σ)
    (z : A × WeightedRadial N σ) (hz : z ∈ familySet N α σ p q) :
    ∀ᶠ w in 𝓝 z, Fixed N α (p w.1) (q w.1) (physical σ w.2) → w ∈ familySet N α σ p q := by
  by_contra hf
  obtain ⟨w,hw,he⟩ := exists_seq_forall_of_frequently (not_eventually.mp hf)
  simp only [not_imp] at he
  have hg : Good N α (p z.1) (q z.1) (physical σ z.2) := hz
  have ht : Tendsto (fun j => (w j).2) atTop (𝓝 z.2) := (continuous_snd.tendsto z).comp hw
  obtain ⟨φ,hφ,hne⟩ := extraction_of_frequently_atTop
    (ht.eventually (eventually_ne_nhds (goodNe hg))).frequently
  let b j := (w (φ j)).1
  let U j := (w (φ j)).2
  have hb : Tendsto b atTop (𝓝 z.1) := ((continuous_fst.tendsto z).comp hw).comp hφ.tendsto_atTop
  have hu : Tendsto U atTop (𝓝 z.2) := ht.comp hφ.tendsto_atTop
  have hr j := regularFixed (hd (b j)) hs (hsl _) (U j) (he (φ j)).1 (hne j)
  have ev := (goodLimit (P:=p ∘ b) (Q:=q ∘ b) (fun j => hd (b j)) (hd z.1) hs (hsl z.1)
    ((cp.tendsto _).comp hb) ((cq.tendsto _).comp hb) hu hr hg.regular).1 hg
  obtain ⟨j,hj⟩ := ev.exists
  exact (he (φ j)).2 hj
end TF45Base
end
end PartFamily

section PartFinish
noncomputable section
namespace TF45Base
open MeasureTheory Filter Topology Set TfcTf000
open TfcTf000.Sub45NearNewtonSpace TfcTf000.Sub45NearNewtonScalar
variable {N : ℕ} {α p q σ : ℝ}


theorem uniqueGood (d : Domain N α p q) (V W : Profile N)
    (hv : Good N α p q V) (hw : Good N α p q W) : V = W := by
  obtain ⟨s,hs,hu,hl⟩ := scaleChoice d
  obtain ⟨t,hpt,ht,he⟩ := edge d hs hu
  obtain ⟨f,g,cf,cg,hf,hg,hf',hg',hd,hsl⟩ := linePath d hl hpt ht
  have ha : ∀ X Y, (1,X) ∈ familySet N α s f g → (1,Y) ∈ familySet N α s f g → X=Y := by
    intro X Y
    change Good N α (f 1) (g 1) (physical s X) → Good N α (f 1) (g 1) (physical s Y) → X=Y
    rw [hf',hg']
    exact he X Y
  have h := pathUnique f g cf cg hd hs hu hsl (familyCompact f g cf cg hd hs hu hsl)
    (fun z hz => (Good.regular hz).fixed (hd z.1))
    (fun z hz Z => kernelFixed (hd z.1) hs (hsl z.1) z.2 Z hz)
    (familyOpen f g cf cg hd hs hsl) 1 ha
  obtain ⟨X,rfl⟩ := hv.weighted d hu
  obtain ⟨Y,rfl⟩ := hw.weighted d hu
  apply congrArg (physical s)
  apply h 0
  · change Good N α (f 0) (g 0) (physical s X)
    rwa [hf,hg]
  · change Good N α (f 0) (g 0) (physical s Y)
    rwa [hf,hg]
end TF45Base
end
end PartFinish
end Prior45BaseFinish
