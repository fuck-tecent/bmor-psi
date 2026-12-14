import Conjectures.Tfc.Tf047.BallPoint

open MeasureTheory TfcTf000 TfcTf000.AlphaZero Set Filter Topology
namespace TF47

variable {N : ℕ} {s : Family N (4/3) 4} {C : ℕ → ℝ}

theorem levelRadius (a : State s C) (F : ℕ → ℝ → ℝ)
    (hr : ∀ i (x : Space N), F i ‖x‖ = a.ρ i x)
    (hs : ∀ i, StrictAntiOn (F i) (Ici 0)) :
    ∃ R : ℕ → ℝ, (∀ᶠ i in atTop, 0 < R i ∧ ∀ r : ℝ, 0 ≤ r → (F i r = 1/4 ↔ r = R i)) ∧
      Tendsto R atTop (𝓝 (unitRadius N)) := by
  let : Nonempty (Fin N) := ⟨⟨0,by have := s.hN; omega⟩⟩
  obtain ⟨b,hb⟩ := exists_norm_eq (Space N) (show (0:ℝ) ≤ 1 by norm_num)
  have hn (r : ℝ) (h : 0 ≤ r) : ‖r • b‖ = r := by
    rw [norm_smul,Real.norm_of_nonneg h,hb,mul_one]
  have he (i : ℕ) (r : ℝ) (h : 0 ≤ r) : F i r = a.ρ i (r • b) := by
    simpa only [hn r h] using hr i (r • b)
  have hc i : ContinuousOn (F i) (Ici 0) :=
    ((a.cont i).comp (show Continuous (fun r : ℝ => r • b) from
      continuous_id.smul continuous_const)).continuousOn.congr (fun r h => he i r h)
  let U := unitRadius N
  have hu : 0 < U := unitRadius_pos N
  have ex (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ i in atTop, ∃ r : ℝ, 0 < r ∧ F i r = 1/4 ∧ dist r U < ε := by
    let δ := min (U/2) (ε/2)
    have hd : 0 < δ := lt_min (by linarith) (by linarith)
    have hd' : δ < ε := (min_le_right _ _).trans_lt (by linarith)
    have hl : 0 < U - δ := by dsimp [δ]; linarith [min_le_left (U/2) (ε/2)]
    have hg : 0 < U + δ := by linarith
    have ha := a.innerLimit ((U-δ) • b) (by rw [hn _ hl.le]; exact hl)
      (by rw [hn _ hl.le]; exact sub_lt_self _ hd)
    have hz := a.outerLimit ((U+δ) • b) (by rw [hn _ hg.le]; exact lt_add_of_pos_right _ hd)
    filter_upwards [ha.eventually (lt_mem_nhds (show (1:ℝ)/4 < 1 by norm_num)),
      hz.eventually (gt_mem_nhds (show (0:ℝ) < 1/4 by norm_num))] with i hi hj
    have h1 : 1/4 ≤ F i (U-δ) := by rw [he i _ hl.le]; exact le_of_lt hi
    have h2 : F i (U+δ) ≤ 1/4 := by rw [he i _ hg.le]; exact le_of_lt hj
    obtain ⟨r,⟨hr₁,hr₂⟩,hr₃⟩ := intermediate_value_Icc' (show U-δ ≤ U+δ by linarith)
      ((hc i).mono (fun _ h => hl.le.trans h.1)) (show (1:ℝ)/4 ∈ Icc _ _ from ⟨h2,h1⟩)
    refine ⟨r,hl.trans_le hr₁,hr₃,?_⟩
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith
  classical
  let R (i : ℕ) := if h : ∃ r : ℝ, 0 < r ∧ F i r = 1/4 then h.choose else U
  have exactR (i : ℕ) (h : ∃ r : ℝ, 0 < r ∧ F i r = 1/4) :
      0 < R i ∧ ∀ r : ℝ, 0 ≤ r → (F i r = 1/4 ↔ r = R i) := by
    dsimp only [R]
    rw [dite_eq_left h]
    obtain ⟨hp,hf⟩ := h.choose_spec
    refine ⟨hp,fun r h₀ => ⟨fun h' => (hs i).injOn h₀ hp.le (h'.trans hf.symm),?_⟩⟩
    rintro rfl
    exact hf
  refine ⟨R,?_,Metric.tendsto_nhds.mpr ?_⟩
  · filter_upwards [ex 1 one_pos] with i hi
    obtain ⟨r,hp,hf,_⟩ := hi
    exact exactR i ⟨r,hp,hf⟩
  · intro ε hε
    filter_upwards [ex ε hε] with i hi
    obtain ⟨r,hp,hf,hdis⟩ := hi
    rw [← ((exactR i ⟨r,hp,hf⟩).2 r hp.le).mp hf]
    exact hdis

end TF47
