import Mathlib

open Set Filter Topology
namespace TF47

theorem intervalUniform (F : ℕ → ℝ → ℝ) (P : ℝ → ℝ)
    (hm : ∀ᶠ j in atTop, AntitoneOn (F j) (Ioi 0) ∨ MonotoneOn (F j) (Ioi 0))
    (cp : ContinuousOn P (Ioi 0))
    (h : ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ l r : ℝ, 0 < l → l < r →
      ∃ (ψ : ℕ → ℕ) (y : ℕ → ℝ) (s : ℝ), StrictMono ψ ∧ s ∈ Ioo l r ∧
        (∀ j, y j ∈ Ioo l r) ∧ Tendsto (fun j => F (φ (ψ j)) (y j)) atTop (𝓝 (P s)))
    (K : Set ℝ) (hc : IsCompact K) (hK : K ⊆ Ioi 0) : TendstoUniformlyOn F P atTop K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε he
  by_contra hnot
  have hbad : ∃ᶠ n in atTop, ∃ x ∈ K, ε ≤ dist (P x) (F n x) := by
    apply Frequently.mono (not_eventually.mp hnot)
    intro n hn
    push Not at hn
    exact hn
  obtain ⟨φ,hφ,hp⟩ := extraction_of_frequently_atTop hbad
  choose x hx hdist using hp
  obtain ⟨t,ht,k,hk,tx⟩ := hc.tendsto_subseq hx
  have ht0 : 0 < t := hK ht
  have he' : 0 < ε/4 := by positivity
  obtain ⟨δ,hd,hd'⟩ := Metric.continuousWithinAt_iff.mp (cp t (hK ht)) (ε/4) he'
  obtain ⟨a,ha,hat⟩ := exists_between (show max 0 (t-δ) < t by
    exact max_lt ht0 (by linarith))
  obtain ⟨b,hab,hbt⟩ := exists_between hat
  obtain ⟨c,htc,hc'⟩ := exists_between (show t < t+δ by linarith)
  have ha0 := (max_lt_iff.mp ha).1
  obtain ⟨j,hj0,u,hj,hu,hy,tu⟩ := h (φ ∘ k) (hφ.comp hk) a b ha0 hab
  obtain ⟨m,hm0,v,hmi,hv,hz,tv⟩ := h (φ ∘ k ∘ j) (hφ.comp (hk.comp hj)) c (t+δ) (ht0.trans htc) hc'
  have pu := hd' (show u ∈ Ioi 0 from ha0.trans hu.1) (show dist u t < δ by
    rw [Real.dist_eq,abs_lt]; constructor <;> linarith [hu.1,hu.2,(max_lt_iff.mp ha).2])
  have pv := hd' (show v ∈ Ioi 0 from (ht0.trans htc).trans hv.1) (show dist v t < δ by
    rw [Real.dist_eq,abs_lt]; constructor <;> linarith [hv.1,hv.2])
  have tx' := tx.comp (hj.comp hmi).tendsto_atTop
  have pm := (hφ.comp (hk.comp (hj.comp hmi))).tendsto_atTop.eventually hm
  obtain ⟨n,⟨⟨⟨⟨mx,xδ⟩,xb⟩,xc⟩,yu⟩,zv⟩ :=
    (((((pm.and (Metric.tendsto_nhds.mp tx' δ hd)).and
      (tx'.eventually (lt_mem_nhds hbt))).and (tx'.eventually (gt_mem_nhds htc))).and
      (Metric.tendsto_nhds.mp (tu.comp hmi.tendsto_atTop) _ he')).and
      (Metric.tendsto_nhds.mp tv _ he')).exists
  have px := hd' (hK (hx (k (j (m n))))) xδ
  have bad := hdist (k (j (m n)))
  have yy : hj0 (m n) ≤ x (k (j (m n))) := ((hy _).2.trans xb).le
  have zz : x (k (j (m n))) ≤ hm0 n := (xc.trans (hz n).1).le
  have yp : hj0 (m n) ∈ Ioi 0 := ha0.trans (hy _).1
  have zp : hm0 n ∈ Ioi 0 := (ht0.trans htc).trans (hz _).1
  have xp := hK (hx (k (j (m n))))
  simp only [Function.comp_apply,Real.dist_eq,abs_lt] at mx px pu pv yu zv bad
  apply bad.not_gt
  rw [abs_lt]
  rcases mx with m1|m1
  · constructor <;> linarith only [m1 yp xp yy, m1 xp zp zz, px.1,px.2,pu.1,pu.2,pv.1,pv.2,yu.1,yu.2,zv.1,zv.2,he]
  · constructor <;> linarith only [m1 yp xp yy, m1 xp zp zz, px.1,px.2,pu.1,pu.2,pv.1,pv.2,yu.1,yu.2,zv.1,zv.2,he]

end TF47
