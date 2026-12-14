import Mathlib
open Filter Topology Set
namespace TF081

theorem extract_window {J : Set ℝ} {T : ℝ} (hJ : IsCompact J) (hsub : J ⊆ Ioo 0 T)
    (k s : ℕ → ℝ) (hk : ∀ n, k n ∈ Icc (1/2) 2) (hs : ∀ n, s n ∈ J) :
    ∃ (t r : ℝ) (j : ℕ → ℕ), 0<t ∧ t<T ∧ 1/2≤r ∧ r≤2 ∧ StrictMono j ∧
      Tendsto (k ∘ j) atTop (𝓝 r) ∧ Tendsto (s ∘ j) atTop (𝓝 t) ∧
      ∀ n, t/2≤ s (j n) ∧ s (j n)≤2*t := by
  obtain ⟨t,ht,i,hi,hi'⟩ := hJ.tendsto_subseq hs
  obtain ⟨r,hr,l,hl,hl'⟩ := isCompact_Icc.tendsto_subseq (x:=k ∘ i)
    (fun n => hk (i n))
  obtain ⟨ht0,htT⟩ := hsub ht
  have hh := hi'.comp hl.tendsto_atTop
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((hh.eventually (lt_mem_nhds
    (show t/2<t by linarith))).and (hh.eventually (gt_mem_nhds (show t<2*t by linarith))))
  have hj : StrictMono (fun n : ℕ => n+N) := fun _ _ h => Nat.add_lt_add_right h _
  refine ⟨t,r,(i ∘ l) ∘ (fun n => n+N),ht0,htT,hr.1,hr.2,(hi.comp hl).comp hj,
    hl'.comp hj.tendsto_atTop, hh.comp hj.tendsto_atTop,fun n => ?_⟩
  exact ⟨(hN (n+N) (by omega)).1.le,(hN (n+N) (by omega)).2.le⟩

end TF081
