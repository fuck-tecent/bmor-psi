import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.Defs
open MeasureTheory Set
noncomputable section
namespace Shift18.Shell

private def cover (Q y x : ℝ) : ℝ := (Icc (y-3*Q) (y+3*Q)).indicator (fun _ => 1) x

private theorem cover_int (Q y a b : ℝ) :
    IntegrableOn (cover Q y) (Icc a b) := by
  exact (integrableOn_const (s := Icc a b) (μ := volume)
    (C := (1:ℝ)) measure_Icc_lt_top.ne).indicator measurableSet_Icc

private theorem cover_le {Q : ℝ} (hQ : 0 < Q) (y a b : ℝ) :
    ∫ x in Icc a b, cover Q y x ≤ 6*Q := by
  unfold cover
  rw [setIntegral_indicator measurableSet_Icc]
  calc
    _ ≤ ∫ _ in Icc (y-3*Q) (y+3*Q), (1:ℝ) :=
      setIntegral_mono_set (s := Icc a b ∩ Icc (y-3*Q) (y+3*Q)) (integrableOn_const measure_Icc_lt_top.ne)
        (Filter.Eventually.of_forall fun _ => zero_le_one)
        (.of_forall fun _ h => h.2)
    _ = _ := by rw [setIntegral_const, Real.volume_real_Icc, smul_eq_mul,
                     max_eq_left (by linarith)]; ring

theorem choose {N δ Q : ℝ} (hN : 0 < N) (hd : 0 < δ) (hQ : 0 < Q)
    (hq : 24 ≤ δ * Q) {f : ℝ → ℝ} (hf : Continuous f) (hp : ∀ x, 0 ≤ f x)
    (hm : (∫ x in Icc N (N + δ*N), f x) ≤ δ*N/2) :
    ∃ S : Finset ℝ, N ≤ (S.card:ℝ)*Q^2 ∧
      (∀ s ∈ S, s ∈ Icc N (N + δ*N) ∧ f s ≤ 1) ∧
      ∀ s ∈ S, ∀ t ∈ S, s ≠ t → 3*Q ≤ |s-t| := by
  classical
  let W := Icc N (N + δ*N)
  have hfi : IntegrableOn f W := hf.integrableOn_Icc
  have aux (n : ℕ) (hn : n ≤ ⌈N/Q^2⌉₊) :
      ∃ S : Finset ℝ, S.card = n ∧
        (∀ s ∈ S, s ∈ W ∧ f s ≤ 1) ∧
        ∀ s ∈ S, ∀ t ∈ S, s ≠ t → 3*Q ≤ |s-t| := by
    induction n with
    | zero => exact ⟨∅, by simp⟩
    | succ n ih =>
      obtain ⟨S,hcard,hgood,hsep⟩ := ih (by omega)
      have hlen : (S.card:ℝ) * (6*Q) ≤ δ*N/4 := by
        rw [hcard]
        have ha : (n:ℝ) < N/Q^2 := Nat.lt_ceil.mp hn
        have hb := (lt_div_iff₀ (by positivity : 0 < Q^2)).mp ha
        apply le_of_mul_le_mul_right _ hQ
        linarith [mul_le_mul_of_nonneg_left hq hN.le]
      have hnew : ∃ s ∈ W, f s ≤ 1 ∧ ∀ t ∈ S, 3*Q ≤ |s-t| := by
        by_contra! hall
        let G (x : ℝ) := ∑ y ∈ S, cover Q y x
        have hgi : IntegrableOn G W := integrable_finsetSum _
          (fun y _ => cover_int Q y N (N+δ*N))
        have hgb : ∫ x in W, G x ≤ δ*N/4 := by
          unfold G W
          rw [integral_finsetSum _ (fun y _ => cover_int Q y N (N+δ*N))]
          refine le_trans (Finset.sum_le_sum fun y _ => cover_le hQ y N (N+δ*N)) ?_
          rw [Finset.sum_const, nsmul_eq_mul]
          exact hlen
        have hs (x : ℝ) (hx : x ∈ W) : 1 ≤ f x + G x := by
          have h0 (t : ℝ) (_ht : t∈S) : 0 ≤ cover Q t x :=
            indicator_nonneg (fun _ _ => zero_le_one) _
          by_cases hb : f x ≤ 1
          · obtain ⟨t,ht,htx⟩ := hall x hx hb
            have htx' := abs_lt.mp htx
            have h1 : cover Q t x = 1 :=
              indicator_of_mem (show x ∈ Icc (t-3*Q) (t+3*Q) from
                ⟨by linarith [htx'.1], by linarith [htx'.2]⟩) _
            have h2 : cover Q t x ≤ G x := Finset.single_le_sum h0 ht
            linarith [hp x]
          · have h3 : 0 ≤ G x := Finset.sum_nonneg h0
            linarith
        have hle := setIntegral_ge_of_const_le_real (s := W) (μ := volume)
          measurableSet_Icc measure_Icc_lt_top.ne hs (hfi.add hgi)
        rw [integral_add hfi hgi, Real.volume_real_Icc, max_eq_left (by nlinarith)] at hle
        change (∫ x in W, f x) ≤ _ at hm
        linarith [mul_pos hd hN]
      obtain ⟨s,hs,hfs,hfar⟩ := hnew
      have hnmem : s ∉ S := by
        intro hs'
        have := hfar s hs'
        rw [sub_self, abs_zero] at this
        linarith
      refine ⟨insert s S, by rw [Finset.card_insert_of_notMem hnmem, hcard], ?_, ?_⟩
      · intro t ht
        rcases Finset.mem_insert.mp ht with rfl|ht
        · exact ⟨hs,hfs⟩
        · exact hgood t ht
      · intro x hx y hy hxy
        rcases Finset.mem_insert.mp hx with rfl|hx1 <;>
          rcases Finset.mem_insert.mp hy with rfl|hy1
        · exact (hxy rfl).elim
        · exact hfar y hy1
        · rw [abs_sub_comm]; exact hfar x hx1
        · exact hsep x hx1 y hy1 hxy
  obtain ⟨S,he,h1,h2⟩ := aux _ le_rfl
  refine ⟨S,?_,h1,h2⟩
  rw [he, ← div_le_iff₀ (by positivity)]
  exact Nat.le_ceil _

end Shift18.Shell
