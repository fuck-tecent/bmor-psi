import Conjectures.Goldbach.PcSphericalMeanSquare.Smoothing

namespace SphMS
noncomputable section
open CarryGap Finset Real Function

namespace CarryGap.Params
variable (s : Params)

theorem thin_card :
    s.cutoff * ((s.sqr 0).filter s.thin).card ≤ 4 * s.b^2 := by
  by_cases ht : s.cutoff = 0
  · simp [ht]
  have ht0 : 0 < s.cutoff := Nat.pos_of_ne_zero ht
  let d := s.b/s.cutoff
  have hs : (s.sqr 0).filter s.thin ⊆
      (range (2*d) ×ˢ range s.b) ∪ (range s.b ×ˢ range (2*d)) := by
    intro z hz
    obtain ⟨hz,h⟩ := mem_filter.mp hz
    have hi := (s.pt_ok hz (Nat.zero_le _) (s.idx z)).mp
      (by rw [s.pt_idx]; exact (s.mem_sqr _ _).mp hz)
    have hd : s.len z ≤ d := (Nat.le_div_iff_mul_le ht0).mpr (by
      rw [mul_comm]; exact le_of_lt h)
    obtain ⟨hx,hy⟩ := (s.mem_sqr _ _).mp hz
    have hm := s.m_le 0
    simp only [mem_union,mem_product,mem_range]
    unfold idx at hi
    rcases s.hd with he|he <;> rw [he] at hi <;> omega
  have hd : s.cutoff*d ≤ s.b := Nat.mul_div_le _ _
  refine (Nat.mul_le_mul_left _ ((card_le_card hs).trans (card_union_le ..))).trans ?_
  simp only [card_product,card_range]
  nlinarith [Nat.mul_le_mul_right s.b hd]

theorem thin_total {u : ℝ} (hu : 0 < u) (ht : 16 ≤ u * s.cutoff) :
    ∑ z ∈ (s.sqr 0).filter s.thin, s.mass z ≤ u := by
  let W := ∑ r ∈ range (s.K+1), s.w r
  have hb : 0 < (s.cutoff:ℝ) := by
    by_contra! h
    linarith [mul_nonpos_of_nonneg_of_nonpos hu.le h]
  have hw : 0 ≤ W := sum_nonneg fun _ _ => s.w_nn _
  have hm (z) : s.mass z ≤ W := sum_le_sum fun r _ => by
    split
    · exact le_rfl
    · exact s.w_nn _
  refine (sum_le_sum (fun z _ => hm z)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  apply le_of_mul_le_mul_left _ hb
  rw [← mul_assoc]
  have hc : (s.cutoff:ℝ) * ((s.sqr 0).filter s.thin).card ≤ 4*(s.b:ℝ)^2 :=
    by exact_mod_cast s.thin_card
  refine (mul_le_mul_of_nonneg_right hc hw).trans ?_
  unfold W
  linarith only [ht,s.w_sum]

end CarryGap.Params

namespace SpherePC.Model
variable {ι : Type} [Fintype ι] [DecidableEq ι] (m : Model ι)
variable {U V : Finset ι}

def rare (U : Finset ι) (z : Pair ι) := U.filter (fun i => (m.s i).thin (z i))

def part (U V : Finset ι) (g : Pair ι → ℝ) (z : Pair ι) :=
  if m.rare U z = V then g z else 0

omit [Fintype ι] in
theorem rare_eq {i : ι} {z : Pair ι} {u} (hu : u ∈ (m.s i).chain (z i)) :
    m.rare U (update z i u) = m.rare U z := by
  ext j
  by_cases he : j = i
  · subst j; simp [rare,(m.s i).thin_iff hu]
  · simp [rare,update_of_ne he]

theorem part_whole {g} (hg : m.fixed U g) (V) :
    m.whole (U \ V) (m.part U V g) := by
  intro i hi z hz u hu
  obtain ⟨hi,hv⟩ := mem_sdiff.mp hi
  unfold part
  rw [m.rare_eq hu]
  split
  · next he =>
    have ht : ¬ (m.s i).thin (z i) := fun h =>
      hv (he ▸ (show i ∈ m.rare U z from mem_filter.mpr ⟨hi,h⟩))
    exact hg i hi _ hz u (by rwa [Params.cls,ite_eq_right ht])
  · rfl

theorem sum_part (U) (f g) :
    m.test f g = ∑ V ∈ U.powerset, m.test f (m.part U V g) := by
  unfold test av
  rw [sum_comm (s := U.powerset)]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_eq_single_of_mem (m.rare U z) (mem_powerset.mpr (filter_subset ..))]
  · simp [part]
  · intro V _ hv
    simp [part,Ne.symm hv]

def seen (V : Finset ι) (i : ι) (z : Pt) : ℝ :=
  if i ∈ V then if (m.s i).thin z then 1 else 0 else 1

omit [Fintype ι] in
theorem seen_nn (V i z) : 0 ≤ m.seen V i z := by
  unfold seen
  split_ifs <;> norm_num

theorem part_le {u : ℝ} (hu : 0 < u) (hv : V ⊆ U) (hj : U ⊆ m.J)
    (ht : ∀ i ∈ U, 16 ≤ u * (m.s i).cutoff)
    {f} (hf : ∀ z ∈ grid m.states, |f z| ≤ 1) (g) :
    m.test f (m.part U V g) ≤ u^V.card := by
  calc
    _ ≤ av m.states m.mu (fun z => ∏ i, m.seen V i (z i)) := by
      apply av_le m.mass_nn
      intro z hz
      by_cases h : m.rare U z = V
      · have he (i) (_ : i ∈ (univ : Finset ι)) : m.seen V i (z i) = 1 := by
          by_cases hi : i ∈ V
          · have h1 : (m.s i).thin (z i) := (mem_filter.mp (show i ∈ m.rare U z from h.symm ▸ hi)).2
            simp [seen,hi,h1]
          · simp [seen,hi]
        rw [prod_eq_one he]
        nlinarith [sq_nonneg (f z - m.part U V g z),abs_le.mp (hf z hz)]
      · simpa [part,h] using prod_nonneg (s:=univ) (fun i _ => m.seen_nn V i (z i))
    _ = ∏ i ∈ V, ∑ z ∈ m.states i, m.mu i z * m.seen V i z := by
      rw [av_prod]
      symm
      apply prod_subset (subset_univ _)
      intro i _ hi
      simp [seen,hi,m.mu_sum]
    _ ≤ _ := by
      rw [← prod_const]
      refine prod_le_prod₀ (fun i _ => sum_nonneg (fun _ _ =>
        mul_nonneg (m.mu_nn ..) (m.seen_nn ..))) ?_
      intro i hi
      rw [m.mu_active (hj (hv hi))]
      simpa only [states,seen,hi,ite_true,mul_ite,mul_one,mul_zero,sum_filter] using
        (m.s i).thin_total hu (ht i (hv hi))

end SpherePC.Model
end
end SphMS
