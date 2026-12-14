import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.PrimeMain
import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.FinalSizes
namespace KcShift95
open scoped BigOperators
open Finset Filter Classical KcShiftP71
noncomputable section

lemma near_total (s : Finset ℕ) (x b L γ D S : ℝ) (N : ℤ)
    (hx : 0 ≤ x) (hb : 0 ≤ b) (hbx : b ≤ x) (hL : 1 ≤ L)
    (hγ : b+(N.natAbs:ℝ) ≤ 3*(x*L^(-γ))) (hlog : Real.log (x+(N.natAbs:ℝ)) ≤ 2*L)
    (hD : 0 ≤ D) (hS : 0 ≤ S) (hInv : ∑ a ∈ s,1/(a:ℝ) ≤ D)
    (ha : ∀ a ∈ s, 1 ≤ a ∧ |Sa N a| ≤ S)
    (u v : ℕ → ℝ) (h : ∀ a ∈ s, 0 ≤ u a ∧ u a ≤ v a ∧ v a ≤ b) :
    (∑ a ∈ s,|err x N a (u a) (v a)|) ≤ (3*D*(4+S))*x*L^(2-γ) := by
  let c := (4+S)*L^2*(b+(N.natAbs:ℝ))
  have hc : 0 ≤ c := by unfold c; positivity
  have hb' : ∀ a ∈ s, |err x N a (u a) (v a)| ≤ c*(1/(a:ℝ)) := by
    intro a haa
    obtain ⟨ha1,hSa⟩ := ha a haa
    obtain ⟨hu,huv,hv⟩ := h a haa
    have ha0 : (0:ℝ) < a := by exact_mod_cast (by omega : 0 < a)
    obtain ⟨hR0,hR⟩ := pairCount_near hx hb hbx N a ha1 (u a) (v a) hv (2*L) (by linarith) hlog
    have hn := Nat.cast_nonneg (α:=ℝ) N.natAbs
    have hy : v a-u a ≤ b+(N.natAbs:ℝ) := by linarith
    have hs := mul_le_mul hSa hy (by linarith) hS
    have h1 : 1 ≤ L^2 := by nlinarith
    have hs' := mul_le_mul_of_nonneg_left h1 (show 0 ≤ S*(b+(N.natAbs:ℝ)) by positivity)
    unfold err
    have htri : |pairCount x N a (u a) (v a)-Sa N a*(v a-u a)/(a:ℝ)| ≤
        |pairCount x N a (u a) (v a)|+|Sa N a*(v a-u a)/(a:ℝ)| := by
      simpa only [sub_eq_add_neg,abs_neg] using abs_add_le (pairCount x N a (u a) (v a)) (-(Sa N a*(v a-u a)/(a:ℝ)))
    refine htri.trans ?_
    rw [abs_of_nonneg hR0,abs_div,abs_mul,abs_of_nonneg (sub_nonneg.mpr huv),abs_of_pos ha0]
    calc
      _ ≤ (2*L)^2*(b+(N.natAbs:ℝ))/(a:ℝ)+S*(b+(N.natAbs:ℝ))/(a:ℝ) :=
        (add_le_add hR (div_le_div_of_nonneg_right hs ha0.le))
      _ ≤ _ := by
        unfold c
        rw [← add_div,← div_eq_mul_one_div]
        have h2 : (2*L)^2*(b+(N.natAbs:ℝ)) = 4*L^2*(b+(N.natAbs:ℝ)) := by ring
        rw [h2]
        exact div_le_div_of_nonneg_right (by linarith only [hs']) ha0.le
  refine (sum_le_sum hb').trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left hInv hc).trans ?_
  have hL0 : 0 < L := by linarith
  unfold c
  calc
    _ ≤ ((4+S)*L^2*(3*(x*L^(-γ))))*D :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hγ (by positivity)) hD
    _ = _ := by
      rw [show ((4+S)*L^2*(3*(x*L^(-γ))))*D = (3*D*(4+S))*x*(L^((2:ℝ))*L^(-γ)) by norm_num; ring]
      rw [← Real.rpow_add hL0]; congr 3 <;> ring

theorem split_total (s : Finset ℕ) (x l b t P Q : ℝ) (N : ℤ)
    (hl : 0 < l) (hx : 0 < x)
    (hb : 0 ≤ b) (hbt : b ≤ t) (ht1 : x/4 ≤ t) (ht2 : t ≤ 3*x/4)
    (bc : Cut b) (tc : Cut t)
    (hnear : ∀ u v : ℕ → ℝ, (∀ a ∈ s, 0 ≤ u a ∧ u a ≤ v a ∧ v a ≤ b) →
      (∑ a ∈ s,|err x N a (u a) (v a)|) ≤ Q)
    (hfar : ∀ u v : ℕ → ℝ, (∀ a, b ≤ u a ∧ u a ≤ v a ∧ v a ≤ x ∧ v a-u a ≤ min l (3*x/4)) →
      (∑ a ∈ s,|err x N a (u a) (v a)|) ≤ P)
    (u v : ℕ → ℝ) (h : ∀ a ∈ s, 0 ≤ u a ∧ u a ≤ v a ∧ v a ≤ x ∧ v a-u a ≤ l) :
    (∑ a ∈ s,|err x N a (u a) (v a)|) ≤ Q+2*P := by
  let u₀ := fun a => if a ∈ s then u a else b
  let v₀ := fun a => if a ∈ s then v a else b
  have hbX : b ≤ x := by linarith
  have hg : ∀ a, 0 ≤ u₀ a ∧ u₀ a ≤ v₀ a ∧ v₀ a ≤ x ∧ v₀ a-u₀ a ≤ l := by
    intro a
    by_cases ha : a ∈ s
    · simpa [u₀,v₀,ha] using h a ha
    · simp [u₀,v₀,ha,hb,hbX,hl.le]
  let ul := fun a => min (u₀ a) b
  let vl := fun a => min (v₀ a) b
  let uF := fun a => max (u₀ a) b
  let vF := fun a => max (v₀ a) b
  let um := fun a => min (uF a) t
  let vm := fun a => min (vF a) t
  let uh := fun a => max (uF a) t
  let vh := fun a => max (vF a) t
  have hL := hnear ul vl (fun a _ => ⟨le_min (hg a).1 hb,(clipped_lengths (hg a).2.1 (hg a).2.2.2).1,min_le_right _ _⟩)
  have hF : ∀ a, b ≤ uF a ∧ uF a ≤ vF a ∧ vF a ≤ x ∧ vF a-uF a ≤ l :=
    fun a => ⟨le_max_right _ _, (clipped_lengths (hg a).2.1 (hg a).2.2.2).2.1,
      max_le (hg a).2.2.1 hbX,(clipped_lengths (hg a).2.1 (hg a).2.2.2).2.2.2⟩
  have hm := hfar um vm (fun a => by
    obtain ⟨hm,_,hlen,_⟩ := clipped_lengths (hF a).2.1 (hF a).2.2.2 (c:=t)
    have hu : b ≤ um a := le_min (hF a).1 hbt
    have hv : vm a ≤ t := min_le_right _ _
    exact ⟨hu,hm,by linarith,le_min hlen (by linarith)⟩)
  have hh := hfar uh vh (fun a => by
    obtain ⟨_,hm,_,hlen⟩ := clipped_lengths (hF a).2.1 (hF a).2.2.2 (c:=t)
    have hu : t ≤ uh a := le_max_right _ _
    have hv : vh a ≤ x := max_le (hF a).2.2.1 (by linarith)
    exact ⟨hbt.trans hu,hm,hv,le_min hlen (by linarith)⟩)
  have he : ∀ a ∈ s, err x N a (u a) (v a) =
      err x N a (ul a) (vl a)+err x N a (um a) (vm a)+err x N a (uh a) (vh a) := by
    intro a ha
    have h1 := err_cut x N a (u:=u₀ a) (v:=v₀ a) bc
    have h2 := err_cut x N a (u:=uF a) (v:=vF a) tc
    change _ = _ at h2
    have h1' : err x N a (u₀ a) (v₀ a)=err x N a (ul a) (vl a)+err x N a (uF a) (vF a) := h1
    have h2' : err x N a (uF a) (vF a)=err x N a (um a) (vm a)+err x N a (uh a) (vh a) := h2
    have h3 : err x N a (u₀ a) (v₀ a)=err x N a (u a) (v a) := by simp [u₀,v₀,ha]
    linarith only [h1',h2',h3]
  calc
    _ ≤ ∑ a ∈ s,(|err x N a (ul a) (vl a)|+|err x N a (um a) (vm a)|+|err x N a (uh a) (vh a)|) := by
      refine sum_le_sum fun a ha => ?_
      rw [he a ha]
      exact (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ ≤ _ := by simp only [sum_add_distrib]; linarith
end
end KcShift95
