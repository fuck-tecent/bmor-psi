import Conjectures.BenGreen.U4Quadratic.Penalties

/-
Version 4.36 port of PFRLogM by Tomás Correia, with the Goldbach cube and exponent comparison.
https://github.com/Toolbloxindex/solved-problems/tree/460b965a5f8614f2d6ca46ba9380830bb163d9e7/research/pfr-optimal-log-torsion/verify/lean4

MIT License

Copyright (c) 2026 Tomás Correia

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the “Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

/- PFRLogM.Observations -/
/-!
All observations here are maps out of one finite probability space. Refinement of a
label means that its value determines the coarser label. The sign in the cost P
is selected after averaging over the fibres. This choice permits both directions
of the comparison under refinement.
-/

namespace PFRLogM
noncomputable section
open Classical

variable {Ω α β γ δ : Type*} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
variable {G : Type*} [AddCommGroup G] [Fintype G]

def pair (X : Ω → α) (Y : Ω → β) (ω : Ω) := (X ω, Y ω)


def E (μ : Dist Ω) (X : Ω → α) := H (μ.map X)
def C (μ : Dist Ω) (X : Ω → α) (L : Ω → β) := H_cond (μ.map ((PFRLogM.pair X L)))
def Determines (X : Ω → α) (Y : Ω → β) := ∀ i j, X i = X j → Y i = Y j


omit [Fintype α] [Fintype β] in
theorem Determines.factor {X : Ω → α} {Y : Ω → β} (h : (PFRLogM.Determines X Y)) (μ : Dist Ω) :
    ∃ f : α → β, ∀ i, f (X i) = Y i := by
  let : Nonempty Ω := μ.nonempty
  refine ⟨fun a => Y (Function.invFun X a), fun i => h _ _ ?_⟩
  exact Function.invFun_eq ⟨i,rfl⟩

theorem E_eq (μ : Dist Ω) {X : Ω → α} {Y : Ω → β} (h : (PFRLogM.Determines X Y)) (g : (PFRLogM.Determines Y X)) :
    E μ X = E μ Y := by
  obtain ⟨f,hf⟩ := h.factor μ
  obtain ⟨k,hk⟩ := g.factor μ
  exact H_map_eq_of_determine_on_supp ⟨f, fun i _ => hf i⟩ ⟨k, fun i _ => hk i⟩

theorem E_inj (μ : Dist Ω) {X : Ω → α} (h : Function.Injective X) :
    E μ X = H μ := H_map_injective μ h

theorem E_ind (μ : Dist Ω) {X : Ω → α} {Y : Ω → β}
    (h : μ.map ((PFRLogM.pair X Y)) = (μ.map X).prod (μ.map Y)) :
    E μ ((PFRLogM.pair X Y)) = E μ X + E μ Y := by
  unfold E
  rw [h, H_prod]

theorem E_sub (μ : Dist Ω) (X : Ω → α) (Y : Ω → β) :
    E μ ((PFRLogM.pair X Y)) ≤ E μ X + E μ Y := by
  have h := H_le_fst_add_snd (μ.map ((PFRLogM.pair X Y)))
  rw [← Dist.map_fst_eq_fst, ← Dist.map_snd_eq_snd, Dist.map_comp, Dist.map_comp] at h
  exact h

theorem C_eq (μ : Dist Ω) (X : Ω → α) (L : Ω → β) :
    C μ X L = E μ ((PFRLogM.pair X L)) - E μ L := by
  unfold C
  rw [H_cond_eq_sub, ← Dist.map_snd_eq_snd, Dist.map_comp]
  rfl

theorem C_le (μ : Dist Ω) (X : Ω → α) (L : Ω → β) : C μ X L ≤ E μ X := by
  rw [C_eq]
  exact sub_le_iff_le_add.mpr (E_sub μ X L)

theorem C_mono (μ : Dist Ω) (X : Ω → α) {L : Ω → β} {R : Ω → γ} (h : (PFRLogM.Determines L R)) :
    C μ X L ≤ C μ X R := by
  obtain ⟨f,hf⟩ := h.factor μ
  exact H_cond_le_of_factor_on_supp ⟨f, fun i _ => hf i⟩

theorem C_sub (μ : Dist Ω) (X : Ω → α) (Y : Ω → β) (L : Ω → γ) :
    C μ ((PFRLogM.pair X Y)) L ≤ C μ X L + C μ Y L := by
  rw [C_eq, C_eq, C_eq]
  have h : E μ ((PFRLogM.pair ((PFRLogM.pair X Y)) L)) + E μ L ≤ E μ ((PFRLogM.pair X L)) + E μ ((PFRLogM.pair Y L)) :=
    H_submodularity_map μ X Y L
  linarith

theorem C_chain (μ : Dist Ω) (X : Ω → α) (Y : Ω → β) (L : Ω → γ) :
    C μ ((PFRLogM.pair X Y)) L = C μ X ((PFRLogM.pair Y L)) + C μ Y L := by
  rw [C_eq, C_eq, C_eq, E_eq μ (X := (PFRLogM.pair ((PFRLogM.pair X Y)) L)) (Y := (PFRLogM.pair X (PFRLogM.pair Y L)))
    (by simp [Determines,pair]; aesop) (by simp [Determines,pair]; aesop)]
  ring

theorem C_det (μ : Dist Ω) {X : Ω → α} {Y : Ω → β} {L : Ω → γ} {R : Ω → δ}
    (h : (PFRLogM.Determines ((PFRLogM.pair X L)) ((PFRLogM.pair Y R)))) (g : (PFRLogM.Determines ((PFRLogM.pair Y R)) ((PFRLogM.pair X L)))) (hl : (PFRLogM.Determines L R)) (hr : (PFRLogM.Determines R L)) :
    C μ X L = C μ Y R := by rw [C_eq, C_eq, E_eq μ h g, E_eq μ hl hr]

theorem C_shift (μ : Dist Ω) {X Y : Ω → G} {L : Ω → α} (h : (PFRLogM.Determines L (X - Y))) :
    C μ X L = C μ Y L := by
  rw [C_eq,C_eq]; congr 1
  apply E_eq <;> intro i j hij <;> obtain ⟨h₁,h₂⟩ := Prod.mk.inj hij <;>
    have h₃ := h i j h₂ <;> simp only [Pi.sub_apply,h₁] at h₃ <;>
    exact Prod.ext (by simpa [pair] using h₃) h₂

theorem cond_map (μ : Dist (α × β)) (f : α → γ) (F : Dist γ → ℝ) :
    condPenalty F (μ.map (fun p => (f p.1, p.2))) = ∑ l, μ.snd.p l * F ((μ.condFst l).map f) := by
  have he : (μ.map (fun p => (f p.1,p.2))).snd = μ.snd := by
    rw [← Dist.map_snd_eq_snd, Dist.map_comp]
    exact μ.map_snd_eq_snd
  unfold condPenalty
  simp_rw [he, Dist.condFst_map_left]

theorem cond_joint (w : Dist β) (Z : β → Dist α) (F : Dist α → ℝ) :
    condPenalty F (Dist.jointOfCond w Z) = ∑ l, w.p l * F (Z l) := by
  unfold condPenalty
  rw [Dist.jointOfCond_snd]
  refine Finset.sum_congr rfl fun l _ => ?_
  rcases (w.nonneg l).eq_or_lt with h|h
  · rw [← h, zero_mul, zero_mul]
  rw [Dist.jointOfCond_condFst_of_pos w Z h]

def J (τ : Dist G → ℝ) (μ : Dist Ω) (X : Ω → G) (L : Ω → α) :=
  condPenalty τ (μ.map ((PFRLogM.pair X L)))

/-- The sign is selected after averaging over every conditioning label. -/
def P (τ : Dist G → ℝ) (μ : Dist Ω) (X : Ω → G) (L : Ω → α) :=
  2 * min (J τ μ X L) (J τ μ (-X) L)

def cost (τ : Dist G → ℝ) (X : Dist G) := 2 * min (τ X) (τ X.neg)

variable {τ : Dist G → ℝ}

theorem J_shift (ht : TwoSidedAdmissible τ) (μ : Dist Ω)
    {X Y : Ω → G} {L : Ω → α} (h : (PFRLogM.Determines L (X - Y))) :
    J τ μ X L = J τ μ Y L := by
  obtain ⟨g,hg⟩ := h.factor μ
  let e : G × α ≃ G × α :=
    ⟨fun p => (p.1 + g p.2,p.2),fun p => (p.1 - g p.2,p.2),
      fun p => by simp, fun p => by simp⟩
  let ν := μ.map ((PFRLogM.pair Y L))
  have he : μ.map ((PFRLogM.pair X L)) = ν.map e := by
    unfold ν
    rw [Dist.map_comp]
    congr 1
    funext i
    exact Prod.ext (by simp [e,pair,hg]) rfl
  have hs : (ν.map e).snd = ν.snd := by
    rw [← Dist.map_snd_eq_snd, Dist.map_comp]
    exact ν.map_snd_eq_snd
  unfold J condPenalty
  rw [he, hs]
  refine Finset.sum_congr rfl fun l _ => ?_
  rcases (ν.snd.nonneg l).eq_or_lt with hz|hz
  · change ν.snd.p l * _ = ν.snd.p l * _
    rw [← hz, zero_mul, zero_mul]
  have hc : (ν.map e).condFst l = (ν.condFst l).translate (g l) := by
    apply PFRLogM.Dist.ext; rintro x
    rw [Dist.condFst_p_of_pos (show 0 < (ν.map e).snd.p l by rwa [hs]), hs,
      Dist.map_p_equiv, Dist.translate_p, Dist.condFst_p_of_pos hz]
    rfl
  rw [hc, ht.trans_inv]

theorem P_shift (ht : TwoSidedAdmissible τ) (μ : Dist Ω)
    {X Y : Ω → G} {L : Ω → α} (h : (PFRLogM.Determines L (X - Y))) :
    P τ μ X L = P τ μ Y L := by
  unfold P
  rw [J_shift ht μ h, J_shift ht μ (X := -X) (Y := -Y) (L := L)]
  intro i j hij
  simpa only [Pi.sub_apply,Pi.neg_apply,neg_sub_neg, neg_sub] using congrArg Neg.neg (h i j hij)

theorem P_neg (τ : Dist G → ℝ) (μ : Dist Ω) (X : Ω → G) (L : Ω → α) :
    P τ μ (-X) L = P τ μ X L := by unfold P; rw [neg_neg,min_comm]

theorem J_cond (ht : TwoSidedAdmissible τ) (μ : Dist Ω) (X : Ω → G) (L : Ω → α) :
    |J τ μ X L - τ (μ.map X)| ≤ 1/2 * (E μ X - C μ X L) := by
  have h := ht.cond_bound_any (μ.map ((PFRLogM.pair X L)))
  rw [I_mut_eq_sub_cond, ← Dist.map_fst_eq_fst, Dist.map_comp] at h
  exact h

theorem J_refine (ht : TwoSidedAdmissible τ) (μ : Dist Ω) (X : Ω → G)
    {L : Ω → α} {R : Ω → β} (h : (PFRLogM.Determines L R)) :
    |J τ μ X L - J τ μ X R| ≤ 1/2 * (C μ X R - C μ X L) := by
  obtain ⟨f,hf⟩ := h.factor μ
  let ν := μ.map ((PFRLogM.pair X L))
  let ξ := μ.map ((PFRLogM.pair X R))
  let ρ := ν.snd.map ((PFRLogM.pair id f))
  have hs : ρ.snd = ξ.snd := by
    unfold ρ ν ξ
    rw [← Dist.map_snd_eq_snd, Dist.map_comp, ← Dist.map_snd_eq_snd, Dist.map_comp,
      ← Dist.map_snd_eq_snd, Dist.map_comp, Dist.map_comp]
    congr 1
    funext i
    exact hf i
  have hw (l : α) (r : β) : ρ.p (l,r) = if f l = r then ν.snd.p l else 0 := by
    simp [ρ, Dist.map_p, Finset.sum_filter, pair, ite_and]
  have he (r : β) (hr : 0 < ρ.snd.p r) :
      Dist.mix (ρ.condFst r) ν.condFst = ξ.condFst r := by
    apply PFRLogM.Dist.ext; rintro x
    apply mul_left_cancel₀ hr.ne'
    rw [Dist.mix_p, Finset.mul_sum]
    simp_rw [← mul_assoc, Dist.mul_condFst_p, hw, ite_mul, zero_mul, Dist.mul_condFst_p]
    rw [hs, Dist.mul_condFst_p]
    have hmap : ξ = ν.map (fun p => (p.1,f p.2)) := by
      unfold ν ξ
      rw [Dist.map_comp]
      congr 1
      funext i
      exact Prod.ext rfl (hf i).symm
    rw [hmap]
    simp [Dist.map_p, Finset.sum_filter, Fintype.sum_prod_type, ite_and]
  have tower (F : Dist G → ℝ) : condPenalty F ν =
      ∑ r, ρ.snd.p r * ∑ l, (ρ.condFst r).p l * F (ν.condFst l) := by
    simp_rw [Finset.mul_sum, ← mul_assoc, Dist.mul_condFst_p]
    rw [Finset.sum_comm]
    unfold condPenalty
    refine Finset.sum_congr rfl fun l _ => ?_
    simp [hw]
  change |condPenalty τ ν - condPenalty τ ξ| ≤ 1/2 * (condPenalty H ξ - condPenalty H ν)
  rw [tower τ, tower H]
  unfold condPenalty
  rw [← hs, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  refine Finset.sum_le_sum fun r _ => ?_
  rcases (ρ.snd.nonneg r).eq_or_lt with hr|hr
  · simp [← hr]
  have hc := ht.cond_bound_any (Dist.jointOfCond (ρ.condFst r) ν.condFst)
  rw [I_mut_eq_sub_cond, Dist.jointOfCond_fst, he r hr, cond_joint] at hc
  change |_ - _| ≤ 1/2 * (_ - condPenalty H _) at hc
  rw [cond_joint] at hc
  rw [← mul_sub, abs_mul, abs_of_nonneg hr.le, ← mul_sub, mul_left_comm (1/2 : ℝ)]
  exact mul_le_mul_of_nonneg_left hc hr.le

theorem min_lip {a b c d t : ℝ} (h : |a-b| ≤ 1/2 * t) (k : |c-d| ≤ 1/2 * t) :
    |2 * min a c - 2 * min b d| ≤ t := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  obtain ⟨k₁,k₂⟩ := abs_le.mp k
  rw [abs_le]
  simp only [min_def]
  split_ifs <;> constructor <;> linarith

theorem E_neg (μ : Dist Ω) (X : Ω → G) : E μ (-X) = E μ X :=
  E_eq μ (by simp [Determines]) (by simp [Determines])

theorem C_neg (μ : Dist Ω) (X : Ω → G) (L : Ω → α) : C μ (-X) L = C μ X L := by
  rw [C_eq,C_eq]; congr 1
  apply E_eq <;> simp [Determines,pair]

theorem P_refine (ht : TwoSidedAdmissible τ) (μ : Dist Ω) (X : Ω → G)
    {L : Ω → α} {R : Ω → β} (h : (PFRLogM.Determines L R)) :
    |P τ μ X L - P τ μ X R| ≤ C μ X R - C μ X L := by
  have hn := J_refine ht μ (-X) h
  rw [C_neg,C_neg] at hn
  exact min_lip (J_refine ht μ X h) hn

theorem P_cond (ht : TwoSidedAdmissible τ) (μ : Dist Ω) (X : Ω → G) (L : Ω → α) :
    |P τ μ X L - cost τ (μ.map X)| ≤ E μ X - C μ X L := by
  have hn := J_cond ht μ (-X) L
  rw [C_neg,E_neg] at hn
  unfold cost Dist.neg
  rw [Dist.map_comp]
  exact min_lip (J_cond ht μ X L) hn

theorem cost_neg (τ : Dist G → ℝ) (X : Dist G) : cost τ X.neg = cost τ X := by
  unfold cost
  rw [Dist.neg_neg, min_comm]

theorem cost_conv (ht : TwoSidedAdmissible τ) (X Y : Dist G) :
    |cost τ (X.conv Y) - cost τ X| ≤ H (X.conv Y) - H X := by
  have hn := ht.conv_bound_abs X.neg Y.neg
  rw [← Dist.conv_neg, H_neg, H_neg] at hn
  exact min_lip (ht.conv_bound_abs X Y) hn

theorem P_eq (ht : TwoSidedAdmissible τ) (μ : Dist Ω) (X : Ω → G)
    {L : Ω → α} {R : Ω → β} (h : (PFRLogM.Determines L R)) (k : (PFRLogM.Determines R L)) :
    P τ μ X L = P τ μ X R := by
  have g := P_refine ht μ X h
  have f := C_mono μ X k
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (by linarith : |P τ μ X L - P τ μ X R| ≤ 0))

end
end PFRLogM

/- PFRLogM.Extremum -/
/-!
The comparison uses independent addition and a positive reciprocal coefficient q.
The scale k is the actual distance of the extremal pair. Retaining k throughout
also covers the case of distance zero.
-/

namespace PFRLogM
noncomputable section

variable {G : Type*} [AddCommGroup G] [Fintype G]
variable {τ : Dist G → ℝ} {q p k : ℝ} {X Y : Dist G}

def D (X Y : Dist G) := H (X.conv Y) - (H X + H Y)/2

theorem D_eq (X Y : Dist G) : D X Y = ruzsaDist X Y.neg := by
  unfold D ruzsaDist
  rw [Dist.sub_eq_conv_neg, Dist.neg_neg, H_neg]
  ring

structure Comparison (τ : Dist G → ℝ) (q p k : ℝ) : Prop where
  adm : TwoSidedAdmissible τ
  pos : 0 < q
  test : ∀ U V : Dist G, k + q * (p - (cost τ U + cost τ V)/2) ≤ D U V

def Extremal (τ : Dist G → ℝ) (q : ℝ) (X Y : Dist G) :=
  Comparison τ q ((cost τ X + cost τ Y)/2) (D X Y)

theorem symm_admissible (ht : TwoSidedAdmissible τ) :
    OneSidedAdmissible (fun X => min (τ X) (τ X.neg)) where
  trans_inv := fun X g => by rw [Dist.neg_translate,ht.trans_inv,ht.trans_inv]
  conv_bound := fun X Y => by
    have h := (abs_le.mp (cost_conv ht X Y)).2
    unfold cost at h
    linarith
  cond_bound := fun μ => by
    let ν := μ.map (fun p => (-p.1,p.2))
    have h₁ : ν.fst = μ.fst.neg := by
      unfold ν Dist.neg
      rw [← Dist.map_fst_eq_fst, Dist.map_comp, ← Dist.map_fst_eq_fst, Dist.map_comp]
      rfl
    have h₂ : I_mut ν = I_mut μ := I_mut_map_equiv μ (Equiv.neg _) (Equiv.refl _)
    have h₃ := (abs_le.mp (ht.cond_bound ν)).2
    rw [h₁,h₂,cond_map μ Neg.neg] at h₃
    rw [min_def]
    split
    · apply le_trans _ (ht.toOneSidedAdmissible.cond_bound μ)
      exact Finset.sum_le_sum fun l _ =>
        mul_le_mul_of_nonneg_left (min_le_left _ _) (μ.snd.nonneg l)
    · apply le_trans _ (sub_le_iff_le_add'.mp h₃)
      exact Finset.sum_le_sum fun l _ =>
        mul_le_mul_of_nonneg_left (min_le_right _ _) (μ.snd.nonneg l)

theorem exists_extremal (ht : TwoSidedAdmissible τ) (hq : 0 < q) :
    ∃ X Y, Extremal τ q X Y := by
  obtain ⟨Z,hZ⟩ := exists_min_phi (p := 2) q hq.le (symm_admissible ht)
  refine ⟨Z 0,Z 1,ht,hq,fun U V => ?_⟩
  let W : Fin 2 → Dist G := fun i => if i = 0 then U else V
  have h := hZ W
  simp only [multiDist,Dist.sumPi_fin_two,Fin.sum_univ_two,Nat.cast_ofNat,
    show W 0 = U by simp [W], show W 1 = V by simp [W]] at h
  unfold D cost
  linarith

variable {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]

theorem avg_cost (τ : Dist G → ℝ) (μ : Dist Ω) (X : Ω → G) (L : Ω → α) :
    condPenalty (cost τ) (μ.map ((PFRLogM.pair X L))) ≤ P τ μ X L := by
  let ν := μ.map ((PFRLogM.pair X L))
  have he : μ.map ((PFRLogM.pair (-X) L)) = ν.map (fun p => (-p.1,p.2)) := by
    unfold ν
    rw [Dist.map_comp]
    rfl
  unfold P J
  rw [he,cond_map ν Neg.neg,min_def]
  unfold condPenalty
  split <;> rw [Finset.mul_sum] <;> apply Finset.sum_le_sum <;> intro l hl <;>
    unfold cost <;> rw [mul_left_comm (2:ℝ)] <;>
    apply mul_le_mul_of_nonneg_left _ (ν.snd.nonneg l) <;>
    apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
  · exact min_le_left _ _
  · exact min_le_right _ _

theorem Comparison.conditional (a : Comparison τ q p k)
    (μ : Dist Ω) (U V : Ω → G) (L : Ω → α)
    (hi : C μ ((PFRLogM.pair U V)) L = C μ U L + C μ V L) :
    k + q * (p - (P τ μ U L + P τ μ V L)/2) ≤
      C μ (U + V) L - (C μ U L + C μ V L)/2 := by
  let ν := μ.map ((PFRLogM.pair ((PFRLogM.pair U V)) L))
  have conv (f : G × G → G) (F : Dist G → ℝ) :
      condPenalty F (μ.map ((PFRLogM.pair (f ∘ ((PFRLogM.pair U V))) L))) =
      ∑ l, ν.snd.p l * F ((ν.condFst l).map f) := by
    rw [← cond_map]
    unfold ν
    rw [Dist.map_comp]
    rfl
  have hU (F : Dist G → ℝ) : condPenalty F (μ.map ((PFRLogM.pair U L))) =
      ∑ l, ν.snd.p l * F (ν.condFst l).fst := by
    have hh := conv Prod.fst F; simp only [Dist.map_fst_eq_fst] at hh; exact hh
  have hV (F : Dist G → ℝ) : condPenalty F (μ.map ((PFRLogM.pair V L))) =
      ∑ l, ν.snd.p l * F (ν.condFst l).snd := by
    have hh := conv Prod.snd F; simp only [Dist.map_snd_eq_snd] at hh; exact hh
  have hS : C μ (U+V) L = ∑ l, ν.snd.p l * H ((ν.condFst l).map (fun p => p.1 + p.2)) :=
    conv (fun p => p.1 + p.2) H
  have hz : I_cmut ν = 0 := by
    rw [I_cmut_eq_H_cond]
    unfold ν
    rw [Dist.map_comp, Dist.map_comp]
    exact sub_eq_zero.mpr hi.symm
  have hpoint (l : α) (hl : 0 < ν.snd.p l) :
      ν.condFst l = (ν.condFst l).fst.prod (ν.condFst l).snd := by
    apply (I_mut_eq_zero_iff _).mp
    have h := Finset.single_le_sum (f := fun i => ν.snd.p i * I_mut (ν.condFst i))
      (fun i _ => mul_nonneg (ν.snd.nonneg i) (I_mut_nonneg _)) (Finset.mem_univ l)
    unfold I_cmut at hz
    rw [hz] at h
    exact le_antisymm (nonpos_of_mul_nonpos_right h hl) (I_mut_nonneg _)
  have hsum : ∑ l, ν.snd.p l * (k + q * (p -
      (cost τ (ν.condFst l).fst + cost τ (ν.condFst l).snd)/2)) ≤
      ∑ l, ν.snd.p l * (H ((ν.condFst l).map (fun p => p.1+p.2)) -
        (H (ν.condFst l).fst + H (ν.condFst l).snd)/2) := by
    refine Finset.sum_le_sum fun l _ => ?_
    rcases (ν.snd.nonneg l).eq_or_lt with hl|hl
    · simp [← hl]
    apply mul_le_mul_of_nonneg_left _ hl.le
    have e := congrArg (fun Z : Dist (G × G) => H (Z.map (fun p => p.1 + p.2))) (hpoint l hl)
    exact (a.test _ _).trans_eq (congrArg (· - (H (ν.condFst l).fst + H (ν.condFst l).snd)/2) e.symm)
  have hu := avg_cost τ μ U L
  have hv := avg_cost τ μ V L
  rw [hU] at hu
  rw [hV] at hv
  rw [hS, show C μ U L = _ from hU H, show C μ V L = _ from hV H]
  simp only [mul_add,mul_sub,← mul_div_assoc, mul_left_comm (ν.snd.p _) q,
    Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_div,← Finset.mul_sum] at hsum
  rw [← Finset.sum_mul, ν.snd.sum_eq_one, ← Finset.sum_mul, ν.snd.sum_eq_one] at hsum
  linarith [mul_le_mul_of_nonneg_left hu a.pos.le, mul_le_mul_of_nonneg_left hv a.pos.le]

end
end PFRLogM

/- PFRLogM.Independent -/
namespace PFRLogM
noncomputable section

variable {Ω α β γ δ : Type*} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
variable {G : Type*} [AddCommGroup G] [Fintype G]
variable {τ : Dist G → ℝ} {q p k : ℝ}

theorem E_pair (μ : Dist Ω) (X : Ω → α) (Y : Ω → β) :
    E μ ((PFRLogM.pair X Y)) = C μ X Y + E μ Y := by rw [C_eq]; ring

theorem E_comm (μ : Dist Ω) (X : Ω → α) (Y : Ω → β) :
    E μ ((PFRLogM.pair X Y)) = E μ ((PFRLogM.pair Y X)) :=
  E_eq _ (by simp [Determines,pair,and_comm]) (by simp [Determines,pair,and_comm])

theorem C_comm (μ : Dist Ω) (X : Ω → α) (Y : Ω → β) (L : Ω → γ) :
    C μ ((PFRLogM.pair X Y)) L = C μ ((PFRLogM.pair Y X)) L := by
  rw [C_eq,C_eq]; congr 1
  apply E_eq <;> simp [Determines,pair,and_comm]

theorem C_complement (μ : Dist Ω) (X Y : Ω → G) (L : Ω → α) :
    C μ X ((PFRLogM.pair (X+Y) L)) = C μ ((PFRLogM.pair X Y)) L - C μ (X+Y) L := by
  rw [eq_sub_iff_add_eq,← C_chain,C_eq,C_eq]; congr 1
  apply E_eq <;> intro i j hij <;> simp only [pair,Prod.mk.injEq,Pi.add_apply] at hij ⊢
  · have hh := hij.1.2
    rw [hij.1.1,add_right_inj] at hh
    exact ⟨⟨hij.1.1,hh⟩,hij.2⟩
  · simp [hij.1.1,hij.1.2,hij.2]

theorem C_sum (μ : Dist Ω) (X Y : Ω → G) :
    C μ X (X+Y) = E μ ((PFRLogM.pair X Y)) - E μ (X+Y) := by
  rw [C_eq]; congr 1
  apply E_eq <;> intro i j hij <;> simp only [pair,Prod.mk.injEq,Pi.add_apply] at hij ⊢
  · have hh := hij.2
    rw [hij.1,add_right_inj] at hh
    exact ⟨hij.1,hh⟩
  · simp [hij.1,hij.2]

theorem E_prod (μ : Dist α) (ν : Dist β) (X : α → γ) (Y : β → δ) :
    E (μ.prod ν) (fun x => (X x.1,Y x.2)) = E μ X + E ν Y := by
  unfold E
  rw [Dist.prod_map,H_prod]

theorem map_left (μ : Dist α) (ν : Dist β) (X : α → γ) :
    (μ.prod ν).map (fun x => X x.1) = μ.map X := by
  calc _ = ((μ.prod ν).map Prod.fst).map X := by rw [Dist.map_comp]; rfl
       _ = _ := by rw [Dist.map_fst_eq_fst,Dist.prod_fst]

theorem map_right (μ : Dist α) (ν : Dist β) (X : β → γ) :
    (μ.prod ν).map (fun x => X x.2) = ν.map X := by
  calc _ = ((μ.prod ν).map Prod.snd).map X := by rw [Dist.map_comp]; rfl
       _ = _ := by rw [Dist.map_snd_eq_snd,Dist.prod_snd]

theorem map_swap_middle (μ : Dist α) (ν : Dist β) (ρ : Dist γ) (σ : Dist δ) :
    ((μ.prod ν).prod (ρ.prod σ)).map (fun t => ((t.1.1,t.2.1),(t.1.2,t.2.2))) =
    (μ.prod ρ).prod (ν.prod σ) := by
  let e : (α × β) × (γ × δ) ≃ (α × γ) × (β × δ) :=
    ⟨fun t => ((t.1.1,t.2.1),(t.1.2,t.2.2)),fun t => ((t.1.1,t.2.1),(t.1.2,t.2.2)),
      fun _ => rfl,fun _ => rfl⟩
  apply PFRLogM.Dist.ext; rintro ⟨⟨a,c⟩,⟨b,d⟩⟩
  erw [Dist.map_p_equiv _ e]
  simp only [e,Equiv.coe_fn_symm_mk,Dist.prod_p]
  ring

theorem C_split (μ : Dist Ω) (X : Ω → α) (Y : Ω → β) (L : Ω → γ) (R : Ω → δ)
    (hi : E μ ((PFRLogM.pair ((PFRLogM.pair X L)) ((PFRLogM.pair Y R)))) = E μ ((PFRLogM.pair X L)) + E μ ((PFRLogM.pair Y R)))
    (hl : E μ ((PFRLogM.pair L R)) = E μ L + E μ R) :
    C μ ((PFRLogM.pair X Y)) ((PFRLogM.pair L R)) = C μ X L + C μ Y R := by
  rw [C_eq,C_eq,C_eq,hl,← E_eq μ (X := (PFRLogM.pair ((PFRLogM.pair X L)) (PFRLogM.pair Y R))) (Y := (PFRLogM.pair ((PFRLogM.pair X Y)) (PFRLogM.pair L R)))
    (by simp [Determines,pair]; aesop) (by simp [Determines,pair]; aesop), hi]
  ring

theorem C_prod {ε ζ : Type*} [Fintype ε] [Fintype ζ]
    (μ : Dist α) (ν : Dist β) (X : α → γ) (Y : β → δ) (L : α → ε) (R : β → ζ) :
    C (μ.prod ν) (fun t => (X t.1,Y t.2)) (fun t => (L t.1,R t.2)) =
      C μ X L + C ν Y R := by
  have hc := C_split (μ.prod ν) (fun t => X t.1) (fun t => Y t.2)
    (fun t => L t.1) (fun t => R t.2)
    (by
      change _ = H ((μ.prod ν).map (fun t => (X t.1,L t.1))) +
        H ((μ.prod ν).map (fun t => (Y t.2,R t.2)))
      erw [map_left μ ν ((PFRLogM.pair X L)),map_right μ ν ((PFRLogM.pair Y R))]
      exact E_prod μ ν ((PFRLogM.pair X L)) ((PFRLogM.pair Y R)))
    (by
      unfold E
      rw [map_left,map_right]
      exact E_prod μ ν L R)
  unfold C at hc
  erw [map_left μ ν ((PFRLogM.pair X L)),map_right μ ν ((PFRLogM.pair Y R))] at hc
  exact hc

omit [AddCommGroup G] in
theorem split_info (μ : Dist Ω) (U V : Ω → G) (L : Ω → α) (R : Ω → β)
    (hi : C μ ((PFRLogM.pair U V)) ((PFRLogM.pair L R)) = C μ U L + C μ V R) :
    C μ U ((PFRLogM.pair L R)) = C μ U L ∧ C μ V ((PFRLogM.pair L R)) = C μ V R := by
  have h₁ := C_mono μ U (L := (PFRLogM.pair L R)) (R := L) (fun _ _ h => (Prod.mk.inj h).1)
  have h₂ := C_mono μ V (L := (PFRLogM.pair L R)) (R := R) (fun _ _ h => (Prod.mk.inj h).2)
  constructor <;> linarith [C_sub μ U V ((PFRLogM.pair L R))]

theorem P_same (ht : TwoSidedAdmissible τ) (μ : Dist Ω) (U : Ω → G)
    {L : Ω → α} {R : Ω → β} (hf : (PFRLogM.Determines L R)) (he : C μ U L = C μ U R) :
    P τ μ U L = P τ μ U R := by
  have h := P_refine ht μ U hf
  rw [he,sub_self] at h
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h)

theorem Comparison.split (a : Comparison τ q p k) (μ : Dist Ω)
    (U V : Ω → G) (L : Ω → α) (R : Ω → β)
    (hi : C μ ((PFRLogM.pair U V)) ((PFRLogM.pair L R)) = C μ U L + C μ V R) :
    k + q * (p - (P τ μ U L + P τ μ V R)/2) ≤
      C μ (U+V) ((PFRLogM.pair L R)) - (C μ U L + C μ V R)/2 := by
  obtain ⟨u,v⟩ := split_info μ U V L R hi
  have hc := a.conditional μ U V ((PFRLogM.pair L R)) (by rw [u,v,hi])
  rw [P_same (L := (PFRLogM.pair L R)) (R := L) a.adm μ U (fun _ _ h => (Prod.mk.inj h).1) u,
    P_same (L := (PFRLogM.pair L R)) (R := R) a.adm μ V (fun _ _ h => (Prod.mk.inj h).2) v,u,v] at hc
  exact hc

theorem P_add (ht : TwoSidedAdmissible τ) (μ : Dist Ω) (U V : Ω → G) (L : Ω → α)
    (hi : C μ ((PFRLogM.pair U V)) L = C μ U L + C μ V L) :
    P τ μ (U+V) L ≤ P τ μ U L + C μ (U+V) L - C μ U L := by
  rw [C_chain] at hi
  have hf : (PFRLogM.Determines ((PFRLogM.pair V L)) L) := fun _ _ h => (Prod.mk.inj h).2
  have hg : (PFRLogM.Determines ((PFRLogM.pair V L)) ((U+V)-U)) := by
    intro i j h
    simpa using (show V i = V j from (Prod.mk.inj h).1)
  have h₁ := (abs_le.mp (P_refine ht μ (U+V) hf)).1
  rw [P_shift ht μ hg, P_same ht μ U hf (add_right_cancel hi), C_shift μ hg, add_right_cancel hi] at h₁
  linarith

end
end PFRLogM

/- PFRLogM.Projection -/
/-!
Adding a column to the projected pair can only increase the score. The width
retains information about the entire sum, including coordinates discarded by
the projection. The grid proof uses this for both the identity and first projection.
-/

namespace PFRLogM
noncomputable section

variable {G S T : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup S] [Fintype S]
  [AddCommGroup T] [Fintype T]
variable {τ : Dist G → ℝ} {q : ℝ} {X Y : Dist G}

def meanH (X Y : Dist G) := (H X + H Y)/2
def width (π : S →+ T) (R R' : Dist S) :=
  C (R.prod R') (fun p => π p.1) (fun p => p.1+p.2)
def score (q : ℝ) (π : S →+ T) (R R' : Dist S) :=
  width π R R' - (1-q)*meanH (R.map π) (R'.map π)
def push (R : Dist S) (X : Dist G) (f : G →+ S) := R.conv (X.map f)

theorem width_id (R R' : Dist S) :
    width (AddMonoidHom.id S) R R' = H R + H R' - H (R.conv R') := by
  have he := C_sum (R.prod R') Prod.fst Prod.snd
  change _ = H ((R.prod R').map id) - H (R.conv R') at he
  rw [Dist.map_id,H_prod] at he
  exact he

omit [AddCommGroup G] in
theorem map_id_hom_aux {β : Type*} [Fintype β] (μ : Dist β) :
    μ.map (fun x => x) = μ := μ.map_id

theorem score_id (q : ℝ) (R R' : Dist S) :
    score q (AddMonoidHom.id S) R R' = q * meanH R R' - D R R' := by
  unfold score
  rw [width_id]
  change _ - (1-q)*meanH (R.map id) (R'.map id) = _
  rw [Dist.map_id,Dist.map_id]
  unfold meanH D
  ring

theorem push_map (R : Dist S) (X : Dist G) (f : G →+ S) :
    (R.prod X).map (fun t => t.1 + f t.2) = push R X f := by
  unfold push Dist.conv
  calc _ = ((R.prod X).map (fun t => (id t.1,f t.2))).map (fun t => t.1+t.2) := by
            rw [Dist.map_comp]; rfl
       _ = _ := by rw [Dist.prod_map,Dist.map_id]

theorem push_C (R : Dist S) (X : Dist G) (π : S →+ T) (f : G →+ S) :
    C (R.prod X) Prod.snd (fun t => π (t.1 + f t.2)) =
      H X + H (R.map π) - H ((push R X f).map π) := by
  rw [C_eq]
  have he : E (R.prod X) ((PFRLogM.pair Prod.snd (fun t => π (t.1 + f t.2)))) =
      E (R.prod X) (fun t => (π t.1,id t.2)) := by
    apply E_eq <;> intro i j h <;> simp only [pair,Prod.mk.injEq,map_add,id] at h ⊢
    · have h1 := h.1
      rw [h.1,add_left_inj] at h
      exact ⟨h.2,h1⟩
    · simp [h.1,h.2]
  rw [he,E_prod,add_comm]
  unfold E
  rw [Dist.map_id,← push_map,Dist.map_comp]
  rfl

theorem C_left {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (μ : Dist α) (ν : Dist β) (X : α → γ) (L : α → δ) :
    C (μ.prod ν) (fun t => X t.1) (fun t => L t.1) = C μ X L :=
  congrArg H_cond (map_left μ ν ((PFRLogM.pair X L)))

theorem C_right {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (μ : Dist α) (ν : Dist β) (X : β → γ) (L : β → δ) :
    C (μ.prod ν) (fun t => X t.2) (fun t => L t.2) = C ν X L :=
  congrArg H_cond (map_right μ ν ((PFRLogM.pair X L)))

set_option maxHeartbeats 1200000 in
theorem score_push (a : Extremal τ q X Y) (π : S →+ T) (R R' : Dist S) (f : G →+ S) :
    score q π R R' ≤ score q π (push R X f) (push R' Y f) := by
  let Ω := (S × G) × S × G
  let μ : Dist Ω := (R.prod X).prod (R'.prod Y)
  let U : Ω → G := fun t => t.1.2
  let V : Ω → G := fun t => t.2.2
  let F : S × G → S := fun t => t.1+f t.2
  let A : Ω → T := fun t => π (F t.1)
  let B : Ω → T := fun t => π (F t.2)
  let Z : Ω → S := fun t => t.1.1 + t.2.1
  let W : Ω → S := fun t => F t.1 + F t.2
  let I : Ω → T := fun t => π t.1.1
  have hU : μ.map U = X := by
    unfold μ U
    rw [map_left _ _ Prod.snd,Dist.map_snd_eq_snd,Dist.prod_snd]
  have hV : μ.map V = Y := by
    unfold μ V
    rw [map_right _ _ Prod.snd,Dist.map_snd_eq_snd,Dist.prod_snd]
  have hA : C μ U A = H X + H (R.map π) - H ((push R X f).map π) :=
    (C_left (R.prod X) (R'.prod Y) Prod.snd (fun t => π (F t))).trans (push_C R X π f)
  have hB : C μ V B = H Y + H (R'.map π) - H ((push R' Y f).map π) :=
    (C_right (R.prod X) (R'.prod Y) Prod.snd (fun t => π (F t))).trans (push_C R' Y π f)
  have hi : C μ ((PFRLogM.pair U V)) ((PFRLogM.pair A B)) = C μ U A + C μ V B := by
    rw [hA,hB,← push_C,← push_C]
    exact C_prod (R.prod X) (R'.prod Y) Prod.snd Prod.snd (π ∘ F) (π ∘ F)
  have hcx := (abs_le.mp (P_cond a.adm μ U A)).2
  have hcy := (abs_le.mp (P_cond a.adm μ V B)).2
  unfold E at hcx hcy
  rw [hU] at hcx
  rw [hV] at hcy
  have hl := a.split μ U V A B hi
  have htop : C μ A W = width π (push R X f) (push R' Y f) := by
    unfold width
    rw [← push_map,← push_map,← Dist.prod_map]
    unfold C
    rw [Dist.map_comp]
    rfl
  have hbase : C μ ((PFRLogM.pair I U)) ((PFRLogM.pair Z (U+V))) =
      width π R R' + (H X + H Y - H (X.conv Y)) := by
    rw [← width_id]
    have h := C_prod (R.prod R') (X.prod Y) (fun t => π t.1) Prod.fst
      (fun t => t.1+t.2) (fun t => t.1+t.2)
    unfold C at h
    rw [← map_swap_middle, Dist.map_comp] at h
    exact h
  have hcoord : C μ ((PFRLogM.pair I U)) ((PFRLogM.pair Z (U+V))) = C μ ((PFRLogM.pair U A)) ((PFRLogM.pair Z (U+V))) := by
    rw [C_eq,C_eq]; congr 1
    apply E_eq <;> intro i j h <;> simp only [pair,Prod.mk.injEq,A,I,F,map_add,U] at h ⊢
    · exact ⟨⟨h.1.2,by rw [h.1.1,h.1.2]⟩,h.2⟩
    · have h' := h.1.2
      rw [h.1.1,add_left_inj] at h'
      exact ⟨⟨h',h.1.1⟩,h.2⟩
  have hw : (PFRLogM.Determines ((PFRLogM.pair Z (U+V))) W) := by
    have he (t : Ω) : W t = Z t + f ((U+V) t) := by simp [W,F,Z,U,V,add_add_add_comm]
    intro i j h
    rw [he,he,(Prod.mk.inj h).1,(Prod.mk.inj h).2]
  have hf : (PFRLogM.Determines ((PFRLogM.pair A (PFRLogM.pair Z (U+V)))) ((PFRLogM.pair (U+V) (PFRLogM.pair A B)))) := by
    have he (t : Ω) : B t = π (W t) - A t := by simp [B,A,W]
    intro i j h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    exact Prod.ext (Prod.mk.inj h₂).2 (Prod.ext h₁ (by change B i = B j; rw [he,he,hw i j h₂,h₁]))
  have h₁ := C_mono μ A hw
  have h₂ := C_mono μ U hf
  rw [C_complement,hi] at h₂
  rw [hcoord,C_chain] at hbase
  rw [htop] at h₁
  have hp := a.pos.le
  unfold score meanH
  unfold D at hl
  linarith only [h₁,h₂,hbase,hl,hA,hB,congrArg (q * ·) hA,congrArg (q * ·) hB,
    mul_le_mul_of_nonneg_left hcx hp,mul_le_mul_of_nonneg_left hcy hp]

end
end PFRLogM

/- PFRLogM.Powers -/
namespace PFRLogM
noncomputable section

variable {G S T : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup S] [Fintype S]
  [AddCommGroup T] [Fintype T]
variable {τ : Dist G → ℝ} {q : ℝ} {X Y : Dist G}

theorem Extremal.swap (a : Extremal τ q X Y) : Extremal τ q Y X := by
  unfold Extremal D at *
  rw [Dist.conv_comm,add_comm (H Y),add_comm (cost τ Y)]
  exact a

theorem conv_zero (X : Dist G) : X.conv (Dist.dirac 0) = X := by
  rw [Dist.conv_dirac,Dist.translate_zero]

theorem conv_swap (U V X Y : Dist G) :
    (U.conv V).conv (X.conv Y) = (U.conv X).conv (V.conv Y) := by
  rw [Dist.conv_assoc,← Dist.conv_assoc V,Dist.conv_comm V X,Dist.conv_assoc,Dist.conv_assoc]

theorem sum_empty {ι : Type*} [Fintype ι] [DecidableEq ι] [IsEmpty ι] (Z : ι → Dist G) :
    Dist.sumPi Z = Dist.dirac 0 := by
  have he : (fun t : ι → G => ∑ i, t i) = (fun _ => (0:G)) := by ext; simp
  unfold Dist.sumPi
  rw [he]
  classical
  apply PFRLogM.Dist.ext; rintro x
  by_cases h : 0 = x
  · subst x
    simpa [Dist.map_p,Dist.dirac_p] using (Dist.pi Z).sum_eq_one
  · simp [Dist.map_p,Dist.dirac_p,h,Ne.symm h]

theorem score_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (a : Extremal τ q X Y)
    (π : S →+ T) (R R' : Dist S) (f : ι → G →+ S) :
    score q π R R' ≤ score q π (R.conv (Dist.sumPi fun i => X.map (f i)))
      (R'.conv (Dist.sumPi fun i => Y.map (f i))) := by
  suffices ∀ (n : ℕ) (g : Fin n → G →+ S) (U V : Dist S),
      score q π U V ≤ score q π (U.conv (Dist.sumPi fun i => X.map (g i)))
        (V.conv (Dist.sumPi fun i => Y.map (g i))) by
    let e := (Fintype.equivFin ι).symm
    rw [← Dist.sumPi_equiv e (fun i => X.map (f i)), ← Dist.sumPi_equiv e (fun i => Y.map (f i))]
    exact this _ (fun i => f (e i)) R R'
  intro n
  induction n with
  | zero => intro g U V; rw [sum_empty,sum_empty,conv_zero,conv_zero]
  | succ n ih =>
    intro g U V
    rw [Dist.sumPi_fin_succ,Dist.sumPi_fin_succ,← Dist.conv_assoc,← Dist.conv_assoc]
    exact (score_push a π U V (g 0)).trans (ih (fun i => g i.succ) _ _)

def copies (X : Dist G) : ℕ → Dist G
  | 0 => Dist.dirac 0
  | n+1 => (copies X n).conv X

theorem copies_add (X : Dist G) (m n : ℕ) :
    copies X (m+n) = (copies X m).conv (copies X n) := by
  induction n with
  | zero => simp [copies,conv_zero]
  | succ n ih => rw [Nat.add_succ,copies,ih,Dist.conv_assoc,← copies]

theorem copies_one (X : Dist G) : copies X 1 = X := by
  rw [copies,copies,Dist.conv_comm,conv_zero]

theorem copies_conv (X Y : Dist G) (n : ℕ) :
    copies (X.conv Y) n = (copies X n).conv (copies Y n) := by
  induction n with
  | zero => simp [copies,conv_zero]
  | succ n ih => rw [copies,ih,conv_swap,← copies,← copies]

theorem score_pair (a : Extremal τ q X Y) (R R' : Dist G) :
    score q (AddMonoidHom.id G) R R' ≤
    score q (AddMonoidHom.id G) (R.conv X) (R'.conv Y) := by
  have h := score_push a (AddMonoidHom.id G) R R' (AddMonoidHom.id G)
  change _ ≤ score _ _ (R.conv (X.map id)) (R'.conv (Y.map id)) at h
  rwa [Dist.map_id,Dist.map_id] at h

theorem score_copies (a : Extremal τ q X Y) (n : ℕ) (hn : 1 ≤ n) :
    let N := copies (X.conv Y) n
    D N N ≤ D X Y + q * (H N - meanH X Y) := by
  intro N
  let π := AddMonoidHom.id G
  have he : score q π X Y ≤ score q π N N := by
    unfold N
    clear N
    induction n, hn using Nat.le_induction with
    | base =>
      rw [copies_one]
      have h := score_pair a.swap X Y
      rwa [Dist.conv_comm Y X] at h
    | succ n _ ih =>
      let Z := copies (X.conv Y) n
      have hh := (score_pair a Z Z).trans (score_pair a.swap (Z.conv X) (Z.conv Y))
      rw [Dist.conv_assoc,Dist.conv_assoc,Dist.conv_comm Y X] at hh
      exact ih.trans hh
  unfold π at he
  rw [score_id,score_id,show meanH N N = H N by unfold meanH; ring] at he
  linarith

theorem D_nonneg (X Y : Dist G) : 0 ≤ D X Y := by rw [D_eq]; exact ruzsaDist_nonneg _ _

theorem long_noise (a : Extremal τ q X Y) (L : ℕ) {K : ℝ}
    (hK : 0 ≤ K) (hk : D X Y + q*((2*(L:ℝ)+1)*K) ≤ K) :
    let N := copies (X.conv Y) (2^(2*L))
    H N ≤ meanH X Y + (2*(L:ℝ)+1)*K ∧ D N N ≤ K := by
  have hq := a.pos.le
  have aux (i : ℕ) (hi : i ≤ 2*L) :
      H (copies (X.conv Y) (2^i)) ≤ meanH X Y + ((i:ℝ)+1)*K := by
    induction i with
    | zero =>
      rw [pow_zero,copies_one]
      have h := mul_nonneg hq (show 0 ≤ (2*(L:ℝ)+1)*K by positivity)
      unfold meanH
      unfold D at hk
      push_cast
      linarith
    | succ i ih =>
      specialize ih (by omega)
      let M := copies (X.conv Y) (2^i)
      have hi' : (i:ℝ) ≤ 2*(L:ℝ) := by exact_mod_cast (show i ≤ 2*L by omega)
      have h' : H M - meanH X Y ≤ (2*(L:ℝ)+1)*K :=
        (sub_le_iff_le_add'.mpr ih).trans (mul_le_mul_of_nonneg_right (by linarith) hK)
      have hs : D M M ≤ D X Y + q * (H M - meanH X Y) :=
        score_copies a _ (Nat.one_le_pow _ _ (by decide))
      have hb : D M M ≤ K := by linarith [mul_le_mul_of_nonneg_left h' hq]
      rw [pow_succ,mul_two,copies_add]
      change H (M.conv M) ≤ _
      change H M ≤ _ at ih
      unfold D at hb
      push_cast
      linarith
  intro N
  have ht := aux (2*L) le_rfl
  push_cast at ht
  change H N ≤ _ at ht
  refine ⟨ht,?_⟩
  have hs : D N N ≤ D X Y + q * (H N - meanH X Y) :=
    score_copies a _ (Nat.one_le_pow _ _ (by decide))
  linarith [mul_le_mul_of_nonneg_left ht hq]

end
end PFRLogM

/- PFRLogM.Mask -/
/-!
The recursion separates the low bit from the remaining digits. An independent
noise law masks the low bit. Pushing the other mask through doubling costs no
extra information, including when doubling has a nontrivial kernel.
-/

namespace PFRLogM
noncomputable section

variable {G S T : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup S] [Fintype S]
  [AddCommGroup T] [Fintype T]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def weighted (X : Dist G) (f : ι → G →+ S) := Dist.sumPi fun i => X.map (f i)

theorem weighted_map (X : Dist G) (f : ι → G →+ S) (π : S →+ T) :
    (weighted X f).map π = weighted X (fun i => π.comp (f i)) := by
  unfold weighted
  rw [Dist.sumPi_map_hom]
  simp_rw [Dist.map_comp]
  rfl

theorem weighted_split (X : Dist G) (f : ι → G →+ S) (i : ι) :
    weighted X f = (X.map (f i)).conv (weighted X fun j : {j // j ≠ i} => f j.val) :=
  Dist.sumPi_single_conv _ i

theorem sumPi_const (ι : Type*) [Fintype ι] [DecidableEq ι] (X : Dist G) :
    Dist.sumPi (fun _ : ι => X) = copies X (Fintype.card ι) := by
  rw [← Dist.sumPi_equiv (Fintype.equivFin ι).symm (fun _ => X)]
  suffices ∀ n : ℕ, Dist.sumPi (fun _ : Fin n => X) = copies X n from this _
  intro n
  induction n with
  | zero => rw [sum_empty,copies]
  | succ n ih => rw [Dist.sumPi_fin_succ,ih,Dist.conv_comm,← copies]

def scale (n : ℕ) : G →+ G :=
  ⟨⟨fun x => n • x, smul_zero _⟩, fun x y => smul_add _ x y⟩

def digits (X : Dist G) (c : ι → ℕ) := weighted X fun i => scale (c i)

theorem digit_complete (X : Dist G) (c : ι → ℕ) (hc : ∀ i, c i < 2)
    (n : ℕ) (hn : Fintype.card ι ≤ n) :
    ∃ Z, copies X n = (digits X c).conv Z := by
  let I := {i // c i = 1}
  let J := {i // ¬ c i = 1}
  have hI : Fintype.card I ≤ n := (Fintype.card_subtype_le _).trans hn
  have he : digits X c = copies X (Fintype.card I) := by
    unfold digits weighted
    rw [Dist.sumPi_split (fun i => c i = 1)]
    have hi (i : I) : X.map (scale (c i.val)) = X := by
      rw [i.property]
      exact (congrArg X.map (show (scale 1 : G →+ G).toFun = id by funext x; exact one_smul ℕ x)).trans X.map_id
    have hj (i : J) : X.map (scale (c i.val)) = Dist.dirac 0 := by
      have hh := i.property
      rw [show c i.val = 0 by have := hc i.val; omega]
      apply PFRLogM.Dist.ext; rintro x
      by_cases hx : 0 = x
      · subst x
        simp [scale,Dist.map_p,Dist.dirac_p,X.sum_eq_one]
      · simp [scale,Dist.map_p,Dist.dirac_p,hx,Ne.symm hx]
    simp_rw [hi,hj]
    rw [sumPi_const,sumPi_const]
    have hz (m : ℕ) : copies (Dist.dirac (0:G)) m = Dist.dirac 0 := by
      induction m with
      | zero => rfl
      | succ m ih => rw [copies,conv_zero,ih]
    rw [hz,conv_zero]
  exact ⟨copies X (n-Fintype.card I),by rw [he,← copies_add,Nat.add_sub_of_le hI]⟩

theorem conv_proj (X Y : Dist (G × G)) :
    H (X.conv Y) ≤ H ((X.map Prod.fst).conv (Y.map Prod.fst)) +
      H ((X.map Prod.snd).conv (Y.map Prod.snd)) := by
  have h := H_le_fst_add_snd (X.conv Y)
  rw [← Dist.map_fst_eq_fst,← Dist.map_snd_eq_snd] at h
  change _ ≤ H ((X.conv Y).map (AddMonoidHom.fst G G)) + H ((X.conv Y).map (AddMonoidHom.snd G G)) at h
  rw [Dist.conv_map_hom,Dist.conv_map_hom] at h
  exact h

theorem mask_pair (X : Dist (G × G)) (N M : Dist G) (φ : G × G →+ G) :
    H (((N.prod M).map φ).conv (X.map φ)) - H ((N.prod M).map φ) ≤
    (H (N.conv (X.map Prod.fst))-H N) + (H (M.conv (X.map Prod.snd))-H M) := by
  have h := hom_sum_contraction φ (N.prod M) X
  rw [Dist.conv_map_hom,H_prod] at h
  have hu := conv_proj (N.prod M) X
  rw [Dist.map_fst_eq_fst,Dist.map_snd_eq_snd,Dist.prod_fst,Dist.prod_snd] at hu
  linarith

theorem double_noise (N : Dist G) :
    H (N.conv (N.map (scale 2))) - H N ≤ 4 * D N N := by
  let μ := (N.prod N).map (fun p => (p.1+p.2,-p.2))
  have hr := ruzsa_submodularity μ N.neg
  have hL : μ.map (fun p => p.1-p.2) = N.conv (N.map (scale 2)) := by
    unfold μ Dist.conv
    rw [Dist.map_comp]
    conv_rhs => lhs; lhs; rw [← Dist.map_id N]
    rw [← Dist.prod_map,Dist.map_comp]
    congr 1
    funext p
    simp [scale,two_smul,add_assoc]
  have proj (f : G × G → G) :
      (μ.prod N.neg).map (fun p => f p.1 - p.2) = (μ.map f).conv N := by
    calc _ = ((μ.prod N.neg).map (fun p => (f p.1,id p.2))).map (fun p => p.1-p.2) := by
              rw [Dist.map_comp]; rfl
         _ = _ := by
              rw [Dist.prod_map,Dist.map_id]
              exact (Dist.sub_eq_conv_neg _ _).trans (by rw [Dist.neg_neg])
  have h₁ : μ.map Prod.fst = N.conv N := by unfold μ; rw [Dist.map_comp]; rfl
  have h₂ : μ.map Prod.snd = N.neg := by
    unfold μ
    rw [Dist.map_comp]
    exact map_right N N Neg.neg
  rw [hL,H_neg,proj Prod.fst,proj Prod.snd,h₁,h₂,Dist.conv_comm N.neg,← Dist.sub_eq_conv_neg] at hr
  have h := ruzsaDist_self_le_two_self_neg N
  rw [ruzsaDist_self_eq,ruzsaDist_self_neg_eq] at h
  unfold D
  linarith [kvm_three N N N]

theorem grow_noise (N Z : Dist G) :
    H (N.conv ((N.conv Z).map (scale 2))) - H (N.conv Z) ≤ 4 * D N N := by
  have hh := hom_sum_contraction (scale 2) N Z
  rw [Dist.conv_map_hom] at hh ⊢
  have hk := kvm_three (N.map (scale 2)) N (Z.map (scale 2))
  rw [Dist.conv_comm _ N,Dist.conv_assoc] at hk
  linarith [double_noise N]

theorem binary_masks (X N : Dist G) {K : ℝ} (hd : D N N ≤ K)
    (hbit : ∀ c : ι → ℕ, (∀ i, c i < 2) → H (N.conv (digits X c)) - H N ≤ K)
    (L : ℕ) (hl : 1 ≤ L) (c : ι → ℕ) (hc : ∀ i, c i < 2^L) :
    ∃ Z, H (N.conv Z) ≤ H N + 4*((L:ℝ)-1)*K ∧
      H ((N.conv Z).conv (digits X c)) - H (N.conv Z) ≤ (L:ℝ)*K := by
  induction L,hl using Nat.le_induction generalizing c with
  | base =>
    exact ⟨Dist.dirac 0,by simp [conv_zero],by simpa [conv_zero] using hbit c (by simpa using hc)⟩
  | succ L _ ih =>
    let u : ι → ℕ := fun i => c i % 2
    let v : ι → ℕ := fun i => c i / 2
    obtain ⟨Z,hZ,hv⟩ := ih v (fun i => Nat.div_lt_of_lt_mul (by
      rw [mul_comm,← pow_succ]; exact hc i))
    let M := N.conv Z
    let f : ι → G →+ G × G := fun i => (scale (u i)).prod (scale (v i))
    let φ := (AddMonoidHom.fst G G) + (scale 2).comp (AddMonoidHom.snd G G)
    have h := mask_pair (weighted X f) N M φ
    have he : (weighted X f).map φ = digits X c := by
      rw [weighted_map]
      unfold digits
      congr 1
      funext i
      ext x
      change u i • x + (2:ℕ) • (v i • x) = c i • x
      rw [← mul_smul,← add_smul,Nat.mod_add_div]
    have h₁ : (weighted X f).map Prod.fst = digits X u := weighted_map X f (AddMonoidHom.fst G G)
    have h₂ : (weighted X f).map Prod.snd = digits X v := weighted_map X f (AddMonoidHom.snd G G)
    have hn : (N.prod M).map φ = N.conv (M.map (scale 2)) := (push_map N M (scale 2))
    rw [he,h₁,h₂,hn] at h
    refine ⟨M.map (scale 2),?_,?_⟩
    · unfold M
      push_cast
      linarith [grow_noise N Z]
    · change H (M.conv (digits X v)) - H M ≤ _ at hv
      push_cast
      linarith only [h,hv,hbit u (fun i => Nat.mod_lt _ (by decide))]

theorem digit_masking (X N : Dist G) {K : ℝ} (hd : D N N ≤ K)
    {n : ℕ} (hn : Fintype.card ι ≤ n) (hN : ∃ Z, N = (copies X n).conv Z)
    (L : ℕ) (hl : 1 ≤ L) (c : ι → ℕ) (hc : ∀ i, c i < 2^L) :
    H (digits X c) ≤ H N + (5*(L:ℝ)-4)*K := by
  have hbit (b : ι → ℕ) (hb : ∀ i, b i < 2) : H (N.conv (digits X b)) - H N ≤ K := by
    obtain ⟨Z,hZ⟩ := digit_complete X b hb n hn
    obtain ⟨T,hT⟩ := hN
    rw [hZ,Dist.conv_assoc] at hT
    have he : (N.conv (digits X b)).conv (Z.conv T) = N.conv N := by
      rw [Dist.conv_assoc,← hT]
    have hh := H_le_H_conv_left (N.conv (digits X b)) (Z.conv T)
    rw [he] at hh
    unfold D at hd
    linarith
  obtain ⟨Z,h₁,h₂⟩ := binary_masks X N hd hbit L hl c hc
  linarith [H_le_H_conv_right (N.conv Z) (digits X c)]

end
end PFRLogM

/- PFRLogM.Composition -/
/-!
A Step records the conditional entropies of two endpoints and the cost of the
increment. Composing a step samples the second endpoint twice, independently
conditional on the first endpoint and the auxiliary label. The two samples have
the same conditional entropy, even when their conditional laws vary with the label.
-/

namespace PFRLogM
noncomputable section
universe u

variable {G : Type u} [AddCommGroup G] [Fintype G] {τ : Dist G → ℝ}
variable {Ω α : Type u} [Fintype Ω] [Fintype α]
variable {q k p m h e z r : ℝ}

theorem P_map {β : Type*} [Fintype β] (τ : Dist G → ℝ)
    {μ : Dist Ω} {ν : Dist α} {U : Ω → G} {V : α → G} {L : Ω → β} {R : α → β}
    (a : μ.map ((PFRLogM.pair U L)) = ν.map ((PFRLogM.pair V R))) :
    P τ μ U L = P τ ν V R := by
  have hn := congrArg (fun M : Dist (G × β) => M.map (fun x => (-x.1,x.2))) a
  rw [Dist.map_comp, Dist.map_comp] at hn
  change μ.map ((PFRLogM.pair (-U) L)) = ν.map ((PFRLogM.pair (-V) R)) at hn
  unfold P J
  rw [a,hn]

omit [AddCommGroup G] in
theorem C_map {β : Type*} [Fintype β] {μ : Dist Ω} {ν : Dist α}
    {U : Ω → G} {V : α → G} {L : Ω → β} {R : α → β}
    (a : μ.map ((PFRLogM.pair U L)) = ν.map ((PFRLogM.pair V R))) :
    C μ U L = C ν V R := congrArg H_cond a

/-- A transition with equal mean endpoint entropies, parameterized by actual costs.
Only the second endpoint's penalty is recorded. -/
def Step (τ : Dist G → ℝ) (m h e z r : ℝ) : Prop :=
  ∃ (Ω α : Type u) (_ : Fintype Ω) (_ : Fintype α) (μ : Dist Ω)
    (U V : Ω → G) (L : Ω → α),
    C μ U L = m ∧ C μ V L = m ∧ C μ V ((PFRLogM.pair U L)) = h ∧ C μ (V-U) L = h+e ∧
    P τ μ V ((PFRLogM.pair U L)) = z ∧ P τ μ V L = r

theorem Step.bounds (a : TwoSidedAdmissible τ) (s : Step τ m h e z r) :
    h ≤ m ∧ 0 ≤ e ∧ z ≤ r + m - h := by
  obtain ⟨_,_,_,_,μ,U,V,L,_,hV,hH,hD,hZ,hR⟩ := s
  have hf : (PFRLogM.Determines ((PFRLogM.pair U L)) L) := fun _ _ h => (Prod.mk.inj h).2
  have hx := C_shift μ (X := V-U) (Y := V) (L := (PFRLogM.pair U L)) (by
    intro i j hij
    simp [pair] at hij
    simp [sub_sub_cancel_left,hij.1])
  have ht := C_mono μ (V-U) hf
  have hg := (abs_le.mp (P_refine a μ V hf)).2
  constructor
  · exact hH ▸ hV ▸ C_mono μ V hf
  constructor <;> linarith

set_option maxHeartbeats 1500000 in
theorem Step.compose (a : Comparison τ q p k) (s : Step τ m h e z r) :
    ∃ h' e' z', Step τ m h' e' z' r ∧ e' ≤ 2*e ∧
      h' ≥ h + k + q*(p-z) - 2*e ∧ z' ≤ z + h' - h := by
  obtain ⟨Ω,α,_,_,μ,U,V,L,hU,hV,hH,hD,hZ,hR⟩ := s
  let ξ := μ.map ((PFRLogM.pair V (PFRLogM.pair U L)))
  let T := (G × G) × G × α
  let ν : Dist T := ξ.condIndepCopy
  let X : T → G := fun t => t.1.1
  let Y : T → G := fun t => t.1.2
  let A : T → G := fun t => t.2.1
  let B : T → α := fun t => t.2.2
  have hx : ν.map ((PFRLogM.pair X (PFRLogM.pair A B))) = μ.map ((PFRLogM.pair V (PFRLogM.pair U L))) := ξ.condIndepCopy_map_fst
  have hy : ν.map ((PFRLogM.pair Y (PFRLogM.pair A B))) = μ.map ((PFRLogM.pair V (PFRLogM.pair U L))) := ξ.condIndepCopy_map_snd
  have proj (Z : T → G) (hz : ν.map ((PFRLogM.pair Z (PFRLogM.pair A B))) = μ.map ((PFRLogM.pair V (PFRLogM.pair U L)))) :
      C ν Z B = m ∧ C ν (Z-A) B = h+e ∧ P τ ν Z B = r := by
    have h₁ := congrArg (fun M : Dist (G × G × α) => M.map (fun t => (t.1,t.2.2))) hz
    have h₂ := congrArg (fun M : Dist (G × G × α) => M.map (fun t => (t.1-t.2.1,t.2.2))) hz
    rw [Dist.map_comp,Dist.map_comp] at h₁ h₂
    change ν.map ((PFRLogM.pair Z B)) = μ.map ((PFRLogM.pair V L)) at h₁
    change ν.map ((PFRLogM.pair (Z-A) B)) = μ.map ((PFRLogM.pair (V-U) L)) at h₂
    exact ⟨(C_map h₁).trans hV, (C_map h₂).trans hD, (P_map τ h₁).trans hR⟩
  obtain ⟨hXm,hXd,_⟩ := proj X hx
  obtain ⟨hYm,hYd,hYr⟩ := proj Y hy
  have hAm : C ν A B = m := by
    have hh := congrArg (fun M : Dist (G × G × α) => M.snd) hx
    rw [← Dist.map_snd_eq_snd,Dist.map_comp,← Dist.map_snd_eq_snd,Dist.map_comp] at hh
    exact (congrArg H_cond hh).trans hU
  have hX := (C_map hx).trans hH
  have hY := (C_map hy).trans hH
  have pX := (P_map τ hx).trans hZ
  have pY := (P_map τ hy).trans hZ
  have hXY : C ν ((PFRLogM.pair Y X)) ((PFRLogM.pair A B)) = 2*h := by
    have hm : C ν ((PFRLogM.pair X Y)) ((PFRLogM.pair A B)) = 2*h := by
      change H_cond (ν.map id) = _
      rw [Dist.map_id,H_cond_eq_sub, H_condIndepCopy,Dist.condIndepCopy_snd]
      change H_cond ξ = h at hH
      rw [H_cond_eq_sub] at hH
      linarith
    rw [← hm, C_eq,C_eq]; congr 1
    apply E_eq <;> simp [Determines,pair,and_comm]
  have hi : C ν ((PFRLogM.pair Y (-X))) ((PFRLogM.pair A B)) = C ν Y ((PFRLogM.pair A B)) + C ν (-X) ((PFRLogM.pair A B)) := by
    rw [C_neg,hX,hY,← two_mul,← hXY,C_eq,C_eq]; congr 1
    apply E_eq <;> simp [Determines,pair]
  have hinc := a.conditional ν Y (-X) ((PFRLogM.pair A B)) hi
  rw [P_neg,pX,pY,C_neg,hX,hY,← sub_eq_add_neg] at hinc
  let H' := C ν Y ((PFRLogM.pair X B))
  let D' := C ν (Y-X) B
  refine ⟨H',D'-H',P τ ν Y ((PFRLogM.pair X B)),⟨T,α,_,_,ν,X,Y,B,hXm,hYm,rfl,by dsimp [D',H']; ring,rfl,hYr⟩,?_⟩
  have hfull : C ν ((PFRLogM.pair X (PFRLogM.pair (X-A) (Y-A)))) B = 2*h + m := by
    have heq : C ν ((PFRLogM.pair X (PFRLogM.pair (X-A) (Y-A)))) B = C ν ((PFRLogM.pair ((PFRLogM.pair Y X)) A)) B := by
      rw [C_eq,C_eq]; congr 1
      apply E_eq
      · intro i j hij
        simp only [pair,Prod.mk.injEq,Pi.sub_apply] at hij ⊢
        obtain ⟨⟨hx',ha',hy'⟩,hb'⟩ := hij
        rw [hx',sub_right_inj] at ha'
        rw [ha',sub_left_inj] at hy'
        exact ⟨⟨⟨hy',hx'⟩,ha'⟩,hb'⟩
      · intro i j hij
        simp only [pair,Prod.mk.injEq] at hij
        simp [pair,hij.1.1.1,hij.1.1.2,hij.1.2,hij.2]
    rw [heq,C_chain,hXY,hAm]
  have he' : D'-H' ≤ 2*e := by
    have hb := C_mono ν X (L := (PFRLogM.pair (X-A) (PFRLogM.pair (Y-A) B))) (R := (PFRLogM.pair (Y-X) B)) (by
      intro i j hij
      simp only [pair,Prod.mk.injEq,Pi.sub_apply] at hij ⊢
      refine ⟨?_,hij.2.2⟩
      simpa only [sub_sub_sub_cancel_right] using congrArg₂ (· - ·) hij.2.1 hij.1)
    have hs := C_sub ν (X-A) (Y-A) B
    rw [hXd,hYd] at hs
    rw [C_chain] at hfull
    have heq : C ν ((PFRLogM.pair X (Y-X))) B = C ν ((PFRLogM.pair Y X)) B := by
      rw [C_eq,C_eq]; congr 1
      apply E_eq <;> intro i j hij <;> simp only [pair,Prod.mk.injEq,Pi.sub_apply] at hij ⊢
      · have hh := hij.1.1
        rw [hij.1.1,sub_left_inj] at hij
        exact ⟨⟨hij.1.2,hh⟩,hij.2⟩
      · simp [hij.1.1,hij.1.2,hij.2]
    rw [C_chain,C_chain ν Y X B,hXm] at heq
    have hlabel : C ν X ((PFRLogM.pair ((PFRLogM.pair (X-A) (Y-A))) B)) = C ν X ((PFRLogM.pair (X-A) (PFRLogM.pair (Y-A) B))) := by
      apply le_antisymm <;> apply C_mono <;> simp [Determines,pair] <;> aesop
    unfold D' H'
    linarith only [hs,hb,hfull,heq,hlabel]
  refine ⟨he',?_,?_⟩
  · have hless : C ν (Y-X) ((PFRLogM.pair A B)) ≤ D' := C_mono _ _ (fun _ _ h => (Prod.mk.inj h).2)
    linarith only [hless,hinc,he']
  · have hmore : (PFRLogM.Determines ((PFRLogM.pair X (PFRLogM.pair A B))) ((PFRLogM.pair X B))) := fun i j h =>
      Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).2
    have hmore' : (PFRLogM.Determines ((PFRLogM.pair X (PFRLogM.pair A B))) ((PFRLogM.pair A B))) := fun i j h => (Prod.mk.inj h).2
    have ha := (abs_le.mp (P_refine a.adm ν Y hmore)).1
    have hb := (abs_le.mp (P_refine a.adm ν Y hmore')).2
    rw [C_chain,hX] at hXY
    unfold H'
    linarith only [ha,hb,pY,hY,hXY]

theorem Step.once (a : Comparison τ q p k) (s : Step τ m h e z r) :
    k + q * (p-z) - 2*e ≤ m-h := by
  obtain ⟨_,_,_,s',_,h',_⟩ := s.compose a
  linarith [(s'.bounds a.adm).1]

theorem Step.twice (a : Comparison τ q p k) (s : Step τ m h e z r) :
    (1+q)*(k + q*(p-z) - 2*e) + k + q*(p-r) - 4*e ≤ (1+q)*(m-h) := by
  obtain ⟨h',e',z',s',he',hh',_⟩ := s.compose a
  have ha := mul_le_mul_of_nonneg_left (s'.bounds a.adm).2.2 a.pos.le
  have hb := mul_le_mul_of_nonneg_left hh' a.pos.le
  linarith only [ha,hb,hh',he',s'.once a]

theorem Step.thrice_exact (a : Comparison τ q p k) (s : Step τ m h e z r) (hq : q ≤ 1) :
    let w := 1-q
    (1+w+w^2)*(k+q*(p-z)) - (2*w^2+4*w+8)*e ≤ m-h := by
  intro w
  have hw : 0 ≤ w := sub_nonneg.mpr hq
  obtain ⟨h₁,e₁,z₁,s₁,he₁,hh₁,hz₁⟩ := s.compose a
  obtain ⟨h₂,e₂,z₂,s₂,he₂,hh₂,hz₂⟩ := s₁.compose a
  have h₃ := s₂.once a
  have hb : w*(h₁-h) + k + q*(p-z) - 4*e ≤ h₂-h := by
    unfold w
    linarith only [hh₂,he₁,mul_le_mul_of_nonneg_left hz₁ a.pos.le]
  have hc : w*(h₂-h) + k + q*(p-z) - 8*e ≤ m-h := by
    unfold w
    linarith only [h₃,he₁,he₂,mul_le_mul_of_nonneg_left hz₁ a.pos.le,
      mul_le_mul_of_nonneg_left hz₂ a.pos.le]
  linarith only [hc,mul_le_mul_of_nonneg_left hb hw,
    mul_le_mul_of_nonneg_left hh₁ (sq_nonneg w)]

theorem Step.thrice (a : Comparison τ q p k) (s : Step τ m h e z r)
    (hq : q ≤ 1) (hk : 0 ≤ k) {c : ℝ} (hc : 0 ≤ c) (hz : z ≤ p+c) :
    (3-3*q)*k - 3*q*c - 14*e ≤ m-h := by
  obtain ⟨h₁,e₁,z₁,s₁,he₁,hh₁,hz₁⟩ := s.compose a
  obtain ⟨h₂,e₂,z₂,s₂,he₂,hh₂,hz₂⟩ := s₁.compose a
  have h₃ := s₂.once a
  have hp := a.pos.le
  have hw : 0 ≤ 1-q := by linarith
  have he := (s.bounds a.adm).2.1
  have h₁' : h + k - q*c - 2*e ≤ h₁ := by
    linarith only [hh₁,mul_le_mul_of_nonneg_left hz hp]
  have h₂' : h + (2-q)*k - 2*q*c - 6*e ≤ h₂ := by
    linarith only [hh₂,he₁,mul_le_mul_of_nonneg_left hz₁ hp,mul_le_mul_of_nonneg_left hz hp,
      mul_le_mul_of_nonneg_left h₁' hw,mul_nonneg hp he,mul_nonneg (sq_nonneg q) hc]
  linarith only [h₃,he₁,he₂,mul_le_mul_of_nonneg_left h₂' hw,mul_le_mul_of_nonneg_left hz₂ hp,
    mul_le_mul_of_nonneg_left hz₁ hp,mul_le_mul_of_nonneg_left hz hp,
    mul_nonneg hp he,mul_nonneg (sq_nonneg q) hc,mul_nonneg (sq_nonneg q) hk]

theorem shear_step (ht : TwoSidedAdmissible τ) (μ : Dist Ω) (U A : Ω → G) (L : Ω → α)
    (he : C μ (A+U) L = C μ U L) :
    Step τ (C μ U L) (C μ A ((PFRLogM.pair U L))) (C μ A L - C μ A ((PFRLogM.pair U L)))
      (P τ μ A ((PFRLogM.pair U L))) (P τ μ (A+U) L) := by
  have hf : (PFRLogM.Determines ((PFRLogM.pair U L)) ((A+U) - A)) := by
    intro i j hij
    simp [pair] at hij
    simp [hij.1]
  exact ⟨Ω,α,_,_,μ,U,A+U,L,rfl,he,C_shift μ hf,by rw [add_sub_cancel_right]; ring,P_shift ht μ hf,rfl⟩

end
end PFRLogM

/- PFRLogM.Shear -/
/-!
The columns of the grid are indexed by pairs of residues. Permuting these pairs
implements both exchange and the shear. The two unit columns supply the pivots
for the entropy bounds.
-/

namespace PFRLogM
noncomputable section

variable {G : Type*} [AddCommGroup G] [Fintype G]
variable {m : ℕ} [NeZero m] {τ : Dist G → ℝ} {q : ℝ} {X Y : Dist G}

def shear (p : G × G) := (p.1,p.1+p.2)
def col (i : ZMod m × ZMod m) : G →+ G × G :=
  (scale i.1.val).prod (scale i.2.val)
def grid (m : ℕ) [NeZero m] (X : Dist G) := weighted X (col (m := m))

theorem grid_fst (X : Dist G) :
    (grid m X).fst = digits X (fun i : ZMod m × ZMod m => i.1.val) := by
  rw [← Dist.map_fst_eq_fst]
  exact weighted_map X col (AddMonoidHom.fst G G)

theorem grid_swap (X : Dist G) : (grid m X).swap = grid m X := by
  rw [← Dist.map_swap_eq_swap]
  unfold grid
  change (weighted X col).map ((AddMonoidHom.snd G G).prod (AddMonoidHom.fst G G)) = _
  rw [weighted_map]
  exact Dist.sumPi_equiv (Equiv.prodComm _ _) (fun i : ZMod m × ZMod m => X.map (col i))

theorem shear_symmetry (ht : HasTorsion m G) (X : Dist G) :
    (grid m X).map shear = grid m X := by
  let φ : G × G →+ G × G := (AddMonoidHom.fst G G).prod
    (AddMonoidHom.fst G G + AddMonoidHom.snd G G)
  let e : (ZMod m × ZMod m) ≃ ZMod m × ZMod m :=
    ⟨shear, fun p => (p.1,p.2-p.1),fun p => by simp [shear],fun p => by simp [shear]⟩
  have he (i : ZMod m × ZMod m) : φ.comp (col i) = col (e i) := by
    ext x
    · rfl
    · change i.1.val • x + i.2.val • x = (i.1+i.2).val • x
      rw [← add_smul,ZMod.val_add]
      generalize i.1.val + i.2.val = n
      conv_lhs => rw [← Nat.mod_add_div n m,add_smul,mul_comm m,mul_smul,ht x,smul_zero,add_zero]
  change (weighted X col).map φ = _
  rw [weighted_map]
  simp_rw [he]
  exact Dist.sumPi_equiv e (fun i => X.map (col i))

theorem grid_pivot (hm : 2 ≤ m) (X : Dist G) :
    ∃ Z, (grid m X).fst = X.conv Z := by
  rw [grid_fst]
  unfold digits
  rw [weighted_split _ _ ((1,0) : ZMod m × ZMod m)]
  have hid : (scale (1 : ZMod m).val : G →+ G) = AddMonoidHom.id G := by
    ext x
    simp [scale,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt hm]
  rw [hid]
  change ∃ _, (X.map id).conv _ = _
  rw [Dist.map_id]
  exact ⟨_,rfl⟩

theorem grid_score (hm : 2 ≤ m) (a : Extremal τ q X Y) {T : Type*}
    [AddCommGroup T] [Fintype T] (π : G × G →+ T) :
    score q π (X.prod X) (Y.prod Y) ≤ score q π (grid m X) (grid m Y) := by
  let i : ZMod m × ZMod m := (1,0)
  let j : {k // k ≠ i} := ⟨(0,1), by
    intro he
    have h := congrArg (fun x : ZMod m × ZMod m => x.1.val) he
    simp [i,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt hm] at h⟩
  let J := {k // k ≠ j}
  let f : J → G →+ G × G := fun k => col k.val.val
  have he (Z : Dist G) : grid m Z = (Z.prod Z).conv (weighted Z f) := by
    unfold grid
    rw [weighted_split _ _ i, weighted_split _ _ j,← Dist.conv_assoc]
    have h : (Z.map (col i)).conv (Z.map (col j.val)) = Z.prod Z := by
      unfold Dist.conv
      rw [← Dist.prod_map, Dist.map_comp]
      refine Eq.trans (congrArg (Z.prod Z).map ?_) (Dist.map_id _)
      funext t
      ext <;> simp [col,i,j,scale,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt hm]
    rw [h]
  rw [he X,he Y]
  exact score_sum a π _ _ f

theorem width_fst (X Y : Dist G) :
    width (AddMonoidHom.fst G G) (X.prod X) (Y.prod Y) = H X + H Y - H (X.conv Y) := by
  let μ := X.prod Y
  let F : G × G → G := fun t => t.1+t.2
  have he : C (μ.prod μ) (fun t => t.1.1) (fun t => (F t.1,F t.2)) = C μ Prod.fst F := by
    rw [C_eq,C_eq,E_prod]
    have h₁ : E (μ.prod μ) ((PFRLogM.pair (fun t => t.1.1) (fun t => (F t.1,F t.2)))) =
        E (μ.prod μ) (fun t => ((t.1.1,F t.1),F t.2)) := by
      apply E_eq <;> simp [pair,Determines] <;> aesop
    rw [h₁,E_prod μ μ (fun t => (t.1,F t)) F]
    change E μ ((PFRLogM.pair Prod.fst F)) + _ - _ = _
    ring
  unfold C μ at he
  rw [← map_swap_middle X X Y Y,Dist.map_comp] at he
  exact he.trans (width_id X Y)

theorem grid_projections (hm : 2 ≤ m) (a : Extremal τ q X Y) :
    let R := grid m X
    let T := grid m Y
    D R T ≤ 2*D X Y + q * (meanH R T - 2*meanH X Y) ∧
    meanH R.fst T.fst - width (AddMonoidHom.fst G G) R T ≤
      D X Y + q * (meanH R.fst T.fst - meanH X Y) := by
  intro R T
  have h := grid_score hm a (AddMonoidHom.id (G × G))
  rw [score_id,score_id] at h
  have hprod : (X.prod X).conv (Y.prod Y) = (X.conv Y).prod (X.conv Y) := by
    unfold Dist.conv
    rw [← Dist.prod_map, ← map_swap_middle X X Y Y,Dist.map_comp]
    rfl
  constructor
  · change q * meanH (X.prod X) (Y.prod Y) - D (X.prod X) (Y.prod Y) ≤ q * meanH R T - D R T at h
    unfold meanH D at *
    rw [hprod,H_prod,H_prod,H_prod] at h
    linarith
  · have hh := grid_score hm a (AddMonoidHom.fst G G)
    unfold score at hh
    rw [width_fst] at hh
    change _ - (1-q)*meanH ((X.prod X).map Prod.fst) ((Y.prod Y).map Prod.fst) ≤
      width (AddMonoidHom.fst G G) R T - (1-q)*meanH (R.map Prod.fst) (T.map Prod.fst) at hh
    simp only [Dist.map_fst_eq_fst, Dist.prod_fst] at hh
    unfold meanH D at *
    linarith

theorem grid_mask (hm : 2 ≤ m) (a : Extremal τ q X Y)
    {K : ℝ} (hK : 0 ≤ K) (hk : D X Y + q*((2*(Nat.clog 2 m:ℝ)+1)*K) ≤ K) :
    meanH (grid m X).fst (grid m Y).fst - meanH X Y ≤ (7*(Nat.clog 2 m:ℝ)-3)*K := by
  let L := Nat.clog 2 m
  let n := 2^(2*L)
  let N := copies (X.conv Y) n
  let c : ZMod m × ZMod m → ℕ := fun i => i.1.val
  have hl : 1 ≤ L := Nat.clog_pos (by decide) hm
  have hc : ∀ i, c i < 2^L := fun i => i.1.val_lt.trans_le (Nat.le_pow_clog (by decide) m)
  have hn : Fintype.card (ZMod m × ZMod m) ≤ n := by
    unfold n
    rw [Fintype.card_prod,ZMod.card,two_mul,pow_add]
    exact Nat.mul_le_mul (Nat.le_pow_clog (by decide) _) (Nat.le_pow_clog (by decide) _)
  have hh : H N ≤ meanH X Y + (2*(L:ℝ)+1)*K ∧ D N N ≤ K := long_noise a L hK hk
  have hx := digit_masking X N hh.2 hn ⟨_,copies_conv X Y n⟩ L hl c hc
  have hy := digit_masking Y N hh.2 hn ⟨copies X n,(copies_conv X Y n).trans (Dist.conv_comm _ _)⟩ L hl c hc
  rw [grid_fst,grid_fst]
  change (H (digits X c)+H (digits Y c))/2 - meanH X Y ≤ (7*(L:ℝ)-3)*K
  linarith [hh.1]

end
end PFRLogM

/- PFRLogM.ShearBounds -/
namespace PFRLogM
noncomputable section

universe u
variable {G : Type u} [AddCommGroup G] [Fintype G]
variable {m : ℕ} [NeZero m] {τ : Dist G → ℝ} {q p k : ℝ} {X Y : Dist G}

theorem C_trivial {Ω α : Type*} [Fintype Ω] [Fintype α] (μ : Dist Ω) (U : Ω → α)
    (L : Ω → PUnit.{u+1}) : C μ U L = E μ U := by
  rw [C_eq, E_eq μ (X := (PFRLogM.pair U L)) (Y := U) (fun _ _ h => (Prod.mk.inj h).1)
    (fun _ _ h => Prod.ext h (Subsingleton.elim _ _))]
  have hh : E μ L = 0 := by
    have hu := H_le_log_card (μ.map L)
    simp only [Fintype.card_unique,Nat.cast_one,logb2_one] at hu
    exact le_antisymm hu (H_nonneg _)
  rw [hh,sub_zero]

theorem first_shear (a : Comparison τ q p k) (R : Dist (G × G))
    (hs : R.map shear = R) (he : R.snd = R.fst) :
    k + q * (p-cost τ R.fst) ≤ (3+q)*(2*H R.fst - H R) := by
  let L : G × G → PUnit.{u+1} := fun _ => PUnit.unit
  let A : G × G → G := Prod.fst
  let B : G × G → G := Prod.snd
  have ha : E R A = H R.fst := congrArg H R.map_fst_eq_fst
  have hb : E R B = H R.fst := congrArg H (R.map_snd_eq_snd.trans he)
  have heq : C R (A+B) L = C R B L := by
    rw [C_trivial,C_trivial]
    have h := congrArg (fun Z : Dist (G × G) => Z.map B) hs
    rw [Dist.map_comp] at h
    exact congrArg H h
  have ht := (shear_step a.adm R B A L heq).once a
  have hc : C R A ((PFRLogM.pair B L)) = H R - H R.fst := by
    have h₁ : E R ((PFRLogM.pair A (PFRLogM.pair B L))) = H R := E_inj R (fun i j h =>
      Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1)
    rw [C_eq,h₁,E_eq R (X := (PFRLogM.pair B L)) (Y := B) (fun _ _ h => (Prod.mk.inj h).1)
      (fun _ _ h => Prod.ext h (Subsingleton.elim _ _)),hb]
  have hp := (abs_le.mp (P_cond a.adm R A ((PFRLogM.pair B L)))).2
  rw [hc,ha,show R.map A = R.fst from R.map_fst_eq_fst] at hp
  rw [hc,C_trivial,C_trivial,ha,hb] at ht
  linarith only [ht,mul_le_mul_of_nonneg_left hp a.pos.le]

theorem grid_cost (hm : 2 ≤ m) (ht : TwoSidedAdmissible τ) (X : Dist G) :
    H X ≤ H (grid m X).fst ∧
    cost τ (grid m X).fst ≤ cost τ X + H (grid m X).fst - H X := by
  obtain ⟨Z,hZ⟩ := grid_pivot hm X
  rw [hZ]
  exact ⟨H_le_H_conv_left X Z,by linarith [(abs_le.mp (cost_conv ht X Z)).2]⟩

theorem grid_information (hm : 2 ≤ m) (ht : HasTorsion m G) (a : Extremal τ q X Y) :
    let R := grid m X
    let T := grid m Y
    let M := meanH R.fst T.fst
    let t := M - meanH X Y
    let j := 2*M - meanH R T
    0 ≤ t ∧ (D X Y - q*t) ≤ (3+q)*j ∧ D X Y - q*t ≤ D R.fst T.fst ∧
    (cost τ R.fst + cost τ T.fst)/2 ≤ (cost τ X + cost τ Y)/2 + t := by
  intro R T M t j
  have h₁ : R.snd = R.fst := R.swap_fst.symm.trans (congrArg Dist.fst (grid_swap X))
  have h₂ : T.snd = T.fst := T.swap_fst.symm.trans (congrArg Dist.fst (grid_swap Y))
  have hx := first_shear a R (shear_symmetry ht X) h₁
  have hy := first_shear a T (shear_symmetry ht Y) h₂
  have hc := grid_cost hm a.adm X
  have hd := grid_cost hm a.adm Y
  have hgap : (cost τ R.fst + cost τ T.fst)/2 ≤ (cost τ X + cost τ Y)/2 + t := by
    unfold t M meanH R T
    linarith [hc.2,hd.2]
  refine ⟨?_,?_,?_,hgap⟩
  · unfold t M meanH R T
    linarith [hc.1,hd.1]
  · have hh := mul_le_mul_of_nonneg_left hgap a.pos.le
    unfold j M meanH
    linarith only [hx,hy,hh]
  · linarith only [a.test R.fst T.fst,mul_le_mul_of_nonneg_left hgap a.pos.le]

theorem P_complement {Ω α : Type*} [Fintype Ω] [Fintype α] (ht : TwoSidedAdmissible τ)
    (μ : Dist Ω) (U V : Ω → G) (L : Ω → α) (h : (PFRLogM.Determines L (U+V))) :
    P τ μ U L = P τ μ V L := by
  rw [← P_neg τ μ V L]
  exact P_shift ht μ (by rwa [sub_neg_eq_add])

set_option maxHeartbeats 1500000 in
theorem second_shear (a : Comparison τ q p k) (hq : q ≤ 1) (hk : 0 ≤ k)
    (R T : Dist (G × G)) (hs : R.map shear = R) {t : ℝ} (ht : 0 ≤ t)
    (hc : (cost τ R.fst + cost τ T.fst)/2 ≤ p + t)
    (hd : k - q*t ≤ D R.fst T.fst)
    (hw : meanH R.fst T.fst - width (AddMonoidHom.fst G G) R T ≤ k + q*t) :
    (3-3*q)*k - 3*q*(t+k+q*t) - 28*q*t ≤
      H (R.conv T) - 2*meanH R.fst T.fst + 2*q*t := by
  let Ω := (G × G) × G × G
  let μ := R.prod T
  let A : Ω → G := fun t => t.1.1
  let B : Ω → G := fun t => t.2.1
  let W := A+B
  let Z : Ω → G := fun t => t.1.2 + t.2.2
  have ha : μ.map A = R.fst := (map_left R T Prod.fst).trans R.map_fst_eq_fst
  have hb : μ.map B = T.fst := (map_right R T Prod.fst).trans T.map_fst_eq_fst
  have hAB : μ.map ((PFRLogM.pair A B)) = R.fst.prod T.fst := by
    exact (Dist.prod_map R T Prod.fst Prod.fst).trans (by rw [Dist.map_fst_eq_fst,Dist.map_fst_eq_fst])
  have he : C μ (A+Z) W = C μ Z W := by
    have hmap := Dist.prod_map R T shear id
    rw [hs,Dist.map_id] at hmap
    have h := congrArg (fun ν : Dist Ω => ν.map ((PFRLogM.pair Z W))) hmap
    rw [Dist.map_comp] at h
    apply C_map
    refine Eq.trans (congrArg μ.map ?_) h
    funext t
    exact Prod.ext (by simp [pair,A,Z,shear,add_assoc]) rfl
  have hW : E μ W = H (R.fst.conv T.fst) := by
    unfold E Dist.conv
    rw [← hAB,Dist.map_comp]
    rfl
  have hZ : C μ Z W = H (R.conv T) - H (R.fst.conv T.fst) := by
    rw [C_eq,hW,E_comm]
    rfl
  let w := width (AddMonoidHom.fst G G) R T
  have heq : C μ A ((PFRLogM.pair Z W)) = w := by
    change C μ A ((PFRLogM.pair Z W)) = C μ A ((PFRLogM.pair W Z))
    apply le_antisymm <;> apply C_mono <;> simp [Determines,pair,and_comm]
  have heq' : C μ B ((PFRLogM.pair Z W)) = w := by
    rw [← heq,← C_neg μ A]
    apply C_shift
    rw [sub_neg_eq_add, add_comm]
    exact fun _ _ h => (Prod.mk.inj h).2
  have hA : C μ A W = H R.fst + H T.fst - H (R.fst.conv T.fst) := by
    rw [show W = A+B from rfl, C_sum,hW]
    unfold E
    rw [hAB,H_prod]
  have hp := (abs_le.mp (P_cond a.adm μ A ((PFRLogM.pair Z W)))).2
  have hp' := (abs_le.mp (P_cond a.adm μ B ((PFRLogM.pair Z W)))).2
  rw [heq] at hp
  rw [heq',← P_complement a.adm μ A B ((PFRLogM.pair Z W)) (fun _ _ h => (Prod.mk.inj h).2)] at hp'
  unfold E at hp hp'
  rw [ha] at hp
  rw [hb] at hp'
  change meanH _ _ - w ≤ _ at hw
  unfold meanH at hw
  have hz : P τ μ A ((PFRLogM.pair Z W)) ≤ p + (t+k+q*t) := by linarith only [hw,hc,hp,hp']
  have hstep := (shear_step a.adm μ Z A W he).thrice a hq hk
    (by have := a.pos; positivity) hz
  rw [hZ,hA,heq] at hstep
  unfold D at hd
  unfold meanH
  linarith only [hstep,hw,hd]

end
end PFRLogM

/- PFRLogM.Conclusions -/
namespace PFRLogM
noncomputable section
open scoped Pointwise
universe u

variable {G : Type u} [AddCommGroup G] [Fintype G] {b : ℝ} {m : ℕ}

def BinaryBound (G : Type u) [AddCommGroup G] [Fintype G] (b : ℝ) : Prop :=
  ∀ (τ : Dist G → ℝ), TwoSidedAdmissible τ → ∀ X Y : Dist G,
    ∃ S : AddSubgroup G, 2 * τ (Dist.uniformSubgroup S) ≤
      (cost τ X + cost τ Y)/2 + b * D X Y

theorem binary_of_extremal (hb : 0 < b)
    (hz : ∀ (τ : Dist G → ℝ) (X Y : Dist G), Extremal τ b⁻¹ X Y → D X Y = 0) :
    BinaryBound G b := by
  intro τ ht U V
  obtain ⟨X,Y,a⟩ := exists_extremal ht (inv_pos.mpr hb)
  have he := hz τ X Y a
  have hc := a.test U V
  rw [he,zero_add,inv_mul_le_iff₀ hb] at hc
  rw [D_eq] at he
  obtain ⟨S,x,y,hx,hy⟩ := zero_ruzsaDist_eq_uniform_coset he
  refine ⟨S,?_⟩
  rw [hx,hy] at hc
  simp only [cost,Dist.neg_translate,Dist.uniformSubgroup_neg,ht.trans_inv,min_self] at hc
  unfold cost
  linarith

theorem cost_le (τ : Dist G → ℝ) (X : Dist G) : cost τ X ≤ 2*τ X :=
  mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)

theorem BinaryBound.both (hb : 0 ≤ b)
    (h : ∀ (G : Type u) [AddCommGroup G] [Fintype G], HasTorsion m G → BinaryBound G b) :
    ValidDiagBound.{u} m b ∧ ValidSumBound.{u} m b := by
  constructor <;> refine ⟨hb,?_⟩ <;> intro G _ _ ht τ hτ X
  · obtain ⟨S,hS⟩ := h G ht τ hτ X X.neg
    rw [D_eq,Dist.neg_neg,cost_neg] at hS
    exact ⟨S,by linarith [cost_le τ X]⟩
  · obtain ⟨S,hS⟩ := h G ht τ hτ X X
    rw [D_eq] at hS
    exact ⟨S,by linarith [cost_le τ X]⟩

theorem BinaryBound.distance (h : BinaryBound G b) (hb : 3 ≤ b) (X Y : Dist G) :
    ∃ S : AddSubgroup G, ruzsaDist X (Dist.uniformSubgroup S) ≤ b * ruzsaDist X Y := by
  let τ := fun Z : Dist G => ruzsaDist X Z
  obtain ⟨S,hS⟩ := h τ (reference_twoSidedAdmissible X) X Y.neg
  rw [cost_neg,D_eq,Dist.neg_neg] at hS
  have h₁ := cost_le τ X
  have h₂ := cost_le τ Y
  have h₃ := ruzsaDist_triangle X X Y
  rw [ruzsaDist_comm Y X] at h₃
  unfold τ at hS h₁ h₂
  exact ⟨S,by linarith [mul_le_mul_of_nonneg_right hb (ruzsaDist_nonneg X Y)]⟩

theorem cover_from_sign {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (hm : 2 ≤ m) (ht : HasTorsion m G)
    {A : Finset G} (hA : A.Nonempty) {K : ℝ}
    (hd : (ValidSumBound.{0} m b ∧ ((A+A).card : ℝ) ≤ K * A.card) ∨
      (ValidDiagBound.{0} m b ∧ ((A-A).card : ℝ) ≤ K * A.card)) :
    ∃ (S : AddSubgroup G) (X : Finset G), (Dist.subgroupFinset S).card ≤ A.card ∧
      (X.card : ℝ) ≤ (maxPrimeFactor m : ℝ) * K ^ (1+b) ∧ ∀ a ∈ A, ∃ x ∈ X, a-x ∈ S := by
  obtain ⟨y,hy⟩ := hA
  have hA : A.Nonempty := ⟨y,hy⟩
  have ha : (0 : ℝ) < A.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hA)
  rcases hd with ⟨h,hd⟩|⟨h,hd⟩
  · have hh : A.card ≤ (A+A).card := Finset.card_le_card_of_injOn (· + y)
      (fun _ hx => Finset.add_mem_add hx hy) (fun _ _ _ _ e => add_right_cancel e)
    have hK : 1 ≤ K := le_of_mul_le_mul_right (by rw [one_mul]; exact (Nat.cast_le.mpr hh).trans hd) ha
    exact covering_of_validSumBound_add hm ht h hA hK hd
  · have hh : A.card ≤ (A-A).card := Finset.card_le_card_of_injOn (· - y)
      (fun _ hx => Finset.sub_mem_sub hx hy) (fun _ _ _ _ e => sub_left_injective e)
    have hK : 1 ≤ K := le_of_mul_le_mul_right (by rw [one_mul]; exact (Nat.cast_le.mpr hh).trans hd) ha
    exact covering_of_validDiagBound_diff hm ht h hA hK hd

theorem cover_both {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (hm : 2 ≤ m) (ht : HasTorsion m G)
    (h : ValidDiagBound.{0} m b ∧ ValidSumBound.{0} m b)
    {A : Finset G} (hA : A.Nonempty) {K : ℝ}
    (hd : ((A+A).card : ℝ) ≤ K * A.card ∨ ((A-A).card : ℝ) ≤ K * A.card) :
    ∃ (S : AddSubgroup G) (X : Finset G), (Dist.subgroupFinset S).card ≤ A.card ∧
      (X.card : ℝ) ≤ (maxPrimeFactor m : ℝ) * K ^ (1+b) ∧ ∀ a ∈ A, ∃ x ∈ X, a-x ∈ S := by
  exact cover_from_sign hm ht hA (hd.imp (And.intro h.2) (And.intro h.1))

end
end PFRLogM

/- PFRLogM.Lower -/
/-!
The model set is a cyclic interval of length a equal to the integer square root of m.
Encoding two digits from a coset intersection in base a gives an injection into
the subgroup after translation. The argument works for every subgroup of ZMod m.
-/

open scoped Pointwise
namespace PFRLogM

variable {m : ℕ}

def interval (m a : ℕ) : Finset (ZMod m) :=
  (Finset.range a).image Nat.cast

theorem interval_card {a : ℕ} (ha : a ≤ m) : (interval m a).card = a := by
  unfold interval
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj hij
  have he := congrArg ZMod.val hij
  rwa [ZMod.val_natCast_of_lt ((Finset.mem_range.mp hi).trans_le ha),
    ZMod.val_natCast_of_lt ((Finset.mem_range.mp hj).trans_le ha)] at he

/-- Two base-a digits fit in one residue. Their translated combination lies in the subgroup. -/
theorem interval_coset [NeZero m] {a : ℕ} (ha : a * a ≤ m) (H : AddSubgroup (ZMod m)) :
    maxCosetInter (interval m a) H ^ 2 ≤ (Dist.subgroupFinset H).card := by
  classical
  obtain ⟨t, ht⟩ := exists_maxCosetInter (interval m a) H
  let S := (interval m a).filter (fun x => x - t ∈ H)
  rw [← ht]
  change S.card ^ 2 ≤ _
  rw [sq, ← Finset.card_product]
  apply Finset.card_le_card_of_injOn (fun p => (p.1 - t) + a • (p.2 - t))
  · intro p hp
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hp
    exact Dist.mem_subgroupFinset.mpr (H.add_mem (Finset.mem_filter.mp hx).2
      (H.nsmul_mem (Finset.mem_filter.mp hy).2 a))
  rintro ⟨x,y⟩ hp ⟨z,w⟩ hq he
  have mem : ∀ x ∈ S, ∃ i < a, (i : ZMod m) = x := by
    intro x hx
    simpa only [interval, Finset.mem_image, Finset.mem_range] using (Finset.mem_filter.mp hx).1
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp hp
  obtain ⟨hz,hw⟩ := Finset.mem_product.mp hq
  obtain ⟨i,hi,rfl⟩ := mem x hx
  obtain ⟨j,hj,rfl⟩ := mem y hy
  obtain ⟨k,hk,rfl⟩ := mem z hz
  obtain ⟨l,hl,rfl⟩ := mem w hw
  dsimp only at he
  simp only [smul_sub, sub_add_sub_comm, sub_left_inj, nsmul_eq_mul] at he
  have hcast : ((i + a * j : ℕ) : ZMod m) = ((k + a * l : ℕ) : ZMod m) := by
    push_cast
    exact he
  have hlt : ∀ u v : ℕ, u < a → v < a → u + a * v < m := by
    intro u v hu hv
    have := Nat.mul_le_mul_left a hv
    rw [Nat.mul_succ] at this
    omega
  have h := congrArg ZMod.val hcast
  rw [ZMod.val_natCast_of_lt (hlt i j hi hj), ZMod.val_natCast_of_lt (hlt k l hk hl)] at h
  have hmod := congrArg (· % a) h
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hk] at hmod
  subst k
  have hjl := Nat.eq_of_mul_eq_mul_left (by omega : 0 < a) (Nat.add_left_cancel h)
  rw [hjl]

theorem interval_small {a : ℕ} (ha : 1 ≤ a) :
    (interval m a + interval m a).card < 2 * a ∧
    (interval m a - interval m a).card < 2 * a := by
  have aux (f : ℕ → ZMod m) : ((Finset.range (2*a-1)).image f).card < 2*a := by
    apply Finset.card_image_le.trans_lt
    rw [Finset.card_range]
    omega
  constructor
  · apply lt_of_le_of_lt _ (aux Nat.cast)
    apply Finset.card_le_card
    intro z hz
    simp only [Finset.mem_add, interval, Finset.mem_image, Finset.mem_range] at hz ⊢
    obtain ⟨_,⟨i,hi,rfl⟩,_,⟨j,hj,rfl⟩,rfl⟩ := hz
    exact ⟨i+j, by omega, Nat.cast_add i j⟩
  · apply lt_of_le_of_lt _ (aux (fun i => (i : ZMod m) - ((a-1 : ℕ) : ZMod m)))
    apply Finset.card_le_card
    intro z hz
    simp only [Finset.mem_sub, interval, Finset.mem_image, Finset.mem_range] at hz ⊢
    obtain ⟨_,⟨i,hi,rfl⟩,_,⟨j,hj,rfl⟩,rfl⟩ := hz
    refine ⟨i+(a-1)-j, by omega, ?_⟩
    rw [Nat.cast_sub (by omega : j ≤ i+(a-1)), Nat.cast_add]
    abel

theorem universal_lower_bound (m : ℕ) (hm : 2 ≤ m) (B : ℝ)
    (hB : ValidDiagBound.{0} m B ∨ ValidSumBound.{0} m B) :
    Real.logb 2 (Nat.sqrt m) ≤ B := by
  let : NeZero m := ⟨by omega⟩
  let a := Nat.sqrt m
  have ha : 1 ≤ a := Nat.sqrt_pos.mpr (by omega)
  have haa : a * a ≤ m := Nat.sqrt_le m
  let A := interval m a
  have hAcard : A.card = a := interval_card ((Nat.le_mul_of_pos_right a ha).trans haa)
  have hA : A.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨hadd, hsub⟩ : (A+A).card < 2*a ∧ (A-A).card < 2*a := interval_small ha
  have hlog2_lt : ∀ {n : ℕ}, 0 < n → n < 2 * a →
      Real.logb 2 (n : ℝ) - Real.logb 2 (a : ℝ) < 1 := by
    intro n hn hlt
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have ha' : (0 : ℝ) < a := Nat.cast_pos.mpr ha
    rw [← logb2_div hn'.ne' ha'.ne']
    have hlt' : (n : ℝ) / a < 2 := (div_lt_iff₀ ha').mpr (by exact_mod_cast hlt)
    exact (logb2_lt_logb2 (div_pos hn' ha') hlt').trans_eq (Real.logb_self_eq_one (by norm_num))
  have hd_diff : ruzsaDist (Dist.uniform A hA) (Dist.uniform A hA) < 1 := by
    rw [ruzsaDist_self_eq, H_uniform A hA, hAcard]
    have hdiff_ne : (A - A).Nonempty := by
      obtain ⟨a, ha⟩ := hA; exact ⟨0, by simpa using Finset.sub_mem_sub ha ha⟩
    have hsupp : ∀ z : ZMod m, 0 < ((Dist.uniform A hA).sub (Dist.uniform A hA)).p z → z ∈ A - A := by
      intro z hz
      rw [Dist.sub_eq_conv_neg, Dist.conv_p] at hz
      by_contra hnot
      have h0 : ∑ x : ZMod m, (Dist.uniform A hA).p x * (Dist.uniform A hA).neg.p (z - x) = 0 := by
        refine Finset.sum_eq_zero (fun x _ => ?_)
        rw [Dist.uniform_p, Dist.neg_p, Dist.uniform_p]
        split_ifs with hx hzx
        · exfalso; apply hnot
          have heq : z = x - (-(z - x)) := by abel
          rw [heq]; exact Finset.sub_mem_sub hx hzx
        · ring
        · ring
        · ring
      linarith
    have hle := H_le_log_supp ((Dist.uniform A hA).sub (Dist.uniform A hA)) hdiff_ne hsupp
    linarith [hlog2_lt (Finset.card_pos.mpr hdiff_ne) hsub]
  have hd_sum : ruzsaDist (Dist.uniform A hA) (Dist.uniform A hA).neg < 1 := by
    rw [ruzsaDist_self_neg_eq, H_uniform A hA, hAcard]
    have hsum_ne : (A + A).Nonempty := by
      obtain ⟨a, ha⟩ := hA; exact ⟨a + a, Finset.add_mem_add ha ha⟩
    have hsupp : ∀ z : ZMod m, 0 < ((Dist.uniform A hA).conv (Dist.uniform A hA)).p z → z ∈ A + A := by
      intro z hz
      rw [Dist.conv_p] at hz
      by_contra hnot
      have h0 : ∑ x : ZMod m, (Dist.uniform A hA).p x * (Dist.uniform A hA).p (z - x) = 0 := by
        refine Finset.sum_eq_zero (fun x _ => ?_)
        rw [Dist.uniform_p, Dist.uniform_p]
        split_ifs with hx hzx
        · exfalso; apply hnot
          have heq : z = x + (z - x) := by abel
          rw [heq]; exact Finset.add_mem_add hx hzx
        · ring
        · ring
        · ring
      linarith
    have hle := H_le_log_supp ((Dist.uniform A hA).conv (Dist.uniform A hA)) hsum_ne hsupp
    linarith [hlog2_lt (Finset.card_pos.mpr hsum_ne) hadd]
  have htau (H : AddSubgroup (ZMod m)) : Real.logb 2 (a : ℝ) ≤
      2 * tauA A hA (Dist.uniformSubgroup H) := by
    rw [tauA_uniformSubgroup A hA H, hAcard]
    have hp : (0 : ℝ) < maxCosetInter A H := Nat.cast_pos.mpr (one_le_maxCosetInter hA H)
    apply logb2_le_logb2 (Nat.cast_pos.mpr ha)
    rw [le_div_iff₀ (pow_pos hp 2)]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg a)
    exact_mod_cast interval_coset haa H
  have htor : HasTorsion m (ZMod m) := fun x => by
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  rcases hB with hB | hB
  · obtain ⟨H, hH⟩ := hB.2 (ZMod m) htor (tauA A hA) (tauA_twoSidedAdmissible A hA) (Dist.uniform A hA)
    rw [tauA_uniform_eq_zero, mul_zero, zero_add] at hH
    exact (htau H).trans (hH.trans (mul_le_of_le_one_right hB.1 hd_diff.le))
  · obtain ⟨H, hH⟩ := hB.2 (ZMod m) htor (tauA A hA) (tauA_twoSidedAdmissible A hA) (Dist.uniform A hA)
    rw [tauA_uniform_eq_zero, mul_zero, zero_add] at hH
    exact (htau H).trans (hH.trans (mul_le_of_le_one_right hB.1 hd_sum.le))

end PFRLogM

/- PFRLogM.Logarithmic -/
/-!
The two shear estimates, the grid projections and the digit masks imply
incompatible bounds at positive distance. The strict numerical inequality is
proved at the reciprocal of the stated coefficient for all L at least one.
-/

namespace PFRLogM
noncomputable section
open scoped Pointwise
universe u

variable {G : Type u} [AddCommGroup G] [Fintype G] {m : ℕ}

def logCoeff (m : ℕ) : ℝ := 188 * (Nat.clog 2 m : ℝ) - 73

theorem logCoeff_min (hm : 2 ≤ m) : 115 ≤ logCoeff m := by
  have hh : (1:ℝ) ≤ Nat.clog 2 m := by exact_mod_cast (show 1 ≤ Nat.clog 2 m from
    Nat.clog_pos (by decide) hm)
  unfold logCoeff
  linarith

theorem log_certificate (L : ℝ) (hL : 1 ≤ L) :
    let q := (188*L-73)⁻¹
    (106+9*q)*q*(7*L-3) < (4-18*q)*(1-q*(2*L+1)) := by
  intro q
  have hb : 0 < 188*L - 73 := by linarith
  unfold q
  field_simp
  nlinarith [sq_nonneg (L-1)]

theorem log_extremal_zero (hm : 2 ≤ m) (ht : HasTorsion m G)
    (τ : Dist G → ℝ) (X Y : Dist G) (a : Extremal τ (logCoeff m)⁻¹ X Y) : D X Y = 0 := by
  let : NeZero m := ⟨by omega⟩
  let L : ℝ := Nat.clog 2 m
  let q := (logCoeff m)⁻¹
  let k := D X Y
  let R := grid m X
  let T := grid m Y
  let M := meanH R.fst T.fst
  let t := M - meanH X Y
  let j := 2*M - meanH R T
  have hq : q ≤ 1 := inv_le_one_of_one_le₀ (by linarith [logCoeff_min hm] : 1 ≤ logCoeff m)
  have hqp : 0 < q := a.pos
  have hL : 1 ≤ L := by
    unfold L
    exact_mod_cast (show 1 ≤ Nat.clog 2 m from Nat.clog_pos (by decide) hm)
  have hk : 0 ≤ k := D_nonneg X Y
  by_contra hn
  have hkp : 0 < k := lt_of_le_of_ne hk (Ne.symm hn)
  have hden : 0 < 1 - q*(2*L+1) := by
    rw [sub_pos,inv_mul_lt_iff₀ (show 0 < logCoeff m by linarith [logCoeff_min hm])]
    change 2*L+1 < (188*L-73)*1
    linarith
  let K := k / (1 - q*(2*L+1))
  have hK : 0 < K := div_pos hkp hden
  have he : K * (1 - q*(2*L+1)) = k := div_mul_cancel₀ _ hden.ne'
  have hmask : t ≤ (7*L-3)*K := grid_mask hm a hK.le (by
    change k + q*((2*L+1)*K) ≤ K
    linarith only [he])
  obtain ⟨h₁,h₂⟩ := grid_projections hm a
  obtain ⟨htn,hj,hd,hc⟩ := grid_information hm ht a
  have hs := second_shear a hq hk R T (shear_symmetry ht X) htn hc hd h₂
  have hjn : 0 ≤ j := by
    have hu (Z : Dist G) : H (grid m Z) ≤ H (grid m Z).fst + H (grid m Z).fst := by
      have hh := H_le_fst_add_snd (grid m Z)
      rwa [← Dist.swap_fst, grid_swap] at hh
    unfold j M R T meanH
    linarith [hu X,hu Y]
  change k-q*t ≤ (3+q)*j at hj
  change D R T ≤ 2*k+q*(meanH R T-2*meanH X Y) at h₁
  have hb : H (R.conv T) - 2*M ≤ 2*k+2*q*t-(1+q)*j := by
    unfold t j
    unfold D at h₁
    unfold meanH at *
    linarith only [h₁]
  change (3-3*q)*k - 3*q*(t+k+q*t)-28*q*t ≤ H (R.conv T)-2*M+2*q*t at hs
  have hforce : (4-18*q)*k ≤ (106+9*q)*q*t := by
    linarith only [hb,hs,hj,mul_nonneg hqp.le hjn]
  have hcert : (106+9*q)*q*(7*L-3) < (4-18*q)*(1-q*(2*L+1)) := log_certificate L hL
  rw [← he] at hforce
  linarith only [mul_lt_mul_of_pos_right hcert hK,hforce,
    mul_le_mul_of_nonneg_left hmask (show 0 ≤ (106+9*q)*q by positivity)]

theorem log_binary (hm : 2 ≤ m) (ht : HasTorsion m G) : BinaryBound G (logCoeff m) :=
  binary_of_extremal (by linarith [logCoeff_min hm]) (log_extremal_zero hm ht)

theorem log_upper (hm : 2 ≤ m) :
    ValidDiagBound.{u} m (logCoeff m) ∧ ValidSumBound.{u} m (logCoeff m) :=
  BinaryBound.both (by linarith [logCoeff_min hm]) (fun _ _ _ ht => log_binary hm ht)

theorem log_distance (hm : 2 ≤ m) (ht : HasTorsion m G) (X Y : Dist G) :
    ∃ S : AddSubgroup G, ruzsaDist X (Dist.uniformSubgroup S) ≤
      (188 * (Nat.clog 2 m : ℝ) - 73) * ruzsaDist X Y :=
  (log_binary hm ht).distance (by linarith [logCoeff_min hm]) X Y

theorem optimal_logarithmic (hm : 2 ≤ m) :
    ValidDiagBound.{0} m (logCoeff m) ∧ ValidSumBound.{0} m (logCoeff m) ∧
    ∀ B : ℝ, ValidDiagBound.{0} m B ∨ ValidSumBound.{0} m B → Real.logb 2 (Nat.sqrt m) ≤ B :=
  ⟨(log_upper hm).1,(log_upper hm).2,universal_lower_bound m hm⟩

theorem log_cover {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (hm : 2 ≤ m) (ht : HasTorsion m G) {A : Finset G} (hA : A.Nonempty) {K : ℝ}
    (hd : ((A+A).card : ℝ) ≤ K * A.card ∨ ((A-A).card : ℝ) ≤ K * A.card) :
    ∃ (S : AddSubgroup G) (X : Finset G), (Dist.subgroupFinset S).card ≤ A.card ∧
      (X.card : ℝ) ≤ (maxPrimeFactor m : ℝ) * K ^ (188*(Nat.clog 2 m:ℝ)-72) ∧
      ∀ a ∈ A, ∃ x ∈ X, a-x ∈ S := by
  rw [show 188*(Nat.clog 2 m:ℝ)-72 = 1 + logCoeff m by unfold logCoeff; ring]
  exact cover_both hm ht (log_upper hm) hA hd

end
end PFRLogM
