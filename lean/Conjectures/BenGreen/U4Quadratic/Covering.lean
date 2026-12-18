import Conjectures.BenGreen.U4Quadratic.Logarithmic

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

/- PFRLogM.Triples -/
/-!
The six entries form two independent triples. Each triple is observed through
three successive coordinates. In characteristic three, cycling the three entries
preserves the first coordinate and changes the second by the first.
-/

namespace PFRLogM.Ternary
noncomputable section
universe u

abbrev Tri (G : Type u) := G × G × G
abbrev Six (G : Type u) := Tri G × Tri G
variable {G : Type u} [AddCommGroup G] [Fintype G]
variable {τ : Dist G → ℝ} {X Y : Dist G}

def row (X Y : Dist G) := Y.prod (X.prod X)
def law (X Y : Dist G) := (row X X).prod (row Y Y)
def x (v : Tri G) := v.1
def y (v : Tri G) := v.2.1
def z (v : Tri G) := v.2.2
def A (v : Tri G) := v.1 + (v.2.1+v.2.2)
def B (v : Tri G) := v.2.1-v.2.2
def rot (v : Tri G) : Tri G := (v.2.2,v.1,v.2.1)
def l {α : Type*} (f : Tri G → α) (t : Six G) := f t.1
def r {α : Type*} (f : Tri G → α) (t : Six G) := f t.2
def W : Six G → G := l A + r A
def Z : Six G → G := l B + r B
def T : Six G → G := l x + r x
def L : Six G → G × G := (PFRLogM.pair (l A) (r A))
def F : Six G → (G × G) × G × G := (PFRLogM.pair (l ((PFRLogM.pair B A))) (r ((PFRLogM.pair B A))))
def Q : Six G → Tri G := (PFRLogM.pair T (PFRLogM.pair (l y + r y) (l z + r z)))

def H2 (X Y : Dist G) := meanH (X.conv X) (Y.conv Y)
def Hd (X Y : Dist G) := meanH (X.sub X) (Y.sub Y)
def H3 (X Y : Dist G) := (E (row X X) A + E (row Y Y) A)/2
def Ho (X Y : Dist G) := (E (row X X) ((PFRLogM.pair B A)) + E (row Y Y) ((PFRLogM.pair B A)))/2

omit [Fintype G] in
theorem three (ht : HasTorsion 3 G) (a : G) : a+a = -a := by
  apply eq_neg_of_add_eq_zero_left
  simpa only [show 3 = 2+1 from rfl,add_smul,two_smul,one_smul] using ht a

omit [Fintype G] in
theorem rotation (ht : HasTorsion 3 G) (v : Tri G) :
    A (rot v) = A v ∧ B (rot v) = B v + A v ∧ x (rot v) = x v + B v - A v := by
  unfold A B x rot
  dsimp only
  constructor
  · abel
  constructor
  · rw [sub_eq_add_neg,← three ht v.2.1]
    abel
  · calc v.2.2 = -(v.2.2+v.2.2) := by rw [three ht, neg_neg]
         _ = _ := by abel

omit [Fintype G] in
theorem rec_z (ht : HasTorsion 3 G) (v : Tri G) : z v = x v + B v - A v :=
  (rotation ht v).2.2

omit [Fintype G] in
theorem rec_y (ht : HasTorsion 3 G) (v : Tri G) : y v = x v - A v - B v := by
  calc y v = -(v.2.1+v.2.1) := by rw [three ht, neg_neg]; rfl
       _ = _ := by unfold x A B; abel

omit [Fintype G] in
theorem tri_inj (ht : HasTorsion 3 G) :
    Function.Injective ((PFRLogM.pair x (PFRLogM.pair B A)) : Tri G → _) := by
  intro i j h
  obtain ⟨hx,hb,ha⟩ : x i = x j ∧ B i = B j ∧ A i = A j := by simpa [pair] using h
  have hy : y i = y j := by rw [rec_y ht i,rec_y ht j,hx,hb,ha]
  have hz : z i = z j := by rw [rec_z ht i,rec_z ht j,hx,hb,ha]
  exact Prod.ext hx (Prod.ext hy hz)

omit [AddCommGroup G] in
theorem row_rot (X : Dist G) : (row X X).map rot = row X X := by
  let e : Tri G ≃ Tri G :=
    ⟨rot,fun t => (t.2.1,t.2.2,t.1),fun _ => rfl,fun _ => rfl⟩
  apply PFRLogM.Dist.ext; rintro ⟨a,b,c⟩
  erw [Dist.map_p_equiv _ e]
  change X.p b * (X.p c * X.p a) = X.p a * (X.p b * X.p c)
  ring

omit [AddCommGroup G] in
theorem row_x (X Y : Dist G) : (row X Y).map x = Y :=
  (Dist.map_fst_eq_fst _).trans (Dist.prod_fst _ _)
omit [AddCommGroup G] in
theorem row_y (X Y : Dist G) : (row X Y).map y = X :=
  (map_right Y (X.prod X) Prod.fst).trans ((Dist.map_fst_eq_fst _).trans (Dist.prod_fst _ _))
theorem row_A (X Y : Dist G) : (row X Y).map A = Y.conv (X.conv X) := by
  unfold row A
  calc _ = ((Y.prod (X.prod X)).map (fun p => (id p.1,p.2.1+p.2.2))).map (fun p => p.1+p.2) := by
            rw [Dist.map_comp]; rfl
       _ = _ := by rw [Dist.prod_map Y (X.prod X) id (fun p => p.1+p.2),Dist.map_id]; rfl

theorem row_B (X Y : Dist G) : (row X Y).map B = X.sub X :=
  map_right Y (X.prod X) (fun p => p.1-p.2)

theorem C_last (ht : HasTorsion 3 G) (X : Dist G) :
    C (row X X) x ((PFRLogM.pair B A)) = 3*H X - E (row X X) ((PFRLogM.pair B A)) := by
  rw [C_eq, E_inj _ (tri_inj ht)]
  unfold row
  rw [H_prod,H_prod]
  ring

theorem P_middle (ha : TwoSidedAdmissible τ) (X : Dist G) :
    P τ (row X X) B A ≤ cost τ X + H (X.conv X) + H (X.sub X) - 2*H X := by
  let μ := row X X
  have h₁ := (abs_le.mp (P_cond ha μ B A)).2
  have h₂ := (abs_le.mp (cost_conv ha X X.neg)).2
  have h₃ := (abs_le.mp (P_cond ha μ y ((PFRLogM.pair z A)))).2
  have hh : (PFRLogM.Determines ((PFRLogM.pair z A) : Tri G → _) (B-y)) := by
    intro i j h
    simp [pair,z] at h
    simp [B,y,h.1]
  have hf : (PFRLogM.Determines ((PFRLogM.pair z A) : Tri G → _) A) := fun _ _ h => (Prod.mk.inj h).2
  have h₄ := (abs_le.mp (P_refine ha μ B hf)).1
  rw [P_shift ha μ hh, C_shift μ hh] at h₄
  have he : C μ y ((PFRLogM.pair z A)) = 2*H X - H (X.conv X) := by
    have hi : Function.Injective ((PFRLogM.pair y (PFRLogM.pair z A)) : Tri G → _) := by
      intro i j h
      simp only [pair,y,z,A,Prod.mk.injEq] at h
      obtain ⟨hu,hv,hw⟩ := h
      rw [hu,hv,add_left_inj] at hw
      exact Prod.ext hw (Prod.ext hu hv)
    have hZ : E μ ((PFRLogM.pair z A)) = E μ ((PFRLogM.pair x (fun p => y p + z p))) := by
      have hp : E μ ((PFRLogM.pair z A)) = E μ ((PFRLogM.pair x A)) := by
        unfold E
        conv_rhs => arg 1; lhs; rw [show μ = μ.map rot from (row_rot X).symm]
        rw [Dist.map_comp]
        congr 2
        funext t
        exact Prod.ext rfl (by simp [pair,rot,A]; abel)
      rw [hp]
      apply E_eq <;> intro i j h <;> simp only [pair,x,y,z,A,Prod.mk.injEq] at h ⊢
      · obtain ⟨h,g⟩ := h
        rw [h,add_right_inj] at g
        exact ⟨h,g⟩
      · rw [h.1,h.2]; simp
    rw [C_eq,E_inj μ hi,hZ]
    change H (X.prod (X.prod X)) - E (X.prod (X.prod X)) (fun p => (id p.1,p.2.1+p.2.2)) = _
    rw [H_prod,H_prod,E_prod X (X.prod X) id (fun p => p.1+p.2)]
    unfold E
    rw [Dist.map_id]
    unfold Dist.conv
    ring
  unfold E at h₁ h₃
  rw [row_B] at h₁
  rw [row_y,he] at h₃
  rw [he] at h₄
  rw [← Dist.sub_eq_conv_neg] at h₂
  change P τ μ B A ≤ _
  linarith only [h₁,h₂,h₃,h₄]

theorem P_last (ht : HasTorsion 3 G) (ha : TwoSidedAdmissible τ) (X : Dist G) :
    P τ (row X X) x ((PFRLogM.pair B A)) ≤ cost τ X + E (row X X) ((PFRLogM.pair B A)) - 2*H X := by
  have h := (abs_le.mp (P_cond ha (row X X) x ((PFRLogM.pair B A)))).2
  unfold E at h
  rw [row_x,C_last ht] at h
  linarith

end
end PFRLogM.Ternary

/- PFRLogM.Six -/
namespace PFRLogM.Ternary
noncomputable section
universe u

variable {G : Type u} [AddCommGroup G] [Fintype G]
variable {τ : Dist G → ℝ} {X Y : Dist G} {q : ℝ}

def base (τ : Dist G → ℝ) (X Y : Dist G) := (cost τ X + cost τ Y)/2
def middle (X Y : Dist G) := H2 X Y + Hd X Y - 2*meanH X Y

theorem maps_sum (X Y : Dist G) (f : Tri G → G) :
    (law X Y).map (l f + r f) = ((row X X).map f).conv ((row Y Y).map f) := by
  unfold Dist.conv
  rw [← Dist.prod_map,Dist.map_comp]
  rfl

theorem map_T (X Y : Dist G) : (law X Y).map T = X.conv Y := by
  unfold T
  rw [maps_sum,row_x,row_x]

theorem map_Q (X Y : Dist G) : (law X Y).map Q = row (X.conv Y) (X.conv Y) := by
  have he : ((X.prod X).prod (Y.prod Y)).map
      (fun p => (p.1.1 + p.2.1,p.1.2+p.2.2)) = (X.conv Y).prod (X.conv Y) := by
    unfold Dist.conv
    rw [← Dist.prod_map,← map_swap_middle X X Y Y,Dist.map_comp]
    rfl
  unfold row
  conv_rhs => rhs; rw [← he]
  unfold Dist.conv
  rw [← Dist.prod_map,← map_swap_middle X (X.prod X) Y (Y.prod Y),Dist.map_comp]
  rfl

theorem row_sums (X Y : Dist G) :
    E (law X Y) W = H (((row X X).map A).conv ((row Y Y).map A)) ∧
    C (law X Y) (l A) W = 2*H3 X Y - E (law X Y) W := by
  refine ⟨congrArg H (maps_sum X Y A),?_⟩
  have he : E (law X Y) ((PFRLogM.pair (l A) (r A))) = E (row X X) A + E (row Y Y) A :=
    E_prod _ _ _ _
  unfold W H3
  rw [C_sum,he]
  ring

theorem sum_budget (ht : HasTorsion 3 G) (X Y : Dist G) :
    E (law X Y) W + C (law X Y) Z W + C (law X Y) T ((PFRLogM.pair Z L)) ≤ 3*H (X.conv Y) := by
  let μ := law X Y
  have h₁ : E μ ((PFRLogM.pair T (PFRLogM.pair Z W))) = 3*H (X.conv Y) := by
    have he : μ.map ((PFRLogM.pair T (PFRLogM.pair Z W))) = (μ.map Q).map ((PFRLogM.pair x (PFRLogM.pair B A))) := by
      rw [Dist.map_comp]
      congr 1
      funext t
      simp only [pair,W,Z,T,Q,Function.comp_apply,l,r,x,y,z,A,B,Pi.add_apply,Prod.mk.injEq]
      exact ⟨trivial,by abel,by abel⟩
    unfold E
    rw [he,map_Q,H_map_injective _ (tri_inj ht)]
    unfold row
    rw [H_prod,H_prod]
    ring
  have h₂ : (PFRLogM.Determines ((PFRLogM.pair Z L) : Six G → _) ((PFRLogM.pair Z W))) := by
    intro i j h
    simp only [pair,L,Prod.mk.injEq] at h
    exact Prod.ext h.1 (congrArg₂ (· + ·) h.2.1 h.2.2)
  rw [E_pair,E_pair μ Z W] at h₁
  change E μ W + C μ Z W + C μ T ((PFRLogM.pair Z L)) ≤ _
  linarith [C_mono μ T h₂]

theorem prod_cost {α : Type u} [Fintype α] (ha : TwoSidedAdmissible τ)
    (X Y : Dist G) (U : Tri G → G) (J : Tri G → α) :
    let μ := law X Y
    let V := (PFRLogM.pair (l J) (r J))
    C μ ((PFRLogM.pair (l U) (r U))) V = C (row X X) U J + C (row Y Y) U J ∧
    C μ ((PFRLogM.pair (l U) (r U))) V = C μ (l U) V + C μ (r U) V ∧
    P τ μ (l U) V = P τ (row X X) U J ∧ P τ μ (r U) V = P τ (row Y Y) U J := by
  intro μ V
  have hp : C μ ((PFRLogM.pair (l U) (r U))) V = C (row X X) U J + C (row Y Y) U J :=
    C_prod _ _ U U J J
  have hl : μ.map ((PFRLogM.pair (l U) (l J))) = (row X X).map ((PFRLogM.pair U J)) := map_left _ _ ((PFRLogM.pair U J))
  have hr : μ.map ((PFRLogM.pair (r U) (r J))) = (row Y Y).map ((PFRLogM.pair U J)) := map_right _ _ ((PFRLogM.pair U J))
  have h := hp
  rw [← C_map hl,← C_map hr] at h
  obtain ⟨h₁,h₂⟩ := split_info μ (l U) (r U) (l J) (r J) h
  refine ⟨hp,by rw [h]; exact congrArg₂ (· + ·) h₁.symm h₂.symm,?_,?_⟩
  · exact (P_same ha μ (l U) (L := V) (R := l J) (fun _ _ h => (Prod.mk.inj h).1) h₁).trans (P_map τ hl)
  · exact (P_same ha μ (r U) (L := V) (R := r J) (fun _ _ h => (Prod.mk.inj h).2) h₂).trans (P_map τ hr)

theorem coords (ht : HasTorsion 3 G) (ha : TwoSidedAdmissible τ) (X Y : Dist G) :
    let μ := law X Y
    let p := base τ X Y
    C μ ((PFRLogM.pair (l B) (r B))) L = 2*(Ho X Y-H3 X Y) ∧
    C μ ((PFRLogM.pair (l B) (r B))) L = C μ (l B) L + C μ (r B) L ∧
    (P τ μ (l B) L + P τ μ (r B) L)/2 ≤ p + middle X Y ∧
    C μ ((PFRLogM.pair (l x) (r x))) F = 2*(3*meanH X Y-Ho X Y) ∧
    C μ ((PFRLogM.pair (l x) (r x))) F = C μ (l x) F + C μ (r x) F ∧
    (P τ μ (l x) F + P τ μ (r x) F)/2 ≤ p + Ho X Y - 2*meanH X Y := by
  intro μ p
  obtain ⟨h₁,h₂,h₃,h₄⟩ := prod_cost ha X Y B A
  obtain ⟨h₅,h₆,h₇,h₈⟩ := prod_cost ha X Y x ((PFRLogM.pair B A))
  refine ⟨?_,h₂,?_,?_,h₆,?_⟩
  · rw [C_eq,C_eq _ B A,C_eq _ B A] at h₁
    unfold L μ H3 Ho
    rw [C_eq]; linarith only [h₁]
  · unfold μ L p base middle H2 Hd meanH
    rw [h₃,h₄]
    linarith only [P_middle ha X,P_middle ha Y]
  · rw [C_last ht,C_last ht] at h₅
    unfold μ F meanH Ho
    linarith only [h₅]
  · unfold μ F p base meanH Ho
    rw [h₇,h₈]
    linarith only [P_last ht ha X,P_last ht ha Y]

theorem three_tests (ht : HasTorsion 3 G) (a : Extremal τ q X Y) :
    let μ := law X Y
    let k := D X Y
    let h := meanH X Y
    k - q*(H3 X Y-h) ≤ E μ W - H3 X Y ∧
    k - q*middle X Y ≤ C μ Z L - (Ho X Y-H3 X Y) ∧
    k - q*(Ho X Y-2*h) ≤ C μ T F - (3*h-Ho X Y) := by
  intro μ k h
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := coords ht a.adm X Y
  have hc (U : Dist G) : cost τ ((row U U).map A) ≤ cost τ U + E (row U U) A - H U := by
    unfold E
    rw [row_A]
    linarith only [(abs_le.mp (cost_conv a.adm U (U.conv U))).2]
  refine ⟨?_,?_,?_⟩
  · have hh := a.test ((row X X).map A) ((row Y Y).map A)
    rw [show μ = law X Y from rfl,(row_sums X Y).1]
    unfold D at hh
    unfold k h H3 meanH E D
    have hx := mul_le_mul_of_nonneg_left (hc X) a.pos.le
    have hy := mul_le_mul_of_nonneg_left (hc Y) a.pos.le
    unfold E at hx hy
    linarith only [hh,hx,hy]
  · have hh := a.conditional μ (l B) (r B) L h₂
    rw [← h₂,h₁] at hh
    unfold base at h₃
    unfold k Z μ
    unfold μ at hh
    linarith only [hh,mul_le_mul_of_nonneg_left h₃ a.pos.le]
  · have hh := a.conditional μ (l x) (r x) F h₅
    rw [← h₅,h₄] at hh
    unfold base at h₆
    unfold k T μ h
    unfold μ at hh
    linarith only [hh,mul_le_mul_of_nonneg_left h₆ a.pos.le]

end
end PFRLogM.Ternary

/- PFRLogM.Rotation -/
namespace PFRLogM.Ternary
noncomputable section
universe u

variable {G : Type u} [AddCommGroup G] [Fintype G]
variable {τ : Dist G → ℝ} {X Y : Dist G}

theorem rotation_invariance (ht : HasTorsion 3 G) (ha : TwoSidedAdmissible τ) (X Y : Dist G) :
    let μ := law X Y
    C μ (l A + Z) W = C μ Z W ∧ P τ μ (l A + Z) W = P τ μ Z W ∧
    C μ (l B + T) ((PFRLogM.pair Z L)) = C μ T ((PFRLogM.pair Z L)) ∧
    P τ μ (l B + T) ((PFRLogM.pair Z L)) = P τ μ T ((PFRLogM.pair Z L)) := by
  intro μ
  let f : Six G → Six G := fun v => (rot v.1,v.2)
  have he : μ.map f = μ := (Dist.prod_map (row X X) (row Y Y) rot id).trans
    (by rw [row_rot, Dist.map_id]; rfl)
  have hZ (v : Six G) : Z (f v) = (l A + Z : Six G → G) v := by
    simp only [Z,l,r,f,Pi.add_apply,(rotation ht v.1).2.1]
    abel
  have hT (v : Six G) : T (f v) = (l B + T - l A : Six G → G) v := by
    simp only [T,l,r,f,Pi.add_apply,Pi.sub_apply,(rotation ht v.1).2.2]
    abel
  have hL (v : Six G) : L (f v) = L v := Prod.ext (rotation ht v.1).1 rfl
  have e₁ : μ.map ((PFRLogM.pair (l A + Z) W)) = μ.map ((PFRLogM.pair Z W)) := by
    conv_rhs => lhs; rw [← he]
    rw [Dist.map_comp]
    congr 1
    funext v
    exact Prod.ext (hZ v).symm (congrArg (· + A v.2) (rotation ht v.1).1.symm)
  let R := (PFRLogM.pair (l A + Z : Six G → G) L)
  have e₂ : μ.map ((PFRLogM.pair (l B + T - l A) R)) = μ.map ((PFRLogM.pair T (PFRLogM.pair Z L))) := by
    conv_rhs => lhs; rw [← he]
    rw [Dist.map_comp]
    congr 1
    funext v
    exact Prod.ext (hT v).symm (Prod.ext (hZ v).symm (hL v).symm)
  have hl : (PFRLogM.Determines ((PFRLogM.pair Z L) : Six G → _) R) := by
    intro i j h
    simp only [pair,L,Prod.mk.injEq] at h
    simp [pair,R,L,h.1,h.2.1,h.2.2]
  have hr : (PFRLogM.Determines R ((PFRLogM.pair Z L))) := by
    intro i j h
    simp only [R,pair,L,Prod.mk.injEq,Pi.add_apply] at h
    obtain ⟨h₁,h₂,h₃⟩ := h
    rw [h₂,add_right_inj] at h₁
    exact Prod.ext h₁ (Prod.ext h₂ h₃)
  have hs : (PFRLogM.Determines R ((l B + T : Six G → G) - (l B + T - l A))) := by
    rw [sub_sub_cancel]
    exact fun _ _ h => (Prod.mk.inj (Prod.mk.inj h).2).1
  refine ⟨C_map e₁,P_map τ e₁,?_,?_⟩
  · have hh : C μ (l B + T) ((PFRLogM.pair Z L)) = C μ (l B + T) R :=
      le_antisymm (C_mono _ _ hl) (C_mono _ _ hr)
    exact hh.trans ((C_shift μ hs).trans (C_map e₂))
  · exact (P_eq ha μ (l B + T) hl hr).trans ((P_shift ha μ hs).trans (P_map τ e₂))

def tailLabel (v : Six G) := (T v,v.1.2,v.2.2)

theorem tail_entropy (X Y : Dist G) :
    E (law X Y) tailLabel = H (X.conv Y) + 2*(H X + H Y) := by
  have he : (law X Y).map tailLabel =
      (X.conv Y).prod ((X.prod X).prod (Y.prod Y)) := by
    unfold Dist.conv
    conv_rhs => rhs; rw [← Dist.map_id ((X.prod X).prod (Y.prod Y))]
    rw [← Dist.prod_map,← map_swap_middle X (X.prod X) Y (Y.prod Y),Dist.map_comp]
    rfl
  unfold E
  rw [he,H_prod,H_prod,H_prod,H_prod]
  ring

theorem first_increment (ha : TwoSidedAdmissible τ) (X Y : Dist G) :
    let μ := law X Y
    P τ μ (l A) ((PFRLogM.pair Z W)) ≤ base τ X Y + C μ (l A) ((PFRLogM.pair Z W)) -
      meanH X Y + 2*D X Y := by
  intro μ
  have he : (PFRLogM.Determines (tailLabel : Six G → _) ((PFRLogM.pair Z W))) := by
    intro i j h
    obtain ⟨ht,hu,hv⟩ : T i = T j ∧ i.1.2 = j.1.2 ∧ i.2.2 = j.2.2 := by simpa [tailLabel] using h
    have hw (v : Six G) : W v = T v + (v.1.2.1+v.1.2.2) + (v.2.2.1+v.2.2.2) := by
      simp only [W,T,l,r,A,x,Pi.add_apply]; abel
    simp [pair,Z,l,r,B,hw,ht,hu,hv]
  have hi : Function.Injective ((PFRLogM.pair (l A) tailLabel) : Six G → _) := by
    intro i j h
    simp only [pair,l,A,tailLabel,T,r,x,Pi.add_apply,Prod.mk.injEq] at h
    obtain ⟨ha',ht,hu,hv⟩ := h
    rw [hu,add_left_inj] at ha'
    rw [ha',add_right_inj] at ht
    exact Prod.ext (Prod.ext ha' hu) (Prod.ext ht hv)
  have hc : C μ (l A) tailLabel = H X + H Y - H (X.conv Y) := by
    rw [C_eq,E_inj μ hi,tail_entropy]
    unfold μ law row
    rw [H_prod,H_prod,H_prod,H_prod,H_prod]
    ring
  have h₁ : (PFRLogM.Determines (tailLabel : Six G → _) (l A - l x)) := by
    intro i j h
    simp [tailLabel] at h
    simp [l,A,x,h.2.1]
  have h₂ : (PFRLogM.Determines (tailLabel : Six G → _) (l A - (-r x))) := by
    intro i j h
    have heq (v : Six G) : (l A - (-r x) : Six G → G) v = T v + (v.1.2.1+v.1.2.2) := by
      simp only [T,l,r,A,x,Pi.sub_apply,Pi.neg_apply,Pi.add_apply]; abel
    simp [tailLabel] at h
    rw [heq,heq,h.1,h.2.1]
  have hX : μ.map (l x) = X := (map_left _ _ x).trans (row_x X X)
  have hY : μ.map (r x) = Y := (map_right _ _ x).trans (row_x Y Y)
  have hx := (abs_le.mp (P_cond ha μ (l x) tailLabel)).2
  have hy := (abs_le.mp (P_cond ha μ (r x) tailLabel)).2
  unfold E at hx hy
  rw [hX,← P_shift ha μ h₁,← C_shift μ h₁,hc] at hx
  rw [hY,← P_neg τ μ (r x),← C_neg μ (r x),← P_shift ha μ h₂,← C_shift μ h₂,hc] at hy
  have h := (abs_le.mp (P_refine ha μ (l A) he)).1
  rw [hc] at h
  unfold base meanH D
  linarith only [h,hx,hy]

end
end PFRLogM.Ternary

/- PFRLogM.Transitions -/
namespace PFRLogM.Ternary
noncomputable section
universe u

variable {G : Type u} [AddCommGroup G] [Fintype G]
variable {τ : Dist G → ℝ} {X Y : Dist G}

def rate : ℝ := 50/747

def transition (k m h e z r : ℝ) :=
  (1+rate)*(k-rate*z-2*e) + k-rate*r-4*e ≤ (1+rate)*(m-h)

theorem anchored {α : Type u} [Fintype α] {p k : ℝ} (a : Comparison τ rate p k)
    (μ : Dist (Six G)) (U V : Six G → G) (J : Six G → α)
    (he : C μ (V+U) J = C μ U J) (hp : P τ μ (V+U) J = P τ μ U J)
    {z r : ℝ} (hz : P τ μ V ((PFRLogM.pair U J)) ≤ p + z) (hr : P τ μ U J ≤ p + r) :
    transition k (C μ U J) (C μ V ((PFRLogM.pair U J))) (C μ V J - C μ V ((PFRLogM.pair U J))) z r := by
  have hh := (shear_step a.adm μ U V J he).twice a
  rw [hp] at hh
  unfold transition rate
  unfold rate at hh
  linarith only [hh,hz,hr]

omit [AddCommGroup G] in
theorem info_swap {Ω α : Type*} [Fintype Ω] [Fintype α] (μ : Dist Ω)
    (U V : Ω → G) (J : Ω → α) :
    C μ U J - C μ U ((PFRLogM.pair V J)) = C μ V J - C μ V ((PFRLogM.pair U J)) := by
  have h := C_comm μ U V J
  rw [C_chain,C_chain] at h
  linarith

theorem middle_cost (ht : HasTorsion 3 G) (ha : TwoSidedAdmissible τ) (X Y : Dist G) :
    let μ := law X Y
    let v := Ho X Y-H3 X Y
    P τ μ Z W ≤ base τ X Y + (middle X Y + C μ Z W - v) ∧
    P τ μ (l B) ((PFRLogM.pair T (PFRLogM.pair Z L))) ≤ base τ X Y + (middle X Y + v - C μ (l B) ((PFRLogM.pair T (PFRLogM.pair Z L)))) := by
  intro μ v
  obtain ⟨hc,hi,hp,_⟩ := coords ht ha X Y
  have h : (PFRLogM.Determines (L : Six G → _) W) := fun _ _ e =>
    congrArg₂ (· + ·) (Prod.mk.inj e).1 (Prod.mk.inj e).2
  have hg : (PFRLogM.Determines ((PFRLogM.pair T (PFRLogM.pair Z L)) : Six G → _) L) := fun _ _ e => (Prod.mk.inj (Prod.mk.inj e).2).2
  have hu : (PFRLogM.Determines ((PFRLogM.pair T (PFRLogM.pair Z L)) : Six G → _) Z) := fun _ _ e => (Prod.mk.inj (Prod.mk.inj e).2).1
  constructor
  · have h₁ := P_add ha (law X Y) (l B) (r B) L hi
    have h₂ := P_add ha (law X Y) (r B) (l B) L (by rw [C_comm,hi,add_comm])
    rw [add_comm (r B) (l B)] at h₂
    have h₃ := (abs_le.mp (P_refine ha μ Z h)).1
    unfold μ Z v at *
    linarith only [h₁,h₂,h₃,hp,hc,hi]
  · have h₁ := (abs_le.mp (P_refine ha μ (l B) hg)).2
    have h₂ := (abs_le.mp (P_refine ha μ (r B) hg)).2
    have h₃ := P_complement ha μ (l B) (r B) ((PFRLogM.pair T (PFRLogM.pair Z L))) hu
    have h₄ : C μ (l B) ((PFRLogM.pair T (PFRLogM.pair Z L))) = C μ (r B) ((PFRLogM.pair T (PFRLogM.pair Z L))) := by
      rw [← C_neg μ (r B)]
      apply C_shift
      rw [sub_neg_eq_add]
      exact hu
    unfold μ v at *
    linarith only [h₁,h₂,h₃,h₄,hp,hc,hi]

theorem last_cost (ha : TwoSidedAdmissible τ) (X Y : Dist G) :
    let μ := law X Y
    P τ μ T ((PFRLogM.pair Z L)) ≤ base τ X Y + (meanH X Y + 2*D X Y - C μ T ((PFRLogM.pair Z L))) := by
  intro μ
  have h := (abs_le.mp (P_cond ha μ T ((PFRLogM.pair Z L)))).2
  unfold E at h
  rw [map_T] at h
  have h₁ := (abs_le.mp (cost_conv ha X Y)).2
  have h₂ := (abs_le.mp (cost_conv ha Y X)).2
  rw [Dist.conv_comm] at h₂
  unfold base meanH D
  linarith only [h,h₁,h₂]

theorem ternary_transitions (ht : HasTorsion 3 G) (a : Extremal τ rate X Y) :
    let μ := law X Y
    let k := D X Y
    let h := meanH X Y
    let v := Ho X Y - H3 X Y
    let e := C μ Z W - C μ Z L
    let f := C μ T ((PFRLogM.pair Z L)) - C μ T F
    let h₁ := 2*H3 X Y - E μ W - e
    let h₂ := 2*v - C μ Z L - f
    0 ≤ e ∧ 0 ≤ f ∧
    transition k (C μ Z W) h₁ e (h₁-h+2*k) (middle X Y+C μ Z W-v) ∧
    transition k (C μ T ((PFRLogM.pair Z L))) h₂ f (middle X Y+v-h₂) (h+2*k-C μ T ((PFRLogM.pair Z L))) := by
  intro μ k h v e f h₁ h₂
  have hL : C μ Z ((PFRLogM.pair (l A) W)) = C μ Z L := by
    apply le_antisymm <;> apply C_mono
    · intro i j hh
      simp only [pair,W,Pi.add_apply,Prod.mk.injEq] at hh
      obtain ⟨hu,hv⟩ := hh
      rw [hu,add_right_inj] at hv
      exact Prod.ext hu hv
    · intro i j hh
      obtain ⟨hu,hv⟩ := Prod.mk.inj hh
      exact Prod.ext hu (congrArg₂ (· + ·) hu hv)
  have hF : C μ T ((PFRLogM.pair (l B) (PFRLogM.pair Z L))) = C μ T F := by
    apply le_antisymm <;> apply C_mono <;> intro i j hh <;>
      simp only [pair,F,Z,L,l,r,Pi.add_apply,Prod.mk.injEq] at hh ⊢
    · obtain ⟨hu,hv,hw⟩ := hh
      rw [hu,add_right_inj] at hv
      exact ⟨⟨hu,hw.1⟩,hv,hw.2⟩
    · simp [hh.1.1,hh.1.2,hh.2.1,hh.2.2]
  have he : C μ (l A) W - C μ (l A) ((PFRLogM.pair Z W)) = e := by
    rw [info_swap,hL]
  have hf : C μ (l B) ((PFRLogM.pair Z L)) - C μ (l B) ((PFRLogM.pair T (PFRLogM.pair Z L))) = f := by
    rw [info_swap,hF]
  have hh₁ : C μ (l A) ((PFRLogM.pair Z W)) = h₁ := by
    unfold h₁
    rw [← he,(row_sums X Y).2]
    ring
  have hh₂ : C μ (l B) ((PFRLogM.pair T (PFRLogM.pair Z L))) = h₂ := by
    have hh : C μ (l B) ((PFRLogM.pair Z L)) = 2*v - C μ Z L := by
      unfold Z
      rw [C_complement,(coords ht a.adm X Y).1]
    unfold h₂
    rw [← hf,hh]
    ring
  obtain ⟨hZ,pZ,hT,pT⟩ := rotation_invariance ht a.adm X Y
  obtain ⟨hc,hd⟩ := middle_cost ht a.adm X Y
  refine ⟨?_,?_,?_,?_⟩
  · rw [← he]
    exact sub_nonneg.mpr (C_mono _ _ (fun _ _ h => (Prod.mk.inj h).2))
  · rw [← hf]
    exact sub_nonneg.mpr (C_mono _ _ (fun _ _ h => (Prod.mk.inj h).2))
  · have hz := first_increment a.adm X Y
    have g := anchored a μ Z (l A) W hZ pZ (z := h₁-h+2*k) (by
      change P τ μ (l A) ((PFRLogM.pair Z W)) ≤ base τ X Y + _
      rw [← hh₁]
      unfold μ h k
      linarith only [hz]) hc
    rw [he,hh₁] at g
    exact g
  · have g := anchored a μ T (l B) ((PFRLogM.pair Z L)) hT pT hd (last_cost a.adm X Y)
    rw [hf,hh₂] at g
    exact g

end
end PFRLogM.Ternary

/- PFRLogM.Four -/
namespace PFRLogM.Ternary
noncomputable section
universe u

variable {G : Type u} [AddCommGroup G] [Fintype G]
variable {τ : Dist G → ℝ} {X Y : Dist G}

abbrev Four (G : Type u) := (G × G) × G × G
def four (X Y : Dist G) := (X.prod X).prod (Y.prod Y)
def fst4 (v : Four G) := v.1.1
def snd4 (v : Four G) := v.2.1
def b (v : Four G) := v.1.1-v.1.2
def c (v : Four G) := v.2.1-v.2.2
def s (v : Four G) := v.1.1+v.2.1
def t (v : Four G) := v.1.2+v.2.2
def j (v : Four G) := v.1.1+v.2.2
def o (v : Four G) := v.1.2+v.2.1
def M : Tri G → G × G := (PFRLogM.pair B (y+x))

def Kp (X Y : Dist G) := H ((X.conv X).conv (Y.conv Y)) - meanH X Y
def Km (X Y : Dist G) := E (four X Y) ((PFRLogM.pair s (PFRLogM.pair b c))) - 3*meanH X Y
def Mp (X Y : Dist G) := meanH (Y.conv (X.conv X)) (X.conv (Y.conv Y)) - meanH X Y
def Mm (X Y : Dist G) := (E (row X Y) M + E (row Y X) M)/2 - 2*meanH X Y

theorem pair_C (X : Dist G) :
    C (X.prod X) Prod.fst (fun v => v.1-v.2) = 2*H X - H (X.sub X) := by
  rw [C_eq,E_inj]
  · rw [H_prod,two_mul]; rfl
  · intro i j h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    change i.1-i.2 = j.1-j.2 at h₂
    rw [h₁,sub_right_inj] at h₂
    exact Prod.ext h₁ h₂

theorem Km_lower (a : Extremal τ rate X Y) :
    D X Y + (1-rate)*(Hd X Y-meanH X Y) ≤ Km X Y := by
  let μ := four X Y
  have hc : C μ ((PFRLogM.pair fst4 snd4)) ((PFRLogM.pair b c)) = C μ fst4 b + C μ snd4 c := by
    have hh := C_prod (X.prod X) (Y.prod Y) Prod.fst Prod.fst
      (fun p => p.1-p.2) (fun p => p.1-p.2)
    exact hh.trans (congrArg₂ (· + ·) (C_left _ _ _ _).symm (C_right _ _ _ _).symm)
  have hu : C μ fst4 b = 2*H X - H (X.sub X) :=
    (C_left (X.prod X) (Y.prod Y) Prod.fst (fun p => p.1-p.2)).trans (pair_C X)
  have hv : C μ snd4 c = 2*H Y - H (Y.sub Y) :=
    (C_right (X.prod X) (Y.prod Y) Prod.fst (fun p => p.1-p.2)).trans (pair_C Y)
  have he : E μ ((PFRLogM.pair b c)) = H (X.sub X) + H (Y.sub Y) :=
    E_prod (X.prod X) (Y.prod Y) (fun p => p.1-p.2) (fun p => p.1-p.2)
  have hx : μ.map fst4 = X := (map_left _ _ Prod.fst).trans
    ((Dist.map_fst_eq_fst _).trans (Dist.prod_fst _ _))
  have hy : μ.map snd4 = Y := (map_right _ _ Prod.fst).trans
    ((Dist.map_fst_eq_fst _).trans (Dist.prod_fst _ _))
  have hp := (abs_le.mp (P_cond a.adm μ fst4 b)).2
  have hq := (abs_le.mp (P_cond a.adm μ snd4 c)).2
  unfold E at hp hq
  rw [hx,hu] at hp
  rw [hy,hv] at hq
  have hl := a.split μ fst4 snd4 b c hc
  rw [hu,hv,show (fst4 + snd4 : Four G → G) = s from rfl,C_eq,he] at hl
  change _ ≤ E μ ((PFRLogM.pair s (PFRLogM.pair b c))) - 3*meanH X Y
  unfold Hd meanH rate
  unfold rate at hl
  linarith only [hp,hq,hl]

theorem Km_symm (X Y : Dist G) : Km X Y = Km Y X := by
  have he : (four X Y).map Prod.swap = four Y X := by
    unfold four; rw [Dist.map_swap_eq_swap,Dist.prod_swap]
  unfold Km E meanH
  rw [← he,Dist.map_comp,add_comm (H X)]
  apply congrArg (· - 3*((H Y+H X)/2))
  apply E_eq <;> simp [Determines,pair,s,b,c,add_comm,and_comm]

theorem Mm_sub (X Y : Dist G) :
    Km X Y + (Hd X Y-meanH X Y) ≤ 2*Mm X Y := by
  have aux (U V : Dist G) :
      Km U V + 3*meanH U V + H (U.sub U) ≤ 2*E (row U V) M := by
    let μ := four U V
    have h₁ : E μ ((PFRLogM.pair s b)) = E (row U V) M := by
      rw [E_comm]
      have hv : μ.map (fun v => (v.2.1,v.1)) = row U V := by
        have h := Dist.prod_map (U.prod U) (V.prod V) id Prod.fst
        rw [Dist.map_id,Dist.map_fst_eq_fst,Dist.prod_fst] at h
        rw [show row U V = ((U.prod U).prod V).swap from (Dist.prod_swap _ _).symm,
          ← Dist.map_swap_eq_swap,← h,Dist.map_comp]
        rfl
      unfold E
      rw [← hv,Dist.map_comp]
      rfl
    have h₂ : E μ ((PFRLogM.pair j b)) = E (row U V) M := by
      rw [E_comm]
      have hv : μ.map (fun v => (v.2.2,v.1)) = row U V := by
        have h := Dist.prod_map (U.prod U) (V.prod V) id Prod.snd
        rw [Dist.map_id,Dist.map_snd_eq_snd,Dist.prod_snd] at h
        rw [show row U V = ((U.prod U).prod V).swap from (Dist.prod_swap _ _).symm,
          ← Dist.map_swap_eq_swap,← h,Dist.map_comp]
        rfl
      unfold E
      rw [← hv,Dist.map_comp]
      rfl
    have h₃ : E μ b = H (U.sub U) :=
      congrArg H (map_left (U.prod U) (V.prod V) (fun v => v.1-v.2))
    have h₄ : E μ ((PFRLogM.pair ((PFRLogM.pair s j)) b)) = E μ ((PFRLogM.pair s (PFRLogM.pair b c))) := by
      have hh (v : Four G) : c v = s v - j v := by simp [c,s,j]
      apply E_eq
      · intro i k h
        simp only [pair,Prod.mk.injEq] at h
        simp [pair,hh,h.1.1,h.1.2,h.2]
      · intro i k h
        simp only [pair,Prod.mk.injEq] at h
        obtain ⟨ha,hb,hc⟩ := h
        rw [hh,hh,ha,sub_right_inj] at hc
        exact Prod.ext (Prod.ext ha hc) hb
    have hs := C_sub μ s j b
    rw [C_eq,C_eq,C_eq,h₁,h₂,h₃,h₄] at hs
    unfold Km
    unfold μ at hs
    linarith only [hs]
  have h := aux Y X
  rw [Km_symm Y X] at h
  have g := aux X Y
  unfold Mm Hd meanH at *
  linarith only [h,g]

theorem K_joint (X Y : Dist G) : Kp X Y + Km X Y ≤ 4*D X Y := by
  let μ := four X Y
  have hmap : μ.map ((PFRLogM.pair s t)) = (X.conv Y).prod (X.conv Y) := by
    unfold Dist.conv
    rw [← Dist.prod_map,← map_swap_middle X X Y Y,Dist.map_comp]
    rfl
  have hmap' : μ.map ((PFRLogM.pair j o)) = (X.conv Y).prod (X.conv Y) := by
    have he := Dist.prod_map (X.prod X) (Y.prod Y) id Prod.swap
    rw [Dist.map_id,Dist.map_swap_eq_swap,Dist.prod_swap] at he
    rw [← hmap]
    conv_rhs => lhs; rw [show μ = μ.map (fun p => (id p.1,Prod.swap p.2)) from he.symm]
    rw [Dist.map_comp]; rfl
  have he (v : Four G) : b v = j v - t v := by simp [b,j,t]
  have hf (v : Four G) : c v = s v - j v := by simp [c,s,j]
  have hdet : E μ ((PFRLogM.pair s (PFRLogM.pair b c))) = E μ ((PFRLogM.pair j (PFRLogM.pair s t))) := by
    apply E_eq <;> intro i k h <;> simp only [pair,Prod.mk.injEq] at h ⊢
    · obtain ⟨ha,hb,hc⟩ := h
      rw [hf,hf,ha,sub_right_inj] at hc
      rw [he,he,hc,sub_right_inj] at hb
      exact ⟨hc,ha,hb⟩
    · simp [he,hf,h.1,h.2.1,h.2.2]
  have hsum : (j + o : Four G → G) = s + t := by funext v; simp [j,o,s,t]; abel
  have hbound := C_mono μ j (L := (PFRLogM.pair s t)) (R := j+o) (by
    rw [hsum]; exact fun _ _ h => congrArg₂ (· + ·) (Prod.mk.inj h).1 (Prod.mk.inj h).2)
  rw [C_sum,C_eq,← hdet,hsum] at hbound
  have hs : μ.map (s+t) = (X.conv X).conv (Y.conv Y) := by
    unfold Dist.conv
    rw [← Dist.prod_map,Dist.map_comp]
    congr 1
    funext v
    simp [s,t]; abel
  unfold E at hbound
  rw [hmap,hmap',H_prod,hs] at hbound
  unfold Kp Km D E meanH
  unfold μ at hbound
  linarith only [hbound]

theorem Kp_lower (a : Extremal τ rate X Y) :
    D X Y + (1-rate)*(H2 X Y-meanH X Y) ≤ Kp X Y := by
  have h := a.test (X.conv X) (Y.conv Y)
  unfold rate D at h
  unfold rate Kp D H2 meanH
  linarith only [h,(abs_le.mp (cost_conv a.adm X X)).2,(abs_le.mp (cost_conv a.adm Y Y)).2]

theorem Mp_sub (X Y : Dist G) : Kp X Y + (H2 X Y-meanH X Y) ≤ 2*Mp X Y := by
  have h := kvm_three (X.conv X) Y Y
  have g := kvm_three (Y.conv Y) X X
  rw [Dist.conv_assoc,Dist.conv_comm (X.conv X) Y] at h
  rw [Dist.conv_assoc,Dist.conv_comm (Y.conv Y) X,Dist.conv_comm (Y.conv Y) (X.conv X)] at g
  unfold Kp Mp H2 meanH
  linarith only [h,g]

theorem d_lower (a : Extremal τ rate X Y) : D X Y ≤ Hd X Y - meanH X Y := by
  have h := a.test X X.neg
  have g := a.test Y Y.neg
  rw [cost_neg] at h g
  unfold D at h g
  rw [H_neg,← Dist.sub_eq_conv_neg] at h g
  unfold D Hd meanH
  linarith only [h,g]

end
end PFRLogM.Ternary

/- PFRLogM.Mixed -/
/-!
Exchanging one entry of the two triples gives a second partition of the six
independent variables. Comparing the two partitions controls both signs of the
four-entry and six-entry entropy expressions.
-/

namespace PFRLogM.Ternary
noncomputable section
universe u

variable {G : Type u} [AddCommGroup G] [Fintype G]
variable {τ : Dist G → ℝ} {X Y : Dist G}

def exchange (v : Six G) : Six G := ((v.2.1,v.1.2),(v.1.1,v.2.2))
def mixed (X Y : Dist G) := (row X Y).prod (row Y X)
def J : Six G → (G × G) × G × G := (PFRLogM.pair (l M) (r M))

omit [AddCommGroup G] in
theorem map_exchange (X Y : Dist G) : (law X Y).map exchange = mixed X Y := by
  let e : Six G ≃ Six G := ⟨exchange,exchange,fun _ => rfl,fun _ => rfl⟩
  apply PFRLogM.Dist.ext; rintro ⟨⟨a,b,c⟩,⟨d,f,g⟩⟩
  erw [Dist.map_p_equiv _ e]
  change (X.p d * (X.p b * X.p c)) * (Y.p a * (Y.p f * Y.p g)) = (Y.p a * (X.p b * X.p c)) * (X.p d * (Y.p f * Y.p g))
  ring

omit [Fintype G] in
theorem observations (ht : HasTorsion 3 G) :
    let I := ((PFRLogM.pair T J) : Six G → _) ∘ exchange
    (PFRLogM.Determines ((PFRLogM.pair T F)) I) ∧ (PFRLogM.Determines I ((PFRLogM.pair T F))) := by
  intro I
  have he (v : Six G) : I v = (T v,(B v.1,T v - A v.1 - B v.1),(B v.2,T v - A v.2 - B v.2)) := by
    change (x v.2 + x v.1,(B v.1,y v.1+x v.2),(B v.2,y v.2+x v.1)) = _
    rw [rec_y ht v.1, rec_y ht v.2]
    simp only [T,l,r,Pi.add_apply,Prod.mk.injEq]
    exact ⟨by abel,⟨trivial,by abel⟩,trivial,by abel⟩
  constructor
  · intro i j h
    simp only [pair,F,l,r,Prod.mk.injEq] at h
    rw [he,he,h.1,h.2.1.1,h.2.1.2,h.2.2.1,h.2.2.2]
  · intro i j h
    rw [he,he] at h
    simp only [Prod.mk.injEq] at h
    obtain ⟨ht',⟨hb,ha⟩,hc,hd⟩ := h
    rw [ht',hb,sub_left_inj,sub_right_inj] at ha
    rw [ht',hc,sub_left_inj,sub_right_inj] at hd
    exact Prod.ext ht' (Prod.ext (Prod.ext hb ha) (Prod.ext hc hd))

theorem mixed_C (ht : HasTorsion 3 G) (X Y : Dist G) :
    C (mixed X Y) T J = C (law X Y) T F + 2*Ho X Y - 2*Mm X Y - 4*meanH X Y := by
  have he : E (mixed X Y) ((PFRLogM.pair T J)) = E (law X Y) ((PFRLogM.pair T F)) := by
    unfold E
    rw [← map_exchange,Dist.map_comp]
    exact E_eq _ (observations ht).2 (observations ht).1
  have h₁ : E (mixed X Y) J = E (row X Y) M + E (row Y X) M := E_prod _ _ M M
  have h₂ : E (law X Y) F = E (row X X) ((PFRLogM.pair B A)) + E (row Y Y) ((PFRLogM.pair B A)) :=
    E_prod _ _ ((PFRLogM.pair B A)) ((PFRLogM.pair B A))
  rw [C_eq,C_eq,he,h₁,h₂]
  unfold Ho Mm
  ring

theorem mix_row_C (X Y : Dist G) :
    C (row X Y) x M = H Y + 2*H X - E (row X Y) M := by
  have hi : Function.Injective ((PFRLogM.pair x M) : Tri G → _) := by
    intro i j h
    simp only [pair,x,M,B,y,Pi.add_apply,Prod.mk.injEq] at h
    obtain ⟨hx,hb,hy⟩ := h
    rw [hx,add_left_inj] at hy
    rw [hy,sub_right_inj] at hb
    exact Prod.ext hx (Prod.ext hy hb)
  rw [C_eq,E_inj _ hi]
  unfold row
  rw [H_prod,H_prod,two_mul]

theorem mixed_minus (ht : HasTorsion 3 G) (a : Extremal τ rate X Y) :
    D X Y + (1-rate)*Mm X Y ≤ C (law X Y) T F + 2*Ho X Y - 5*meanH X Y := by
  let μ := mixed X Y
  have h₁ : C μ (l x) (l M) = C (row X Y) x M := C_left _ _ x M
  have h₂ : C μ (r x) (r M) = C (row Y X) x M := C_right _ _ x M
  have hi : C μ ((PFRLogM.pair (l x) (r x))) ((PFRLogM.pair (l M) (r M))) = C μ (l x) (l M) + C μ (r x) (r M) := by
    rw [h₁,h₂]
    exact C_prod _ _ x x M M
  have h := a.split μ (l x) (r x) (l M) (r M) hi
  have h₃ : C μ (l x + r x) ((PFRLogM.pair (l M) (r M))) =
      C (law X Y) T F + 2*Ho X Y - 2*Mm X Y - 4*meanH X Y := mixed_C ht X Y
  have hp := (abs_le.mp (P_cond a.adm μ (l x) (l M))).2
  have hq := (abs_le.mp (P_cond a.adm μ (r x) (r M))).2
  have hx : μ.map (l x) = Y := (map_left _ _ x).trans (row_x X Y)
  have hy : μ.map (r x) = X := (map_right _ _ x).trans (row_x Y X)
  unfold E at hp hq
  rw [hx,h₁,mix_row_C] at hp
  rw [hy,h₂,mix_row_C] at hq
  rw [h₃,h₁,h₂,mix_row_C,mix_row_C] at h
  unfold Mm meanH rate at h ⊢
  linarith only [h,hp,hq]

theorem mixed_plus (a : Extremal τ rate X Y) :
    D X Y + (1-rate)*Mp X Y ≤ E (law X Y) W - meanH X Y := by
  have h := a.test (Y.conv (X.conv X)) (X.conv (Y.conv Y))
  rw [(row_sums X Y).1,row_A,row_A,conv_swap X (X.conv X) Y]
  unfold D at h
  rw [conv_swap Y (X.conv X) X,Dist.conv_comm Y X] at h
  unfold D rate Mp meanH
  unfold rate at h
  linarith only [h,(abs_le.mp (cost_conv a.adm Y (X.conv X))).2,
    (abs_le.mp (cost_conv a.adm X (Y.conv Y))).2]

end
end PFRLogM.Ternary

/- PFRLogM.Ternary -/
namespace PFRLogM
noncomputable section
open scoped Pointwise
universe u

variable {G : Type u} [AddCommGroup G] [Fintype G]

namespace Ternary

set_option maxHeartbeats 2000000 in
/-- Exact elimination in unscaled entropy units. All coefficients are rational. -/
theorem certificate (h k a d u v w z t z' t' kp km mp mm : ℝ)
    (budget : w+z'+t' ≤ 3*(h+k))
    (ez : 0 ≤ z'-z) (_et : 0 ≤ t'-t)
    (d₁ : k-rate*(u-h) ≤ w-u)
    (d₂ : k-rate*(a+d-2*h) ≤ z-(v-u))
    (d₃ : k-rate*(v-2*h) ≤ t-(3*h-v))
    (step₁ : transition k z' (2*u-w-(z'-z)) (z'-z)
      (2*u-w-(z'-z)-h+2*k) (a+d-2*h+z'-(v-u)))
    (step₂ : transition k t' (2*(v-u)-z-(t'-t)) (t'-t)
      (a+d-2*h+(v-u)-(2*(v-u)-z-(t'-t))) (h+2*k-t'))
    (hp : k+(1-rate)*(a-h) ≤ kp)
    (hm : k+(1-rate)*(d-h) ≤ km)
    (hs : kp+km ≤ 4*k)
    (hp' : kp+(a-h) ≤ 2*mp)
    (hm' : km+(d-h) ≤ 2*mm)
    (h₁ : k+(1-rate)*mp ≤ w-h)
    (h₂ : k+(1-rate)*mm ≤ t+2*v-5*h)
    (hd : k ≤ d-h) : k ≤ 0 := by
  unfold transition at step₁ step₂
  unfold rate at d₁ d₂ d₃ step₁ step₂ hp hm h₁ h₂
  linarith only [budget,ez,d₁,d₂,d₃,add_le_add step₁ step₂,hp,hm,hs,hp',hm',h₁,h₂,hd]

theorem extremal_zero (ht : HasTorsion 3 G) {τ : Dist G → ℝ} {X Y : Dist G}
    (a : Extremal τ rate X Y) : D X Y = 0 := by
  obtain ⟨he,hf,h₁,h₂⟩ := ternary_transitions ht a
  obtain ⟨d₁,d₂,d₃⟩ := three_tests ht a
  have hb := sum_budget ht X Y
  rw [show H (X.conv Y) = meanH X Y + D X Y by unfold meanH D; ring] at hb
  exact le_antisymm (certificate (meanH X Y) (D X Y) (H2 X Y) (Hd X Y) (H3 X Y) (Ho X Y)
    _ _ _ _ _ _ _ _ _ hb he hf d₁ d₂ d₃ h₁ h₂ (Kp_lower a) (Km_lower a) (K_joint X Y)
    (Mp_sub X Y) (Mm_sub X Y) (mixed_plus a) (mixed_minus ht a) (d_lower a)) (D_nonneg X Y)

end Ternary

theorem ternary_binary (ht : HasTorsion 3 G) : BinaryBound G (747/50) := by
  refine binary_of_extremal (by norm_num) (fun τ X Y h => ?_)
  rw [show ((747/50 : ℝ)⁻¹) = Ternary.rate by unfold Ternary.rate; norm_num] at h
  exact Ternary.extremal_zero ht h

theorem ternary_upper :
    ValidDiagBound.{u} 3 (747/50) ∧ ValidSumBound.{u} 3 (747/50) :=
  BinaryBound.both (by norm_num) (fun _ _ _ ht => ternary_binary ht)

theorem ternary_cover {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (ht : HasTorsion 3 G) {A : Finset G} (hA : A.Nonempty) {K : ℝ}
    (hd : ((A+A).card : ℝ) ≤ K * A.card ∨ ((A-A).card : ℝ) ≤ K * A.card) :
    ∃ (S : AddSubgroup G) (X : Finset G), (Dist.subgroupFinset S).card ≤ A.card ∧
      (X.card : ℝ) ≤ 3 * K ^ (797/50:ℝ) ∧ ∀ a ∈ A, ∃ x ∈ X, a-x ∈ S := by
  have h := cover_both (by decide : 2 ≤ 3) ht ternary_upper hA hd
  have he : maxPrimeFactor 3 = 3 := by simpa using maxPrimeFactor_prime_pow (a := 1) Nat.prime_three le_rfl
  rw [he,show (1+747/50 : ℝ) = 797/50 by norm_num] at h
  exact_mod_cast h

theorem f3_cover {n : ℕ} {A : Finset (Fin n → ZMod 3)} (hA : A.Nonempty) {K : ℝ}
    (hd : ((A+A).card : ℝ) ≤ K * A.card ∨ ((A-A).card : ℝ) ≤ K * A.card) :
    ∃ (S : AddSubgroup (Fin n → ZMod 3)) (X : Finset (Fin n → ZMod 3)),
      (Dist.subgroupFinset S).card ≤ A.card ∧
      (X.card : ℝ) ≤ 3 * K ^ (797/50:ℝ) ∧ ∀ a ∈ A, ∃ x ∈ X, a-x ∈ S := by
  apply ternary_cover _ hA hd
  apply hasTorsion_pi
  intro g
  rw [nsmul_eq_mul, ZMod.natCast_self,zero_mul]

end
end PFRLogM

/- PFRLogM.KL -/
namespace PFRLogM
noncomputable section

def klCost {G : Type*} [AddCommGroup G] [Fintype G] (P Z : Dist G) : ℝ :=
  sInf { r : ℝ | ∃ T : Dist G, AbsCont Z (P.conv T) ∧ r = DKL Z (P.conv T) }

def klPenalty {G : Type*} [AddCommGroup G] [Fintype G] (P Z : Dist G) : ℝ :=
  klCost P Z + (1/2)*(H Z - H P)

theorem klCost_set {G : Type*} [AddCommGroup G] [Fintype G] (P Z : Dist G) :
    let S := {r : ℝ | ∃ T : Dist G, AbsCont Z (P.conv T) ∧ r = DKL Z (P.conv T)}
    S.Nonempty ∧ BddBelow S := by
  intro S
  obtain ⟨x,hx⟩ := P.exists_pos
  have hc : AbsCont Z (P.conv (Z.translate (-x))) := by
    intro y hy
    rw [Dist.conv_p]
    apply lt_of_lt_of_le _ (Finset.single_le_sum (f := fun t => P.p t * (Z.translate (-x)).p (y-t))
      (fun t _ => mul_nonneg (P.nonneg _) ((Z.translate (-x)).nonneg _)) (Finset.mem_univ x))
    rw [Dist.translate_p,sub_neg_eq_add,sub_add_cancel]
    exact mul_pos hx hy
  exact ⟨⟨_,_,hc,rfl⟩,0,fun r ⟨_,h,hr⟩ => hr ▸ DKL_nonneg h⟩

theorem klPenalty_self {G : Type*} [AddCommGroup G] [Fintype G] (P : Dist G) :
    klPenalty P P = 0 := by
  obtain ⟨hne,hbdd⟩ := klCost_set P P
  have he : klCost P P = 0 := by
    refine le_antisymm (csInf_le hbdd ⟨Dist.dirac 0,?_,?_⟩)
      (le_csInf hne fun r ⟨_,h,hr⟩ => hr ▸ DKL_nonneg h)
    · rw [conv_zero]; exact fun _ h => h
    · rw [conv_zero,DKL_self]
  simp [klPenalty,he]

theorem klPenalty_twoSidedAdmissible {G : Type*} [AddCommGroup G] [Fintype G]
    (P : Dist G) : TwoSidedAdmissible (klPenalty P) where
  trans_inv := fun Z g => by
    have hminus : klCost P (Z.translate g) = klCost P Z := by
      have hset : { r : ℝ | ∃ T : Dist G, AbsCont (Z.translate g) (P.conv T) ∧
            r = DKL (Z.translate g) (P.conv T) } =
          { r : ℝ | ∃ T : Dist G, AbsCont Z (P.conv T) ∧
            r = DKL Z (P.conv T) } := by
        ext r
        constructor
        · rintro ⟨T, hT, rfl⟩
          refine ⟨T.translate (-g), ?_, ?_⟩
          · intro x hx
            have h1 : 0 < (Z.translate g).p (x + g) := by simpa [Dist.translate_p] using hx
            have h2 := hT (x + g) h1
            rwa [Dist.conv_translate_right, Dist.translate_p, sub_neg_eq_add]
          · unfold DKL
            rw [Dist.conv_translate_right]
            refine (Equiv.sum_comp (Equiv.addRight g)
              (fun x => (Z.translate g).p x * Real.logb 2 ((Z.translate g).p x /
                (P.conv T).p x))).symm.trans ?_
            refine Finset.sum_congr rfl (fun x _ => ?_)
            simp [Dist.translate_p]
        · rintro ⟨T, hT, rfl⟩
          refine ⟨T.translate g, ?_, ?_⟩
          · intro x hx
            rw [Dist.translate_p] at hx
            rw [Dist.conv_translate_right, Dist.translate_p]
            exact hT (x - g) hx
          · unfold DKL
            rw [Dist.conv_translate_right]
            refine (Equiv.sum_comp (Equiv.addRight g)
              (fun x => (Z.translate g).p x * Real.logb 2 ((Z.translate g).p x /
                ((P.conv T).translate g).p x))).symm.trans ?_ |>.symm
            refine Finset.sum_congr rfl (fun x _ => ?_)
            simp [Dist.translate_p]
      unfold klCost
      rw [hset]
    unfold klPenalty
    rw [hminus, H_translate]
  cond_bound := fun {ι} _ μ => by
    -- Suffices to show 0 ≤ condPenalty (klCost) μ - klCost μ.fst ≤ I_mut μ
    have hdiff : condPenalty (klPenalty P) μ - klPenalty P μ.fst =
        (condPenalty (klCost P) μ - klCost P μ.fst) - (1 / 2) * I_mut μ := by
      unfold condPenalty klPenalty
      simp_rw [mul_add, Finset.sum_add_distrib]
      have hHsum : ∑ d : ι, μ.snd.p d * ((1 / 2) * (H (μ.condFst d) - H P)) =
          (1 / 2) * (H_cond μ - H P) := by
        unfold H_cond
        simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl (fun d _ => by ring)
        · rw [← Finset.sum_mul, μ.snd.sum_eq_one, one_mul]
      rw [hHsum, I_mut_eq_sub_cond]
      ring
    -- Lower bound: klCost μ.fst ≤ condPenalty (klCost) μ
    have hlo : klCost P μ.fst ≤ condPenalty (klCost P) μ := by
      refine le_of_forall_pos_le_add (fun ε hε => ?_)
      have hchoose : ∀ d : ι, ∃ T : Dist G, AbsCont (μ.condFst d) (P.conv T) ∧
          DKL (μ.condFst d) (P.conv T) < klCost P (μ.condFst d) + ε := by
        intro d
        have ⟨hne, _⟩ := klCost_set P (μ.condFst d)
        obtain ⟨r, ⟨T, hT, rfl⟩, hr⟩ := Real.lt_sInf_add_pos hne hε
        exact ⟨T, hT, hr⟩
      choose T hTac hTle using hchoose
      let Tmix : Dist G := Dist.mix μ.snd T
      have hmix_conv : P.conv Tmix =
          Dist.mix μ.snd (fun d => P.conv (T d)) :=
        Dist.conv_mix_right _ _ _
      have hfst_mix : μ.fst = Dist.mix μ.snd (fun d => μ.condFst d) := by
        apply PFRLogM.Dist.ext; rintro g; exact (μ.sum_condFst_p g).symm
      have ⟨hac_mix, hkl_mix⟩ := DKL_mix_le μ.snd (fun d => μ.condFst d)
        (fun d => P.conv (T d)) (fun d _ => hTac d)
      rw [← hfst_mix, ← hmix_conv] at hac_mix hkl_mix
      have ⟨_, hbdd⟩ := klCost_set P μ.fst
      have h1 : klCost P μ.fst ≤ DKL μ.fst (P.conv Tmix) :=
        csInf_le hbdd ⟨Tmix, hac_mix, rfl⟩
      have h2 : ∑ d : ι, μ.snd.p d * DKL (μ.condFst d) (P.conv (T d)) ≤
          condPenalty (klCost P) μ + ε := by
        calc ∑ d : ι, μ.snd.p d * DKL (μ.condFst d) (P.conv (T d))
            ≤ ∑ d : ι, μ.snd.p d * (klCost P (μ.condFst d) + ε) :=
              Finset.sum_le_sum (fun d _ => mul_le_mul_of_nonneg_left (hTle d).le (μ.snd.nonneg d))
          _ = condPenalty (klCost P) μ + ε := by
              unfold condPenalty
              simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, μ.snd.sum_eq_one, one_mul]
      linarith
    -- Upper bound: condPenalty (klCost) μ ≤ klCost μ.fst + I_mut μ
    have hhi : condPenalty (klCost P) μ ≤ klCost P μ.fst + I_mut μ := by
      have ⟨hne, _⟩ := klCost_set P μ.fst
      have hle : condPenalty (klCost P) μ - I_mut μ ≤ klCost P μ.fst := by
        refine le_csInf hne (fun r ⟨T, hTac, hr⟩ => ?_)
        rw [hr]
        have ⟨hac_d, hident⟩ := DKL_cond_sub_eq_I_mut μ (P.conv T) hTac
        have hsum_le : condPenalty (klCost P) μ ≤
            ∑ d : ι, μ.snd.p d * DKL (μ.condFst d) (P.conv T) := by
          unfold condPenalty
          refine Finset.sum_le_sum (fun d _ => ?_)
          by_cases hd : 0 < μ.snd.p d
          · have ⟨_, hbdd_d⟩ := klCost_set P (μ.condFst d)
            exact mul_le_mul_of_nonneg_left (csInf_le hbdd_d ⟨T, hac_d d hd, rfl⟩) hd.le
          · have hd0 : μ.snd.p d = 0 := le_antisymm (not_lt.mp hd) (μ.snd.nonneg d)
            simp [hd0]
        linarith
      linarith
    rw [hdiff, abs_le]
    constructor <;> linarith

theorem klPenalty_uniform {G : Type*} [AddCommGroup G] [Fintype G]
    (A : Finset G) (hA : A.Nonempty) (S : AddSubgroup G) :
    2 * klPenalty (Dist.uniform A hA) (Dist.uniformSubgroup S) =
      Real.logb 2 ((A.card : ℝ) * (Dist.subgroupFinset S).card / (maxCosetInter A S : ℝ)^2) := by
  unfold klPenalty
  rw [H_uniform]
  exact tauA_uniformSubgroup A hA S

theorem ternary_KL {G : Type*} [AddCommGroup G] [Fintype G]
    (ht : HasTorsion 3 G) (P : Dist G) :
    ∃ S : AddSubgroup G, 2 * klPenalty P (Dist.uniformSubgroup S) ≤ (747/50)*ruzsaDist P P ∧
      2 * klPenalty P (Dist.uniformSubgroup S) ≤ (747/50)*ruzsaDist P P.neg := by
  obtain ⟨hd,hs⟩ := ternary_upper
  obtain ⟨S,hS⟩ := hd.2 G ht (klPenalty P) (klPenalty_twoSidedAdmissible P) P
  obtain ⟨T,hT⟩ := hs.2 G ht (klPenalty P) (klPenalty_twoSidedAdmissible P) P
  rw [klPenalty_self,mul_zero,zero_add] at hS hT
  rcases le_total (klPenalty P (Dist.uniformSubgroup S)) (klPenalty P (Dist.uniformSubgroup T)) with h|h
  · exact ⟨S,hS,by linarith⟩
  · exact ⟨T,by linarith,hT⟩

end
end PFRLogM

/- PFRLogM.Constants -/
/-!
The constants are infima over universal bounds. For each fixed finite input
there are finitely many candidate subgroups. Minimizing over them before passing
to the infimum proves that each coefficient is itself valid.
-/

namespace PFRLogM
noncomputable section

def B (m : ℕ) := sInf {b : ℝ | ValidDiagBound.{0} m b}
def Bplus (m : ℕ) := sInf {b : ℝ | ValidSumBound.{0} m b}

def ValidKLBound (m : ℕ) (b : ℝ) : Prop :=
  0 ≤ b ∧ ∀ (G : Type) [AddCommGroup G] [Fintype G], HasTorsion m G → ∀ P : Dist G,
    ∃ S : AddSubgroup G, 2 * klPenalty P (Dist.uniformSubgroup S) ≤
      b * min (ruzsaDist P P) (ruzsaDist P P.neg)

def cKL (m : ℕ) := sInf {b : ℝ | ValidKLBound m b}

theorem inf_subgroup {G : Type} [AddCommGroup G] [Fintype G]
    (F : AddSubgroup G → ℝ) {s : Set ℝ} (hs : s.Nonempty)
    {p d : ℝ} (hd : 0 ≤ d) (h : ∀ b ∈ s, ∃ S, F S ≤ p + b*d) :
    ∃ S, F S ≤ p + sInf s*d := by
  classical
  have : Finite (AddSubgroup G) :=
    Finite.of_injective (fun H : AddSubgroup G => (H : Set G)) SetLike.coe_injective
  let _ := Fintype.ofFinite (AddSubgroup G)
  obtain ⟨S,_,hS⟩ := Finset.exists_min_image Finset.univ F ⟨⊥,Finset.mem_univ _⟩
  have hh (b : ℝ) (hb : b ∈ s) : F S ≤ p + b*d := by
    obtain ⟨T,hT⟩ := h b hb
    exact (hS T (Finset.mem_univ _)).trans hT
  refine ⟨S,?_⟩
  rcases hd.eq_or_lt with he|he
  · obtain ⟨b,hb⟩ := hs
    simpa [← he] using hh b hb
  · rw [← sub_le_iff_le_add',← div_le_iff₀ he]
    exact le_csInf hs (fun b hb => (div_le_iff₀ he).mpr (sub_le_iff_le_add'.mpr (hh b hb)))

variable {m : ℕ}

theorem least_B (hm : 2 ≤ m) : IsLeast {b | ValidDiagBound.{0} m b} (B m) := by
  have h : {b | ValidDiagBound.{0} m b}.Nonempty := ⟨_,(log_upper hm).1⟩
  have hl : ∀ b ∈ {b | ValidDiagBound.{0} m b}, 0 ≤ b := fun _ h => h.1
  refine ⟨⟨le_csInf h hl,?_⟩,fun b hb => csInf_le ⟨0,fun _ => hl _⟩ hb⟩
  intro G _ _ ht τ hτ X
  exact inf_subgroup (fun S => 2 * τ (Dist.uniformSubgroup S)) h (ruzsaDist_nonneg _ _)
    (fun _ hb => hb.2 G ht τ hτ X)

theorem least_Bplus (hm : 2 ≤ m) : IsLeast {b | ValidSumBound.{0} m b} (Bplus m) := by
  have h : {b | ValidSumBound.{0} m b}.Nonempty := ⟨_,(log_upper hm).2⟩
  have hl : ∀ b ∈ {b | ValidSumBound.{0} m b}, 0 ≤ b := fun _ h => h.1
  refine ⟨⟨le_csInf h hl,?_⟩,fun b hb => csInf_le ⟨0,fun _ => hl _⟩ hb⟩
  intro G _ _ ht τ hτ X
  exact inf_subgroup (fun S => 2 * τ (Dist.uniformSubgroup S)) h (ruzsaDist_nonneg _ _)
    (fun _ hb => hb.2 G ht τ hτ X)

theorem validKL_of_both {b : ℝ} (h : ValidDiagBound.{0} m b ∧ ValidSumBound.{0} m b) :
    ValidKLBound m b := by
  refine ⟨h.1.1,?_⟩
  intro G _ _ ht P
  rcases le_total (ruzsaDist P P) (ruzsaDist P P.neg) with hd|hd
  · rw [min_eq_left hd]
    simpa only [klPenalty_self,mul_zero,zero_add] using
      h.1.2 G ht (klPenalty P) (klPenalty_twoSidedAdmissible P) P
  · rw [min_eq_right hd]
    simpa only [klPenalty_self,mul_zero,zero_add] using
      h.2.2 G ht (klPenalty P) (klPenalty_twoSidedAdmissible P) P

theorem least_cKL (hm : 2 ≤ m) : IsLeast {b | ValidKLBound m b} (cKL m) := by
  have h : {b | ValidKLBound m b}.Nonempty := ⟨_,validKL_of_both (log_upper hm)⟩
  have hl : ∀ b ∈ {b | ValidKLBound m b}, 0 ≤ b := fun _ h => h.1
  refine ⟨⟨le_csInf h hl,?_⟩,fun b hb => csInf_le ⟨0,fun _ => hl _⟩ hb⟩
  intro G _ _ ht P
  have hd := le_min (ruzsaDist_nonneg P P) (ruzsaDist_nonneg P P.neg)
  simpa only [zero_add,cKL] using inf_subgroup (fun S => 2 * klPenalty P (Dist.uniformSubgroup S))
    h (p := 0) hd (fun b hb => by rw [zero_add]; exact hb.2 G ht P)

theorem log_constants (hm : 2 ≤ m) :
    (Real.logb 2 (Nat.sqrt m) ≤ B m ∧ B m ≤ 188 * (Nat.clog 2 m : ℝ) - 73) ∧
    (Real.logb 2 (Nat.sqrt m) ≤ Bplus m ∧ Bplus m ≤ 188 * (Nat.clog 2 m : ℝ) - 73) :=
  ⟨⟨universal_lower_bound m hm _ (Or.inl (least_B hm).1), (least_B hm).2 (log_upper hm).1⟩,
   ⟨universal_lower_bound m hm _ (Or.inr (least_Bplus hm).1), (least_Bplus hm).2 (log_upper hm).2⟩⟩

theorem ternary_constants : B 3 ≤ 747/50 ∧ Bplus 3 ≤ 747/50 ∧ cKL 3 ≤ 747/50 :=
  ⟨(least_B (by decide : 2 ≤ 3)).2 ternary_upper.1,
    (least_Bplus (by decide : 2 ≤ 3)).2 ternary_upper.2,
    (least_cKL (by decide : 2 ≤ 3)).2 (validKL_of_both ternary_upper)⟩

end
end PFRLogM

/- PFRLogM.Ambient -/
namespace PFRLogM
open scoped Pointwise

variable {G : Type} [AddCommGroup G] [DecidableEq G] {m : ℕ}

theorem ValidDiagBound.mono.{u} {m : ℕ} {B B' : ℝ} (hB : ValidDiagBound.{u} m B) (hle : B ≤ B') :
    ValidDiagBound.{u} m B' := by
  refine ⟨hB.1.trans hle, fun G _ _ htor τ hτ X => ?_⟩
  obtain ⟨H, hH⟩ := hB.2 G htor τ hτ X
  refine ⟨H, hH.trans ?_⟩
  have hd := ruzsaDist_nonneg X X
  nlinarith

theorem ValidSumBound.mono.{u} {m : ℕ} {B B' : ℝ} (hB : ValidSumBound.{u} m B) (hle : B ≤ B') :
    ValidSumBound.{u} m B' := by
  refine ⟨hB.1.trans hle, fun G _ _ htor τ hτ X => ?_⟩
  obtain ⟨H, hH⟩ := hB.2 G htor τ hτ X
  refine ⟨H, hH.trans ?_⟩
  have hd := ruzsaDist_nonneg X X.neg
  nlinarith

theorem cover_at_coefficient (hm : 2 ≤ m) (ht : HasTorsion m G) {b : ℝ}
    {A : Finset G} (hA : A.Nonempty) {K : ℝ}
    (hd : (Bplus m ≤ b ∧ ((A+A).card : ℝ) ≤ K * A.card) ∨
      (B m ≤ b ∧ ((A-A).card : ℝ) ≤ K * A.card)) :
    ∃ (S : AddSubgroup G) (X : Finset G), Finite S ∧ Nat.card S ≤ A.card ∧
      (X.card : ℝ) ≤ (maxPrimeFactor m : ℝ) * K ^ (1+b) ∧ ∀ a ∈ A, ∃ x ∈ X, a-x ∈ S := by
  classical
  let U := AddSubgroup.closure (A : Set G)
  have htU := hasTorsion_subgroup ht U
  have hf : Finite U := AddCommGroup.finite_of_fg_isAddTorsion U (fun x =>
    isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨m,by omega,htU x⟩)
  let _ := Fintype.ofFinite U
  let B : Finset U := Finset.univ.filter (fun x => x.val ∈ A)
  have he : B.image U.subtype = A := by
    ext x
    constructor
    · intro hx
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
      exact (Finset.mem_filter.mp ha).2
    · intro hx
      exact Finset.mem_image.mpr ⟨⟨x,AddSubgroup.subset_closure hx⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩,rfl⟩
  have hi : Function.Injective U.subtype := fun _ _ h => Subtype.ext h
  have hc : B.card = A.card := by rw [← he, Finset.card_image_of_injective B hi]
  have hB : B.Nonempty := Finset.card_pos.mp (hc.trans_gt (Finset.card_pos.mpr hA))
  have hdB : (ValidSumBound.{0} m b ∧ ((B+B).card : ℝ) ≤ K * B.card) ∨
      (ValidDiagBound.{0} m b ∧ ((B-B).card : ℝ) ≤ K * B.card) := by
    rw [hc]
    rcases hd with ⟨hb,hd⟩|⟨hb,hd⟩
    · left
      refine ⟨ValidSumBound.mono (least_Bplus hm).1 hb,?_⟩
      rwa [← Finset.card_image_of_injective (B+B) hi,Finset.image_add,he]
    · right
      refine ⟨ValidDiagBound.mono (least_B hm).1 hb,?_⟩
      have hh : (B-B).image U.subtype = A-A := by
        ext t
        rw [← he]
        simp only [Finset.mem_sub,Finset.mem_image]
        constructor
        · rintro ⟨_,⟨a,ha,b,hb,rfl⟩,rfl⟩
          exact ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,(map_sub U.subtype a b).symm⟩
        · rintro ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,rfl⟩
          exact ⟨_,⟨a,ha,b,hb,rfl⟩,map_sub U.subtype a b⟩
      rwa [← Finset.card_image_of_injective (B-B) hi,hh]
  obtain ⟨S,X,hS,hX,hcov⟩ := cover_from_sign hm htU hB hdB
  refine ⟨S.map U.subtype,X.image U.subtype,
    Finite.of_equiv S (S.equivMapOfInjective U.subtype hi).toEquiv,?_,?_,?_⟩
  · rw [AddSubgroup.card_map_of_injective hi,Nat.card_eq_fintype_card,← Dist.subgroupFinset_card,← hc]
    exact hS
  · rwa [Finset.card_image_of_injective _ hi]
  · intro a ha
    rw [← he] at ha
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨x,hx,hvx⟩ := hcov v hv
    exact ⟨_,Finset.mem_image_of_mem _ hx,AddSubgroup.mem_map.mpr ⟨_,hvx,map_sub U.subtype v x⟩⟩

theorem finite_cover (hm : 2 ≤ m) (ht : HasTorsion m G) {b : ℝ}
    (h : ValidDiagBound.{0} m b ∧ ValidSumBound.{0} m b)
    {A : Finset G} (hA : A.Nonempty) {K : ℝ}
    (hd : ((A+A).card : ℝ) ≤ K * A.card ∨ ((A-A).card : ℝ) ≤ K * A.card) :
    ∃ (S : AddSubgroup G) (X : Finset G), Finite S ∧ Nat.card S ≤ A.card ∧
      (X.card : ℝ) ≤ (maxPrimeFactor m : ℝ) * K ^ (1+b) ∧ ∀ a ∈ A, ∃ x ∈ X, a-x ∈ S := by
  exact cover_at_coefficient hm ht hA (hd.imp (And.intro ((least_Bplus hm).2 h.2))
    (And.intro ((least_B hm).2 h.1)))

theorem log_cover_ambient (hm : 2 ≤ m) (ht : HasTorsion m G)
    {A : Finset G} (hA : A.Nonempty) {K : ℝ}
    (hd : ((A+A).card : ℝ) ≤ K * A.card ∨ ((A-A).card : ℝ) ≤ K * A.card) :
    ∃ (S : AddSubgroup G) (X : Finset G), Finite S ∧ Nat.card S ≤ A.card ∧
      (X.card : ℝ) ≤ (maxPrimeFactor m : ℝ) * K ^ (188*(Nat.clog 2 m:ℝ)-72) ∧
      ∀ a ∈ A, ∃ x ∈ X, a-x ∈ S := by
  rw [show 188*(Nat.clog 2 m:ℝ)-72 = 1 + logCoeff m by unfold logCoeff; ring]
  exact finite_cover hm ht (log_upper hm) hA hd

theorem ternary_cover_ambient (ht : HasTorsion 3 G)
    {A : Finset G} (hA : A.Nonempty) {K : ℝ}
    (hd : ((A+A).card : ℝ) ≤ K * A.card ∨ ((A-A).card : ℝ) ≤ K * A.card) :
    ∃ (S : AddSubgroup G) (X : Finset G), Finite S ∧ Nat.card S ≤ A.card ∧
      (X.card : ℝ) ≤ 3 * K ^ (797/50 : ℝ) ∧ ∀ a ∈ A, ∃ x ∈ X, a-x ∈ S := by
  have h := finite_cover (by decide : 2 ≤ 3) ht ternary_upper hA hd
  have he : maxPrimeFactor 3 = 3 := by simpa using maxPrimeFactor_prime_pow (a := 1) Nat.prime_three le_rfl
  rw [he,show (1+747/50 : ℝ) = 797/50 by norm_num] at h
  exact_mod_cast h

end PFRLogM
