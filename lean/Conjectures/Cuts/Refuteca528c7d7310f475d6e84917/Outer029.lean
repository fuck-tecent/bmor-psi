import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.Outer014
import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.Outer020
import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.Outer021
import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.Outer023
import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.Outer028

/-
Adapted from famininoo/singmaster-lean (commit d645e6b0d695ce6121d4e5594a84c00d60c6ecdd),
Apache-2.0. Also carries upstream adaptations from openai/math (d8a83e95, Apache-2.0)
and razeghi71/SingmasterBounds (6bbbb938, Copyright 2026 Mohammad Razeghi, Apache-2.0).
Changes: packed and adapted for v4.36.0 and static guard compliance.
-/

section Src264

noncomputable section
namespace Singmaster.Cuts
open scoped Classical Matrix Kronecker
open Matrix MvPolynomial OAI.NumberTheory.Transcendence.MatrixApprox
open Singmaster.Graph (wired)

open Singmaster.Transport OAI.NumberTheory.ABC.Transport
open Real (exp)

variable {σ K I T D V B J A R O C : Type} [Field K]
variable [Fintype D] [Fintype B] [Fintype V]

def target (L : T → I → D → Matrix V B K) (W : T → I → Matrix D D K) : Gates K I T D V B :=
  fun t i => .of fun u x => W t i u.1 x.1 * L t i u.1 u.2 x.2

theorem common_rank {X Y : Type} [Fintype Y] (f : T → Matrix X Y K)
    (U : Submodule K (Y → K)) {r : ℝ} (h : (Module.finrank K ((Y → K) ⧸ U):ℝ) ≤ r)
    (hf : ∀ t, U ≤ LinearMap.ker (f t).mulVecLin) :
    LowRank r (Matrix.of fun (v : T × X) y => f v.1 v.2 y) := by
  let M := Matrix.of fun (v : T × X) y => f v.1 v.2 y
  have hu : U ≤ LinearMap.ker M.mulVecLin := by
    intro z hz
    rw [LinearMap.mem_ker]
    funext v
    exact congrFun (LinearMap.mem_ker.mp (hf v.1 hz)) v.2
  have hs := Submodule.finrank_mono hu
  have he := Submodule.finrank_quotient_add_finrank U
  have hn := M.mulVecLin.finrank_range_add_finrank_ker
  apply le_trans _ h
  change (Module.finrank K M.mulVecLin.range:ℝ) ≤ _
  exact Nat.cast_le.mpr (by omega)

omit [Fintype V] in
theorem parts {F : I → D → Matrix V B K} {G : T → I → D → Matrix V B K}
    {W : T → I → Matrix D D K} {r s : ℝ}
    (h : ∀ i, SplitLeak r s (F i) (fun t => G t i) (fun t => W t i)) :
    ∃ L : Fin 3 → Gates K I T D V B, L 0 = target G W ∧
      (∀ t i, gate F W t i = ∑ j, L j t i) ∧
      (∀ i, LowRank r (Board.whole (L 1) i)) ∧
      ∀ t i, LowRank s (L 2 t i) := by
  unfold SplitLeak at h
  choose U hU hP using h
  choose A M ha hk hm using hP
  let L : Fin 3 → Gates K I T D V B :=
    ![target G W, fun t i => A i t, fun t i => M i t]
  refine ⟨L,rfl,?_,fun i => common_rank (A i) (U i) (hU i) (hk i),fun t i => hm i t⟩
  intro t i
  rw [Fin.sum_univ_three]
  change _ = target G W t i + A i t + M i t
  rw [add_assoc,←ha]
  ext y x
  simp only [gate,target,discrepancy,Matrix.of_apply,Matrix.add_apply]
  ring

variable [Fintype I] [DecidableEq I] [Fintype R]

def pattern (L : Fin 3 → Gates K I T D V B) (u : I → Fin 3) : Gates K I T D V B :=
  fun t i => L (u i) t i

def hits (u : I → Fin 3) (j : Fin 3) : ℕ := (Finset.univ.filter (fun i => u i = j)).card
def misses (u : I → Fin 3) := Finset.univ.filter fun i => u i ≠ 0

omit [DecidableEq I] in
theorem miss_le (u : I → Fin 3) : (misses u).card ≤ hits u 1 + hits u 2 := by
  unfold misses hits
  have he : (Finset.univ.filter fun i => u i ≠ 0) =
      Finset.univ.filter fun i => u i = 1 ∨ u i = 2 := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ,true_and]
    omega
  rw [he,Finset.filter_or]
  exact Finset.card_union_le _ _

def value (r l : ℝ) (u : I → Fin 3) (c : Fin 3) (i : I) : ℝ :=
  r * (if u i = c then exp (-l) else 1)

omit [DecidableEq I] in
theorem total_value (r l : ℝ) (u : I → Fin 3) (c : Fin 3) :
    (∏ i, value r l u c i) = r^(Fintype.card I) * exp (-(hits u c:ℝ)*l) := by
  unfold value
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
    ← Finset.prod_filter (fun i => u i = c) (fun _ => exp (-l)),Finset.prod_const,
    ← Real.exp_nat_mul]
  unfold hits
  ring_nf

namespace Board

variable (P : Board σ K I T D V B J A R O C)

def Kills (β : ℝ) (G : Gates K I T D V B) : Prop :=
  ∀ c t h, P.route c = some (t,h) → ∀ (y : I → D) (w : I → D × B)
    (S : Finset I), (S.card:ℝ) ≤ β*Fintype.card I →
    ∀ v : I → V → K, (∀ i ∉ S, v i = block G t y w i) →
      ∀ h' ≤ h, P.read (P.dst ∘ y) *ᵥ wired v (fun r => jet (P.z t) h' (P.last r)) = 0

omit [Fintype D] [Fintype B] in
theorem Kills.zero {P : Board σ K I T D V B J A R O C}
    {β : ℝ} {L : Fin 3 → Gates K I T D V B} (h : P.Kills β (L 0))
    {u : I → Fin 3} (hu : ((misses u).card:ℝ) ≤ β*Fintype.card I) :
    P.plane (pattern L u) = 0 := by
  ext r x
  simp only [plane,Matrix.of_apply,Matrix.zero_apply]
  cases e : P.route r.1 with
  | none => rfl
  | some th =>
    obtain ⟨t,h'⟩ := th
    by_cases he : r.2.2.1 = P.dst ∘ r.2.1
    · simp only [he]
      have hb := h _ _ _ e r.2.1 x.1 _ hu (block (pattern L u) t r.2.1 x.1) ?_
      · exact congrFun (P.run_zero hb x.2.1 x.2.2 r.2.2.2.1) _
      intro i hi
      have hz : u i = 0 := by simpa [misses] using hi
      funext v
      simp only [block,pattern,hz]
    · simp [he]

variable [Fintype J] [Fintype T] [Finite A] [Finite O] [Finite C]

theorem Kills.plane_rank {P : Board σ K I T D V B J A R O C}
    {F : I → D → Matrix V B K} {G : T → I → D → Matrix V B K}
    {W : T → I → Matrix D D K} {l k β q : ℝ}
    (kill : P.Kills β (target G W))
    (h : ∀ i, SplitLeak (((Fintype.card (D × B):ℝ))*exp (-l)) (((Fintype.card (D × B):ℝ))*exp (-k)) (F i) (fun t => G t i) (fun t => W t i))
    {S H : Finset (Ord σ)} (hs : ∀ j, (P.front j).support ⊆ S) (hh : P.OrderBound H)
    (hl : 0 ≤ l) (hk : 0 ≤ k) (hq : 0 ≤ q)
    (h₁ : exp (-(β*Fintype.card I/2)*l) * S.card ≤ q)
    (h₂ : Fintype.card T*(exp (-(β*Fintype.card I/2)*k) * H.card) ≤ q) :
    LowRank ((3:ℝ)^Fintype.card I * (((Fintype.card (D × B):ℝ))^Fintype.card I * q)) (P.plane (gate F W)) := by
  obtain ⟨L,hL,hN,hc,hr⟩ := parts h
  have he (u : I → Fin 3) :
      LowRank (((Fintype.card (D × B):ℝ))^Fintype.card I*q) (P.plane (pattern L u)) := by
    by_cases hu : ((misses u).card:ℝ) ≤ β*Fintype.card I
    · rw [Kills.zero (hL.symm ▸ kill) hu]
      exact LowRank.zero.mono (by positivity)
    have hu' : β*Fintype.card I < (hits u 1:ℝ)+hits u 2 := by
      exact (not_le.mp hu).trans_le (by exact_mod_cast miss_le u)
    rcases le_total (β*Fintype.card I/2) (hits u 1) with hi|hi
    · have hi' : ∀ i, LowRank (value ((Fintype.card (D × B):ℝ)) l u 1 i) (whole (pattern L u) i) := by
        intro i
        by_cases e : u i = 1
        · have eq : whole (pattern L u) i = whole (L 1) i := by
            ext; simp only [whole,pattern,of_apply,e]
          rw [eq,value,ite_eq_left e]
          exact hc i
        rw [value,ite_eq_right e,mul_one]
        exact Nat.cast_le.mpr (rank_le_card_width _)
      refine (P.rank_all hs hi').mono ?_
      rw [total_value,mul_assoc]
      exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hi) hl))
        (Nat.cast_nonneg _)).trans h₁) (by positivity)
    · have hi' : ∀ t i, LowRank (value ((Fintype.card (D × B):ℝ)) k u 2 i) (pattern L u t i) := by
        intro t i
        by_cases e : u i = 2
        · rw [pattern,e,value,ite_eq_left e]
          exact hr t i
        rw [value,ite_eq_right e,mul_one]
        exact Nat.cast_le.mpr (rank_le_card_width _)
      refine (P.rank_each hh hi').mono ?_
      rw [total_value,mul_assoc (_^_),mul_left_comm (Fintype.card T:ℝ)]
      have hv : β*Fintype.card I/2 ≤ hits u 2 := by linarith
      refine mul_le_mul_of_nonneg_left (le_trans ?_ h₂) (by positivity)
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hv) hk))
        (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  rw [P.plane_sum hN]
  have ht := LowRank.sum he
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_fun,Fintype.card_fin,
    Nat.cast_pow,Nat.cast_ofNat] using! ht

end Board
end Singmaster.Cuts
end

end Src264

section Src265

noncomputable section
namespace Singmaster.Cuts
open scoped Classical Matrix Kronecker
open Matrix MvPolynomial OAI.NumberTheory.Transcendence.MatrixApprox
open Singmaster.Graph (wired)

open Graph (wired_mul)
variable {σ K I T D V B J A R O C : Type} [Field K]
variable [Fintype I] [DecidableEq I] [Fintype V] [Fintype R] [Fintype J]

def extend (M : Matrix ((I → B) × O) ((I → V) × R) K)
    (N : Matrix ((I → B) × O) ((I → V) × J) K) :
    Matrix ((I → B) × O) ((I → V) × (R ⊕ J)) K :=
  .of fun o x => Sum.elim (fun r => M o (x.1,r)) (fun j => -N o (x.1,j)) x.2

theorem extend_apply (M : Matrix ((I → B) × O) ((I → V) × R) K)
    (N : Matrix ((I → B) × O) ((I → V) × J) K)
    (u : I → V → K) (x : R ⊕ J → K) :
    extend M N *ᵥ wired u x =
      M *ᵥ wired u (x ∘ Sum.inl) - N *ᵥ wired u (x ∘ Sum.inr) := by
  funext o
  simp only [extend,mulVec,dotProduct,of_apply,Fintype.sum_prod_type,Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr,wired,Function.comp_apply,Pi.sub_apply,neg_mul,Finset.sum_add_distrib,
    Finset.sum_neg_distrib,sub_eq_add_neg]

namespace Board
variable (P : Board σ K I T D V B J A R O C)

def augment (π : Matrix B V K) (L : Matrix O J K) : Board σ K I T D V B J A (R ⊕ J) O C :=
  ⟨P.route,P.z,P.v,Sum.elim P.last P.v,P.dst,
    fun d => extend (P.read d) (piKronecker (fun _ : I => π) ⊗ₖ L)⟩

theorem augment_apply (π : Matrix B V K) (L : Matrix O J K)
    (u : I → V → K) (d : I → A) (x : R ⊕ J → K) :
    (P.augment π L).read d *ᵥ wired u x =
      P.read d *ᵥ wired u (x ∘ Sum.inl) -
        wired (fun i => π *ᵥ u i) (L *ᵥ (x ∘ Sum.inr)) := by
  simp only [augment,extend_apply,wired_mul]

theorem augment_run (π : Matrix B V K) (L : Matrix O J K) (t : T) (h : Ord σ)
    (d : I → A) (u : I → V → K) (j k l : J) :
    (P.augment π L).run t h d u j k l =
      P.run t h d u j k l - wired (fun i => π *ᵥ u i)
        (L *ᵥ fun m => jet (P.z t) h (P.v j * (P.v k * (P.v l * P.v m)))) := by
  rw [run,augment_apply]
  rfl

variable [Fintype B]

def Reads (β : ℝ) (G : T → I → D → Matrix V B K) (π : Matrix B V K) (L : Matrix O J K) : Prop :=
  ∀ c t h, P.route c = some (t,h) → ∀ (y : I → D) (a : Ord σ), a ≤ h →
    ∀ S : Finset I, (S.card:ℝ) ≤ β*Fintype.card I →
      ∀ u : I → V → K, (∀ i ∉ S, u i ∈ (G t i (y i)).mulVecLin.range) →
        P.read (P.dst ∘ y) *ᵥ wired u (fun r => jet (P.z t) a (P.last r)) =
          wired (fun i => π *ᵥ u i) (L *ᵥ fun j => jet (P.z t) a (P.v j))

theorem Reads.kills {P : Board σ K I T D V B J A R O C} {β : ℝ} {G : T → I → D → Matrix V B K}
    {π : Matrix B V K} {L : Matrix O J K} (h : P.Reads β G π L) (W : T → I → Matrix D D K) :
    (P.augment π L).Kills β (target G W) := by
  intro c t m he y w S hs u hu a ha
  rw [P.augment_apply,sub_eq_zero]
  apply h c t m he y a ha S hs u
  intro i hi
  rw [hu i hi]
  change W t i (y i) (w i).1 • (G t i (y i)).col (w i).2 ∈ _
  refine Submodule.smul_mem _ _ ?_
  refine ⟨Pi.single (w i).2 1,?_⟩
  change G t i (y i) *ᵥ _ = _
  rw [Matrix.mulVec_single_one]

end Board
end Singmaster.Cuts
end

end Src265

section Src266

noncomputable section
namespace Singmaster.Price
open NumberField OAI.NumberTheory.Transcendence Arith Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ABC Cost
open Filter

open Real
open scoped Classical

abbrev Sheet (C α D E δ J P : Type) :=
  C × (α × D × E × δ) × (J × J × J × P)

abbrev Bare (C B D E δ J O : Type) :=
  C × (B × D × E × δ) × (J × J × J × (B × O))

def sheetL (C α D E δ J P : Type) : Layout Site (Sheet C α D E δ J P) :=
  (Layout.atom Site.M C).prod
    ((maskL .A .L .M .T α D E δ).prod (maskL .L .L' .T' .T J J J P))

def landed (l G t : ℝ) (C α D E δ J P : Type) :=
  (sheetL C α D E δ J P).map (coords l G t)

variable {C α D E δ J P O V B K : Type}

lemma landed_eq (l G t : ℝ) :
    landed l G t C α D E δ J P =
      (Layout.atom (coords l G t .M) C).prod
        ((carry l G t α D E δ).prod (cornerL l G t J J J P)) := by
  simp only [landed,sheetL,Layout.map_prod,Layout.map_atom,map_maskL,carry,cornerL]

lemma landed_zero (l G t : ℝ) (U A H : Type) :
    landed l G t (Tag U (A × H)) α D E δ J (A × H) = zeroL l G t U A H J α D E δ :=
  landed_eq l G t

def changeProbe (x : Sheet C α D E δ J P) (o : O) : Sheet C α D E δ J O :=
  (x.1,x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2.1,o)

def act [CommSemiring K] [Fintype V] [Fintype P] (f : α → V → B → K)
    (g : δ → B → O → V → P → K) (Z : Sheet C α D E δ J P → K)
    (y : Sheet C α D E δ J O × (B × B)) : K :=
  ∑ v, ∑ p, Z (changeProbe y.1 p) * f y.1.2.1.1 v y.2.1 *
    g y.1.2.1.2.2.2 y.2.2 y.1.2.2.2.2.2 v p

def restore [Zero K] (f : D → α) (Z : Bare C B D E δ J O → K)
    (y : Sheet C α D E δ J O × (B × B)) : K :=
  if y.1.2.1.1 = f y.1.2.1.2.1 then
    Z (y.1.1,(y.2.1,y.1.2.1.2.1,y.1.2.1.2.2.1,y.1.2.1.2.2.2),
      (y.1.2.2.1,y.1.2.2.2.1,y.1.2.2.2.2.1,y.2.2,y.1.2.2.2.2.2))
  else 0

variable [Finite C] [Finite α] [Finite D] [Finite E] [Finite δ] [Finite J]
  [Finite B] [Finite O] [Field K]

theorem restore_res (l G t : ℝ) (f : D → α) (Z : Bare C B D E δ J O → K) :
    ((landed l G t C B D E δ J (B × O)).prod
      (Layout.wire (coords l G t .A) (coords l G t .L) α)).Res (tmul Z (wire α K))
    ((landed l G t C α D E δ J O).prod
      (Layout.wire (coords l G t .A) (coords l G t .T) B)) (restore f Z) := by
  rw [landed_eq,landed_eq]
  let Y := Sheet C α D E δ J O × (B × B)
  let F (y : Y) : Bare C B D E δ J O × (α × α) :=
    ((y.1.1,(y.2.1,y.1.2.1.2.1,y.1.2.1.2.2.1,y.1.2.1.2.2.2),
      (y.1.2.2.1,y.1.2.2.2.1,y.1.2.2.2.2.1,y.2.2,y.1.2.2.2.2.2)),
      (y.1.2.1.1,f y.1.2.1.2.1))
  have he : restore f Z = fun y => tmul Z (wire α K) (F y) := by
    funext y
    simp [restore,tmul,wire,F]
  rw [he]
  apply Layout.res_pull
  rintro _ x y ⟨⟨hi,⟨ha,hx,hy,hd⟩,h₁,h₂,h₃,ho⟩,hb,hb'⟩
  exact ⟨⟨hi,⟨hb,hx,hy,hd⟩,h₁,h₂,h₃,fun h => Prod.ext (hb' h) (ho h)⟩,
    ha,fun h => congrArg f (hx h)⟩

theorem restore_cheap {l G t c : ℝ} {R : UpperPrice K}
    (f : D → α) {Z : Bare C B D E δ J O → K}
    (hz : R.Cheap (landed l G t C B D E δ J (B × O)) Z c) :
    R.Cheap ((landed l G t C α D E δ J O).prod
      (Layout.wire (coords l G t .A) (coords l G t .T) B))
      (restore f Z) (c + sqrt (1+t^2) * log (Nat.card α)) := by
  rw [← dist_AL l G t]
  exact (hz.tmul (R.wire _ _ _)).res (restore_res l G t f Z)

end Singmaster.Price
end

end Src266

section Src267

noncomputable section
namespace Singmaster.Cuts
open scoped Classical Matrix Kronecker
open Matrix MvPolynomial OAI.NumberTheory.Transcendence.MatrixApprox
open Singmaster.Graph (wired)

open OAI.NumberTheory.Transcendence.Tensor
variable {σ K I T D V B J A R O C : Type} [Field K]
variable {α H U : Type}
variable [Fintype I] [DecidableEq I] [Fintype V] [Fintype R] [Fintype J]

def input (F : I → α → Matrix V B K) (a : I → α) (v : I → V) (b : I → B) :=
  ∏ i, F i (a i) (v i) (b i)

def output (G : (I → A) → Matrix ((I → B) × O) ((I → V) × R) K)
    (d : I → A) (b : I → B) (o : O) (v : I → V) (r : R) := G d (b,o) (v,r)

namespace Board
variable (P : Board σ K I T D V B J A R O C)
variable (F : I → α → Matrix V B K) (f : D → α) (W : T → I → Matrix D D K)

def stacked (x : (Price.Sheet C (I → α) (I → D) (I → D) (I → A) J) R) : K :=
  match P.route x.1 with
  | none => 0
  | some (t,h) =>
    Price.maskCarrier (fun i => f ∘ i) (fun i => P.dst ∘ i) (bundle W t) x.2.1 *
      P.packet t h x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2

def ideal (L : Matrix O J K) (x : (Price.Sheet C (I → α) (I → D) (I → D) (I → A) J) O) : K :=
  match P.route x.1 with
  | none => 0
  | some (t,h) =>
    Price.maskCarrier (fun i => f ∘ i) (fun i => P.dst ∘ i) (bundle W t) x.2.1 *
      (L *ᵥ fun i => jet (P.z t) h
        (P.v x.2.2.1 * (P.v x.2.2.2.1 * (P.v x.2.2.2.2.1 * P.v i)))) x.2.2.2.2.2

omit [Fintype J] in
theorem act_sheet :
    Price.act (input F) (output P.read) (P.stacked f W) =
      Price.restore (fun x => f ∘ x) (P.image (gate (fun i => F i ∘ f) W)) := by
  funext ⟨⟨c,⟨a,x,y,d⟩,j,k,l,o⟩,b,b'⟩
  simp only [Price.act,Price.changeProbe,stacked,Price.restore,image]
  cases he : P.route c with
  | none => simp
  | some th =>
    obtain ⟨t,h⟩ := th
    by_cases ha : a = f ∘ x
    · subst a
      by_cases hd : d = P.dst ∘ y
      · simp only [Price.maskCarrier,hd,and_self,ite_true,run,mulVec,dotProduct,Fintype.sum_prod_type,
          input,output,bundle,wired,block,gate,of_apply,Function.comp_apply,Finset.prod_mul_distrib]
        apply Finset.sum_congr rfl
        intro v _
        apply Finset.sum_congr rfl
        intro r _
        ring
      · simp [Price.maskCarrier,hd]
    · simp [Price.maskCarrier,ha]

variable [DecidableEq B] (π : Matrix B V K)
  (hπ : ∀ i a, π * F i a = 1)

include hπ in
omit [Fintype J] [Fintype R] [DecidableEq I] in
theorem projection_block (t : T) (x y : I → D) (b b' : I → B) :
    (∏ i, (π *ᵥ block (gate (fun i => F i ∘ f) W) t y (fun i => (x i,b i)) i) (b' i)) =
      bundle W t y x * wire (I → B) K (b,b') := by
  have he (i : I) :
      (π *ᵥ block (gate (fun i => F i ∘ f) W) t y (fun i => (x i,b i)) i) (b' i) =
        W t i (y i) (x i) * (if b' i = b i then 1 else 0) := by
    have hh : block (gate (fun i => F i ∘ f) W) t y (fun i => (x i,b i)) i =
        W t i (y i) (x i) • (F i (f (x i))).col (b i) := rfl
    rw [hh,Matrix.mulVec_smul,Pi.smul_apply,smul_eq_mul]
    change W t i (y i) (x i) * (π * F i (f (x i))) (b' i) (b i) = _
    rw [hπ,Matrix.one_apply]
  simp only [he,bundle,of_apply,Finset.prod_mul_distrib,wire]
  by_cases hb : b=b'
  · subst b'; simp
  · rw [ite_eq_right hb]
    obtain ⟨j,hj⟩ := Function.ne_iff.mp (Ne.symm hb)
    exact congrArg (fun v : K => (∏ i, W t i (y i) (x i))*v)
      (Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj))

include hπ in
theorem act_augmented (L : Matrix O J K) :
    Price.act (input F) (output P.read) (P.stacked f W) -
      tmul (P.ideal f W L) (wire (I → B) K) =
      Price.restore (fun x => f ∘ x) ((P.augment π L).image (gate (fun i => F i ∘ f) W)) := by
  rw [P.act_sheet]
  funext ⟨⟨c,⟨a,x,y,d⟩,j,k,l,o⟩,b,b'⟩
  have h₁ : (P.augment π L).route c = P.route c := rfl
  have h₂ : (P.augment π L).dst = P.dst := rfl
  simp only [Pi.sub_apply,Price.restore,image,tmul_apply,ideal,h₁,h₂]
  cases he : P.route c with
  | none => simp
  | some th =>
    obtain ⟨t,h⟩ := th
    by_cases ha : a = f ∘ x
    · by_cases hd : d = P.dst ∘ y
      · simp only [Price.maskCarrier,ha,hd,and_self,ite_true,augment_run,Pi.sub_apply,
          wired,projection_block F f W π hπ]
        ring
      · simp [Price.maskCarrier,hd]
    · simp [Price.maskCarrier,ha]

omit [DecidableEq B] [Fintype V] [Fintype R] [DecidableEq I] in
theorem ideal_zero :
    P.ideal f W 0 = 0 := by
  funext x
  simp only [ideal,Pi.zero_apply]
  split
  · rfl
  · simp

end Board
end Singmaster.Cuts
end

end Src267

section Src268

noncomputable section
namespace Singmaster.Cuts
open scoped Classical Matrix Kronecker
open Matrix MvPolynomial OAI.NumberTheory.Transcendence.MatrixApprox
open Singmaster.Graph (wired)

variable {σ H T J K O : Type} [Field K] [Fintype H] [Fintype J]
  {ord : H → Ord σ}

structure Lower (ord : H → Ord σ) : Prop where
  inj : Function.Injective ord
  down : ∀ x u, u ≤ ord x → ∃ y, ord y = u

namespace Lower

theorem conv (h : Lower ord) (z : σ → K) (t : H) {m : Ord σ}
    (hm : m ≤ ord t) (P Q : Poly σ K) :
    jet z m (P*Q) = ∑ x, if ord x ≤ m then
      jet z (ord x) P * jet z (m-ord x) Q else 0 := by
  rw [jet_mul,←Finset.sum_filter]
  symm
  apply Finset.sum_bij (fun x _ => (ord x,m-ord x))
  · intro x hx
    exact Finset.mem_antidiagonal.mpr (add_tsub_cancel_of_le (Finset.mem_filter.mp hx).2)
  · intro x _ y _ hxy
    exact h.inj (congrArg Prod.fst hxy)
  · rintro ⟨a,b⟩ hab
    have ha : a ≤ m := (antidiag_le hab).1
    obtain ⟨x,hx⟩ := h.down t a (ha.trans hm)
    have he : a+b=m := Finset.mem_antidiagonal.mp hab
    refine ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx.symm ▸ ha⟩,?_⟩
    rw [hx,←he,add_tsub_cancel_left]
  · exact fun x _ => rfl

def tail (z : σ → K) (L : Matrix O J K) (m a : Ord σ) (P : J → Poly σ K) (o : O) :=
  if a ≤ m then (L *ᵥ fun j => jet z (m-a) (P j)) o else 0

theorem step (h : Lower ord) (z : σ → K) (L : Matrix O J K) (t : H)
    (a : Ord σ) (P : Poly σ K) (Q : J → Poly σ K) (o : O) :
    tail z L (ord t) a (fun j => P * Q j) o =
      ∑ i, jet z (ord i) P * tail z L (ord t) (a + ord i) Q o := by
  by_cases ha : a ≤ ord t
  · simp only [tail,ha,ite_true,mulVec,dotProduct,h.conv z t (tsub_le_self (b:=a)),
      le_tsub_iff_left ha,tsub_tsub,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    split_ifs
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
    · simp only [mul_zero,Finset.sum_const_zero]
  · have hh : ∀ i, ¬a + ord i ≤ ord t :=
      fun i hi => ha (le_self_add.trans hi)
    simp [tail,ha,hh]

def Dual (z : T → σ → K) (ord : H → Ord σ)
    (v : J → Poly σ K) (L : Matrix (T × H) J K) : Prop :=
  ∀ a t, (L *ᵥ fun j => jet (z a) (ord t) (v j)) =
    fun o => if o = (a,t) then 1 else 0

theorem dual [Finite T] {z : T → σ → K} {v : J → Poly σ K}
    (hi : LinearIndependent K (fun x : T × H => fun j => jet (z x.1) (ord x.2) (v j))) :
    ∃ L, Dual z ord v L := by
  obtain ⟨q,hq⟩ := Price.dual_rows (fun a t j => jet (z a) (ord t) (v j)) hi
  refine ⟨Matrix.of fun o j => q o.1 o.2 j,?_⟩
  intro a t
  funext ⟨b,i⟩
  simpa only [mulVec,dotProduct,of_apply,mul_comm,Prod.mk.injEq] using hq b i a t

omit [Fintype H] in
theorem last (h : Lower ord) {z : T → σ → K} {v : J → Poly σ K}
    {L : Matrix (T × H) J K} (hl : Dual z ord v L)
    (a : T) (t : H) (m : Ord σ) (o : T × H) :
    tail (z a) L (ord t) m v o =
      if o.1 = a ∧ m + ord o.2 = ord t then 1 else 0 := by
  rcases o with ⟨b,i⟩
  by_cases hm : m ≤ ord t
  · obtain ⟨u,hu⟩ := h.down t (ord t-m) tsub_le_self
    have he : m+ord i = ord t ↔ i = u := by
      rw [←h.inj.eq_iff,hu]
      constructor
      · intro e
        rw [←e,add_tsub_cancel_left]
      · intro e
        rw [e,add_tsub_cancel_of_le hm]
    simp only [tail,hm,ite_true,←hu,hl a u,Prod.mk.injEq,he]
  · have hn : m + ord i ≠ ord t := fun e => hm (le_self_add.trans_eq e)
    simp [tail,hm,hn]

theorem triple (h : Lower ord) {z : T → σ → K} {v : J → Poly σ K}
    {L : Matrix (T × H) J K} (hl : Dual z ord v L)
    (a : T) (t : H) (o : T × H) (j k l : J) :
    (L *ᵥ fun m => jet (z a) (ord t) (v j * (v k * (v l * v m)))) o =
      ∑ u, ∑ y, ∑ w, if o.1 = a ∧ ord u + ord y + ord w + ord o.2 = ord t then
        jet (z a) (ord u) (v j) * jet (z a) (ord y) (v k) * jet (z a) (ord w) (v l)
        else 0 := by
  have he := h.step (z a) L t 0 (v j) (fun m => v k * (v l * v m)) o
  rw [tail,ite_eq_left zero_le,tsub_zero] at he
  rw [he]
  simp only [h.step,h.last hl,zero_add,Finset.mul_sum,mul_ite,mul_one,mul_zero,mul_assoc]

end Lower
theorem lower_multi (k r : ℕ) : Lower (@Probes.multi k r) := by
  refine ⟨Probes.multi_injective,?_⟩
  intro x u hu
  have hle (i : Probes.Vars k) : u i < r+1 :=
    lt_of_le_of_lt (hu i) (by rw [Probes.multi_apply]; exact (x i).isLt)
  refine ⟨fun i => ⟨u i,hle i⟩,?_⟩
  ext i
  simp only [Probes.multi_apply]

end Singmaster.Cuts
end

end Src268

section Src269

noncomputable section
namespace Singmaster.Cuts
open scoped Classical Matrix Kronecker
open Matrix MvPolynomial OAI.NumberTheory.Transcendence.MatrixApprox
open Singmaster.Graph (wired)

open OAI.NumberTheory.Transcendence.Tensor
variable {σ K I T D V B J A R O C : Type} [Field K]
variable {α H U : Type}
variable [Fintype I] [DecidableEq I] [Fintype V] [Fintype R] [Fintype J]

variable (g : D → A) (v : J → Poly σ K) (p : R → Poly σ K)
  (G : (I → A) → Matrix ((I → B) × O) ((I → V) × R) K)
  (z : T → σ → K) (ord : H → Ord σ)

def rightBoard (U : Type) :
    Board σ K I T D V B J A R O (Price.Tag U (T × H)) :=
  ⟨fun c => match c with
     | some (.inr ah) => some (ah.1,ord ah.2)
     | _ => none,
    z,v,p,g,G⟩

def leftBoard (U : Type) :
    Board σ K I T D V B J A R O (Price.Tag (T × H) U) :=
  ⟨fun c => match c with
     | some (.inl ah) => some (ah.1,ord ah.2)
     | _ => none,
    z,v,p,g,G⟩

variable (f : D → α) (W : T → I → Matrix D D K)

def ordinary := Price.maskJet z ord (place f) (place g) (bundle W) (Price.corners v v v p)

def rectJets (a : T) (t : H) (j : J) := jet (z a) (ord t) (v j)

omit [Fintype R] [Fintype J] [Fintype V] [DecidableEq I] in
theorem right_stacked (U : Type) :
    (rightBoard g v p G z ord U).stacked f W =
      Price.stack 0 (ordinary g v p z ord f W) := by
  funext ⟨tag,x⟩
  rcases tag with _|(_|_) <;> rfl

omit [Fintype R] [Fintype J] [Fintype V] [DecidableEq I] in
theorem left_stacked (U : Type) :
    (leftBoard g v p G z ord U).stacked f W =
      Price.stack (ordinary g v p z ord f W) 0 := by
  funext ⟨tag,x⟩
  rcases tag with _|(_|_) <;> rfl

variable [Fintype H]
  (G' : (I → A) → Matrix ((I → B) × (T × H)) ((I → V) × R) K)

omit [Fintype R] [Fintype V] [DecidableEq I] in
theorem right_ideal (U : Type) (h : Lower ord) {L : Matrix (T × H) J K}
    (hl : Lower.Dual z ord v L) :
    (rightBoard g v p G' z ord U).ideal f W L =
      Price.idealZero U (place f) (place g) (bundle W) ord (rectJets v z ord) := by
  funext ⟨tag,x,j,k,l,o⟩
  rcases tag with _|(_|⟨a,t⟩)
  · rfl
  · rfl
  · simp only [Board.ideal,rightBoard,h.triple hl,Price.idealZero,Price.stack,rectJets]
    rfl

variable [DecidableEq B] (F : I → α → Matrix V B K)
  (π : Matrix B V K) (hπ : ∀ i a, π * F i a = 1)

include hπ in
theorem right_error (U : Type) (h : Lower ord) {L : Matrix (T × H) J K}
    (hl : Lower.Dual z ord v L) :
    Price.act (input F) (output G')
        (Price.stack (A:=U) 0 (ordinary g v p z ord f W)) -
      tmul (Price.idealZero U (place f) (place g) (bundle W) ord (rectJets v z ord))
        (wire (I → B) K) =
      Price.restore (place f) (((rightBoard g v p G' z ord U).augment π L).image
        (gate (fun i => F i ∘ f) W)) := by
  have he := (rightBoard g v p G' z ord U).act_augmented F f W π hπ L
  rw [right_stacked,right_ideal _ _ _ _ _ _ _ _ _ h hl] at he
  exact he

include hπ in
omit [Fintype H] in
theorem left_error (U : Type) :
    Price.act (input F) (output G) (Price.stack (B:=U) (ordinary g v p z ord f W) 0) =
      Price.restore (place f) (((leftBoard g v p G z ord U).augment π 0).image
        (gate (fun i => F i ∘ f) W)) := by
  have he := (leftBoard g v p G z ord U).act_augmented F f W π hπ 0
  rw [left_stacked,Board.ideal_zero] at he
  have hz : tmul (0 : Price.Sheet (Price.Tag (T × H) U)
      (I → α) (I → D) (I → D) (I → A) J O → K) (wire (I → B) K) = 0 := by
    funext x
    simp
  rw [hz,sub_zero] at he
  exact he

end Singmaster.Cuts
end

end Src269

section Src270

noncomputable section
namespace Singmaster.Cuts
open scoped Classical Matrix Kronecker
open Matrix MvPolynomial OAI.NumberTheory.Transcendence.MatrixApprox
open Singmaster.Graph (wired)

variable {σ K I T D V B J A R O C : Type} [Field K]

theorem jet_pair {S : Finset (Ord σ)} (z : σ → K) (h : Ord σ) (P : Poly σ K)
    {Q : Poly σ K} (hq : Q.support ⊆ S) :
    jet z h (P * Q) = ∑ a ∈ S, jet z h (P * monomial a 1) * Q.coeff a := by
  rw [jet_mul]
  simp_rw [fun ab : Ord σ × Ord σ => jet_linear z ab.2 hq]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [jet_mul,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intros;ring

variable [Fintype I] [DecidableEq I] [Fintype V] [Fintype R]

namespace Board
variable (P : Board σ K I T D V B J A R O C)

def basis (a : Ord σ) (d : I → A) (u : I → V → K) (l : J) (o : (I → B) × O) : K :=
  (P.read d *ᵥ wired u (fun r => (P.back (l,r)).coeff a)) o

def coeff (t : T) (h : Ord σ) (j k : J) (a : Ord σ) : K :=
  jet (P.z t) h (P.front (j,k) * monomial a 1)

theorem run_basis {S : Finset (Ord σ)} (hs : ∀ j, (P.back j).support ⊆ S)
    (t : T) (h : Ord σ) (d : I → A) (u : I → V → K) (j k l : J) (o : (I → B) × O) :
    P.run t h d u j k l o = ∑ a ∈ S, P.coeff t h j k a * P.basis a d u l o := by
  have he (r : R) : P.packet t h j k l r =
      ∑ a ∈ S, P.coeff t h j k a * (P.back (l,r)).coeff a := by
    unfold coeff
    rw [← jet_pair _ _ _ (hs (l,r))]
    simp only [packet,front,back,mul_assoc]
  simp only [run,basis,mulVec,dotProduct,wired,he,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intros;ring

def atom (a : Ord σ) (d : I → A) (v : I → V) (l : J) (o : (I → B) × O) : K :=
  ∑ r : R, P.read d o (v,r) * (P.back (l,r)).coeff a

theorem basis_atom (a : Ord σ) (d : I → A) (u : I → V → K) (l : J) (o : (I → B) × O) :
    P.basis a d u l o = ∑ v : I → V, (∏ i, u i (v i)) * P.atom a d v l o := by
  simp only [basis,atom,mulVec,dotProduct,wired,Fintype.sum_prod_type,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem basis_smul (a : Ord σ) (d : I → A) (u : I → V → K) (l : J) (o : (I → B) × O)
    (f : I → K) :
    P.basis a d (fun i v => f i * u i v) l o = (∏ i, f i) * P.basis a d u l o := by
  simp only [basis_atom,Finset.prod_mul_distrib,Finset.mul_sum,mul_assoc]

end Board
end Singmaster.Cuts
end

end Src270

section Src271

noncomputable section
namespace Singmaster.Cuts
open scoped Classical Matrix Kronecker
open Matrix MvPolynomial OAI.NumberTheory.Transcendence.MatrixApprox
open Singmaster.Graph (wired)

variable {σ K I T D V B J A R O C : Type} [Field K]
variable [Fintype I] [DecidableEq I] [Fintype V] [Fintype R]

abbrev East (I A B J O : Type) := (I → A) × J × (I → B) × O
abbrev West (I D B J C : Type) := C × (I → D) × (I → D × B) × J × J
abbrev South (I A B J O : Type) := (I → B) × East I A B J O
abbrev North (I D J C : Type) := C × (I → D) × (I → D) × J × J

namespace Board
variable (P : Board σ K I T D V B J A R O C)

def side (N : Gates K I T D V B) : Matrix (West I D B J C) (East I A B J O) K :=
  .of fun r x =>
    match P.route r.1 with
    | none => 0
    | some (t,h) => if x.1 = P.dst ∘ r.2.1 then
      P.run t h x.1 (block N t r.2.1 r.2.2.1) r.2.2.2.1 r.2.2.2.2 x.2.1 x.2.2
    else 0

def floor (N : Gates K I T D V B) : Matrix (North I D J C) (South I A B J O) K :=
  .of fun r x =>
    match P.route r.1 with
    | none => 0
    | some (t,h) => if x.2.1 = P.dst ∘ r.2.1 then
      P.run t h x.2.1 (block N t r.2.1 (fun i => (r.2.2.1 i,x.1 i)))
        r.2.2.2.1 r.2.2.2.2 x.2.2.1 x.2.2.2
    else 0

def beams (S : Finset (Ord σ)) :
    Matrix ((I → A) × (I → V) × ↥S) (East I A B J O) K :=
  .of fun r x => if x.1 = r.1 then P.atom r.2.2.val x.1 r.2.1 x.2.1 x.2.2 else 0

theorem side_mem (N : Gates K I T D V B)
    {S : Finset (Ord σ)} (hs : ∀ j, (P.back j).support ⊆ S) (r : West I D B J C) :
    (P.side N).row r ∈ rows (P.beams S) := by
  change (fun x => P.side N r x) ∈ _
  simp only [side,of_apply]
  cases P.route r.1 with
  | none => exact Submodule.zero_mem _
  | some th =>
    obtain ⟨t,h⟩ := th
    let v := block N t r.2.1 r.2.2.1
    have he (x : East I A B J O) :
        (if x.1 = P.dst ∘ r.2.1 then
          P.run t h x.1 v r.2.2.2.1 r.2.2.2.2 x.2.1 x.2.2 else 0) =
        ∑ a : ↥S, ∑ u : I → V, (P.coeff t h r.2.2.2.1 r.2.2.2.2 a.val * ∏ i, v i (u i)) *
          P.beams S (P.dst ∘ r.2.1,u,a) x := by
      by_cases he : x.1 = P.dst ∘ r.2.1
      · rw [ite_eq_left he,P.run_basis hs,← Finset.sum_attach]
        simp only [beams,of_apply,he,ite_true,basis_atom,Finset.mul_sum,
          Finset.univ_eq_attach,mul_assoc]
      · simp [he,beams]
    change (fun x : East I A B J O => if x.1 = P.dst ∘ r.2.1 then
      P.run t h x.1 v r.2.2.2.1 r.2.2.2.2 x.2.1 x.2.2 else 0) ∈ _
    simp_rw [he]
    apply rows_sum
    intro a _
    apply rows_sum
    intro u _
    exact rows_mul _ _ (row_mem (P.beams S) (P.dst ∘ r.2.1,u,a))

def supports {α : Type} (L : I → α → Matrix V B K) (S : Finset (Ord σ)) :
    Matrix ((I → A) × (I → α) × ↥S) (South I A B J O) K :=
  .of fun r x => if x.2.1 = r.1 then P.basis r.2.2.val x.2.1
    (fun i => (L i (r.2.1 i)).col (x.1 i)) x.2.2.1 x.2.2.2 else 0

theorem floor_mem {α : Type} (L : I → α → Matrix V B K) (f : D → α)
    (W : T → I → Matrix D D K) {S : Finset (Ord σ)} (hs : ∀ j, (P.back j).support ⊆ S)
    (r : North I D J C) :
    (P.floor (gate (fun i d => L i (f d)) W)).row r ∈ rows (P.supports L S) := by
  change (fun x => P.floor _ r x) ∈ _
  simp only [floor,of_apply]
  cases P.route r.1 with
  | none => exact Submodule.zero_mem _
  | some th =>
    obtain ⟨t,h⟩ := th
    let w : I → K := fun i => W t i (r.2.1 i) (r.2.2.1 i)
    let v : (I → B) → I → V → K :=
      fun b i => (L i (f (r.2.2.1 i))).col (b i)
    have he (x : South I A B J O) :
        (if x.2.1 = P.dst ∘ r.2.1 then
          P.run t h x.2.1 (fun i z => w i * v x.1 i z) r.2.2.2.1 r.2.2.2.2 x.2.2.1 x.2.2.2 else 0) =
        ∑ a : ↥S, (P.coeff t h r.2.2.2.1 r.2.2.2.2 a.val * ∏ i, w i) *
          P.supports L S (P.dst ∘ r.2.1,f ∘ r.2.2.1,a) x := by
      by_cases he : x.2.1 = P.dst ∘ r.2.1
      · rw [ite_eq_left he,P.run_basis hs,← Finset.sum_attach]
        simp only [supports,of_apply,he,ite_true,basis_smul,v,Function.comp_apply,
          Finset.univ_eq_attach,mul_assoc]
      · simp [he,supports]
    change (fun x : South I A B J O => if x.2.1 = P.dst ∘ r.2.1 then
      P.run t h x.2.1 (fun i z => w i * v x.1 i z) r.2.2.2.1 r.2.2.2.2 x.2.2.1 x.2.2.2 else 0) ∈ _
    simp_rw [he]
    apply rows_sum
    intro a _
    exact rows_mul _ _ (row_mem (P.supports L S) (P.dst ∘ r.2.1,f ∘ r.2.2.1,a))

variable [Fintype A] [Fintype B] [Fintype J] [Fintype O] [Finite C] [Finite D]

theorem side_rank (N : Gates K I T D V B) {S : Finset (Ord σ)}
    (hs : ∀ j, (P.back j).support ⊆ S) :
    (P.side N).rank ≤ Fintype.card A ^ Fintype.card I *
      (Fintype.card V ^ Fintype.card I * S.card) := by
  refine (rank_of_rows (P.side_mem N hs)).trans ((rank_le_card_height _).trans_eq ?_)
  simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_coe]

theorem floor_rank {α : Type} [Fintype α] (L : I → α → Matrix V B K) (f : D → α)
    (W : T → I → Matrix D D K) {S : Finset (Ord σ)}
    (hs : ∀ j, (P.back j).support ⊆ S) :
    (P.floor (gate (fun i d => L i (f d)) W)).rank ≤
      Fintype.card A ^ Fintype.card I * (Fintype.card α ^ Fintype.card I * S.card) := by
  refine (rank_of_rows (P.floor_mem L f W hs)).trans ((rank_le_card_height _).trans_eq ?_)
  simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_coe]

end Board
end Singmaster.Cuts
end

end Src271

section Src272

noncomputable section
namespace Singmaster.Cuts
open scoped Classical Matrix Kronecker
open Matrix MvPolynomial OAI.NumberTheory.Transcendence.MatrixApprox
open Singmaster.Graph (wired)

variable {σ K I T D V B J A R O C : Type} [Field K]
variable [Fintype I] [DecidableEq I] [Fintype V] [Fintype R]
variable [Fintype D] [Fintype B] [Fintype J] [Fintype A] [Fintype O] [Fintype C]
namespace Board
variable (P : Board σ K I T D V B J A R O C)

theorem cut1 (N : Gates K I T D V B) {r : ℝ}
    (hr : LowRank (Real.exp r) (P.plane N)) : Price.CutRank (Price.sheetL C (I → B) (I → D) (I → D) (I → A) J ((I → B) × O)) (P.image N) 1 r := by
  refine Price.CutRank.of_transpose
    (fun x => (x.1,x.2.1.2.2.1,x.2.1.2.2.2,x.2.2.2.2))
    (fun x => ((fun i => (x.2.1.2.1 i,x.2.1.1 i)),x.2.2.1,x.2.2.2.1))
    ?_ ?_ (B:=P.plane N) (P.image_plane N) hr
  · intro x y h
    have hc : x.1 = y.1 := (h .M rfl).1 rfl
    have hw : x.2.1.2.2.1 = y.2.1.2.2.1 := (h .M rfl).2.1.2.2.1 rfl
    have hd : x.2.1.2.2.2 = y.2.1.2.2.2 := (h .T rfl).2.1.2.2.2 rfl
    have hj : x.2.2.2.2.1 = y.2.2.2.2.1 := (h .T' rfl).2.2.2.2.1 rfl
    have ho : x.2.2.2.2.2 = y.2.2.2.2.2 := (h .T rfl).2.2.2.2.2 rfl
    exact congrArg₂ Prod.mk hc (congrArg₂ Prod.mk hw (congrArg₂ Prod.mk hd (Prod.ext hj ho)))
  · intro x y h
    have ha : x.2.1.1 = y.2.1.1 := (h .A rfl).2.1.1 rfl
    have hx : x.2.1.2.1 = y.2.1.2.1 := (h .L rfl).2.1.2.1 rfl
    have hj : x.2.2.1 = y.2.2.1 := (h .L rfl).2.2.1 rfl
    have hk : x.2.2.2.1 = y.2.2.2.1 := (h .L' rfl).2.2.2.1 rfl
    dsimp only
    rw [ha,hx,hj,hk]

theorem cut2 (N : Gates K I T D V B) {r : ℝ}
    (hr : LowRank (Real.exp r) (P.side N)) : Price.CutRank (Price.sheetL C (I → B) (I → D) (I → D) (I → A) J ((I → B) × O)) (P.image N) 2 r := by
  refine Price.CutRank.of_transpose
    (fun x => (x.1,x.2.1.2.2.1,(fun i => (x.2.1.2.1 i,x.2.1.1 i)),x.2.2.1,x.2.2.2.1))
    (fun x => (x.2.1.2.2.2,x.2.2.2.2))
    ?_ ?_ (B:=P.side N) (fun _ => rfl) hr
  · intro x y h
    have hc : x.1 = y.1 := (h .M rfl).1 rfl
    have hw : x.2.1.2.2.1 = y.2.1.2.2.1 := (h .M rfl).2.1.2.2.1 rfl
    have hx : x.2.1.2.1 = y.2.1.2.1 := (h .L rfl).2.1.2.1 rfl
    have ha : x.2.1.1 = y.2.1.1 := (h .A rfl).2.1.1 rfl
    have hj : x.2.2.1 = y.2.2.1 := (h .L rfl).2.2.1 rfl
    have hk : x.2.2.2.1 = y.2.2.2.1 := (h .L' rfl).2.2.2.1 rfl
    dsimp only
    rw [hc,hw,hx,ha,hj,hk]
  · intro x y h
    have hd : x.2.1.2.2.2 = y.2.1.2.2.2 := (h .T rfl).2.1.2.2.2 rfl
    have hz : x.2.2.2.2.1 = y.2.2.2.2.1 := (h .T' rfl).2.2.2.2.1 rfl
    have ho : x.2.2.2.2.2 = y.2.2.2.2.2 := (h .T rfl).2.2.2.2.2 rfl
    exact congrArg₂ Prod.mk hd (Prod.ext hz ho)

theorem cut3 (N : Gates K I T D V B) {r : ℝ}
    (hr : LowRank (Real.exp r) (P.floor N)) : Price.CutRank (Price.sheetL C (I → B) (I → D) (I → D) (I → A) J ((I → B) × O)) (P.image N) 3 r := by
  refine Price.CutRank.of_transpose
    (fun x => (x.1,x.2.1.2.2.1,x.2.1.2.1,x.2.2.1,x.2.2.2.2.1))
    (fun x => (x.2.1.1,x.2.1.2.2.2,x.2.2.2.1,x.2.2.2.2.2))
    ?_ ?_ (B:=P.floor N) (by
      intro x
      simp only [image,floor,of_apply]
      have hp (t h) : P.packet t h x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 =
          P.packet t h x.2.2.1 x.2.2.2.2.1 x.2.2.2.1 := by
        funext u
        simp only [packet,mul_left_comm (P.v x.2.2.2.1) (P.v x.2.2.2.2.1)]
      cases P.route x.1 <;> simp only [run,hp]) hr
  · intro x y h
    have hc : x.1 = y.1 := (h .M rfl).1 rfl
    have hw : x.2.1.2.2.1 = y.2.1.2.2.1 := (h .M rfl).2.1.2.2.1 rfl
    have hx : x.2.1.2.1 = y.2.1.2.1 := (h .L rfl).2.1.2.1 rfl
    have hj : x.2.2.1 = y.2.2.1 := (h .L rfl).2.2.1 rfl
    have hz : x.2.2.2.2.1 = y.2.2.2.2.1 := (h .T' rfl).2.2.2.2.1 rfl
    dsimp only
    rw [hc,hw,hx,hj,hz]
  · intro x y h
    have ha : x.2.1.1 = y.2.1.1 := (h .A rfl).2.1.1 rfl
    have hd : x.2.1.2.2.2 = y.2.1.2.2.2 := (h .T rfl).2.1.2.2.2 rfl
    have hk : x.2.2.2.1 = y.2.2.2.1 := (h .L' rfl).2.2.2.1 rfl
    have ho : x.2.2.2.2.2 = y.2.2.2.2.2 := (h .T rfl).2.2.2.2.2 rfl
    dsimp only
    rw [ha,hd,hk,ho]

theorem cut0 (N : Gates K I T D V B) {r : ℝ}
    (hr : (Fintype.card B:ℝ)^Fintype.card I ≤ Real.exp r) :
    Price.CutRank (Price.sheetL C (I → B) (I → D) (I → D) (I → A) J ((I → B) × O)) (P.image N) 0 r := by
  let Z : Matrix (C × ((I → D) × (I → D) × (I → A)) ×
      (J × J × J × ((I → B) × O))) (I → B) K :=
    .of fun u b => P.image N (u.1,(b,u.2.1),u.2.2)
  refine Price.CutRank.of_transpose
    (fun x => (x.1,x.2.1.2,x.2.2)) (fun x => x.2.1.1)
    ?_ ?_ (B:=Z) (fun _ => rfl) ?_
  · intro x y h
    have hc : x.1 = y.1 := (h .M rfl).1 rfl
    have hx : x.2.1.2.1 = y.2.1.2.1 := (h .L rfl).2.1.2.1 rfl
    have hw : x.2.1.2.2.1 = y.2.1.2.2.1 := (h .M rfl).2.1.2.2.1 rfl
    have hd : x.2.1.2.2.2 = y.2.1.2.2.2 := (h .T rfl).2.1.2.2.2 rfl
    have hj : x.2.2.1 = y.2.2.1 := (h .L rfl).2.2.1 rfl
    have hk : x.2.2.2.1 = y.2.2.2.1 := (h .L' rfl).2.2.2.1 rfl
    have hz : x.2.2.2.2.1 = y.2.2.2.2.1 := (h .T' rfl).2.2.2.2.1 rfl
    have ho : x.2.2.2.2.2 = y.2.2.2.2.2 := (h .T rfl).2.2.2.2.2 rfl
    exact congrArg₂ Prod.mk hc (congrArg₂ Prod.mk
      (Prod.ext hx (Prod.ext hw hd)) (Prod.ext hj (Prod.ext hk (Prod.ext hz ho))))
  · intro x y h
    exact (h .A rfl).2.1.1 rfl
  · apply le_trans (Nat.cast_le.mpr (rank_le_card_width Z))
    simpa only [Fintype.card_fun,Nat.cast_pow] using hr

open Singmaster.Transport Real
variable {α : Type} [Fintype α] [Fintype T]

theorem cuts {L : I → α → Matrix V B K} {f : D → α} {G : T → I → D → Matrix V B K}
    {W : T → I → Matrix D D K} {l k β q : ℝ} {r : Fin 4 → ℝ}
    (kill : P.Kills β (target G W))
    (h : ∀ i, SplitLeak (((Fintype.card (D × B):ℝ))*exp (-l)) (((Fintype.card (D × B):ℝ))*exp (-k)) (L i ∘ f) (fun t => G t i) (fun t => W t i))
    {S H : Finset (Ord σ)} (hf : ∀ j, (P.front j).support ⊆ S)
    (hb : ∀ j, (P.back j).support ⊆ S) (hh : P.OrderBound H)
    (hl : 0 ≤ l) (hk : 0 ≤ k) (hq : 0 ≤ q)
    (h₁ : exp (-(β*(Fintype.card I)/2)*l) * S.card ≤ q)
    (h₂ : Fintype.card T*(exp (-(β*(Fintype.card I)/2)*k) * H.card) ≤ q)
    (hr₀ : (Fintype.card B:ℝ)^(Fintype.card I) ≤ exp (r 0))
    (hr₁ : (3:ℝ)^(Fintype.card I) * (((Fintype.card (D × B):ℝ))^(Fintype.card I) * q) ≤ exp (r 1))
    (hr₂ : (Fintype.card A:ℝ)^(Fintype.card I) * ((Fintype.card V:ℝ)^(Fintype.card I) * S.card) ≤ exp (r 2))
    (hr₃ : (Fintype.card A:ℝ)^(Fintype.card I) * ((Fintype.card α:ℝ)^(Fintype.card I) * S.card) ≤ exp (r 3)) :
    ∀ j, Price.CutRank (Price.sheetL C (I → B) (I → D) (I → D) (I → A) J ((I → B) × O)) (P.image (gate (fun i => L i ∘ f) W)) j (r j) := by
  intro j
  fin_cases j
  · exact P.cut0 _ hr₀
  · exact P.cut1 _ ((kill.plane_rank h hf hh hl hk hq h₁ h₂).mono hr₁)
  · apply P.cut2
    exact le_trans (Nat.cast_le.mpr (P.side_rank _ hb)) (by push_cast; exact hr₂)
  · apply P.cut3
    exact le_trans (Nat.cast_le.mpr (P.floor_rank L f W hb)) (by push_cast; exact hr₃)

end Board
end Singmaster.Cuts
end

end Src272

section Src273

noncomputable section
namespace Singmaster.Price
open NumberField OAI.NumberTheory.Transcendence Arith Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ABC Cost
open Filter

open Real Flat

structure Scales (l G t n X e Lc logC : ℝ) : Prop where
  hl : 0 ≤ l
  hl' : l ≤ 1/2
  hG : 0 ≤ G
  ht : 0 ≤ t
  ht' : t ≤ 1
  hn : 1 ≤ n
  hX : 0 ≤ X
  hc : 1 ≤ Lc
  hd : 0 ≤ logC
  he : 25000*t*(1+G/2) ≤ l*e
  hB : (3*(l+G+t) + 3*(1+l+G)*logC + Lc + (3*width (sites l G t)+3)*log 2)*n < t^2*X

def cutCaps (x y D d b v n X e : ℝ) : Fin 4 → ℝ :=
  ![b, D+b+d-e*X, y+v+n+d, x+y+n+d]

def refCost (l G t x y D d : ℝ) : ℝ :=
  costAt l G t x D y + (l+G+t)*d

def errCost (l G t X b ref : ℝ) : ℝ :=
  ref + (1+l+G)*b - 200*t*X + 1

end Singmaster.Price
end

end Src273
