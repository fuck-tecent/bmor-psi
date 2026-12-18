import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.Outer023
import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.Outer029
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part110FocusResult

/-
Adapted from famininoo/singmaster-lean (commit d645e6b0d695ce6121d4e5594a84c00d60c6ecdd),
Apache-2.0. Also carries upstream adaptations from openai/math (d8a83e95, Apache-2.0)
and razeghi71/SingmasterBounds (6bbbb938, Copyright 2026 Mohammad Razeghi, Apache-2.0).
Changes: packed and adapted for v4.36.0 and static guard compliance.
-/

section Src274

noncomputable section
namespace Singmaster.Cuts
open scoped Classical Matrix Kronecker
open Matrix MvPolynomial OAI.NumberTheory.Transcendence.MatrixApprox
open Singmaster.Graph (wired)

open Real

structure Loss (n β l k X e : ℝ) : Prop where
  pos : 0 ≤ l
  pos' : 0 ≤ k
  shared : 2*e*X ≤ β*n/2*l
  single : 2*e*X + 920*X ≤ β*n/2*k
  pattern : 3*n ≤ e*X

theorem loss {β u₀ κ B n : ℝ}
    (hβ : 0 < β) (hu : 0 < u₀) (hle : β*u₀ ≤ 4)
    (hk : 10000 ≤ β*κ) (hb : 0 ≤ B) (hn : 0 ≤ n) (hg : 3 ≤ β*u₀/4*B) :
    Loss n β (u₀*B) (κ*B) (n*B) (β*u₀/4) := by
  have hk' : 0 ≤ κ := nonneg_of_mul_nonneg_right (by linarith : 0 ≤ β*κ) hβ
  refine ⟨by positivity,by positivity,by linarith,?_,?_⟩
  · have he : 2*(β*u₀/4)+920 ≤ β*κ/2 := by linarith
    linarith only [mul_le_mul_of_nonneg_right he (mul_nonneg hn hb)]
  · linarith only [mul_le_mul_of_nonneg_right hg hn]

def size (X : Type) : ℝ := log (Nat.card X)

theorem count_size (X : Type) [Fintype X] :
    (Fintype.card X:ℝ) ≤ exp (size X) := by
  rw [size,Nat.card_eq_fintype_card]
  rcases (Nat.cast_nonneg (α:=ℝ) (Fintype.card X)).eq_or_lt with h|h
  · exact h ▸ (exp_pos _).le
  rw [exp_log h]

theorem count_pow (I D : Type) [Fintype I] [DecidableEq I] [Fintype D] :
    (Fintype.card D:ℝ) ^ Fintype.card I ≤ exp (size (I → D)) := by
  simpa only [Fintype.card_fun,Nat.cast_pow] using count_size (I → D)

theorem pairs {I D B : Type} [Fintype I] [DecidableEq I] [Fintype D] [Fintype B] :
    (Fintype.card (D × B):ℝ)^Fintype.card I ≤ exp (size (I → D)+size (I → B)) := by
  rw [Fintype.card_prod,Nat.cast_mul,mul_pow,exp_add]
  exact mul_le_mul (count_pow I D) (count_pow I B) (by positivity) (by positivity)

theorem factors {I : Type} [Fintype I] {d e X β l k z : ℝ}
    (h : Loss (Fintype.card I) β l k X e) {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ exp z) :
    (3:ℝ)^Fintype.card I * (s * exp (Fintype.card I+d-2*e*X)) ≤ exp (z+d-e*X) := by
  have ha : (3:ℝ)^Fintype.card I ≤ exp (Fintype.card I*2) := by
    rw [exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp 2]) _
  refine le_trans (mul_le_mul ha (mul_le_mul_of_nonneg_right hs' (exp_pos _).le)
    (mul_nonneg hs (exp_pos _).le) (exp_pos _).le) ?_
  rw [←exp_add,←exp_add,exp_le_exp]
  linarith only [h.pattern]

theorem column {A V I : Type} [Fintype I] [DecidableEq I] [Fintype A] [Fintype V]
    {s d : ℝ} (hs : 0 ≤ s) (h : s ≤ exp (Fintype.card I+d)) :
    (Fintype.card A:ℝ)^Fintype.card I * ((Fintype.card V:ℝ)^Fintype.card I * s) ≤
      exp (size (I → A)+size (I → V)+Fintype.card I+d) := by
  rw [add_assoc _ (Fintype.card I:ℝ),add_assoc,exp_add,exp_add (size _)]
  exact mul_le_mul (count_pow I A) (mul_le_mul (count_pow I V) h hs (exp_pos _).le)
    (by positivity) (exp_pos _).le

open Singmaster.Transport
variable {σ K I T D V B J A R O C : Type} [Field K]
variable [Fintype I] [DecidableEq I] [Fintype V] [Fintype R]
variable [Fintype D] [Fintype B] [Fintype J] [Fintype A] [Fintype O] [Fintype C]
namespace Board
variable (P : Board σ K I T D V B J A R O C)

variable {α : Type} [Fintype α] [Fintype T]

theorem cost {L : I → α → Matrix V B K} {f : D → α} {G : T → I → D → Matrix V B K}
    {W : T → I → Matrix D D K} {l k β X e d : ℝ}
    (kill : P.Kills β (target G W))
    (h : ∀ i, SplitLeak (((Fintype.card (D × B):ℝ))*exp (-l)) (((Fintype.card (D × B):ℝ))*exp (-k)) (L i ∘ f) (fun t => G t i) (fun t => W t i))
    {S H : Finset (Ord σ)} (hf : ∀ j, (P.front j).support ⊆ S)
    (hb : ∀ j, (P.back j).support ⊆ S) (hh : P.OrderBound H)
    (hc : Loss ((Fintype.card I:ℝ)) β l k X e)
    (hs : (S.card:ℝ) ≤ exp (((Fintype.card I:ℝ))+d))
    (ht : (Fintype.card T:ℝ) * H.card ≤ exp (((Fintype.card I:ℝ))+d+920*X)) :
    ∀ j, Price.CutRank (Price.sheetL C (I → B) (I → D) (I → D) (I → A) J ((I → B) × O)) (P.image (gate (fun i => L i ∘ f) W)) j
      ((Price.cutCaps (size (I → α)) (size (I → A)) (size (I → D))) d (size (I → B)) (size (I → V)) ((Fintype.card I:ℝ)) X e j) := by
  apply P.cuts kill h hf hb hh hc.pos hc.pos' (exp_pos (((Fintype.card I:ℝ))+d-2*e*X)).le
  · refine le_trans (mul_le_mul_of_nonneg_left hs (exp_pos _).le) ?_
    rw [←exp_add,exp_le_exp]
    linarith only [hc.shared]
  · rw [mul_left_comm]
    refine le_trans (mul_le_mul_of_nonneg_left ht (exp_pos _).le) ?_
    rw [←exp_add,exp_le_exp]
    linarith only [hc.single]
  · exact count_pow I B
  · exact factors hc (by positivity) pairs
  · exact column (A:=A) (V:=V) (Nat.cast_nonneg _) hs
  · rw [show (Price.cutCaps (size (I → α)) (size (I → A)) (size (I → D))) d (size (I → B)) (size (I → V)) ((Fintype.card I:ℝ)) X e 3 =
        size (I → α)+size (I → A)+((Fintype.card I:ℝ))+d from rfl, add_comm (size (I → α)) (size (I → A))]
    exact column (A:=A) (V:=α) (Nat.cast_nonneg _) hs

end Board

end Singmaster.Cuts
end

end Src274

section Src275

noncomputable section
namespace Singmaster.Price
open NumberField OAI.NumberTheory.Transcendence Arith Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ABC Cost
open Filter

open Real
open scoped Classical

variable {C α D E δ J P O B V K X Y : Type} {m : ℕ}

abbrev Review (m : ℕ) (X O : Type) :=
  (Fin (m+1) × (Fin (m+1) → X)) × (Fin (m+1) × Fin (m+1)) × O

def reviewL (m : ℕ) (L : Layout Plane X) (A M T : Plane) (O : Type) :
    Layout Plane (Review m X O) :=
  (wave L M (m+1)).prod ((Layout.wire A T (Fin (m+1))).prod (Layout.atom T O))

def testL (m : ℕ) (L : Layout Plane X) (A M T : Plane) (O B : Type) :=
  (reviewL m L A M T O).prod (Layout.wire A T B)

abbrev reviewed (l G t : ℝ) (m : ℕ) (C α D E δ J P O : Type) :=
  reviewL m (landed l G t C α D E δ J P) (coords l G t .A) (coords l G t .M)
    (coords l G t .T) O

abbrev tested (l G t : ℝ) (m : ℕ) (C α D E δ J P O B : Type) :=
  testL m (landed l G t C α D E δ J P) (coords l G t .A) (coords l G t .M)
    (coords l G t .T) O B

abbrev RX (m : ℕ) (C α D E δ J P O : Type) := Review m (Sheet C α D E δ J P) O
abbrev TX (m : ℕ) (C α D E δ J P O B : Type) := RX m C α D E δ J P O × (B × B)

def suffix (i : Fin (m+1)) (z : Review m X O) : Fin m → X := fun j => z.1.2 (i.succAbove j)

def slot (i : Fin (m+1)) (z : RX m C α D E δ J P O) : Sheet C α D E δ J O :=
  changeProbe (z.1.2 i) z.2.2

def position (i : Fin (m+1)) (z : Review m X O) : Prop :=
  z.2.1.1 = i ∧ z.2.1.2 = i

def testMark [CommSemiring K] [Fintype V] [Fintype P]
    (f : α → V → B → K) (g : δ → B → O → V → P → K)
    (W : Fin (m+1) × (Fin (m+1) → Sheet C α D E δ J P) → K)
    (y : TX m C α D E δ J P O B) : K :=
  let i := y.1.2.1.1
  let h := y.1.2.1.2
  let z := y.1.1.2
  wire (Fin (m+1)) K (i,h) * ∑ v, ∑ p,
    W (y.1.1.1, Function.update z h (changeProbe (z h) p)) *
      f (z i).2.1.1 v y.2.1 * g (z h).2.1.2.2.2 y.2.2 y.1.2.2 v p

variable [Finite C] [Finite α] [Finite D] [Finite E] [Finite δ] [Finite J]
  [Finite B] [Finite O] [Fintype P] [Fintype V] [Field K]

theorem testMark_cheap {l G t c : ℝ} {R : UpperPrice K}
    (f : α → V → B → K) (g : δ → B → O → V → P → K)
    {W : Fin (m+1) × (Fin (m+1) → Sheet C α D E δ J P) → K}
    (hw : R.Cheap (wave (landed l G t C α D E δ J P) (coords l G t .M) (m+1)) W c) :
    R.Cheap (tested l G t m C α D E δ J P O B) (testMark f g W)
      (c + dist (coords l G t .A) (coords l G t .T) * log (Nat.card (Fin (m+1))) +
        dist (coords l G t .A) (coords l G t .T) * log (Nat.card V)) := by
  let u := coords l G t
  let L := tested l G t m C α D E δ J P O B
  let N := (Layout.atom (u .A) V).prod ((Layout.atom (u .T) V).prod (Layout.atom (u .T) P))
  let Y := TX m C α D E δ J P O B × (V × V × P)
  let fa (y : Y) := f (y.1.1.1.2 y.1.1.2.1.1).2.1.1 y.2.1 y.1.2.1
  let gt (y : Y) := g (y.1.1.1.2 y.1.1.2.1.2).2.1.2.2.2 y.1.2.2 y.1.1.2.2 y.2.2.1 y.2.2.2
  let F (y : Y) :=
    let h := y.1.1.2.1.2
    let z := y.1.1.1.2
    (((y.1.1.1.1,Function.update z h (changeProbe (z h) y.2.2.2)),y.1.1.2.1), (y.2.1,y.2.2.1))
  have hf : (L.prod N).At (u .A) fa := by
    intro x y h
    have h₁ := h.1.1.2.1.1 rfl
    have h₂ := h.1.2.1 rfl
    have h₃ := h.2.1 rfl
    have hz := h.1.1.1.2 x.1.1.2.1.1
    rw [landed_eq] at hz
    dsimp only [fa]
    rw [hz.2.1.1 rfl,h₁,h₂,h₃]
  have hg : (L.prod N).At (u .T) gt := by
    intro x y h
    have h₁ := h.1.1.2.1.2 rfl
    have h₂ := h.1.2.2 rfl
    have h₃ := h.1.1.2.2 rfl
    have h₄ := h.2.2.1 rfl
    have h₅ := h.2.2.2 rfl
    have hz := h.1.1.1.2 x.1.1.2.1.2
    rw [landed_eq] at hz
    dsimp only [gt]
    rw [hz.2.1.2.2.2 rfl,h₁,h₂,h₃,h₄,h₅]
  have ha := (hw.tmul (R.wire (u .A) (u .T) (Fin (m+1)))).tmul (R.wire (u .A) (u .T) V)
  refine ha.of_pull_contract N F _ ?_ (hf.pure.mul hg.pure) ?_
  · intro s x y h
    refine ⟨⟨⟨h.1.1.1.1,?_⟩,h.1.1.2.1⟩,h.2.1,h.2.2.1⟩
    intro i
    have hi := h.1.1.1.2 i
    rw [landed_eq] at hi ⊢
    dsimp only [F]
    simp only [Function.update_apply]
    by_cases hs : s = u .T
    · have hj := h.1.1.2.1.2 hs
      rw [←hj]
      split
      · rename_i he
        subst i
        exact ⟨hi.1,hi.2.1,hi.2.2.1,hi.2.2.2.1,hi.2.2.2.2.1,h.2.2.2⟩
      · exact hi
    · split_ifs with hv hu hu
      all_goals
        try rw [← show i = x.1.1.2.1.2 from hv]
        try rw [← show i = y.1.1.2.1.2 from hu]
        exact ⟨hi.1,hi.2.1,hi.2.2.1,hi.2.2.2.1,hi.2.2.2.2.1,
          fun e => (hs e).elim⟩
  · intro y
    dsimp only [testMark,F,fa,gt]
    simp only [tmul_apply,Fintype.sum_prod_type,wire,ite_mul,zero_mul,one_mul]
    simp [mul_assoc]

theorem wire_supp_sites (l G t : ℝ) (I : Type) :
    (Layout.wire (coords l G t .A) (coords l G t .T) I).supp ⊆ ↑(sites l G t) := by
  apply (Layout.supp_prod _ _).trans
  apply Set.union_subset
  · exact (Layout.supp_atom _ _).trans (Set.singleton_subset_iff.mpr (mem_sites _ _ _ .A))
  · exact (Layout.supp_atom _ _).trans (Set.singleton_subset_iff.mpr (mem_sites _ _ _ .T))

theorem reviewed_supp (l G t : ℝ) (m : ℕ) (C α D E δ J P O : Type) :
    (reviewed l G t m C α D E δ J P O).supp ⊆ ↑(sites l G t) := by
  apply (Layout.supp_prod _ _).trans
  apply Set.union_subset
  · exact wave_supp _ (sites_supp _ _ _ _) (mem_sites _ _ _ .M)
  · exact (Layout.supp_prod _ _).trans (Set.union_subset (wire_supp_sites _ _ _ _)
      ((Layout.supp_atom _ _).trans (Set.singleton_subset_iff.mpr (mem_sites _ _ _ .T))))

theorem tested_supp (l G t : ℝ) (m : ℕ) (C α D E δ J P O B : Type) :
    (tested l G t m C α D E δ J P O B).supp ⊆ ↑(sites l G t) := by
  exact (Layout.supp_prod _ _).trans (Set.union_subset
    (reviewed_supp _ _ _ _ _ _ _ _ _ _ _ _) (wire_supp_sites _ _ _ _))
end Singmaster.Price
end

end Src275

section Src276

noncomputable section
namespace Singmaster.Price
open NumberField OAI.NumberTheory.Transcendence Arith Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ABC Cost
open Filter

open Real Flat
open scoped Classical

variable {C α D E δ J P O K F : Type} {m : ℕ}

def focusTerm [Zero K] [CommMonoid K] (i : Fin (m+1))
    (U : Sheet C α D E δ J P → K) (C₀ : Sheet C α D E δ J O → K)
    (z : RX m C α D E δ J P O) : K :=
  if position i z ∧ z.1.1 = i then C₀ (slot i z) * tpow U m (suffix i z) else 0

def focus [CommSemiring K] (m : ℕ)
    (U : Sheet C α D E δ J P → K) (C₀ : Sheet C α D E δ J O → K) :
    RX m C α D E δ J P O → K :=
  ∑ i : Fin (m+1), focusTerm i U C₀

theorem map_focus [CommSemiring K] [CommSemiring F] (m : ℕ) (ρ : K →+* F)
    (U : Sheet C α D E δ J P → K) (C₀ : Sheet C α D E δ J O → K) :
    ρ ∘ focus m U C₀ = focus m (ρ ∘ U) (ρ ∘ C₀) := by
  funext z
  simp [focus,focusTerm,apply_ite ρ]

variable [Finite C] [Finite α] [Finite D] [Finite E] [Finite δ] [Finite J]
  [Finite P] [Finite O] [Field K]

omit [Finite C] [Finite α] [Finite D] [Finite E] [Finite δ] [Finite J] [Finite P] [Finite O] in
lemma focus_block (l G t : ℝ) (m : ℕ) (U : Sheet C α D E δ J P → K)
    (C₀ : Sheet C α D E δ J O → K) :
    IsBlock (tri l G t) (reviewed l G t m C α D E δ J P O) (fun i => focusTerm i U C₀) := by
  intro s hs i j x y h hx hy
  have h₁ : position i x ∧ x.1.1 = i := by
    exact by_contradiction fun e => hx (ite_eq_right e)
  have h₂ : position j y ∧ y.1.1 = j := by
    exact by_contradiction fun e => hy (ite_eq_right e)
  simp only [tri,Finset.mem_insert,Finset.mem_singleton] at hs
  rcases hs with rfl|rfl|rfl
  · exact h₁.1.1.symm.trans ((h.2.1.1 rfl).trans h₂.1.1)
  · exact h₁.2.symm.trans ((h.1.1 rfl).trans h₂.2)
  · exact h₁.1.2.symm.trans ((h.2.1.2 rfl).trans h₂.1.2)

lemma focus_pull (l G t : ℝ) (i : Fin (m+1)) (U : Sheet C α D E δ J P → K)
    (C₀ : Sheet C α D E δ J O → K) (p₀ : P) :
    (reviewed l G t m C α D E δ J P O).Res (focusTerm i U C₀)
      ((landed l G t C α D E δ J O).prod ((landed l G t C α D E δ J P).pow m))
      (tmul C₀ (tpow U m)) := by
  let X := Sheet C α D E δ J P
  let Y := Sheet C α D E δ J O
  let f (z : Y × (Fin m → X)) : RX m C α D E δ J P O :=
    ((i, i.insertNth (α:=fun _ => X) (changeProbe z.1 p₀) z.2), (i,i), z.1.2.2.2.2.2)
  have hf : tmul C₀ (tpow U m) = focusTerm i U C₀ ∘ f := by
    funext z
    have hs : suffix i (f z) = z.2 := by
      funext j
      exact Fin.insertNth_apply_succAbove (α:=fun _ => X) _ _ _ _
    have ht : slot i (f z) = z.1 := by
      dsimp only [slot,f]
      rw [Fin.insertNth_apply_same]
      rfl
    rw [Function.comp_apply, focusTerm, ite_eq_left (by exact ⟨⟨rfl,rfl⟩,rfl⟩), hs, ht]
    rfl
  rw [hf]
  apply Layout.res_pull
  intro s x y h
  have h₁ := h.1
  rw [landed_eq] at h₁
  refine ⟨⟨fun _ => rfl, ?_⟩, ⟨fun _ => rfl,fun _ => rfl⟩,h₁.2.2.2.2.2⟩
  intro j
  dsimp only [f]
  rcases eq_or_ne j i with rfl|hji
  · rw [Fin.insertNth_apply_same,Fin.insertNth_apply_same,landed_eq]
    exact ⟨h₁.1,h₁.2.1,h₁.2.2.1,h₁.2.2.2.1,h₁.2.2.2.2.1,fun _ => rfl⟩
  · obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hji
    rw [Fin.insertNth_apply_succAbove,Fin.insertNth_apply_succAbove]
    exact h.2 k

theorem focus_lower (p : PlanePrice (trivAV K)) {l G t c : ℝ} (m : ℕ)
    {U : Sheet C α D E δ J P → K} {C₀ : Sheet C α D E δ J O → K}
    (hu : U ≠ 0) (hc : (c : WithBot ℝ) ≤ p.val (landed l G t C α D E δ J O) C₀) :
    ↑(c + m * p.real (landed l G t C α D E δ J P) U +
      width (tri l G t) * log (m+1)) ≤
    p.val (reviewed l G t m C α D E δ J P O) (focus m U C₀) := by
  obtain ⟨z,_⟩ := Function.ne_iff.mp hu
  rw [show (m:ℝ)+1 = (Fintype.card (Fin (m+1)) : ℝ) by simp]
  apply shared_lower p (Finset.insert_nonempty ..) (focus_block l G t m U C₀)
  intro i
  refine le_trans ?_ (p.val_le_of_res (focus_pull l G t i U C₀ z.2.2.2.2.2))
  rw [p.val_tmul,p.val_tpow,p.val_eq_real _ hu,←WithBot.coe_nsmul,nsmul_eq_mul,WithBot.coe_add]
  exact add_le_add hc le_rfl
end Singmaster.Price
end

end Src276

section Src277

noncomputable section
namespace Singmaster.Price
open NumberField OAI.NumberTheory.Transcendence Arith Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ABC Cost
open Filter

open scoped Classical

variable {C α D E δ J P O B V K X : Type} {m : ℕ} [NeZero m]

def collapse (i : Fin (m+1)) : Fin (m+1) → Fin m :=
  i.insertNth (α := fun _ => Fin m) 0 id

theorem marked_at [CommMonoid K] (U C : X → K) (z : Fin (m+1) → X)
    (i l : Fin (m+1)) (x : X) :
    markedTensor (m+1) U C (l,Function.update z i x) =
      if l = i then C x * tpow U m (fun j => z (i.succAbove j))
      else U x * markedTensor m U C (collapse i l,fun j => z (i.succAbove j)) := by
  unfold markedTensor
  rw [Fin.prod_univ_succAbove _ i]
  simp only [Function.update_self, Function.update_of_ne (Fin.succAbove_ne _ _)]
  rcases eq_or_ne l i with rfl|hli
  · simp [Fin.succAbove_ne]
  · obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hli
    simp only [ite_eq_right hli,ite_eq_right (Ne.symm hli),collapse,
      Fin.insertNth_apply_succAbove,id_eq,Fin.succAbove_right_injective.eq_iff]

variable [CommRing K]

def diagError (i : Fin (m+1)) (Z : Sheet C α D E δ J O × (B × B) → K)
    (U : Sheet C α D E δ J P → K) (y : TX m C α D E δ J P O B) : K :=
  if position i y.1 ∧ y.1.1.1 = i then Z (slot i y.1,y.2) * tpow U m (suffix i y.1)
  else 0

def sideError (i : Fin (m+1)) (Z : Sheet C α D E δ J O × (B × B) → K)
    (W : Fin m × (Fin m → Sheet C α D E δ J P) → K) (y : TX m C α D E δ J P O B) : K :=
  if position i y.1 ∧ y.1.1.1 ≠ i then
    Z (slot i y.1,y.2) * W (collapse i y.1.1.1,suffix i y.1)
  else 0

def bothErrors (Z₀ Z : Sheet C α D E δ J O × (B × B) → K)
    (U : Sheet C α D E δ J P → K)
    (W : Fin m × (Fin m → Sheet C α D E δ J P) → K)
    (a : Fin (m+1) × Bool) : TX m C α D E δ J P O B → K :=
  if a.2 then diagError a.1 Z₀ U else sideError a.1 Z W

variable [Fintype V] [Fintype P]

lemma testMark_summand (f : α → V → B → K) (g : δ → B → O → V → P → K)
    (U Z : Sheet C α D E δ J P → K)
    (y : TX m C α D E δ J P O B) (i : Fin (m+1)) (h : position i y.1) :
    testMark f g (markedTensor (m+1) U Z) y =
      if y.1.1.1 = i then act f g Z (slot i y.1,y.2) * tpow U m (suffix i y.1)
      else act f g U (slot i y.1,y.2) *
        markedTensor m U Z (collapse i y.1.1.1,suffix i y.1) := by
  dsimp only [testMark]
  rw [h.1,h.2]
  simp only [wire,ite_true,one_mul,marked_at,act,Finset.sum_mul,slot,changeProbe]
  by_cases hl : y.1.1.1 = i
  · simp only [hl,ite_true]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by unfold suffix; ring
  · simp only [ite_eq_right hl]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by unfold suffix; ring

theorem difference (f : α → V → B → K) (g : δ → B → O → V → P → K)
    (U Z : Sheet C α D E δ J P → K) (C₀ : Sheet C α D E δ J O → K) :
    testMark f g (markedTensor (m+1) U Z) - tmul (focus m U C₀) (wire B K) =
      ∑ a, bothErrors (act f g Z - tmul C₀ (wire B K)) (act f g U) U (markedTensor m U Z) a := by
  funext y
  simp only [Pi.sub_apply,tmul_apply,focus,Finset.sum_apply,Fintype.sum_prod_type,Fintype.sum_bool,
    bothErrors,ite_true,Bool.false_eq_true,ite_false]
  let i := y.1.2.1.1
  have h₀ (j : Fin (m+1)) (h : j ≠ i) : ¬position j y.1 := fun e => h e.1.symm
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [focusTerm,h₀ j hj]) (by simp),
    Finset.sum_eq_single i (fun j _ hj => by simp [diagError,sideError,h₀ j hj]) (by simp)]
  by_cases hh : y.1.2.1.2 = i
  · have hi : position i y.1 := ⟨rfl,hh⟩
    rw [testMark_summand f g U Z y i hi]
    by_cases hl : y.1.1.1 = i <;> simp [diagError,focusTerm,sideError,hi,hl]; ring
  · have hi : ¬position i y.1 := fun e => hh e.2
    dsimp only [i] at hh hi ⊢
    simp [testMark,wire,diagError,sideError,focusTerm,hi,Ne.symm hh]
end Singmaster.Price
end

end Src277

section Src278

noncomputable section
namespace Singmaster.Price
open NumberField OAI.NumberTheory.Transcendence Arith Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ABC Cost
open Filter

open Real Flat
open scoped Classical

variable {C α D E δ J P O B V K : Type} {m : ℕ} {l G t : ℝ}

def withPacket (l G t : ℝ) (C α D E δ J O B : Type) :=
  (landed l G t C α D E δ J O).prod (Layout.wire (coords l G t .A) (coords l G t .T) B)

lemma local_at_slot (l G t : ℝ) (i : Fin (m+1)) :
    (tested l G t m C α D E δ J P O B).Local (withPacket l G t C α D E δ J O B)
      (fun y => (slot i y.1,y.2)) := by
  intro s x y h
  have hi := h.1.1.2 i
  refine ⟨?_,h.2⟩
  rw [landed_eq] at hi ⊢
  exact ⟨hi.1,hi.2.1,hi.2.2.1,hi.2.2.2.1,hi.2.2.2.2.1,h.1.2.2⟩

lemma position_pure [Field K] (l G t : ℝ) (i : Fin (m+1)) (q : Fin (m+1) → Prop) :
    (tested l G t m C α D E δ J P O B).Pure
      (fun y => if position i y.1 ∧ q y.1.1.1 then (1:K) else 0) := by
  let L := tested l G t m C α D E δ J P O B
  have ha : L.At (coords l G t .A)
      (fun y => if y.1.2.1.1 = i then (1:K) else 0) := by
    intro x y h
    dsimp only
    rw [h.1.2.1.1 rfl]
  have ht : L.At (coords l G t .T)
      (fun y => if y.1.2.1.2 = i then (1:K) else 0) := by
    intro x y h
    dsimp only
    rw [h.1.2.1.2 rfl]
  have hm : L.At (coords l G t .M) (fun y => if q y.1.1.1 then (1:K) else 0) := by
    intro x y h
    dsimp only
    rw [h.1.1.1 rfl]
  convert (ha.pure.mul ht.pure).mul hm.pure using 1
  funext y
  simp [position]
  split_ifs <;> grind

section
variable [Finite C] [Finite α] [Finite D] [Finite E] [Finite δ] [Finite J]
  [Finite P] [Finite O] [Finite B] [Field K] {R : UpperPrice K}
  {Z Z₀ : Sheet C α D E δ J O × (B × B) → K}
  {U : Sheet C α D E δ J P → K} {W : Fin m × (Fin m → Sheet C α D E δ J P) → K}

theorem diagError_cheap (i : Fin (m+1)) {c d : ℝ}
    (hz : R.Cheap (withPacket l G t C α D E δ J O B) Z₀ c)
    (hu : R.Cheap (landed l G t C α D E δ J P) U d) :
    R.Cheap (tested l G t m C α D E δ J P O B) (diagError i Z₀ U) (c+m*d) := by
  refine (hz.tmul (hu.tpow m)).of_pull_mul
    (fun y => ((slot i y.1,y.2),suffix i y.1)) _ ?_
    (position_pure _ _ _ i (fun j => j = i)) ?_
  · intro s x y h
    exact ⟨local_at_slot _ _ _ i _ h,fun j => h.1.1.2 _⟩
  · intro y
    simp [diagError]

variable [NeZero m]

theorem sideError_cheap (i : Fin (m+1)) {c d : ℝ}
    (hz : R.Cheap (withPacket l G t C α D E δ J O B) Z c)
    (hw : R.Cheap (wave (landed l G t C α D E δ J P) (coords l G t .M) m) W d) :
    R.Cheap (tested l G t m C α D E δ J P O B) (sideError i Z W) (c+d) := by
  refine (hz.tmul hw).of_pull_mul
    (fun y => ((slot i y.1,y.2),collapse i y.1.1.1,suffix i y.1)) _ ?_
    (position_pure _ _ _ i (fun j => j ≠ i)) ?_
  · intro s x y h
    exact ⟨local_at_slot _ _ _ i _ h,fun e => congrArg (collapse i) (h.1.1.1 e),
      fun j => h.1.1.2 _⟩
  · intro y
    simp [sideError]

theorem difference_cheap {c d Lc : ℝ}
    (hc : 0 ≤ Lc)
    (hz₀ : R.Cheap (withPacket l G t C α D E δ J O B) Z₀ c)
    (hz : R.Cheap (withPacket l G t C α D E δ J O B) Z c)
    (hu : R.Cheap (landed l G t C α D E δ J P) U d)
    (hw : R.Cheap (wave (landed l G t C α D E δ J P) (coords l G t .M) m) W (m*d+Lc)) :
    R.Cheap (tested l G t m C α D E δ J P O B) (∑ a, bothErrors Z₀ Z U W a)
      (c + (m*d + Lc) + width (sites l G t) * (log (m+1) + log 2)) := by
  have e : log (Fintype.card (Fin (m+1) × Bool)) = log (m+1) + log 2 := by
    rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
    push_cast
    exact log_mul (by positivity) (by norm_num)
  rw [←e]
  apply R.sum ⟨_,mem_sites _ _ _ .A⟩ (tested_supp ..)
  rintro ⟨i,_|_⟩
  · exact sideError_cheap i hz hw
  · exact (diagError_cheap i hz₀ hu).mono (by linarith only [hc])

def upperTotal (m : ℕ) (l G t d Lc v c : ℝ) : ℝ :=
  let s := 1 + l + G
  let w := width (sites l G t)
  max (((m:ℝ)+1)*d + Lc + s*log (m+1) + s*v)
    (c + (m*d + Lc) + w*(log (m+1) + log 2)) + w*log 2

end

variable [Finite C] [Finite α] [Finite D] [Finite E] [Finite δ] [Finite J]
  [Finite O] [Finite B] [Field K] {R : UpperPrice K} [NeZero m]

theorem focus_wire_cheap [Fintype V] [Fintype P]
    {U' Z' : Sheet C α D E δ J P → K} {C₀ : Sheet C α D E δ J O → K}
    (f : α → V → B → K) (g : δ → B → O → V → P → K)
    {c d Lc : ℝ} (hl : 0 ≤ l) (hG : 0 ≤ G) (hc : 0 ≤ Lc)
    (hz₀ : R.Cheap (withPacket l G t C α D E δ J O B) (act f g Z' - tmul C₀ (wire B K)) c)
    (hz : R.Cheap (withPacket l G t C α D E δ J O B) (act f g U') c)
    (hu : R.Cheap (landed l G t C α D E δ J P) U' d)
    (hw : R.Cheap (wave (landed l G t C α D E δ J P) (coords l G t .M) m)
      (markedTensor m U' Z') (m*d+Lc))
    (hw' : R.Cheap (wave (landed l G t C α D E δ J P) (coords l G t .M) (m+1))
      (markedTensor (m+1) U' Z') (((m:ℝ)+1)*d+Lc)) :
    R.Cheap (tested l G t m C α D E δ J P O B)
      (tmul (focus m U' C₀) (wire B K)) (upperTotal m l G t d Lc (log (Nat.card V)) c) := by
  have h₁ := testMark_cheap f g hw'
  rw [dist_AT hl hG,Nat.card_fin,Nat.cast_add,Nat.cast_one] at h₁
  have h₂ := difference_cheap hc hz₀ hz hu hw
  rw [←difference] at h₂
  have h := h₁.sub h₂ ⟨_, mem_sites _ _ _ .A⟩ (tested_supp ..)
  rw [sub_sub_cancel] at h
  exact h

end Singmaster.Price
end

end Src278

section Src279

noncomputable section
namespace Singmaster.Price
open NumberField OAI.NumberTheory.Transcendence Arith Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ABC Cost
open Filter

open Real Flat

variable {l G t n X e Lc logC x y D d b v : ℝ}

lemma Scales.room (s : Scales l G t n X e Lc logC) :
    3*(l+G+t)*n + 3*(1+l+G)*logC*n + Lc + 3*width (sites l G t)*log 2 < t^2*X := by
  have hw := width_sites_pos s.hl s.hG s.ht
  have hl : 0 ≤ log 2 := log_nonneg (by norm_num)
  have hg : 0 ≤ Lc + (3*width (sites l G t)+3)*log 2 := add_nonneg (zero_le_one.trans s.hc) (by positivity)
  have hb := le_mul_of_one_le_right hg s.hn
  linarith only [hb,s.hB,hl]

lemma Scales.parts (s : Scales l G t n X e Lc logC) :
    (l+G+t)*n + (1+l+G)*logC*n + Lc + width (sites l G t)*log 2 < t^2*X ∧
    1 < t^2*X ∧ (l+G+t)*n < t^2*X ∧ Lc < t^2*X ∧
      width (sites l G t)*log 2 < t^2*X := by
  have hw := width_sites_pos s.hl s.hG s.ht
  have hl := s.hl
  have hG := s.hG
  have ht := s.ht
  have hn := zero_le_one.trans s.hn
  have hd := s.hd
  have h₁ := mul_nonneg (add_nonneg (add_nonneg hl hG) ht) hn
  have h₂ := mul_nonneg (mul_nonneg (add_nonneg (add_nonneg zero_le_one hl) hG) hd) hn
  have h₃ : 0 ≤ width (sites l G t)*log 2 := mul_nonneg hw.le (log_nonneg (by norm_num))
  constructor
  · linarith only [s.room,h₁,h₂,h₃]
  refine ⟨?_,?_,?_,?_⟩
  all_goals linarith only [s.room,h₁,h₂,h₃,s.hc]

lemma Scales.error (s : Scales l G t n X e Lc logC) (D d : ℝ)
    (hx : x ≤ X) (hy : y ≤ G/2*X) (hy₀ : 0 ≤ y) (hv : v ≤ b + n*logC) :
    let r := cutCaps x y D d b v n X e
    r 0 + l*r 1 + G*r 2 + t*r 3 + 1 + sqrt (1+t^2)*x ≤
      errCost l G t X b (refCost l G t x y D d) := by
  change b + l*(D+b+d-e*X) + G*(y+v+n+d) + t*(x+y+n+d) + 1 + sqrt (1+t^2)*x ≤ _
  have hG := s.hG
  have ht := s.ht
  have hl := s.hl
  have hX := s.hX
  have hn := zero_le_one.trans s.hn
  have hd := s.hd
  have hc := s.hc
  have hw := width_sites_pos s.hl s.hG s.ht
  have hw' : 0 ≤ width (sites l G t)*log 2 := mul_nonneg hw.le (log_nonneg (by norm_num))
  have h₁ : (t+G+G*logC)*n ≤ t^2*X := by
    linarith only [s.parts.1, hw', hc, mul_nonneg hl hn,
      mul_nonneg hd hn, mul_nonneg (mul_nonneg hl hd) hn]
  have h₂ : t^2*X ≤ t*X := by
    rw [sq]; exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right ht s.ht') hX
  have h₃ : G ≤ sqrt (G^2+t^2) :=
    (le_sqrt hG (add_nonneg (sq_nonneg G) (sq_nonneg t))).mpr (le_add_of_nonneg_right (sq_nonneg t))
  unfold errCost refCost costAt
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right h₃ hy₀,
    mul_le_mul_of_nonneg_left hv hG,mul_le_mul_of_nonneg_left (add_le_add hx hy) ht,
    mul_le_mul_of_nonneg_right s.he hX,mul_nonneg ht hX,
    mul_nonneg (mul_nonneg ht hG) hX]

theorem Scales.separation (s : Scales l G t n X e Lc logC) (m : ℕ)
    {ref H₀ : ℝ} (h : H₀ ≤ ref + (l+G+t)*n) (hv : v ≤ b + n*logC)
    (hm : 100*X ≤ log (m+1)) (hm' : log (m+1) ≤ 100*X+1) :
    upperTotal m l G t H₀ Lc v (errCost l G t X b ref) + 1 <
      ref - t^2*X - (l+G+t)*n + m*H₀ +
        width (tri l G t)*log (m+1) + (1+l+G)*b := by
  obtain ⟨hcost,h₁,h₂,h₃,h₄⟩ := s.parts
  have ht := s.ht
  have hX := s.hX
  have hlog : 0 ≤ log ((m:ℝ)+1) := by linarith only [hm,hX]
  have ht2 : t^2 ≤ 1 := by nlinarith only [ht,s.ht']
  have hgain := mul_le_mul_of_nonneg_right (detour s.hl s.hl' s.hG ht2) hlog
  have hdet := mul_le_mul_of_nonneg_left hm (sq_nonneg t)
  have hl := s.hl
  have hG := s.hG
  have hpacket := mul_le_mul_of_nonneg_left hv (show 0 ≤ 1+l+G by positivity)
  dsimp only [upperTotal]
  rw [← lt_sub_iff_add_lt,← lt_sub_iff_add_lt,max_lt_iff]
  constructor
  · linarith only [hcost,h₁,h₂,hgain,hdet,hpacket,h]
  · have hw := mul_le_mul_of_nonneg_right (width_sites_le hl hG ht) hlog
    unfold common at hw
    unfold errCost
    linarith only [h₁,h₂,h₃,h₄,hgain,hdet,hw,s.ht',
      mul_le_mul_of_nonneg_left hm' ht,mul_nonneg ht hX]

lemma word_log {m : ℕ} (hm : exp (100*X) ≤ (m:ℝ)+1)
    (hm' : (m:ℝ)+1 ≤ 2*exp (100*X)) :
    100*X ≤ log (m+1) ∧ log (m+1) ≤ 100*X+1 := by
  have hm₁ : 0 < (m:ℝ)+1 := by positivity
  have h := log_le_log hm₁ hm'
  rw [log_mul (by norm_num) (exp_pos _).ne',log_exp] at h
  have hp := log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ))
  exact ⟨(le_log_iff_exp_le hm₁).mpr hm,by linarith only [h,hp]⟩

end Singmaster.Price
end

end Src279

section Src280

noncomputable section
namespace Singmaster.Price
open NumberField OAI.NumberTheory.Transcendence Arith Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ABC Cost
open Filter

open Real

structure Budget (w X TH Ξ ζ C α β logN logFmt : ℝ) (m₀ R : ℕ) : Prop where
  hx : 0 ≤ X
  ht : 0 < TH
  hw : 0 < w
  hc : 1 ≤ C
  hz : 0 < ζ
  hz' : ζ ≤ 1
  hzT : ζ * Ξ ≤ TH
  hΞ : 16 ≤ ζ/2 * Ξ
  hwide : 16 * (2*w^2+1) * (C+1) < exp (290*X)
  hm : 1 ≤ m₀
  hm' : (m₀:ℝ) ≤ 2 * exp (100*X)
  hr : exp (900*X) ≤ R
  hsize : m₀ * (1 + logFmt) ≤ ζ/2 * Ξ / 8
  hα : 0 ≤ α
  hα' : α ≤ C * TH
  hβ : β + m₀ * α ≤ 10 * Ξ
  havg : β - logN + m₀ * α ≤ -ζ * Ξ / 2

variable {w X TH Ξ ζ C α β logN logFmt : ℝ} {m₀ R : ℕ}

lemma size_of_linear {H X' C' : ℝ} {T : ℕ}
    (h : 1 ≤ H) (hsize : X' ≤ C' * H)
    (ht : 1600 * m₀ * (1+C') ≤ T) (he : ζ * Ξ = T * H / 100) :
    m₀ * (1+X') ≤ ζ/2 * Ξ / 8 := by
  have hp : 0 < H := lt_of_lt_of_le zero_lt_one h
  have hm₀ := mul_le_mul_of_nonneg_left (add_le_add h hsize) (Nat.cast_nonneg (α:=ℝ) m₀)
  have ht' := mul_le_mul_of_nonneg_right ht hp.le
  linarith only [he,hm₀,ht']

lemma precision_of_bits {H T ℓ : ℝ} {bits : ℕ}
    (hH : 0 < H)
    (hb : exp (-10*X) * T / 2 ≤ bits)
    (hl : exp (-400*X) * H ≤ ℓ) :
    exp (-410*X) * (T*H) / 2 ≤ bits * ℓ := by
  refine le_trans ?_ (mul_le_mul hb hl (by positivity) (by positivity))
  rw [show -410 * X = -10*X + -400*X by ring, exp_add]
  exact le_of_eq (by ring)

theorem Budget.localGap (b : Budget w X TH Ξ ζ C α β logN logFmt m₀ R)
    {Λ : ℝ} (hΛ : Λ ≤ (C+1)*TH) :
    2 * (m₀:ℝ)^2 * (2*w^2+1) * Λ < exp (-410*X) * TH / 2 * R := by
  have h := b.ht
  have hc : 0 ≤ C := zero_le_one.trans b.hc
  have hm := b.hm'
  calc
    _ ≤ 2 * (m₀:ℝ)^2 * (2*w^2+1) * ((C+1)*TH) :=
      mul_le_mul_of_nonneg_left hΛ (by positivity)
    _ ≤ 2 * (2 * exp (100*X))^2 * (2*w^2+1) * ((C+1)*TH) := by gcongr
    _ = 16 * (2*w^2+1) * (C+1) * (exp (100*X)^2 * TH / 2) := by ring
    _ < exp (290*X) * (exp (100*X)^2 * TH / 2) :=
      mul_lt_mul_of_pos_right b.hwide (by positivity)
    _ = exp (-410*X) * TH / 2 * exp (900*X) := by
      rw [← mul_div_assoc, ← mul_assoc, sq, ← exp_add, ← exp_add,
        div_mul_eq_mul_div, mul_right_comm (exp _) TH _, ← exp_add]
      ring_nf
    _ ≤ _ := mul_le_mul_of_nonneg_left b.hr (by positivity)

variable {K Y A B : Type} [Field K] [NumberField K] [Finite Y] [Finite A] [Finite B]

theorem Budget.arch (b : Budget w X TH Ξ ζ C α β logN (log (Nat.card (Tag A B × Y))) m₀ R)
    {u : A → Y → K} {d : B → Y → K} (hd : d ≠ 0)
    (hu : ∀ v : InfinitePlace K, ∀ i x, v (u i x) ≤ exp α)
    (hv : ∀ v : InfinitePlace K, ∀ j x, v (d j x) ≤ exp (C*TH)) :
    Price.arch (stack u d) ≤ (C+1)*TH := by
  have hh : ∀ v : InfinitePlace K, ∀ x, v (stack u d x) ≤ exp (C*TH) := by
    rintro v ⟨_|(i|j),x⟩
    · simpa [stack] using (exp_pos (C*TH)).le
    · exact (hu v _ _).trans (exp_le_exp.mpr b.hα')
    · exact hv v j x
  have hlog := log_natCast_nonneg (Nat.card (Tag A B × Y))
  have hm : 1 ≤ (m₀:ℝ) := by exact_mod_cast b.hm
  have ht := b.ht
  have hsz := (le_mul_of_one_le_left (by linarith only [hlog] :
    0 ≤ 1 + log (Nat.card (Tag A B × Y))) hm).trans b.hsize
  refine le_trans (arch_bound (stack_ne_zero u hd) hh) ?_
  linarith only [hsz,b.hzT,ht]

lemma Budget.wordSize {Y : Type} [Finite Y] [Nonempty Y] {m : ℕ}
    (b : Budget w X TH Ξ ζ C α β logN (log (Nat.card Y)) m₀ R)
    (h : 0 < m) (hm : m ≤ m₀) :
    log (Nat.card (Fin m × (Fin m → Y))) ≤ ζ/2 * Ξ / 8 := by
  rw [word_size Y h]
  refine le_trans ?_ b.hsize
  have hm' : (m:ℝ) ≤ m₀ := by exact_mod_cast hm
  calc
    _ ≤ m * (1 + log (Nat.card Y)) := by
      have hp := log_le_sub_one_of_pos (by positivity : 0 < (m : ℝ))
      linarith only [hp]
    _ ≤ _ := mul_le_mul_of_nonneg_right hm' (add_nonneg zero_le_one (log_natCast_nonneg _))

end Singmaster.Price
end

end Src280

section Src281

noncomputable section
namespace Singmaster.Price
open NumberField OAI.NumberTheory.Transcendence Arith Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ABC Cost
open Filter

open Real MvPolynomial

variable {K X A B σ H₀ : Type} [Field K] [NumberField K] [Finite X]

def Words (H : ColdPrice K) (M : Plane) (L : Layout Plane X)
    (m₀ : ℕ) (Lc : ℝ) (U C : X → K) : Prop :=
  U ≠ 0 ∧ ∀ m : ℕ, 0 < m → m ≤ m₀ →
    H.val (wave L M m) (markedTensor m U C) ≤ ↑(m * H.real L U + Lc)

omit [NumberField K] [Finite X] in
lemma castRows_sub (u d : A → X → 𝓞 K) : castRows (u - d) = castRows u - castRows d := by
  funext i x
  rfl

omit [NumberField K] [Finite X] in
lemma cast_stack_aux (u : A → X → 𝓞 K) :
    algebraMap (𝓞 K) K ∘ stack u (0 : B → X → 𝓞 K) =
    stack (castRows u) (0 : B → X → K) := by
  funext y
  rcases y with ⟨_|(i|j),x⟩ <;> rfl

omit [NumberField K] [Finite X] in
lemma cast_stack_true (c : B → X → 𝓞 K) :
    algebraMap (𝓞 K) K ∘ stack (0 : A → X → 𝓞 K) c =
    stack (0 : A → X → K) (castRows c) := by
  funext y
  rcases y with ⟨_|(i|j),x⟩ <;> rfl

variable [Fintype A] [Finite B] [Finite H₀]
  {L : Layout Plane X} {M : Plane} {H : ColdPrice K}

theorem Coherent.taylor_words (hH : Coherent H) {P : Finset Nat.Primes}
    {s : Finset Plane} {Z TH Ξ ζ C α β : ℝ} {J q n m₀ N : ℕ}
    (S : Finset (σ →₀ ℕ)) (hS : ∀ i : σ →₀ ℕ, i.degree ≤ J → i ∈ S)
    (ord : H₀ → σ →₀ ℕ) (hn : ∀ h, n ≤ q * (J + 1 - (ord h).degree))
    (z : A → σ → 𝓞 K) (x₀ : B → σ → 𝓞 K)
    (U : A → X → 𝓞 K) (V : B → X → 𝓞 K)
    (F G : X → MvPolynomial σ (𝓞 K))
    (hL : L.supp ⊆ s) (hM : M ∈ s)
    (b : Budget (Flat.width s) Z TH Ξ ζ C α β (log N)
      (log (Nat.card (Tag (A × ↥S) (B × H₀) × X))) m₀ P.card)
    (hd : jet x₀ ord V (F-G) ≠ 0)
    (hu : ∀ v : InfinitePlace K, ∀ i x, v (castRows
      (jet z (fun h : ↥S => h.val) U (F-G)) i x) ≤ exp α)
    (hv : ∀ v : InfinitePlace K, ∀ j x, v (castRows (jet x₀ ord V (F-G)) j x) ≤ exp (C*TH))
    (hc : ∀ v : InfinitePlace K, ∀ j x, v (castRows (jet x₀ ord V F) j x) ≤ exp β)
    (hnz : N ≠ 0) (he : ∀ j x, ∃ d : 𝓞 K, castRows (jet x₀ ord V G) j x = (N : K) * d)
    (hplaces : ∀ v : FinPlace K, v.resPrime ∈ P →
      exp (-410*Z) * TH / 2 ≤ n * log v.resPrime.val ∧ ∀ a : B, ∃ i : A, ∃ c : 𝓞 K,
        (∀ j, x₀ a j - z i j ∈ (v.asIdeal ^ v.e)^q) ∧
        (∀ x, V a x - U i x * c ∈ (v.asIdeal ^ v.e)^n)) :
    Words H M (stackL L M (A × ↥S) (B × H₀)) m₀ (1+300*(Flat.width s + 1)/(ζ/2))
      (algebraMap (𝓞 K) K ∘ stack (jet z (fun h : ↥S => h.val) U (F-G)) 0)
      (algebraMap (𝓞 K) K ∘ stack 0 (jet x₀ ord V F)) := by
  have hz := b.ht
  have hgap := b.localGap (b.arch (castRows_ne hd) hu hv)
  obtain ⟨h₁,h₂⟩ := hH.cheap_taylor S hS ord hn z x₀ U V (F-G)
    (by exact_mod_cast b.hm) (by positivity) hL hM b.hw hgap hd hplaces
  rw [cast_stack_aux,cast_stack_true]
  refine ⟨h₁, ?_⟩
  obtain ⟨x,_⟩ := Function.ne_iff.mp h₁
  let : Nonempty (Tag (A × ↥S) (B × H₀) × X) := ⟨x⟩
  rw [← jet_sub x₀ ord V,castRows_sub] at h₂
  intro m hm hm'
  exact hH.word_of_divisible hm' hL hM (half_pos b.hz) (by linarith only [b.hz']) b.hΞ
    (b.wordSize hm hm') b.hα b.hβ (fun i y => (jet z (fun h : ↥S => h.val) U (F-G) i y).property)
    (fun j y => (jet x₀ ord V F j y).property) hu hc hnz he
    (by linarith only [b.havg,b.hΞ]) h₂

end Singmaster.Price
end

end Src281

section Src282

noncomputable section
namespace Singmaster.Price
open NumberField OAI.NumberTheory.Transcendence Arith Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ABC Cost
open Filter

open Real Flat
open scoped Classical

variable {C α D E δ J P O B V K F : Type}
  [Finite C] [Finite α] [Finite D] [Finite E] [Finite δ] [Finite J]
  [Finite O] [Finite B] [Fintype V] [Field F] {R : UpperPrice F}
  {l G t n X e Lc logC d : ℝ} {m cap : ℕ}

def BoardCaps (V : Type) [Finite V] (α : Type) [Finite α] (n X e d : ℝ)
    (Z : Bare C B D E δ J O → F) : Prop :=
  ∀ i, CutRank (sheetL C B D E δ J (B × O)) Z i
    (cutCaps (log (Nat.card α)) (log (Nat.card δ)) (log (Nat.card D))
      d (log (Nat.card B)) (log (Nat.card V)) n X e i)

lemma scaled_error (s : Scales l G t n X e Lc logC)
    (hb : Barycentric R (common l G t) cap 1)
    (hf : Nat.card (Bare C B D E δ J O) ≤ cap)
    (hx : log (Nat.card α) ≤ X) (hy : log (Nat.card δ) ≤ G/2 * X)
    (hv : log (Nat.card V) ≤ log (Nat.card B) + n * logC)
    {Z : Bare C B D E δ J O → F} (hr : BoardCaps V α n X e d Z) (f : D → α) :
    R.Cheap (withPacket l G t C α D E δ J O B) (restore f Z)
      (errCost l G t X (log (Nat.card B)) (refCost l G t
        (log (Nat.card α)) (log (Nat.card δ)) (log (Nat.card D)) d)) := by
  have h := four_cuts hb s.hl s.hG s.ht le_rfl hf hr
  exact (restore_cheap f h).mono (s.error _ _ hx hy (log_natCast_nonneg _) hv)

variable [Field K] [Fintype P] [NeZero m] [Nonempty B]
  {U Z : Sheet C α D E δ J P → 𝓞 K} {C₀ : Sheet C α D E δ J O → 𝓞 K}
  {H : ColdPrice K} {ρ : 𝓞 K →+* F}

abbrev FocusSim (R : UpperPrice F) (l G t : ℝ) (m cap : ℕ)
    (H : ColdPrice K) (ρ : 𝓞 K →+* F)
    (U : Sheet C α D E δ J P → 𝓞 K) (C₀ : Sheet C α D E δ J O → 𝓞 K) :=
  Simultaneous R (common l G t) cap 1 H ρ
    (fun _ : Unit => reviewed l G t m C α D E δ J P O)
    (fun _ => focus m U C₀)

theorem comparison (s : Scales l G t n X e Lc logC)
    (hSim : FocusSim R l G t m cap H ρ U C₀)
    (hword : Words H (coords l G t .M) (landed l G t C α D E δ J P)
      (m+1) Lc ((algebraMap (𝓞 K) K) ∘ U) ((algebraMap (𝓞 K) K) ∘ Z))
    (hu : H.val (landed l G t C α D E δ J P) ((algebraMap (𝓞 K) K) ∘ U) ≤
      ↑(refCost l G t (log (Nat.card α)) (log (Nat.card δ)) (log (Nat.card D)) d +
        (l+G+t)*n))
    (hc : ↑(refCost l G t (log (Nat.card α)) (log (Nat.card δ)) (log (Nat.card D)) d -
        t^2*X - (l+G+t)*n) ≤ H.val (landed l G t C α D E δ J O) ((algebraMap (𝓞 K) K) ∘ C₀))
    (hm : exp (100*X) ≤ (m:ℝ)+1) (hm' : (m:ℝ)+1 ≤ 2 * exp (100*X))
    (hf : Nat.card (Bare C B D E δ J O) ≤ cap)
    (hf' : Nat.card (RX m C α D E δ J P O) * (Nat.card B)^2 ≤ cap)
    (hx : log (Nat.card α) ≤ X) (hy : log (Nat.card δ) ≤ G/2 * X)
    (hv : log (Nat.card V) ≤ log (Nat.card B) + n * logC)
    (f : α → V → B → F) (g : δ → B → O → V → P → F)
    (mask : D → α) (E₁ E₂ : Bare C B D E δ J O → F)
    (h₁ : act f g (ρ ∘ U) = restore mask E₁)
    (h₂ : act f g (ρ ∘ Z) - tmul (ρ ∘ C₀) (wire B F) = restore mask E₂)
    (h₃ : BoardCaps V α n X e d E₁)
    (h₄ : BoardCaps V α n X e d E₂) : False := by
  let H₀ := H.real (landed l G t C α D E δ J P) ((algebraMap (𝓞 K) K) ∘ U)
  let b := log (Nat.card B)
  let v := log (Nat.card V)
  let ref := refCost l G t (log (Nat.card α)) (log (Nat.card δ)) (log (Nat.card D)) d
  have hur := hSim.reduce (H.val_eq_real (landed l G t C α D E δ J P) hword.1).le
  have hw (k : ℕ) (hk : 0 < k) (hk' : k ≤ m+1) :
      R.Cheap (wave (landed l G t C α D E δ J P) (coords l G t .M) k)
        (markedTensor k (ρ ∘ U) (ρ ∘ Z)) (k*H₀ + Lc) := by
    rw [←markedTensor_map]
    apply hSim.reduce
    rw [markedTensor_map]
    exact hword.2 _ hk hk'
  have hw₁ := hw m (NeZero.pos _) (Nat.le_succ _)
  have hw₂ := hw (m+1) (Nat.succ_pos _) le_rfl
  rw [Nat.cast_add,Nat.cast_one] at hw₂
  have hu₁ := scaled_error s hSim.bary hf hx hy hv h₃ mask
  have hu₂ := scaled_error s hSim.bary hf hx hy hv h₄ mask
  rw [←h₁] at hu₁
  rw [←h₂] at hu₂
  have ht := focus_wire_cheap f g s.hl s.hG (zero_le_one.trans s.hc) hu₂ hu₁ hur hw₁ hw₂
  rw [←map_focus] at ht
  have hup := hSim.recover () ht ⟨_, mem_sites _ _ _ .A⟩ (reviewed_supp ..)
    (mem_sites _ _ _ .A) (mem_sites _ _ _ .T) (width_sites_le s.hl s.hG s.ht) hf'
  rw [map_focus,dist_AT s.hl s.hG] at hup
  have hlo := focus_lower H.toPrice m hword.1 hc
  have hle := (add_le_add hlo le_rfl).trans hup
  rw [← WithBot.coe_add,WithBot.coe_le_coe] at hle
  rw [H.val_eq_real _ hword.1,WithBot.coe_le_coe] at hu
  have ⟨hlog,hlog'⟩ := word_log hm hm'
  exact (s.separation m hu hv hlog hlog').not_ge hle

end Singmaster.Price
end

end Src282

section Src283

noncomputable section
namespace Singmaster.Price
open NumberField OAI.NumberTheory.Transcendence Arith Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ABC Cost
open Filter

open MvPolynomial

variable {K R α D E δ A B X σ I₁ I₂ I₃ I₄ H J : Type} [CommRing R] [CommRing K]

lemma corners_map (ρ : R →+* K)
    (v₁ : I₁ → MvPolynomial σ R) (v₂ : I₂ → MvPolynomial σ R)
    (v₃ : I₃ → MvPolynomial σ R) (v₄ : I₄ → MvPolynomial σ R) :
    (fun r => MvPolynomial.map ρ (corners v₁ v₂ v₃ v₄ r)) =
    corners (fun i => MvPolynomial.map ρ (v₁ i)) (fun i => MvPolynomial.map ρ (v₂ i))
      (fun i => MvPolynomial.map ρ (v₃ i)) (fun i => MvPolynomial.map ρ (v₄ i)) := by
  funext r
  simp [corners]

lemma corners_sub (v₁ : I₁ → MvPolynomial σ R) (v₂ : I₂ → MvPolynomial σ R)
    (v₃ : I₃ → MvPolynomial σ R) (F G : I₄ → MvPolynomial σ R) :
    corners v₁ v₂ v₃ F - corners v₁ v₂ v₃ G = corners v₁ v₂ v₃ (F-G) := by
  funext r
  simp [corners,mul_sub]

lemma maskCarrier_map (ρ : R →+* K) (f : D → α) (g : E → δ)
    (M : Matrix E D R) (x : α × D × E × δ) :
    ρ (maskCarrier f g M x) = maskCarrier f g (M.map ρ) x := by
  classical
  simp only [maskCarrier,apply_ite ρ,map_zero,Matrix.map_apply]

lemma maskJet_map (ρ : R →+* K) (z : A → σ → R) (ord : H → σ →₀ ℕ)
    (f : D → α) (g : E → δ) (M : A → Matrix E D R)
    (U : X → MvPolynomial σ R) :
    (fun a => ρ ∘ maskJet z ord f g M U a) =
    maskJet (fun i j => ρ (z i j)) ord f g (fun i => (M i).map ρ)
      (fun x => MvPolynomial.map ρ (U x)) := by
  funext i x
  simp only [Function.comp_apply,maskJet,jet_map,maskCarrier_map]

lemma maskJet_corners_map (ρ : R →+* K) (z : A → σ → R) (ord : H → σ →₀ ℕ)
    (f : D → α) (g : E → δ) (M : A → Matrix E D R)
    (v : J → MvPolynomial σ R) (p : I₄ → MvPolynomial σ R) :
    (fun a => ρ ∘ maskJet z ord f g M (corners v v v p) a) =
    maskJet (fun i j => ρ (z i j)) ord f g (fun i => (M i).map ρ)
      (corners (fun i => MvPolynomial.map ρ (v i)) (fun i => MvPolynomial.map ρ (v i))
        (fun i => MvPolynomial.map ρ (v i)) (fun i => MvPolynomial.map ρ (p i))) := by
  rw [maskJet_map,corners_map]

lemma cornerJets_map (ρ : R →+* K) (z : A → σ → R) (ord : H → σ →₀ ℕ)
    (v : J → MvPolynomial σ R) (a : A) (h : H) (j : J) :
    ρ ((translate (z a) (v j)).coeff (ord h)) =
      (translate (fun i => ρ (z a i)) (MvPolynomial.map ρ (v j))).coeff (ord h) := by
  rw [←coeff_map,map_translate]
  rfl

end Singmaster.Price
end

end Src283
