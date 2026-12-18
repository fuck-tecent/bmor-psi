import Conjectures.ArxivProblems.CrossingPower.Defs
import Conjectures.ArxivProblems.CrossingPower.FpAlgebra
import Conjectures.ArxivProblems.CrossingPower.FpPatchCut

noncomputable section
open scoped BigOperators Classical
open OAI.NumberTheory.Transcendence.Tensor
open Diagonal Diagonal.Patch Diagonal.Crossing
namespace CharPTensorPrice
variable {p : ℕ} [Fact p.Prime] {w s d : ℕ}
namespace ModNode
open Node
variable {α : Type} [Finite α] (f : α → List Signal) (g : α → ZMod p)
def box : Network Unit := copyNetwork (p := p) (Node.box f (fun a => (g a).val))
theorem good {k : ℕ} (hk : k ≤ 4) : (box f g).Good (legs k) :=
  copyNetwork_good (Node.good f (fun a => ((g a).val : ℤ)) hk)
theorem eval {k : ℕ} (hk : k ≤ 4) (hl : ∀ a, (f a).length = k)
    (hf : Function.Injective f) (a : α) :
    ((box f g).eval (legs k) (f a) : ZMod p) = g a := by
  rw [box, copyNetwork_eval, Node.eval f (fun a => ((g a).val : ℤ)) hk hl hf a]
  simp
 theorem small {b : ℕ} (hc : Nat.card α ≤ 2^b)
    (hf : ∀ a, ∀ x ∈ f a, Fits b x) (v) :
    ((box f g).rule v).Small (b + Nat.clog 2 p) := by
  have fit (a : α) (i : Port) : Fits b ((f a)[i.val]?.getD (0,0)) := by
    by_cases h : i.val < (f a).length
    · rw [List.getElem?_eq_getElem h]; exact hf a _ (List.getElem_mem h)
    · rw [List.getElem?_eq_none (by omega)]
      exact ⟨Nat.two_pow_pos b, Nat.two_pow_pos b⟩
  exact (FpLocalRule.copies_small _ hc (fun a i => (fit a i).1)
    (fun a i => (fit a i).2)).mono (by omega)
end ModNode

/-- Integer network realization, with its evaluation compared in the prime field. -/
def ModDecoder (l : List (Fin s)) (M : Bdy w s → Label d → ZMod p) : Prop :=
  ∃ (V : Type) (_ : Finite V) (A : Network V) (q : Dart V) (t : List (Dart V)),
    A.Good (q::t) ∧
    (∀ v, (A.rule v).Small (3*d + 2*w + Nat.clog 2 p)) ∧
    (∀ a, A.msg a q ∈ Set.range (@diag d)) ∧
    t.length = l.length ∧ Nat.card V + 1 ≤ 2*l.length ∧
    ∀ x i, (A.eval (q::t) (diag i :: l.map (encode x)) : ZMod p) = M x i
namespace ModDecoder
open Node Network
theorem leaf (k : Fin s) (g : Msg w → Label d → ZMod p) :
    ModDecoder [k] (fun x i => g (x k) i) := by
  let f (p : Msg w × Label d) := [diag p.2, send p.1]
  have inj : Function.Injective f := by
    rintro ⟨_,_⟩ ⟨_,_⟩
    simp [f,diag_inj.eq_iff,send_inj.eq_iff]
    exact fun h h' => ⟨h',h⟩
  refine ⟨Unit, inferInstance, ModNode.box f (Function.uncurry g), port 0, [port 1],
    ModNode.good _ _ (by decide : 2 ≤ 4), ModNode.small _ _ ?_ ?_,
    (fun a => ⟨(a ()).1.2,rfl⟩), rfl, by simp, fun x i => ?_⟩
  · rw [Nat.card_prod, Nat.card_prod, Nat.card_fin, Nat.card_fin, ← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · intro a b hb
    simp [f] at hb
    rcases hb with rfl|rfl
    · exact (fits_diag _).mono (by omega)
    · exact (fits_send _).mono (by omega)
  · exact ModNode.eval _ _ (by decide : 2 ≤ 4) (fun _ => rfl) inj (x k,i)

variable {l r : List (Fin s)} {L R : Bdy w s → Label d → ZMod p}

theorem fork (hL : ModDecoder l L) (hR : ModDecoder r R)
    (g : Label d → Label d → Label d → ZMod p)
    :
    ModDecoder (l ++ r) (fun x k => ∑ i, (∑ j, g i j k * R x j) * L x i) := by
  obtain ⟨V, _, A, qA, t, ha, sa, ma, ht, hn, hL⟩ := hL
  obtain ⟨W, _, B, q, u, hb, sb, mb, hu, hn', hR⟩ := hR
  let f (a : Label d × Label d × Label d) := [diag a.1, diag a.2.1, diag a.2.2]
  have inj : Function.Injective f := by
    rintro ⟨_,_,_⟩ ⟨_,_,_⟩
    simp [f,diag_inj.eq_iff]
  let C := ModNode.box f (fun a => g a.2.1 a.2.2 a.1)
  let J : C.Joint B [port 0, port 1] (port 2) [] q u :=
    ⟨ModNode.good _ _ (by decide : 3 ≤ 4), hb⟩
  let r' := u.map (right (V := Unit)) ++ []
  let I : J.graft.Joint A [left (port 0)] (left (port 1)) r' qA t := ⟨J.good,ha⟩
  have sc : ∀ v, (C.rule v).Small (3*d + 2*w + Nat.clog 2 p) := by
    refine ModNode.small _ _ ?_ ?_
    · rw [Nat.card_prod, Nat.card_prod, Nat.card_fin, ← pow_add, ← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    · intro a b hb
      simp [f] at hb
      rcases hb with rfl|rfl|rfl <;> exact (fits_diag _).mono (by omega)
  have legsEq : I.legs = left (left (port 0)) :: (t.map right ++ r'.map left) := by
    simp [Network.Joint.legs]
  refine ⟨_, inferInstance, I.graft, left (left (port 0)), t.map right ++ r'.map left,
    legsEq ▸ I.good, I.small (J.small sc sb) sa, ?_, by simp [r',ht,hu], ?_, ?_⟩
  · intro a
    exact ⟨(a (.inl (.inl ()))).1.1,rfl⟩
  · simp [Nat.card_sum]
    omega
  intro x k
  rw [← legsEq, List.map_append]
  change (I.graft.eval I.legs ([diag k] ++ l.map _ ++ r.map _) : ZMod p) = _
  rw [I.eval_graft diag diag_inj ma rfl (by simp [ht])]
  simp only [Int.cast_sum, Int.cast_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [hL, diag_swap]
  congr 1
  change (J.graft.eval J.legs ([diag k, diag i] ++ r.map _) : ZMod p) = _
  rw [← List.append_nil ([_,_] ++ _), J.eval_graft diag diag_inj mb rfl (by simp [hu])]
  simp only [Int.cast_sum, Int.cast_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [hR, diag_swap]
  congr 1
  exact ModNode.eval _ _ (by decide : 3 ≤ 4) (fun _ => rfl) inj (k,i,j)

theorem finish (h : ModDecoder (List.ofFn id) L) (g : Label d → ZMod p)
    (z : ℤ) :
    ∃ t : Piece s, t.e = z ∧ (∀ v, (t.rule v).Small (3*d + 2*w + Nat.clog 2 p)) ∧
      ∀ x : Bdy w s, (t.eval (encode x) : ZMod p) = ∑ i, g i * L x i := by
  obtain ⟨V, _, A, qA, t, ha, sa, ma, ht, hn, hL⟩ := h
  simp only [List.length_ofFn, List.map_ofFn, Function.comp_id] at ht hn hL
  let f (i : Label d) := [diag i]
  let C := ModNode.box f g
  let J : C.Joint A [] (port 0) [] qA t := ⟨ModNode.good _ _ (by decide : 1 ≤ 4), ha⟩
  have sc : ∀ v, (C.rule v).Small (3*d + 2*w + Nat.clog 2 p) := by
    refine ModNode.small _ _ ?_ ?_
    · rw [Nat.card_fin]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    · intro i b hb
      simp [f] at hb; subst b
      exact (fits_diag _).mono (by omega)
  have len : J.legs.length = s := by simp [Network.Joint.legs, ht]
  have size : Nat.card (Unit ⊕ V) ≤ 3*s := by simp [Nat.card_sum]; omega
  obtain ⟨u, hu, su, he⟩ := J.graft.to_piece J.good len (J.small sc sa) size z
  refine ⟨u,hu,su,fun x => ?_⟩
  rw [he, ← List.nil_append (List.ofFn _), ← List.append_nil ([] ++ _),
    J.eval_graft diag diag_inj ma rfl (by simp [ht])]
  simp only [Int.cast_sum, Int.cast_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [hL, diag_swap]
  congr 1
  exact ModNode.eval _ _ (by decide : 1 ≤ 4) (fun _ => rfl)
    (fun _ _ e => diag_inj (List.cons.inj e).1) i


end ModDecoder


theorem FpDecoder.realize {l : List (Fin s)} {M : Bdy w s → Label d → ZMod p}
    (h : FpDecoder l M) : ModDecoder l M := by
  induction h with
  | leaf i g => exact ModDecoder.leaf i g
  | @fork l r hd L R hL hR g ihL ihR =>
    have he : (fun x k => ∑ i, ∑ j, L x i * R x j * g i j k) =
        (fun x k => ∑ i, (∑ j, g i j k * R x j) * L x i) := by
      funext x k
      simp only [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [he]
    exact ModDecoder.fork ihL ihR g

theorem decoder_disk_proved {w s : ℕ} (hs : 0 < s)
    (hw : max 8 (Nat.clog 2 p) ≤ w) (τ : Bdy w s → ZMod p)
    (ht : FpThin τ (100*w) (List.ofFn id)) :
    ∃ t : Piece s, t.e = 0 ∧
      (∀ v, (t.rule v).Small (1000*w)) ∧
      ∀ x, (t.eval (encode x) : ZMod p) = τ x := by
  obtain ⟨rep, M, hM, he⟩ := ht
  obtain ⟨t, hzero, hsmall, ht⟩ := hM.realize.finish (fun i => τ (rep i)) 0
  refine ⟨t, hzero, fun v => (hsmall v).mono ?_, fun x => ?_⟩
  · have hp := (le_max_right 8 (Nat.clog 2 p)).trans hw
    omega
  · rw [ht]
    have hh := he x x
    have sp (y : Bdy w s) : splice (List.ofFn id) y x = y := by
      funext i
      simp [splice]
    simpa only [sp] using hh.symm
end CharPTensorPrice

