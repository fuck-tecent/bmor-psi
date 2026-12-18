import Conjectures.Cuts.Refute4998dbfc9fb34e7526642050.Part009

open MvPolynomial

namespace Port322
section Source329
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
open scoped Classical
namespace LoomGrid
variable {n m b : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private abbrev V (n m : ℕ) := Fin (n+1) × Fin (m+1)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def turn : Dart (V n m) → Dart (V n m)
  | ((i,j),0) => Fin.cases ((0,j),0) (fun i => ((i.castSucc,j),2)) i
  | ((i,j),1) => Fin.lastCases ((i,Fin.last m),1) (fun j => ((i,j.succ),3)) j
  | ((i,j),2) => Fin.lastCases ((Fin.last n,j),2) (fun i => ((i.succ,j),0)) i
  | ((i,j),3) => Fin.cases ((i,0),3) (fun j => ((i,j.castSucc),1)) j
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem turn_up_end (j : Fin (m+1)) :
    turn (n:=n) (m:=m) ((0,j),0) = ((0,j),0) := by simp [turn]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem turn_up (i : Fin n) (j : Fin (m+1)) :
    turn ((i.succ,j),0) = ((i.castSucc,j),2) := by simp [turn]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem turn_right_end (i : Fin (n+1)) :
    turn (n:=n) (m:=m) ((i,Fin.last m),1) = ((i,Fin.last m),1) := by simp [turn]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem turn_right (j : Fin m) (i : Fin (n+1)) :
    turn ((i,j.castSucc),1) = ((i,j.succ),3) := by simp [turn]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem turn_down_end (j : Fin (m+1)) :
    turn (n:=n) (m:=m) ((Fin.last n,j),2) = ((Fin.last n,j),2) := by simp [turn]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem turn_down (i : Fin n) (j : Fin (m+1)) :
    turn ((i.castSucc,j),2) = ((i.succ,j),0) := by simp [turn]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem turn_left_end (i : Fin (n+1)) :
    turn (n:=n) (m:=m) ((i,0),3) = ((i,0),3) := by simp [turn]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem turn_left (j : Fin m) (i : Fin (n+1)) :
    turn ((i,j.succ),3) = ((i,j.castSucc),1) := by simp [turn]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def grid (n m : ℕ) : Map (V n m) where
  flip := turn
  involutive := by
    rintro ⟨⟨i,j⟩,p⟩
    fin_cases p
    · cases i using Fin.cases <;> simp [turn_up, turn_down, turn_up_end]
    · cases j using Fin.lastCases <;> simp [turn_right, turn_left, turn_right_end]
    · cases i using Fin.lastCases <;> simp [turn_down, turn_up, turn_down_end]
    · cases j using Fin.cases <;> simp [turn_left, turn_right, turn_left_end]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem flip : (grid n m).flip = turn := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem connected : (grid n m).Preconn := by
  have h (i j) : (grid n m).Reach (0,0) (i,j) := by
    induction i using Fin.induction with
    | zero =>
      induction j using Fin.induction with
      | zero => exact Map.Reach.refl _
      | succ j ih =>
        apply ih.trans
        simpa [flip, turn_right] using (grid n m).reach_flip ((0,j.castSucc),1)
    | succ i ih =>
      apply ih.trans
      simpa [flip, turn_down] using (grid n m).reach_flip ((i.castSucc,j),2)
  exact fun (i,j) (i',j') => (h i j).symm.trans (h i' j')
section
open Map
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem cell_glue (u r d l : Plane) (closed : u + r + d + l = 0)
    (X : List Plane) (h : X.sum = r) :
    (u :: (X ++ [d])).sum + l = 0 ∧
    area [u,r,d,l] + area X = area (u :: (X ++ [d])) := by
  refine ⟨by simpa [h, ← add_assoc], ?_⟩
  change area ([u,r,d] ++ [l]) + _ = _
  rw [area_append_closed _ _ (by simpa [← add_assoc])]
  simp [area_cons, area_append, area_nil, wedge_zero, h, add_comm, add_left_comm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem row_sweep (u r d l : Fin (m+1) → Plane)
    (closed : ∀ j, u j + r j + d j + l j = 0)
    (adjacent : ∀ j : Fin m, l j.succ = - r j.castSucc)
    (right : r (Fin.last m) = 0) :
    (List.ofFn u ++ (List.ofFn d).reverse).sum + l 0 = 0 ∧
    ∑ j, area [u j,r j,d j,l j] = area (List.ofFn u ++ (List.ofFn d).reverse) := by
  induction m with
  | zero =>
    simpa [List.ofFn_succ, area_nil] using cell_glue _ _ _ _ (closed 0) [] right.symm
  | succ m ih =>
    obtain ⟨hs,ha⟩ := ih (u <| Fin.succ ·) (r <| Fin.succ ·) (d <| Fin.succ ·) (l <| Fin.succ ·)
      (fun j => closed _) (fun j => adjacent j.succ) right
    rw [adjacent, Fin.castSucc_zero, ← sub_eq_add_neg, sub_eq_zero] at hs
    rw [List.ofFn_succ, List.ofFn_succ (f:=d), List.reverse_cons, List.cons_append,
      ← List.append_assoc, Fin.sum_univ_succ, ha]
    exact cell_glue _ _ _ _ (closed 0) _ hs
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem area_prefix {t : ℕ} (f : Fin t → Plane) (hb : b ≤ t)
    (h : ∀ j, b ≤ j.val → f j = 0) :
    area (List.ofFn f) = area (List.ofFn (fun j => f (Fin.castLE hb j))) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hb
  have he : List.ofFn (fun j => f (Fin.natAdd b j)) = List.replicate k 0 := by
    refine List.eq_replicate_iff.mpr ⟨by simp, ?_⟩
    rintro x hx
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hx
    exact h _ (Nat.le_add_right ..)
  rw [List.ofFn_add, he, area_append]
  simp [area_replicate_zero, wedge_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def start (hb : b ≤ m+1) (k : Fin b) : V n m :=
  (0, Fin.castLE hb k)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem disk (hb : b ≤ m+1) :
    (grid n m).Disk (List.ofFn fun k : Fin b => (start hb k,0)) := by
  intro u hu
  let A (i) (p) := area (List.ofFn fun j => u ((i,j),p))
  have off (i j) {p : Port} (hp : p ≠ 0) :
      ((i,j),p) ∉ List.ofFn (fun k => (start (n:=n) hb k,0)) := by
    simp [Ne.symm hp]
  have hrow (i) : ∑ j, vertexArea u (i,j) = A i 0 - A i 2 := by
    have left := hu.zero ((i,0),3) (off _ _ (by decide)) (by simp [flip, turn_left_end])
    have right := hu.zero ((i,Fin.last m),1) (off _ _ (by decide)) (by simp [flip, turn_right_end])
    obtain ⟨hs,ha⟩ := row_sweep
      (fun j => u ((i,j),0)) (fun j => u ((i,j),1))
      (fun j => u ((i,j),2)) (fun j => u ((i,j),3))
      (fun j => by simpa [Fin.sum_univ_four] using hu.sum (i,j))
      (fun j => by simpa [flip, turn_right] using hu.neg ((i,j.castSucc),1) (off _ _ (by decide))) right
    rw [left, add_zero, List.sum_append] at hs
    rw [area_append_closed _ _ hs, area_reverse] at ha
    rw [sub_eq_add_neg]
    exact ha
  have hstep (i : Fin n) : A i.succ 0 = A i.castSucc 2 := by
    unfold A
    rw [← area_map_neg (List.ofFn fun j => u ((i.castSucc,j),2)), List.map_ofFn]
    exact congrArg (area ∘ List.ofFn) (funext (fun j => by
      simpa [flip, turn_down] using hu.neg ((i.castSucc,j),2) (off _ _ (by decide))))
  have hlast : A (Fin.last n) 2 = 0 := by
    unfold A
    rw [area_prefix _ (Nat.zero_le _) (fun j _ =>
      hu.zero _ (off _ _ (by decide)) (by simp [flip, turn_down_end]))]
    simp [area_nil]
  rw [totalArea_eq, Fintype.sum_prod_type, List.map_ofFn]
  simp_rw [hrow]
  rw [Finset.sum_sub_distrib, Fin.sum_univ_succ,
    Fin.sum_univ_castSucc (fun i => A i 2), hlast, add_zero]
  simp_rw [hstep]
  rw [add_sub_cancel_right]
  apply area_prefix _ hb
  intro j hj
  apply hu.zero _ _ (by simp [flip, turn_up_end])
  intro he
  obtain ⟨k,he⟩ := List.mem_ofFn.mp he
  have hj' : Fin.castLE hb k = j := congrArg (fun x => x.1.2) he
  subst j
  exact Nat.not_lt_of_ge hj k.isLt
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def terminal (b : ℕ) (v : V n m) : Option (Fin b) :=
  if h : v.1 = 0 ∧ v.2.val < b then some ⟨v.2,h.2⟩ else none
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem terminal_iff (hb : b ≤ m+1) (v : V n m) (k : Fin b) :
    terminal b v = some k ↔ v = start hb k := by
  constructor
  · unfold terminal
    split
    · rintro h
      obtain rfl := Option.some.inj h
      exact Prod.ext (by rename_i h'; exact h'.1) rfl
    · simp
  · rintro rfl
    simp [terminal, start]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem panel (hb : b ≤ m+1) : (grid n m).Panel (terminal b) where
  preconn := connected
  each k := by simp [terminal_iff hb]
  stub := by
    rintro ⟨i,j⟩ h
    simp [terminal] at h
    simp [h.1, flip, turn_up_end]
  disk_of r hr := by
    rw [show r = start hb from funext (fun k => (terminal_iff hb _ _).mp (hr k))]
    exact disk hb
variable {α : Type} {lab : α → Fin b → Bool} {wt : α → ℤ}
  (L : RealizationLoom lab wt n m)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private abbrev State (v : V n m) :=
  {q : Bool × L.Word // L.ok v.1 v.2 q.1 q.2}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def name {X : Type} [Finite X] (x : X) : ℕ := Finite.equivFin X x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem name_lt {X : Type} [Finite X] (x : X) : name x < Nat.card X :=
  (Finite.equivFin X x).isLt
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem name_inj {X : Type} [Finite X] : Function.Injective (name (X:=X)) :=
  Fin.val_injective.comp (Finite.equivFin X).injective
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def label {v : V n m} (s : State L v) (p : Port) : ℕ :=
  let _finiteLocal := L.finite
  if p = 0 ∨ p = 2 then name s.val.2 else name s.val.1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def rule (v : V n m) : LocalRule where
  state := State L v
  finite := by
    let := L.finite
    infer_instance
  msg := fun s p => (label L s p, label L s p)
  wt := fun s => if v = (0,0) then L.score s.val.2 else 1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def slab : Slab b where
  V := V n m
  G := grid n m
  terminal := terminal b
  panel := panel L.le
  rule := rule L
  bit := fun _ s => L.bit s.val.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def run (a : α) : ∀ v, State L v :=
  fun v => ⟨(L.row a v.1, L.col a v.2), L.valid a _ _⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem run_inj : Function.Injective (run L) := by
  intro a b h
  apply L.inj
  funext i
  exact congrArg (fun s => s.val.1) (congrFun h (i,0))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def valid (u : ∀ v, State L v) : Prop :=
  (grid n m).Match (LocalRule.messages (rule L) u)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem valid_run (a : α) : valid L (run L a) := by
  rintro ⟨⟨i,j⟩,p⟩
  rw [flip]
  fin_cases p
  · cases i using Fin.cases <;> simp only [Fin.reduceFinMk, turn_up, turn_up_end] <;> rfl
  · cases j using Fin.lastCases <;> simp only [Fin.reduceFinMk, turn_right, turn_right_end] <;> rfl
  · cases i using Fin.lastCases <;> simp only [Fin.reduceFinMk, turn_down, turn_down_end] <;> rfl
  · cases j using Fin.cases <;> simp only [Fin.reduceFinMk, turn_left, turn_left_end] <;> rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem range_of_valid {u : ∀ v, State L v} (h : valid L u) :
    u ∈ Set.range (run L) := by
  let := L.finite
  let x i := (u (i,0)).val.1
  let y j := (u (0,j)).val.2
  have hx (i j) : (u (i,j)).val.1 = x i := by
    induction j using Fin.induction with
    | zero => rfl
    | succ j ih =>
      rw [← ih]
      apply name_inj
      have he := h ((i,j.castSucc),1)
      rw [flip, turn_right] at he
      exact congrArg Prod.fst he
  have hy (i j) : (u (i,j)).val.2 = y j := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih =>
      rw [← ih]
      apply name_inj
      have he := h ((i.castSucc,j),2)
      rw [flip, turn_down] at he
      exact congrArg Prod.fst he
  obtain ⟨a,hx',hy'⟩ := L.onto x y (by
    intro i j
    rw [← hx i j, ← hy i j]
    exact (u (i,j)).property)
  exact ⟨a, funext (fun (i,j) => Subtype.ext (Prod.ext
    ((congrFun hx' i).trans (hx i j).symm)
    ((congrFun hy' j).trans (hy i j).symm)))⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem term_run (x : Fin b → Bool) (a : α) :
    (∀ v k, (slab L).terminal v = some k → (slab L).bit v (run L a v) = x k)
    ↔ lab a = x := by
  change (∀ v : V n m, ∀ k, terminal b v = some k → L.bit (L.col a v.2) = x k) ↔ _
  simp_rw [terminal_iff L.le]
  exact ⟨fun h => funext (fun k => (L.bit_col a k).symm.trans (h _ k rfl)),
    by rintro rfl v k rfl; exact L.bit_col a k⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem weight_run (a : α) :
    ∏ᶠ v, ((slab L).rule v).wt (run L a v) = wt a := by
  change ∏ᶠ v : V n m, (if v = (0,0) then L.score (L.col a v.2) else 1) = _
  rw [finprod_eq_single _ (0,0) (fun _ hv => ite_eq_right hv), ite_eq_left rfl]
  exact L.score_col a _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem push_sum {X Y : Type} {f : X → ℤ} {g : Y → ℤ}
    {e : Y → X} (he : Function.Injective e)
    (hz : ∀ x, x ∉ Set.range e → f x = 0)
    (hv : ∀ y, f (e y) = g y) :
    ∑ᶠ x, f x = ∑ᶠ y, g y := by
  rw [← funext hv, ← finsum_mem_range he, finsum_mem_def]
  refine finsum_congr (fun x => ?_)
  by_cases h : x ∈ Set.range e <;> simp [h, hz]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem value (x : Fin b → Bool) :
    (slab L).value x = ∑ᶠ a, if lab a = x then wt a else 0 := by
  rw [Slab.value]
  apply push_sum (run_inj L)
  · exact fun u hu => ite_eq_right (fun h => hu (range_of_valid L h.1))
  · intro a
    rw [term_run L x a, weight_run L a]
    simp only [show (slab L).G.Match (LocalRule.messages (slab L).rule (run L a)) from valid_run L a,
      true_and]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem small {w : ℕ} (h : Nat.card L.Word ≤ 2^w) :
    (slab L).Small ((n+1)*(m+1)) (w+1) where
  size := by
    change Nat.card (V n m) ≤ _
    simp [V]
  small (v : V n m) := by
    let := L.finite
    have hl (s : State L v) (p : Port) : label L s p < 2^(w+1) := by
      unfold label
      split
      · exact (name_lt _).trans_le (h.trans (Nat.pow_le_pow_right (by decide) (by omega)))
      · exact (name_lt _).trans_le (by
          have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ w+1 by omega)
          simpa [Nat.card_eq_fintype_card] using this)
    refine ⟨?_, hl, hl, ?_⟩
    · calc
        Nat.card (State L v) ≤ Nat.card (Bool × L.Word) :=
          Nat.card_le_card_of_injective _ Subtype.val_injective
        _ = 2 * Nat.card L.Word := by rw [Nat.card_prod]; simp [Nat.card_eq_fintype_card]
        _ ≤ _ := by rw [pow_succ']; exact Nat.mul_le_mul_left _ h
    · intro (s : State L v)
      change |if v = (0,0) then L.score s.val.2 else 1| ≤ 1
      split
      · have := L.small s.val.2
        rw [abs_le]
        omega
      · simp
end LoomGrid
open LoomGrid in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Codec.Fast.slab {α : Type} {c : Codec α} {w k b : ℕ} (h : c.Fast w k)
    {lab : α → Fin b → Bool} (hl : (Codec.word (Fin b)).Easy w c.src k lab)
    {wt : α → ℤ} (hw : Digits w c.src k wt) (hs : ∀ a, |wt a| ≤ 1) :
    ∃ s : Slab b, s.Small ((b+k+6)^4) (w+10) ∧
      ∀ x, s.value x = ∑ᶠ a, if lab a = x then wt a else 0 := by
  have hs' (a) : (wt a).natAbs ≤ 1 := by
    have := abs_le.mp (hs a)
    omega
  let m := (2+b+1)*(k+1)
  have hb : b ≤ m+1 := by unfold m; rw [Nat.mul_succ]; omega
  have hm : k + (2+b)*k ≤ m+1 := by unfold m; rw [Nat.mul_succ, Nat.succ_mul (2+b)]; omega
  obtain ⟨L,hL⟩ := h.loom hl hw hs' hb hm
  refine ⟨_, (small L hL).mono ?_ (by omega), value L⟩
  have hn : 2+c.len+m+1 ≤ (b+k+6)^2 :=
    calc
      _ ≤ (2+b+2)*(k+2) := by
        have := h.len_le
        unfold m
        rw [Nat.mul_succ _ (k+1), Nat.succ_mul (2+b+1)]
        omega
      _ ≤ _ := by rw [pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
  rw [show 4 = 2+2 from rfl, pow_add]
  exact Nat.mul_le_mul hn (by omega)
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end Source329
section Source330
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
namespace PhaseA
open Classical
variable {s : Scale}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private abbrev p := (10:ℕ)^1300
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private abbrev z := peak + 10^10
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem arity_pos (s : Scale) : 0 < s.arity :=
  (Nat.mul_pos s.L_pos s.n_pos).trans_le (Nat.le_add_left ..)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem arity_bound (s : Scale) : s.arity ≤ s.B z := by
  exact ExplicitEstimates.estPhaseA42 s (s.header_len)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem total (s : Scale) : ∑ _ : s.pid, s.arity ≤ s.N * s.B z := by
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul,
    show Fintype.card s.pid = s.N by simp [Scale.pid, Scale.N]]
  exact Nat.mul_le_mul_left _ (arity_bound s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem calls (s : Scale) : Fintype.card s.Call ≤ 2^(s.N * s.B z) := by
  have h : Fintype.card s.Wiring ≤ Fintype.card (s.pid → s.Cables) :=
    Fintype.card_le_of_injective _ Subtype.val_injective
  simp only [Scale.pid, Scale.Cables, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h
  rw [Fintype.card_prod, Fintype.card_fin]
  refine (Nat.mul_le_mul_left _ h).trans ?_
  change (s.D+1)*(((2^s.n)^s.L)^s.N) ≤ _
  exact ExplicitEstimates.estPhaseA56 s
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private abbrev Comp (slab : Slab s.arity) :=
  Grammar.Compression s z 100 (fun _ : Unit => slab)
variable {slab : Slab s.arity} (c : Comp slab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private abbrev bus : Bus s where
  D := c.D
  finite := c.finite
  kit := c.kit ()
  gate := c.costGate
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem small : (bus c).Small where
  dim := c.dim
  rows := (c.tiny _).records
  charge := (c.tiny _).charge
  slope := c.slope
  limit := c.limit
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem bounded : (bus c).Bounded := by
  intro x t ht
  obtain ⟨size,lo,hi⟩ :=
    c.bounds _ (total s) _ _ (s.shift_nonpos t.1.1) t.2 ht
  exact ⟨size.trans (by exact ExplicitEstimates.estPhaseA79 s), lo, hi⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def Works (slab : Slab s.arity) (F : Host s) : Prop :=
  ∀ u, slab.value (s.ask u) = F.run u
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem sum_host {F : Host s} (h : Works slab F) (x : s.Input) :
    F.val x = ∑ a : s.Call, (2 : ℝ) ^ s.shift a.1 *
      ((∏ p, slab.value (s.query x a p) : ℤ) : ℝ) := by
  unfold Works at h
  rw [Fintype.sum_prod_type]
  simp only [Host.val, Host.pinCounts, finsum_eq_sum_of_fintype, Int.cast_sum, Finset.mul_sum,
    Scale.query, h]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem near [SparseGenus] {F : Host s} (h : Works slab F) (x : s.Input) :
    Near (1/4) (F.val x) ((bus c).loom.val x) := by
  rw [sum_host h x, (bus c).loom_val (bounded c) (bus c).correct,
    show (1/4 : ℝ) = err 2 by norm_num [err]]
  exact Near.sum_budget
    (fun a _ => c.near _ (total s) (s.query x a) _ (s.shift_nonpos a.1))
    (by rw [Finset.card_univ]; exact calls s)
    (by exact ExplicitEstimates.estPhaseA100 s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem ask_easy (w k : ℕ) :
    (Codec.word (Fin s.arity)).Easy w s.invocCodec.src k s.ask := by
  have hr : s.invocCodec.Easy w s.invocCodec.src k id := .id _
  intro t
  change Bit _ _ _ (fun u => s.ask u t)
  rcases s.terminal_cases t with ⟨a,rfl⟩ | ⟨i,j,rfl⟩
  · simp_rw [s.ask_early]
    exact hr.fst _
  · simp_rw [s.ask_cable]
    exact hr.snd.apply i j
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem ask_sum (F : Host s) (u : s.Invoc) :
    (∑ v : s.Invoc, if s.ask v = s.ask u then F.run v else 0) = F.run u := by
  simp [s.ask_inj.eq_iff]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem host_slab {F : Host s} (h : F.Fast) :
    ∃ a : Slab s.arity, a.Small (s.B p) (s.B 100) ∧ Works a F := by
  obtain ⟨a,hs,hv⟩ := (s.fast_invocCodec.mono (by exact ExplicitEstimates.estPhaseA119 s)).slab
    (ask_easy _ _) h.digits (fun _ => h.bound ..)
  refine ⟨a, hs.mono (by exact ExplicitEstimates.estPhaseA121 s (arity_bound s)) (by exact ExplicitEstimates.estPhaseA121b s), fun u => ?_⟩
  rw [hv, finsum_eq_sum_of_fintype]
  exact ask_sum F u
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem final [SparseGenus] [HasMeso] : CompressionImpliesPhaseA := by
  intro compress
  obtain ⟨T,h⟩ := compress p z 100 le_rfl
  use T
  intro s hs F hf
  obtain ⟨a,small_a,ha⟩ := host_slab hf
  obtain ⟨c⟩ : Nonempty (Comp a) :=
    h s hs _ (fun _ => arity_pos s) (fun _ => small_a)
  obtain ⟨A,sa,fa,v⟩ := Loom.exists_soup ((small c).fast) ((bus c).regular (bus c).correct)
  exact ⟨A,sa,fa,fun x => by rw [v]; exact near c ha x⟩
end PhaseA
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem CompressionImpliesPhaseA.assemblyStep [SparseGenus] [HasMeso] :
    CompressionImpliesPhaseA := PhaseA.final
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end Source330
end Port322
namespace Port322
section Source331
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut
open Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem jobTotalApply {X M : Type} [AddCommMonoid M] (f : X → M) (m : Multiset X) :
    Jobs.total f m = (m.map f).sum := rfl
namespace Sparse
variable {C : Type} {n b : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def summary (f : Fin n → C × Signed b) : C → ℤ :=
  ∑ i, postAt (f i).1 (f i).2.val
variable [LinearOrder C]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Sorted (f : Fin n → C × Signed b) : Prop :=
  (∀ i, (f i).2.val ≠ 0) ∧ StrictMono (fun i => (f i).1)
namespace Sorted
variable {f : Fin n → C × Signed b}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem read (hf : Sorted f) (i : Fin n) :
    summary f (f i).1 = (f i).2.val := by
  have h := hf.2.injective
  simp only [summary, Finset.sum_apply, postAt_apply]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [ite_eq_left rfl]
  · exact fun j _ hji => ite_eq_right fun e => hji (h e.symm)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def index (hf : Sorted f) (q : C → ℤ) (hq : summary f = q) :
    Fin n ≃o {a // q a ≠ 0} := by
  let g (i : Fin n) : {a // q a ≠ 0} :=
    ⟨(f i).1, by rw [← hq, hf.read]; exact hf.1 i⟩
  have hg : StrictMono g := fun _ _ h => hf.2 h
  exact hg.orderIsoOfSurjective _ (by
    intro a; by_contra hn
    apply a.property
    rw [← congrFun hq a.val]
    simp only [summary, Finset.sum_apply, postAt_apply]
    exact Finset.sum_eq_zero fun i _ => ite_eq_right fun e => hn ⟨i, Subtype.ext e.symm⟩)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem load_eq (hf : Sorted f) : load (summary f) = n :=
  (Nat.card_congr (hf.index _ rfl).symm.toEquiv).trans (Nat.card_fin _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unique {g : Fin n → C × Signed b} (hf : Sorted f) (hg : Sorted g)
    (he : summary f = summary g) : f = g := by
  have : hf.index _ he = hg.index _ rfl := Subsingleton.elim _ _
  funext i
  have e : (f i).1 = (g i).1 := congrArg (fun e => (e i).val) this
  refine Prod.ext e (Subtype.ext ?_)
  rw [← hf.read, ← hg.read, he, e]
end Sorted
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_sorted [Finite C] (q : C → ℤ) (hn : load q = n)
    (hq : ∀ a, (q a).natAbs ≤ 2^b) :
    ∃ f : Fin n → C × Signed b, Sorted f ∧ summary f = q := by
  let := Fintype.ofFinite C
  let e : Fin n ≃o {a // q a ≠ 0} :=
    Fintype.orderIsoFinOfCardEq _ (Nat.card_eq_fintype_card.symm.trans hn)
  let f (i : Fin n) := ((e i).val, (⟨q (e i), hq _⟩ : Signed b))
  have hf : Sorted f := ⟨fun i => (e i).property, fun _ _ h => e.strictMono h⟩
  refine ⟨f, hf, ?_⟩
  funext a
  by_cases ha : q a ≠ 0
  · obtain ⟨i, hi⟩ := e.surjective ⟨a, ha⟩
    have : (e i).val = a := congrArg Subtype.val hi
    rw [← this]
    exact hf.read i
  · rw [not_ne_iff.mp ha]
    simp only [summary, Finset.sum_apply, postAt_apply]
    exact Finset.sum_eq_zero fun i _ => ite_eq_right fun (he : a = (e i).val) =>
      ha (he.symm ▸ (e i).property)
end Sparse
variable (s : Scale)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev width := s.B 1000
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev fuel := s.B (10^200)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Starter extends Soup s where
  small : toSoup.SmallA
  data : toSoup.FastData (width s) (fuel s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev block := s.B (10^950)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev packetLimit := s.B (10^960)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev amountFuel := s.B (10^220)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def quota := 3 * (s.N * s.B (peak-gap))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Index := Fin (packetLimit s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Slots {s : Scale} (n : Index s) := Fin (n.val+1)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Extra := Option Bool
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def extra (c e ne : ℤ) : Extra → ℤ
  | none => c
  | some true => e
  | some false => ne
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def once {C : Type} (v : C → ℤ) (p : s.pid) : C → ℤ :=
  if p = (fun _ => false) then v else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_once {C : Type} (v : C → ℤ) (c : C) :
    ∑ p, once s v p c = v c := by
  rw [Finset.sum_eq_single_of_mem (fun _ => false) (Finset.mem_univ _)]
  · simp [once]
  · intro p _ hp
    simp [once, hp]
namespace Starter
variable {s} (A : Starter s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Public := A.Coord ⊕ Extra
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def publicRow (r : A.Row) : A.Public → ℤ :=
  Sum.elim (A.charge r) (extra 1 (A.exp r) (- A.exp r))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def offsets : Extra → ℤ :=
  extra (- A.cap) 0 (- s.D)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def publicExt (p : s.pid) (b : Bool) : A.Public → ℤ :=
  Sum.elim (A.extCharge p b) (once s A.offsets p)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def publicThreshold : A.Public → Bool :=
  Sum.elim A.threshold (fun _ => false)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def hot : A.Public := .inr (some true)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Admits (x : s.Input) (q : A.Public → ℤ) : Prop :=
  ∀ a, q a + ∑ p, A.publicExt p (x p) a ≤ (A.publicThreshold a).toNat
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev publicSum := Jobs.total A.publicRow
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem publicSum_eq (m : Multiset A.Row) :
    A.publicSum m =
    Sum.elim (A.charges m) (extra m.card (A.exponent m) (- A.exponent m)) := by
  induction m using Multiset.induction_on with
  | empty =>
    rw [map_zero]
    funext a
    rcases a with (_ | (_ | (_ | _))) <;> simp [Soup.charges, extra, Soup.exponent]
  | cons r m ih =>
    have : A.publicSum (r ::ₘ m) = A.publicRow r + A.publicSum m := by
      simp [publicSum, jobTotalApply]
    rw [this, ih]
    funext a
    rcases a with (_ | (_ | (_ | _))) <;>
      simp [publicRow, Soup.charges, extra, Soup.exponent, add_comm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem admits_iff (x : s.Input) (q : A.Public → ℤ) :
    A.Admits x q ↔
      (∀ c, q (.inl c) + ∑ p, A.extCharge p (x p) c ≤ (A.threshold c).toNat) ∧
      q (.inr none) ≤ A.cap ∧
      q (.inr (some false)) ≤ s.D ∧
      q A.hot ≤ 0 := by
  simp [Admits, Sum.forall, Option.forall, Bool.forall_bool, publicExt,
    sum_once, offsets, extra, publicThreshold, hot]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem valid_iff (x : s.Input) (m : Multiset A.Row) :
    A.Valid x m ↔ A.Admits x (A.publicSum m) := by
  rw [admits_iff, publicSum_eq]
  simp only [Sum.elim_inl, Sum.elim_inr, extra, hot, Int.ofNat_le,
    show -(A.exponent m) ≤ s.D ↔ -(s.D : ℤ) ≤ A.exponent m from by omega]
  exact ⟨fun h => ⟨h.charges, h.size, h.lo, h.hi⟩, fun ⟨c, s, l, h⟩ => ⟨s, l, h, c⟩⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem load_publicSum (m : Multiset A.Row) :
    load (A.publicSum m) ≤ load (A.charges m) + 3 := by
  let := A.coord_fin
  rw [publicSum_eq, load_sum_elim]
  exact Nat.add_le_add_left ((load_le_card _).trans (by simp [Extra])) _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem public_bounds (m : Multiset A.Row) (hne : m ≠ 0) (hm : m.card ≤ block s) :
    0 < load (A.publicSum m) ∧
    load (A.publicSum m) ≤ packetLimit s ∧
    ∀ a, (A.publicSum m a).natAbs ≤ 2 ^ amountFuel s := by
  let := A.coord_fin
  refine ⟨(load_pos_iff _).mpr ⟨.inr none, ?_⟩, (A.load_publicSum m).trans ?_, ?_⟩
  · simp [publicSum_eq, extra, hne]
  · exact ExplicitEstimates.estPhaseBProfile234 s (A.data.load_charges m) (hm)
  · rw [publicSum_eq]
    have h : (A.exponent m).natAbs ≤ 2 ^ amountFuel s := by
      exact ExplicitEstimates.estPhaseBProfile237 s (A.data.exponent_bound m) (hm)
    rintro (a | (_ | (_ | _))) <;> simp only [Sum.elim_inl, Sum.elim_inr, extra]
    · exact ExplicitEstimates.estPhaseBProfile239 s (A.data.charges_bound m a) (hm)
    · rw [Int.natAbs_natCast]; exact ExplicitEstimates.estPhaseBProfile240 s (hm)
    · simpa
    · exact h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem grouped_bound (x : s.Input) (m : Multiset A.Row) (h : A.Valid x m) :
    ∑ᶠ k, load (A.publicSum (A.group m k)) ≤ quota s := by
  let := A.coord_fin
  suffices (∑ᶠ k, load (A.publicSum (A.group m k))) ≤ 3 * A.sparsity m from
    this.trans (Nat.mul_le_mul_left _ (A.small.sparse x m h))
  let := A.key_fin
  let := Fintype.ofFinite A.Key
  rw [Soup.sparsity, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
      Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  split
  · rename_i e; rw [e, map_zero, load_zero]; exact Nat.zero_le _
  · refine (A.load_publicSum _).trans ?_
    unfold load
    omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Packet := A.Public × Signed (amountFuel s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Job := Capsule A.Key A.Packet (packetLimit s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Profile := Finset A.Job
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem jobFinite : Finite A.Job := by
  let := A.key_fin
  let := A.coord_fin
  let := @finiteSigned
  exact Capsule.finite
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def summary (j : A.Job) : A.Public → ℤ := Sparse.summary j.packets
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def net (p : A.Profile) : A.Public → ℤ := ∑ j : p, A.summary j.val
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def temperature (p : A.Profile) := A.net p A.hot
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Allowed (x : s.Input) (p : A.Profile) : Prop where
  distinct : Jobs.Distinct Capsule.key p
  volume : Capsule.volume p ≤ quota s
  admits : A.Admits x (A.net p)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem temperature_le {x : s.Input} {p : A.Profile} (h : A.Allowed x p) :
    A.temperature p ≤ 0 :=
  ((A.admits_iff ..).mp h.admits).2.2.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev publicCodec : Codec A.Public :=
  A.data.coord.sum Codec.bool.option
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev packetCodec : Codec A.Packet :=
  A.publicCodec.prod (Codec.signed _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Vec := Fin (block s) → Option A.Row
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Sorted (j : A.Job) : Prop :=
  letI := A.publicCodec.order
  Sparse.Sorted j.packets
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Ordered (v : A.Vec) : Prop :=
  letI := A.data.row.option.order
  Monotone v
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Pure (k : A.Key) (v : A.Vec) : Prop :=
  ∀ r ∈ contents v, A.key r = k
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Pass (j : A.Job) (v : A.Vec) : Prop :=
  A.Sorted j ∧ A.Ordered v ∧ A.Pure j.key v ∧
    A.publicSum (contents v) = A.summary j
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev State (j : A.Job) := {v // A.Pass j v}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def emit (j : A.Job) (v : A.State j) := contents v.val
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sorted_load {j : A.Job} (h : A.Sorted j) :
    load (A.summary j) = j.length :=
  letI := A.publicCodec.order
  Sparse.Sorted.load_eq h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem load_emit (j : A.Job) (v : A.State j) :
    load (A.publicSum (A.emit j v)) = j.length := by
  rw [emit, v.property.2.2.2]
  exact A.sorted_load v.property.1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sorted_unique {i j : A.Job} (hi : A.Sorted i) (hj : A.Sorted j)
    (hk : i.key = j.key) (he : A.summary i = A.summary j) : i = j := by
  have hl : i.length = j.length := by rw [← A.sorted_load hi, he, A.sorted_load hj]
  have hn : i.index = j.index := Fin.ext (Nat.succ.inj hl)
  rcases i with ⟨_, _, _⟩
  rcases j with ⟨_, _, _⟩
  cases hk; cases hn
  let := A.publicCodec.order
  exact congrArg _ (Sparse.Sorted.unique hi hj he)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem emit_ne (j : A.Job) (v : A.State j) :
    A.emit j v ≠ 0 := by
  let := A.coord_fin
  intro e
  have := A.load_emit j v
  rw [e, map_zero, load_zero] at this
  exact Nat.succ_ne_zero _ this.symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem faithful : Jobs.Faithful Capsule.key A.key A.emit where
  tagged _ v := v.property.2.2.1
  ne := A.emit_ne
  separates i j v w e := by
    obtain ⟨r, hr⟩ := Multiset.exists_mem_of_ne_zero (A.emit_ne i v)
    refine A.sorted_unique v.property.1 w.property.1
      ((v.property.2.2.1 _ hr).symm.trans (w.property.2.2.1 _ ?_)) ?_
    · rw [e] at hr; exact hr
    · rw [← v.property.2.2.2, ← w.property.2.2.2]
      exact congrArg _ e
  inj j v w e :=
    letI := A.data.row.option.order
    Subtype.ext (contents_inj v.property.2.1 w.property.2.1 e)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem localize (x : s.Input) (m : Multiset A.Row) (h : A.Valid x m)
    (k : A.Key) (hk : Jobs.fiber A.key m k ≠ 0) :
    ∃ j : A.Job, j.key = k ∧ ∃ v, A.emit j v = Jobs.fiber A.key m k := by
  let := A.coord_fin
  let g := Jobs.fiber A.key m k
  have hg : g.card ≤ block s := A.small.group x m h k
  obtain ⟨h1, h2, h3⟩ := A.public_bounds g hk hg
  let n : Index s := ⟨load (A.publicSum g) - 1, by omega⟩
  let := A.publicCodec.order
  obtain ⟨f, hf, e⟩ := Sparse.exists_sorted _ (n := n.val+1)
    (Nat.sub_add_cancel h1).symm h3
  let := A.data.row.option.order
  obtain ⟨v, hv, ev⟩ := exists_contents_eq (I := Fin (block s)) g (by simpa)
  have hp : A.Pure k v := fun r hr => ((Jobs.mem_fiber A.key).mp (ev ▸ hr)).2
  let j : A.Job := ⟨k, n, f⟩
  exact ⟨j, rfl, ⟨v, hf, hv, hp, by rw [ev]; exact e.symm⟩, ev⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem public_aggregate (p : A.Profile) (v : Jobs.Choices A.State p) :
    A.publicSum (Jobs.aggregate A.emit p v) = A.net p := by
  rw [Jobs.aggregate, map_sum]
  exact Finset.sum_congr rfl fun j _ => (v j).property.2.2.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem aggregate_valid (x : s.Input) (p : A.Profile)
    (hd : Jobs.Distinct Capsule.key p) (v : Jobs.Choices A.State p) :
    A.Valid x (Jobs.aggregate A.emit p v) ↔ A.Allowed x p := by
  let m := Jobs.aggregate A.emit p v
  have hm : A.Valid x m ↔ A.Admits x (A.net p) := by rw [valid_iff, A.public_aggregate]
  refine ⟨fun h => ⟨hd, ?_, hm.mp h⟩, fun h => hm.mpr h.admits⟩
  refine le_trans ?_ (A.grouped_bound x m h)
  let := A.key_fin
  let := Fintype.ofFinite A.Key
  rw [finsum_eq_sum_of_fintype]
  let e : p ↪ A.Key := ⟨fun j => j.val.key, hd⟩
  refine le_of_eq_of_le ?_ (Finset.sum_le_sum_of_subset (Finset.subset_univ (Finset.univ.map e)))
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun j _ => ?_
  have : A.group m (e j) = A.emit _ (v j) := A.faithful.read hd v j
  rw [this, A.load_emit]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def factor (j : A.Job) : ℤ :=
  ∑ᶠ v : A.State j, A.weights (A.emit j v)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exponent_aggregate (p : A.Profile) (v : Jobs.Choices A.State p) :
    A.exponent (Jobs.aggregate A.emit p v) = A.temperature p := by
  rw [temperature, ← A.public_aggregate p v, publicSum_eq]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem weights_sum (S : Soup s) {I : Type} [Fintype I] (f : I → Multiset S.Row) :
    S.weights (∑ i, f i) = ∏ i, S.weights (f i) := by
  let g : Multiset S.Row →+ Multiset ℤ :=
    { toFun := Multiset.map S.weight
      map_add' := by simp
      map_zero' := by simp }
  change (g _).prod = _
  rw [map_sum, Multiset.prod_sum]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem val_eq (x : s.Input) :
    A.val x =
      ∑ᶠ p : {p // A.Allowed x p},
        (2:ℝ) ^ A.temperature p.val * ((∏ j : p.val, A.factor j.val : ℤ) : ℝ) := by
  let := A.jobFinite
  let := A.row_fin
  refine (A.faithful.tally_prod A.term (A.Valid x) (A.Allowed x)
    (fun p => (2:ℝ) ^ A.temperature p)
    (fun j v => (A.weights (A.emit j v) : ℝ))
    (A.localize x) (fun _ h => h.distinct) (A.aggregate_valid x) ?_).trans ?_
  · intro p v
    rw [Soup.term, exponent_aggregate, Jobs.aggregate, weights_sum, Int.cast_prod]
  · refine finsum_congr fun p => ?_
    rw [Int.cast_prod]
    refine congrArg (_ * ·) (Finset.prod_congr rfl fun j _ => ?_)
    let := Fintype.ofFinite (A.State j.val)
    simp [factor, finsum_eq_sum_of_fintype]
end Starter
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev tape := s.B (10^230)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def recutIndex := peak - gap / 2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def volume := s.N * s.B recutIndex
variable {s}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def terminals (n : Index s) := (n.val+1) * tape s
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem terminals_pos (n : Index s) : 0 < terminals n :=
  Nat.mul_pos (Nat.succ_pos _) (s.B_pos _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Terminals (n : Index s) := Fin (terminals n)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def terminal (n : Index s) : (Slots n × Fin (tape s)) ≃ Terminals n :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]; rfl)
namespace Starter
variable (A : Starter s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_terminals {x : s.Input} {p : A.Profile} (h : A.Allowed x p) :
    ∑ j : p, terminals j.val.index ≤ volume s := by
  simp only [terminals, ← Finset.sum_mul]
  change Capsule.volume p * tape s ≤ _
  exact ExplicitEstimates.estPhaseBProfile460 s (h.volume)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem public_fast : A.publicCodec.Fast (width s) (s.B (10^210)) :=
  (A.data.coord_fast.sum Codec.fast_bool.option).mono (by exact ExplicitEstimates.estPhaseBProfile463 s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem packet_fast : A.packetCodec.Fast (width s) (s.B (10^225)) :=
  (A.public_fast.prod (Codec.fast_signed _)).mono (by exact ExplicitEstimates.estPhaseBProfile466 s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pair_fast : (A.data.key.prod A.packetCodec).Fast (width s) (tape s) :=
  (A.data.key_fast.prod A.packet_fast).mono (by exact ExplicitEstimates.estPhaseBProfile469 s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def word (k : A.Key) (p : A.Packet) : Fin (tape s) → Bool :=
  let c := A.data.key.prod A.packetCodec
  c.patch (c.intoFin A.pair_fast.len_le) (k, p)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem word_easy {σ : Type} {w r : ℕ} {S : Signals σ} {k : σ → A.Key} {p : σ → A.Packet}
    (hk : A.data.key.Easy w S r k) (hp : A.packetCodec.Easy w S r p) (i : Fin (tape s)) :
    Bit w S r (fun x => A.word (k x) (p x) i) :=
  (hk.prod hp).patch _ i
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def bits (j : A.Job) (t : Terminals j.index) : Bool :=
  let sb := (terminal _).symm t
  A.word j.key (j.packets sb.1) sb.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bits_terminal (j : A.Job) (i : Slots j.index) (b : Fin (tape s)) :
    A.bits j (terminal j.index (i, b)) = A.word j.key (j.packets i) b := by
  simp [bits]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bits_inj (n : Index s) {k k' : A.Key} {f f' : Slots n → A.Packet}
    (e : A.bits ⟨k, n, f⟩ = A.bits ⟨k', n, f'⟩) : k = k' ∧ f = f' := by
  have read (i : Slots n) : (k, f i) = (k', f' i) :=
    Codec.patch_injective ((A.data.key.prod A.packetCodec).intoFin A.pair_fast.len_le)
      (funext fun b => by simpa [bits, word] using congrFun e (terminal n (i, b)))
  exact ⟨congrArg Prod.fst (read 0), funext fun i => congrArg Prod.snd (read i)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem card_le {C : Type} {c : Codec C} {w k : ℕ} (h : c.Fast w k) :
    Nat.card C ≤ 2 ^ k := by
  have := Nat.card_le_card_of_injective _ c.encNat.injective
  rw [Nat.card_fin] at this
  exact this.trans (Nat.pow_le_pow_right (by decide) h.len_le)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem profile_card (x : s.Input) :
    Nat.card {p // A.Allowed x p} ≤ 2 ^ volume s := by
  let := A.key_fin
  let := A.packetCodec.finite_dom
  refine (Capsule.profile_bound _ (quota s)
    (fun _ h => h.distinct) (fun _ h => h.volume)).trans ?_
  exact ExplicitEstimates.estPhaseBProfile507 s (card_le A.data.key_fast) (card_le A.packet_fast)
end Starter
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut
end
end
end Source331
section Source332
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
open Classical
variable {σ τ C : Type} {S : Signals σ}
variable {w k l m : ℕ}
namespace Codec.Emits
variable {c : Codec C} {q : σ → C → ℤ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pull (h : c.Emits w S k q) (f : τ → σ) :
    c.Emits w (S.pull f) k (fun t => q (f t)) := by
  obtain ⟨I,_,hI,⟨r⟩⟩ := h
  exact ⟨I,_,hI,⟨{
    dst i := r.dst i ∘ f
    amount i := r.amount i ∘ f
    dst_easy i := (r.dst_easy i).pull _
    amount_easy i := (r.amount_easy i).pull _
    small i t := r.small i _
    spec t := r.spec _
  }⟩⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem comp {d : Codec τ} {q : τ → C → ℤ} {f : σ → τ}
    (h : c.Emits w d.src k q) (hf : d.Easy w S l f) :
    c.Emits w S (d.len*l + k) (fun s => q (f s)) := by
  apply (h.pull f).after
  rw [pull_src]
  exact hf.make
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem padLE [Nonempty C] (h : c.Emits w S k q) {n : ℕ} (hn : k ≤ n) :
    Nonempty (c.Emissions w S k q (Fin n)) := by
  obtain ⟨r⟩ := h.pad
  let e : Fin n ≃ Fin k ⊕ Fin (n-k) := Fintype.equivOfCardEq (by simp [Nat.add_sub_of_le hn])
  simpa using Nonempty.intro ((r.add (Emissions.idle Classical.ofNonempty)).reindex e)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem by_cases {P : σ → Prop} (h : Test w S k P)
    (yes : c.Emits w (S.pull Subtype.val) l (fun s : {s // P s} => q s.val))
    (no : c.Emits w (S.pull Subtype.val) m (fun s : {s // ¬ P s} => q s.val)) :
    c.Emits w S (k+l+m+1) q := by
  cases isEmpty_or_nonempty C
  · exact zero.congr (fun _ c => isEmptyElim c)
  obtain ⟨y⟩ := yes.padLE (n := l+m) (by omega)
  obtain ⟨n⟩ := no.padLE (n := l+m) (by omega)
  refine ⟨Fin (l+m),_,by rw [Fintype.card_fin]; omega,⟨{
    dst i s := if a : P s then y.dst i ⟨s,a⟩ else n.dst i ⟨s,a⟩
    amount i s := if a : P s then y.amount i ⟨s,a⟩ else n.amount i ⟨s,a⟩
    dst_easy i := .by_cases h
      ((y.dst_easy i).congr fun s => by rw [dite_eq_left s.property])
      ((n.dst_easy i).congr fun s => by rw [dite_eq_right s.property])
    amount_easy i := .by_cases h
      ((y.amount_easy i).congr fun s => by rw [dite_eq_left s.property])
      ((n.amount_easy i).congr fun s => by rw [dite_eq_right s.property])
    small i s := ?_
    spec s := ?_
  }⟩⟩
  · split
    · exact (y.mono (k' := k+l+m+1) (by omega)).small i _
    · exact (n.mono (k' := k+l+m+1) (by omega)).small i _
  · by_cases a : P s
    · simp only [a, ↓reduceDIte]
      exact y.spec ⟨s,a⟩
    · simp only [a, ↓reduceDIte]
      exact n.spec ⟨s,a⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ite {P : σ → Prop} [DecidablePred P] (h : Test w S k P)
    {q' : σ → C → ℤ} (g : c.Emits w S l q) (i : c.Emits w S m q') :
    c.Emits w S (k+l+m+1) (fun s => if P s then q s else q' s) :=
  by_cases h
    ((g.pull Subtype.val).congr fun s _ => by rw [ite_eq_left s.property])
    ((i.pull Subtype.val).congr fun s _ => by rw [ite_eq_right s.property])
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem neg (h : c.Emits w S k q) :
    c.Emits w S ((k+2)*(k+3)) (fun s => -q s) := by
  obtain ⟨I,_,hI,⟨r⟩⟩ := h
  have hk : k ≤ (k+2)*(k+3) := (Nat.le_add_right k 2).trans (Nat.le_mul_of_pos_right _ (by omega))
  exact ⟨I,_,hI.trans hk,⟨{
    dst := r.dst
    amount i s := -r.amount i s
    dst_easy i := (r.mono hk).dst_easy i
    amount_easy i := (r.amount_easy i).neg k (r.small i)
    small i s := by rw [Int.natAbs_neg]; exact (r.mono hk).small i s
    spec s := by
      rw [r.spec s, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ext a; by_cases e : a = r.dst i s <;> simp [postAt_apply, e]
  }⟩⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bound_two (h : c.Emits w S k q) (s : σ) (a : C) :
    (q s a).natAbs ≤ 2^(k+k) := by
  rw [pow_add]
  exact (h.bound s a).trans (Nat.mul_le_mul_right _ (Nat.lt_two_pow_self.le))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def evalCost (n k l : ℕ) := k * ((k+k+2) * (n*(l+k+2) + k + 3))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eval (h : c.Emits w S k q) {d : σ → C} (hd : c.Easy w S l d) :
    Digits w S (evalCost c.len k l) (fun s => q s (d s)) := by
  have hb := h.bound_two
  obtain ⟨I,_,hI,⟨r⟩⟩ := h
  simp_rw [r.apply]
  refine (Digits.sum _ (fun i _ =>
    Digits.ite (hd.eq (r.dst_easy i)) (r.amount_easy i) (Digits.const (k:=0) 0))
    (k+k) ?_).mono ?_
  · intro s; exact (r.apply s (d s)) ▸ hb s (d s)
  · exact Nat.mul_le_mul_right _ (by simpa)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def zeroCost (n k : ℕ) := k * ((k+k+2) * (evalCost n k k + 2) + 1)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem test_zero (h : c.Emits w S k q) :
    Test w S (zeroCost c.len k) (fun s => q s = 0) := by
  obtain ⟨I,_,hI,⟨r⟩⟩ := h
  have h := r.emits hI
  refine ((Test.all fun i => (h.eval (r.dst_easy i)).eq
    (.const (k:=0) 0) (k+k) (fun _ => h.bound_two ..) (fun _ => Nat.zero_le _)).mono
    (Nat.mul_le_mul_right _ (by simpa))).congr ?_
  simp [funext_iff]
  intro s
  refine ⟨fun g c => ?_, fun g _ => g _⟩
  by_contra hn
  obtain ⟨i,rfl⟩ := r.hit hn
  exact hn (g i)
end Codec.Emits
variable {α β : Type} {c : Codec C} {a : Codec α} {b : Codec β}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem get_present :
    a.Easy w (a.option.src.pull Subtype.val) 0
      (fun s : {x : Option α // x.isSome} => s.val.get s.property) :=
  ((Codec.Easy.id _).pull Subtype.val).get _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem isSome_test (a : Codec α) :
    Test w a.option.src 0 (fun x => x.isSome) := (Codec.Easy.id _).isSome.test
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Digits.optionElim {f : α → ℤ} (h : Digits w a.src k f) (d : ℤ) :
    Digits w a.option.src (k+1) (fun x => x.elim d f) := by
  refine (Digits.by_cases (l:=k) (m:=0) (isSome_test a) ?_ ?_).mono (by simp)
  · refine ((h.comp get_present).mono (by simp)).congr ?_
    rintro ⟨(_|x),h⟩
    · cases h
    · rfl
  · refine (Digits.const d).congr ?_
    rintro ⟨(_|x),h⟩
    · rfl
    · exact (h rfl).elim
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Codec.Emits.optionElim {f : α → C → ℤ} (h : c.Emits w a.src k f) :
    c.Emits w a.option.src (k+1) (fun x => x.elim 0 f) := by
  refine (by_cases (l:=k) (m:=0) (isSome_test a) ?_ ?_).mono (by simp)
  · refine ((h.comp get_present).mono (by simp)).congr ?_
    rintro ⟨(_|x),h⟩ _
    · cases h
    · rfl
  · refine zero.congr ?_
    rintro ⟨(_|x),h⟩ _
    · rfl
    · exact (h rfl).elim
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Codec.Easy.optionMap {f : α → β} (h : b.Easy w a.src k f) :
    b.option.Easy w a.option.src (k+1) (Option.map f) := by
  refine (by_cases (l:=k) (m:=0) (isSome_test a) ?_ ?_).mono (by simp)
  · refine ((h.some.comp get_present).mono (by simp)).congr ?_
    rintro ⟨(_|x),h⟩
    · cases h
    · rfl
  · refine (const none).congr ?_
    rintro ⟨(_|x),h⟩
    · rfl
    · exact (h rfl).elim
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Bit.sumElim {f : α → Bool} {g : β → Bool}
    (h : Bit w a.src k f) (i : Bit w b.src l g) :
    Bit w (a.sum b).src (k+l+1) (Sum.elim f g) := by
  have t := Codec.Easy.id (w:=w) (k:=0) (a.sum b)
  refine (by_cases (l:=k) (m:=l) t.isLeft.test ?_ ?_).mono (by simp)
  · refine ((h.comp ((t.pull Subtype.val).getLeft fun s => s.property)).mono (by simp)).congr ?_
    rintro ⟨(x|y),h⟩
    · rfl
    · cases h
  · have hr (s : {s : α ⊕ β // ¬ s.isLeft}) : s.val.isRight := by
      rcases s with ⟨(x|y),h⟩
      · exact (h rfl).elim
      · rfl
    refine ((i.comp ((t.pull Subtype.val).getRight hr)).mono (by simp)).congr ?_
    rintro ⟨(x|y),h⟩
    · exact (h rfl).elim
    · rfl
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end Source332
section Source333
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut
open Classical
variable {s : Scale}
namespace Starter
variable (A : Starter s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Field (n : Index s) := A.Key × (Slots n → A.Packet)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Guess (n : Index s) := A.Field n × A.Vec
variable (n : Index s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev codec : Codec (A.Guess n) :=
  (A.data.key.prod (.pi fun _ => A.packetCodec)).prod (.pi fun _ => A.data.row.option)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def job (g : A.Guess n) : A.Job := ⟨g.1.1, n, g.1.2⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def lab (g : A.Guess n) : Terminals n → Bool :=
  A.bits (A.job n g)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def wt (g : A.Guess n) : ℤ :=
  if A.Pass (A.job n g) g.2 then A.weights (contents g.2) else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem slots_card : Nat.card (Slots n) ≤ packetLimit s := by
  rw [Nat.card_fin]; exact n.isLt
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem codec_fast : (A.codec n).Fast (width s) (s.B (10^1100)) := by
  refine ((A.data.key_fast.prod (.pi fun _ => A.packet_fast)).prod
    (.pi fun _ => A.data.row_fast.option)).mono ?_
  rw [Nat.card_fin (block s)]
  exact ExplicitEstimates.estPhaseBSlabs50 s (slots_card n)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem guess_key :
    A.data.key.Easy (width s) (A.codec n).src 0 (fun g => g.1.1) :=
  (Codec.Easy.id (A.codec n)).fst.fst
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem guess_packet (i : Slots n) :
    A.packetCodec.Easy (width s) (A.codec n).src 0 (fun g => g.1.2 i) :=
  (Codec.Easy.id (A.codec n)).fst.snd.apply i
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem guess_row (i : Fin (block s)) :
    A.data.row.option.Easy (width s) (A.codec n).src 0 (fun g => g.2 i) :=
  (Codec.Easy.id (A.codec n)).snd.apply i
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem lab_easy :
    (Codec.word (Terminals n)).Easy (width s) (A.codec n).src 0 (A.lab n) :=
  fun t => A.word_easy (A.guess_key n) (A.guess_packet n ((terminal n).symm t).1)
    ((terminal n).symm t).2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem test_sorted :
    Test (width s) (A.codec n).src (s.B (10^980))
      (fun g => A.Sorted (A.job n g)) := by
  let z : Signed (amountFuel s) := ⟨0, Nat.zero_le _⟩
  have nonzero := Test.all fun i => ((A.guess_packet n i).snd.eq_const z).not
  have inc := Test.all fun i => Test.all fun j =>
    (Test.const (k := 0) (i < j)).imp
      ((A.guess_packet n i).fst.order_lt (A.guess_packet n j).fst)
  refine ((nonzero.and inc).mono ?_).congr fun g => ?_
  · rw [Codec.len_signed]
    exact ExplicitEstimates.estPhaseBSlabs81 s (slots_card n) (A.public_fast.len_le)
  · simp only [z, Subtype.ext_iff]; rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem test_ordered :
    Test (width s) (A.codec n).src (s.B (10^980)) (fun g => A.Ordered g.2) := by
  refine (Test.all fun i => Test.all fun j =>
    (Test.const (k := 0) (i ≤ j)).imp
      ((A.guess_row n i).order_le (A.guess_row n j))).mono ?_
  rw [Nat.card_fin, Codec.len_option]
  exact ExplicitEstimates.estPhaseBSlabs90 s (A.data.row_fast.len_le)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem test_pure :
    Test (width s) (A.codec n).src (s.B (10^980)) (fun g => A.Pure g.1.1 g.2) := by
  refine ((Test.all fun i =>
    (A.guess_row n i).isSome.test.imp
      ((A.data.key_easy.optionMap.comp (A.guess_row n i)).eq
        (A.guess_key n).some)).mono ?_).congr fun g => ?_
  · simp only [Nat.card_fin, Codec.len_option]
    exact ExplicitEstimates.estPhaseBSlabs99 s (A.data.row_fast.len_le) (A.data.key_fast.len_le)
  · constructor
    · intro h r hr
      obtain ⟨i, hi⟩ := (mem_contents ..).mp hr
      simpa [hi] using h i
    · intro h i
      cases hi : g.2 i with
      | none => simp
      | some r => simpa using h r ((mem_contents ..).mpr ⟨i, hi⟩)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem emissions_row :
    A.publicCodec.Emits (width s) A.data.row.src (s.B (10^260)) A.publicRow := by
  have hextra : Codec.bool.option.Emits (width s) A.data.row.src (s.B (10^250))
      (fun r => extra 1 (A.exp r) (-A.exp r)) := by
    refine .dense ?_ ?_ ?_
    · rintro (_ | (_ | _))
      · exact .const _
      · exact (A.data.exp_easy.neg _ A.data.exp_small).mono (by exact ExplicitEstimates.estPhaseBSlabs122 s)
      · exact A.data.exp_easy.mono (by exact ExplicitEstimates.estPhaseBSlabs123 s)
    · rintro r (_ | (_ | _))
      · exact Nat.one_le_pow _ _ (by decide)
      · rw [extra, Int.natAbs_neg]; exact ExplicitEstimates.estPhaseBSlabs126 s (A.data.exp_small r)
      · rw [extra]; exact ExplicitEstimates.estPhaseBSlabs127 s (A.data.exp_small r)
    · rw [Fintype.card_option, Fintype.card_bool]
      exact ExplicitEstimates.estPhaseBSlabs129 s
  exact (A.data.charge_emits.sumElim hextra).mono (by exact ExplicitEstimates.estPhaseBSlabs130 s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem emissions_guessed :
    A.publicCodec.Emits (width s) (A.codec n).src (s.B (10^980))
      (fun g => A.publicSum (contents g.2)) := by
  simp_rw [publicSum, total_contents]
  refine (Codec.Emits.sum fun i => A.emissions_row.optionElim.comp (A.guess_row n i)).mono ?_
  rw [Fintype.card_fin, Nat.mul_zero]
  exact ExplicitEstimates.estPhaseBSlabs138 s
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem posting {σ : Type} {w : ℕ} {S : Signals σ} {p : σ → A.Packet}
    (hp : A.packetCodec.Easy w S (amountFuel s) p) :
    A.publicCodec.Emits w S (amountFuel s)
      (fun x => postAt (p x).1 (p x).2.val) :=
  .single hp.fst hp.snd.signed_val (fun _ => (p _).2.property) (s.B_pos _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem emissions_summary :
    A.publicCodec.Emits (width s) (A.codec n).src (s.B (10^980))
      (fun g => A.summary (A.job n g)) := by
  refine (Codec.Emits.sum fun i => A.posting
    ((A.guess_packet n i).mono (Nat.zero_le _))).mono ?_
  rw [← Nat.card_eq_fintype_card]
  exact ExplicitEstimates.estPhaseBSlabs152 s (slots_card n)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem test_pass :
    Test (width s) (A.codec n).src (s.B (10^1000))
      (fun g => A.Pass (A.job n g) g.2) := by
  have emissions := ((A.emissions_guessed n).add (A.emissions_summary n).neg).mono
    (k' := s.B (10^990)) (by exact ExplicitEstimates.estPhaseBSlabs158 s)
  refine ((A.test_sorted n).and ((A.test_ordered n).and ((A.test_pure n).and
    (emissions.test_zero.congr fun _ => sub_eq_zero)))).mono ?_
  exact ExplicitEstimates.estPhaseBSlabs161 s (A.public_fast.len_le)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem wt_easy :
    Digits (width s) (A.codec n).src (s.B (10^1100)) (A.wt n) := by
  unfold wt
  simp only [Soup.weights, prod_contents]
  refine (Digits.ite (A.test_pass n)
    (Digits.prod_sign _ (fun i _ => (A.data.weight_easy.optionElim 1).comp (A.guess_row n i)) ?_)
    (Digits.const (k := 0) 0)).mono ?_
  · intro i _ g
    cases g.2 i with
    | none => exact Nat.le_refl _
    | some r =>
      have := A.weight_bound r
      simpa [← Int.ofNat_le, Int.natCast_natAbs] using this
  · rw [Finset.card_univ, Fintype.card_fin, Nat.mul_zero]
    exact ExplicitEstimates.estPhaseBSlabs179 s
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem wt_bound (g : A.Guess n) : |A.wt n g| ≤ 1 := by
  have small (m : Multiset A.Row) : |A.weights m| ≤ 1 := by
    induction m using Multiset.induction_on with
    | empty => simp [Soup.weights]
    | cons r m ih =>
      rw [Soup.weights, Multiset.map_cons, Multiset.prod_cons, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (A.weight_bound r)).trans ih
  unfold wt
  split
  · exact small _
  · simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_mask {I M : Type} [Fintype I] [AddCommMonoid M]
    (p : I → Prop) [DecidablePred p] (f : I → M) :
    ∑ i, (if p i then f i else 0) = ∑ᶠ i : {i // p i}, f i.val := by
  rw [finsum_eq_sum_of_fintype, ← Fintype.sum_subtype_add_sum_subtype p]
  rw [Finset.sum_eq_zero (fun i (_ : i ∈ (Finset.univ : Finset {i // ¬p i})) => ite_eq_right i.property),
    (add_zero)]
  exact Finset.sum_congr rfl fun i _ => ite_eq_left i.property
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem compiled_sum (j : A.Job) :
    (∑ᶠ g, if A.lab j.index g = A.bits j then A.wt j.index g else 0) =
      A.factor j := by
  let := A.key_fin
  let := A.packetCodec.finite_dom
  let := A.row_fin
  let := Fintype.ofFinite (A.Field j.index)
  let := Fintype.ofFinite A.Vec
  rw [finsum_eq_sum_of_fintype, Fintype.sum_prod_type,
    Finset.sum_eq_single_of_mem (j.key, j.packets) (Finset.mem_univ _)]
  · simp only [lab, job, wt, ite_true]
    exact sum_mask (A.Pass j) _
  · rintro ⟨k, f⟩ _ h
    refine Finset.sum_eq_zero fun v _ => ite_eq_right ?_
    intro e
    obtain ⟨h₁, h₂⟩ := A.bits_inj _ (k := k) (f := f)
      (k' := j.key) (f' := j.packets) e
    exact h (Prod.ext h₁ h₂)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem slabs :
    ∃ S : (n : Index s) → Slab (terminals n),
      (∀ n, (S n).Small (s.B (10^1400)) (s.B 10000)) ∧
      (∀ j : A.Job, (S j.index).value (A.bits j) = A.factor j) := by
  choose S small value using fun n => (A.codec_fast n).slab
    ((A.lab_easy n).mono (Nat.zero_le _)) (A.wt_easy n) (A.wt_bound n)
  refine ⟨S, fun n => (small n).mono ?_ (by exact ExplicitEstimates.estPhaseBSlabs223 s),
    fun j => (value _ _).trans (A.compiled_sum j)⟩
  exact ExplicitEstimates.estPhaseBSlabs225 s (n.isLt)
end Starter
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Stage (A : Starter s) where
  S : (n : Index s) → Slab (terminals n)
  spec (j : A.Job) : (S j.index).value (A.bits j) = A.factor j
  C : Grammar.Compression s recutIndex 10000 S
namespace Stage
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem obtain_stage (h : HasCompression) :
    ∃ T, ∀ (s : Scale), T ≤ s.T → ∀ A : Starter s, Nonempty (Stage A) := by
  obtain ⟨T, hT⟩ := h (10^1400) recutIndex 10000 (by decide)
  refine ⟨T, fun s hs A => ?_⟩
  obtain ⟨S, small, spec⟩ := A.slabs
  obtain ⟨C⟩ := hT s hs S terminals_pos small
  exact ⟨⟨S, spec, C⟩⟩
variable {A : Starter s} (E : Stage A)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev kit (n : Index s) := E.C.kit n
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev gate := E.C.costGate
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def bundle (p : A.Profile) : ℝ :=
  bundleValue (fun j : p => E.kit j.val.index) E.gate
    (fun j => A.bits j.val) (A.temperature p)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def value (x : s.Input) : ℝ :=
  ∑ᶠ p : {p // A.Allowed x p}, E.bundle p.val
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bundle_near (x : s.Input) (p : A.Profile) (h : A.Allowed x p) :
    Near (err (volume s * s.B 1))
      ((2:ℝ) ^ A.temperature p * ((∏ j : p, A.factor j.val : ℤ) : ℝ))
      (E.bundle p) := by
  simp_rw [← E.spec]
  exact E.C.near _ (A.sum_terminals h) _ _ (A.temperature_le h)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem value_near (x : s.Input) :
    Near (1/4) (A.val x) (E.value x) := by
  let := A.jobFinite
  let := Fintype.ofFinite A.Job
  rw [show (1:ℝ)/4 = err 2 by norm_num [err], A.val_eq, value,
    finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  exact Near.sum_budget (fun p _ => E.bundle_near x _ p.property)
    (by rw [Finset.card_univ, ← Nat.card_eq_fintype_card]; exact A.profile_card x)
    (by exact ExplicitEstimates.estPhaseBSlabs274 s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev State (j : A.Job) := (E.kit j.index).Cfg (A.bits j)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def cost (p : A.Profile) (v : Jobs.Choices E.State p) :=
  ∑ j : p, (E.kit j.val.index).cost (v j).rows
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Accept (p : A.Profile) (v : Jobs.Choices E.State p) :=
  E.gate.Accept (A.temperature p) (E.cost p v)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def exponent (p : A.Profile) (v : Jobs.Choices E.State p) :=
  E.gate.exponent (A.temperature p) (E.cost p v)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def term (p : A.Profile) (v : Jobs.Choices E.State p) : ℝ :=
  (2:ℝ) ^ E.exponent p v *
    ((∏ j : p, (E.kit j.val.index).weight (v j).rows : ℤ) : ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bounds {x : s.Input} {p : A.Profile} (h : A.Allowed x p)
    {v : Jobs.Choices E.State p} (hv : E.Accept p v) :
    (∑ j : p, (v j).rows.card ≤ volume s * s.B 1) ∧
    -(s.D : ℤ) ≤ E.exponent p v ∧ E.exponent p v ≤ 0 :=
  E.C.bounds _ (A.sum_terminals h) _ _ (A.temperature_le h) v hv
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bundle_eq (p : A.Profile) :
    E.bundle p = ∑ᶠ v : {v // E.Accept p v}, E.term p v.val := by
  let := @Knit.cfgEnum
  let : DecidableEq p := fun _ _ => propDecidable _
  simp only [bundle, bundleValue]
  rw [Starter.sum_mask]
  rfl
end Stage
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut
end
end
end Source333
section Source334
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut
open Classical
variable {s : Scale}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def first (s : Scale) : Fin (tape s) := ⟨0, s.B_pos _⟩
namespace Starter
variable (A : Starter s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Worker := A.Key × Index s
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def worker (j : A.Job) : A.Worker := (j.key, j.index)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def blank : A.Packet := (A.hot, ⟨0, Nat.zero_le _⟩)
end Starter
namespace Stage
variable {A : Starter s} (E : Stage A)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Tile := Σ n, (E.kit n).R
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Color := Σ n, (E.kit n).K
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def tileBit (t : E.Tile) := (E.kit t.1).bit t.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def label (t : E.Tile) :=
  ((E.kit t.1).terminal t.2).map (terminal _).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def slot (t : E.Tile) : Slots t.1 := (E.label t).elim 0 Prod.fst
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def position (t : E.Tile) := (E.label t).map Prod.snd
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem slot_position (t : E.Tile) (i : Slots t.1) (b : Fin (tape s)) :
    E.slot t = i ∧ E.position t = some b ↔
      (E.kit t.1).terminal t.2 = some (terminal _ (i, b)) := by
  obtain ht | ⟨a, ht⟩ := Option.eq_none_or_eq_some ((E.kit t.1).terminal t.2)
  · simp [slot, position, label, ht]
  · obtain ⟨⟨_, _⟩, rfl⟩ := (terminal _).surjective a
    simp [slot, position, label, ht]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Anchor (t : E.Tile) := E.position t = some (first s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Raw := (A.Key × E.Tile) × A.Packet
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Allowed (r : E.Raw) := ¬ E.Anchor r.1.2 → r.2 = A.blank
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Row := {r // E.Allowed r}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def key (r : E.Row) := r.val.1.1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def tile (r : E.Row) := r.val.1.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def packet (r : E.Row) := r.val.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def tag (r : E.Row) : A.Worker := (E.key r, (E.tile r).1)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def decorate (j : A.Job) (r : (E.kit j.index).R) : E.Row :=
  let t : E.Tile := ⟨j.index, r⟩
  ⟨((j.key, t), if E.Anchor t then j.packets (E.slot t) else A.blank), fun h => ite_eq_right h⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def emit (j : A.Job) (v : E.State j) : Multiset E.Row :=
  v.rows.map (E.decorate j)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem emit_tagged (j : A.Job) (v : E.State j) :
    ∀ r ∈ E.emit j v, E.tag r = A.worker j := by
  intro r hr
  obtain ⟨_, _, rfl⟩ := Multiset.mem_map.mp hr
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem emit_ne (j : A.Job) (v : E.State j) : E.emit j v ≠ 0 := by
  intro e
  have := v.valid.roots
  simp [emit] at e
  simp [Knit.roots, e] at this
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem tile_inj (n : Index s) :
    Function.Injective (fun r => (⟨n, r⟩:E.Tile)) := by
  intro x y h; cases h; rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem faithful : Jobs.Faithful A.worker E.tag E.emit where
  tagged := E.emit_tagged
  ne := E.emit_ne
  separates i j v w e := by
    obtain ⟨r, hr⟩ := Multiset.exists_mem_of_ne_zero (E.emit_ne i v)
    have hj : r ∈ E.emit j w := e ▸ hr
    have he := (E.emit_tagged i v r hr).symm.trans (E.emit_tagged j w r hj)
    rcases i with ⟨k, n, f⟩
    rcases j with ⟨k', m, g⟩
    cases he
    have hm := congrArg (Multiset.map E.tile) e
    rw [emit, emit, Multiset.map_map, Multiset.map_map] at hm
    have hrows : v.rows = w.rows := Multiset.map_injective (E.tile_inj n) hm
    have hn : v.rows ≠ 0 := by
      intro h
      have := E.emit_ne _ v
      simp [emit, h] at this
    have hb : A.bits ⟨k, n, f⟩ = A.bits ⟨k, n, g⟩ :=
      (Knit.existsUnique_valid v.valid.bal v.valid.roots.le hn).unique v.valid (by
        rw [hrows]; exact w.valid)
    exact congrArg _ (A.bits_inj n hb).2
  inj j v w e := by
    exact Knit.Cfg.ext (Multiset.map_injective (f := E.decorate j)
      (fun _ _ he => E.tile_inj j.index (congrArg E.tile he)) e)
variable {n : Index s}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem each {x : Terminals n → Bool} {V : Type} [Finite V]
    (f : V → (E.kit n).R)
    (h : (E.kit n).Valid x (Multiset.tab f)) (i : Slots n) (b : Fin (tape s)) :
    ∃! a : V, E.slot ⟨n, f a⟩ = i ∧ E.position ⟨n, f a⟩ = some b := by
  obtain ⟨G, hm⟩ := h.exists_match rfl
  simp_rw [E.slot_position]
  exact (h.sound rfl hm).2.each _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem position_sum {x : Terminals n → Bool} {m : Multiset (E.kit n).R}
    (h : (E.kit n).Valid x m) {M : Type} [AddCommMonoid M]
    (b : Fin (tape s)) (q : Slots n → Bool → M) :
    (m.map fun r =>
      if E.position ⟨n, r⟩ = some b then
        q (E.slot ⟨n, r⟩) ((E.kit n).bit r) else 0).sum =
      ∑ i, q i (x (terminal n (i, b))) := by
  obtain ⟨V, _, f, rfl⟩ := Multiset.exists_tab m
  rw [Multiset.map_tab, Multiset.sum_tab]
  calc
    _ = ∑ a, ∑ i : Slots n, if E.slot ⟨n, f a⟩ = i ∧ E.position ⟨n, f a⟩ = some b then
          q i ((E.kit n).bit (f a)) else 0 := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single_of_mem (E.slot ⟨n, f a⟩) (Finset.mem_univ _)]
        · simp
        · exact fun i _ hi => ite_eq_right fun e => hi e.1.symm
    _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        obtain ⟨a, ha, hu⟩ := E.each f h i b
        rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _), ite_eq_left ha]
        · rw [Knit.exposes_tab.mp h.exposes a _ ((E.slot_position ..).mp ha)]
        · exact fun c _ hc => ite_eq_right fun e => hc (hu c e)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem anchor_sum (j : A.Job) (v : E.State j)
    {M : Type} [AddCommMonoid M] (g : A.Packet → M) :
    Jobs.total (fun r => if E.Anchor (E.tile r) then g (E.packet r) else 0) (E.emit j v) =
      ∑ i, g (j.packets i) := by
  refine Eq.trans ?_ (E.position_sum v.valid (first s) (fun i _ => g (j.packets i)))
  change ((v.rows.map (E.decorate j)).map _).sum = _
  rw [Multiset.map_map]
  congr 2
  funext r
  simp only [Function.comp_apply, packet, tile, decorate, Anchor]
  split <;> simp_all
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Query (s : Scale) := Fin (tape s) × Bool
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Token (s : Scale) := Index s × Query s
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def addressEmb (n : Index s) : Slots n ↪ Index s := Fin.castLEEmb n.isLt
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def address (t : E.Tile) := addressEmb _ (E.slot t)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def vote (z a : Bool) : ℤ := if z = a then 1 else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def ballot (r : E.Row) (q : Query s) : ℤ :=
  (if E.position (E.tile r) = some q.1 then vote q.2 (E.tileBit (E.tile r)) else 0) -
  (if E.Anchor (E.tile r) then vote q.2 (A.word (E.key r) (E.packet r) q.1) else 0)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def token (r : E.Row) (q : Token s) : ℤ :=
  if q.1 = E.address (E.tile r) then E.ballot r q.2 else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem token_jobs (j : A.Job)
    {x : Terminals j.index → Bool} {m : Multiset (E.kit j.index).R}
    (h : (E.kit j.index).Valid x m)
    (k : Index s) (b : Fin (tape s)) (z : Bool) :
    Jobs.total (fun r => E.token r (k, b, z)) (m.map (E.decorate j)) =
    ∑ i : Slots j.index, if k = addressEmb _ i then
      vote z (x (terminal _ (i, b))) -
      vote z (A.bits j (terminal _ (i, b))) else 0 := by
  obtain ⟨V, _, f, rfl⟩ := Multiset.exists_tab m
  have ho := E.position_sum h b fun i z' => if k = addressEmb _ i then vote z z' else 0
  have he := E.position_sum h (first s) fun i _ =>
    if k = addressEmb _ i then vote z (A.bits j (terminal _ (i, b))) else 0
  simp only [Multiset.map_tab, Multiset.sum_tab] at ho he
  refine Eq.trans ?_ ((congrArg₂ (· - ·) ho he).trans ?_)
  · rw [← Finset.sum_sub_distrib]
    simp only [jobTotalApply,
      Multiset.map_tab, Multiset.sum_tab]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [token, ballot, decorate, packet, tile, key, tileBit, Anchor, A.bits_terminal]
    simp only [address]
    by_cases ha : k = addressEmb j.index (E.slot ⟨j.index, f a⟩)
    · by_cases hh : E.position ⟨j.index, f a⟩ = some (first s) <;> simp [ha, hh]; rfl
    · simp [ha]
  · rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split <;> simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def TokensPass (m : Multiset E.Row) :=
  ∀ q, Jobs.total (fun r => E.token r q) m ≤ 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tokens_iff (j : A.Job)
    {x : Terminals j.index → Bool} {m : Multiset (E.kit j.index).R}
    (h : (E.kit j.index).Valid x m) :
    E.TokensPass (m.map (E.decorate j)) ↔ x = A.bits j := by
  constructor
  · intro hpass
    funext t
    obtain ⟨⟨i, b⟩, rfl⟩ := (terminal _).surjective t
    have := hpass (addressEmb _ i, b, x (terminal _ (i, b)))
    rw [E.token_jobs j h] at this
    simp only [EmbeddingLike.apply_eq_iff_eq] at this
    by_contra hn
    simp [vote, hn] at this
  · intro e
    rintro ⟨k, b, z⟩
    rw [E.token_jobs j h, e]
    simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def tint (n : Index s) (o : Socket (E.kit n).K) : Socket E.Color :=
  (⟨n, o.1⟩, ⟨n, o.2⟩)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def socket (t : E.Tile) (p : Port) :=
  E.tint _ ((E.kit t.1).sock t.2 p)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def root (t : E.Tile) : ℤ :=
  if (E.kit t.1).terminal t.2 = some ⟨0, (E.kit t.1).pos⟩ then 1 else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem root_nonneg (t : E.Tile) : 0 ≤ E.root t := by
  unfold root; split <;> decide
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev roots := Jobs.total (fun r => E.root (E.tile r))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Balanced := Bal (E.socket ∘ E.tile)
variable {V : Type} [Fintype V]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bal_iff (g : V → E.Row) (f : V → (E.kit n).R)
    (he : ∀ a, E.tile (g a) = ⟨n, f a⟩) :
    E.Balanced (Multiset.tab g) ↔ Bal (E.kit n).sock (Multiset.tab f) := by
  rw [Balanced, Bal, Bal, sockets_tab, sockets_tab,
      ← inBal_map (s := Multiset.tab (onPorts (E.kit n).sock f)) (E.tint n) (fun _ => rfl) ?_,
      Multiset.map_tab]
  · unfold onPorts
    simp only [Function.comp_apply, he]
    rfl
  · rintro ⟨_, _⟩ ⟨_, _⟩ e; cases e; rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem roots_eq (g : V → E.Row) (f : V → (E.kit n).R)
    (he : ∀ a, E.tile (g a) = ⟨n, f a⟩) :
    E.roots (Multiset.tab g) = (E.kit n).roots (Multiset.tab f) := by
  rw [Knit.roots, Multiset.map_tab, Multiset.count_tab,
      Nat.card_eq_fintype_card, Fintype.card_subtype]
  change ((Multiset.tab g).map _).sum = _
  rw [Multiset.map_tab, Multiset.sum_tab]
  simp only [he]
  simp only [root, ← Finset.sum_filter]
  simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem balanced_emit (j : A.Job) (v : E.State j) : E.Balanced (E.emit j v) := by
  rcases v with ⟨m, h⟩
  obtain ⟨V, _, f, rfl⟩ := Multiset.exists_tab m
  simp only [emit, Multiset.map_tab]
  exact (E.bal_iff _ f (fun _ => rfl)).mpr h.bal
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem roots_emit (j : A.Job) (v : E.State j) : E.roots (E.emit j v) = 1 := by
  rcases v with ⟨m, h⟩
  obtain ⟨V, _, f, rfl⟩ := Multiset.exists_tab m
  simp only [emit, Multiset.map_tab]
  rw [E.roots_eq _ f (fun _ => rfl), h.roots, Int.ofNat_one]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Local := Socket E.Color ⊕ Token s
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def check (r : E.Row) : E.Local → ℤ :=
  Sum.elim (socketCharge (E.socket ∘ E.tile) r) (E.token r)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Good (m : Multiset E.Row) :=
  ∀ c : E.Local, Jobs.total (fun r => E.check r c) m ≤ 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem good_iff (m : Multiset E.Row) : E.Good m ↔ E.Balanced m ∧ E.TokensPass m := by
  rw [Balanced, ← socketCharge_le_iff]
  obtain ⟨V, _, g, rfl⟩ := Multiset.exists_tab m
  simp only [Good, Sum.forall, check, Sum.elim_inl, Sum.elim_inr, TokensPass, jobTotalApply,
    Multiset.map_tab, Multiset.sum_tab,
    Finset.sum_apply]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem good_emit (j : A.Job) (v : E.State j) : E.Good (E.emit j v) :=
  (E.good_iff _).mpr ⟨E.balanced_emit _ _, (E.tokens_iff j v.valid).mpr rfl⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem decode (w : A.Worker) (m : Multiset E.Row) (hne : m ≠ 0)
    (hp : ∀ r ∈ m, E.tag r = w) (hr : E.roots m ≤ 1) (hg : E.Good m) :
    ∃ j, A.worker j = w ∧ ∃ v, E.emit j v = m := by
  rcases w with ⟨k, n⟩
  obtain ⟨V, _, g, rfl⟩ := Multiset.exists_tab m
  obtain ⟨hb, ht⟩ := (E.good_iff _).mp hg
  have htag (a) := hp (g a) (Multiset.mem_tab.mpr ⟨a, rfl⟩)
  choose f hf using show ∀ a, ∃ r, E.tile (g a) = ⟨n, r⟩ from by
    intro a
    have he : (E.tile (g a)).1 = n := congrArg Prod.snd (htag a)
    subst n; exact ⟨_, rfl⟩
  rw [E.roots_eq g f hf] at hr
  obtain ⟨x, hx⟩ := (Knit.existsUnique_valid ((E.bal_iff g f hf).mp hb)
    (by omega) (by simpa [← Multiset.card_eq_zero, Multiset.card_tab] using hne)).exists
  choose pick _ hpick using fun i => E.each f hx i (first s)
  let j : A.Job := ⟨k, n, fun i => E.packet (g (pick i))⟩
  have decorated : (Multiset.tab f).map (E.decorate j) = Multiset.tab g := by
    rw [Multiset.map_tab]
    refine congrArg Multiset.tab (funext fun a => Subtype.ext
      (Prod.ext (Prod.ext (congrArg Prod.fst (htag a)).symm (hf a).symm) ?_))
    let t : E.Tile := ⟨n, f a⟩
    change (if E.Anchor t then E.packet (g (pick (E.slot t))) else A.blank) = E.packet (g a)
    split
    · rename_i ha; rw [← hpick (E.slot t) a ⟨rfl, ha⟩]
    · rename_i ha
      refine ((g a).property ?_).symm
      change ¬ E.Anchor (E.tile (g a))
      rw [hf]; exact ha
  have bits := (E.tokens_iff j hx).mp (by rw [decorated]; exact ht)
  subst x
  exact ⟨j, rfl, ⟨_, hx⟩, decorated⟩
end Stage
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut
end
end
end Source334
section Source335
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut
open Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem jobFiberApply {X K : Type} (f : X → K) (m : Multiset X) (k : K) :
    Jobs.fiber f m k = m.filter (fun x => f x = k) := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem total_at {X C : Type} (q : X → C → ℤ) (m : Multiset X) (c : C) :
    Jobs.total q m c = Jobs.total (fun r => q r c) m := by
  obtain ⟨V, _, f, rfl⟩ := Multiset.exists_tab m
  simp only [jobTotalApply,
    Multiset.map_tab, Multiset.sum_tab, Finset.sum_apply]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem total_mix {X : Type} (p q : X → ℤ) (a : ℤ) (m : Multiset X) :
    Jobs.total (fun r => p r + a * q r) m = Jobs.total p m + a * Jobs.total q m := by
  obtain ⟨V, _, f, rfl⟩ := Multiset.exists_tab m
  simp only [jobTotalApply, Multiset.map_tab, Multiset.sum_tab, Finset.sum_add_distrib, Finset.mul_sum]
namespace Stage
variable {s : Scale} {A : Starter s} (E : Stage A)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def post (r : E.Row) : A.Public → ℤ :=
  if E.Anchor (E.tile r) then postAt (E.packet r).1 (E.packet r).2.val else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def unitCharge (r : E.Row) : ℤ :=
  if E.Anchor (E.tile r) then 1 else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def fee (t : E.Tile) := (E.kit t.1).charge t.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def score (t : E.Tile) := (E.kit t.1).wt t.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def mix (r : E.Row) (d : E.C.D) (a : ℤ) :=
  E.fee (E.tile r) d + a * E.post r A.hot
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev aggregate := Jobs.aggregate E.emit
variable (p : A.Profile) (v : Jobs.Choices E.State p)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem total_post (c : A.Public) :
    Jobs.total (fun r => E.post r c) (E.aggregate p v) = A.net p c := by
  rw [← total_at, aggregate, Jobs.aggregate, map_sum]
  refine congrFun (Finset.sum_congr rfl fun j _ => ?_) c
  exact E.anchor_sum _ (v j) (fun a => postAt a.1 a.2.val)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem total_unit :
    Jobs.total E.unitCharge (E.aggregate p v) = (Capsule.volume p : ℤ) := by
  rw [aggregate, Jobs.aggregate, map_sum, Capsule.volume, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simpa [Capsule.length] using! E.anchor_sum _ (v j) (fun _ => (1:ℤ))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem total_fee :
    Jobs.total (fun r => E.fee (E.tile r)) (E.aggregate p v) = E.cost p v := by
  rw [aggregate, Jobs.aggregate, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change (((v j).rows.map _).map _).sum = _
  rw [Multiset.map_map]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem total_blend (d : E.C.D) (a : ℤ) :
    Jobs.total (fun r => E.mix r d a) (E.aggregate p v) =
      E.cost p v d + a * A.temperature p := by
  unfold mix
  rw [total_mix, total_post, ← total_at, total_fee]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem colorFinite : Finite E.Color := by
  let aux (n) : Finite (E.kit n).K := (E.C.tiny n).finiteKey
  exact inferInstance
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tileFinite : Finite E.Tile := by
  let aux (n) : Finite (E.kit n).R := (E.kit n).finite
  exact inferInstance
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Small := Option E.C.D
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Coord := A.Public ⊕ E.Small ⊕ A.Key ⊕ (A.Worker × E.Local)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def tax (r : E.Row) (d : E.Small) : ℤ :=
  d.elim (E.unitCharge r) (fun a => E.mix r a (E.gate.slope a))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def offset (d : E.Small) : ℤ :=
  - d.elim (quota s : ℤ) E.gate.limit
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def perKey (r : E.Row) := postAt (E.key r) (E.root (E.tile r))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def perWorker (r : E.Row) (u : A.Worker × E.Local) :=
  if u.1 = E.tag r then E.check r u.2 else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev output : Soup s where
  Row := E.Row
  Coord := E.Coord
  Key := A.Key
  row_fin := by
    let := A.key_fin
    let := E.tileFinite
    let := A.packetCodec.finite_dom
    infer_instance
  coord_fin := by
    let := A.key_fin
    let := A.coord_fin
    let := E.C.finite
    let := E.colorFinite
    infer_instance
  key_fin := A.key_fin
  key := E.key
  cap := volume s * s.B 1
  charge r := Sum.elim (E.post r)
    (Sum.elim (E.tax r) (Sum.elim (E.perKey r) (E.perWorker r)))
  extCharge a b := Sum.elim (A.publicExt a b) (Sum.elim (once s E.offset a) 0)
  threshold := Sum.elim A.publicThreshold (Sum.elim (fun _ => false)
    (Sum.elim (fun _ => true) (fun _ => false)))
  exp r := E.mix r E.gate.τ 1
  weight r := E.score (E.tile r)
  weight_bound r := (E.kit _).cheap (E.tile r).2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem small : E.output.SmallB := by
  change volume s * s.B 1 ≤ _
  exact ExplicitEstimates.estPhaseBOutput144 s
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def ChargesOK (x : s.Input) (m : Multiset E.Row) :=
  ∀ c, E.output.charges m c + ∑ a, E.output.extCharge a (x a) c ≤
    (E.output.threshold c).toNat
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem charges_iff (x : s.Input) (m : Multiset E.Row) :
    E.ChargesOK x m ↔
      (∀ c, Jobs.total (fun r => E.post r c) m + ∑ a, A.publicExt a (x a) c ≤
        (A.publicThreshold c).toNat) ∧
      (∀ d, Jobs.total (fun r => E.tax r d) m + E.offset d ≤ 0) ∧
      (∀ k, Jobs.total (fun r => E.perKey r k) m ≤ 1) ∧
      ∀ u, Jobs.total (fun r => E.perWorker r u) m ≤ 0 := by
  change (∀ c, Jobs.total E.output.charge m c + _ ≤ _) ↔ _
  simp_rw [total_at]
  simp only [Coord, Sum.forall, Sum.elim_inl, Sum.elim_inr, sum_once, Pi.zero_apply,
    Finset.sum_const_zero, add_zero]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem total_worker (m : Multiset E.Row) (w : A.Worker) (c : E.Local) :
    Jobs.total (fun r => E.perWorker r (w, c)) m =
      Jobs.total (fun r => E.check r c) (Jobs.fiber E.tag m w) := by
  simp only [jobTotalApply, jobFiberApply, sum_filter_post]
  simp only [perWorker, eq_comm (a := w)]
  congr 2
  funext r; split_ifs <;> rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem roots_fiber (m : Multiset E.Row) (w : A.Worker) :
    E.roots (Jobs.fiber E.tag m w) ≤ Jobs.total (fun r => E.perKey r w.1) m := by
  simp only [roots, jobTotalApply, jobFiberApply, sum_filter_post]
  obtain ⟨V, _, f, rfl⟩ := Multiset.exists_tab m
  simp only [Multiset.map_tab, Multiset.sum_tab, perKey, postAt_apply]
  refine Finset.sum_le_sum fun a _ => ?_
  split
  · rename_i h; subst w; simp [tag]
  · split
    · exact E.root_nonneg _
    · exact le_rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem localize (x : s.Input) (m : Multiset E.Row) (h : E.output.Valid x m)
    (w : A.Worker) (hne : Jobs.fiber E.tag m w ≠ 0) :
    ∃ j, A.worker j = w ∧ ∃ v, E.emit j v = Jobs.fiber E.tag m w := by
  obtain ⟨_, _, hk, hw⟩ := (E.charges_iff x m).mp h.charges
  exact E.decode w _ hne (fun _ hr => ((Jobs.mem_fiber _).mp hr).2)
    ((E.roots_fiber ..).trans (hk _))
    (fun c => (E.total_worker m w c) ▸ hw (w, c))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem worker_checks (hd : Jobs.Distinct A.worker p) (u : A.Worker × E.Local) :
    Jobs.total (fun r => E.perWorker r u) (E.aggregate p v) ≤ 0 := by
  rcases u with ⟨w, c⟩
  rw [total_worker]
  by_cases h : ∃ j : p, A.worker j.val = w
  · obtain ⟨j, rfl⟩ := h
    rw [aggregate, E.faithful.read hd]
    exact E.good_emit _ _ _
  · rw [aggregate, E.faithful.read_miss _ _ _ (not_exists.mp h), map_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem key_job (k : A.Key) (j : A.Job) (t : E.State j) :
    Jobs.total (fun r => E.perKey r k) (E.emit j t) =
      if k = j.key then 1 else 0 := by
  obtain ⟨V, _, f, hf⟩ := Multiset.exists_tab (E.emit j t)
  have hk (a : V) : E.key (f a) = j.key :=
    congrArg Prod.fst (E.emit_tagged j t _ (hf ▸ Multiset.mem_tab.mpr ⟨a, rfl⟩))
  rw [← E.roots_emit j t, ← hf]
  simp only [roots, jobTotalApply, perKey,
    Multiset.map_tab, Multiset.sum_tab, postAt_apply, hk]
  split <;> simp_all
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem key_checks :
    (∀ k, Jobs.total (fun r => E.perKey r k) (E.aggregate p v) ≤ 1) ↔
      Jobs.Distinct Capsule.key p := by
  simp only [aggregate, Jobs.aggregate, map_sum, key_job, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_le_one,
    Finset.card_le_one_iff, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h _ _ e => h _ rfl e, fun h _ _ _ e f => h (e.symm.trans f)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tax_checks :
    (∀ d, Jobs.total (fun r => E.tax r d) (E.aggregate p v) + E.offset d ≤ 0) ↔
      Capsule.volume p ≤ quota s ∧ E.Accept p v := by
  simp only [Small, Option.forall, tax, offset, Option.elim_none, Option.elim_some,
    total_unit, total_blend, ← sub_eq_add_neg, sub_nonpos, Int.ofNat_le]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem aggregate_charges (x : s.Input) (hd : Jobs.Distinct A.worker p) :
    E.ChargesOK x (E.aggregate p v) ↔ A.Allowed x p ∧ E.Accept p v := by
  rw [charges_iff, key_checks, tax_checks]
  simp_rw [total_post]
  exact ⟨fun ⟨a, ⟨vol, h⟩, d, _⟩ => ⟨⟨d, vol, a⟩, h⟩, fun ⟨hp, h⟩ =>
    ⟨hp.admits, ⟨hp.volume, h⟩, hp.distinct, E.worker_checks _ _ hd⟩⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem aggregate_size :
    (E.aggregate p v).card = ∑ j : p, (v j).rows.card := by
  simp [aggregate, Jobs.aggregate, Multiset.card_sum, emit]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem aggregate_exponent :
    E.output.exponent (E.aggregate p v) = E.exponent p v :=
  (E.total_blend p v _ _).trans (by rw [one_mul, add_comm]; rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem aggregate_valid (x : s.Input) (hd : Jobs.Distinct A.worker p) :
    E.output.Valid x (E.aggregate p v) ↔ A.Allowed x p ∧ E.Accept p v := by
  refine ⟨fun hv => (E.aggregate_charges p v x hd).mp hv.charges, fun h => ?_⟩
  obtain ⟨hs, hl, hu⟩ := E.bounds h.1 h.2
  exact ⟨(E.aggregate_size p v).trans_le hs,
    hl.trans_eq (E.aggregate_exponent p v).symm,
    (E.aggregate_exponent p v).trans_le hu,
    (E.aggregate_charges p v x hd).mpr h⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem aggregate_term :
    E.output.term (E.aggregate p v) = E.term p v := by
  rw [Soup.term, aggregate_exponent, aggregate, Jobs.aggregate,
      Starter.weights_sum, term]
  refine congrArg (_ * ·) (congrArg Int.cast (Finset.prod_congr rfl fun j _ => ?_))
  rw [Soup.weights, emit, Multiset.map_map]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem value_eq (x : s.Input) :
    E.output.val x = E.value x := by
  let := A.jobFinite
  let := @Knit.cfgEnum
  refine (E.faithful.tally _ _ (A.Allowed x) E.Accept (E.localize x)
    (fun p h _ _ e => h.distinct (congrArg Prod.fst e))
    (fun p hd v => E.aggregate_valid p v x hd)).trans ?_
  refine finsum_congr fun p => ?_
  rw [bundle_eq]
  exact finsum_congr fun _ => E.aggregate_term _ _
open Codec
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev w (s : Scale) := s.B 30000
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev budget (s : Scale) := s.B (10^600)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev rawCodec : Codec E.Raw :=
  let _ft := E.tileFinite
  (A.data.key.prod (tiny E.Tile)).prod A.packetCodec
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev rowCodec : Codec E.Row := E.rawCodec.subtype E.Allowed
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev workerCodec (A : Starter s) := A.data.key.prod (tiny (Index s))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev localCodec : Codec E.Local :=
  let _fc := E.colorFinite
  ((tiny E.Color).prod (tiny E.Color)).sum
    ((tiny (Index s)).prod (tiny (Query s)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev coordCodec : Codec E.Coord :=
  let _fd := E.C.finite
  A.publicCodec.sum ((tiny E.Small).sum
    (A.data.key.sum ((workerCodec A).prod E.localCodec)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem short {X : Type} [Finite X]
    (h : Nat.card X ≤ 2 ^ s.B 20000) :
    (tiny X).Fast (w s) (s.B 21000) := by
  have hlen : Nat.clog 2 (Nat.card X) ≤ s.B 20000 :=
    (Nat.clog_le_iff_le_pow (by decide)).mpr h
  exact (fast_tiny _).mono (by exact ExplicitEstimates.estPhaseBOutput307 s (hlen))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem short_sigma {F : Index s → Type} [∀ n, Finite (F n)]
    (h : ∀ n, Nat.card (F n) ≤ 2 ^ s.B 10100) :
    Nat.card (Sigma F) ≤ 2 ^ s.B 20000 := by
  rw [Nat.card_sigma]
  refine (Finset.sum_le_sum (fun n _ => h n)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  exact ExplicitEstimates.estPhaseBOutput315 s
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem tile_fast :
    let _ft := E.tileFinite
    (tiny E.Tile).Fast (w s) (s.B 21000) := by
  intro _ft
  let aux (n) : Finite (E.kit n).R := (E.kit n).finite
  exact short (short_sigma (fun n => (E.C.tiny n).records))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem tile_len :
    let _ft := E.tileFinite
    (tiny E.Tile).len ≤ max 4 (w s) := by
  intro _ft
  exact ExplicitEstimates.estPhaseBOutput321 s (E.tile_fast.len_le)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem small_card : Nat.card E.Small ≤ s.B 2 := by
  let := E.C.finite
  let := Fintype.ofFinite E.C.D
  rw [Nat.card_eq_fintype_card, Fintype.card_option, ← Nat.card_eq_fintype_card]
  exact ExplicitEstimates.estPhaseBOutput326 s (E.C.dim)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem query_card : Fintype.card (Query s) ≤ s.B (10^240) := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  exact ExplicitEstimates.estPhaseBOutput330 s
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem widen : width s ≤ w s := by exact ExplicitEstimates.estPhaseBOutput332 s
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem coord_fast : E.coordCodec.Fast (w s) (budget s) := by
  let := E.colorFinite
  let := E.C.finite
  have C : (tiny E.Color).Fast (w s) (s.B 21000) := by
    let aux (n) : Finite (E.kit n).K := (E.C.tiny n).finiteKey
    exact short (short_sigma (fun n => (E.C.tiny n).alphabet))
  have I : (tiny (Index s)).Fast (w s) (s.B 21000) :=
    short (by rw [Nat.card_fin]; exact ExplicitEstimates.estPhaseBOutput339 s)
  have D : (tiny E.Small).Fast (w s) (s.B 21000) :=
    short (by exact ExplicitEstimates.estPhaseBOutput341 s (E.small_card))
  have Q : (tiny (Query s)).Fast (w s) (s.B 21000) :=
    short (by rw [Nat.card_eq_fintype_card]; exact ExplicitEstimates.estPhaseBOutput343 s (query_card (s := s)))
  have L := (C.prod C).sum (I.prod Q)
  have K := A.data.key_fast.widen widen
  exact ((A.public_fast.widen widen).sum (D.sum (K.sum ((K.prod I).prod L)))).mono
    (by exact ExplicitEstimates.estPhaseBOutput347 s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem threshold_easy :
    Bit (w s) E.coordCodec.src (budget s) E.output.threshold := by
  exact (((A.data.threshold_easy.widen widen).sumElim (.const (k := 0) _)).sumElim
    ((Bit.const (k := 0) _).sumElim
      ((Bit.const (k := 0) _).sumElim (.const (k := 0) _)))).mono (by exact ExplicitEstimates.estPhaseBOutput353 s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem row_fast : E.rowCodec.Fast (w s) (budget s) := by
  have F := ((A.data.key_fast.widen widen).prod E.tile_fast).prod (A.packet_fast.widen widen)
  have h := Easy.id (w := w s) (k := 0) E.rawCodec
  refine (F.subtype (((h.fst.snd.gate_test E.tile_len E.Anchor).not).imp
    (h.snd.eq_const A.blank))).mono ?_
  rw [Nat.mul_zero]; exact ExplicitEstimates.estPhaseBOutput360 s (A.packet_fast.len_le)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem key_easy {k} : A.data.key.Easy (w s) E.rowCodec.src k E.key :=
  (Easy.id E.rowCodec).val.fst.fst
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem packet_easy {k} : A.packetCodec.Easy (w s) E.rowCodec.src k E.packet :=
  (Easy.id E.rowCodec).val.snd
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem tile_easy :
    let _ft := E.tileFinite
    (tiny E.Tile).Easy (w s) E.rowCodec.src 0 E.tile :=
  (Easy.id E.rowCodec).val.fst.snd
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem anchor_easy :
    Test (w s) E.rowCodec.src 1 (fun r => E.Anchor (E.tile r)) := by
  simpa only [Nat.mul_zero] using E.tile_easy.gate_test E.tile_len E.Anchor
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem any_tile {X : Type} {c : Codec X} (f : E.Tile → X) :
    c.Easy (w s) E.rowCodec.src 1 (fun r => f (E.tile r)) := by
  simpa only [Nat.mul_zero] using E.tile_easy.gate_easy (d := c) E.tile_len f
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem any_amount (f : E.Tile → ℤ) :
    Digits (w s) E.rowCodec.src 1 (fun r => f (E.tile r)) := by
  simpa only [Nat.mul_zero] using E.tile_easy.gate_digits E.tile_len f
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem post_emits :
    A.publicCodec.Emits (w s) E.rowCodec.src (s.B (10^250)) E.post :=
  (Emits.ite E.anchor_easy (A.posting E.packet_easy) (Emits.zero (k := 0))).mono
    (by exact ExplicitEstimates.estPhaseBOutput388 s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem mix_fast (d : E.C.D) {a : ℤ} (ha : |a| ≤ 1) :
    Digits (w s) E.rowCodec.src (s.B (10^300)) (fun r => E.mix r d a) ∧
      ∀ r, (E.mix r d a).natAbs ≤ 2 ^ s.B (10^270) := by
  have hm (r : E.Row) : (a * E.post r A.hot).natAbs ≤ 2 ^ s.B (10^260) := by
    have : a.natAbs ≤ 1 := by simpa [← Int.ofNat_le]
    rw [Int.natAbs_mul]
    exact ExplicitEstimates.estPhaseBOutput396 s (this) (E.post_emits.bound_two r A.hot)
  have hf (t : E.Tile) : (E.fee t d).natAbs ≤ 2 ^ s.B 1 := by
    rw [← Int.ofNat_le, Int.natCast_natAbs, Int.natCast_pow]
    exact (E.C.tiny _).charge t.2 d
  have h (r) : (E.mix r d a).natAbs ≤ 2 ^ s.B (10^270) := by
    refine (Int.natAbs_add_le ..).trans ?_
    exact ExplicitEstimates.estPhaseBOutput402 s (hf (E.tile r)) (hm r)
  have hp := E.post_emits.eval (Easy.const (k := 0) A.hot)
  refine ⟨((E.any_amount (E.fee · d)).add
    ((Digits.const (k := 0) a).mul hp _ hm) _ h).mono ?_, h⟩
  exact ExplicitEstimates.estPhaseBOutput406 s (A.public_fast.len_le)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem tax_emits :
    let _fd := E.C.finite
    (tiny E.Small).Emits (w s) E.rowCodec.src (s.B (10^300)) E.tax := by
  intro _fd
  let := Fintype.ofFinite E.Small
  refine .dense ?_ ?_ ?_
  · rintro (_ | d)
    · exact (E.any_amount (fun t => if E.Anchor t then 1 else 0)).mono (s.B_pos _)
    · exact (E.mix_fast d (E.C.slope d)).1
  · rintro r (_ | d)
    · change (E.unitCharge r).natAbs ≤ _
      unfold unitCharge
      split
      · exact Nat.one_le_pow _ _ (by decide)
      · exact Nat.zero_le _
    · exact ((E.mix_fast d (E.C.slope d)).2 r).trans (by exact ExplicitEstimates.estPhaseBOutput421 s)
  · rw [← Nat.card_eq_fintype_card]; exact ExplicitEstimates.estPhaseBOutput422 s (E.small_card)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem key_emits :
    A.data.key.Emits (w s) E.rowCodec.src 1 E.perKey := by
  refine .single E.key_easy (E.any_amount E.root) ?_ le_rfl
  intro r
  unfold root
  split <;> decide
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem ballot_emits :
    (tiny (Query s)).Emits (w s) E.rowCodec.src (s.B (10^250)) E.ballot := by
  refine .dense ?_ ?_ (by exact ExplicitEstimates.estPhaseBOutput435 s (query_card (s := s)))
  · intro q
    have hw := A.word_easy (E.key_easy (k := 0)) E.packet_easy q.1
    let f (p : E.Tile × Bool) :=
      (if E.position p.1 = some q.1 then vote q.2 (E.tileBit p.1) else 0)
        - if E.Anchor p.1 then vote q.2 p.2 else 0
    refine ((E.tile_easy.prod (easy_bool_iff.mpr hw)).gate_digits ?_ f).mono ?_
    · rw [len_prod, len_bool]; exact ExplicitEstimates.estPhaseBOutput442 s (E.tile_fast.len_le)
    · rw [Nat.mul_zero]; exact ExplicitEstimates.estPhaseBOutput443 s
  · intro r q
    refine le_trans ?_ (Nat.one_le_pow _ _ (by decide))
    unfold ballot vote
    split_ifs <;> decide
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem token_emits :
    ((tiny (Index s)).prod (tiny (Query s))).Emits
      (w s) E.rowCodec.src (s.B (10^250)) E.token := by
  apply (E.ballot_emits.tag ((E.any_tile E.address).mono (s.B_pos _))).congr
  intro r q
  unfold token
  split <;> simp_all
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem check_emits :
    E.localCodec.Emits (w s) E.rowCodec.src (s.B (10^260)) E.check := by
  let := E.colorFinite
  refine ((emits_socketCharge (sock := E.socket ∘ E.tile)
    (fun p => E.any_tile (E.socket · p)) le_rfl).sumElim E.token_emits).mono ?_
  exact ExplicitEstimates.estPhaseBOutput461 s
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem worker_emits :
    ((workerCodec A).prod E.localCodec).Emits (w s) E.rowCodec.src (s.B (10^260)) E.perWorker := by
  apply (E.check_emits.tag (u := E.tag)
    ((E.key_easy.prod (E.any_tile Sigma.fst)).mono (s.B_pos _))).congr
  intro r u
  unfold perWorker
  split <;> simp_all
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem charge_emits :
    E.coordCodec.Emits (w s) E.rowCodec.src (budget s) E.output.charge :=
  (E.post_emits.sumElim (E.tax_emits.sumElim (E.key_emits.sumElim E.worker_emits))).mono
    (by exact ExplicitEstimates.estPhaseBOutput474 s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem once_emits {X : Type} [Finite X] {c : Codec X} (f : X → ℤ)
    (hf : ∀ x, (f x).natAbs ≤ 2 ^ s.B (10^200))
    (hc : Nat.card X ≤ s.B 2) :
    c.Emits (w s) (Soup.inputCodec s).src (s.B (10^220)) (fun p => once s f p.1) := by
  let := Fintype.ofFinite X
  have h : c.Emits (w s) (Soup.inputCodec s).src (s.B (10^200)) (fun _ => f) :=
    .dense (fun _ => .const _) (fun _ => hf) (by rw [← Nat.card_eq_fintype_card]; exact ExplicitEstimates.estPhaseBOutput484 s (hc))
  refine (Emits.ite ((Easy.id (k := 0) _).fst.eq_const _) h (Emits.zero (k := 0))).mono ?_
  rw [len_word, Nat.card_fin]; exact ExplicitEstimates.estPhaseBOutput486 s
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem ext_emits :
    E.coordCodec.Emits (w s) (Soup.inputCodec s).src (budget s)
      (fun p => E.output.extCharge p.1 p.2) := by
  let := E.C.finite
  have hp (x) : (A.offsets x).natAbs ≤ 2 ^ s.B (10^200) := by
    rcases x with (_ | (_ | _))
    · rw [Starter.offsets, extra, Int.natAbs_neg, Int.natAbs_natCast]
      exact ExplicitEstimates.estPhaseBOutput494 s (A.small.cap)
    · rw [Starter.offsets, extra, Int.natAbs_neg, Int.natAbs_natCast]
      exact ExplicitEstimates.estPhaseBOutput496 s
    · exact Nat.zero_le _
  have hd (d) : (E.offset d).natAbs ≤ 2 ^ s.B (10^200) := by
    rw [offset, Int.natAbs_neg]
    cases d with
    | none =>
      rw [Option.elim_none, Int.natAbs_natCast]; exact ExplicitEstimates.estPhaseBOutput502 s
    | some d =>
      have h : (E.gate.limit d).natAbs ≤ s.D := by
        rw [← Int.ofNat_le, Int.natCast_natAbs]; exact E.C.limit d
      exact h.trans (by exact ExplicitEstimates.estPhaseBOutput506 s)
  have hc : Nat.card Extra ≤ s.B 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_bool]
    exact ExplicitEstimates.estPhaseBOutput509 s
  exact (((A.data.ext_emits.widen widen).sumElim (once_emits _ hp hc)).sumElim
    ((once_emits _ hd E.small_card).sumElim (Emits.zero (k := 0)))).mono
    (by exact ExplicitEstimates.estPhaseBOutput512 s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fast : E.output.FastB := by
  obtain ⟨he, hs⟩ := E.mix_fast E.gate.τ (a := 1) (by decide)
  exact ⟨{
    row := E.rowCodec
    key := A.data.key
    coord := E.coordCodec
    row_fast := E.row_fast
    key_fast := (A.data.key_fast.widen widen).mono (by exact ExplicitEstimates.estPhaseBOutput521 s)
    coord_fast := E.coord_fast
    key_easy := E.key_easy
    threshold_easy := E.threshold_easy
    weight_easy := (E.any_amount E.score).mono (s.B_pos _)
    exp_small r := (hs r).trans (by exact ExplicitEstimates.estPhaseBOutput526 s)
    exp_easy := he.mono (by exact ExplicitEstimates.estPhaseBOutput527 s)
    charge_emits := E.charge_emits
    ext_emits := E.ext_emits
  }⟩
end Stage
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem assemblyStep : CompressionImpliesPhaseB := by
  intro h
  obtain ⟨T, hT⟩ := Stage.obtain_stage h
  refine ⟨T, ?_⟩
  rintro s hs A small ⟨f⟩
  obtain ⟨E⟩ := hT s hs ⟨A, small, f⟩
  refine ⟨E.output, E.small, E.fast, fun x => ?_⟩
  rw [E.value_eq]
  exact E.value_near x
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut
end
end
end Source335
end Port322
namespace Port322
section Source008
section
noncomputable section
namespace OAI.NumberTheory.ABC.Witt
universe u v
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure W (p s : ℕ) (R : Type*) where
  slot : Fin s → R
namespace W
variable {p s : ℕ} {R : Type u} {S : Type v}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ext {x y : W p s R} (h : ∀ j, x.slot j = y.slot j) : x = y := by
  cases x; cases y; exact congrArg mk (funext h)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def slotEquiv : W p s R ≃ (Fin s → R) :=
  ⟨slot, mk, fun _ => rfl, fun _ => rfl⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def mathEquiv : W p s R ≃ TruncatedWittVector p s R :=
  ⟨fun x => .mk p x.slot, fun x => mk fun j => x.coeff j, fun _ => rfl, fun _ => rfl⟩
variable [Fact p.Prime] [CommRing R] [CommRing S]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def setup : { _c : CommRing (W p s R) //
    letI := _c
    (∀ x y : W p s R, mathEquiv (x + y) = mathEquiv x + mathEquiv y) ∧
    ∀ x y : W p s R, mathEquiv (x * y) = mathEquiv x * mathEquiv y } :=
  ⟨mathEquiv.commRing, fun _ _ => rfl, fun _ _ => rfl⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev ringData : CommRing (W p s R) := setup.val
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def mathRingEquiv :
    let _wr := @W.ringData.{u}
    W p s R ≃+* TruncatedWittVector p s R :=
    let _wr := @W.ringData.{u}
    {
      toEquiv := mathEquiv
      map_add' := setup.property.1
      map_mul' := setup.property.2 }
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def ofFull :
    let _wr := @W.ringData.{u}
    WittVector p R →+* W p s R :=
    let _wr := @W.ringData.{u}
    mathRingEquiv.symm.toRingHom.comp (WittVector.truncate s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem slot_ofFull (x : WittVector p R) (j : Fin s) :
    (ofFull x).slot j = x.coeff j := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ofFull_surjective : Function.Surjective (ofFull (p := p) (R := R) (s := s)) :=
  let _wr := @W.ringData.{u}
  mathRingEquiv.symm.surjective.comp (WittVector.truncate_surjective _ _ _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def ofDesc (f : W p s R → S) (g : WittVector p R →+* S)
    (h : ∀ x, f (ofFull x) = g x) :
    let _wr := @W.ringData.{u}
    W p s R →+* S :=
    let _wr := @W.ringData.{u}
    {
      toFun := f
      map_one' := by rw [← map_one ofFull, h, map_one]
      map_zero' := by rw [← map_zero ofFull, h, map_zero]
      map_add' a b := by
        obtain ⟨x,rfl⟩ := ofFull_surjective a; obtain ⟨y,rfl⟩ := ofFull_surjective b
        rw [← map_add, h, map_add, h, h]
      map_mul' a b := by
        obtain ⟨x,rfl⟩ := ofFull_surjective a; obtain ⟨y,rfl⟩ := ofFull_surjective b
        rw [← map_mul, h, map_mul, h, h] }
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def map {F : Type*} [FunLike F R S] [RingHomClass F R S] (f : F) :
    let _wr := @W.ringData.{u}
    let _ws := @W.ringData.{v}
    W p s R →+* W p s S :=
    let _wr := @W.ringData.{u}
    let _ws := @W.ringData.{v}
    ofDesc (fun x => mk fun j => f (x.slot j)) (ofFull.comp (WittVector.map (f : R →+* S)))
        (by intro x; apply W.ext; intro j; simp [slot_ofFull])
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def base [NeZero s] :
    let _wr := @W.ringData.{u}
    W p s R →+* R :=
    let _wr := @W.ringData.{u}
    ofDesc (fun x => x.slot 0) WittVector.constantCoeff (fun _ => rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def teich :
    let _wr := @W.ringData.{u}
    R →*₀ W p s R :=
    let _wr := @W.ringData.{u}
    {
      ofFull.toMonoidHom.comp (WittVector.teichmuller p) with
      map_zero' := by simp }
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def trunc {t : ℕ} (h : t ≤ s) :
    let _wr := @W.ringData.{u}
    W p s R →+* W p t R :=
    let _wr := @W.ringData.{u}
    ofDesc (fun x => mk fun j => x.slot (Fin.castLE h j)) ofFull (fun _ => rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Starts (n : ℕ) (x : W p s R) : Prop :=
  ∀ j : Fin s, j.val < n → x.slot j = 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem slot_zero (j : Fin s) :
    let _wr := @W.ringData.{u}
    (0 : W p s R).slot j = 0 := by
  intro _wr
  rw [← map_zero ofFull, slot_ofFull, WittVector.zero_coeff]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem slot_map {F : Type*} [FunLike F R S] [RingHomClass F R S]
    (f : F) (x : W p s R) (j : Fin s) :
    (map f x).slot j = f (x.slot j) := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem base_apply [NeZero s] (x : W p s R) : base x = x.slot 0 := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem slot_teich (r : R) (j : Fin s) :
    (teich (p := p) r).slot j = if j.val = 0 then r else 0 := by
  change (WittVector.teichmuller p r).coeff j.val = _
  cases j.val <;> simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem slot_trunc {t : ℕ} (h : t ≤ s) (x : W p s R) (j : Fin t) :
    (trunc h x).slot j = x.slot (Fin.castLE h j) := rfl
end W
end OAI.NumberTheory.ABC.Witt
end
end
end Source008
section Source009
section
noncomputable section
namespace OAI.NumberTheory.ABC.Witt
open MvPolynomial
variable {σ τ R : Type*} [CommSemiring R]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def OnSupp (P : (σ →₀ ℕ) → Prop) (f : MvPolynomial σ R) : Prop :=
  ∀ m ∈ f.support, P m
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Deg (w : σ → ℝ) (d : ℝ) (f : MvPolynomial σ R) : Prop :=
  OnSupp (fun m => Finsupp.weight w m ≤ d) f
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Low (w : σ → ℝ) (d : ℝ) (f : MvPolynomial σ R) : Prop :=
  OnSupp (fun m => d ≤ Finsupp.weight w m) f
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def High (w : σ → ℝ) (d : ℝ) (f : MvPolynomial σ R) : Prop :=
  OnSupp (fun m => d < Finsupp.weight w m) f
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Homog (w : σ → ℝ) (d : ℝ) (f : MvPolynomial σ R) : Prop :=
  OnSupp (fun m => Finsupp.weight w m = d) f
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def coeffL (m : σ →₀ ℕ) : MvPolynomial (σ ⊕ τ) R →ₗ[R] MvPolynomial τ R :=
  ((lcoeff (MvPolynomial τ R) m).restrictScalars R).comp (sumAlgEquiv R σ τ).toLinearMap
open Classical in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def keep (P : (σ →₀ ℕ) → Prop) : MvPolynomial σ R →ₗ[R] MvPolynomial σ R :=
  let e := (AddMonoidAlgebra.coeffLinearEquiv R :
    MvPolynomial σ R ≃ₗ[R] (σ →₀ ℕ) →₀ R)
  let g : ((σ →₀ ℕ) →₀ R) →ₗ[R] (σ →₀ ℕ) →₀ R :=
    { Finsupp.filterAddHom P with map_smul' := by intros; exact Finsupp.filter_smul }
  e.symm.toLinearMap.comp (g.comp e.toLinearMap)
end OAI.NumberTheory.ABC.Witt
end
end
end Source009

end Port322
