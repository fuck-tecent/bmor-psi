import Conjectures.Cuts.Refute4998dbfc9fb34e7526642050.Part014

open MeasureTheory

namespace Port322
section Source216
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor
variable {S X Y I J : Type}
variable [PseudoMetricSpace S]
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem TP.shared_of_subset [Finite I] [Finite J] [Nonempty J] [Finite X]
    {f : I → S} {g : J → S} {p : ℝ}
    (h : TP (Layout.shared f X) (shared I X ℂ) p) (hs : Set.range g ⊆ Set.range f) :
    TP (Layout.shared g X) (shared J X ℂ) p := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite I
  choose j hj using fun k => hs (Set.mem_range_self (f := g) k)
  let := Fintype.ofFinite J
  have : Nonempty I := Nonempty.map j inferInstance
  have hf : ((Layout.shared f X).prod (Layout.shared g X)).Local (Layout.shared g X)
      (fun a k => a.1 (j k)) :=
    fun _ _ _ e k t => e.1 (j k) (t.trans (hj k).symm)
  apply h.res
  rw [Layout.res_iff]
  refine ⟨_, Layout.pure_eq hf (Layout.local_snd _ _), ?_⟩
  intro y
  rw [Layout.sum_shared_mul]
  simpa using Layout.sum_shared_mul
    (fun z : J → X => if z = y then (1 : ℂ) else 0)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem TP.shared_of_injective [Finite I] [Finite Y] {f : I → S} {p : ℝ}
    (h : TP (Layout.shared f Y) (shared I Y ℂ) p) (e : X ↪ Y) :
    TP (Layout.shared f X) (shared I X ℂ) p := by
  have hf : (Layout.shared f X).Local (Layout.shared f Y) (fun a i => e (a i)) :=
    fun _ _ _ g i t => congrArg _ (g i t)
  exact (h.pull hf).congr (by intro; simp [shared])
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem TP.shared_of_block [Finite I] [Finite X] {f : I → S} {p : ℝ} {m : ℕ} (hm : 0 < m)
    (h : TP (Layout.shared f (Fin m → X)) (shared I (Fin m → X) ℂ) (m*p)) :
    TP (Layout.shared f X) (shared I X ℂ) p := by
  have hf : ((Layout.shared f X).pow m).Local (Layout.shared f (Fin m → X))
      (fun a i j => a j i) :=
    fun _ _ _ g i t => funext fun j => g j i t
  refine TP.of_tpow hm ((h.pull hf).congr (fun x => ?_))
  simp only [shared, tpow_apply, funext_iff]
  rw [Finset.prod_boole]
  congr 1
  simp only [Finset.mem_univ, forall_const]
  grind
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem width_range [Finite I] {f : I → S} {p : ℝ} (hp : 0 ≤ p)
    (h : ∀ X : Type, [Finite X] →
      TP (Layout.shared f X) (shared I X ℂ) (p * bits X)) :
    Width (Set.range f) p where
  nonneg := hp
  tp {J} _ g hg X _ := by
    rcases isEmpty_or_nonempty J with e|e
    · exact ((TP.const _ 1).congr (by simp [shared])).mono
        (mul_nonneg hp (bits_nonneg X))
    · exact (h X).shared_of_subset (by rintro _ ⟨j,rfl⟩; exact hg j)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem width_empty : Width (∅ : Set S) 0 := by
  exact (width_range (f := Empty.elim (C := S)) le_rfl
    (by intro X _; rw [zero_mul]; exact (TP.const _ 1).congr (by simp [shared]))).subset (Set.empty_subset _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem TP.initial [Finite X] {L : Layout S X} (T : X → ℂ) (e : X → ℤ)
    (he : ∀ x, T x ≠ 0 → 0 ≤ e x) {p : ℝ}
    (h : ∀ z : ℂ, z ≠ 0 → TP L (fun x => T x * z ^ e x) p) :
    TP L (fun x => if e x = 0 then T x else 0) p := by
  let A := {u | TP L u p}
  let c (x : X) := Polynomial.C (T x) * Polynomial.X ^ (e x).toNat
  have H : TP L (fun x => (c x).eval 0) p := by
    apply TP.of_mem_zcl (A:=A) (fun _ a => a) (polynomialCurve_zero_mem_zcl c _)
    intro z hz
    apply (h z hz).congr
    intro x
    simp only [c, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    by_cases hx : T x = 0
    · simp [hx]
    rw [← zpow_natCast, Int.toNat_of_nonneg (he x hx)]
  refine H.congr (fun x => ?_)
  simp only [c, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  by_cases hx : T x = 0
  · simp [hx]
  split
  · rename_i h0; simp [h0]
  · have := he x hx
    rw [zero_pow (by omega), mul_zero]
namespace SharingCycle
variable {n q : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Label (q : ℕ) := Fin q × Fin q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def atTime (x : Label q) (i : ℕ) : ℕ := x.1.val + i*x.2.val
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Track (n q : ℕ) := Fin ((n+2)*q)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def packet (i : Fin n) (x : Label q) : Track n q :=
  ⟨atTime x (i.val+1), by
    unfold atTime
    calc
      _ < q + (n+1)*q := Nat.add_lt_add_of_lt_of_le x.1.isLt
        (Nat.mul_le_mul (by omega) x.2.isLt.le)
      _ = _ := by ring⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Scene (n q : ℕ) := Fin (n+1) → Label q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def valid (x : Scene n q) : Prop :=
  (x (Fin.last n)).2 = (x 0).2 ∧
  ∀ i : Fin n, packet i (x i.castSucc) = packet i (x i.succ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem valid.sum {x : Scene n q} (h : valid x) :
    ∑ i, ((x i).2.val : ℤ) =
      atTime (x (Fin.last n)) (n+1) - (atTime (x 0) 0 : ℤ) := by
  let u (i : Fin (n+1)) : ℤ := atTime (x i) i.val
  let v (i : Fin (n+1)) : ℤ := atTime (x i) (i.val+1)
  have link (i : Fin n) : v i.castSucc = u i.succ :=
    congrArg (fun a : Track n q => (a.val : ℤ)) (h.2 i)
  have vel (i : Fin (n+1)) : ((x i).2.val : ℤ) = v i - u i := by
    unfold v u atTime
    push_cast
    ring
  change _ = v (Fin.last n) - u 0
  simp_rw [vel]
  rw [Finset.sum_sub_distrib, Fin.sum_univ_castSucc v, Fin.sum_univ_succ u]
  simp_rw [link]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def energy (x : Scene n q) : ℤ :=
  (∑ i, ((x i).2.val : ℤ)^2) +
    (2 * (x 0).2.val * (atTime (x 0) 0 : ℤ) + (n+1 : ℤ) * ((x 0).2.val : ℤ)^2) +
    (-2 * (x (Fin.last n)).2.val * (atTime (x (Fin.last n)) (n+1) : ℤ))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem valid.energy_eq {x : Scene n q} (h : valid x) :
    energy x = ∑ i, (((x i).2.val : ℤ) - (x 0).2.val)^2 := by
  simp_rw [sub_sq]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, h.sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold energy
  rw [h.1]
  push_cast
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem valid.nonneg {x : Scene n q} (h : valid x) : 0 ≤ energy x := by
  rw [h.energy_eq]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem zero_iff (x : Scene n q) : energy x = 0 ∧ valid x ↔ ∀ i j, x i = x j := by
  constructor
  · rintro ⟨e,h⟩
    have vel (i) : (x i).2 = (x 0).2 := by
      rw [h.energy_eq, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)] at e
      have := e i (Finset.mem_univ _)
      rw [sq_eq_zero_iff, sub_eq_zero] at this
      exact Fin.ext (by exact_mod_cast this)
    have eq (i : Fin n) : x i.castSucc = x i.succ := by
      have hs := congrArg Fin.val (h.2 i)
      simp only [packet, atTime] at hs
      rw [vel i.castSucc, vel i.succ] at hs
      exact Prod.ext (Fin.ext (Nat.add_right_cancel hs))
        ((vel _).trans (vel _).symm)
    have eq0 (i) : x 0 = x i :=
      Fin.induction rfl (fun i e => e.trans (eq i)) i
    exact fun i j => (eq0 _).symm.trans (eq0 _)
  · intro g
    have h : valid x :=
      ⟨congrArg _ (g ..), fun i => congrArg _ (g ..)⟩
    refine ⟨?_,h⟩
    rw [h.energy_eq]
    exact Finset.sum_eq_zero fun i _ => by rw [g i 0]; simp
variable (f : Fin (n+1) → S)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem site (a : Label q → ℂ) (i : Fin (n+1)) :
    TP (Layout.shared f (Label q)) (fun x => a (x i)) 0 := by
  apply Layout.At.tp (s := f i)
  exact fun _ _ h => congrArg _ (h i rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem edge {A : Type} [Finite A] [DecidableEq A] (a : Label q → A) (i j : Fin (n+1)) :
    TP (Layout.shared f (Label q)) (fun x => if a (x i) = a (x j) then 1 else 0)
      (dist (f i) (f j) * bits A) := by
  have hf : (Layout.shared f (Label q)).Local (Layout.wire (f i) (f j) A)
      (fun x => (a (x i), a (x j))) :=
    fun _ _ _ h => ⟨fun t => congrArg a (h i t), fun t => congrArg a (h j t)⟩
  refine ((tp_wire _ _ _).pull hf).congr (fun x => ?_)
  by_cases g : a (x i) = a (x j) <;> simp [wire,g]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def path : ℝ := ∑ i : Fin n, dist (f i.castSucc) (f i.succ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem price_mask :
    TP (Layout.shared f (Label q)) (fun x => if valid x then 1 else 0)
      (dist (f (Fin.last n)) (f 0) * bits (Fin q) + path f * bits (Track n q)) := by
  rw [path, Finset.sum_mul]
  refine ((edge f Prod.snd (Fin.last n) 0).mul
    (TP.prod (fun i _ => edge f (packet i) i.castSucc i.succ))).congr ?_
  intro x
  rw [Finset.prod_boole]
  by_cases e : (x (Fin.last n)).2 = (x 0).2 <;> simp [valid,e]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem price_weight {z : ℂ} (hz : z ≠ 0) :
    TP (Layout.shared f (Label q)) (fun x => z ^ energy x) 0 := by
  have core (s : Finset (Fin (n+1))) : TP (Layout.shared f (Label q))
      (fun x => z ^ ∑ i ∈ s, ((x i).2.val : ℤ)^2) 0 := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, zpow_zero]
      exact TP.const _ _
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi, zpow_add₀ hz]
      simpa using (site f (fun a => z ^ (a.2.val : ℤ)^2) i).mul ih
  have first := site f (q:=q)
    (fun a => z ^ (2 * a.2.val * (atTime a 0 : ℤ) + (n+1 : ℤ) * (a.2.val : ℤ)^2)) 0
  have last := site f (q:=q)
    (fun a => z ^ (-2 * a.2.val * (atTime a (n+1) : ℤ))) (Fin.last n)
  simpa only [energy, zpow_add₀ hz, add_zero] using ((core Finset.univ).mul first).mul last
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem price :
    TP (Layout.shared f (Label q)) (shared _ _ _)
      (dist (f (Fin.last n)) (f 0) * bits (Fin q) + path f * bits (Track n q)) := by
  refine (TP.initial (L:=Layout.shared f (Label q))
    (fun x => if valid x then 1 else 0) energy ?_ ?_).congr ?_
  · simpa using (fun x h => valid.nonneg (x:=x) h)
  · intro z hz
    simpa only [add_zero] using (price_mask f (q:=q)).mul (price_weight f hz)
  · intro x
    simp [shared, ← zero_iff, ite_and]
end SharingCycle
variable {n : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def semiPerim (f : Fin (n+1) → S) : ℝ :=
  ((∑ i : Fin n, dist (f i.castSucc) (f i.succ)) + dist (f (Fin.last n)) (f 0)) / 2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem semiPerim_nonneg (f : Fin (n+1) → S) : 0 ≤ semiPerim f :=
  div_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ => dist_nonneg) dist_nonneg) (by norm_num)
open SharingCycle in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem width_polygon (f : Fin (n+1) → S) : Width (Set.range f) (semiPerim f) := by
  refine width_range (semiPerim_nonneg f) ?_
  intro X _
  rcases isEmpty_or_nonempty X with he|hne
  · exact (TP.zero _ _).congr (fun x => isEmptyElim (x 0))
  refine TP.of_forall_lt ?_
  intro p hp
  let d := path f * bits (Fin (n+2))
  let e := p - semiPerim f * bits X
  have he : 0 < e := sub_pos.mpr hp
  obtain ⟨k,hk⟩ := exists_nat_gt (max (d/(2*e)) 0)
  have hk0 : 0 < k := Nat.cast_pos.mp (lt_of_le_of_lt (le_max_right _ _) hk)
  have hd : d ≤ k*(2*e) := (div_le_iff₀ (by positivity : 0 < 2*e)).mp
    ((le_max_left (d/(2*e)) _).trans hk.le)
  let q := Nat.card (Fin k → X)
  have hbits : bits (Fin q) = k * bits X := by
    rw [← bits_congr (Finite.equivFin (Fin k → X)), bits_fun, Nat.card_fin]
  have htrack : bits (Track n q) = bits (Fin (n+2)) + k * bits X := by
    have hq : 0 < q := Nat.card_pos
    have : NeZero q := ⟨hq.ne'⟩
    exact (bits_congr (finProdFinEquiv.symm)).trans
      ((bits_prod _ _).trans (by rw [hbits]))
  refine TP.shared_of_block (m:=k+k) (by omega) ?_
  have eq : Nat.card (Fin (k+k) → X) = Nat.card (Label q) := by
    simp [Label, q, Nat.card_fun, pow_add]
  obtain ⟨g⟩ := Finite.card_eq.mp eq
  refine ((price f).shared_of_injective g.toEmbedding).mono ?_
  rw [hbits,htrack]
  push_cast
  unfold d e semiPerim path at hd
  unfold path
  linarith only [hd]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_width {A : Set S} (h : A.Finite) : ∃ w, Width A w := by
  rcases A.eq_empty_or_nonempty with e | hne
  · exact e.symm ▸ ⟨_, width_empty⟩
  let := h.fintype
  have : Nonempty A := hne.to_subtype
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.card A ≠ 0 from Nat.card_pos.ne')
  let e := (Finite.equivFinOfCardEq hn).symm
  let f (i : Fin (n+1)) := (e i).val
  refine ⟨_, (width_polygon f).subset (fun a ha => ?_)⟩
  exact ⟨e.symm ⟨a,ha⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Layout.exists_width [Finite X] (L : Layout S X) : ∃ w, Width L.supp w :=
  Tensor.exists_width L.finite_supp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem width_singleton (a : S) : Width ({a} : Set S) 0 := by
  simpa [semiPerim] using width_polygon (n:=0) (fun _ => a)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem width_pair (a b : S) : Width ({a,b} : Set S) (dist a b) := by
  refine ((width_polygon (n:=1) ![a,b]).subset ?_).mono ?_
  · simp [Set.insert_subset_iff]
  · simp [semiPerim,dist_comm b]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem width_triangle (a b c : S) :
    Width ({a,b,c} : Set S) (perim3 a b c) := by
  refine ((width_polygon (n:=2) ![a,b,c]).subset ?_).mono ?_
  · simp [Set.insert_subset_iff]
  · simp [semiPerim,perim3,Fin.sum_univ_succ]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem width_quad (a b c d : S) :
    Width ({a,b,c,d} : Set S) ((dist a b + dist b c + dist c d + dist d a)/2) := by
  refine ((width_polygon (n:=3) ![a,b,c,d]).subset ?_).mono ?_
  · simp [Set.insert_subset_iff]
  · simp [semiPerim,Fin.sum_univ_succ,add_assoc]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tp_triple (a b c : S) (X : Type) [Finite X] :
    TP (Layout.triple a b c X) (triple X ℂ) (perim3 a b c * bits X) := by
  have hf : (Layout.triple a b c X).Local (Layout.shared ![a,b,c] X)
      (fun x => ![x.1,x.2.1,x.2.2]) := by
    intro _ _ _ h i
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  refine (((width_triangle a b c).tp _ ?_ X).pull hf).congr ?_
  · intro i; fin_cases i <;> simp
  · intro x
    simp [triple,shared,Fin.forall_fin_succ]
    grind
variable {A B : Type}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Band (L : Layout S X) (s : S) (a : X → A) (p : ℝ) : Prop :=
  TP (L.prod (Layout.atom s A)) (fun u => if a u.1 = u.2 then 1 else 0) p
variable {L : Layout S X} {s : S} {a : X → A} {p q : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Layout.At.band [Finite X] [Finite A] (h : L.At s a) :
    Band L s a 0 :=
  (Layout.pure_eq (h.local_atom.comp (L.local_fst _)) (L.local_snd _)).tp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Layout.At.band_send [Finite A] (h : L.At s a) (t : S) :
    Band L t a (dist s t * bits A) :=
  (tp_wire s t A).pull ((h.local_atom.comp (L.local_fst _)).prod (L.local_snd _))
namespace Band
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mono (h : Band L s a p) (hp : p ≤ q) : Band L s a q := TP.mono h hp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem congr (h : Band L s a p) {a' : X → A} (he : ∀ x, a x = a' x) :
    Band L s a' p := (funext he : a = a') ▸ h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem const [Finite X] [Finite A] (v : A) :
    Band L s (fun _ => v) 0 :=
  Layout.At.band (fun _ _ _ => rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pull [Finite X] [Finite A] (h : Band L s a p)
    {M : Layout S Y} {f : Y → X} (hf : M.Local L f) :
    Band M s (fun y => a (f y)) p :=
  TP.pull h ((hf.comp (M.local_fst _)).prod (M.local_snd _))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem send [Finite X] [Finite A] (h : Band L s a p) (t : S) :
    Band L t a (p + dist s t * bits A) := by
  rw [dist_comm]
  exact TP.move h t
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sub [Finite X] [Finite A] (h : Band L s a p)
    {U : X × A → ℂ} (g : TP (L.prod (Layout.atom s A)) U q) :
    TP L (fun x => U (x, a x)) (p+q) := by
  let := Fintype.ofFinite A
  exact (TP.mul h g).contract.congr (by simp)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tp [Finite X] [Finite A] (h : Band L s a p) (f : A → ℂ) :
    TP L (fun x => f (a x)) p := by
  have hat : (L.prod (Layout.atom s A)).At s (fun u => f u.2) :=
    fun _ _ e => congrArg f (e.2 rfl)
  exact (h.sub hat.tp).mono (add_zero p).le
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tp_of_factors [Finite X] [Finite A] (h : Band L s a p)
    {T : X → ℂ} (hf : Function.FactorsThrough T a) :
    TP L T p := by
  obtain ⟨f,rfl⟩ := (Function.factorsThrough_iff T).mp hf
  exact h.tp f
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tp_any [Finite X] [Finite A] (h : Band L s a p)
    (ha : Function.Injective a) (T : X → ℂ) :
    TP L T p := h.tp_of_factors (fun _ _ e => congrArg T (ha e))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem map [Finite X] [Finite A] [Finite B] (h : Band L s a p) (f : A → B) :
    Band L s (fun x => f (a x)) p := by
  have hat : ((L.prod (Layout.atom s B)).prod (Layout.atom s A)).At s
      (fun u => if f u.2 = u.1.2 then (1:ℂ) else 0) := by
    intro u v e
    simp only [e.2 rfl, e.1.2 rfl]
  exact ((h.pull (L.local_fst _)).sub hat.tp).mono (add_zero p).le
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prod [Finite X] [Finite A] [Finite B] (h : Band L s a p)
    {b : X → B} (g : Band L s b q) :
    Band L s (fun x => (a x, b x)) (p+q) := by
  have hf : (L.prod (Layout.atom s (A×B))).Local
      (L.prod (Layout.atom s A)) (fun u => (u.1, u.2.1)) :=
    fun _ _ _ e => ⟨e.1, fun t => congrArg Prod.fst (e.2 t)⟩
  have hg : (L.prod (Layout.atom s (A×B))).Local
      (L.prod (Layout.atom s B)) (fun u => (u.1, u.2.2)) :=
    fun _ _ _ e => ⟨e.1, fun t => congrArg (@Prod.snd A B) (e.2 t)⟩
  refine ((TP.pull h hf).mul (TP.pull g hg)).congr ?_
  rintro ⟨x,u,v⟩
  by_cases ha : a x = u <;> simp [ha]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pi [Finite X] [Fintype I] {A : I → Type} [∀ i, Finite (A i)]
    {a : ∀ i, X → A i} {p : I → ℝ} (h : ∀ i, Band L s (a i) (p i)) :
    Band L s (fun x i => a i x) (∑ i, p i) := by
  have hf (i) : (L.prod (Layout.atom s (∀ i, A i))).Local
      (L.prod (Layout.atom s (A i))) (fun u => (u.1, u.2 i)) :=
    fun _ _ _ e => ⟨e.1, fun t => congrFun (e.2 t) i⟩
  exact (TP.prod (fun i _ => TP.pull (h i) (hf i))).congr (by
    intro
    rw [Finset.prod_boole]
    simp [funext_iff])
end Band
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tp_star [Fintype I] (f : I → S) (A : I → Type) [∀ i, Finite (A i)]
    (T : (∀ i, A i) → ℂ) (s : S) :
    TP (Layout.pi (fun i => Layout.atom (f i) (A i))) T
      (∑ i, dist (f i) s * bits (A i)) := by
  have h (i) : (Layout.pi (fun i => Layout.atom (f i) (A i))).At (f i)
      (fun x => x i) :=
    fun _ _ e => e i rfl
  exact (Band.pi (fun i => (h i).band_send s)).tp T
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ShortSupply.tp [Finite X] {T : X → ℂ}
    (h : ShortSupply L T p q) {w : ℝ} (hw : Width L.supp w) :
    TP L T (p + w*q) := by
  obtain ⟨I,inst,U,hc,hu,he⟩ := h
  rcases isEmpty_or_nonempty I with e | e
  · rw [he, Fintype.sum_empty]
    exact TP.zero _ _
  have hi := (bits_le_iff I q).mpr hc
  refine ((TP.sum hw (fun i => (hu i).tp)).mono
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hi hw.nonneg))).congr ?_
  intro x; rw [he, Finset.sum_apply]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tp_format [Finite X] {w : ℝ} (hw : Width L.supp w) (T : X → ℂ) :
    TP L T (w * bits X) := by
  simpa using (ShortSupply.format L T).tp hw
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_tp_format [Finite X] (L : Layout S X) :
    ∃ p, ∀ T, TP L T p := by
  obtain ⟨_,h⟩ := L.exists_width
  exact ⟨_, tp_format h⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem isClosed_tp [Finite X] (L : Layout S X) (p : ℝ) :
    IsClosed {T | TP L T p} :=
  closure_subset_iff_isClosed.mp fun _ hx =>
    TP.of_mem_zcl (fun _ ht => ht) (closure_subset_zcl _ hx)
end OAI.NumberTheory.Transcendence.Tensor
end
end
end Source216
section Source218
section
namespace OAI.NumberTheory.Transcendence.Tensor
inductive IsTarget : {X : Type} → Layout Plane X → (X → ℂ) → ℝ → Prop where
  | wire (a b : Plane) (A : Type) [Finite A] [Nonempty A] :
      IsTarget (Layout.wire a b A) (wire A ℂ) (dist a b * bits A)
  | triple (a b c : Plane) (A : Type) [Finite A] [Nonempty A] :
      IsTarget (Layout.triple a b c A) (triple A ℂ) (perim3 a b c * bits A)
  | prod {X Z : Type} {L : Layout Plane X} {M : Layout Plane Z}
      {T : X → ℂ} {U : Z → ℂ} {p q : ℝ}
      (hT : IsTarget L T p) (hU : IsTarget M U q) :
      IsTarget (L.prod M) (tmul T U) (p + q)
  | pi {I : Type} [Fintype I] {X : I → Type} {L : ∀ i, Layout Plane (X i)}
      {T : ∀ i, X i → ℂ} {w : I → ℝ}
      (h : ∀ i, IsTarget (L i) (T i) (w i)) :
      IsTarget (Layout.pi L) (tpi T) (∑ i, w i)
  | reindex {X Z : Type} {L : Layout Plane X} {M : Layout Plane Z}
      {T : X → ℂ} {U : Z → ℂ} {w : ℝ}
      (h : IsTarget L T w) (e : Z ≃ X)
      (he : ∀ s x y, M.rel s x y ↔ L.rel s (e x) (e y))
      (hU : ∀ z, U z = T (e z)) :
      IsTarget M U w
class RobustPrice : Prop where
  obstruction {X : Type} [Fintype X] {L : Layout Plane X}
    {Y : X → ℂ} {w : ℝ} (hY : IsTarget L Y w)
    {u v : ℕ} {g h : ℝ} (hg : 0 < g) (hh : 0 ≤ h)
    (hgap : u * h < v * g) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ¬ ∃ Z D : (Fin n → X) → ℂ,
        TP (L.pow n) Z ((w - g) * n) ∧
        TP (L.pow n) D ((w + h) * n) ∧
        (∀ x, ∃ c : ℤ, Z x = (c : ℂ) / 2^(u*n)) ∧
        (∀ x, ∃ c : ℤ, D x = (2 : ℂ)^(v*n) * c) ∧
        ∑ x, ‖tpow Y n x - Z x - D x‖ ≤ ((2 : ℝ)^n)⁻¹
namespace IsTarget
variable {X : Type} {L : Layout Plane X} {Y : X → ℂ} {w : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pow (h : IsTarget L Y w) (n : ℕ) :
    IsTarget (L.pow n) (tpow Y n) (w * n) := by
  simpa [mul_comm] using IsTarget.pi fun _ : Fin n => h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite (h : IsTarget L Y w) : Finite X := by
  induction h with
  | wire => infer_instance
  | triple => infer_instance
  | prod => infer_instance
  | pi => infer_instance
  | reindex _ e => exact Finite.of_equiv _ e.symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem zero_or_one (h : IsTarget L Y w) (x : X) : Y x = 0 ∨ Y x = 1 := by
  induction h with
  | wire => unfold Tensor.wire; split <;> simp
  | triple => unfold Tensor.triple; split <;> simp
  | prod _ _ iT iU =>
    rw [tmul_apply]
    rcases iT x.1 with e | e
    · exact .inl (by rw [e, zero_mul])
    rw [e, one_mul]
    exact iU _
  | @pi I _ A _ T _ _ ih =>
    rw [tpi_apply]
    by_cases he : ∃ i, T i (x i) = 0
    · obtain ⟨i, hi⟩ := he
      exact .inl (Finset.prod_eq_zero (Finset.mem_univ i) hi)
    · exact .inr (Finset.prod_eq_one fun i _ =>
        (ih i (x i)).resolve_left fun hi => he ⟨i, hi⟩)
  | reindex _ e _ hU ih => rw [hU]; exact ih (e _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_one (h : IsTarget L Y w) : ∃ x, Y x = 1 := by
  induction h with
  | wire _ _ A =>
    obtain ⟨a⟩ := (inferInstance : Nonempty A)
    exact ⟨(a, a), by simp [Tensor.wire]⟩
  | triple _ _ _ A =>
    obtain ⟨a⟩ := (inferInstance : Nonempty A)
    exact ⟨(a, a, a), by simp [Tensor.triple]⟩
  | prod _ _ iT iU =>
    obtain ⟨x, hx⟩ := iT
    obtain ⟨y, hy⟩ := iU
    exact ⟨(x, y), by simp [tmul_apply, hx, hy]⟩
  | pi _ ih =>
    obtain ⟨x, hx⟩ := Classical.axiomOfChoice ih
    exact ⟨x, by simp [tpi_apply, hx]⟩
  | reindex _ e _ hU ih =>
    obtain ⟨x, hx⟩ := ih
    exact ⟨e.symm x, by rw [hU, e.apply_symm_apply, hx]⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem nonempty (h : IsTarget L Y w) : Nonempty X := by
  obtain ⟨x, _⟩ := h.exists_one
  exact ⟨x⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ne_zero (h : IsTarget L Y w) : Y ≠ 0 := by
  rintro rfl
  obtain ⟨_, h⟩ := h.exists_one
  exact zero_ne_one h
end IsTarget
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Wires.isTarget (W : Wires Plane) : IsTarget W.layout (W.tensor ℂ) W.cost := by
  let _fe := W.finE
  let _fa := W.finA
  let _ne := W.nonempty
  exact .pi fun _ => .wire ..
end OAI.NumberTheory.Transcendence.Tensor
end
end Source218
end Port322
namespace Port322
section Source025
section
noncomputable section
namespace OAI.LinearAlgebra
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Unitriangular (n : ℕ) (R : Type*) [CommRing R] where
  toMatrix : Matrix (Fin n) (Fin n) R
  diag_one : ∀ i, toMatrix i i = 1
  below_diag_zero : ∀ {i j}, j < i → toMatrix i j = 0
namespace Unitriangular
universe u v w
variable {R : Type u} {S : Type v} {T : Type w} [CommRing R] [CommRing S] [CommRing T] {m n k : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev coeData : CoeFun (Unitriangular n R) (fun _ => Fin n → Fin n → R) := ⟨toMatrix⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem toMatrix_injective : Function.Injective (toMatrix : Unitriangular n R → _) := by
  rintro ⟨_, _, _⟩ ⟨_, _, _⟩ rfl
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ext {x y : Unitriangular n R} (h : ∀ i j, x.toMatrix i j = y.toMatrix i j) : x = y :=
  toMatrix_injective (Matrix.ext h)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ext_lt {x y : Unitriangular n R} (h : ∀ i j, i < j → x.toMatrix i j = y.toMatrix i j) : x = y := by
  apply ext
  intro i j
  rcases lt_trichotomy i j with h' | h' | h'
  · exact h i j h'
  · rw [h', diag_one, diag_one]
  · rw [x.below_diag_zero h', y.below_diag_zero h']
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev UpperIndex (n : ℕ) := {ij : Fin n × Fin n // ij.1 < ij.2}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def ofUpper (f : UpperIndex n → R) : Unitriangular n R where
  toMatrix := Matrix.of fun i j => if h : i < j then f ⟨(i, j), h⟩ else if i = j then 1 else 0
  diag_one i := by simp
  below_diag_zero h := by simp [h.not_gt, h.ne']
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ofUpper_apply (f : UpperIndex n → R) {i j} (h : i < j) : (ofUpper f).toMatrix i j = f ⟨(i, j), h⟩ :=
  dite_eq_left h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def upperEquiv : Unitriangular n R ≃ (UpperIndex n → R) where
  toFun x ij := x.toMatrix ij.val.1 ij.val.2
  invFun := ofUpper
  left_inv _ := ext_lt (fun _ _ h => ofUpper_apply _ h)
  right_inv _ := funext (fun ij => ofUpper_apply _ ij.property)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem upperEquiv_apply (x : Unitriangular n R) (ij) :
    upperEquiv x ij = x.toMatrix ij.val.1 ij.val.2 := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev oneData : One (Unitriangular n R) where
  one := ⟨1, fun _ => Matrix.one_apply_eq _, fun h => Matrix.one_apply_ne h.ne'⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem one_apply (i j) :
  letI := @oneData.{u}
  (1 : Unitriangular n R).toMatrix i j = if i = j then 1 else 0 :=
  letI := @oneData.{u}
  Matrix.one_apply
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem one_apply_ne {i j} (h : i ≠ j) :
  letI := @oneData.{u}
  (1 : Unitriangular n R).toMatrix i j = 0 :=
  letI := @oneData.{u}
  Matrix.one_apply_ne h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem toMatrix_one :
  letI := @oneData.{u}
  (1 : Unitriangular n R).toMatrix = 1 :=
  letI := @oneData.{u}
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev mulData : Mul (Unitriangular n R) where
  mul x y := {
    toMatrix := x.toMatrix * y.toMatrix
    diag_one i := by
      rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
      · rw [diag_one, diag_one, one_mul]
      · intro j _ h
        rcases h.lt_or_gt with h|h
        · rw [x.below_diag_zero h, zero_mul]
        · rw [y.below_diag_zero h, mul_zero]
    below_diag_zero {i j} h := by
      rw [Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro k _
      rcases lt_or_ge k i with h'|h'
      · rw [x.below_diag_zero h', zero_mul]
      · rw [y.below_diag_zero (h.trans_le h'), mul_zero] }
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem toMatrix_mul (x y : Unitriangular n R) :
  letI := @mulData.{u}
  (x * y).toMatrix = x.toMatrix * y.toMatrix :=
  letI := @mulData.{u}
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mul_apply (x y : Unitriangular n R) (i j) :
  letI := @mulData.{u}
  (x * y).toMatrix i j = ∑ k, x.toMatrix i k * y.toMatrix k j :=
  letI := @mulData.{u}
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev monoidData :
  letI := @oneData.{u}
  letI := @mulData.{u}
  Monoid (Unitriangular n R) :=
  letI := @oneData.{u}
  letI := @mulData.{u}
  {
    mul_assoc x y z := toMatrix_injective (mul_assoc x.toMatrix y.toMatrix z.toMatrix)
    one_mul x := toMatrix_injective (one_mul x.toMatrix)
    mul_one x := toMatrix_injective (mul_one x.toMatrix) }
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev subZero : Subsingleton (Unitriangular 0 R) :=
  ⟨fun _ _ => ext fun i => i.elim0⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev subOne : Subsingleton (Unitriangular 1 R) :=
  ⟨fun _ _ => ext_lt fun _ _ h => (h.ne (Subsingleton.elim ..)).elim⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def actVec (x : Unitriangular n R) := x.toMatrix.mulVecLin
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem actVec_apply (x : Unitriangular n R) (v) (i) :
    x.actVec v i = ∑ j, x.toMatrix i j * v j := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem actVec_one (v) :
  letI := @monoidData.{u}
  (1 : Unitriangular n R).actVec v = v :=
  letI := @monoidData.{u}
  by
    simp [actVec, toMatrix_one]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem actVec_mul (x y : Unitriangular n R) (v) :
  letI := @monoidData.{u}
  (x * y).actVec v = x.actVec (y.actVec v) :=
  letI := @monoidData.{u}
  by
    simp only [actVec, toMatrix_mul, Matrix.mulVecLin_mul, LinearMap.comp_apply]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def leadingBlock (h : m ≤ n) :
  letI := @monoidData.{u}
  Unitriangular n R →* Unitriangular m R :=
  letI := @monoidData.{u}
  {
    toFun x := {
      toMatrix := x.toMatrix.submatrix (Fin.castLE h) (Fin.castLE h)
      diag_one _ := x.diag_one _
      below_diag_zero h := x.below_diag_zero h }
    map_one' := ext_lt fun i j hij => by
      change (1 : Unitriangular n R).toMatrix (i.castLE h) (j.castLE h) = _
      rw [one_apply_ne hij.ne, one_apply_ne ((Fin.castLE_injective h).ne hij.ne)]
    map_mul' x y := ext fun i j => by
      rw [mul_apply]
      change (x * y).toMatrix (i.castLE h) (j.castLE h) = _
      rw [mul_apply]
      refine (Fintype.sum_of_injective _ (Fin.castLE_injective h) _ _ ?_ (fun _ => rfl)).symm
      intro k hk
      rw [Fin.range_castLE] at hk
      have : j.castLE h < k := show j.val < k.val from j.isLt.trans_le (le_of_not_gt hk)
      rw [y.below_diag_zero this, mul_zero] }
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem leadingBlock_apply (h : m ≤ n) (x : Unitriangular n R) (i j) :
    (leadingBlock h x).toMatrix i j = x.toMatrix (i.castLE h) (j.castLE h) := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem leadingBlock_self (x : Unitriangular n R) : leadingBlock (Nat.le_refl n) x = x := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem leadingBlock_leadingBlock (h : k ≤ m) (h' : m ≤ n) (x : Unitriangular n R) :
    leadingBlock h (leadingBlock h' x) = leadingBlock (h.trans h') x := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem leadingBlock_succ_apply (x : Unitriangular (n + 1) R) (i j) :
    (leadingBlock (Nat.le_succ n) x).toMatrix i j = x.toMatrix i.castSucc j.castSucc := rfl
section Column
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def lastCol (x : Unitriangular (n + 1) R) : Fin n → R :=
  fun i => x.toMatrix i.castSucc (Fin.last n)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lastCol_apply (x : Unitriangular (n + 1) R) (i) :
    x.lastCol i = x.toMatrix i.castSucc (Fin.last n) := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lastCol_one :
  letI := @monoidData.{u}
  (1 : Unitriangular (n + 1) R).lastCol = 0 :=
  letI := @monoidData.{u}
  funext fun _ => one_apply_ne (Fin.castSucc_lt_last _).ne
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lastCol_mul (x y : Unitriangular (n + 1) R) :
  letI := @monoidData.{u}
  (x * y).lastCol = (leadingBlock (Nat.le_succ n) x).actVec y.lastCol + x.lastCol :=
  letI := @monoidData.{u}
  by
    funext i
    rw [lastCol_apply, mul_apply, Fin.sum_univ_castSucc, diag_one, mul_one]
    rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ext_lastCol {x y : Unitriangular (n + 1) R}
    (h : leadingBlock (Nat.le_succ n) x = leadingBlock (Nat.le_succ n) y) (hc : x.lastCol = y.lastCol) :
    x = y := by
  apply ext_lt
  intro i j hij
  induction i using Fin.lastCases with
  | last => exact ((Fin.le_last _).not_gt hij).elim
  | cast i =>
    induction j using Fin.lastCases with
    | last => exact congrFun hc i
    | cast j => exact congrArg (fun z : Unitriangular n R => z.toMatrix i j) h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def snoc (x : Unitriangular n R) (v : Fin n → R) : Unitriangular (n + 1) R where
  toMatrix := Matrix.of fun i j =>
    Fin.lastCases (Fin.lastCases 1 (fun _ => 0) j) (fun i =>
      Fin.lastCases (v i) (x.toMatrix i) j) i
  diag_one i := by induction i using Fin.lastCases <;> simp [diag_one]
  below_diag_zero {i j} hij := by
    induction j using Fin.lastCases with
    | last => exact ((Fin.le_last _).not_gt hij).elim
    | cast j =>
      induction i using Fin.lastCases with
      | last => simp
      | cast i => simp [x.below_diag_zero (show j < i from hij)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem snoc_cast (x : Unitriangular n R) (v) (i j : Fin n) :
    (x.snoc v).toMatrix i.castSucc j.castSucc = x.toMatrix i j := by simp [snoc]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem snoc_last (x : Unitriangular n R) (v) (i : Fin n) :
    (x.snoc v).toMatrix i.castSucc (Fin.last n) = v i := by simp [snoc]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem leadingBlock_snoc (x : Unitriangular n R) (v) :
    leadingBlock (Nat.le_succ n) (x.snoc v) = x :=
  ext fun _ _ => snoc_cast ..
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lastCol_snoc (x : Unitriangular n R) (v) : (x.snoc v).lastCol = v :=
  funext fun _ => snoc_last ..
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem snoc_lastCol (x : Unitriangular (n + 1) R) :
    (leadingBlock (Nat.le_succ n) x).snoc x.lastCol = x :=
  ext_lastCol (leadingBlock_snoc ..) (lastCol_snoc ..)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem snoc_mul_snoc (x y : Unitriangular n R) (v w) :
  letI := @monoidData.{u}
  x.snoc v * y.snoc w = (x * y).snoc (x.actVec w + v) :=
  letI := @monoidData.{u}
  by
    apply ext_lastCol <;> simp [lastCol_mul, leadingBlock_snoc, lastCol_snoc]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem snoc_zero :
  letI := @monoidData.{u}
  (1 : Unitriangular n R).snoc 0 = 1 :=
  letI := @monoidData.{u}
  by
    apply ext_lastCol <;> simp [leadingBlock_snoc, lastCol_snoc, lastCol_one]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem leadingBlock_surjective (h : m ≤ n) :
    Function.Surjective (leadingBlock h : Unitriangular n R → Unitriangular m R) := by
  induction n, h using Nat.le_induction with
  | base => exact fun x => ⟨x, rfl⟩
  | succ n h ih =>
    intro x
    obtain ⟨x, rfl⟩ := ih x
    exact ⟨x.snoc 0, by rw [← leadingBlock_leadingBlock h (Nat.le_succ n), leadingBlock_snoc]⟩
end Column
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_inv (x : Unitriangular n R) :
  letI := @monoidData.{u}
  ∃ y, y * x = 1 :=
  letI := @monoidData.{u}
  by
    induction n with
    | zero => exact ⟨1, subZero.elim ..⟩
    | succ n ih =>
      obtain ⟨y, hy⟩ := ih (leadingBlock (Nat.le_succ n) x)
      exact ⟨y.snoc (-y.actVec x.lastCol), by apply ext_lastCol <;> simp [lastCol_mul, hy, leadingBlock_snoc, lastCol_snoc, lastCol_one]⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev groupData :
  letI := @monoidData.{u}
  Group (Unitriangular n R) :=
  letI := @monoidData.{u}
  {
    inv x := (exists_inv x).choose
    inv_mul_cancel x := (exists_inv x).choose_spec }
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lastCol_inv (x : Unitriangular (n + 1) R) :
  letI := @groupData.{u}
  x⁻¹.lastCol = -(leadingBlock (Nat.le_succ n) x)⁻¹.actVec x.lastCol :=
  letI := @groupData.{u}
  by
    rw [eq_neg_iff_add_eq_zero, add_comm, ← map_inv, ← lastCol_mul, inv_mul_cancel, lastCol_one]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem snoc_inv (x : Unitriangular n R) (v) :
  letI := @groupData.{u}
  (x.snoc v)⁻¹ = x⁻¹.snoc (-x⁻¹.actVec v) :=
  letI := @groupData.{u}
  by
    apply ext_lastCol <;> simp [lastCol_inv, leadingBlock_snoc, lastCol_snoc]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def lastColumnHom :
  letI := @groupData.{u}
  Multiplicative (Fin n → R) →* Unitriangular (n + 1) R :=
  letI := @groupData.{u}
  {
    toFun v := (1 : Unitriangular n R).snoc v.toAdd
    map_one' := snoc_zero
    map_mul' v w := by rw [snoc_mul_snoc, one_mul, actVec_one, add_comm w.toAdd]; rfl }
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lastColumnHom_apply (v : Multiplicative (Fin n → R)) :
  letI := @groupData.{u}
  lastColumnHom v = (1 : Unitriangular n R).snoc v.toAdd :=
  letI := @groupData.{u}
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lastColumnHom_mul (v) (x : Unitriangular (n + 1) R) :
  letI := @groupData.{u}
  lastColumnHom v * x = (leadingBlock (Nat.le_succ n) x).snoc (x.lastCol + v.toAdd) :=
  letI := @groupData.{u}
  by
    apply ext_lastCol <;> simp [lastColumnHom_apply, lastCol_mul, leadingBlock_snoc, lastCol_snoc, actVec_one]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lastColumnHom_injective : Function.Injective (lastColumnHom (n := n) (R := R)) := by
  intro v w e
  have := congrArg lastCol e
  rw [lastColumnHom_apply, lastColumnHom_apply, lastCol_snoc, lastCol_snoc] at this
  exact Multiplicative.toAdd.injective this
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lastColumnHom_range (x : Unitriangular (n + 1) R) :
  letI := @groupData.{u}
  (∃ v, lastColumnHom v = x) ↔ leadingBlock (Nat.le_succ n) x = 1 :=
  letI := @groupData.{u}
  by
    constructor
    · rintro ⟨v, rfl⟩
      exact leadingBlock_snoc ..
    · intro h
      exact ⟨Multiplicative.ofAdd x.lastCol,
        (show (1 : Unitriangular n R).snoc x.lastCol = x by rw [← h, snoc_lastCol])⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mul_lastColumnHom (x : Unitriangular (n + 1) R) (v) :
  letI := @groupData.{u}
  x * lastColumnHom v = lastColumnHom
        (Multiplicative.ofAdd ((leadingBlock (Nat.le_succ n) x).actVec v.toAdd)) * x :=
  letI := @groupData.{u}
  by
    rw [lastColumnHom_mul]
    apply ext_lastCol
    · simp [lastColumnHom_apply, leadingBlock_snoc]
    · rw [lastCol_mul, lastColumnHom_apply, lastCol_snoc, lastCol_snoc]
      exact add_comm _ _
section Map
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def map (f : R →+* S) :
  letI := @groupData.{u}
  letI := @groupData.{v}
  Unitriangular n R →* Unitriangular n S :=
  letI := @groupData.{u}
  letI := @groupData.{v}
  {
    toFun x := {
      toMatrix := x.toMatrix.map f
      diag_one i := by rw [Matrix.map_apply, diag_one, map_one]
      below_diag_zero h := by rw [Matrix.map_apply, x.below_diag_zero h, map_zero] }
    map_one' := ext_lt fun _ _ hij => by
      dsimp only
      rw [Matrix.map_apply, one_apply_ne hij.ne, one_apply_ne hij.ne, map_zero]
    map_mul' x y := ext fun i j => by
      rw [mul_apply]
      simp only [Matrix.map_apply, mul_apply, map_sum, map_mul] }
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem map_apply (f : R →+* S) (x : Unitriangular n R) (i j) :
    (map f x).toMatrix i j = f (x.toMatrix i j) := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem map_id (x : Unitriangular n R) : map (RingHom.id R) x = x := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem map_comp (g : S →+* T) (f : R →+* S) (x : Unitriangular n R) :
    map (g.comp f) x = map g (map f x) := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem map_injective {f : R →+* S} (hf : Function.Injective f) :
    Function.Injective (map (n := n) f) :=
  fun _ _ e => ext fun i j => hf (congrArg (fun z : Unitriangular n S => z.toMatrix i j) e)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem map_surjective {f : R →+* S} (hf : Function.Surjective f) :
    Function.Surjective (map (n := n) f) := by
  intro y
  choose u hu using fun ij => hf (upperEquiv y ij)
  refine ⟨ofUpper u, ext_lt fun i j h => ?_⟩
  rw [map_apply, ofUpper_apply u h, hu, upperEquiv_apply]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem leadingBlock_map (f : R →+* S) (h : m ≤ n) (x : Unitriangular n R) :
    leadingBlock h (map f x) = map f (leadingBlock h x) := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lastCol_map (f : R →+* S) (x : Unitriangular (n + 1) R) :
    (map f x).lastCol = f ∘ x.lastCol := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem map_snoc (f : R →+* S) (x : Unitriangular n R) (v) :
    map f (x.snoc v) = (map f x).snoc (f ∘ v) := by
  apply ext_lastCol <;> simp [leadingBlock_map, lastCol_map, leadingBlock_snoc, lastCol_snoc]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem actVec_map (f : R →+* S) (x : Unitriangular n R) (v) :
    (map f x).actVec (f ∘ v) = f ∘ x.actVec v := by
  funext i
  simp [actVec_apply, map_apply]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem upperEquiv_one :
  letI := @groupData.{u}
  upperEquiv (1 : Unitriangular n R) = 0 :=
  letI := @groupData.{u}
  Erdos322Aux.rootAlias32 fun i => one_apply_ne i.property.ne
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ofUpper_upperEquiv (g : Unitriangular n R) : ofUpper (upperEquiv g) = g :=
  upperEquiv.symm_apply_apply g
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ofUpper_zero :
  letI := @groupData.{u}
  ofUpper (0 : UpperIndex n → R) = 1 :=
  letI := @groupData.{u}
  by
    rw [← upperEquiv_one, ofUpper_upperEquiv]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem map_ofUpper (φ : R →+* S) (x : UpperIndex n → R) :
    map φ (ofUpper x) = ofUpper (φ ∘ x) :=
  ext_lt fun _ _ hij => by simp [map_apply, ofUpper_apply _ hij]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem upperEquiv_map (φ : R →+* S) (g : Unitriangular n R) :
    upperEquiv (map φ g) = φ ∘ upperEquiv g := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_map (f : R →+* S) {g : Unitriangular n S} (hg : ∀ i j, g.toMatrix i j ∈ Set.range f) :
    ∃ g₀ : Unitriangular n R, map f g₀ = g := by
  choose a ha using hg
  refine ⟨ofUpper (fun i => a i.val.1 i.val.2), ext_lt fun i j h => ?_⟩
  rw [map_apply, ofUpper_apply _ h]
  exact ha i j
variable {σ : Type*} [SetLike σ R] [SubringClass σ R]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_subtype (s : σ) {g : Unitriangular n R} (hg : ∀ i j, g.toMatrix i j ∈ s) :
    ∃ g₀ : Unitriangular n s, map (SubringClass.subtype s) g₀ = g :=
  exists_map _ fun i j => ⟨⟨_, hg i j⟩, rfl⟩
end Map
section Scale
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def scale (a : R) :
  letI := @groupData.{u}
  Unitriangular n R →* Unitriangular n R :=
  letI := @groupData.{u}
  {
    toFun x := {
      toMatrix := Matrix.of fun i j => a ^ (j.val - i.val) * x.toMatrix i j
      diag_one i := by simp [diag_one]
      below_diag_zero h := by rw [Matrix.of_apply, x.below_diag_zero h, mul_zero] }
    map_one' := ext_lt fun i j h => by
      change _ * (1 : Unitriangular n R).toMatrix i j = _
      rw [one_apply_ne h.ne, mul_zero]
    map_mul' x y := ext_lt fun i j hij => by
      rw [mul_apply]
      simp only [Matrix.of_apply, mul_apply, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rcases lt_or_ge k i with h|h
      · simp only [x.below_diag_zero h, zero_mul, mul_zero]
      rcases lt_or_ge j k with h'|h'
      · simp only [y.below_diag_zero h', mul_zero]
      rw [show j.val - i.val = (k.val - i.val) + (j.val - k.val) by omega, pow_add,
        mul_mul_mul_comm] }
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem scale_apply (a : R) (x : Unitriangular n R) (i j) :
    (scale a x).toMatrix i j = a ^ (j.val - i.val) * x.toMatrix i j := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem scale_mul (a b : R) (x : Unitriangular n R) : scale (a * b) x = scale a (scale b x) :=
  ext fun i j => by rw [scale_apply, scale_apply, scale_apply, mul_pow, mul_assoc]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem scale_one (x : Unitriangular n R) : scale 1 x = x :=
  ext fun i j => by rw [scale_apply, one_pow, one_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem scale_zero (x : Unitriangular n R) :
  letI := @groupData.{u}
  scale 0 x = 1 :=
  letI := @groupData.{u}
  ext_lt fun i j h => by
    rw [scale_apply, zero_pow (by omega : j.val - i.val ≠ 0), zero_mul, one_apply_ne h.ne]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem leadingBlock_scale (h : m ≤ n) (a : R) (x : Unitriangular n R) :
    leadingBlock h (scale a x) = scale a (leadingBlock h x) := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem map_scale (f : R →+* S) (a : R) (x : Unitriangular n R) :
    map f (scale a x) = scale (f a) (map f x) :=
  ext fun i j => by simp only [map_apply, scale_apply, map_mul, map_pow]
end Scale
section Block
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def blockDiagonal (x : Unitriangular m R) (y : Unitriangular n R) : Unitriangular (m + n) R where
  toMatrix := Matrix.of fun i j =>
    Fin.addCases
      (fun i => Fin.addCases (x.toMatrix i) (fun _ => 0) j)
      (fun i => Fin.addCases (fun _ => 0) (y.toMatrix i) j) i
  diag_one i := by induction i using Fin.addCases <;> simp [diag_one]
  below_diag_zero {i j} hij := by
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp only [Matrix.of_apply, Fin.addCases_left, Fin.addCases_right]
    · exact x.below_diag_zero hij
    · exact y.below_diag_zero (by simpa using hij)
variable (x : Unitriangular m R) (y : Unitriangular n R)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem blockDiagonal_left_left (i j : Fin m) :
    (blockDiagonal x y).toMatrix (i.castAdd n) (j.castAdd n) = x.toMatrix i j := by simp [blockDiagonal]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem blockDiagonal_left_right (i : Fin m) (j : Fin n) :
    (blockDiagonal x y).toMatrix (i.castAdd n) (j.natAdd m) = 0 := by simp [blockDiagonal]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem blockDiagonal_right_left (i : Fin n) (j : Fin m) :
    (blockDiagonal x y).toMatrix (i.natAdd m) (j.castAdd n) = 0 := by simp [blockDiagonal]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem blockDiagonal_right_right (i j : Fin n) :
    (blockDiagonal x y).toMatrix (i.natAdd m) (j.natAdd m) = y.toMatrix i j := by simp [blockDiagonal]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem blockDiagonal_mul (x' : Unitriangular m R) (y' : Unitriangular n R) :
  letI := @groupData.{u}
  blockDiagonal (x * x') (y * y') = blockDiagonal x y * blockDiagonal x' y' :=
  letI := @groupData.{u}
  by
    apply ext
    intro i j
    rw [mul_apply, Fin.sum_univ_add]
    induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp [mul_apply, blockDiagonal_left_left, blockDiagonal_left_right, blockDiagonal_right_left, blockDiagonal_right_right]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem blockDiagonal_one :
  letI := @groupData.{u}
  blockDiagonal (1 : Unitriangular m R) (1 : Unitriangular n R) = 1 :=
  letI := @groupData.{u}
  by
    apply mul_left_cancel (a := blockDiagonal (1 : Unitriangular m R) (1 : Unitriangular n R))
    rw [← blockDiagonal_mul, mul_one, mul_one, mul_one]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem map_blockDiagonal (f : R →+* S) : map f (blockDiagonal x y) = blockDiagonal (map f x) (map f y) := by
  apply ext
  intro i j
  induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp [map_apply, blockDiagonal_left_left, blockDiagonal_left_right, blockDiagonal_right_left, blockDiagonal_right_right]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem blockDiagonal_inj {x x' : Unitriangular m R} {y y' : Unitriangular n R} :
    blockDiagonal x y = blockDiagonal x' y' ↔ x = x' ∧ y = y' := by
  refine ⟨fun h => ⟨ext fun i j => ?_, ext fun i j => ?_⟩, by rintro ⟨rfl, rfl⟩; rfl⟩
  · rw [← blockDiagonal_left_left x y i j, h, blockDiagonal_left_left]
  · rw [← blockDiagonal_right_right x y i j, h, blockDiagonal_right_right]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem leadingBlock_blockDiagonal : leadingBlock (Nat.le_add_right m n) (blockDiagonal x y) = x :=
  ext fun i j => blockDiagonal_left_left x y i j
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem leadingBlock_blockDiagonal_add (h : k ≤ n) :
    leadingBlock (Nat.add_le_add_left h m) (blockDiagonal x y) = blockDiagonal x (leadingBlock h y) := by
  have hl (i : Fin m) :
      (i.castAdd k).castLE (Nat.add_le_add_left h m) = i.castAdd n := rfl
  have hr (i : Fin k) :
      (i.natAdd m).castLE (Nat.add_le_add_left h m) = (i.castLE h).natAdd m := rfl
  apply ext
  intro i j
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp only [leadingBlock_apply, hl, hr, blockDiagonal_left_left, blockDiagonal_left_right,
      blockDiagonal_right_left, blockDiagonal_right_right]
end Block
end Unitriangular
end OAI.LinearAlgebra
end
end
end Source025
section Source026
section
noncomputable section
namespace OAI.NumberTheory.ABC.Decoder
open OAI.LinearAlgebra
variable {s : ℕ} {R : Type*} [CommRing R]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev G (s : ℕ) (R : Type*) [CommRing R] := Unitriangular (s+1) R
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Root (s : ℕ) where
  i : Fin (s+1)
  j : Fin (s+1)
  lt : i < j
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Root.ext {r t : Root s} (hi : r.i = t.i) (hj : r.j = t.j) : r = t := by
  cases r
  cases t
  cases hi
  cases hj
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Root.ext_iff {r t : Root s} : r = t ↔ r.i = t.i ∧ r.j = t.j :=
  ⟨fun h => ⟨congrArg Root.i h, congrArg Root.j h⟩, fun h => Root.ext h.1 h.2⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Root.code_injective : Function.Injective (fun r : Root s => (r.i,r.j)) :=
  fun _ _ h => Root.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Root.eqDec : DecidableEq (Root s) := Root.code_injective.decidableEq
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Root.enum : Fintype (Root s) := Fintype.ofInjective _ Root.code_injective
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Root.simple (i : Fin s) : Root s :=
  ⟨i.castSucc, i.succ, Fin.mk_lt_mk.mpr (Nat.lt_succ_self _)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Root.top (s : ℕ) [NeZero s] : Root s :=
  ⟨0, Fin.last _, Fin.mk_lt_mk.mpr (NeZero.pos _)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Root.step (r : Root s) : ℕ := r.j.val - r.i.val
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def entry (g : G s R) (r : Root s) : R :=
  g.toMatrix r.i r.j
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def G.ofEntry (f : Root s → R) : G s R :=
  Unitriangular.ofUpper fun ij => f ⟨ij.val.1, ij.val.2, ij.property⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Root.elem (r : Root s) (x : R) : G s R where
  toMatrix := Matrix.transvection r.i r.j x
  diag_one i := by
    have h : ¬ (r.i = i ∧ r.j = i) := fun h => r.lt.ne (h.1.trans h.2.symm)
    rw [Matrix.transvection, Matrix.add_apply, Matrix.one_apply_eq,
      Matrix.single_apply, ite_eq_right h, add_zero]
  below_diag_zero {i j} l := by
    have h : ¬ (r.i = i ∧ r.j = j) := by
      rintro ⟨rfl, rfl⟩
      exact r.lt.not_gt l
    rw [Matrix.transvection, Matrix.add_apply, Matrix.one_apply_ne l.ne',
      Matrix.single_apply, ite_eq_right h, add_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def simple (i : Fin s) (x : R) : G s R := (Root.simple i).elem x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def central (s : ℕ) [NeZero s] (x : R) : G s R := (Root.top s).elem x
end OAI.NumberTheory.ABC.Decoder
end
end
end Source026
section Source028
section
namespace OAI.NumberTheory.ABC.Decoder
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Packet (G : Type) (p : ℕ) [Fact p.Prime] where
  V : Type
  B : Type
  [finV : Fintype V]
  [finB : Fintype B]
  [inhV : Nonempty V]
  [inhB : Nonempty B]
  [decV : DecidableEq V]
  [decB : DecidableEq B]
  π : Matrix B V (ZMod p)
  F : G → Matrix V B (ZMod p)
  left_inv (g : G) : π * F g = 1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev PacketSys (G : Type) := ∀ (p : ℕ) [Fact p.Prime], Packet G p
end OAI.NumberTheory.ABC.Decoder
end
end Source028
end Port322
namespace Port322
section Source163
section
namespace OAI.NumberTheory.Transcendence
open MeasureTheory ProbabilityTheory Real Set
section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem normalized_integral_abs_gaussianReal :
    √(2 * π) * (∫ x : ℝ, |x| ∂(gaussianReal 0 1)) = 2 := by
  have hpos : (∫ x : ℝ in Ioi 0, x * exp (-(1 / 2) * x ^ 2)) = 1 := by
    have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 1) (b := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num)
    norm_num [Real.Gamma_one] at h
    simpa only [neg_mul] using h
  have hfull : (∫ x : ℝ, |x| * exp (-(1 / 2) * x ^ 2)) = 2 := by
    have h := integral_comp_abs (f := fun x : ℝ ↦ x * exp (-(1 / 2) * x ^ 2))
    change (∫ x : ℝ, |x| * exp (-(1 / 2) * |x| ^ 2)) =
      2 * ∫ x : ℝ in Ioi 0, x * exp (-(1 / 2) * x ^ 2) at h
    simpa only [sq_abs, hpos, mul_one] using h
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero, ← integral_const_mul]
  convert hfull using 1
  congr 1
  ext x
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul]
  rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul, mul_comm]
  congr 2
  ring
end
end OAI.NumberTheory.Transcendence
end
end Source163
section Source164
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Flat
open MeasureTheory ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace Classical
namespace Cap
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev μ := stdGaussian Plane
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma integ (x : Plane) : Integrable (fun g => ⟪x, g⟫) μ :=
  IsGaussian.integrable_dual μ (InnerProductSpace.toDual ℝ _ x)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma marginal (x : Plane) :
    μ.map (fun g => ⟪x, g⟫) = gaussianReal 0 (‖x‖^2).toNNReal := by
  simpa only [LinearIsometryEquiv.norm_map, variance_dual_stdGaussian, integral_strongDual_stdGaussian] using!
    (IsGaussian.map_eq_gaussianReal (μ := stdGaussian Plane)
      (InnerProductSpace.toDual ℝ _ x))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma abs_projection (x : Plane) :
    √(2 * Real.pi) * (∫ g, |⟪x, g⟫| ∂μ) = 2 * ‖x‖ := by
  have h : μ.map (fun g => ⟪x, g⟫) = (gaussianReal 0 1).map (fun t => ‖x‖ * t) := by
    rw [marginal, gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    ext
    exact Real.coe_toNNReal _ (by positivity)
  rw [← integral_map (φ := fun g => ⟪x, g⟫) (f := fun t => |t|) (by fun_prop) (by fun_prop), h,
    integral_map (by fun_prop) (by fun_prop)]
  simp only [abs_mul, abs_norm, integral_const_mul]
  rw [mul_left_comm, normalized_integral_abs_gaussianReal, mul_comm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma projection_ae {x : Plane} (hx : x ≠ 0) : ∀ᵐ g ∂μ, ⟪x, g⟫ ≠ 0 := by
  have h : (‖x‖^2).toNNReal ≠ 0 := by positivity
  have := nullSingletonClass_gaussianReal (μ := 0) h
  refine (ae_map_iff (f := fun g => ⟪x, g⟫) (p := (· ≠ 0))
    (by fun_prop) (measurableSet_singleton _).compl).mp ?_
  rw [marginal, ae_iff]
  simp
variable {s : Finset Plane}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def support (s : Finset Plane) (g : Plane) :=
  if h : s.Nonempty then s.sup' h (fun x => ⟪x, g⟫) else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma width_eq (s : Finset Plane) :
    width s = √(2 * Real.pi) * ∫ g, support s g ∂μ := by
  by_cases h : s.Nonempty
  · simp only [width, support, dite_eq_left h]
    exact congrArg (_ * ·) (integral_congr_ae (.of_forall fun g =>
      congrArg _ (funext (fun x => real_inner_comm ..))))
  · simp [width, support, h]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma support_one (x g : Plane) : support {x} g = ⟪x, g⟫ := by simp [support]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ins (hs : s.Nonempty) (x g : Plane) :
    support (insert x s) g = max ⟪x, g⟫ (support s g) := by
  rw [support, dite_eq_left (Finset.insert_nonempty ..), Finset.sup'_insert hs,
    support, dite_eq_left hs]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma le_support {x : Plane} (hx : x ∈ s) (g : Plane) : ⟪x, g⟫ ≤ support s g := by
  rw [support, dite_eq_left ⟨x, hx⟩]
  exact Finset.le_sup' (fun x => ⟪x, g⟫) hx
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma integrable (s : Finset Plane) : Integrable (support s) μ := by
  rcases s.eq_empty_or_nonempty with rfl|hs
  · rw [show support ∅ = (fun _ => 0) from funext (fun _ => by simp [support])]
    exact integrable_zero ..
  induction hs using Finset.Nonempty.cons_induction with
  | singleton x => simp_rw [show support {x} = _ from funext (support_one x)]; exact integ x
  | cons x s h hs ih =>
    rw [Finset.cons_eq_insert, funext (ins hs x)]
    exact (integ x).sup ih
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma range_three (a b c : ℝ) :
    max a (max b c) + max (-a) (max (-b) (-c)) =
      (|a-b|+|b-c|+|c-a|) / 2 := by
  grind [abs_eq_max_neg]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma width_triangle (a b c : Plane) :
    width {a, b, c} = perim3 a b c := by
  let s : Finset Plane := {a, b, c}
  have eq (g : Plane) : support s g + support s (-g) =
      (|⟪a-b, g⟫| + |⟪b-c, g⟫| + |⟪c-a, g⟫|) / 2 := by
    simp [s, ins (Finset.insert_nonempty ..), ins (Finset.singleton_nonempty _),
      support_one, inner_sub_left, range_three]
  have hμ : MeasurePreserving (fun g => -g) μ μ :=
    ⟨by fun_prop, stdGaussian_map (LinearIsometryEquiv.neg ℝ)⟩
  have hi := (integrable s).aestronglyMeasurable
  have hn : Integrable (fun g => support s (-g)) μ :=
    (hμ.integrable_comp hi).mpr (integrable s)
  have hm : (∫ g, support s (-g) ∂μ) = ∫ g, support s g ∂μ := by
    rw [← integral_map hμ.measurable.aemeasurable (f := support s)
      (by rwa [hμ.map_eq]), hμ.map_eq]
  have heq := integral_congr_ae (μ := μ) (.of_forall eq)
  have hab : Integrable (fun g => |⟪a-b, g⟫| + |⟪b-c, g⟫|) μ :=
    (integ _).abs.add (integ _).abs
  rw [integral_add (integrable _) hn, hm, integral_div,
    integral_add hab (integ _).abs,
    integral_add (integ _).abs (integ _).abs] at heq
  have hlin := congrArg (√(2 * Real.pi) * ·) heq
  change width s = _
  rw [width_eq, perim3, dist_eq_norm, dist_eq_norm, dist_eq_norm]
  linarith only [hlin, abs_projection (a-b), abs_projection (b-c), abs_projection (c-a)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma width_pair (a b : Plane) : width {a, b} = dist a b := by
  simpa [perim3, dist_comm b a] using width_triangle a b b
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma far (hs : s.Nonempty) {ε : ℝ} (he : 0 < ε) :
    ∃ z : Plane, (∀ x ∈ s, ‖x‖ < ‖z‖) ∧
      width (insert (-z) (insert z s)) ≤ dist (-z) z + ε := by
  obtain ⟨u, hu⟩ := exists_ne (0 : Plane)
  let z (r : ℝ) := r • u
  let D (r : ℝ) (g : Plane) :=
    support (insert (-(z r)) (insert (z r) s)) g - support {-(z r), z r} g
  have hd (r : ℝ) (g : Plane) :
      D r g = max 0 (support s g - |r * ⟪u, g⟫|) := by
    unfold D
    rw [ins (Finset.insert_nonempty ..), ins hs, ins (Finset.singleton_nonempty _),
      support_one, inner_neg_left, real_inner_smul_left]
    grind [abs_eq_max_neg]
  have lim : Tendsto (fun r => ∫ g, D r g ∂μ) atTop (𝓝 0) := by
    rw [← show (∫ _g : Plane, (0:ℝ) ∂μ) = 0 from integral_zero ..]
    refine tendsto_integral_filter_of_dominated_convergence (fun g => |support s g|) ?_ ?_
      (integrable s).abs ?_
    · exact .of_forall (fun _ => ((integrable _).sub (integrable _)).aestronglyMeasurable)
    · refine .of_forall fun r => .of_forall fun g => ?_
      rw [hd, Real.norm_eq_abs, abs_of_nonneg (le_max_left ..)]
      exact max_le (abs_nonneg _) ((sub_le_self _ (abs_nonneg _)).trans (le_abs_self _))
    · filter_upwards [projection_ae hu] with g hg
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (support s g / |⟪u, g⟫|)] with r hr
      rw [hd, abs_mul, max_eq_left]
      exact sub_nonpos.mpr ((div_le_iff₀ (abs_pos.mpr hg)).mp (hr.trans (le_abs_self _)))
  have ev := lim.const_mul (√(2 * Real.pi))
  rw [mul_zero] at ev
  obtain ⟨r, hsmall, hr⟩ := ((ev.eventually (ge_mem_nhds he)).and
    (eventually_gt_atTop (s.sup' hs norm / ‖u‖))).exists
  refine ⟨z r, fun x hx => (Finset.le_sup' norm hx).trans_lt ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs]
    exact (div_lt_iff₀ (norm_pos_iff.mpr hu)).mp (hr.trans_le (le_abs_self _))
  rw [← width_pair, width_eq, width_eq, ← sub_le_iff_le_add', ← mul_sub,
    ← integral_sub (integrable _) (integrable _)]
  exact hsmall
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Frame (s : Finset Plane) where
  h : Plane → ℝ
  y : Plane → ℝ
  repr (g : Plane) : ∃ r q k : ℝ, ∀ v : Plane, ⟪v, g⟫ = r * h v + q * y v + k
  x : ℝ → Plane
  hx (t) : h (x t) = t
  yx (t) : y (x t) = 0
  start : ℝ
  contact : x start ∈ s
  above (v) : v ∈ s → 0 ≤ y v
  nearest (v) : v ∈ s → y v = 0 → h v ≤ start
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def orth (z : Plane) : Plane := !₂[-(z 1), z 0]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma projection (v g z : Plane) :
    ⟪v, g⟫ * ‖z‖^2 = ⟪z, g⟫ * ⟪v, z⟫ + ⟪orth z, g⟫ * ⟪v, orth z⟫ := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [PiLp.inner_apply, orth, Fin.sum_univ_two, Real.inner_apply]
  simp
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma frame {z : Plane} (hs : s.Nonempty) (hz : z ∉ s)
    (hm : ∀ v ∈ s, ‖v‖ ≤ ‖z‖) : ∃ k : Frame s, k.start < 0 ∧ k.x 0 = z := by
  let h (v : Plane) := ⟪v-z, z⟫
  let j (v : Plane) := ⟪v-z, orth z⟫
  have hn (v) (hv : v ∈ s) : h v < 0 := by
    have hne : v-z ≠ 0 := fun g => hz (sub_eq_zero.mp g ▸ hv)
    have hpos : 0 < ‖v-z‖^2 := by positivity
    unfold h
    rw [inner_sub_left, real_inner_self_eq_norm_sq]
    rw [norm_sub_sq_real] at hpos
    linarith only [hpos, pow_le_pow_left₀ (norm_nonneg v) (hm _ hv) 2]
  obtain ⟨u, hu, hslope⟩ := Finset.exists_min_image s (fun v => j v / -h v) hs
  let m := j u / -h u
  let y (v) := j v - m * (-h v)
  have hu0 : y u = 0 :=
    sub_eq_zero.mpr (div_mul_cancel₀ _ (neg_ne_zero.mpr (hn u hu).ne)).symm
  obtain ⟨a, ha, ha'⟩ := Finset.exists_max_image (s.filter (fun v => y v = 0)) h
    ⟨u, Finset.mem_filter.mpr ⟨hu, hu0⟩⟩
  obtain ⟨has, hya⟩ := Finset.mem_filter.mp ha
  have nz : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr (by intro e; simpa [h, e] using hn a has)
  let x (t : ℝ) := (t / h a) • (a-z) + z
  have hx (t) : h (x t) = t := by
    unfold h x
    rw [add_sub_cancel_right, real_inner_smul_left]
    exact div_mul_cancel₀ _ (hn a has).ne
  have x0 : x 0 = z := by simp [x]
  refine ⟨⟨h, y, ?_, x, hx, ?_, h a, ?_, ?_, ?_⟩, hn a has, x0⟩
  · intro g
    refine ⟨(⟪z, g⟫ - m * ⟪orth z, g⟫) / ‖z‖^2, ⟪orth z, g⟫ / ‖z‖^2, ⟪z, g⟫, fun v => ?_⟩
    unfold y j h
    have e := projection (v-z) g z
    rw [inner_sub_left] at e
    field_simp
    linarith only [e]
  · intro t
    have eq : y (x t) = t / h a * y a := by
      unfold y j h x
      rw [add_sub_cancel_right, real_inner_smul_left, real_inner_smul_left]
      ring
    rw [eq, hya, mul_zero]
  · simpa [x, (hn a has).ne]
  · exact fun v hv => sub_nonneg.mpr ((le_div_iff₀ (neg_pos.mpr (hn _ hv))).mp (hslope _ hv))
  · exact fun v hv e => ha' v (Finset.mem_filter.mpr ⟨hv, e⟩)
namespace Frame
variable (k : Frame s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def slope (b : Plane) (t : ℝ) := (k.h b - t) / k.y b
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def win (b : Plane) : Set ℝ :=
  {t | ∀ c ∈ s, 0 < k.y c → 0 < k.y b ∧ k.slope c t ≤ k.slope b t}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma closed_win (b : Plane) : IsClosed (k.win b) := by
  unfold win
  simp only [Set.ofPred_forall]
  refine isClosed_iInter (fun c => isClosed_iInter (fun _ => isClosed_iInter (fun _ => ?_)))
  by_cases h : 0 < k.y b
  · simp only [h, true_and]
    unfold slope
    exact isClosed_le (by fun_prop) (by fun_prop)
  · simp [h]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma cover (t : ℝ) : ∃ b ∈ s, t ∈ k.win b := by
  by_cases h : (s.filter (fun b => 0 < k.y b)).Nonempty
  · obtain ⟨b, hb, hw⟩ := Finset.exists_max_image _ (fun b => k.slope b t) h
    obtain ⟨hs, hp⟩ := Finset.mem_filter.mp hb
    exact ⟨b, hs, fun c hc hg => ⟨hp, hw _ (Finset.mem_filter.mpr ⟨hc, hg⟩)⟩⟩
  · exact ⟨_, k.contact, fun c hc hg => (h ⟨c, Finset.mem_filter.mpr ⟨hc, hg⟩⟩).elim⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma max_diff {a b c m : ℝ} (hm : b ≤ m) (hc : a ≤ max c m)
    (h : a < c → b < c → m ≤ max a b) :
    max c m - max a m = max a (max b c) - max a b := by grind
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma increment {t u : ℝ} (ht : k.start ≤ t) (hu : t < u)
    {b : Plane} (hb : b ∈ s) (htb : t ∈ k.win b) (hub : u ∈ k.win b) (g : Plane) :
    support (insert (k.x u) s) g - support (insert (k.x t) s) g =
      support {k.x t, b, k.x u} g - support {k.x t, b} g := by
  have hs : s.Nonempty := ⟨_, hb⟩
  obtain ⟨r, q, p, hg⟩ := k.repr g
  have he (z) : ⟪k.x z, g⟫ = r * z + p := by rw [hg, k.hx, k.yx, mul_zero, add_zero]
  simp only [ins hs, ins (Finset.insert_nonempty ..), ins (Finset.singleton_nonempty _),
    support_one]
  refine max_diff (le_support hb g) ?_ ?_
  · rcases le_total 0 r with hr|hr
    · rw [he, he]
      exact le_max_of_le_left (by gcongr)
    · refine le_max_of_le_right (le_trans ?_ (le_support k.contact g))
      rw [he, he]
      linarith only [mul_le_mul_of_nonpos_left ht hr]
  intro htu hbu
  have hr : 0 ≤ r := by
    rw [he, he] at htu
    by_contra! hr
    linarith only [htu, mul_le_mul_of_nonpos_left hu.le hr.le]
  rw [support, dite_eq_left hs]
  refine Finset.sup'_le _ _ (fun c hc => ?_)
  rcases (k.above c hc).eq_or_lt with hz|hp
  · refine le_max_of_le_left ?_
    rw [he, hg, ← hz]
    linarith only [mul_le_mul_of_nonneg_left ((k.nearest _ hc hz.symm).trans ht) hr]
  have hb' := (htb _ hc hp).1
  have proj {z : ℝ} (hz : z ∈ k.win b) :
      (⟪c, g⟫ - ⟪k.x z, g⟫) * k.y b ≤ (⟪b, g⟫ - ⟪k.x z, g⟫) * k.y c := by
    rw [he, hg, hg]
    linarith only [mul_le_mul_of_nonneg_left
      ((div_le_div_iff₀ hp hb').mp (hz _ hc hp).2) hr]
  rcases le_total ⟪b, g⟫ ⟪k.x t, g⟫ with h|h
  · refine le_max_of_le_left ((mul_le_mul_iff_left₀ hb').mp ?_)
    linarith only [proj htb, mul_le_mul_of_nonneg_right h hp.le]
  · refine le_max_of_le_right ((mul_le_mul_iff_left₀ hb').mp ?_)
    rcases le_total (k.y b) (k.y c) with h'|h'
    · linarith only [proj hub, mul_le_mul_of_nonpos_left h' (sub_nonpos.mpr hbu.le)]
    · linarith only [proj htb, mul_le_mul_of_nonneg_left h' (sub_nonneg.mpr h)]
end Frame
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Step (s t : Finset Plane) (a b c : Plane) : Prop where
  left : a ∈ s
  right : b ∈ s
  fresh : c ∉ s
  ne : t.Nonempty
  sub : t ⊆ insert c s
  exact_gain : width t - width s = perim3 a b c - dist a b
inductive Chain : Finset Plane → Finset Plane → ℕ → Prop where
  | refl (s n) : Chain s s n
  | cons {s t u a b c n} : Step s t a b c → Chain t u n → Chain s u (n + 1)
namespace Frame
variable (k : Frame s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def stage (t : ℝ) := insert (k.x t) s
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma step {t u : ℝ} (ht : k.start ≤ t) (hu : t < u)
    {b : Plane} (hb : b ∈ s) (htb : t ∈ k.win b) (hub : u ∈ k.win b) :
    Step (k.stage t) (k.stage u) (k.x t) b (k.x u) where
  left := Finset.mem_insert_self ..
  right := Finset.mem_insert_of_mem hb
  fresh := by
    intro h
    rcases Finset.mem_insert.mp h with he|hm
    · exact hu.ne' (by simpa only [k.hx] using congrArg k.h he)
    · have hn := k.nearest _ hm (k.yx _)
      rw [k.hx] at hn
      exact hu.not_ge (hn.trans ht)
  ne := Finset.insert_nonempty ..
  sub := Finset.insert_subset_insert _ (Finset.subset_insert ..)
  exact_gain := by
    rw [← width_triangle, ← width_pair]
    simp only [width_eq, ← mul_sub, ← integral_sub (integrable _) (integrable _)]
    exact congrArg _ (integral_congr_ae (.of_forall (k.increment ht hu hb htb hub)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma chain {t r : ℝ} (ht : k.start ≤ t) (hr : t ≤ r)
    {F : Finset Plane} (hf : F ⊆ s)
    (hc : ∀ z ∈ Set.Ioc t r, ∃ b ∈ F, z ∈ k.win b) :
    Chain (k.stage t) (k.stage r) F.card := by
  induction F using Finset.strongInductionOn generalizing t with
  | _ F ih =>
    rcases hr.eq_or_lt with rfl|hlt
    · exact .refl ..
    have hfreq : ∃ᶠ z in 𝓝[>] t, ∃ b : F, z ∈ k.win b :=
      (eventually_mem_set.mpr (Ioc_mem_nhdsGT hlt)).frequently.mono fun z hz => by
        obtain ⟨b, hb, hz⟩ := hc z hz
        exact ⟨⟨b, hb⟩, hz⟩
    obtain ⟨⟨b, hb⟩, hfreq'⟩ := frequently_exists.mp hfreq
    have htb : t ∈ k.win b :=
      (k.closed_win b).mem_of_frequently_of_tendsto (f := id) hfreq'
        (tendsto_id.mono_left nhdsWithin_le_nhds)
    obtain ⟨u, ⟨hu, hub⟩, hmax⟩ := (isCompact_Icc.inter_right (k.closed_win b)).exists_isGreatest
      ⟨t, ⟨le_rfl, hr⟩, htb⟩
    obtain ⟨z, hz, hzr⟩ := (hfreq'.and_eventually
      (eventually_mem_set.mpr (Ioc_mem_nhdsGT hlt))).exists
    have htu := hzr.1.trans_le (hmax ⟨⟨hzr.1.le, hzr.2⟩, hz⟩)
    rw [← Finset.card_erase_add_one hb]
    refine .cons (k.step ht htu (hf hb) htb hub)
      (ih _ (Finset.erase_ssubset hb) (ht.trans hu.1) hu.2
        ((Finset.erase_subset ..).trans hf) ?_)
    rintro y ⟨hy, hy'⟩
    obtain ⟨c, hc, hcy⟩ := hc y ⟨htu.trans hy, hy'⟩
    refine ⟨c, Finset.mem_erase.mpr ⟨?_, hc⟩, hcy⟩
    rintro rfl
    exact hy.not_ge (hmax ⟨⟨(htu.trans hy).le, hy'⟩, hcy⟩)
end Frame
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem chain {z : Plane} (hs : s.Nonempty) (hm : ∀ v ∈ s, ‖v‖ ≤ ‖z‖) :
    Chain s (insert z s) s.card := by
  by_cases hz : z ∈ s
  · rw [Finset.insert_eq_of_mem hz]
    exact .refl ..
  obtain ⟨k, hk, e⟩ := frame hs hz hm
  simpa only [Frame.stage, Finset.insert_eq_of_mem k.contact, e] using
    k.chain le_rfl hk.le (F := s) (by rfl) (fun u _ => k.cover u)
end Cap
end OAI.NumberTheory.Transcendence.Tensor.Flat
end
end
end Source164
section Source167
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
open scoped Classical
variable {S K X Y Z : Type} [Field K] {v : AbsoluteValue K ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma trivAV_apply (x : K) : trivAV K x = if x = 0 then 0 else 1 := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma trivAV_eq_one {x : K} (hx : x ≠ 0) : trivAV K x = 1 := ite_eq_right hx
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma trivAV_le_one (x : K) : trivAV K x ≤ 1 := by
  simp only [trivAV_apply]; split <;> simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma trivAV_ultra (K : Type) [Field K] : IsNonarchimedean (trivAV K) := by
  intro x y
  by_cases hx : x = 0
  · simp [hx]
  exact (trivAV_le_one _).trans ((trivAV_eq_one hx).symm.le.trans (le_max_left ..))
namespace FlexPrice
variable (P : FlexPrice S v)
section
variable [Finite X] [Finite Y]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma val_zero (L : Layout S X) : P.val L 0 = ⊥ := P.val_eq_bot.mpr rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma real_zero (L : Layout S X) : P.real L 0 = 0 := by simp [real, val_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma val_eq_real (L : Layout S X) {T : X → K} (hT : T ≠ 0) :
    P.val L T = ↑(P.real L T) := by
  unfold real
  have h : P.val L T ≠ ⊥ := P.val_eq_bot.not.mpr hT
  cases e : P.val L T
  · exact (h e).elim
  · rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma val_le_real (L : Layout S X) (T) : P.val L T ≤ ↑(P.real L T) := by
  rcases eq_or_ne T 0 with rfl | h
  · exact (P.val_zero L).le.trans bot_le
  rw [P.val_eq_real L h]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma val_le_of_pull_mul {L : Layout S X} {M : Layout S Y} {T : X → K} {U : Y → K}
    {f : Y → X} {g : Y → K}
    (hf : M.Local L f) (hg : M.Pure g) (hi : ∀ y, v (g y) ≤ 1)
    (h : ∀ y, U y = T (f y) * g y) :
    P.val M U ≤ P.val L T := by
  let := Fintype.ofFinite X
  refine P.mono_kernel ((hg.pull (L.local_snd M)).mul
    (Layout.pure_eq (L.local_fst M) (hf.comp (L.local_snd M)))) ?_ ?_
  · intro ⟨x,y⟩
    by_cases hxy : x = f y <;> simp [hxy, hi]
  · intro y
    simp [h]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma val_le_of_pull {L : Layout S X} {M : Layout S Y} {T : X → K} {U : Y → K}
    {f : Y → X}
    (hf : M.Local L f)
    (h : ∀ y, U y = T (f y)) : P.val M U ≤ P.val L T :=
  P.val_le_of_pull_mul hf (M.pure_const 1) (by simp) (by simpa)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma val_pull_le {L : Layout S X} {M : Layout S Y} (T : X → K)
    {f : Y → X} (hf : M.Local L f) :
    P.val M (T ∘ f) ≤ P.val L T :=
  P.val_le_of_pull hf fun _ => rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma val_equiv {L : Layout S X} {M : Layout S Y} {T : X → K} {U : Y → K} (e : X ≃ Y)
    (he : L.Local M e) (h : ∀ x, T x = U (e x)) :
    P.val L T = P.val M U :=
  le_antisymm (P.val_le_of_pull he h)
    (P.val_le_of_pull he.symm fun y => by rw [h, e.apply_symm_apply])
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma val_comap (L : Layout S X) (T) (e : Y ≃ X) :
    P.val (L.comap e) (T ∘ e) = P.val L T :=
  P.val_equiv e (L.local_comap e) (fun _ => rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma real_comap (L : Layout S X) (T) (e : Y ≃ X) :
    P.real (L.comap e) (T ∘ e) = P.real L T := by rw [real, val_comap]; rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma val_le_of_res (P : FlexPrice S (trivAV K)) {L : Layout S X} {M : Layout S Y}
    {T : X → K} {U : Y → K} (h : L.Res T M U) :
    P.val M U ≤ P.val L T := by
  let := Fintype.ofFinite X
  rw [Layout.res_iff] at h
  obtain ⟨_,hf,h⟩ := h
  exact P.mono_kernel hf (fun _ => trivAV_le_one _) h
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma val_le_of_push [Fintype X] [Finite Y] [DecidableEq Y]
    {L : Layout S X} {M : Layout S Y} {T : X → K} {U : Y → K} {f : X → Y}
    (hf : L.Local M f) (h : ∀ y, U y = ∑ x, if f x = y then T x else 0) :
    P.val M U ≤ P.val L T :=
  P.mono_kernel (Layout.pure_eq (hf.comp (L.local_fst M)) (L.local_snd M))
    (by intro; split <;> simp) (by simp [h])
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma val_contract_le [Finite X] [Fintype Y]
    (L : Layout S X) (M : Layout S Y) (T : X × Y → K) :
    P.val L (fun x => ∑ y, T (x,y)) ≤ P.val (L.prod M) T := by
  let := Fintype.ofFinite X
  refine P.val_le_of_push (L.local_fst M) (fun x => ?_)
  rw [Fintype.sum_prod_type, Finset.sum_comm
    (s := Finset.univ (α := X))]
  simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma val_le_of_pull_contract [Finite X] [Finite Y] [Fintype Z]
    {L : Layout S X} {M : Layout S Y} (N : Layout S Z) {T : X → K} {U : Y → K}
    (f : Y × Z → X) (g : Y × Z → K)
    (hf : (M.prod N).Local L f) (hg : (M.prod N).Pure g) (hi : ∀ i, v (g i) ≤ 1)
    (h : ∀ y, U y = ∑ z, T (f (y,z)) * g (y,z)) :
    P.val M U ≤ P.val L T := by
  rw [funext h]
  exact (P.val_contract_le M N (fun i => T (f i) * g i)).trans
    (P.val_le_of_pull_mul hf hg hi fun _ => rfl)
section
variable [Finite X]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma val_one (L : Layout S X) [Nonempty X] :
    P.val L (fun _ => 1) = 0 := by
  let T : X → K := fun _ => 1
  change P.val L T = 0
  have hT : T ≠ 0 := fun h => one_ne_zero (congrFun h (Classical.arbitrary X))
  have h : P.val (L.prod L) (tmul T T) = P.val L T :=
    le_antisymm
      (P.val_le_of_pull (L.local_fst L) fun _ => mul_one _)
      (P.val_le_of_pull (L.local_id.prod L.local_id) fun _ => (mul_one _).symm)
  rw [P.val_tmul, P.val_eq_real L hT, ← WithBot.coe_add, WithBot.coe_eq_coe] at h
  rw [P.val_eq_real L hT, add_eq_left.mp h]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma val_const (L : Layout S X) (c : K) [Nonempty X] :
    P.val L (fun _ => c) = logBot (v c) := by
  rw [show (fun _ : X => c) = c • fun _ => (1:K) from funext fun _ => (mul_one _).symm,
    P.val_smul, P.val_one, add_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma entry_le_val (L : Layout S X) (T : X → K) (x : X) :
    logBot (v (T x)) ≤ P.val L T := by
  have : Nonempty X := ⟨x⟩
  rw [← P.val_const L]
  exact P.val_pull_le T (L.local_const L x)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma val_pure_le_zero {L : Layout S X} {T : X → K}
    (hT : L.Pure T) (hi : ∀ x, v (T x) ≤ 1) :
    P.val L T ≤ 0 := by
  rw [← P.val_one (.subsingle S Unit)]
  exact P.val_le_of_pull_mul (L.local_const _ ()) hT hi (by simp)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma val_pure {L : Layout S X} {T : X → K} (hT : L.Pure T)
    (x : X) (hx : ∀ y, v (T y) ≤ v (T x)) :
    P.val L T = logBot (v (T x)) := by
  refine le_antisymm ?_ (P.entry_le_val ..)
  have : Nonempty X := ⟨x⟩
  by_cases hz : T x = 0
  · have he : T = 0 := funext fun y =>
      v.eq_zero.mp (le_antisymm (by simpa [hz] using hx y) (v.nonneg _))
    exact (P.val_eq_bot.mpr he).le.trans bot_le
  rw [← P.val_const L]
  refine P.val_le_of_pull_mul L.local_id ((L.pure_const (T x)⁻¹).mul hT) ?_ ?_
  · intro y
    rw [map_mul, map_inv₀]
    exact (inv_mul_le_iff₀ (v.pos hz)).mpr (by simpa using hx y)
  · intro y
    exact (mul_inv_cancel_left₀ hz _).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma val_delta [DecidableEq X] (L : Layout S X) (x : X) :
    P.val L (fun y => if y = x then 1 else 0) = 0 := by
  refine (P.val_pure (Layout.pure_eq L.local_id (L.local_const L x)) x ?_).trans ?_
  · intro y; by_cases h : y = x <;> simp [h]
  · simp [logBot]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma val_atom (a : S) (T : X → K) (x : X)
    (hx : ∀ y, v (T y) ≤ v (T x)) :
    P.val (Layout.atom a X) T = logBot (v (T x)) :=
  P.val_pure (Layout.at_atom a T).pure x hx
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma val_nonneg (P : FlexPrice S (trivAV K)) (L : Layout S X) {T}
    (hT : T ≠ 0) :
    0 ≤ P.val L T := by
  obtain ⟨x,hx⟩ : ∃ x, T x ≠ 0 := Function.ne_iff.mp hT
  apply le_trans _ (P.entry_le_val L T x)
  simp [trivAV_eq_one hx, logBot]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma real_nonneg (P : FlexPrice S (trivAV K)) (L : Layout S X) (T) :
    0 ≤ P.real L T := by
  rcases eq_or_ne T 0 with rfl | h
  · exact (P.real_zero L).ge
  exact WithBot.coe_le_coe.mp (show ((0 : ℝ) : WithBot ℝ) ≤ _ from
    (P.val_nonneg L h).trans (P.val_le_real L T))
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma val_tpi {I : Type} [Fintype I] {A : I → Type} [∀ i, Finite (A i)]
    (L : ∀ i, Layout S (A i)) (T) :
    P.val (Layout.pi L) (tpi T) = ∑ i, P.val (L i) (T i) := by
  rcases isEmpty_or_nonempty I with h | ⟨⟨i⟩⟩
  · rw [Fintype.sum_empty]
    rw [show tpi T = fun _ => 1 from funext (fun x => Fintype.prod_empty _)]
    exact P.val_one _
  rw [Fintype.sum_eq_add_sum_subtype_ne _ i,
    ← val_tpi (fun j : {j // j ≠ i} => L j) (fun j => T j),
    ← P.val_tmul]
  refine P.val_equiv (Equiv.piSplitAt i A)
    (fun _ _ _ h => ⟨h i, fun j => h j⟩)
    (fun x => Fintype.prod_eq_mul_prod_subtype_ne _ _)
termination_by Fintype.card I
decreasing_by exact Fintype.card_subtype_lt (x := i) (· rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma val_tpow [Finite X] (L : Layout S X) (T) (n : ℕ) :
    P.val (L.pow n) (tpow T n) = n • P.val L T := by
  simp [Layout.pow, tpow, val_tpi]
end FlexPrice
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma tmul_ne_zero {T : X → K} {U : Y → K} (hT : T ≠ 0) (hU : U ≠ 0) :
    tmul T U ≠ 0 := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hT
  obtain ⟨y,hy⟩ := Function.ne_iff.mp hU
  exact Function.ne_iff.mpr ⟨(x,y), mul_ne_zero hx hy⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma tpi_ne_zero {I : Type} [Fintype I] {X : I → Type} {T : ∀ i, X i → K}
    (h : ∀ i, T i ≠ 0) : tpi T ≠ 0 := by
  choose x hx using fun i => Function.ne_iff.mp (h i)
  exact Function.ne_iff.mpr ⟨x, Finset.prod_ne_zero_iff.mpr (fun i _ => hx i)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma tpow_ne_zero {T : X → K} (hT : T ≠ 0) (n : ℕ) : tpow T n ≠ 0 :=
  tpi_ne_zero (fun _ => hT)
namespace FlexPrice
variable (P : FlexPrice S v)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma real_tmul [Finite X] [Finite Y] (L : Layout S X) (M : Layout S Y)
    {T U} (hT : T ≠ 0) (hU : U ≠ 0) :
    P.real (L.prod M) (tmul T U) = P.real L T + P.real M U := by
  have h := P.val_tmul L M T U
  rwa [P.val_eq_real _ (tmul_ne_zero hT hU), P.val_eq_real _ hT, P.val_eq_real _ hU,
    ← WithBot.coe_add, WithBot.coe_eq_coe] at h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma real_tpi {I : Type} [Fintype I] {A : I → Type} [∀ i, Finite (A i)]
    (L : ∀ i, Layout S (A i)) {T : ∀ i, A i → K} (hT : ∀ i, T i ≠ 0) :
    P.real (Layout.pi L) (tpi T) = ∑ i, P.real (L i) (T i) := by
  apply WithBot.coe_eq_coe.mp
  rw [← P.val_eq_real _ (tpi_ne_zero hT), P.val_tpi, WithBot.coe_sum]
  exact Finset.sum_congr rfl (fun i _ => P.val_eq_real _ (hT i))
end FlexPrice
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end Source167
section Source171
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open Function
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma expBot_bot : expBot ⊥ = 0 := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma expBot_coe (x : ℝ) : expBot x = Real.exp x := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma expBot_zero : expBot 0 = 1 := Real.exp_zero
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma expBot_add (x y : WithBot ℝ) : expBot (x + y) = expBot x * expBot y := by
  induction x <;> induction y <;> simp [expBot_bot, expBot_coe, ← WithBot.coe_add, Real.exp_add]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma expBot_sum {ι : Type*} (s : Finset ι) (f : ι → WithBot ℝ) :
    expBot (∑ i ∈ s, f i) = ∏ i ∈ s, expBot (f i) := by
  classical
  induction s using Finset.induction_on <;> simp_all [expBot_add, expBot_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma expBot_strictMono : StrictMono expBot := by
  intro x y
  induction x <;> induction y <;> simp [expBot_bot, expBot_coe, Real.exp_pos]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma expBot_injective : Injective expBot := expBot_strictMono.injective
variable {x y : WithBot ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma expBot_le_expBot : expBot x ≤ expBot y ↔ x ≤ y := expBot_strictMono.le_iff_le
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma expBot_lt_expBot : expBot x < expBot y ↔ x < y := expBot_strictMono.lt_iff_lt
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma expBot_eq_expBot : expBot x = expBot y ↔ x = y := expBot_injective.eq_iff
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma expBot_nonneg (x) : 0 ≤ expBot x := expBot_le_expBot.mpr (show ⊥ ≤ x from bot_le)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma expBot_pos : 0 < expBot x ↔ x ≠ ⊥ := by
  rw [← expBot_bot, expBot_lt_expBot, bot_lt_iff_ne_bot]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma expBot_eq_zero : expBot x = 0 ↔ x = ⊥ := by rw [← expBot_bot, expBot_eq_expBot]
variable {a b : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma logBot_zero : logBot 0 = ⊥ := by simp [logBot]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma logBot_of_ne_zero (ha : a ≠ 0) : logBot a = Real.log a := ite_eq_right ha
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma logBot_eq_bot : logBot a = ⊥ ↔ a = 0 := by simp [logBot]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma logBot_one : logBot 1 = 0 := by simp [logBot]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma logBot_exp (a : ℝ) : logBot (Real.exp a) = a := by simp [logBot]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma logBot_expBot (x) : logBot (expBot x) = x := by induction x <;> simp [expBot_bot, expBot_coe, logBot_zero, logBot_exp]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma expBot_logBot (ha : 0 ≤ a) : expBot (logBot a) = a := by
  rcases ha.eq_or_lt with h | h
  · rw [← h, logBot_zero, expBot_bot]
  rw [logBot_of_ne_zero h.ne', expBot_coe, Real.exp_log h]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma logBot_le_logBot (ha : 0 ≤ a) (hb : 0 ≤ b) : logBot a ≤ logBot b ↔ a ≤ b := by
  rw [← expBot_le_expBot, expBot_logBot ha, expBot_logBot hb]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma logBot_mono (ha : 0 ≤ a) (hab : a ≤ b) : logBot a ≤ logBot b :=
  (logBot_le_logBot ha (ha.trans hab)).mpr hab
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma logBot_mul (a b : ℝ) : logBot (a * b) = logBot a + logBot b := by
  by_cases ha : a = 0
  · simp [ha, logBot_zero]
  by_cases hb : b = 0
  · simp [hb, logBot_zero]
  simp [logBot, ha, hb, Real.log_mul ha hb]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma logBot_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    logBot (∏ i ∈ s, f i) = ∑ i ∈ s, logBot (f i) := by
  classical
  induction s using Finset.induction_on <;> simp_all [logBot_mul, logBot_one]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma scaleBot_bot (a) : scaleBot a ⊥ = ⊥ := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma scaleBot_coe (a b : ℝ) : scaleBot a b = ↑(a * b) := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma scaleBot_eq_bot : scaleBot a x = ⊥ ↔ x = ⊥ := by
  induction x <;> simp [scaleBot_bot, scaleBot_coe, -WithBot.coe_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma scaleBot_one (x) : scaleBot 1 x = x := by induction x <;> simp [scaleBot_bot, scaleBot_coe]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma scaleBot_zero (a) : scaleBot a 0 = 0 := by simpa using scaleBot_coe a 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma scaleBot_add (a x y) : scaleBot a (x + y) = scaleBot a x + scaleBot a y := by
  induction x <;> induction y <;> simp [scaleBot_bot, scaleBot_coe, ← WithBot.coe_add, -WithBot.coe_mul, mul_add]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma scaleBot_scaleBot (a b x) : scaleBot a (scaleBot b x) = scaleBot (a * b) x := by
  induction x <;> simp [scaleBot_bot, scaleBot_coe, -WithBot.coe_mul, mul_assoc]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma scaleBot_sum {ι : Type*} (s : Finset ι) (a) (f : ι → WithBot ℝ) :
    scaleBot a (∑ i ∈ s, f i) = ∑ i ∈ s, scaleBot a (f i) := by
  classical
  induction s using Finset.induction_on <;> simp_all [scaleBot_add, scaleBot_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma scaleBot_injective (ha : a ≠ 0) : Injective (scaleBot a) :=
  WithBot.map_injective (mul_right_injective₀ ha)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma scaleBot_mono (ha : 0 ≤ a) : Monotone (scaleBot a) := by
  intro x y
  induction x <;> induction y <;> simp [scaleBot_bot, scaleBot_coe, -WithBot.coe_mul]
  exact fun h => mul_le_mul_of_nonneg_left h ha
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma scaleBot_strictMono (ha : 0 < a) : StrictMono (scaleBot a) :=
  (scaleBot_mono ha.le).strictMono_of_injective (scaleBot_injective ha.ne')
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma scaleBot_le_scaleBot (ha : 0 < a) : scaleBot a x ≤ scaleBot a y ↔ x ≤ y :=
  (scaleBot_strictMono ha).le_iff_le
variable {I J : Type*} [Fintype I] [Fintype J] {w : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma soft_zero (c : I → WithBot ℝ) : soft 0 c = Finset.univ.sup c := ite_eq_left rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma expBot_soft (hw : w ≠ 0) (c : I → WithBot ℝ) :
    expBot (scaleBot w⁻¹ (soft w c)) = ∑ i, expBot (scaleBot w⁻¹ (c i)) := by
  rw [soft, ite_eq_right hw, scaleBot_scaleBot, inv_mul_cancel₀ hw, scaleBot_one, expBot_logBot]
  exact Finset.sum_nonneg (fun _ _ => expBot_nonneg _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma soft_eq_bot {c : I → WithBot ℝ} : soft w c = ⊥ ↔ ∀ i, c i = ⊥ := by
  by_cases h : w = 0
  · simp [h, soft_zero, Finset.sup_eq_bot_iff]
  rw [soft, ite_eq_right h, scaleBot_eq_bot, logBot_eq_bot,
      Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => expBot_nonneg _)]
  simp [expBot_eq_zero, scaleBot_eq_bot]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma soft_bot (w : ℝ) : soft w (fun _ : I => ⊥) = ⊥ := by simp [soft_eq_bot]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma soft_empty [IsEmpty I] (w : ℝ) (c : I → WithBot ℝ) : soft w c = ⊥ := by simp [soft_eq_bot]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma soft_equiv (w : ℝ) (e : I ≃ J) (c : J → WithBot ℝ) :
    soft w (fun i => c (e i)) = soft w c := by
  by_cases h : w = 0
  · rw [h, soft_zero, soft_zero]
    simpa [Function.comp_def] using (Finset.sup_map Finset.univ e.toEmbedding c).symm
  apply scaleBot_injective (inv_ne_zero h)
  apply expBot_injective
  rw [expBot_soft h, expBot_soft h]
  exact e.sum_comp (fun i => expBot (scaleBot w⁻¹ (c i)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma soft_add_const (w : ℝ) (c : I → WithBot ℝ) (x : WithBot ℝ) :
    soft w (fun i => c i + x) = soft w c + x := by
  by_cases h : w = 0
  · rw [h, soft_zero, soft_zero]
    exact (Finset.apply_sup_eq_sup_comp (· + x)
      (show Monotone (· + x) from fun _ _ h => add_le_add_left h x).map_sup (by simp)).symm
  apply scaleBot_injective (inv_ne_zero h)
  apply expBot_injective
  rw [expBot_soft h, scaleBot_add, expBot_add, expBot_soft h]
  simp_rw [scaleBot_add, expBot_add, Finset.sum_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma soft_const [Nonempty I] (w : ℝ) (x : WithBot ℝ) :
    soft w (fun _ : I => x) = x + ↑(w * Real.log (Fintype.card I)) := by
  by_cases h : w = 0
  · rw [h, soft_zero, Finset.sup_const Finset.univ_nonempty, zero_mul, WithBot.coe_zero, add_zero]
  apply scaleBot_injective (inv_ne_zero h)
  apply expBot_injective
  rw [expBot_soft h, Finset.sum_const, Finset.card_univ, scaleBot_add, expBot_add,
      scaleBot_coe, inv_mul_cancel_left₀ h, expBot_coe, Real.exp_log (by positivity),
      nsmul_eq_mul, mul_comm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma soft_mono (hw : 0 ≤ w) {c d : I → WithBot ℝ} (h : ∀ i, c i ≤ d i) :
    soft w c ≤ soft w d := by
  rcases hw.eq_or_lt with hz | hp
  · rw [← hz, soft_zero, soft_zero]
    exact Finset.sup_mono_fun (fun i _ => h i)
  rw [← scaleBot_le_scaleBot (inv_pos.mpr hp), ← expBot_le_expBot, expBot_soft hp.ne',
      expBot_soft hp.ne']
  exact Finset.sum_le_sum (fun i _ =>
    expBot_le_expBot.mpr (scaleBot_mono (inv_nonneg.mpr hw) (h i)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma le_soft (hw : 0 ≤ w) (c : I → WithBot ℝ) (i : I) : c i ≤ soft w c := by
  rcases hw.eq_or_lt with hz | hp
  · rw [← hz, soft_zero]
    exact Finset.le_sup (Finset.mem_univ i)
  rw [← scaleBot_le_scaleBot (inv_pos.mpr hp), ← expBot_le_expBot, expBot_soft hp.ne']
  exact Finset.single_le_sum (f := fun j => expBot (scaleBot w⁻¹ (c j)))
    (fun j _ => expBot_nonneg _) (Finset.mem_univ i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma soft_le_add_log_card (hw : 0 ≤ w) {c : I → WithBot ℝ} (h : ∀ i, c i ≤ x) :
    soft w c ≤ x + ↑(w * Real.log (Fintype.card I)) := by
  cases isEmpty_or_nonempty I
  · simp [soft_empty]
  rw [← soft_const]
  exact soft_mono hw h
variable {K : I → Type*} [∀ i, Fintype (K i)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma soft_sigma (w : ℝ) (c : (Σ i, K i) → WithBot ℝ) :
    soft w c = soft w (fun i => soft w (fun j => c ⟨i, j⟩)) := by
  by_cases h : w = 0
  · simp only [h, soft_zero]
    simpa using Finset.sup_sigma Finset.univ (fun _ => Finset.univ) c
  apply scaleBot_injective (inv_ne_zero h)
  apply expBot_injective
  simp_rw [expBot_soft h]
  exact Fintype.sum_sigma _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma soft_fiberwise [DecidableEq J] (w : ℝ) (f : I → J) (c : I → WithBot ℝ) :
    soft w c = soft w (fun j => soft w (fun i : {i // f i = j} => c i)) := by
  rw [← soft_equiv w (Equiv.sigmaFiberEquiv f) c, soft_sigma]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma sum_soft [DecidableEq I] (w : ℝ) (c : ∀ i : I, K i → WithBot ℝ) :
    ∑ i, soft w (c i) = soft w (fun f : ∀ i, K i => ∑ i, c i (f i)) := by
  by_cases h : w = 0
  ·
    simp only [h, soft_zero]
    apply le_antisymm
    · by_cases hn : ∀ i, Nonempty (K i)
      · choose f _ hf using fun i => Finset.univ.exists_mem_eq_sup Finset.univ_nonempty (c i)
        simp_rw [hf]
        exact Finset.le_sup (f := fun f : ∀ i, K i => ∑ i, c i (f i)) (Finset.mem_univ f)
      · obtain ⟨i, hi⟩ := not_forall.mp hn
        have := not_nonempty_iff.mp hi
        exact le_trans (le_of_eq (WithBot.sum_eq_bot_iff.mpr ⟨i, Finset.mem_univ _, by simp⟩))
          bot_le
    · exact Finset.sup_le fun f _ =>
        Finset.sum_le_sum fun i _ => Finset.le_sup (Finset.mem_univ (f i))
  apply scaleBot_injective (inv_ne_zero h)
  apply expBot_injective
  simp_rw [expBot_soft h, scaleBot_sum, expBot_sum, expBot_soft h]
  exact Fintype.prod_sum _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma nsmul_soft (n : ℕ) (w : ℝ) (c : I → WithBot ℝ) :
    n • soft w c = soft w (fun f : Fin n → I => ∑ i, c (f i)) := by
  simpa using sum_soft w (fun _ : Fin n => c)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private noncomputable def expIso : WithBot ℝ ≃o NNReal where
  toFun x := ⟨expBot x, expBot_nonneg x⟩
  invFun a := logBot a
  left_inv x := logBot_expBot x
  right_inv a := NNReal.eq (expBot_logBot a.2)
  map_rel_iff' := expBot_le_expBot
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma continuous_expBot : Continuous expBot :=
  NNReal.continuous_coe.comp expIso.continuous
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma continuous_logBot : Continuous logBot := by
  have habs : Continuous (fun x : ℝ => (⟨|x|, abs_nonneg _⟩ : NNReal)) :=
    continuous_id.abs.subtype_mk _
  refine (expIso.symm.continuous.comp habs).congr (fun x => ?_)
  change logBot |x| = logBot x
  simp [logBot]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma continuous_scaleBot (ha : 0 < a) : Continuous (scaleBot a) := by
  let e : WithBot ℝ ≃o WithBot ℝ :=
    { toFun := scaleBot a
      invFun := scaleBot a⁻¹
      left_inv := by
        intro x
        rw [scaleBot_scaleBot, inv_mul_cancel₀ ha.ne', scaleBot_one]
      right_inv := by
        intro x
        rw [scaleBot_scaleBot, mul_inv_cancel₀ ha.ne', scaleBot_one]
      map_rel_iff' := scaleBot_le_scaleBot ha }
  exact e.continuous
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma continuousAddBot : ContinuousAdd (WithBot ℝ) where
  continuous_add := by
    have h : Continuous (fun p : WithBot ℝ × WithBot ℝ => logBot (expBot p.1 * expBot p.2)) := by
      exact continuous_logBot.comp
        ((continuous_expBot.comp continuous_fst).mul (continuous_expBot.comp continuous_snd))
    simpa [← expBot_add, logBot_expBot] using h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma continuous_soft (hw : 0 ≤ w) : Continuous (soft (I := I) w) := by
  rcases hw.eq_or_lt with hz | hp
  · subst w
    unfold soft
    simp only [↓reduceIte]
    exact Continuous.finset_sup_apply fun i _ => continuous_apply i
  unfold soft
  simp only [ite_eq_right hp.ne']
  exact (continuous_scaleBot hp).comp (continuous_logBot.comp (continuous_finsetSum _ fun i _ =>
    continuous_expBot.comp ((continuous_scaleBot (inv_pos.mpr hp)).comp (continuous_apply i))))
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end Source171
section Source172
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price
open OAI.NumberTheory.Transcendence.Tensor
open scoped Classical
variable {S K X Y I : Type} [Field K] {W : Finset S → ℝ} {v : AbsoluteValue K ℝ}
    [Finite X] [Finite Y] [Fintype I] (P : Price W v)
    {L : Layout S X} {s : Finset S}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma direct_tags [DecidableEq Y] (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {M : Layout S Y} (hM : M.supp ⊆ s)
    {f : I → Y} (hf : ∀ a ∈ s, ∀ i j, M.rel a (f i) (f j) → i = j)
    (T : I → X → K) :
    P.val (L.prod M) (∑ i, tmul (T i) (fun y => if y = f i then 1 else 0)) =
      soft (W s) (fun i => P.val L (T i)) := by
  rw [P.direct hs ((L.supp_prod M).trans (Set.union_subset hL hM))]
  · simp [P.val_tmul, P.val_delta]
  · intro a ha i j x y h hx hy
    simp [tmul_apply] at hx hy
    apply hf a ha
    rw [← hx.1, ← hy.1]
    exact h.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma val_sum_le_soft (hs : s.Nonempty) (hL : L.supp ⊆ s) (T : I → X → K) :
    P.val L (∑ i, T i) ≤ soft (W s) (fun i => P.val L (T i)) := by
  let M := Layout.shared (Subtype.val : s → S) I
  let f (i : I) : s → I := fun _ => i
  have hM : M.supp ⊆ s :=
    (Layout.supp_pi _).trans (Set.iUnion_subset fun a =>
      (Layout.supp_atom _ _).trans (Set.singleton_subset_iff.mpr a.property))
  rw [← P.direct_tags hs hL hM (f := f) (fun a ha i j h => h ⟨a,ha⟩ rfl) T]
  refine (P.val_contract_le L M _).trans_eq' ?_
  congr 1
  funext x
  simp only [Finset.sum_apply, tmul_apply]
  rw [Finset.sum_comm]
  simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma val_label_soft [DecidableEq X] (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {f : I → X} (hf : ∀ a ∈ s, ∀ i j, L.rel a (f i) (f j) → i = j) :
    P.val L (∑ i, fun x => if x = f i then 1 else 0) =
      soft (W s) (fun _ : I => 0) := by
  rw [P.direct hs hL]
  · simp [P.val_delta]
  · intro a ha i j x y h hx hy
    simp at hx hy
    apply hf a ha
    rwa [← hx, ← hy]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma val_shared_soft [DecidableEq S] [Nonempty I]
    (f : I → S) (X : Type) [Fintype X] :
    P.val (Layout.shared f X) (shared I X K) =
      soft (W (Finset.univ.image f)) (fun _ : X => 0) := by
  let g (x : X) : I → X := fun _ => x
  have hd : shared I X K = ∑ x, fun y => if y = g x then 1 else 0 := by
    funext y
    rw [Finset.sum_apply]
    let i : I := Classical.arbitrary I
    rw [Finset.sum_eq_single (y i)]
    · unfold shared
      have : (∀ i j, y i = y j) ↔ y = g (y i) :=
        ⟨fun h => funext (fun _ => h ..),
         fun h i j => (congrFun h i).trans (congrFun h j).symm⟩
      simp only [this]
    · exact fun x _ hx => ite_eq_right (fun h => hx (congrFun h i).symm)
    · simp
  rw [hd]
  apply P.val_label_soft (Finset.univ_nonempty.image f)
  · exact (Layout.supp_pi _).trans (Set.iUnion_subset fun i =>
      (Layout.supp_atom _ _).trans (Set.singleton_subset_iff.mpr (by simp)))
  · intro a ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    exact fun _ _ h => h i rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma val_wire_soft [DecidableEq S] (a b : S) (X : Type) [Fintype X] :
    P.val (Layout.wire a b X) (wire X K) =
      soft (W {a,b}) (fun _ : X => 0) := by
  have hd : wire X K = ∑ x, fun y => if y = (x,x) then 1 else 0 := by
    funext ⟨y,z⟩
    simp [wire, ite_and, eq_comm]
  rw [hd]
  apply P.val_label_soft (by simp)
  · exact (Layout.supp_prod _ _).trans (Set.union_subset
      ((Layout.supp_atom _ _).trans (by simp))
      ((Layout.supp_atom _ _).trans (by simp)))
  · intro c hc x y h
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    exact hc.elim h.1 h.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma val_shared [DecidableEq S] [Nonempty I]
    (f : I → S) (X : Type) [Finite X] [Nonempty X] :
    P.val (Layout.shared f X) (shared I X K) =
      ↑(W (Finset.univ.image f) * Real.log (Nat.card X)) := by
  let := Fintype.ofFinite X
  rw [P.val_shared_soft, soft_const, zero_add, Nat.card_eq_fintype_card]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma val_wire [DecidableEq S] (a b : S) (X : Type) [Finite X] [Nonempty X] :
    P.val (Layout.wire a b X) (wire X K) =
      ↑(W {a,b} * Real.log (Nat.card X)) := by
  let := Fintype.ofFinite X
  rw [P.val_wire_soft, soft_const, zero_add, Nat.card_eq_fintype_card]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma val_sum_le (hs : s.Nonempty) (hL : L.supp ⊆ s) {T : I → X → K}
    {b : WithBot ℝ} (h : ∀ i, P.val L (T i) ≤ b) :
    P.val L (∑ i, T i) ≤ b + ↑(W s * Real.log (Fintype.card I)) :=
  (P.val_sum_le_soft hs hL T).trans (soft_le_add_log_card (P.width_nonneg _ hs) h)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma exists_term [Nonempty I] (hs : s.Nonempty) (hL : L.supp ⊆ s)
    (T : I → X → K) :
    ∃ i, P.val L (∑ j, T j) ≤ P.val L (T i) + ↑(W s * Real.log (Fintype.card I)) := by
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ
    (fun j => P.val L (T j)) Finset.univ_nonempty
  exact ⟨i,P.val_sum_le hs hL (fun j => hi j (Finset.mem_univ _))⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma exists_term_real (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {T : I → X → K} (hT : ∑ i, T i ≠ 0) :
    ∃ i, T i ≠ 0 ∧ P.real L (∑ j, T j) ≤ P.real L (T i) + W s * Real.log (Fintype.card I) := by
  have : Nonempty I := not_isEmpty_iff.mp fun _ => hT (by simp)
  obtain ⟨i, hi⟩ := P.exists_term hs hL T
  rw [P.val_eq_real _ hT] at hi
  have hn : T i ≠ 0 := fun h => by simp [h, P.val_zero] at hi
  exact ⟨i, hn, by rwa [P.val_eq_real _ hn, ← WithBot.coe_add, WithBot.coe_le_coe] at hi⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma val_add_le (hs : s.Nonempty) (hL : L.supp ⊆ s) (T U : X → K) :
    P.val L (T + U) ≤ max (P.val L T) (P.val L U) + ↑(W s * Real.log 2) := by
  simpa [Fin.sum_univ_succ] using
    P.val_sum_le hs hL (T := ![T,U]) (b := max (P.val L T) (P.val L U))
      (by intro i; fin_cases i <;> simp)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma val_le_of_entry_le (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {T : X → K} {b : WithBot ℝ} (h : ∀ x, logBot (v (T x)) ≤ b) :
    P.val L T ≤ b + ↑(W s * Real.log (Nat.card X)) := by
  let := Fintype.ofFinite X
  let E (x : X) := T x • fun y => if y = x then (1 : K) else 0
  have hsum : T = ∑ x, E x := funext fun y => by simp [E]
  rw [hsum, Nat.card_eq_fintype_card]
  refine P.val_sum_le hs hL (fun x => ?_)
  simpa [E, P.val_smul, P.val_delta] using h x
end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
end
end
end Source172
end Port322

